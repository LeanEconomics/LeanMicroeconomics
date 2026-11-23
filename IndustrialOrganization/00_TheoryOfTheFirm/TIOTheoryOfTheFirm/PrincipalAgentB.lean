/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOTheoryOfTheFirm.PrincipalAgent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Supplementary section, continued: multipliers, the first-order approach, signals

Tirole, *The Theory of the Firm*, §3, pp. 53-55, with footnote 105.

* `claim_3_e`: in (12) the multipliers are strictly positive, `λ > 0` and `η > 0`, when the
  induced effort has `Φ'(e) > 0` ("as can easily be shown").
* `footnote_105`: integration by parts writes the manager's objective as
  `-∫ u'(w)w' F(Π; e) dΠ - Φ(e) + constant`, which is concave in `e` when `w' ≥ 0`, `F` is convex in
  `e` and `Φ` is convex.
* `eq_13`, `eq_14`: an extra signal `s` leaves the wage structure unchanged iff
  `g_e/g = f_e/f` (13), which, integrated over `e`, is equivalent to the factorization
  `g(Π, s; e) = m(Π, e) n(Π, s)` (14).
* `claim_3_g`: with two profit levels (and two efforts, separable utility), an optimal scheme
  inducing high effort has `0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- **Claim** (Tirole, §3, p. 53): "`λ` and `η` are … strictly positive, as can easily be shown".
Let profit have density `f > 0` (w.r.t. `ν`) at the induced effort `e`, with `∫ f = 1` and
`∫ f_e = 0`; let the manager's first-order condition (10) hold with `Φ'(e) > 0`,
`∫ u(w) f_e = Φ'(e)`; and let (12), `1/u'(w(Π)) = λ + η f_e/f`, hold almost everywhere, with `u`
strictly increasing and `u' > 0` strictly decreasing. Then `λ > 0` and `η > 0`. (`λ` is the
expectation of `1/u'`; if `η ≤ 0`, `w` would move against `f_e/f` and `∫ u(w) f_e ≤ 0`.) -/
theorem claim_3_e {ν : Measure ℝ} {u du w f fe : ℝ → ℝ} (hmono : StrictMono u)
    (hdu : ∀ y, 0 < du y) (hsa : StrictAnti du) (hf : ∀ x, 0 < f x)
    (hf1 : ∫ x, f x ∂ν = 1) (hfe0 : ∫ x, fe x ∂ν = 0) (hfi : Integrable f ν)
    (hfei : Integrable fe ν) (hufe : Integrable (fun x => u (w x) * fe x) ν) {lam eta dΦe : ℝ}
    (hdΦ : 0 < dΦe) (h10 : ∫ x, u (w x) * fe x ∂ν = dΦe)
    (h12 : ∀ᵐ x ∂ν, 1 / du (w x) = lam + eta * (fe x / f x)) : 0 < lam ∧ 0 < eta := by
  have hν : ν ≠ 0 := by
    intro h; rw [h, integral_zero_measure] at hf1; exact zero_ne_one hf1
  have hνu : 0 < ν Set.univ := by
    rw [pos_iff_ne_zero]; intro h; exact hν (Measure.measure_univ_eq_zero.1 h)
  set B : ℝ → ℝ := fun y => 1 / du y with hB
  have hBmono : StrictMono B := fun a b hab => one_div_lt_one_div_of_lt (hdu b) (hsa hab)
  -- `(B(w) - λ) f = η f_e` almost everywhere
  have hg : ∀ᵐ x ∂ν, (B (w x) - lam) * f x = eta * fe x := by
    filter_upwards [h12] with x hx
    simp only [hB, hx]
    field_simp [(hf x).ne']
    ring
  have hgi : Integrable (fun x => (B (w x) - lam) * f x) ν :=
    (hfei.const_mul eta).congr (hg.mono fun x hx => hx.symm)
  have hg0 : ∫ x, (B (w x) - lam) * f x ∂ν = 0 := by
    rw [integral_congr_ae hg, integral_const_mul, hfe0, mul_zero]
  constructor
  · -- `λ = ∫ (1/u'(w)) f > 0`
    have hBi : Integrable (fun x => B (w x) * f x) ν := by
      have : (fun x => B (w x) * f x) = fun x => (B (w x) - lam) * f x + lam * f x := by
        funext x; ring
      rw [this]; exact hgi.add (hfi.const_mul lam)
    have hlam : ∫ x, B (w x) * f x ∂ν = lam := by
      have : (fun x => B (w x) * f x) = fun x => (B (w x) - lam) * f x + lam * f x := by
        funext x; ring
      rw [this, integral_add hgi (hfi.const_mul lam), hg0, integral_const_mul, hf1]; ring
    have hBpos : ∀ x, 0 < B (w x) * f x := fun x => mul_pos (one_div_pos.2 (hdu _)) (hf x)
    rw [← hlam, integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (hBpos x).le) hBi]
    have : Function.support (fun x => B (w x) * f x) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hBpos x).ne'
    rw [this]; exact hνu
  · by_contra heta
    replace heta := not_lt.mp heta
    -- if `f_e = 0` a.e., (10) fails
    have hzero : (∀ᵐ x ∂ν, fe x = 0) → False := by
      intro h
      have h0 : (fun x => u (w x) * fe x) =ᵐ[ν] fun _ => (0 : ℝ) :=
        h.mono fun x hx => by simp only [hx, mul_zero]
      have : ∫ x, u (w x) * fe x ∂ν = 0 := by
        rw [integral_congr_ae h0, integral_zero]
      linarith
    rcases heta.lt_or_eq with hneg | hz
    · -- `η < 0`
      have hη : eta ≠ 0 := hneg.ne
      -- constant-sign cases force `g = 0` a.e.
      have hconst : (∀ x, 0 ≤ (B (w x) - lam) * f x) ∨ (∀ x, (B (w x) - lam) * f x ≤ 0) →
          False := by
        intro hc
        apply hzero
        have hgz : ∀ᵐ x ∂ν, (B (w x) - lam) * f x = 0 := by
          rcases hc with hc | hc
          · exact (integral_eq_zero_iff_of_nonneg (fun x => hc x) hgi).1 hg0
          · have hn : ∫ x, -((B (w x) - lam) * f x) ∂ν = 0 := by rw [integral_neg, hg0, neg_zero]
            have := (integral_eq_zero_iff_of_nonneg (fun x => by
              change (0 : ℝ) ≤ -((B (w x) - lam) * f x); linarith [hc x]) hgi.neg).1 hn
            filter_upwards [this] with x hx
            simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hx
            exact hx
        filter_upwards [hgz, hg] with x h1 h2
        rw [h1] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_left hη
      set S := {y | B y ≤ lam} with hS
      -- a threshold `c` with `(u(w) - c)(B(w) - λ) ≥ 0` everywhere
      obtain ⟨c, hc⟩ : ∃ c, ∀ x, 0 ≤ (u (w x) - c) * (B (w x) - lam) := by
        by_cases hne : S.Nonempty
        · by_cases hbdd : BddAbove S
          · refine ⟨u (sSup S), fun x => ?_⟩
            rcases le_or_gt (B (w x)) lam with hx | hx
            · have : w x ≤ sSup S := le_csSup hbdd hx
              have := hmono.monotone this
              nlinarith
            · have : sSup S ≤ w x := by
                refine csSup_le hne fun y hy => ?_
                by_contra hlt
                replace hlt := not_le.mp hlt
                have := hBmono hlt
                have hy' : B y ≤ lam := hy
                linarith
              have := hmono.monotone this
              nlinarith
          · exfalso
            apply hconst
            right
            intro x
            rw [not_bddAbove_iff] at hbdd
            obtain ⟨z, hz, hlt⟩ := hbdd (w x)
            have := hBmono hlt
            have hz' : B z ≤ lam := hz
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf x).le
        · exfalso
          apply hconst
          left
          intro x
          have : lam < B (w x) := by
            by_contra h
            exact hne ⟨w x, not_lt.mp h⟩
          exact mul_nonneg (by linarith) (hf x).le
      -- hence `∫ u(w)(B(w) - λ) f ≥ 0`, i.e. `η ∫ u(w) f_e ≥ 0`
      have hui : Integrable (fun x => u (w x) * ((B (w x) - lam) * f x)) ν :=
        (hufe.const_mul eta).congr (hg.mono fun x hx => by
          simp only [hx]; ring)
      have hge : 0 ≤ ∫ x, u (w x) * ((B (w x) - lam) * f x) ∂ν := by
        have h1 : ∫ x, u (w x) * ((B (w x) - lam) * f x) ∂ν =
            ∫ x, (u (w x) - c) * ((B (w x) - lam) * f x) ∂ν := by
          have : (fun x => (u (w x) - c) * ((B (w x) - lam) * f x)) =
              fun x => u (w x) * ((B (w x) - lam) * f x) - c * ((B (w x) - lam) * f x) := by
            funext x; ring
          rw [this, integral_sub hui (hgi.const_mul c), integral_const_mul, hg0, mul_zero,
            sub_zero]
        rw [h1]
        refine integral_nonneg fun x => ?_
        change 0 ≤ (u (w x) - c) * ((B (w x) - lam) * f x)
        rw [← mul_assoc]
        exact mul_nonneg (hc x) (hf x).le
      have heq : ∫ x, u (w x) * ((B (w x) - lam) * f x) ∂ν = eta * dΦe := by
        rw [← h10, ← integral_const_mul]
        refine integral_congr_ae (hg.mono fun x hx => ?_)
        simp only [hx]; ring
      rw [heq] at hge
      nlinarith
    · -- `η = 0`: then `w` is a.e. constant and `∫ u(w) f_e = 0`
      apply hzero
      have hB0 : ∀ᵐ x ∂ν, B (w x) = lam := by
        filter_upwards [hg] with x hx
        rw [hz, zero_mul] at hx
        have := (mul_eq_zero.1 hx).resolve_right (hf x).ne'
        linarith
      have : (ae ν).NeBot := ae_neBot.2 hν
      obtain ⟨x₀, hx₀⟩ := hB0.exists
      have hw : ∀ᵐ x ∂ν, w x = w x₀ := by
        filter_upwards [hB0] with x hx
        exact hBmono.injective (hx.trans hx₀.symm)
      have hw' : (fun x => u (w x) * fe x) =ᵐ[ν] fun x => u (w x₀) * fe x :=
        hw.mono fun x hx => by simp only [hx]
      have : ∫ x, u (w x) * fe x ∂ν = 0 := by
        rw [integral_congr_ae hw', integral_const_mul, hfe0, mul_zero]
      exfalso
      linarith

/-- **Footnote 105** (Tirole, p. 54). On `[Π̲, Π̄]` let `U = u ∘ w` have derivative `U' = u'(w)w'`
and let `F(·; e)` have density `f(·; e)`, with `F(Π̲; e) = 0`, `F(Π̄; e) = 1`. Integration by parts
gives `∫ u(w) f(·; e) - Φ(e) = -∫ u'(w)w' F(·; e) - Φ(e) + U(Π̄)`, the constant being independent of
`e`. If `U' ≥ 0` (`w' ≥ 0`), `F(Π; ·)` is convex for every `Π` (`F_ee ≥ 0`) and `Φ` is convex
(`Φ'' ≥ 0`), the manager's objective is concave in `e`. -/
theorem footnote_105 {a b : ℝ} (hab : a ≤ b) {U dU Φ : ℝ → ℝ} {F f : ℝ → ℝ → ℝ}
    (hU : ∀ x ∈ Set.uIcc a b, HasDerivAt U (dU x) x)
    (hF : ∀ e, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => F y e) (f x e) x)
    (hdUi : IntervalIntegrable dU volume a b) (hfi : ∀ e, IntervalIntegrable (fun x => f x e)
      volume a b)
    (hFa : ∀ e, F a e = 0) (hFb : ∀ e, F b e = 1)
    (hprodi : ∀ e, IntervalIntegrable (fun x => dU x * F x e) volume a b)
    (hdU : ∀ x ∈ Set.Icc a b, 0 ≤ dU x) (hFconv : ∀ x, ConvexOn ℝ Set.univ (F x))
    (hΦ : ConvexOn ℝ Set.univ Φ) :
    (∀ e, (∫ x in a..b, U x * f x e) - Φ e = -(∫ x in a..b, dU x * F x e) - Φ e + U b) ∧
      ConcaveOn ℝ Set.univ fun e => (∫ x in a..b, U x * f x e) - Φ e := by
  have hibp : ∀ e, (∫ x in a..b, U x * f x e) = U b - ∫ x in a..b, dU x * F x e := by
    intro e
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hU (hF e) hdUi (hfi e), hFa, hFb]
    ring
  have hid : ∀ e, (∫ x in a..b, U x * f x e) - Φ e = -(∫ x in a..b, dU x * F x e) - Φ e + U b := by
    intro e; rw [hibp]; ring
  refine ⟨hid, ?_⟩
  have hconc : ConcaveOn ℝ Set.univ fun e => -(∫ x in a..b, dU x * F x e) := by
    refine ⟨convex_univ, fun e₁ _ e₂ _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    have hmono : (∫ x in a..b, dU x * F x (s * e₁ + t * e₂)) ≤
        ∫ x in a..b, (s * (dU x * F x e₁) + t * (dU x * F x e₂)) := by
      refine intervalIntegral.integral_mono_on hab (hprodi _)
        (((hprodi e₁).const_mul s).add ((hprodi e₂).const_mul t)) fun x hx => ?_
      have := (hFconv x).2 (Set.mem_univ e₁) (Set.mem_univ e₂) hs ht hst
      simp only [smul_eq_mul] at this
      have := mul_le_mul_of_nonneg_left this (hdU x hx)
      linarith
    rw [intervalIntegral.integral_add ((hprodi e₁).const_mul s) ((hprodi e₂).const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    linarith
  have := (hconc.sub hΦ).add_const (U b)
  have heq : (fun e => (∫ x in a..b, U x * f x e) - Φ e) =
      (fun e => -(∫ x in a..b, dU x * F x e)) - Φ + fun _ => U b := by
    funext e
    simp only [Pi.add_apply, Pi.sub_apply]
    exact hid e
  rw [heq]
  exact this

/-- **Equation (14) ⟹ (13)** (Tirole, §3, p. 54). If `g(Π, s; e) = m(Π, e)n(Π, s)` with
`m > 0`, `n > 0`, then `g_e/g = m_e/m`; and the marginal density `f(Π; e) = m(Π, e)N(Π)` with
`N = ∫ n(Π, s) ds > 0` has `f_e/f = m_e/m`. Hence (13) holds: the wage depends only on `Π`.
(Stated at a fixed `(Π, s)`, as functions of `e`.) -/
theorem eq_14 {m : ℝ → ℝ} {dm e n N : ℝ} (hm : HasDerivAt m dm e) (hm0 : 0 < m e)
    (hn : 0 < n) (hN : 0 < N) :
    HasDerivAt (fun e' => m e' * n) (dm * n) e ∧ HasDerivAt (fun e' => m e' * N) (dm * N) e ∧
      dm * n / (m e * n) = dm * N / (m e * N) := by
  refine ⟨hm.mul_const n, hm.mul_const N, ?_⟩
  field_simp

/-- **Equation (13) ⟹ (14)** (Tirole, §3, p. 54): "equation 13, if integrated with respect to
`e`, is equivalent to the existence of two functions `m` and `n` such that `g = mn`". At a fixed
`(Π, s)`, if `g(e) > 0` and `f(e) > 0` are differentiable with `g'/g = f'/f` for every `e`, then
`g(e) = f(e) n` for a constant `n` (so (14) holds with `m = f`). Moreover (12'') and (12) give the
same wage iff (13) holds (for `η ≠ 0`). -/
theorem eq_13 {g f dg df : ℝ → ℝ} (hg : ∀ e, HasDerivAt g (dg e) e)
    (hf : ∀ e, HasDerivAt f (df e) e) (hg0 : ∀ e, 0 < g e) (hf0 : ∀ e, 0 < f e)
    (h13 : ∀ e, dg e / g e = df e / f e) :
    (∃ n, ∀ e, g e = f e * n) ∧
      ∀ lam eta e : ℝ, eta ≠ 0 → (lam + eta * (dg e / g e) = lam + eta * (df e / f e) ↔
        dg e / g e = df e / f e) := by
  refine ⟨?_, fun lam eta e heta => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  · have hq : ∀ e, HasDerivAt (fun e' => g e' / f e') 0 e := by
      intro e
      have := (hg e).div (hf e) (hf0 e).ne'
      convert this using 1
      have h := h13 e
      field_simp [(hg0 e).ne', (hf0 e).ne'] at h ⊢
      linarith
    have hconst := is_const_of_deriv_eq_zero (fun e => (hq e).differentiableAt)
      (fun e => (hq e).deriv)
    refine ⟨g 0 / f 0, fun e => ?_⟩
    have := hconst e 0
    field_simp [(hf0 e).ne', (hf0 0).ne'] at this ⊢
    linarith
  · have := add_left_cancel h
    exact mul_left_cancel₀ heta this

/-- **Claim** (Tirole, §3, p. 55). "Only when there are two possible profit levels, `Π₁` and
`Π₂`, does one necessarily have `0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`." Two profit levels `Π₁ < Π₂`, two
efforts with probabilities `x > y` of `Π₂` and disutilities `Φ > 0` and `0`, separable utility
`u(w) - Φ(e)` with `u` continuous, strictly increasing and strictly concave. Let `(w₁, w₂)`
minimize the expected wage among schemes satisfying the incentive and participation constraints
for high effort, and suppose inducing high effort is optimal for the shareholders (it does at
least as well as low effort at the cheapest wage `w_L`, `u(w_L) = U₀`). Then
`0 < (w₂ - w₁)/(Π₂ - Π₁) < 1`. -/
theorem claim_3_g {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ Set.univ u) {x y Φ U₀ P₁ P₂ wL w₁ w₂ : ℝ} (hy : 0 < y)
    (hxy : y < x) (hx1 : x < 1) (hΦ : 0 < Φ) (hP : P₁ < P₂) (hwL : u wL = U₀)
    (hIC : y * u w₂ + (1 - y) * u w₁ ≤ x * u w₂ + (1 - x) * u w₁ - Φ)
    (hPC : U₀ ≤ x * u w₂ + (1 - x) * u w₁ - Φ)
    (hmin : ∀ v₁ v₂, y * u v₂ + (1 - y) * u v₁ ≤ x * u v₂ + (1 - x) * u v₁ - Φ →
      U₀ ≤ x * u v₂ + (1 - x) * u v₁ - Φ → x * w₂ + (1 - x) * w₁ ≤ x * v₂ + (1 - x) * v₁)
    (hhigh : y * P₂ + (1 - y) * P₁ - wL ≤ x * (P₂ - w₂) + (1 - x) * (P₁ - w₁)) :
    0 < (w₂ - w₁) / (P₂ - P₁) ∧ (w₂ - w₁) / (P₂ - P₁) < 1 := by
  have hx0 : 0 < x := hy.trans hxy
  have hw : w₁ < w₂ := by
    by_contra h
    have := hmono.monotone (not_lt.mp h)
    nlinarith
  -- the incentive constraint binds
  have hbind : y * u w₂ + (1 - y) * u w₁ = x * u w₂ + (1 - x) * u w₁ - Φ := by
    by_contra hne
    have hslack := lt_of_le_of_ne hIC hne
    set Ubar := x * u w₂ + (1 - x) * u w₁ with hUbar
    have hlo : u w₁ ≤ Ubar := by
      have := hmono hw; rw [hUbar]; nlinarith
    have hhi : Ubar ≤ u w₂ := by
      have := hmono hw; rw [hUbar]; nlinarith
    obtain ⟨c, hc, huc⟩ := intermediate_value_Icc hw.le hcont.continuousOn ⟨hlo, hhi⟩
    have hjen : Ubar < u (x * w₂ + (1 - x) * w₁) := by
      have := hsc.2 (Set.mem_univ w₂) (Set.mem_univ w₁) hw.ne' hx0 (by linarith : 0 < 1 - x)
        (by ring)
      simpa [smul_eq_mul] using this
    have hcm : c < x * w₂ + (1 - x) * w₁ := by
      rw [← huc] at hjen; exact hmono.lt_iff_lt.1 hjen
    set G : ℝ → ℝ := fun t => x * u ((1 - t) * w₂ + t * c) + (1 - x) * u ((1 - t) * w₁ + t * c)
      - Φ - (y * u ((1 - t) * w₂ + t * c) + (1 - y) * u ((1 - t) * w₁ + t * c)) with hG
    have hGc : Continuous G := by simp only [hG]; fun_prop
    have hG0 : 0 < G 0 := by simp only [hG]; norm_num; linarith
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < G t ∧ t ∈ Set.Ioo (0 : ℝ) 1 :=
      ((hGc.continuousAt.eventually (lt_mem_nhds hG0)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT one_pos)
    obtain ⟨t, hGt, ht⟩ := hev.exists
    have hconc := hsc.concaveOn
    have hcv : ∀ w, (1 - t) * u w + t * u c ≤ u ((1 - t) * w + t * c) := by
      intro w
      have := hconc.2 (Set.mem_univ w) (Set.mem_univ c) (by linarith [ht.2] : 0 ≤ 1 - t)
        ht.1.le (by ring)
      simpa [smul_eq_mul] using this
    have hPCt : U₀ ≤ x * u ((1 - t) * w₂ + t * c) + (1 - x) * u ((1 - t) * w₁ + t * c) - Φ := by
      have a1 := mul_le_mul_of_nonneg_left (hcv w₂) hx0.le
      have a2 := mul_le_mul_of_nonneg_left (hcv w₁) (by linarith : (0 : ℝ) ≤ 1 - x)
      have : x * ((1 - t) * u w₂ + t * u c) + (1 - x) * ((1 - t) * u w₁ + t * u c) = Ubar := by
        rw [huc, hUbar]; ring
      linarith
    have hICt : y * u ((1 - t) * w₂ + t * c) + (1 - y) * u ((1 - t) * w₁ + t * c) ≤
        x * u ((1 - t) * w₂ + t * c) + (1 - x) * u ((1 - t) * w₁ + t * c) - Φ := by
      simp only [hG] at hGt; linarith
    have := hmin _ _ hICt hPCt
    have hcost : x * ((1 - t) * w₂ + t * c) + (1 - x) * ((1 - t) * w₁ + t * c) =
        (1 - t) * (x * w₂ + (1 - x) * w₁) + t * c := by ring
    rw [hcost] at this
    nlinarith [ht.1]
  -- the low-effort expected wage under the scheme exceeds `w_L` (Jensen)
  have hjen : y * u w₂ + (1 - y) * u w₁ < u (y * w₂ + (1 - y) * w₁) := by
    have := hsc.2 (Set.mem_univ w₂) (Set.mem_univ w₁) hw.ne' hy (by linarith : 0 < 1 - y)
      (by ring)
    simpa [smul_eq_mul] using this
  have hyw : wL < y * w₂ + (1 - y) * w₁ := by
    apply hmono.lt_iff_lt.1
    rw [hwL]; linarith
  have hd : 0 < P₂ - P₁ := by linarith
  constructor
  · exact div_pos (by linarith) hd
  · rw [div_lt_one hd]
    nlinarith

end TIO.TheoryOfTheFirm
