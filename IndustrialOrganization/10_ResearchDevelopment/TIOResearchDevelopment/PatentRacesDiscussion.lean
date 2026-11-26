/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOResearchDevelopment.PatentRaces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Patent races: choice of technology and risk

Tirole, §10.2.2 (pp. 396-399), §10.3 and §10.4 (pp. 399-401), footnotes 14-26, Exercise 10.6
and its Answer (p. 417).

* **The safe/risky example** (Dasgupta-Maskin, Klette-de Meza, p. 397). Discovery dates uniform
  on `[1, 2]` (safe) or `[0, 3]` (risky), payoff `v(4 − t)` to the first discoverer. The four
  race payoffs `4v/3`, `29v/18`, `23v/18`, `3v/2` and the monopolist's `5v/2` are computed as
  integrals; the risky technology is strictly dominant and imposes a negative externality
  (`claim_10_2_k`).
* **Footnote 15.** `t ↦ e^{−rt}` is strictly convex: a mean-preserving spread raises the
  discounted value; the R&D monopolist strictly prefers the risky technology once `r > 0`.
* **Exercise 10.6 (i).** For densities differentiable in `t` with `f − (T − t)f_t ≥ 0`, firm 1's
  payoff is antitone in the rival's risk parameter (integration by parts, the Answer's identity
  in difference form), strictly under strict conditions; a smooth increasing-risk family
  (`exercise_10_6_i_instance`).
* **Exercise 10.6 (ii).** At a symmetric equilibrium both firms gain from a slight symmetric
  reduction of `ρ` (`exercise_10_6_ii_local`); the cooperative choice is at most the competitive
  one, given a STRICT decrease in the rival's `ρ` (`exercise_10_6_ii`), with a concrete
  equilibrium of a smooth family (`exercise_10_6_ii_instance`: `ρ̃ = 14/307 < ρ* = 1/10`) and
  a counterexample with only the weak decrease (`exercise_10_6_ii_weak_fails`).

Departures (see the corrections file): the Answer's derivative identity is proved in difference
form (no differentiation under the integral sign); mean preservation is not needed for (i);
(ii) needs the strict version of (i); the remark "as is the case for the uniform distribution"
is valid only for densities with no upward jump inside `(0, T)` (see the corrections file).
-/

namespace TIO.ResearchDevelopment

/-! ### Polynomial integrals -/

/-- `∫ₐᵇ (c₀ + c₁t + ⋯ + c₆t⁶) dt`. -/
theorem rk_poly_integral (c₀ c₁ c₂ c₃ c₄ c₅ c₆ a b : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
        c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5 + c₅ * (b ^ 6 - a ^ 6) / 6 +
          c₆ * (b ^ 7 - a ^ 7) / 7 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => c₀ * x + c₁ * x ^ 2 / 2 +
      c₂ * x ^ 3 / 3 + c₃ * x ^ 4 / 4 + c₄ * x ^ 5 / 5 + c₅ * x ^ 6 / 6 + c₆ * x ^ 7 / 7)
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5 + c₆ * x ^ 6) x := by
    intro x _
    have e := ((((((((hasDerivAt_id' x).const_mul c₀).add
      (((hasDerivAt_pow 2 x).const_mul c₁).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul c₂).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul c₃).div_const 4)).add
      (((hasDerivAt_pow 5 x).const_mul c₄).div_const 5)).add
      (((hasDerivAt_pow 6 x).const_mul c₅).div_const 6)).add
      (((hasDerivAt_pow 7 x).const_mul c₆).div_const 7))
    convert e using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 +
      c₅ * t ^ 5 + c₆ * t ^ 6).intervalIntegrable a b)]
  ring

/-! ### The safe/risky example (p. 397) -/

/-- The uniform CDF on `[a, b]`: `min 1 ((t − a)/(b − a))` clipped at `0`. -/
noncomputable def rkUCdf (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

theorem rk_ucdf_cont (a b : ℝ) : Continuous (rkUCdf a b) := by
  unfold rkUCdf
  fun_prop

theorem rk_ucdf_lo {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : rkUCdf a b t = 0 := by
  unfold rkUCdf
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left this]

theorem rk_ucdf_mid {a b t : ℝ} (hab : a < b) (ht₁ : a ≤ t) (ht₂ : t ≤ b) :
    rkUCdf a b t = (t - a) / (b - a) := by
  unfold rkUCdf
  have h1 : (t - a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  rw [min_eq_right h1, max_eq_right h0]

theorem rk_ucdf_hi {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : rkUCdf a b t = 1 := by
  unfold rkUCdf
  have h1 : 1 ≤ (t - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- Expected payoff, in the example of p. 397, of a firm whose discovery date is uniform on
`[a₁, b₁]` against a rival uniform on `[a₂, b₂]` (independent; the first discoverer gets
`v(4 − t)`, the discovery being superseded at date 4; ties have probability zero):
`∫_{a₁}^{b₁} v(4 − t)/(b₁ − a₁) · (1 − F₂(t)) dt`. -/
noncomputable def rkExPay (v a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  ∫ t in a₁..b₁, v * (4 - t) / (b₁ - a₁) * (1 - rkUCdf a₂ b₂ t)

/-- The R&D monopolist's expected profit with a uniform discovery date on `[a, b]`. -/
noncomputable def rkExMono (v a b : ℝ) : ℝ := ∫ t in a..b, v * (4 - t) / (b - a)

theorem rk_ex_cont (v a₁ b₁ a₂ b₂ : ℝ) :
    Continuous fun t => v * (4 - t) / (b₁ - a₁) * (1 - rkUCdf a₂ b₂ t) := by
  have := rk_ucdf_cont a₂ b₂
  fun_prop

theorem rk_ex_SS (v : ℝ) : rkExPay v 1 2 1 2 = 4 / 3 * v := by
  unfold rkExPay
  rw [intervalIntegral.integral_congr (g := fun t => 8 * v + (-6 * v) * t + v * t ^ 2 +
    0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) ht.1 ht.2]
      ring), rk_poly_integral]
  ring

theorem rk_ex_SR (v : ℝ) : rkExPay v 1 2 0 3 = 23 / 18 * v := by
  unfold rkExPay
  rw [intervalIntegral.integral_congr (g := fun t => 4 * v + (-7 / 3 * v) * t + v / 3 * t ^ 2 +
    0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])]
      ring), rk_poly_integral]
  ring

theorem rk_ex_RR (v : ℝ) : rkExPay v 0 3 0 3 = 3 / 2 * v := by
  unfold rkExPay
  rw [intervalIntegral.integral_congr (g := fun t => 4 / 3 * v + (-7 / 9 * v) * t +
    v / 9 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) ht.1 ht.2]
      ring), rk_poly_integral]
  ring

theorem rk_ex_RS (v : ℝ) : rkExPay v 0 3 1 2 = 29 / 18 * v := by
  unfold rkExPay
  have hi := fun a b => (rk_ex_cont v 0 3 1 2).intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 3),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 1 2) (hi 2 3)]
  rw [intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun t => 4 / 3 * v +
    (-1 / 3 * v) * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_lo (by norm_num) ht.2]
      ring), rk_poly_integral]
  rw [intervalIntegral.integral_congr (a := 1) (b := 2) (g := fun t => 8 / 3 * v + (-2 * v) * t +
    v / 3 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_mid (by norm_num) ht.1 ht.2]
      ring), rk_poly_integral]
  rw [intervalIntegral.integral_congr (a := 2) (b := 3) (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp only
      rw [rk_ucdf_hi (by norm_num) ht.1]
      ring), intervalIntegral.integral_zero]
  ring

theorem rk_ex_mono (v a b : ℝ) (hab : a < b) : rkExMono v a b = v * (4 - (a + b) / 2) := by
  unfold rkExMono
  rw [intervalIntegral.integral_congr (g := fun t => 4 * v / (b - a) + (-v / (b - a)) * t +
    0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by
      simp only
      ring), rk_poly_integral]
  have : b - a ≠ 0 := by linarith
  field_simp
  ring

/-- **Claim** (Tirole, §10.2.2.1, p. 397; Dasgupta-Maskin, Klette-de Meza). Safe technology:
discovery date uniform on `[1, 2]`; risky: uniform on `[0, 3]`; no discounting, payoff
`v(4 − t)`, `v > 0`. (i) An R&D monopolist is indifferent: expected profit `2.5v` with either.
(ii) In the race the payoffs (row: own technology, column: rival's) are `SS = 4v/3`,
`SR = 23v/18`, `RS = 29v/18`, `RR = 3v/2`, so the risky technology is strictly dominant ("rivals
in a patent race will choose the risky one") and (iii) a switch to the risky technology lowers
the rival's payoff (the negative externality). -/
theorem claim_10_2_k {v : ℝ} (hv : 0 < v) :
    (rkExMono v 1 2 = 5 / 2 * v ∧ rkExMono v 0 3 = 5 / 2 * v) ∧
      (rkExPay v 1 2 1 2 = 4 / 3 * v ∧ rkExPay v 1 2 0 3 = 23 / 18 * v ∧
        rkExPay v 0 3 1 2 = 29 / 18 * v ∧ rkExPay v 0 3 0 3 = 3 / 2 * v) ∧
      (rkExPay v 1 2 1 2 < rkExPay v 0 3 1 2 ∧ rkExPay v 1 2 0 3 < rkExPay v 0 3 0 3) ∧
      (rkExPay v 1 2 0 3 < rkExPay v 1 2 1 2 ∧ rkExPay v 0 3 0 3 < rkExPay v 0 3 1 2) := by
  rw [rk_ex_mono v 1 2 (by norm_num), rk_ex_mono v 0 3 (by norm_num), rk_ex_SS, rk_ex_SR,
    rk_ex_RS, rk_ex_RR]
  refine ⟨⟨by ring, by ring⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Remark on the example (Tirole, p. 397): with both firms risky, each earns `3v/2 > 4v/3`, its
payoff with both safe; by itself the example exhibits dominance and the externality, not a
socially excessive choice of risk (that is Exercise 10.6 (ii)). -/
theorem claim_10_2_k_pareto {v : ℝ} (hv : 0 < v) : rkExPay v 1 2 1 2 < rkExPay v 0 3 0 3 := by
  rw [rk_ex_SS, rk_ex_RR]; linarith

/-- **Footnote 15** (Tirole, p. 397). Under discounting at `r ≠ 0` the objective `e^{−rt}` is
strictly convex in the discovery date: (i) every two-point mean-preserving spread strictly
raises its expectation; (ii) with `r > 0`, the R&D monopolist of the example (value
proportional to `e^{−rt}`) strictly prefers the risky uniform `[0, 3]` to the safe `[1, 2]`. -/
theorem footnote_10_15 {r : ℝ} (hr : r ≠ 0) :
    (∀ s t θ : ℝ, s ≠ t → 0 < θ → θ < 1 →
      Real.exp (-r * (θ * s + (1 - θ) * t)) <
        θ * Real.exp (-r * s) + (1 - θ) * Real.exp (-r * t)) ∧
      (0 < r → ∫ t in (1 : ℝ)..2, Real.exp (-r * t) <
        (∫ t in (0 : ℝ)..3, Real.exp (-r * t)) / 3) := by
  refine ⟨fun s t θ hst hθ0 hθ1 => ?_, fun hr0 => ?_⟩
  · have hne : -r * s ≠ -r * t := by
      intro h; apply hst; have := mul_left_cancel₀ (neg_ne_zero.2 hr) h; exact this
    have := strictConvexOn_exp.2 (Set.mem_univ (-r * s)) (Set.mem_univ (-r * t)) hne hθ0
      (by linarith : 0 < 1 - θ) (by ring)
    simp only [smul_eq_mul] at this
    rw [show -r * (θ * s + (1 - θ) * t) = θ * (-r * s) + (1 - θ) * (-r * t) by ring]
    exact this
  · have hf : ∀ a b : ℝ, ∫ t in a..b, Real.exp (-r * t) =
        (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
      intro a b
      have := TIO.EntryAccommodationExit.pvFlow_eq hr a b 1
      unfold TIO.EntryAccommodationExit.pvFlow at this
      simpa using this
    rw [hf, hf]
    set q := Real.exp (-r) with hq
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have e2 : Real.exp (-r * 2) = q ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (-r * 3) = q ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
    have e1 : Real.exp (-r * 1) = q := by rw [mul_one]
    have e0 : Real.exp (-r * 0) = 1 := by rw [mul_zero, Real.exp_zero]
    rw [e0, e1, e2, e3, div_div, div_lt_div_iff₀ hr0 (by positivity)]
    nlinarith [mul_pos (pow_pos (sub_pos.2 hq1) 3) hr0]

/-! ### §10.2.2.2 Experience in patent races (pp. 398-399) -/

/-- **Model** (Tirole, §10.2.2.2, p. 398). With experience `ω(t)` and hazard `h(ω(t))` (a
continuous function of time `λ(t)`), the probability `S(t)` of no discovery by `t` solves
`S' = −λ S`, `S(0) = 1`; its unique solution is `S(t) = exp(−∫₀ᵗ λ)`. -/
theorem claim_10_2_experience {lam : ℝ → ℝ} (hlam : Continuous lam) (S : ℝ → ℝ)
    (hS : ∀ t, HasDerivAt S (-lam t * S t) t) (hS0 : S 0 = 1) (t : ℝ) :
    S t = Real.exp (-∫ s in (0 : ℝ)..t, lam s) := by
  set Λ := fun u => ∫ s in (0 : ℝ)..u, lam s with hΛ
  have hΛd : ∀ u, HasDerivAt Λ (lam u) u := fun u =>
    (hlam.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hg : ∀ u, HasDerivAt (fun u => S u * Real.exp (Λ u)) 0 u := by
    intro u
    have he : HasDerivAt (fun u => Real.exp (Λ u)) (Real.exp (Λ u) * lam u) u :=
      (hΛd u).exp
    convert (hS u).mul he using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) t 0
  simp only [hS0, hΛ, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hc
  rw [Real.exp_neg]
  have hpos : Real.exp (∫ s in (0 : ℝ)..t, lam s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  exact hc

/-- **Claim** (Tirole, §10.2.2.2, p. 399, Fudenberg et al. 1983). Accumulating 0, 1 or 2 units
of experience per period costs `0`, `c₁`, `c₂` with `c₂ > 2c₁`; absent impatience an R&D
monopolist prefers one unit per period: reaching `2k` units (`k ≥ 1`) at one unit per period
costs `2k c₁ < k c₂`, the cost at two units per period. -/
theorem claim_10_2_n_monopoly_pace {c₁ c₂ : ℝ} (hc : 2 * c₁ < c₂) {k : ℕ} (hk : 1 ≤ k) :
    (2 * k : ℝ) * c₁ < k * c₂ := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Footnote 24** (Tirole, p. 400), in a bargaining model of our choice. If licensing splits
the surplus `S` by the symmetric Nash bargaining solution with status-quo (no-licensing) payoffs
`dL` (licensor) and `dl` (licensee), the licensor gets `dL + (S − dL − dl)/2`, which strictly
decreases with the licensee's status-quo payoff: spillovers that raise `dl` reduce the
licensor's payoff even when licensing occurs. -/
theorem footnote_10_24 (S dL : ℝ) : StrictAnti fun dl : ℝ => dL + (S - dL - dl) / 2 := by
  intro a b hab
  simp only
  linarith

/-! ### Exercise 10.6 (p. 397; Answer p. 417) -/

/-- Firm 1's payoff in Exercise 10.6 (Answer, p. 417):
`Π¹(ρ₁, ρ₂) = ∫₀ᵀ v(T − t) f(t, ρ₁)[1 − F(t, ρ₂)] dt − C(ρ₁)`, for a family of discovery-date
distributions `F(t, ρ)` with densities `f(t, ρ)` (zero interest rate, obsolescence at `T`). -/
noncomputable def rkPayoff (T v : ℝ) (f F : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, v * (T - t) * f t ρ₁ * (1 - F t ρ₂)) - C ρ₁

/-- The Answer's integration by parts, in difference form. Let `G(τ) = ∫₀^τ [F(t,ρ₂') −
F(t,ρ₂)] dt`. If `f(·, ρ₁)` has derivative `f_t` on `[0, T]` (continuous there) and each
`F(·, ρ)` is continuous, then
`Π¹(ρ₁, ρ₂') − Π¹(ρ₁, ρ₂) = −∫₀ᵀ v [f − (T − t) f_t] G(t) dt`. -/
theorem rk_ibp {T v : ℝ} (hT : 0 ≤ T) {f F : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {ft : ℝ → ℝ} {ρ₁ : ℝ}
    (hF : ∀ ρ, Continuous fun t => F t ρ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => f t ρ₁) (ft t) t)
    (hft : ContinuousOn ft (Set.Icc 0 T)) (ρ₂ ρ₂' : ℝ) :
    rkPayoff T v f F C ρ₁ ρ₂' - rkPayoff T v f F C ρ₁ ρ₂ =
      -∫ t in (0 : ℝ)..T, v * (f t ρ₁ - (T - t) * ft t) *
        ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) := by
  have hI : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hfc : ContinuousOn (fun t => f t ρ₁) (Set.Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hΔ : Continuous fun t => F t ρ₂' - F t ρ₂ := (hF ρ₂').sub (hF ρ₂)
  have hu : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t => v * (T - t) * f t ρ₁)
      (v * (-f t ρ₁ + (T - t) * ft t)) t := by
    intro t ht
    rw [hI] at ht
    have := (((hasDerivAt_id' t).const_sub T).const_mul v).mul (hf t ht)
    exact this.congr_deriv (by ring)
  have hG : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂))
      (F t ρ₂' - F t ρ₂) t := fun t _ => (hΔ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hu' : IntervalIntegrable (fun t => v * (-f t ρ₁ + (T - t) * ft t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact continuousOn_const.mul ((hfc.neg).add ((continuousOn_const.sub continuousOn_id).mul hft))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hG hu'
    (hΔ.intervalIntegrable 0 T)
  simp only [sub_self, mul_zero, zero_mul, intervalIntegral.integral_same, sub_zero,
    zero_sub] at hibp
  have hA : ∀ ρ, IntervalIntegrable (fun t => v * (T - t) * f t ρ₁ * (1 - F t ρ))
      MeasureTheory.volume 0 T := by
    intro ρ
    apply ContinuousOn.intervalIntegrable
    rw [hI]
    exact ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hfc).mul
      (continuousOn_const.sub (hF ρ).continuousOn)
  unfold rkPayoff
  rw [sub_sub_sub_cancel_right, ← intervalIntegral.integral_sub (hA ρ₂') (hA ρ₂)]
  have hcongr : (∫ t in (0 : ℝ)..T, (v * (T - t) * f t ρ₁ * (1 - F t ρ₂') -
      v * (T - t) * f t ρ₁ * (1 - F t ρ₂))) =
      -∫ t in (0 : ℝ)..T, v * (T - t) * f t ρ₁ * (F t ρ₂' - F t ρ₂) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    ring
  rw [hcongr, hibp, neg_neg, ← intervalIntegral.integral_neg]
  congr 1
  funext t
  ring

/-- `G(τ) = ∫₀^τ [F(t,ρ₂') − F(t,ρ₂)] dt ≥ 0` for `ρ₂ ≤ ρ₂'` when `d/dρ ∫₀^τ F(t,ρ) dt ≥ 0`. -/
theorem rk_G_nonneg {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} (hF : ∀ ρ, Continuous fun t => F t ρ)
    {τ : ℝ} (hRS : ∀ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ) (D τ ρ) ρ)
    (hD : ∀ ρ, 0 ≤ D τ ρ) {ρ₂ ρ₂' : ℝ} (h : ρ₂ ≤ ρ₂') :
    0 ≤ ∫ s in (0 : ℝ)..τ, (F s ρ₂' - F s ρ₂) := by
  have hmono : Monotone fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ :=
    monotone_of_deriv_nonneg (fun ρ => (hRS ρ).differentiableAt)
      (fun ρ => by rw [(hRS ρ).deriv]; exact hD ρ)
  rw [intervalIntegral.integral_sub ((hF ρ₂').intervalIntegrable 0 τ)
    ((hF ρ₂).intervalIntegrable 0 τ)]
  exact sub_nonneg.2 (hmono h)

/-- **Exercise 10.6 (i)** (Tirole, p. 397; Answer p. 417). Two firms; `F(t, ρ)` continuous in
`t`, `ρ` a parameter of increasing risk: `d/dρ ∫₀^τ F(t, ρ) dt ≥ 0` for all `τ ∈ [0, T]` (mean
preservation is not needed). If firm 1's density `f(·, ρ₁)` is differentiable on `[0, T]` with
continuous derivative `f_t` and `f − (T − t) f_t ≥ 0`, and `v ≥ 0`, then an increase in `ρ₂`
hurts firm 1: `ρ₂ ≤ ρ₂' ⇒ Π¹(ρ₁, ρ₂') ≤ Π¹(ρ₁, ρ₂)`. -/
theorem exercise_10_6_i {T v : ℝ} (hT : 0 ≤ T) (hv : 0 ≤ v) {f F : ℝ → ℝ → ℝ} {C : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ} {ft : ℝ → ℝ} {ρ₁ : ℝ} (hF : ∀ ρ, Continuous fun t => F t ρ)
    (hRS : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ) (D τ ρ) ρ)
    (hD : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, 0 ≤ D τ ρ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => f t ρ₁) (ft t) t)
    (hft : ContinuousOn ft (Set.Icc 0 T))
    (hcond : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t ρ₁ - (T - t) * ft t) {ρ₂ ρ₂' : ℝ} (h : ρ₂ ≤ ρ₂') :
    rkPayoff T v f F C ρ₁ ρ₂' ≤ rkPayoff T v f F C ρ₁ ρ₂ := by
  have := rk_ibp (v := v) (C := C) hT hF hf hft ρ₂ ρ₂'
  have hint : 0 ≤ ∫ t in (0 : ℝ)..T, v * (f t ρ₁ - (T - t) * ft t) *
      ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) := by
    refine intervalIntegral.integral_nonneg hT fun t ht => ?_
    exact mul_nonneg (mul_nonneg hv (hcond t ht))
      (rk_G_nonneg hF (hRS t ht) (hD t ht) h)
  linarith

/-- **Exercise 10.6 (i)**, strict version (needed in (ii)). If moreover `v > 0`,
`f − (T − t)f_t > 0` on `(0, T)` and the rival's increase in risk is strict somewhere
(`∫₀^τ F(t, ρ₂) < ∫₀^τ F(t, ρ₂')` for some `τ ∈ (0, T)`), firm 1 is strictly hurt. -/
theorem exercise_10_6_i_strict {T v : ℝ} (hT : 0 < T) (hv : 0 < v) {f F : ℝ → ℝ → ℝ}
    {C : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {ft : ℝ → ℝ} {ρ₁ : ℝ} (hF : ∀ ρ, Continuous fun t => F t ρ)
    (hRS : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, F t ρ) (D τ ρ) ρ)
    (hD : ∀ τ ∈ Set.Icc 0 T, ∀ ρ, 0 ≤ D τ ρ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun t => f t ρ₁) (ft t) t)
    (hft : ContinuousOn ft (Set.Icc 0 T))
    (hcond : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t ρ₁ - (T - t) * ft t)
    (hcond' : ∀ t ∈ Set.Ioo 0 T, 0 < f t ρ₁ - (T - t) * ft t) {ρ₂ ρ₂' : ℝ} (h : ρ₂ ≤ ρ₂')
    (hstrict : ∃ τ ∈ Set.Ioo 0 T, ∫ t in (0 : ℝ)..τ, F t ρ₂ < ∫ t in (0 : ℝ)..τ, F t ρ₂') :
    rkPayoff T v f F C ρ₁ ρ₂' < rkPayoff T v f F C ρ₁ ρ₂ := by
  have := rk_ibp (v := v) (C := C) hT.le hF hf hft ρ₂ ρ₂'
  have hfc : ContinuousOn (fun t => f t ρ₁) (Set.Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hΔ : Continuous fun t => F t ρ₂' - F t ρ₂ := (hF ρ₂').sub (hF ρ₂)
  have hGc : Continuous fun t => ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) :=
    continuous_iff_continuousAt.2 fun t =>
      (hΔ.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  obtain ⟨τ, hτ, hlt⟩ := hstrict
  have hint : 0 < ∫ t in (0 : ℝ)..T, v * (f t ρ₁ - (T - t) * ft t) *
      ∫ s in (0 : ℝ)..t, (F s ρ₂' - F s ρ₂) := by
    refine intervalIntegral.integral_pos hT ?_ (fun t ht => ?_) ⟨τ, Set.Ioo_subset_Icc_self hτ, ?_⟩
    · exact (continuousOn_const.mul (hfc.sub ((continuousOn_const.sub continuousOn_id).mul
        hft))).mul hGc.continuousOn
    · have ht' : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
      exact mul_nonneg (mul_nonneg hv.le (hcond t ht'))
        (rk_G_nonneg hF (hRS t ht') (hD t ht') h)
    · have hG : 0 < ∫ s in (0 : ℝ)..τ, (F s ρ₂' - F s ρ₂) := by
        rw [intervalIntegral.integral_sub ((hF ρ₂').intervalIntegrable 0 τ)
          ((hF ρ₂).intervalIntegrable 0 τ)]
        linarith
      exact mul_pos (mul_pos hv (hcond' τ hτ)) hG
  linarith

/-- The smooth increasing-risk family used for the instances: `T = 3`,
`F(t, ρ) = t/3 + ρ g(t)` with `g(t) = t(3 − t)(3/2 − t)`, density `f(t, ρ) = 1/3 + ρ g'(t)`.
For `ρ ∈ [−2/27, 4/27]` these are distributions on `[0, 3]` (`f ≥ 0`, `F(0) = 0`, `F(3) = 1`). -/
noncomputable def rkSmoothF (t ρ : ℝ) : ℝ := t / 3 + ρ * (9 / 2 * t - 9 / 2 * t ^ 2 + t ^ 3)

/-- Density of `rkSmoothF`. -/
noncomputable def rkSmoothf (t ρ : ℝ) : ℝ := 1 / 3 + ρ * (9 / 2 - 9 * t + 3 * t ^ 2)

theorem rk_smooth_intF (τ ρ : ℝ) :
    ∫ t in (0 : ℝ)..τ, rkSmoothF t ρ = τ ^ 2 / 6 + ρ * (τ ^ 2 * (3 - τ) ^ 2 / 4) := by
  unfold rkSmoothF
  rw [intervalIntegral.integral_congr (g := fun t => 0 + (1 / 3 + ρ * (9 / 2)) * t +
    (ρ * (-9 / 2)) * t ^ 2 + ρ * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by
      simp only
      ring), rk_poly_integral]
  ring

/-- **Exercise 10.6**, instance of the assumptions (Tirole, p. 397). The family `rkSmoothF`
has `F(3, ρ) = 1`, is mean-preserving (`d/dρ ∫₀³ F = 0`) with increasing risk
(`d/dρ ∫₀^τ F = τ²(3 − τ)²/4 ≥ 0`, strictly inside `(0, 3)`), its density is `≥ 0` for
`ρ ∈ [−2/27, 4/27]`, and at `ρ₁ = 0` (uniform on `[0, 3]`, `f − (T − t)f_t = 1/3`) firm 1's
payoff is strictly decreasing in `ρ₂` by `exercise_10_6_i_strict`. -/
theorem exercise_10_6_i_instance (v : ℝ) (hv : 0 < v) (C : ℝ → ℝ) :
    (∀ ρ, rkSmoothF 3 ρ = 1) ∧
      (∀ τ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, rkSmoothF t ρ)
        (τ ^ 2 * (3 - τ) ^ 2 / 4) ρ) ∧
      (∀ ρ, -2 / 27 ≤ ρ → ρ ≤ 4 / 27 → ∀ t ∈ Set.Icc (0 : ℝ) 3, 0 ≤ rkSmoothf t ρ) ∧
      StrictAnti fun ρ₂ => rkPayoff 3 v rkSmoothf rkSmoothF C 0 ρ₂ := by
  have hderiv : ∀ τ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, rkSmoothF t ρ)
      (τ ^ 2 * (3 - τ) ^ 2 / 4) ρ := by
    intro τ ρ
    simp_rw [rk_smooth_intF]
    simpa using ((hasDerivAt_id' ρ).mul_const (τ ^ 2 * (3 - τ) ^ 2 / 4)).const_add (τ ^ 2 / 6)
  refine ⟨fun ρ => by unfold rkSmoothF; ring, hderiv, fun ρ h1 h2 t ht => ?_, ?_⟩
  · unfold rkSmoothf
    have hg1 : -9 / 4 ≤ 9 / 2 - 9 * t + 3 * t ^ 2 := by nlinarith [sq_nonneg (t - 3 / 2)]
    have hg2 : 9 / 2 - 9 * t + 3 * t ^ 2 ≤ 9 / 2 := by nlinarith [ht.1, ht.2]
    nlinarith
  · intro ρ₂ ρ₂' hlt
    have hF : ∀ ρ, Continuous fun t => rkSmoothF t ρ := fun ρ => by unfold rkSmoothF; fun_prop
    refine exercise_10_6_i_strict (D := fun τ _ => τ ^ 2 * (3 - τ) ^ 2 / 4) (ft := fun _ => 0)
      (by norm_num) hv hF (fun τ _ ρ => hderiv τ ρ) (fun τ _ _ => by positivity)
      (fun t _ => ?_) continuousOn_const (fun t _ => ?_) (fun t _ => ?_) hlt.le
      ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · unfold rkSmoothf
      simpa using hasDerivAt_const t (1 / 3 : ℝ)
    · unfold rkSmoothf; norm_num
    · unfold rkSmoothf; norm_num
    · rw [rk_smooth_intF, rk_smooth_intF]
      nlinarith

/-! #### The uniform remark of Exercise 10.6 (i) -/

/-- The uniform density on `(a, b]`. -/
noncomputable def rkUDens (a b t : ℝ) : ℝ := if a < t ∧ t ≤ b then 1 / (b - a) else 0

/-- Counterexample family: `F(t, ρ) = (1 − ρ) U(t) + ρ W(t)` with `U` uniform on `[1, 3]` and
`W = (1/5) U[0, 1] + (4/5) U[7/4, 3]` (a mean-preserving spread of `U`). -/
noncomputable def rkCeF (t ρ : ℝ) : ℝ :=
  (1 - ρ) * rkUCdf 1 3 t + ρ * (1 / 5 * rkUCdf 0 1 t + 4 / 5 * rkUCdf (7 / 4) 3 t)

/-- Densities of `rkCeF`. -/
noncomputable def rkCef (t ρ : ℝ) : ℝ :=
  (1 - ρ) * rkUDens 1 3 t + ρ * (1 / 5 * rkUDens 0 1 t + 4 / 5 * rkUDens (7 / 4) 3 t)

/-- `G(τ) = d/dρ ∫₀^τ F(t, ρ) dt` for the counterexample family. -/
noncomputable def rkCeG (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, ((1 / 5 * rkUCdf 0 1 t + 4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t)

theorem rk_udens_in {a b t : ℝ} (h1 : a < t) (h2 : t ≤ b) : rkUDens a b t = 1 / (b - a) := by
  simp [rkUDens, h1, h2]

theorem rk_udens_out {a b t : ℝ} (h : t ≤ a ∨ b < t) : rkUDens a b t = 0 := by
  rcases h with h | h
  · simp [rkUDens, not_lt.2 h]
  · simp [rkUDens, not_le.2 h]

theorem rk_cef_zero (t : ℝ) : rkCef t 0 = rkUDens 1 3 t := by
  unfold rkCef; ring

theorem rk_ucdf_mono {a b : ℝ} (hab : a < b) : Monotone (rkUCdf a b) := by
  intro s t hst
  unfold rkUCdf
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith)
    (by linarith)))

/-- A piecewise integrand agreeing on `Ι a b` with a continuous `k`. -/
theorem rk_piece {g k : ℝ → ℝ} {a b : ℝ} (hk : Continuous k) (h : Set.EqOn k g (Set.uIoc a b)) :
    IntervalIntegrable g MeasureTheory.volume a b ∧ ∫ t in a..b, g t = ∫ t in a..b, k t :=
  ⟨IntervalIntegrable.congr h (hk.intervalIntegrable a b),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ ht => (h ht).symm)⟩

theorem rk_ceG_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 4) : 0 ≤ rkCeG τ ∧ rkCeG 4 = 0 := by
  have hc : Continuous fun t : ℝ => (1 / 5 * rkUCdf 0 1 t + 4 / 5 * rkUCdf (7 / 4) 3 t) -
      rkUCdf 1 3 t := by
    have := rk_ucdf_cont 0 1; have := rk_ucdf_cont (7 / 4) 3; have := rk_ucdf_cont 1 3
    fun_prop
  have hi := fun a b => hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  -- the four pieces, with a variable upper limit
  have P0 : ∀ u, 0 ≤ u → u ≤ 1 → ∫ t in (0 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) = u ^ 2 / 10 := by
    intro u hu0 hu1
    rw [intervalIntegral.integral_congr (g := fun t => 0 + 1 / 5 * t + 0 * t ^ 2 + 0 * t ^ 3 +
      0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_mid (by norm_num) ht.1 (by linarith [ht.2]), rk_ucdf_lo (by norm_num)
          (by linarith [ht.2]), rk_ucdf_lo (by norm_num) (by linarith [ht.2])]
        ring), rk_poly_integral]
    ring
  have P1 : ∀ u, 1 ≤ u → u ≤ 7 / 4 → ∫ t in (1 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) = 7 / 10 * (u - 1) - (u ^ 2 - 1) / 4 := by
    intro u hu0 hu1
    rw [intervalIntegral.integral_congr (g := fun t => 7 / 10 + (-1 / 2) * t + 0 * t ^ 2 +
      0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_hi (by norm_num) ht.1, rk_ucdf_lo (by norm_num) (by linarith [ht.2]),
          rk_ucdf_mid (by norm_num) ht.1 (by linarith [ht.2])]
        ring), rk_poly_integral]
    ring
  have P2 : ∀ u, 7 / 4 ≤ u → u ≤ 3 → ∫ t in (7 / 4 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) =
        -21 / 50 * (u - 7 / 4) + 7 / 100 * (u ^ 2 - 49 / 16) := by
    intro u hu0 hu1
    rw [intervalIntegral.integral_congr (g := fun t => -21 / 50 + 7 / 50 * t + 0 * t ^ 2 +
      0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_hi (by norm_num) (by linarith [ht.1]),
          rk_ucdf_mid (by norm_num) ht.1 (by linarith [ht.2]),
          rk_ucdf_mid (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])]
        ring), rk_poly_integral]
    ring
  have P3 : ∀ u, 3 ≤ u → ∫ t in (3 : ℝ)..u, ((1 / 5 * rkUCdf 0 1 t +
      4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t) = 0 := by
    intro u hu0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
        rw [Set.uIcc_of_le hu0] at ht
        simp only
        rw [rk_ucdf_hi (by norm_num) (by linarith [ht.1]),
          rk_ucdf_hi (by norm_num) (by linarith [ht.1]), rk_ucdf_hi (by norm_num) ht.1]
        ring), intervalIntegral.integral_zero]
  have G4 : rkCeG 4 = 0 := by
    unfold rkCeG
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 4),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 1 (7 / 4)) (hi (7 / 4) 4),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (7 / 4) 3) (hi 3 4),
      P0 1 (by norm_num) le_rfl, P1 (7 / 4) (by norm_num) le_rfl, P2 3 (by norm_num) le_rfl,
      P3 4 (by norm_num)]
    norm_num
  refine ⟨?_, G4⟩
  obtain ⟨h0, h4⟩ := hτ
  unfold rkCeG
  rcases le_total τ 1 with h1 | h1
  · rw [P0 τ h0 h1]; positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 τ),
    P0 1 (by norm_num) le_rfl]
  rcases le_total τ (7 / 4) with h2 | h2
  · rw [P1 τ h1 h2]; nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 (7 / 4)) (hi (7 / 4) τ),
    P1 (7 / 4) (by norm_num) le_rfl]
  rcases le_total τ 3 with h3 | h3
  · rw [P2 τ h2 h3]; nlinarith [sq_nonneg (τ - 3)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (7 / 4) 3) (hi 3 τ),
    P2 3 (by norm_num) le_rfl, P3 τ h3]
  norm_num

/-- Firm 1's payoff at `ρ₁ = 0` (uniform on `[1, 3]`) against the counterexample family:
`Π¹(0, ρ₂) = v(7/6 + (19/240)ρ₂) − C(0)`. -/
theorem rk_ce_payoff (v : ℝ) (C : ℝ → ℝ) (ρ : ℝ) :
    rkPayoff 4 v rkCef rkCeF C 0 ρ = v * (7 / 6 + 19 / 240 * ρ) - C 0 := by
  unfold rkPayoff
  congr 1
  set g := fun t : ℝ => v * (4 - t) * rkCef t 0 * (1 - rkCeF t ρ) with hg
  have Q0 := rk_piece (g := g) (a := 0) (b := 1) (continuous_const (y := (0 : ℝ)))
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_out (Or.inl ht.2)]
      ring)
  have Q1 := rk_piece (g := g) (a := 1) (b := 7 / 4)
    (k := fun t => v * ((3 + (-7 / 4) * t + 1 / 4 * t ^ 2) * (1 - ρ) +
      (8 / 5 + (-2 / 5) * t) * ρ)) (by fun_prop)
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_in ht.1 (by linarith [ht.2])]
      unfold rkCeF
      rw [rk_ucdf_mid (by norm_num) ht.1.le (by linarith [ht.2]),
        rk_ucdf_hi (by norm_num) ht.1.le, rk_ucdf_lo (by norm_num) ht.2]
      ring)
  have Q2 := rk_piece (g := g) (a := 7 / 4) (b := 3)
    (k := fun t => v * ((3 + (-7 / 4) * t + 1 / 4 * t ^ 2) * (1 - ρ) +
      (96 / 25 + (-56 / 25) * t + 8 / 25 * t ^ 2) * ρ)) (by fun_prop)
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_in (by linarith [ht.1]) ht.2]
      unfold rkCeF
      rw [rk_ucdf_mid (by norm_num) (by linarith [ht.1]) ht.2,
        rk_ucdf_hi (by norm_num) (by linarith [ht.1]), rk_ucdf_mid (by norm_num) ht.1.le ht.2]
      ring)
  have Q3 := rk_piece (g := g) (a := 3) (b := 4) (continuous_const (y := (0 : ℝ)))
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [rk_cef_zero, rk_udens_out (Or.inr ht.1)]
      ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals Q0.1 (Q1.1.trans (Q2.1.trans Q3.1)),
    ← intervalIntegral.integral_add_adjacent_intervals Q1.1 (Q2.1.trans Q3.1),
    ← intervalIntegral.integral_add_adjacent_intervals Q2.1 Q3.1, Q0.2, Q1.2, Q2.2, Q3.2,
    intervalIntegral.integral_zero, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr (g := fun t => (v * (3 * (1 - ρ) + 8 / 5 * ρ)) +
    (v * (-7 / 4 * (1 - ρ) + (-2 / 5) * ρ)) * t + (v * (1 / 4 * (1 - ρ))) * t ^ 2 + 0 * t ^ 3 +
    0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by simp only; ring), rk_poly_integral,
    intervalIntegral.integral_congr (g := fun t => (v * (3 * (1 - ρ) + 96 / 25 * ρ)) +
    (v * (-7 / 4 * (1 - ρ) + (-56 / 25) * ρ)) * t + (v * (1 / 4 * (1 - ρ) + 8 / 25 * ρ)) * t ^ 2 +
    0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6) (fun t _ => by simp only; ring),
    rk_poly_integral]
  ring

/-- **Correction to Exercise 10.6 (i)** (Tirole, p. 397), "(as is the case for the uniform
distribution)". The family `rkCeF` satisfies all the assumptions of the exercise (`F(0, ρ) = 0`,
`F(4, ρ) = 1`, monotone in `t` for `ρ ∈ [0, 1]`, `d/dρ ∫₀^τ F = G(τ) ≥ 0` on `[0, 4]`,
`G(4) = 0`); firm 1's technology `ρ₁ = 0` is uniform on `[1, 3]`, whose density satisfies
`f − (T − t)f_t ≥ 0` wherever it is differentiable (every `t ∈ (0, 4)` except `1, 3`). Yet an
increase in `ρ₂` strictly HELPS firm 1. The upward jump of the uniform density at its lower
endpoint `1 > 0` breaks the integration by parts. -/
theorem exercise_10_6_i_uniform_fails {v : ℝ} (hv : 0 < v) (C : ℝ → ℝ) :
    (∀ ρ, rkCeF 0 ρ = 0) ∧ (∀ ρ, rkCeF 4 ρ = 1) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, Monotone fun t => rkCeF t ρ) ∧
      (∀ τ ρ, HasDerivAt (fun ρ => ∫ t in (0 : ℝ)..τ, rkCeF t ρ) (rkCeG τ) ρ) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 4, 0 ≤ rkCeG τ) ∧ rkCeG 4 = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 4, t ≠ 1 → t ≠ 3 →
        HasDerivAt (fun t => rkCef t 0) 0 t ∧ 0 ≤ rkCef t 0 - (4 - t) * 0) ∧
      StrictMono fun ρ₂ => rkPayoff 4 v rkCef rkCeF C 0 ρ₂ := by
  have hc := rk_ucdf_cont 0 1; have hc' := rk_ucdf_cont (7 / 4) 3
  have hc'' := rk_ucdf_cont 1 3
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun ρ hρ => ?_, fun τ ρ => ?_,
    fun τ hτ => (rk_ceG_nonneg hτ).1, (rk_ceG_nonneg ⟨by norm_num, le_rfl⟩).2,
    fun t ht h1 h3 => ?_, fun a b hab => ?_⟩
  · unfold rkCeF
    rw [rk_ucdf_lo (by norm_num) (by norm_num), rk_ucdf_lo (by norm_num) (by norm_num),
      rk_ucdf_lo (by norm_num) (by norm_num)]
    ring
  · unfold rkCeF
    rw [rk_ucdf_hi (by norm_num) (by norm_num), rk_ucdf_hi (by norm_num) (by norm_num),
      rk_ucdf_hi (by norm_num) (by norm_num)]
    ring
  · have m1 := rk_ucdf_mono (show (0 : ℝ) < 1 by norm_num)
    have m2 := rk_ucdf_mono (show (7 / 4 : ℝ) < 3 by norm_num)
    have m3 := rk_ucdf_mono (show (1 : ℝ) < 3 by norm_num)
    intro s t hst
    unfold rkCeF
    have := m1 hst; have := m2 hst; have := m3 hst
    nlinarith [hρ.1, hρ.2]
  · have hlin : (fun ρ => ∫ t in (0 : ℝ)..τ, rkCeF t ρ) =
        fun ρ => (∫ t in (0 : ℝ)..τ, rkUCdf 1 3 t) + ρ * rkCeG τ := by
      funext ρ
      unfold rkCeG rkCeF
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc''.intervalIntegrable 0 τ)
          ((by fun_prop : Continuous fun t => ρ * ((1 / 5 * rkUCdf 0 1 t +
            4 / 5 * rkUCdf (7 / 4) 3 t) - rkUCdf 1 3 t)).intervalIntegrable 0 τ)]
      congr 1
      funext t
      ring
    rw [hlin]
    simpa using ((hasDerivAt_id' ρ).mul_const (rkCeG τ)).const_add
      (∫ t in (0 : ℝ)..τ, rkUCdf 1 3 t)
  · -- away from `1` and `3` the density `f(·, 0)` is locally constant
    have hloc : ∃ c, ∀ᶠ s in nhds t, rkCef s 0 = c := by
      rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds hlt1] with s hs
        rw [rk_cef_zero, rk_udens_out (Or.inl (Set.mem_Iio.1 hs).le)]
      rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
      · refine ⟨1 / 2, ?_⟩
        filter_upwards [Ioo_mem_nhds hgt1 hlt3] with s hs
        rw [rk_cef_zero, rk_udens_in hs.1 hs.2.le]
        norm_num
      · refine ⟨0, ?_⟩
        filter_upwards [Ioi_mem_nhds hgt3] with s hs
        rw [rk_cef_zero, rk_udens_out (Or.inr (Set.mem_Ioi.1 hs))]
    obtain ⟨c, hcst⟩ := hloc
    refine ⟨(hasDerivAt_const t c).congr_of_eventuallyEq hcst, ?_⟩
    rw [mul_zero, sub_zero, rk_cef_zero]
    unfold rkUDens
    split_ifs <;> norm_num
  · simp only [rk_ce_payoff]
    nlinarith

/-- **Exercise 10.6 (ii)** (Tirole, p. 397; Answer p. 417), first part. At a symmetric
equilibrium `{ρ*, ρ*}` (so `ρ*` is a local maximum of `Π¹(·, ρ*)`), with `Π¹` differentiable at
`(ρ*, ρ*)` with derivative `L` and `∂Π¹/∂ρ₂ = L(0, 1) < 0` (strict version of (i)), the
diagonal derivative is `d/dρ Π¹(ρ, ρ) = ∂Π¹/∂ρ₂ < 0`, so both firms are strictly better off
if they reduce `ρ` slightly: `Π¹(ρ, ρ) > Π¹(ρ*, ρ*)` for all `ρ < ρ*` close enough. -/
theorem exercise_10_6_ii_local {P : ℝ → ℝ → ℝ} {ρ : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hP : HasFDerivAt (fun q : ℝ × ℝ => P q.1 q.2) L (ρ, ρ))
    (hNash : IsLocalMax (fun x => P x ρ) ρ) (h2 : L (0, 1) < 0) :
    HasDerivAt (fun x => P x x) (L (0, 1)) ρ ∧
      ∀ᶠ x in nhdsWithin ρ (Set.Iio ρ), P ρ ρ < P x x := by
  have h1 : HasDerivAt (fun x => P x ρ) (L (1, 0)) ρ := by
    have := hP.comp_hasDerivAt (f := fun x : ℝ => (x, ρ)) ρ
      ((hasDerivAt_id' ρ).prodMk (hasDerivAt_const ρ ρ))
    simpa [Function.comp_def] using this
  have hd : HasDerivAt (fun x => P x x) (L (1, 1)) ρ := by
    have := hP.comp_hasDerivAt (f := fun x : ℝ => (x, x)) ρ
      ((hasDerivAt_id' ρ).prodMk (hasDerivAt_id' ρ))
    simpa [Function.comp_def] using this
  have h10 : L (1, 0) = 0 := hNash.hasDerivAt_eq_zero h1
  have hsplit : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [← map_add]; simp
  rw [hsplit, h10, zero_add] at hd
  refine ⟨hd, ?_⟩
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono ρ (fun x (hx : x ∈ Set.Iio ρ) => (ne_of_lt hx : x ≠ ρ)))
  filter_upwards [hs.eventually_lt_const h2, self_mem_nhdsWithin] with x hx hxlt
  rw [slope_def_field] at hx
  have hneg : x - ρ < 0 := by linarith [Set.mem_Iio.1 hxlt]
  have := (div_neg_iff.1 hx)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- **Exercise 10.6 (ii)** (Tirole, p. 397; Answer p. 417), second part. On a set `S` of
technologies, let `{ρ*, ρ*}` be a symmetric Nash equilibrium and `{ρ̃, ρ̃}` the symmetric
joint-profit-maximising choice. If `Π¹(ρ̃, ·)` is STRICTLY decreasing on `S` (strict version
of (i)), then `ρ̃ ≤ ρ*`: the cooperative choice of risk is no larger than the competitive one
(the Answer's revealed-preference argument; no concavity is needed). -/
theorem exercise_10_6_ii {T v : ℝ} {f F : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {S : Set ℝ} {ρs ρc : ℝ}
    (hs : ρs ∈ S) (hc : ρc ∈ S)
    (hNash : ∀ ρ ∈ S, rkPayoff T v f F C ρ ρs ≤ rkPayoff T v f F C ρs ρs)
    (hcoop : ∀ ρ ∈ S, rkPayoff T v f F C ρ ρ ≤ rkPayoff T v f F C ρc ρc)
    (hdec : StrictAntiOn (rkPayoff T v f F C ρc) S) : ρc ≤ ρs := by
  by_contra hlt
  have hlt' := not_le.1 hlt
  have h1 := hNash ρc hc
  have h2 := hcoop ρs hs
  have h3 := hdec hs hc hlt'
  linarith

/-- **Correction to the Answer to Exercise 10.6 (ii)** (p. 417): the strict decrease is needed.
With a family that does not depend on `ρ` (so `Π¹` is constant, weakly decreasing in `ρ₂` as in
(i)), `ρ* = 0` is a symmetric Nash equilibrium and `ρ̃ = 1` a symmetric joint maximiser, but
`ρ̃ > ρ*`. -/
theorem exercise_10_6_ii_weak_fails :
    let P := rkPayoff 1 1 (fun _ _ => 1) (fun t _ => t) (fun _ => 0)
    (∀ ρ, P ρ 0 ≤ P 0 0) ∧ (∀ ρ, P ρ ρ ≤ P 1 1) ∧ Antitone (P 1) ∧ (0 : ℝ) < 1 := by
  intro P
  have hc : ∀ a b c d, P a b = P c d := fun _ _ _ _ => rfl
  exact ⟨fun ρ => (hc ρ 0 0 0).le, fun ρ => (hc ρ ρ 1 1).le, fun a b _ => (hc 1 b 1 a).le,
    one_pos⟩

/-- Closed form of firm 1's payoff for the smooth family (`v = 1`, cost `κρ²`):
`Π¹(ρ₁, ρ₂) = 1 + (27/20)ρ₁ − (27/40)ρ₂ − (729/560)ρ₁ρ₂ − κρ₁²`. -/
theorem rk_smooth_payoff (κ ρ₁ ρ₂ : ℝ) :
    rkPayoff 3 1 rkSmoothf rkSmoothF (fun ρ => κ * ρ ^ 2) ρ₁ ρ₂ =
      1 + 27 / 20 * ρ₁ - 27 / 40 * ρ₂ - 729 / 560 * (ρ₁ * ρ₂) - κ * ρ₁ ^ 2 := by
  unfold rkPayoff rkSmoothf rkSmoothF
  rw [intervalIntegral.integral_congr (g := fun t =>
    (1 + ρ₁ * (27 / 2)) + (-2 / 3 + ρ₁ * (-36) + ρ₂ * (-9 / 2) + ρ₁ * ρ₂ * (-243 / 4)) * t +
    (1 / 9 + ρ₁ * (57 / 2) + ρ₂ * 6 + ρ₁ * ρ₂ * (405 / 2)) * t ^ 2 +
    (ρ₁ * (-9) + ρ₂ * (-5 / 2) + ρ₁ * ρ₂ * (-945 / 4)) * t ^ 3 +
    (ρ₁ * 1 + ρ₂ * (1 / 3) + ρ₁ * ρ₂ * 126) * t ^ 4 + (ρ₁ * ρ₂ * (-63 / 2)) * t ^ 5 +
    (ρ₁ * ρ₂ * 3) * t ^ 6) (fun t _ => by simp only; ring), rk_poly_integral]
  ring

/-- **Exercise 10.6 (ii)**, instance. The smooth family `rkSmoothF` on the technology set
`S = [−2/27, 4/27]`, `v = 1`, cost `C(ρ) = κρ²` with `κ = 6831/1120`: `ρ* = 1/10` is a
symmetric Nash equilibrium, `ρ̃ = 14/307` the symmetric joint maximiser, `Π¹(ρ̃, ·)` is
strictly decreasing, and `ρ̃ < ρ*`; both firms gain from a slight symmetric reduction from
`ρ*` (the hypotheses of `exercise_10_6_ii_local` hold with `∂Π¹/∂ρ₂ = −(27/40 + 729/5600)`). -/
theorem exercise_10_6_ii_instance :
    let P := rkPayoff 3 1 rkSmoothf rkSmoothF (fun ρ => 6831 / 1120 * ρ ^ 2)
    let S := Set.Icc (-2 / 27 : ℝ) (4 / 27)
    (1 / 10 : ℝ) ∈ S ∧ (14 / 307 : ℝ) ∈ S ∧ (∀ ρ ∈ S, P ρ (1 / 10) ≤ P (1 / 10) (1 / 10)) ∧
      (∀ ρ ∈ S, P ρ ρ ≤ P (14 / 307) (14 / 307)) ∧ StrictAntiOn (P (14 / 307)) S ∧
      (14 / 307 : ℝ) < 1 / 10 ∧
      ∀ᶠ x in nhdsWithin (1 / 10 : ℝ) (Set.Iio (1 / 10)), P (1 / 10) (1 / 10) < P x x := by
  intro P S
  have hP : ∀ a b, P a b = 1 + 27 / 20 * a - 27 / 40 * b - 729 / 560 * (a * b) -
      6831 / 1120 * a ^ 2 := fun a b => rk_smooth_payoff _ a b
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun ρ _ => ?_,
    fun ρ _ => ?_, fun a _ b _ hab => ?_, by norm_num, ?_⟩
  · rw [hP, hP]; nlinarith [sq_nonneg (ρ - 1 / 10)]
  · rw [hP, hP]; nlinarith [sq_nonneg (ρ - 14 / 307)]
  · rw [hP, hP]; nlinarith
  · -- the derivative of `(a, b) ↦ Π¹(a, b)` at `(1/10, 1/10)`
    have hfun : (fun q : ℝ × ℝ => P q.1 q.2) = fun q => 1 + 27 / 20 * q.1 - 27 / 40 * q.2 -
        729 / 560 * (q.1 * q.2) - 6831 / 1120 * (q.1 * q.1) := by
      funext q; rw [hP]; ring
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 / 10 : ℝ), (1 / 10 : ℝ))))
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 / 10 : ℝ), (1 / 10 : ℝ))))
    have e := ((((h1.const_mul (27 / 20)).const_add 1).sub (h2.const_mul (27 / 40))).sub
      ((h1.mul h2).const_mul (729 / 560))).sub ((h1.mul h1).const_mul (6831 / 1120))
    have e' : HasFDerivAt (fun q : ℝ × ℝ => P q.1 q.2) _ ((1 / 10 : ℝ), (1 / 10 : ℝ)) :=
      e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        rw [hfun]
        simp only [Pi.sub_apply, Pi.mul_apply])
    have hloc : IsLocalMax (fun x => P x (1 / 10)) (1 / 10) :=
      Filter.Eventually.of_forall fun x => by
        simp only
        rw [hP, hP]; nlinarith [sq_nonneg (x - 1 / 10)]
    refine (exercise_10_6_ii_local e' hloc ?_).2
    simp
    norm_num

end TIO.ResearchDevelopment
