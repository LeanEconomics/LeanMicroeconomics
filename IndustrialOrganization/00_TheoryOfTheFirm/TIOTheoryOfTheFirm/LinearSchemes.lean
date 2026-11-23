/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGPrincipalAgent.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TIOTheoryOfTheFirm.IncentiveProblem

/-!
# Example 2: linear incentive schemes

Tirole, *The Theory of the Firm*, §2.1, Example 2, pp. 39-40, with footnote 75.

The manager chooses effort `e ∈ ℝ`; gross profit is `Π = e + ε` with `E ε = 0`; the manager's
utility is `u(w - Re²/2)`. The noise `ε` has an arbitrary distribution `μ` with bounded support
`|ε| ≤ M` (an assumption added to differentiate under the expectation; docs/corrections.md).

* `claim_2_1_i`: with observable effort the optimal effort is `e* = 1/R`, with profit
  `1/(2R) - w₀ ≥ 0` iff `w₀ ≤ 1/(2R)`.
* `claim_2_1_j`: under a linear scheme `w = a + bΠ` the manager chooses `e = b/R` (uniquely);
  his expected utility is `E u(a + b²/2R + bε)`, the shareholders' expected profit is
  `Πᵉ = b(1 - b)/R - a`, and `b = 1` gives `e = e*`.
* `eq_6`: at an optimal linear scheme the participation constraint binds (equation (6)) and `b`
  maximizes the left side of (6).
* `eq_7`: hence the first-order condition (7), `(E u')(1 - b)/R + E(u'ε) = 0`.
* `claim_2_1_k`: a risk-neutral manager gets `b = 1` (residual claimancy).
* `claim_2_1_l`: a strictly risk-averse manager gets `0 < b < 1` (profit sharing), provided `ε`
  is not degenerate.
* `ex2_instance_eq6`: an instance of the program, with its optimum.
* `claim_2_4_b` (§2.4, p. 50): the induced effort `b/R` is below `e*` (X-inefficiency).
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- Continuous functions of a noise with bounded support are integrable. -/
theorem ex2_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}
    (hM : ∀ᵐ ε ∂μ, |ε| ≤ M) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [hM] with ε hε
  exact hC ε (Set.mem_Icc.2 (abs_le.1 hε))

/-- A differentiable concave function has an antitone derivative. -/
theorem ex2_deriv_antitone {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x)
    (hconc : ConcaveOn ℝ Set.univ u) : Antitone du := by
  intro x y hxy
  rcases hxy.lt_or_eq with h | h
  · have h1 := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ x) (Set.mem_univ y)
      (hu x).hasDerivWithinAt
    have h2 := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ y) (Set.mem_univ x)
      (hu y).hasDerivWithinAt
    nlinarith
  · rw [h]

/-- The manager's expected utility `E u(a + b²/2R + bε)` under the linear scheme `w = a + bΠ`,
given his optimal effort `e = b/R` (Tirole, p. 40). -/
noncomputable def ex2EU (μ : Measure ℝ) (u : ℝ → ℝ) (R a b : ℝ) : ℝ :=
  ∫ ε, u (a + b ^ 2 / (2 * R) + b * ε) ∂μ

/-- The shareholders' expected net profit `Πᵉ = b(1 - b)/R - a` (Tirole, p. 40). -/
noncomputable def ex2Profit (R a b : ℝ) : ℝ := b * (1 - b) / R - a

/-- The left side of (6): `E u(-Πᵉ + b/R - b²/2R + bε)` (Tirole, p. 40). -/
noncomputable def ex2Phi (μ : Measure ℝ) (u : ℝ → ℝ) (R P b : ℝ) : ℝ :=
  ∫ ε, u (-P + b / R - b ^ 2 / (2 * R) + b * ε) ∂μ

/-- Substituting `a` into the participation constraint (Tirole, p. 40). -/
theorem ex2EU_eq_phi (μ : Measure ℝ) (u : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0) (a b : ℝ) :
    ex2EU μ u R a b = ex2Phi μ u R (ex2Profit R a b) b := by
  unfold ex2EU ex2Phi ex2Profit
  congr 1; funext ε; congr 1; field_simp; ring

/-- **Claim** (Tirole, §2.1, p. 40). With observable effort and a fixed wage
`w̄ = w₀ + Re²/2` (the participation constraint), the shareholders' expected profit
`e - w₀ - Re²/2` is uniquely maximized at `e* = 1/R`, where it equals `1/(2R) - w₀`; this is
nonnegative exactly when `w₀ ≤ 1/(2R)`. -/
theorem claim_2_1_i {R : ℝ} (hR : 0 < R) (w₀ : ℝ) :
    (∀ e, e - w₀ - R * e ^ 2 / 2 ≤ 1 / R - w₀ - R * (1 / R) ^ 2 / 2) ∧
      (∀ e, e - w₀ - R * e ^ 2 / 2 = 1 / R - w₀ - R * (1 / R) ^ 2 / 2 → e = 1 / R) ∧
      1 / R - w₀ - R * (1 / R) ^ 2 / 2 = 1 / (2 * R) - w₀ ∧
      (0 ≤ 1 / (2 * R) - w₀ ↔ w₀ ≤ 1 / (2 * R)) := by
  have key : ∀ e, e - w₀ - R * e ^ 2 / 2 = 1 / (2 * R) - w₀ - R * (e - 1 / R) ^ 2 / 2 := by
    intro e; field_simp; ring
  have hv : 1 / R - w₀ - R * (1 / R) ^ 2 / 2 = 1 / (2 * R) - w₀ := by field_simp; ring
  refine ⟨fun e => ?_, fun e he => ?_, hv, sub_nonneg⟩
  · rw [key, hv]; nlinarith [sq_nonneg (e - 1 / R)]
  · rw [key, hv] at he
    have h0 : R * (e - 1 / R) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h0).resolve_left hR.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

/-- **Claim** (Tirole, §2.1, p. 40). Under the linear scheme `w(Π) = a + bΠ` the manager's expected
utility `E u(a + b(e + ε) - Re²/2)` is uniquely maximized at `e = b/R` ("effort grows with the slope
of the incentive scheme"), where it equals `E u(a + b²/2R + bε)`; the shareholders' expected net
profit is then `Πᵉ = E(e + ε - a - be - bε) = b(1 - b)/R - a`; and `b = 1` gives `e = e* = 1/R`. -/
theorem claim_2_1_j {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    (hmean : ∫ ε, ε ∂μ = 0) {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    (∀ e, ∫ ε, u (a + b * (e + ε) - R * e ^ 2 / 2) ∂μ ≤
        ∫ ε, u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2) ∂μ) ∧
      (∀ e, e ≠ b / R → ∫ ε, u (a + b * (e + ε) - R * e ^ 2 / 2) ∂μ <
        ∫ ε, u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2) ∂μ) ∧
      ∫ ε, u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2) ∂μ = ex2EU μ u R a b ∧
      ∫ ε, (b / R + ε - (a + b * (b / R + ε))) ∂μ = ex2Profit R a b ∧
      (b = 1 → b / R = 1 / R) := by
  have hint : ∀ c d : ℝ, Integrable (fun ε => u (c + d * ε)) μ := fun c d =>
    ex2_integrable hM (hcont.comp (by fun_prop))
  have hpt : ∀ e ε : ℝ, a + b * (e + ε) - R * e ^ 2 / 2 =
      (a + b ^ 2 / (2 * R) + b * ε) - R * (e - b / R) ^ 2 / 2 := by
    intro e ε; field_simp; ring
  have hopt : ∀ ε : ℝ, a + b * (b / R + ε) - R * (b / R) ^ 2 / 2 = a + b ^ 2 / (2 * R) + b * ε := by
    intro ε; field_simp; ring
  have heq : (fun ε => u (a + b * (b / R + ε) - R * (b / R) ^ 2 / 2)) =
      fun ε => u (a + b ^ 2 / (2 * R) + b * ε) := by funext ε; rw [hopt]
  refine ⟨fun e => ?_, fun e he => ?_, by rw [heq]; rfl, ?_, fun h => by rw [h]⟩
  · rw [heq]
    refine integral_mono ?_ (hint _ _) (fun ε => hmono.monotone ?_)
    · have : (fun ε => u (a + b * (e + ε) - R * e ^ 2 / 2)) =
          fun ε => u ((a + b * e - R * e ^ 2 / 2) + b * ε) := by funext ε; ring_nf
      rw [this]; exact hint _ _
    · rw [hpt]; nlinarith [sq_nonneg (e - b / R)]
  · rw [heq]
    have hi1 : Integrable (fun ε => u (a + b * (e + ε) - R * e ^ 2 / 2)) μ := by
      have : (fun ε => u (a + b * (e + ε) - R * e ^ 2 / 2)) =
          fun ε => u ((a + b * e - R * e ^ 2 / 2) + b * ε) := by funext ε; ring_nf
      rw [this]; exact hint _ _
    have hsq : 0 < R * (e - b / R) ^ 2 / 2 := by
      have : 0 < (e - b / R) ^ 2 := by positivity
      positivity
    rw [← sub_pos, ← integral_sub (hint _ _) hi1]
    have hpos : ∀ ε, 0 < u (a + b ^ 2 / (2 * R) + b * ε) - u (a + b * (e + ε) - R * e ^ 2 / 2) :=
      fun ε => sub_pos.2 (hmono (by rw [hpt]; linarith))
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ε => (hpos ε).le)
      ((hint _ _).sub hi1)]
    have : Function.support (fun ε => u (a + b ^ 2 / (2 * R) + b * ε) -
        u (a + b * (e + ε) - R * e ^ 2 / 2)) = Set.univ :=
      Set.eq_univ_of_forall fun ε => (hpos ε).ne'
    rw [this, measure_univ]; exact one_pos
  · have hi : Integrable (fun ε : ℝ => ε) μ := ex2_integrable hM continuous_id
    have : (fun ε => b / R + ε - (a + b * (b / R + ε))) =
        fun ε => (b / R - a - b * (b / R)) + (1 - b) * ε := by funext ε; ring
    rw [this, integral_add (integrable_const _) (hi.const_mul _), integral_const,
      integral_const_mul, hmean]
    simp only [probReal_univ, smul_eq_mul, one_mul, ex2Profit]
    field_simp
    ring

/-- Lowering the intercept by `δ ∈ [0, 1]` costs the manager at most `δ u'(c - 1 - |b|M)` in
expected utility (concavity). -/
theorem ex2_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hconc : ConcaveOn ℝ Set.univ u)
    (c b δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ ε, u (c + b * ε) ∂μ - δ * du (c - 1 - |b| * M) ≤ ∫ ε, u (c - δ + b * ε) ∂μ := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hint : ∀ c' : ℝ, Integrable (fun ε => u (c' + b * ε)) μ := fun c' =>
    ex2_integrable hM (hcont.comp (by fun_prop))
  have hanti := ex2_deriv_antitone hu hconc
  have e0 : ∫ ε, (u (c + b * ε) - δ * du (c - 1 - |b| * M)) ∂μ =
      ∫ ε, u (c + b * ε) ∂μ - δ * du (c - 1 - |b| * M) := by
    rw [integral_sub (hint c) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← e0]
  refine integral_mono_ae ((hint c).sub (integrable_const _)) (hint (c - δ)) ?_
  filter_upwards [hM] with ε hε
  have ht := MWG.PrincipalAgent.tpa_tangent_le hconc (Set.mem_univ (c - δ + b * ε))
    (Set.mem_univ (c + b * ε)) (hu (c - δ + b * ε)).hasDerivWithinAt
  have hbe : -(|b| * M) ≤ b * ε := by
    have := abs_mul b ε ▸ (mul_le_mul_of_nonneg_left hε (abs_nonneg b))
    linarith [neg_abs_le (b * ε)]
  have hd : du (c - δ + b * ε) ≤ du (c - 1 - |b| * M) := hanti (by linarith)
  have : du (c - δ + b * ε) * δ ≤ du (c - 1 - |b| * M) * δ := mul_le_mul_of_nonneg_right hd hδ0
  have e : c + b * ε - (c - δ + b * ε) = δ := by ring
  rw [e] at ht
  linarith

/-- If the participation constraint is slack at `(a, b)`, a strictly lower intercept still
satisfies it. -/
theorem ex2_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hconc : ConcaveOn ℝ Set.univ u)
    (hdu : ∀ x, 0 < du x) {R a b T : ℝ} (h : T < ex2EU μ u R a b) :
    ∃ a', a' < a ∧ T ≤ ex2EU μ u R a' b := by
  set K := du (a + b ^ 2 / (2 * R) - 1 - |b| * M) with hK
  have hKpos : 0 < K := hdu _
  set δ := min 1 ((ex2EU μ u R a b - T) / K) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos (by linarith) hKpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * K ≤ ex2EU μ u R a b - T := by
    have := min_le_right 1 ((ex2EU μ u R a b - T) / K)
    rw [← hδ] at this
    calc δ * K ≤ (ex2EU μ u R a b - T) / K * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = _ := div_mul_cancel₀ _ hKpos.ne'
  refine ⟨a - δ, by linarith, ?_⟩
  have := ex2_shift hM hu hconc (a + b ^ 2 / (2 * R)) b δ hδpos.le hδ1
  unfold ex2EU at *
  have e : (fun ε => u (a - δ + b ^ 2 / (2 * R) + b * ε)) =
      fun ε => u (a + b ^ 2 / (2 * R) - δ + b * ε) := by funext ε; ring_nf
  rw [e]
  rw [← hK] at this
  linarith

/-- **Equation (6)** (Tirole, §2.1, p. 40). Let `(a, b)` maximize the shareholders' expected
profit `Πᵉ = b(1 - b)/R - a` subject to the participation constraint `E u(a + b²/2R + bε) ≥ u(w₀)`.
Then the participation constraint binds,
`E u(-Πᵉ + b/R - b²/2R + bε) = u(w₀)`, and `b` maximizes the left side of (6) at the optimal
level `Πᵉ`. -/
theorem eq_6 {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hconc : ConcaveOn ℝ Set.univ u)
    (hdu : ∀ x, 0 < du x) {R w₀ a b : ℝ} (hR : 0 < R) (hfeas : u w₀ ≤ ex2EU μ u R a b)
    (hopt : ∀ a' b', u w₀ ≤ ex2EU μ u R a' b' → ex2Profit R a' b' ≤ ex2Profit R a b) :
    ex2Phi μ u R (ex2Profit R a b) b = u w₀ ∧
      ∀ b', ex2Phi μ u R (ex2Profit R a b) b' ≤ ex2Phi μ u R (ex2Profit R a b) b := by
  have hbind : ex2EU μ u R a b = u w₀ := by
    by_contra hne
    obtain ⟨a', ha', hf⟩ := ex2_lower hM hu hconc hdu (lt_of_le_of_ne hfeas (Ne.symm hne))
    have := hopt a' b hf
    unfold ex2Profit at this
    linarith
  refine ⟨by rw [← ex2EU_eq_phi μ u hR.ne', hbind], fun b' => ?_⟩
  rw [← ex2EU_eq_phi μ u hR.ne', hbind]
  set P := ex2Profit R a b
  set a' := b' * (1 - b') / R - P with ha'
  have hP : ex2Profit R a' b' = P := by simp only [ex2Profit, ha']; ring
  have hphi : ex2Phi μ u R P b' = ex2EU μ u R a' b' := by
    rw [ex2EU_eq_phi μ u hR.ne', hP]
  by_contra hlt
  push Not at hlt
  rw [hphi] at hlt
  obtain ⟨a'', ha'', hf⟩ := ex2_lower hM hu hconc hdu hlt
  have := hopt a'' b' hf
  have h2 : ex2Profit R a' b' < ex2Profit R a'' b' := by unfold ex2Profit; linarith
  rw [hP] at h2
  linarith

/-- **Equation (7)** (Tirole, §2.1, p. 40). If `b` maximizes the left side of (6),
`φ(b') = E u(-P + b'/R - b'²/2R + b'ε)`, with `u'` continuous, then
`(E u')(1 - b)/R + E(u'ε) = 0`, the derivatives `u'` being evaluated at
`-P + b/R - b²/2R + bε`. -/
theorem eq_7 {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    {u du : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (du x) x) (hdc : Continuous du) {R P b : ℝ}
    (hR : 0 < R) (hmax : ∀ b', ex2Phi μ u R P b' ≤ ex2Phi μ u R P b) :
    (∫ ε, du (-P + b / R - b ^ 2 / (2 * R) + b * ε) ∂μ) * ((1 - b) / R) +
      ∫ ε, du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ε ∂μ = 0 := by
  have hcont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  set F : ℝ → ℝ → ℝ := fun b' ε => u (-P + b' / R - b' ^ 2 / (2 * R) + b' * ε) with hF
  set F' : ℝ → ℝ → ℝ := fun b' ε =>
    du (-P + b' / R - b' ^ 2 / (2 * R) + b' * ε) * (1 / R - b' / R + ε) with hF'
  have hFc : ∀ b', Continuous (F b') := fun b' => hcont.comp (by fun_prop)
  have hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    simp only [hF']
    exact (hdc.comp (by fun_prop)).mul (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall b 1).prod (isCompact_Icc (a := -M) (b := M))
    ).exists_bound_of_continuousOn hF'c.continuousOn
  have hderiv : ∀ ε b', HasDerivAt (fun b'' => F b'' ε) (F' b' ε) b' := by
    intro ε b'
    have hin : HasDerivAt (fun b'' => -P + b'' / R - b'' ^ 2 / (2 * R) + b'' * ε)
        (1 / R - b' / R + ε) b' := by
      have := ((((hasDerivAt_id' b').div_const R).const_add (-P)).sub
        (((hasDerivAt_id' b').pow 2).div_const (2 * R))).add ((hasDerivAt_id' b').mul_const ε)
      convert this using 1
      push_cast
      field_simp
    exact (hu _).comp b' hin
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := b)
    (F' := F') (bound := fun _ => C) (Metric.ball_mem_nhds b one_pos)
    (Filter.Eventually.of_forall fun b' => (hFc b').aestronglyMeasurable)
    (ex2_integrable hM (hFc b))
    (hF'c.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [hM] with ε hε
      intro b' hb'
      exact hC (b', ε) ⟨Metric.ball_subset_closedBall hb', Set.mem_Icc.2 (abs_le.1 hε)⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun ε b' _ => hderiv ε b')
  have hloc : IsLocalMax (fun b' => ∫ ε, F b' ε ∂μ) b :=
    Filter.Eventually.of_forall fun b' => hmax b'
  have h0 := hloc.hasDerivAt_eq_zero key.2
  have hg : Integrable (fun ε => du (-P + b / R - b ^ 2 / (2 * R) + b * ε)) μ :=
    ex2_integrable hM (hdc.comp (by fun_prop))
  have hgε : Integrable (fun ε => du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ε) μ :=
    ex2_integrable hM ((hdc.comp (by fun_prop)).mul continuous_id)
  have hsplit : (fun ε => F' b ε) = fun ε =>
      du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ((1 - b) / R) +
        du (-P + b / R - b ^ 2 / (2 * R) + b * ε) * ε := by
    funext ε; simp only [hF']; field_simp
  rw [hsplit, integral_add (hg.mul_const _) hgε, integral_mul_const] at h0
  exact h0

/-- **Claim** (Tirole, §2.1, p. 40). "If the manager is risk-neutral, `u'` is a constant
independent of `ε`, and equation 7 yields `b = 1`." -/
theorem claim_2_1_k {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmean : ∫ ε, ε ∂μ = 0)
    {k R b : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (h7 : (∫ _ε, k ∂μ) * ((1 - b) / R) + ∫ ε, k * ε ∂μ = 0) : b = 1 := by
  rw [integral_const, integral_const_mul, hmean, probReal_univ] at h7
  simp only [one_smul, mul_zero, add_zero] at h7
  have := (mul_eq_zero.1 h7).resolve_left hk
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · exact absurd h hR.ne'

/-- **Claim** (Tirole, §2.1, p. 40). "If `u` is strictly concave, `b` lies between `0` and `1`":
if (7) holds at `b`, `u' > 0` is continuous and strictly decreasing, `E ε = 0`, and `ε` is not
degenerate (`P(ε ≠ 0) > 0`; needed to exclude `b = 1`), then `0 < b < 1`. The proof is Tirole's:
for `b ≤ 0` the marginal utility is nondecreasing in `ε`, so `E(u'ε) ≥ 0`, and the first term is
positive; for `b ≥ 1` both terms are nonpositive and the covariance is negative. -/
theorem claim_2_1_l {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    (hmean : ∫ ε, ε ∂μ = 0) (hnd : 0 < μ {ε | ε ≠ 0}) {du : ℝ → ℝ} (hdc : Continuous du)
    (hdu : ∀ x, 0 < du x) (hsa : StrictAnti du) {R k b : ℝ} (hR : 0 < R)
    (h7 : (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) + ∫ ε, du (k + b * ε) * ε ∂μ = 0) :
    0 < b ∧ b < 1 := by
  have hg : Integrable (fun ε => du (k + b * ε)) μ := ex2_integrable hM (hdc.comp (by fun_prop))
  have hgε : Integrable (fun ε => du (k + b * ε) * ε) μ :=
    ex2_integrable hM ((hdc.comp (by fun_prop)).mul continuous_id)
  have hid : Integrable (fun ε : ℝ => ε) μ := ex2_integrable hM continuous_id
  -- `E[u' ε] = E[(u'(k + bε) - u'(k)) ε]` since `E ε = 0`
  have hcov : ∫ ε, du (k + b * ε) * ε ∂μ = ∫ ε, (du (k + b * ε) - du k) * ε ∂μ := by
    have : (fun ε => (du (k + b * ε) - du k) * ε) = fun ε => du (k + b * ε) * ε - du k * ε := by
      funext ε; ring
    rw [this, integral_sub hgε (hid.const_mul _), integral_const_mul, hmean, mul_zero, sub_zero]
  have hcovi : Integrable (fun ε => (du (k + b * ε) - du k) * ε) μ := by
    have : (fun ε => (du (k + b * ε) - du k) * ε) = fun ε => du (k + b * ε) * ε - du k * ε := by
      funext ε; ring
    rw [this]; exact hgε.sub (hid.const_mul _)
  have hEpos : 0 < ∫ ε, du (k + b * ε) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ε =>
      (hdu _).le) hg]
    have : Function.support (fun ε => du (k + b * ε)) = Set.univ :=
      Set.eq_univ_of_forall fun ε => (hdu _).ne'
    rw [this, measure_univ]; exact one_pos
  constructor
  · by_contra hb
    replace hb := not_lt.mp hb
    have hnn : ∀ ε, 0 ≤ (du (k + b * ε) - du k) * ε := by
      intro ε
      rcases le_or_gt ε 0 with he | he
      · have : du (k + b * ε) - du k ≤ 0 := by
          have := hsa.antitone (show k ≤ k + b * ε by nlinarith); linarith
        nlinarith
      · have : 0 ≤ du (k + b * ε) - du k := by
          have := hsa.antitone (show k + b * ε ≤ k by nlinarith); linarith
        nlinarith
    have h1 : 0 ≤ ∫ ε, du (k + b * ε) * ε ∂μ := by
      rw [hcov]; exact integral_nonneg hnn
    have h2 : 0 < (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) :=
      mul_pos hEpos (div_pos (by linarith) hR)
    linarith
  · by_contra hb
    replace hb := not_lt.mp hb
    have hb0 : 0 < b := by linarith
    have hneg : ∀ ε, ε ≠ 0 → (du (k + b * ε) - du k) * ε < 0 := by
      intro ε he
      rcases lt_or_gt_of_ne he with he | he
      · have : 0 < du (k + b * ε) - du k := by
          have := hsa (show k + b * ε < k by nlinarith); linarith
        nlinarith
      · have : du (k + b * ε) - du k < 0 := by
          have := hsa (show k < k + b * ε by nlinarith); linarith
        nlinarith
    have hneg' : ∀ ε, 0 ≤ -((du (k + b * ε) - du k) * ε) := by
      intro ε
      rcases eq_or_ne ε 0 with he | he
      · rw [he]; simp
      · linarith [hneg ε he]
    have h1 : ∫ ε, du (k + b * ε) * ε ∂μ < 0 := by
      rw [hcov]
      have hpos : 0 < ∫ ε, -((du (k + b * ε) - du k) * ε) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hneg')
          hcovi.neg]
        refine hnd.trans_le (measure_mono fun ε he => ?_)
        simp only [Function.mem_support]
        have := hneg ε he
        linarith
      rw [integral_neg] at hpos
      linarith
    have h2 : (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hEpos.le (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hR.le)
    linarith

/-- **Instance** of `eq_6` and `eq_7` (Tirole, §2.1, p. 40): with a degenerate noise (`μ = δ₀`),
CARA utility `u(w) = -e^{-w}`, `R = 1` and `w₀ = 0`, the contract `a = -1/2`, `b = 1` is optimal:
it satisfies the participation constraint and maximizes `Πᵉ` subject to it. -/
theorem ex2_instance_eq6 :
    cara 1 0 ≤ ex2EU (Measure.dirac 0) (cara 1) 1 (-1 / 2) 1 ∧
      ∀ a' b', cara 1 0 ≤ ex2EU (Measure.dirac 0) (cara 1) 1 a' b' →
        ex2Profit 1 a' b' ≤ ex2Profit 1 (-1 / 2) 1 := by
  have hd : ∀ a' b', ex2EU (Measure.dirac 0) (cara 1) 1 a' b' = cara 1 (a' + b' ^ 2 / 2) := by
    intro a' b'
    unfold ex2EU
    rw [integral_dirac]
    norm_num
  refine ⟨by rw [hd]; norm_num, fun a' b' h => ?_⟩
  rw [hd] at h
  have := (cara_strictMono one_pos).le_iff_le.1 h
  unfold ex2Profit
  nlinarith [sq_nonneg (b' - 1)]

/-- **Claim** (Tirole, §2.4, p. 50). "If the manager is risk-averse, the effort `e` induced by
the optimal wage structure differs from `e*`": in Example 2, at a slope `b` satisfying (7) with a
strictly risk-averse manager and nondegenerate noise, the induced effort `b/R` is strictly below
the full-information effort `e* = 1/R` (X-inefficiency). -/
theorem claim_2_4_b {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ} (hM : ∀ᵐ ε ∂μ, |ε| ≤ M)
    (hmean : ∫ ε, ε ∂μ = 0) (hnd : 0 < μ {ε | ε ≠ 0}) {du : ℝ → ℝ} (hdc : Continuous du)
    (hdu : ∀ x, 0 < du x) (hsa : StrictAnti du) {R k b : ℝ} (hR : 0 < R)
    (h7 : (∫ ε, du (k + b * ε) ∂μ) * ((1 - b) / R) + ∫ ε, du (k + b * ε) * ε ∂μ = 0) :
    b / R < 1 / R :=
  div_lt_div_of_pos_right (claim_2_1_l hM hmean hnd hdc hdu hsa hR h7).2 hR

end TIO.TheoryOfTheFirm
