/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import StrzaleckiLogitMixtures.LuceLogit
import StrzaleckiRandomUtility.SocialSurplus

/-!
# The social surplus of logit

Strzalecki, *Stochastic Choice Theory*, Section 3.1.5 (p. 31): Proposition 3.6, the "log-sum"
expression for the social surplus of logit.

A TIEV variable has expectation `γ`, the Euler-Mascheroni constant, so that the social surplus is
`lam log ∑_{x ∈ A} e^{v(x)/lam} + lam γ`. The formula in the book omits `lam γ`; it is correct if
the shocks are centred, and centred shocks give the same choice probabilities.

The welfare of the consumer grows without bound with the number of goods if the utilities of the
goods are bounded from below, but not in general.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

/-! ### The expectation of the Gumbel distribution -/

/-- `∫₀^∞ log t e^{-t} dt = Γ'(1) = -γ`. -/
theorem integral_log_mul_exp_neg :
    ∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have h2 : HasDerivAt Complex.GammaIntegral (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
    refine Complex.hasDerivAt_Gamma_one.congr_of_eventuallyEq ?_
    have : IsOpen {s : ℂ | 0 < s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [this.mem_nhds (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp)] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have h3 := h1.unique h2
  simp only [sub_self, Complex.cpow_zero, one_mul] at h3
  have h4 : ∫ t in Set.Ioi (0 : ℝ), ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [h4] at h3
  exact_mod_cast h3

/-- **The TIEV distribution has expectation `γ`.** -/
theorem integral_gumbel_id :
    ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 = Real.eulerMascheroniConstant := by
  rw [CE.StochasticChoice.integral_gumbel one_pos measurable_id',
    ← neg_neg Real.eulerMascheroniConstant, ← integral_log_mul_exp_neg, ← integral_neg]
  congr 1
  funext t
  ring_nf

theorem integrable_gumbel_id :
    Integrable (fun t : ℝ => t) (CE.StochasticChoice.gumbelMeasure 1) := by
  refine not_imp_comm.1 integral_undef ?_
  rw [integral_gumbel_id]
  exact (one_half_pos.trans Real.one_half_lt_eulerMascheroniConstant).ne'

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A random variable with distribution function `exp(-K e^{-m/lam})` is integrable and has
expectation `lam (log K + γ)`. -/
theorem expectation_of_cdf {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Measurable M)
    {lam K : ℝ} (hlam : 0 < lam) (hK : 0 < K)
    (h : ∀ m : ℝ, P.real {ω | M ω ≤ m} = Real.exp (-(K * Real.exp (-(m / lam))))) :
    Integrable M P ∧ ∫ ω, M ω ∂P = lam * (Real.log K + Real.eulerMascheroniConstant) := by
  let g : Ω → ℝ := fun ω => M ω / lam - Real.log K
  have hg : Measurable g := (hM.div_const lam).sub_const _
  have hlaw : P.map g = CE.StochasticChoice.gumbelMeasure 1 := by
    refine map_eq_gumbel hg fun t => ?_
    have h1 : {ω | g ω ≤ t} = {ω | M ω ≤ lam * (t + Real.log K)} := by
      ext ω
      simp only [g, Set.mem_ofPred_eq, sub_le_iff_le_add, div_le_iff₀' hlam]
    rw [h1, h, mul_div_cancel_left₀ _ hlam.ne', neg_add, Real.exp_add, Real.exp_neg (Real.log K),
      Real.exp_log hK]
    congr 2
    field_simp
  have hMg : ∀ ω, M ω = lam * (g ω + Real.log K) := fun ω => by
    simp only [g]
    field_simp
    ring
  have h1 : Integrable g P := by
    have h2 := integrable_gumbel_id
    rw [← hlaw] at h2
    exact h2.comp_measurable hg
  have h2 : ∫ ω, g ω ∂P = Real.eulerMascheroniConstant := by
    rw [← integral_gumbel_id, ← hlaw, integral_map hg.aemeasurable (by fun_prop)]
  have h3 : M = fun ω => lam * (g ω + Real.log K) := funext hMg
  refine ⟨h3 ▸ (h1.add (integrable_const _)).const_mul lam, ?_⟩
  rw [h3, integral_const_mul, integral_add h1 (integrable_const _), h2]
  simp [add_comm]

variable {X : Type*}

/-- The maximum of finitely many random variables is measurable. -/
theorem measurable_menuMax {U : Ω → X → ℝ} (hU : ∀ x, Measurable fun ω => U ω x) (A : Menu X) :
    Measurable fun ω => A.1.sup' A.2 (U ω) := by
  have h : (fun ω => A.1.sup' A.2 (U ω)) = A.1.sup' A.2 fun x ω => U ω x := by
    funext ω
    rw [Finset.sup'_apply]
  rw [h]
  exact Finset.measurable_sup' A.2 fun x _ => hU x

/-- The distribution function of the highest utility under logit. -/
theorem IsIIDGumbel.real_max_le {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (A : Menu X) (m : ℝ) :
    P.real {ω | A.1.sup' A.2 (fun x => v x + lam * ε ω x) ≤ m} =
      Real.exp (-((∑ x ∈ A.1, Real.exp (v x / lam)) * Real.exp (-(m / lam)))) := by
  have h1 : {ω | A.1.sup' A.2 (fun x => v x + lam * ε ω x) ≤ m} =
      ⋂ x ∈ A.1, (fun ω => ε ω x) ⁻¹' Set.Iic ((m - v x) / lam) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    refine forall₂_congr fun x _ => ?_
    rw [le_div_iff₀' hlam]
    constructor <;> intro h <;> linarith
  rw [h1, measureReal_def, h.1.measure_inter_preimage_eq_mul A.1 fun _ _ => measurableSet_Iic,
    ENNReal.toReal_prod, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  refine (h.2 x ((m - v x) / lam)).trans ?_
  rw [← Real.exp_add]
  congr 3
  ring

/-! ### Proposition 3.6 -/

/-- **Proposition 3.6, corrected** (Strzalecki, p. 31): in logit with noise parameter `lam` the
social surplus is `V(A) = lam log ∑_{x ∈ A} e^{v(x)/lam} + lam γ`, with Euler's constant `γ`. -/
theorem proposition_3_6 {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) (A : Menu X) :
    socialSurplus P (fun ω x => v x + lam * ε ω x) A =
      lam * Real.log (∑ x ∈ A.1, Real.exp (v x / lam)) + lam * Real.eulerMascheroniConstant := by
  have := h.1.isProbabilityMeasure
  rw [← mul_add]
  exact (expectation_of_cdf (measurable_menuMax (fun x => ((hε x).const_mul lam).const_add (v x)) A)
    hlam (Finset.sum_pos (fun _ _ => Real.exp_pos _) A.2) (h.real_max_le hlam v A)).2

/-- **Proposition 3.6 with centred shocks** (Strzalecki, p. 31): the formula of the book,
`V(A) = lam log ∑_{x ∈ A} e^{v(x)/lam}`, holds if `γ` is subtracted from the TIEV shocks so that
they have mean zero; the choice probabilities are still those of logit. -/
theorem proposition_3_6_centred {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) :
    (∀ x, ∫ ω, (ε ω x - Real.eulerMascheroniConstant) ∂P = 0) ∧
    (∀ A : Menu X, socialSurplus P
        (fun ω x => v x + lam * (ε ω x - Real.eulerMascheroniConstant)) A =
      lam * Real.log (∑ x ∈ A.1, Real.exp (v x / lam))) ∧
    ∀ (A : Finset X), ∀ x ∈ A, P.real (argmaxEvent
        (fun ω x => v x + lam * (ε ω x - Real.eulerMascheroniConstant)) A x) =
      softmax (fun y => v y / lam) A x := by
  have := h.1.isProbabilityMeasure
  have hU : ∀ (ω : Ω) (x : X), v x + lam * (ε ω x - Real.eulerMascheroniConstant) =
      (v x - lam * Real.eulerMascheroniConstant) + lam * ε ω x := fun ω x => by ring
  have hlaw := fun x => map_eq_gumbel (hε x) (h.2 x)
  refine ⟨fun x => ?_, fun A => ?_, fun A x hx => ?_⟩
  · have h1 : Integrable (fun ω => ε ω x) P := by
      have h2 := integrable_gumbel_id
      rw [← hlaw x] at h2
      exact h2.comp_measurable (hε x)
    have h2 : ∫ ω, ε ω x ∂P = Real.eulerMascheroniConstant := by
      rw [← integral_gumbel_id, ← hlaw x, integral_map (hε x).aemeasurable (by fun_prop)]
    rw [integral_sub h1 (integrable_const _), h2]
    simp
  · simp only [hU]
    rw [proposition_3_6 h hε hlam]
    have h1 : ∑ x ∈ A.1, Real.exp ((v x - lam * Real.eulerMascheroniConstant) / lam) =
        (∑ x ∈ A.1, Real.exp (v x / lam)) * Real.exp (-Real.eulerMascheroniConstant) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [h1, Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) A.2).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  · rw [← h.real_argmaxEvent hε hlam v hx]
    congr 1
    ext ω
    refine forall₂_congr fun y _ => ?_
    dsimp only
    constructor <;> intro h <;> linarith

/-- **Proposition 3.6 is false as printed** (Strzalecki, p. 31): for one alternative with `v = 0`
and `lam = 1` the printed formula gives `0`, but the social surplus is `γ > 1/2`. -/
theorem proposition_3_6_printed_false :
    IsIIDGumbel (gumbelNoise Unit) (fun e => e) ∧
    ∀ A : Menu Unit, socialSurplus (gumbelNoise Unit) (fun e x => (0 : ℝ) + 1 * e x) A ≠
      1 * Real.log (∑ _x ∈ A.1, Real.exp (0 / 1)) := by
  refine ⟨isIIDGumbel_gumbelNoise Unit, fun A h => ?_⟩
  rw [proposition_3_6 (isIIDGumbel_gumbelNoise Unit) (fun x => measurable_pi_apply x) one_pos
    (fun _ => 0)] at h
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-! ### Welfare and the number of goods -/

/-- **Consumer welfare grows without bound with the number of goods** (Strzalecki, p. 31), for goods
with utilities bounded from below: `V(A) ≥ c + lam log |A| + lam γ` if `v ≥ c` on `A`. -/
theorem claim_3_1_welfare_bound {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) {v : X → ℝ} (A : Menu X)
    {c : ℝ} (hc : ∀ x ∈ A.1, c ≤ v x) :
    c + lam * Real.log A.1.card + lam * Real.eulerMascheroniConstant ≤
      socialSurplus P (fun ω x => v x + lam * ε ω x) A := by
  rw [proposition_3_6 h hε hlam]
  have h0 : (0 : ℝ) < A.1.card := Nat.cast_pos.2 (Finset.card_pos.2 A.2)
  have h1 : A.1.card * Real.exp (c / lam) ≤ ∑ x ∈ A.1, Real.exp (v x / lam) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hc x hx) hlam.le)
  have h2 := Real.log_le_log (mul_pos h0 (Real.exp_pos _)) h1
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hlam.le
  rw [mul_add, mul_div_cancel₀ _ hlam.ne'] at h3
  linarith

/-- **Consumer welfare grows without bound with the number of goods** (Strzalecki, p. 31): for menus
`A n` with `|A n| → ∞` and utilities bounded from below the social surplus tends to infinity. -/
theorem claim_3_1_welfare_unbounded {P : Measure Ω} {ε : Ω → X → ℝ} (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) {lam : ℝ} (hlam : 0 < lam) {v : X → ℝ} {c : ℝ}
    (hc : ∀ x, c ≤ v x) {A : ℕ → Menu X} (hA : Tendsto (fun n => (A n).1.card) atTop atTop) :
    Tendsto (fun n => socialSurplus P (fun ω x => v x + lam * ε ω x) (A n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => claim_3_1_welfare_bound h hε hlam (A n) fun x _ => hc x) ?_
  refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ ?_)
  exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hA)).const_mul_atTop hlam

/-- **Without a lower bound on the utilities the welfare may stay bounded**: with `v(n) = -n log 2`
on `X = ℕ` the social surplus of `{0, …, n}` never exceeds `log 2 + γ`. -/
theorem claim_3_1_welfare_printed_false :
    ∃ v : ℕ → ℝ, ∀ n : ℕ, socialSurplus (gumbelNoise ℕ) (fun e x => v x + 1 * e x)
      ⟨Finset.range (n + 1), by simp⟩ ≤ Real.log 2 + Real.eulerMascheroniConstant := by
  refine ⟨fun n => -(n * Real.log 2), fun n => ?_⟩
  rw [proposition_3_6 (isIIDGumbel_gumbelNoise ℕ) (fun x => measurable_pi_apply x) one_pos, one_mul,
    one_mul]
  have h1 : ∀ k : ℕ, Real.exp (-(k * Real.log 2) / 1) = (1 / 2) ^ k := fun k => by
    rw [div_one, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
  simp only [h1]
  have h2 := sum_geometric_two_le (n + 1)
  have h3 : (0 : ℝ) < ∑ k ∈ Finset.range (n + 1), (1 / 2) ^ k :=
    Finset.sum_pos (fun _ _ => by positivity) (by simp)
  exact add_le_add_left (Real.log_le_log h3 h2) _

end Strzalecki.LogitMixtures
