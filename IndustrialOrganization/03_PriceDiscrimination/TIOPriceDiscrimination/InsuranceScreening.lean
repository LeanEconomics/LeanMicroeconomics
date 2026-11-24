/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.NonlinearTwoType
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-!
# The insurance market as quality discrimination

Tirole, §3.5.3 (pp. 160-162) and Figure 3.8. A consumer with income `I` loses `L` with
probability `θ`. The contract `(p, s)` (premium `p` in all states, reimbursement `s` after an
accident) gives expected utility `θU(I − p − L + s) + (1 − θ)U(I − p)` (`insEU`) and the
risk-neutral monopolist the profit `p − θs` (`insProfit`). `U` is a strictly increasing,
strictly concave, differentiable von Neumann-Morgenstern utility (`InsUtility`, instance
`insCARA`, `U(x) = −e^{−x}`).

Proved:
* (3.16) individual rationality (`eq_3_16`); under full information every profit-maximising
  contract is full insurance `s = L` with binding (3.16), and one exists (`claim_3_5_3_a`);
  Borch's rule `U'(I − p − L + s)/U'(I − p) = 1 ⇔ s = L` (`claim_3_5_3_b`); footnote 69, the
  low type's full-insurance premium is lower (`footnote_3_69`), and the high-risk type would
  like the low-risk full-insurance policy (`claim_3_5_3_g`).
* The partial derivatives `∂u/∂s = θU'`, `∂u/∂p = −(θU'(·) + (1 − θ)U'(·))` and the MRS
  (`claim_3_5_3_c`, `insMRS`); (3.17) `∂MRS/∂θ > 0` (`eq_3_17`); the MRS is strictly increasing
  in `θ` (`claim_3_5_3_d`).
* Sorting: every incentive-compatible menu has `s₂ ≥ s₁` (and `p₂ ≥ p₁`) (`claim_3_5_3_e`).
* No distortion at the top: a feasible menu with `s₂ < L` is strictly improved by moving
  the high-risk type to full insurance along his indifference curve (`claim_3_5_3_f`); every
  optimal menu (`InsOptimal`) has `s₂ = L`, `s₁ ≤ L` and the high risks at their minimal rent
  (`claim_3_5_3_i`, via `ins_improve_low_over`, `ins_improve_high`); distortion at the bottom,
  `s₁ < L` (`claim_3_5_3_j`, by an explicit first-order perturbation `ins_improve_pool`); the
  low risks get zero net surplus (`claim_3_5_3_k`).
* An optimal menu exists for every `InsUtility` (`ins_optimal_exists`, compactness via
  `ins_bounded`), so these "every optimal menu" results are not vacuous.
* Figure 3.8: indifference curves of low risks are steeper, isoprofit lines have slope
  `−(1 − θ)/θ`, tangency on the 45° line (`figure_3_8`, `figure_3_8_isoprofit`); a contract
  accepted by a consumer with positive profit involves positive insurance (`claim_3_5_3_h`).
* Figure 3.8c: below an explicit `lam` threshold in `U'(I − L)`, `U'(I)` the low risks are
  excluded at every optimum and exclusion is optimal (`figure_3_8_c`, `figure_3_8_c_threshold`);
  Figure 3.8d: above an explicit threshold in the full-information premiums every optimum has
  `0 < s₁ < L` (`figure_3_8_d`, `figure_3_8_d_threshold`); footnote 68 (`footnote_3_68`); both
  regimes on a CARA instance (`figure_3_8_cd_instance`).

Departures: `lam` is the proportion of low risks; the thresholds are sufficient conditions, not
the exact switching point; the text's "when the proportion of low-risk consumers is smaller"
(p. 162) is a misprint for "larger" (Figure 3.8 caption; `figure_3_8_cd_instance`).
-/

namespace TIO.PriceDiscrimination

/-! ### The model (§3.5.3, p. 160) -/

/-- A von Neumann-Morgenstern utility for §3.5.3 (Tirole, p. 160): strictly increasing,
strictly concave (risk averse), with derivative `dU > 0` everywhere. -/
structure InsUtility where
  /-- The utility of money. -/
  U : ℝ → ℝ
  /-- Its derivative `U'`. -/
  dU : ℝ → ℝ
  mono : StrictMono U
  concave : StrictConcaveOn ℝ Set.univ U
  deriv : ∀ x, HasDerivAt U (dU x) x
  dU_pos : ∀ x, 0 < dU x

/-- Expected utility `θU(I − p − L + s) + (1 − θ)U(I − p)` of the contract `(p, s)` (Tirole,
p. 160). -/
def insEU (U : ℝ → ℝ) (I L θ p s : ℝ) : ℝ := θ * U (I - p - L + s) + (1 - θ) * U (I - p)

/-- The firm's expected profit `p − θs` (Tirole, p. 160). -/
def insProfit (θ p s : ℝ) : ℝ := p - θ * s

/-- Individual rationality (3.16) (Tirole, p. 161): the contract beats no insurance. -/
def InsIR (U : ℝ → ℝ) (I L θ p s : ℝ) : Prop := insEU U I L θ 0 0 ≤ insEU U I L θ p s

/-- The CARA utility `U(x) = −e^{−x}` is an `InsUtility` (instance of the hypotheses). -/
noncomputable def insCARA : InsUtility where
  U := fun x => -Real.exp (-x)
  dU := fun x => Real.exp (-x)
  mono := fun x y h => by
    simp only [neg_lt_neg_iff]
    exact Real.exp_lt_exp.2 (by linarith)
  concave := by
    have hd : ∀ x, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x)) x := fun x => by
      have h := ((hasDerivAt_neg x).exp).neg
      simp only [mul_neg, mul_one, neg_neg] at h
      exact h
    have hder : deriv (fun x => -Real.exp (-x)) = fun x => Real.exp (-x) :=
      funext fun x => (hd x).deriv
    refine StrictAnti.strictConcaveOn_univ_of_deriv ?_ ?_
    · exact continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    · rw [hder]
      exact fun x y h => Real.exp_lt_exp.2 (by linarith)
  deriv := fun x => by
    have h := ((hasDerivAt_neg x).exp).neg
    simp only [mul_neg, mul_one, neg_neg] at h
    exact h
  dU_pos := fun x => Real.exp_pos _

theorem InsUtility.continuous (u : InsUtility) : Continuous u.U :=
  continuous_iff_continuousAt.2 fun x => (u.deriv x).continuousAt

/-- Full insurance gives the certain income `I − p`. -/
theorem ins_EU_full (U : ℝ → ℝ) (I L θ p : ℝ) : insEU U I L θ p L = U (I - p) := by
  simp only [insEU]; ring_nf

/-- Jensen's inequality for the two-state lottery, weak form. -/
theorem ins_jensen (u : InsUtility) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (y x : ℝ) :
    θ * u.U y + (1 - θ) * u.U x ≤ u.U (θ * y + (1 - θ) * x) := by
  have := u.concave.concaveOn.2 (Set.mem_univ y) (Set.mem_univ x) h0
    (show (0 : ℝ) ≤ 1 - θ by linarith) (by ring)
  simpa only [smul_eq_mul] using this

/-- Jensen's inequality for the two-state lottery, strict form. -/
theorem ins_jensen_strict (u : InsUtility) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {y x : ℝ}
    (hne : y ≠ x) : θ * u.U y + (1 - θ) * u.U x < u.U (θ * y + (1 - θ) * x) := by
  have := u.concave.2 (Set.mem_univ y) (Set.mem_univ x) hne h0
    (show (0 : ℝ) < 1 - θ by linarith) (by ring)
  simpa only [smul_eq_mul] using this

/-- The derivative of a strictly concave utility is strictly decreasing. -/
theorem ins_dU_strictAnti (u : InsUtility) : StrictAnti u.dU := fun x y hxy =>
  (u.concave.lt_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy (u.deriv y)).trans
    (u.concave.slope_lt_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy (u.deriv x))

/-- The tangent line lies above a concave differentiable utility. -/
theorem ins_tangent (u : InsUtility) (x y : ℝ) : u.U y ≤ u.U x + u.dU x * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · have := u.concave.concaveOn.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h
      (u.deriv x)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := u.concave.concaveOn.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h
      (u.deriv x)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-! ### Full information (pp. 160-161) -/

/-- **Equation (3.16)** (Tirole, p. 161): individual rationality reads
`θU(I − p − L + s) + (1 − θ)U(I − p) ≥ θU(I − L) + (1 − θ)U(I)`. -/
theorem eq_3_16 (U : ℝ → ℝ) (I L θ p s : ℝ) :
    InsIR U I L θ p s ↔
      θ * U (I - L) + (1 - θ) * U I ≤ θ * U (I - p - L + s) + (1 - θ) * U (I - p) := by
  simp only [InsIR, insEU, sub_zero, add_zero]

/-- **Claim** (Tirole, §3.5.3, p. 161): "the maximization of the expected profit `(p − θs)`
over the contract `(p, s)` subject to constraint 3.16 implies that `s = L`". For `0 < θ < 1`
and `L ≥ 0` there is a full-insurance contract `(p*, L)` at which (3.16) binds; it maximises
profit subject to (3.16), and every contract satisfying (3.16) with at least its profit is
`(p*, L)` itself. -/
theorem claim_3_5_3_a (u : InsUtility) {I L θ : ℝ} (hL : 0 ≤ L) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ pstar, insEU u.U I L θ pstar L = insEU u.U I L θ 0 0 ∧
      (∀ p s, InsIR u.U I L θ p s → insProfit θ p s ≤ insProfit θ pstar L) ∧
      (∀ p s, InsIR u.U I L θ p s → insProfit θ pstar L ≤ insProfit θ p s →
        s = L ∧ p = pstar) := by
  have hmem : insEU u.U I L θ 0 0 ∈ Set.Icc (u.U (I - L)) (u.U I) := by
    have hle : u.U (I - L) ≤ u.U I := u.mono.monotone (by linarith)
    simp only [insEU, sub_zero, add_zero, Set.mem_Icc]
    constructor <;> nlinarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : I - L ≤ I)
    u.continuous.continuousOn hmem
  refine ⟨I - x, ?_, ?_, ?_⟩
  · rw [ins_EU_full, sub_sub_cancel, hx]
  · intro p s hIR
    have hJ := ins_jensen u hθ0.le hθ1.le (I - p - L + s) (I - p)
    have : u.U x ≤ u.U (θ * (I - p - L + s) + (1 - θ) * (I - p)) := by
      rw [hx]; exact hIR.trans (by simpa only [insEU] using hJ)
    have := u.mono.le_iff_le.1 this
    simp only [insProfit]
    nlinarith
  · intro p s hIR hge
    by_cases hs : s = L
    · subst hs
      refine ⟨rfl, ?_⟩
      have hU : u.U x ≤ u.U (I - p) := by rw [hx, ← ins_EU_full u.U I s θ p]; exact hIR
      have := u.mono.le_iff_le.1 hU
      simp only [insProfit] at hge
      linarith
    · exfalso
      have hJ := ins_jensen_strict u hθ0 hθ1 (y := I - p - L + s) (x := I - p)
        (by intro h; apply hs; linarith)
      have : u.U x < u.U (θ * (I - p - L + s) + (1 - θ) * (I - p)) := by
        rw [hx]; exact lt_of_le_of_lt hIR (by simpa only [insEU] using hJ)
      have := u.mono.lt_iff_lt.1 this
      simp only [insProfit] at hge
      nlinarith

/-- **Claim (Borch's rule)** (Tirole, p. 161): the consumer's rate of substitution between
income in the two states, `U'(I − p − L + s)/U'(I − p)`, equals the firm's `1/1` iff
`I − p − L + s = I − p`, that is `s = L`. -/
theorem claim_3_5_3_b (u : InsUtility) (I L p s : ℝ) :
    u.dU (I - p - L + s) / u.dU (I - p) = 1 ↔ s = L := by
  rw [div_eq_one_iff_eq (u.dU_pos _).ne']
  constructor
  · intro h
    have := (ins_dU_strictAnti u).injective h
    linarith
  · rintro rfl; ring_nf

/-- **Footnote 69** (Tirole, p. 161): under full information the firm "would offer the low type
a lower premium for the service `s = L` because the low type does better without insurance than
the high type". With `L > 0` and `θ₁ < θ₂`, the full-insurance premiums at which (3.16) binds
satisfy `p₁* < p₂*`. -/
theorem footnote_3_69 (u : InsUtility) {I L θ₁ θ₂ p₁ p₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂)
    (h₁ : insEU u.U I L θ₁ p₁ L = insEU u.U I L θ₁ 0 0)
    (h₂ : insEU u.U I L θ₂ p₂ L = insEU u.U I L θ₂ 0 0) : p₁ < p₂ := by
  rw [ins_EU_full] at h₁ h₂
  have hlt : u.U (I - L) < u.U I := u.mono (by linarith)
  have : u.U (I - p₂) < u.U (I - p₁) := by
    rw [h₁, h₂]; simp only [insEU, sub_zero, add_zero]; nlinarith
  have := u.mono.lt_iff_lt.1 this
  linarith

/-- **Claim** (Tirole, p. 162): "the high-risk consumers would like to be able to purchase the
low-risk consumers' full insurance policy": with the binding full-information premiums,
`U(I − p₁*) > U(I − p₂*)`, the high-risk type's full-information utility. -/
theorem claim_3_5_3_g (u : InsUtility) {I L θ₁ θ₂ p₁ p₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂)
    (h₁ : insEU u.U I L θ₁ p₁ L = insEU u.U I L θ₁ 0 0)
    (h₂ : insEU u.U I L θ₂ p₂ L = insEU u.U I L θ₂ 0 0) :
    insEU u.U I L θ₂ p₂ L < insEU u.U I L θ₂ p₁ L := by
  rw [ins_EU_full, ins_EU_full]
  exact u.mono (by linarith [footnote_3_69 u hL h12 h₁ h₂])

/-! ### Screening (pp. 161-162) -/

/-- The marginal rate of substitution between insurance services and income,
`(∂u/∂s)/(−∂u/∂p) = θU'(I − p − L + s)/(θU'(I − p − L + s) + (1 − θ)U'(I − p))` (Tirole,
p. 161). -/
noncomputable def insMRS (dU : ℝ → ℝ) (I L θ p s : ℝ) : ℝ :=
  θ * dU (I - p - L + s) / (θ * dU (I - p - L + s) + (1 - θ) * dU (I - p))

/-- **Claim** (Tirole, p. 161): `∂u/∂s = θU'(I − p − L + s)` and
`∂u/∂p = −(θU'(I − p − L + s) + (1 − θ)U'(I − p))`, so their ratio is `insMRS`. -/
theorem claim_3_5_3_c (u : InsUtility) (I L θ p s : ℝ) :
    HasDerivAt (fun s' => insEU u.U I L θ p s') (θ * u.dU (I - p - L + s)) s ∧
      HasDerivAt (fun p' => insEU u.U I L θ p' s)
        (-(θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p))) p ∧
      insMRS u.dU I L θ p s = θ * u.dU (I - p - L + s) /
        (-(-(θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p)))) := by
  refine ⟨?_, ?_, by simp only [insMRS, neg_neg]⟩
  · have ha : HasDerivAt (fun s' : ℝ => I - p - L + s') 1 s := by
      simpa using (hasDerivAt_id s).const_add (I - p - L)
    have := ((u.deriv (I - p - L + s)).comp s ha).const_mul θ |>.add_const
      ((1 - θ) * u.U (I - p))
    convert this using 1
    · funext t; simp only [insEU, Function.comp_apply]
    · ring
  · have ha : HasDerivAt (fun p' : ℝ => I - p' - L + s) (-1) p := by
      have := ((hasDerivAt_id p).const_sub I).sub_const L |>.add_const s
      simpa using this
    have hb : HasDerivAt (fun p' : ℝ => I - p') (-1) p := by
      simpa using (hasDerivAt_id p).const_sub I
    have := (((u.deriv (I - p - L + s)).comp p ha).const_mul θ).add
      (((u.deriv (I - p)).comp p hb).const_mul (1 - θ))
    convert this using 1
    · funext t; simp only [insEU, Function.comp_apply, Pi.add_apply]
    · ring

/-- The denominator `θA + (1 − θ)B` of the MRS is positive for `A, B > 0`, `θ ∈ [0, 1]`. -/
theorem ins_denom_pos {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < θ * A + (1 - θ) * B := by
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left A B) h0,
    mul_le_mul_of_nonneg_left (min_le_right A B) (sub_nonneg.2 h1), lt_min hA hB]

/-- **Equation (3.17)** (Tirole, p. 161): `∂/∂θ [(∂u/∂s)/(−∂u/∂p)] > 0`. Holding the contract
fixed (so `U'(I − p − L + s) = A > 0`, `U'(I − p) = B > 0`), the MRS `θA/(θA + (1 − θ)B)` has
derivative `AB/(θA + (1 − θ)B)² > 0` at every `θ ∈ [0, 1]`. -/
theorem eq_3_17 (u : InsUtility) (I L p s : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasDerivAt (fun θ' => insMRS u.dU I L θ' p s)
      (u.dU (I - p - L + s) * u.dU (I - p) /
        (θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p)) ^ 2) θ ∧
      0 < u.dU (I - p - L + s) * u.dU (I - p) /
        (θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p)) ^ 2 := by
  set A := u.dU (I - p - L + s)
  set B := u.dU (I - p)
  have hA : 0 < A := u.dU_pos _
  have hB : 0 < B := u.dU_pos _
  have hD : 0 < θ * A + (1 - θ) * B := ins_denom_pos hA hB h0 h1
  refine ⟨?_, by positivity⟩
  have hn : HasDerivAt (fun θ' : ℝ => θ' * A) A θ := by
    simpa using (hasDerivAt_id θ).mul_const A
  have hd : HasDerivAt (fun θ' : ℝ => θ' * A + (1 - θ') * B) (A - B) θ := by
    have := ((hasDerivAt_id θ).mul_const A).add (((hasDerivAt_id θ).const_sub 1).mul_const B)
    convert this using 1
    · funext t; simp only [Pi.add_apply, id]
    · ring
  have := hn.div hd hD.ne'
  convert this using 1
  · funext t; simp only [insMRS, Pi.div_apply, A, B]
  · field_simp
    ring

/-- **Claim** (Tirole, p. 161): "when the probability of accident increases, the consumer is more
eager to buy insurance services": for `0 ≤ θ₁ < θ₂ ≤ 1` the MRS at any contract is strictly
higher for `θ₂`. -/
theorem claim_3_5_3_d (u : InsUtility) (I L p s : ℝ) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂)
    (h1 : θ₂ ≤ 1) : insMRS u.dU I L θ₁ p s < insMRS u.dU I L θ₂ p s := by
  simp only [insMRS]
  set A := u.dU (I - p - L + s)
  set B := u.dU (I - p)
  have hA : 0 < A := u.dU_pos _
  have hB : 0 < B := u.dU_pos _
  rw [div_lt_div_iff₀ (ins_denom_pos hA hB h0 (by linarith))
    (ins_denom_pos hA hB (by linarith) h1)]
  nlinarith [mul_pos (mul_pos hA hB) (sub_pos.2 h12)]

/-- **Claim** (Tirole, p. 161): inequality (3.17) "implies that the only way to discriminate
between the two types of buyers is to induce high-risk consumers to get more insurance:
`s₂ ≥ s₁`". For any menu satisfying both incentive-compatibility constraints, with
`0 ≤ θ₁ < θ₂ ≤ 1`, `s₁ ≤ s₂` and `p₁ ≤ p₂`. Only strict monotonicity of `U` is used. -/
theorem claim_3_5_3_e (u : InsUtility) {I L θ₁ θ₂ p₁ s₁ p₂ s₂ : ℝ} (h0 : 0 ≤ θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ ≤ 1)
    (hIC1 : insEU u.U I L θ₁ p₂ s₂ ≤ insEU u.U I L θ₁ p₁ s₁)
    (hIC2 : insEU u.U I L θ₂ p₁ s₁ ≤ insEU u.U I L θ₂ p₂ s₂) : s₁ ≤ s₂ ∧ p₁ ≤ p₂ := by
  simp only [insEU] at hIC1 hIC2
  set DA := u.U (I - p₁) - u.U (I - p₂)
  set DB := u.U (I - p₁ - L + s₁) - u.U (I - p₂ - L + s₂)
  have hBA : DB ≤ DA := by nlinarith
  have hA : 0 ≤ DA := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hBA)]
  have hB : DB ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hBA)]
  have hp := u.mono.le_iff_le.1 (sub_nonneg.1 hA)
  have hs := u.mono.le_iff_le.1 (sub_nonpos.1 hB)
  constructor <;> linarith

/-- A feasible insurance menu (Tirole, pp. 161-162): `(p₁, s₁)` for type `θ₁`, `(p₂, s₂)` for
type `θ₂`; both individual-rationality constraints (3.16) and both incentive constraints. -/
def InsFeasible (U : ℝ → ℝ) (I L θ₁ θ₂ p₁ s₁ p₂ s₂ : ℝ) : Prop :=
  InsIR U I L θ₁ p₁ s₁ ∧ InsIR U I L θ₂ p₂ s₂ ∧
    insEU U I L θ₁ p₂ s₂ ≤ insEU U I L θ₁ p₁ s₁ ∧ insEU U I L θ₂ p₁ s₁ ≤ insEU U I L θ₂ p₂ s₂

/-- The monopolist's expected profit `lam(p₁ − θ₁s₁) + (1 − lam)(p₂ − θ₂s₂)` (Tirole, p. 162;
`lam` the proportion of low risks). -/
def insMenuProfit (lam θ₁ θ₂ p₁ s₁ p₂ s₂ : ℝ) : ℝ :=
  lam * insProfit θ₁ p₁ s₁ + (1 - lam) * insProfit θ₂ p₂ s₂

/-- **Claim** (Tirole, p. 161, Stiglitz's conclusion "the high-risk consumers get full insurance
(`s₂ = L`)", partial). With `0 < θ₁ < θ₂ < 1` and `lam < 1`, any feasible menu with `s₂ < L`
is strictly improved by replacing `(p₂, s₂)` by the full-insurance contract `(p₂', L)` on the
high-risk type's indifference curve; so at an optimal menu `s₂ ≥ L`. -/
theorem claim_3_5_3_f (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hlam : lam < 1) (hs : s₂ < L)
    (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂) :
    ∃ p₂', InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂' L ∧
      insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ < insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂' L := by
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  set w₂ := I - p₂ - L + s₂
  set w₁ := I - p₂
  have hw : w₂ < w₁ := by simp only [w₂, w₁]; linarith
  have hUw : u.U w₂ < u.U w₁ := u.mono hw
  have hmem : insEU u.U I L θ₂ p₂ s₂ ∈ Set.Icc (u.U w₂) (u.U w₁) := by
    simp only [insEU, Set.mem_Icc]
    constructor <;> nlinarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hw.le u.continuous.continuousOn hmem
  have hnew : insEU u.U I L θ₂ (I - x) L = insEU u.U I L θ₂ p₂ s₂ := by
    rw [ins_EU_full, sub_sub_cancel, hx]
  have hnew1 : insEU u.U I L θ₁ (I - x) L = insEU u.U I L θ₂ p₂ s₂ := by
    rw [ins_EU_full, sub_sub_cancel, hx]
  have h1le : insEU u.U I L θ₂ p₂ s₂ ≤ insEU u.U I L θ₁ p₂ s₂ := by
    simp only [insEU]; nlinarith
  refine ⟨I - x, ⟨hIR1, ?_, ?_, ?_⟩, ?_⟩
  · simp only [InsIR] at hIR2 ⊢; rw [hnew]; exact hIR2
  · rw [hnew1]; exact h1le.trans hIC1
  · rw [hnew]; exact hIC2
  · have hJ := ins_jensen_strict u (by linarith) h1 hw.ne
    have : u.U x < u.U (θ₂ * w₂ + (1 - θ₂) * w₁) := by
      rw [hx]; simpa only [insEU] using hJ
    have hxlt := u.mono.lt_iff_lt.1 this
    simp only [insMenuProfit, insProfit, w₂, w₁] at hxlt ⊢
    nlinarith

/-! ### Figure 3.8 (p. 162) -/

/-- **Figure 3.8** (Tirole, p. 162). In consumption space (`x` = income without accident,
`y` = income after an accident), type `θ`'s utility `θU(y) + (1 − θ)U(x)` has partial
derivatives `(1 − θ)U'(x)` and `θU'(y)`, so its indifference curve has slope
`−(1 − θ)U'(x)/(θU'(y))`. "The low-risk consumers' indifference curve is always steeper than the
high-risk consumers'": for `0 < θ₁ < θ₂` the slope magnitude is strictly larger for `θ₁`; on
the 45° line it equals the isoprofit slope `(1 − θ)/θ`. -/
theorem figure_3_8 (u : InsUtility) {θ θ₁ θ₂ : ℝ} (x y : ℝ) (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) :
    HasDerivAt (fun x' => θ * u.U y + (1 - θ) * u.U x') ((1 - θ) * u.dU x) x ∧
      HasDerivAt (fun y' => θ * u.U y' + (1 - θ) * u.U x) (θ * u.dU y) y ∧
      (1 - θ₂) * u.dU x / (θ₂ * u.dU y) < (1 - θ₁) * u.dU x / (θ₁ * u.dU y) ∧
      (1 - θ) * u.dU x / (θ * u.dU x) = (1 - θ) / θ := by
  have hx := u.dU_pos x
  have hy := u.dU_pos y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ((u.deriv x).const_mul (1 - θ)).const_add (θ * u.U y)
  · simpa using ((u.deriv y).const_mul θ).add_const ((1 - θ) * u.U x)
  · rw [div_lt_div_iff₀ (mul_pos (by linarith) hy) (mul_pos h0 hy)]
    nlinarith [mul_pos (mul_pos hx hy) (sub_pos.2 h12)]
  · rw [mul_comm θ, ← div_div, mul_div_assoc, div_self hx.ne', mul_one]

/-- **Figure 3.8, isoprofit lines** (Tirole, p. 162): in consumption coordinates
`x = I − p`, `y = I − p − L + s` the profit is `I − θL − (1 − θ)x − θy`, a line of slope
`−(1 − θ)/θ`. -/
theorem figure_3_8_isoprofit (I L θ p s : ℝ) :
    insProfit θ p s = I - θ * L - (1 - θ) * (I - p) - θ * (I - p - L + s) := by
  simp only [insProfit]; ring

/-- **Claim** (Tirole, p. 162): "to generate gains from trade between the risk-neutral insurance
company and the risk-averse low-risk customers, this point must ... involve positive insurance".
A contract accepted by a type-`θ` consumer (3.16) with `s ≤ 0` earns the firm at most zero
(`0 ≤ θ ≤ 1`, `L ≥ 0`). -/
theorem claim_3_5_3_h (u : InsUtility) {I L θ p s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hL : 0 ≤ L)
    (hs : s ≤ 0) (hIR : InsIR u.U I L θ p s) : insProfit θ p s ≤ 0 := by
  simp only [InsIR, insEU, sub_zero, add_zero] at hIR
  have t1 := ins_tangent u (I - L) (I - p - L + s)
  have t2 := ins_tangent u I (I - p)
  have hAB : u.dU I ≤ u.dU (I - L) := (ins_dU_strictAnti u).antitone (by linarith)
  have hB := u.dU_pos I
  simp only [insProfit]
  by_contra hc
  push Not at hc
  -- the tangent bound gives `0 ≤ θA(s − p) + (1 − θ)B(−p)` with `A ≥ B > 0`
  have key : 0 ≤ θ * (u.dU (I - L) * (s - p)) + (1 - θ) * (u.dU I * (-p)) := by
    have e1 : I - p - L + s - (I - L) = s - p := by ring
    have e2 : I - p - I = -p := by ring
    rw [e1] at t1
    rw [e2] at t2
    nlinarith
  rcases le_or_gt (s - p) 0 with ha | ha
  · have : u.dU (I - L) * (s - p) ≤ u.dU I * (s - p) := mul_le_mul_of_nonpos_right hAB ha
    nlinarith
  · nlinarith

/-! ### The monopoly optimum: Stiglitz's conclusion (p. 161) -/

/-- Expected utility at the no-insurance point `E`. -/
theorem ins_EU_E (U : ℝ → ℝ) (I L θ : ℝ) :
    insEU U I L θ 0 0 = θ * U (I - L) + (1 - θ) * U I := by
  simp only [insEU, sub_zero, add_zero]

/-- The firm's profit is `I − θL` minus the consumer's mean consumption. -/
theorem ins_profit_mean (I L θ p s : ℝ) :
    insProfit θ p s = I - θ * L - (θ * (I - p - L + s) + (1 - θ) * (I - p)) := by
  simp only [insProfit]; ring

/-- The difference between two types' utilities of one contract. -/
theorem ins_EU_sub (U : ℝ → ℝ) (I L θ₁ θ₂ p s : ℝ) :
    insEU U I L θ₂ p s - insEU U I L θ₁ p s =
      (θ₂ - θ₁) * (U (I - p - L + s) - U (I - p)) := by
  simp only [insEU]; ring

/-- The higher risk values the no-insurance point `E` less (`L ≥ 0`). -/
theorem ins_EU_E_le (u : InsUtility) {I L θ₁ θ₂ : ℝ} (hL : 0 ≤ L) (h12 : θ₁ ≤ θ₂) :
    insEU u.U I L θ₂ 0 0 ≤ insEU u.U I L θ₁ 0 0 := by
  have h := ins_EU_sub u.U I L θ₁ θ₂ 0 0
  have hU : u.U (I - 0 - L + 0) ≤ u.U (I - 0) := u.mono.monotone (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hU)]

/-- The higher risk values the no-insurance point `E` strictly less (`L > 0`). -/
theorem ins_EU_E_lt (u : InsUtility) {I L θ₁ θ₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂) :
    insEU u.U I L θ₂ 0 0 < insEU u.U I L θ₁ 0 0 := by
  have h := ins_EU_sub u.U I L θ₁ θ₂ 0 0
  have hU : u.U (I - 0 - L + 0) < u.U (I - 0) := u.mono (by linarith)
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hU)]

/-- Utility is weakly decreasing in the premium. -/
theorem ins_EU_anti_p (u : InsUtility) {I L θ p p' s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : p ≤ p') : insEU u.U I L θ p' s ≤ insEU u.U I L θ p s := by
  have a := u.mono.monotone (show I - p' - L + s ≤ I - p - L + s by linarith)
  have b := u.mono.monotone (show I - p' ≤ I - p by linarith)
  simp only [insEU]
  nlinarith [mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1)]

/-- A menu is optimal for the monopolist (Tirole, p. 162): it is feasible (`InsFeasible`) and
no feasible menu earns a higher expected profit `insMenuProfit`. -/
def InsOptimal (U : ℝ → ℝ) (I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ) : Prop :=
  InsFeasible U I L θ₁ θ₂ p₁ s₁ p₂ s₂ ∧
    ∀ q₁ t₁ q₂ t₂, InsFeasible U I L θ₁ θ₂ q₁ t₁ q₂ t₂ →
      insMenuProfit lam θ₁ θ₂ q₁ t₁ q₂ t₂ ≤ insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂

/-- Over-insuring the low risks (`s₁ > L`) is strictly improvable: pooling both types at the
full-insurance contract on the low risk's indifference curve is feasible and strictly more
profitable (`0 ≤ lam < 1`). -/
theorem ins_improve_low_over (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 ≤ L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hs : L < s₁) (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂) :
    ∃ q, InsFeasible u.U I L θ₁ θ₂ q L q L ∧
      insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ < insMenuProfit lam θ₁ θ₂ q L q L := by
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  have hxy : I - p₁ < I - p₁ - L + s₁ := by linarith
  have hUxy := u.mono hxy
  have hmem : insEU u.U I L θ₁ p₁ s₁ ∈ Set.Icc (u.U (I - p₁)) (u.U (I - p₁ - L + s₁)) := by
    simp only [insEU, Set.mem_Icc]
    constructor <;> nlinarith
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hxy.le u.continuous.continuousOn hmem
  have hfull : ∀ θ, insEU u.U I L θ (I - c) L = u.U c := fun θ => by
    rw [ins_EU_full, sub_sub_cancel]
  refine ⟨I - c, ⟨?_, ?_, le_rfl, le_rfl⟩, ?_⟩
  · simp only [InsIR] at hIR1 ⊢; rw [hfull, hc]; exact hIR1
  · simp only [InsIR] at hIR1 ⊢; rw [hfull, hc]; exact (ins_EU_E_le u hL h12.le).trans hIR1
  · have hm1 : c ≤ θ₁ * (I - p₁ - L + s₁) + (1 - θ₁) * (I - p₁) := by
      apply u.mono.le_iff_le.1
      rw [hc]; exact ins_jensen u h0.le (by linarith) _ _
    have hd : insEU u.U I L θ₁ p₁ s₁ < insEU u.U I L θ₂ p₁ s₁ := by
      have := ins_EU_sub u.U I L θ₁ θ₂ p₁ s₁
      nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hUxy)]
    have hm2 : c < θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) := by
      apply u.mono.lt_iff_lt.1
      rw [hc]
      exact hd.trans_le (hIC2.trans (ins_jensen u (by linarith) h1.le _ _))
    simp only [insMenuProfit, insProfit]
    nlinarith [mul_nonneg hl0 (sub_nonneg.2 hm1), mul_pos (sub_pos.2 hl1) (sub_pos.2 hm2)]

/-- If `s₁ ≤ L` and the high risks are not fully insured at their minimal rent
`max(u(p₁, s₁, θ₂), u(0, 0, θ₂))`, replacing their contract by that full-insurance contract is
feasible and strictly more profitable (`lam < 1`). -/
theorem ins_improve_high (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 ≤ L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl1 : lam < 1) (hs₁ : s₁ ≤ L)
    (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂)
    (hne : s₂ ≠ L ∨
      max (insEU u.U I L θ₂ p₁ s₁) (insEU u.U I L θ₂ 0 0) < insEU u.U I L θ₂ p₂ s₂) :
    ∃ q, InsFeasible u.U I L θ₁ θ₂ p₁ s₁ q L ∧
      insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ < insMenuProfit lam θ₁ θ₂ p₁ s₁ q L := by
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  simp only [InsIR] at hIR1 hIR2
  set v := max (insEU u.U I L θ₂ p₁ s₁) (insEU u.U I L θ₂ 0 0) with hv
  have hv2 : v ≤ insEU u.U I L θ₂ p₂ s₂ := max_le hIC2 hIR2
  have hlo : u.U (I - L) ≤ v := by
    refine le_trans ?_ (le_max_right _ _)
    have := u.mono.monotone (show I - L ≤ I by linarith)
    rw [ins_EU_E]; nlinarith
  set hi := max (I - p₂ - L + s₂) (I - p₂)
  have hhi : insEU u.U I L θ₂ p₂ s₂ ≤ u.U hi := by
    have a := u.mono.monotone (le_max_left (I - p₂ - L + s₂) (I - p₂))
    have b := u.mono.monotone (le_max_right (I - p₂ - L + s₂) (I - p₂))
    simp only [insEU]; nlinarith
  have hlohi : I - L ≤ hi := u.mono.le_iff_le.1 ((hlo.trans hv2).trans hhi)
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hlohi u.continuous.continuousOn
    (Set.mem_Icc.2 ⟨hlo, hv2.trans hhi⟩)
  have hfull : ∀ θ, insEU u.U I L θ (I - c) L = u.U c := fun θ => by
    rw [ins_EU_full, sub_sub_cancel]
  have h21 : insEU u.U I L θ₂ p₁ s₁ ≤ insEU u.U I L θ₁ p₁ s₁ := by
    have := ins_EU_sub u.U I L θ₁ θ₂ p₁ s₁
    have hU := u.mono.monotone (show I - p₁ - L + s₁ ≤ I - p₁ by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h12.le) (sub_nonneg.2 hU)]
  refine ⟨I - c, ⟨hIR1, ?_, ?_, ?_⟩, ?_⟩
  · simp only [InsIR]; rw [hfull, hc]; exact le_max_right _ _
  · rw [hfull, hc]
    exact max_le h21 ((ins_EU_E_le u hL h12.le).trans hIR1)
  · rw [hfull, hc]; exact le_max_left _ _
  · have hm2 : c < θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) := by
      apply u.mono.lt_iff_lt.1
      rw [hc]
      rcases hne with h | h
      · exact hv2.trans_lt (ins_jensen_strict u (by linarith) h1 (by intro e; apply h; linarith))
      · exact h.trans_le (ins_jensen u (by linarith) h1.le _ _)
    simp only [insMenuProfit, insProfit]
    nlinarith [mul_pos (sub_pos.2 hl1) (sub_pos.2 hm2)]

/-- **Claim (Stiglitz's conclusion, no distortion at the top)** (Tirole, p. 161): "the
high-risk consumers get full insurance (`s₂ = L`)". With `L ≥ 0`, `0 < θ₁ < θ₂ < 1` and
`0 ≤ lam < 1`, every optimal menu has `s₂ = L` (neither under- nor over-insurance), `s₁ ≤ L`,
and the high risks get exactly the minimal utility compatible with (3.16) and their incentive
constraint: `u(p₂, s₂, θ₂) = max(u(p₁, s₁, θ₂), u(0, 0, θ₂))`. -/
theorem claim_3_5_3_i (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 ≤ L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) :
    s₁ ≤ L ∧ s₂ = L ∧
      insEU u.U I L θ₂ p₂ s₂ = max (insEU u.U I L θ₂ p₁ s₁) (insEU u.U I L θ₂ 0 0) := by
  obtain ⟨hF, hmax⟩ := hO
  have hs₁ : s₁ ≤ L := by
    by_contra h
    obtain ⟨q, hq, hlt⟩ := ins_improve_low_over u hL h0 h12 h1 hl0 hl1 (not_le.1 h) hF
    exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)
  have hs₂ : s₂ = L := by
    by_contra h
    obtain ⟨q, hq, hlt⟩ := ins_improve_high u hL h0 h12 h1 hl1 hs₁ hF (Or.inl h)
    exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)
  refine ⟨hs₁, hs₂, le_antisymm ?_ (max_le hF.2.2.2 hF.2.1)⟩
  by_contra h
  obtain ⟨q, hq, hlt⟩ := ins_improve_high u hL h0 h12 h1 hl1 hs₁ hF (Or.inr (not_le.1 h))
  exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)

/-- First-order lemma: if `g(0) ≥ 0` and `g'(0) > 0` then `g(t) > 0` for all small `t > 0`. -/
theorem ins_eventually_pos {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h0 : 0 ≤ g 0)
    (hd : 0 < g') : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g t := by
  filter_upwards [hg.tendsto_slope_zero_right.eventually_const_lt hd, self_mem_nhdsWithin]
    with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : (0 : ℝ) < t := htp
  have := mul_pos htp' ht
  rw [← mul_assoc, mul_inv_cancel₀ htp'.ne', one_mul] at this
  linarith

/-- The derivative of `t ↦ U(c + bt)` at `0` is `U'(c) b`. -/
theorem ins_hasDerivAt_affine (u : InsUtility) (c b : ℝ) :
    HasDerivAt (fun t => u.U (c + b * t)) (u.dU c * b) 0 := by
  have ha : HasDerivAt (fun t : ℝ => c + b * t) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add c
  have := (u.deriv (c + b * 0)).comp 0 ha
  simpa [Function.comp_def] using this

/-- The contract `(p − at, L + (b − a)t)` gives consumption `I − p + at` without and
`I − p + bt` after an accident. -/
theorem ins_EU_shift (U : ℝ → ℝ) (I L θ p a b t : ℝ) :
    insEU U I L θ (p - a * t) (L + (b - a) * t) =
      θ * U (I - p + b * t) + (1 - θ) * U (I - p + a * t) := by
  simp only [insEU]; ring_nf

/-- A first-order perturbation of a pooling full-insurance menu `(p, L), (p, L)`: move the
low risks to consumption `(c + u₁t, c + v₁t)` and the high risks to `(c + u₂t, c + u₂t)`
(`c = I − p`). If the low risk's utility rises at first order, both incentive constraints become
slack at first order and profit rises, the perturbed menu is feasible and strictly more
profitable for small `t > 0` (`L > 0`). -/
theorem ins_improve_pool_dir (u : InsUtility) {I L θ₁ θ₂ lam p : ℝ} (hL : 0 < L)
    (h12 : θ₁ < θ₂) (u₁ v₁ u₂ : ℝ) (hm1 : 0 < θ₁ * v₁ + (1 - θ₁) * u₁)
    (hic1 : u₂ < θ₁ * v₁ + (1 - θ₁) * u₁) (hic2 : θ₂ * v₁ + (1 - θ₂) * u₁ < u₂)
    (hprof : lam * (θ₁ * v₁ + (1 - θ₁) * u₁) + (1 - lam) * u₂ < 0)
    (hF : InsFeasible u.U I L θ₁ θ₂ p L p L) :
    ∃ t, InsFeasible u.U I L θ₁ θ₂ (p - u₁ * t) (L + (v₁ - u₁) * t) (p - u₂ * t) L ∧
      insMenuProfit lam θ₁ θ₂ p L p L <
        insMenuProfit lam θ₁ θ₂ (p - u₁ * t) (L + (v₁ - u₁) * t) (p - u₂ * t) L := by
  obtain ⟨hIR1, -, -, -⟩ := hF
  simp only [InsIR] at hIR1
  rw [ins_EU_full] at hIR1
  have hD : 0 < u.dU (I - p) := u.dU_pos _
  have hE := ins_EU_E_lt u (I := I) hL h12
  have hd1 := ((ins_hasDerivAt_affine u (I - p) v₁).const_mul θ₁).add
    ((ins_hasDerivAt_affine u (I - p) u₁).const_mul (1 - θ₁))
  have hd2 := ((ins_hasDerivAt_affine u (I - p) v₁).const_mul θ₂).add
    ((ins_hasDerivAt_affine u (I - p) u₁).const_mul (1 - θ₂))
  have hd3 := ins_hasDerivAt_affine u (I - p) u₂
  have e1 := ins_eventually_pos (hd1.sub_const (insEU u.U I L θ₁ 0 0))
    (by simp only [Pi.add_apply, mul_zero, add_zero]; linarith)
    (by nlinarith [mul_pos hD hm1])
  have e3 := ins_eventually_pos (hd1.sub hd3)
    (by simp only [Pi.add_apply, Pi.sub_apply, mul_zero, add_zero]; linarith)
    (by nlinarith [mul_pos hD (sub_pos.2 hic1)])
  have e4 := ins_eventually_pos (hd3.sub hd2)
    (by simp only [Pi.add_apply, Pi.sub_apply, mul_zero, add_zero]; linarith)
    (by nlinarith [mul_pos hD (sub_pos.2 hic2)])
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      insEU u.U I L θ₂ 0 0 < u.U (I - p + u₂ * t) := by
    have ht := (hd3.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [mul_zero, add_zero] at ht
    exact ht.eventually_const_lt (by linarith)
  obtain ⟨t, ⟨⟨h1t, h2t⟩, h3t, h4t⟩, htp⟩ :=
    (((e1.and e2).and (e3.and e4)).and self_mem_nhdsWithin).exists
  have htp' : (0 : ℝ) < t := htp
  simp only [Pi.add_apply, Pi.sub_apply] at h1t h3t h4t
  have hfull2 : ∀ θ, insEU u.U I L θ (p - u₂ * t) L = u.U (I - p + u₂ * t) := fun θ => by
    rw [ins_EU_full]; ring_nf
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [InsIR]; rw [ins_EU_shift]; linarith
  · simp only [InsIR]; rw [hfull2]; linarith
  · rw [ins_EU_shift, hfull2]; linarith
  · rw [ins_EU_shift, hfull2]; linarith
  · simp only [insMenuProfit, insProfit]
    nlinarith [mul_pos htp' (neg_pos.2 hprof)]

/-- A pooling full-insurance menu `(p, L), (p, L)` is never optimal (`L > 0`, `0 < θ₁ < θ₂ < 1`,
`0 ≤ lam < 1`): an explicit first-order perturbation improves it. -/
theorem ins_improve_pool (u : InsUtility) {I L θ₁ θ₂ lam p : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hF : InsFeasible u.U I L θ₁ θ₂ p L p L) :
    ∃ q₁ t₁ q₂, InsFeasible u.U I L θ₁ θ₂ q₁ t₁ q₂ L ∧
      insMenuProfit lam θ₁ θ₂ p L p L < insMenuProfit lam θ₁ θ₂ q₁ t₁ q₂ L := by
  have hδ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have hη : 0 < (1 - lam) * (θ₂ - θ₁) / 4 := by
    have := mul_pos (sub_pos.2 hl1) hδ; positivity
  have hηle : (1 - lam) * (θ₂ - θ₁) / 4 ≤ (θ₂ - θ₁) / 4 := by
    have := mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 by linarith) hδ.le
    linarith
  have hm1 : θ₁ * (-(1 - θ₁)) + (1 - θ₁) * (θ₁ + (1 - lam) * (θ₂ - θ₁) / 4) =
      (1 - θ₁) * ((1 - lam) * (θ₂ - θ₁) / 4) := by ring
  have hm2 : θ₂ * (-(1 - θ₁)) + (1 - θ₂) * (θ₁ + (1 - lam) * (θ₂ - θ₁) / 4) =
      -(θ₂ - θ₁) + (1 - θ₂) * ((1 - lam) * (θ₂ - θ₁) / 4) := by ring
  have hpos : 0 < (1 - θ₁) * ((1 - lam) * (θ₂ - θ₁) / 4) :=
    mul_pos (by linarith) hη
  have hle1 : (1 - θ₂) * ((1 - lam) * (θ₂ - θ₁) / 4) ≤ (θ₂ - θ₁) / 4 := by
    have := mul_le_mul_of_nonneg_right (show 1 - θ₂ ≤ 1 by linarith) hη.le
    linarith
  have hle2 : lam * ((1 - θ₁) * ((1 - lam) * (θ₂ - θ₁) / 4)) ≤
      (1 - lam) * (θ₂ - θ₁) / 4 := by
    have a := mul_le_mul_of_nonneg_right (show 1 - θ₁ ≤ 1 by linarith) hη.le
    have b := mul_le_mul_of_nonneg_left a hl0
    have c := mul_le_mul_of_nonneg_right (show lam ≤ 1 by linarith) hη.le
    nlinarith
  obtain ⟨t, hFt, hlt⟩ := ins_improve_pool_dir u hL h12 (lam := lam)
    (θ₁ + (1 - lam) * (θ₂ - θ₁) / 4) (-(1 - θ₁)) (-((θ₂ - θ₁) / 2))
    (by rw [hm1]; exact hpos) (by rw [hm1]; linarith) (by rw [hm2]; linarith)
    (by rw [hm1]; nlinarith) hF
  exact ⟨_, _, _, hFt, hlt⟩

/-- **Claim (Stiglitz's conclusion, distortion at the bottom)** (Tirole, p. 161): "the
low-risk consumers get suboptimal insurance (`s₁ < L`)". With `L > 0`, `0 < θ₁ < θ₂ < 1` and
`0 ≤ lam < 1`, every optimal menu has `s₁ < L` (and `s₂ = L`, `claim_3_5_3_i`). -/
theorem claim_3_5_3_j (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) : s₁ < L := by
  obtain ⟨hs₁, hs₂, -⟩ := claim_3_5_3_i u hL.le h0 h12 h1 hl0 hl1 hO
  rcases hs₁.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨hF, hmax⟩ := hO
  rw [h, hs₂] at hF hmax
  have hp : p₁ = p₂ := by
    have a := hF.2.2.1
    have b := hF.2.2.2
    rw [ins_EU_full, ins_EU_full] at a b
    have := u.mono.le_iff_le.1 a
    have := u.mono.le_iff_le.1 b
    linarith
  rw [hp] at hF hmax
  obtain ⟨q₁, t₁, q₂, hq, hlt⟩ := ins_improve_pool u hL h0 h12 h1 hl0 hl1 hF
  exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)

/-- **Claim (Figure 3.8c-d, zero surplus for low risks)** (Tirole, p. 162): the low-risk
consumers "do not derive a net surplus from the possibility of insurance". With `L > 0`,
`0 < θ₁ < θ₂ < 1` and `0 < lam < 1`, every optimal menu makes (3.16) bind for type `θ₁`. -/
theorem claim_3_5_3_k (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) :
    insEU u.U I L θ₁ p₁ s₁ = insEU u.U I L θ₁ 0 0 := by
  obtain ⟨-, hs₂, hv⟩ := claim_3_5_3_i u hL.le h0 h12 h1 hl0.le hl1 hO
  have hs₁ := claim_3_5_3_j u hL h0 h12 h1 hl0.le hl1 hO
  obtain ⟨hF, hmax⟩ := hO
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  simp only [InsIR] at hIR1
  by_contra hne
  have hslack : insEU u.U I L θ₁ 0 0 < insEU u.U I L θ₁ p₁ s₁ :=
    lt_of_le_of_ne hIR1 (fun h => hne h.symm)
  have h21 : insEU u.U I L θ₂ p₁ s₁ < insEU u.U I L θ₁ p₁ s₁ := by
    have := ins_EU_sub u.U I L θ₁ θ₂ p₁ s₁
    have hU := u.mono (show I - p₁ - L + s₁ < I - p₁ by linarith)
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hU)]
  have hIC1s : insEU u.U I L θ₁ p₂ s₂ < insEU u.U I L θ₁ p₁ s₁ := by
    have e : insEU u.U I L θ₁ p₂ s₂ = insEU u.U I L θ₂ p₂ s₂ := by
      rw [hs₂, ins_EU_full, ins_EU_full]
    rw [e, hv]
    exact max_lt h21 ((ins_EU_E_le u hL.le h12.le).trans_lt hslack)
  have hcont : Continuous (fun t => insEU u.U I L θ₁ (p₁ + t) s₁) := by
    have hU := u.continuous
    simp only [insEU]
    fun_prop
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  obtain ⟨t, ⟨h1t, h2t⟩, htp⟩ :=
    (((ht.eventually_const_lt hslack).and (ht.eventually_const_lt hIC1s)).and
      self_mem_nhdsWithin).exists
  have htp' : (0 : ℝ) < t := htp
  have hnew : InsFeasible u.U I L θ₁ θ₂ (p₁ + t) s₁ p₂ s₂ :=
    ⟨h1t.le, hIR2, h2t.le,
      (ins_EU_anti_p u (h0.trans h12).le h1.le (by linarith)).trans hIC2⟩
  have := hmax _ _ _ _ hnew
  simp only [insMenuProfit, insProfit] at this
  nlinarith [mul_pos hl0 htp']

/-! ### Figure 3.8c-d (p. 162): exclusion or service of the low risks -/

/-- The low-risk profit bound: if a contract satisfies (3.16) for type `θ`, then
`U'(I − L)(p − θs) ≤ (1 − θ)(U'(I − L) − U'(I)) p` (tangent lines of `U` at `I − L` and `I`). In
particular a contract with `p ≤ 0` earns at most zero. -/
theorem ins_low_profit_bound (u : InsUtility) {I L θ p s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hIR : InsIR u.U I L θ p s) :
    u.dU (I - L) * insProfit θ p s ≤ (1 - θ) * (u.dU (I - L) - u.dU I) * p := by
  simp only [InsIR, insEU, sub_zero, add_zero] at hIR
  have tA := ins_tangent u (I - L) (I - p - L + s)
  have tB := ins_tangent u I (I - p)
  rw [show I - p - L + s - (I - L) = s - p by ring] at tA
  rw [show I - p - I = -p by ring] at tB
  simp only [insProfit]
  nlinarith [mul_le_mul_of_nonneg_left tA h0, mul_le_mul_of_nonneg_left tB (sub_nonneg.2 h1)]

/-- The key estimate behind Figure 3.8c. Let `p₂*` be the high risk's full-information premium
and suppose `lam (1 − θ₁)(U'(I − L) − U'(I)) < (1 − lam)(θ₂ − θ₁)U'(I)`. Then every feasible menu
earns at most `(1 − lam)(p₂* − θ₂L)`, the profit of excluding the low risks, and a menu earning
that much gives the low risks the null contract `(0, 0)`. -/
theorem ins_exclusion_bound (u : InsUtility) {I L θ₁ θ₂ lam p₂s p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam)
    (hthr : lam * (1 - θ₁) * (u.dU (I - L) - u.dU I) < (1 - lam) * (θ₂ - θ₁) * u.dU I)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0)
    (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂) :
    insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ ≤ (1 - lam) * (p₂s - θ₂ * L) ∧
      ((1 - lam) * (p₂s - θ₂ * L) ≤ insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ →
        p₁ = 0 ∧ s₁ = 0) := by
  obtain ⟨hIR1, hIR2, -, hIC2⟩ := hF
  have hθ1 : 0 < 1 - θ₁ := by linarith
  have hb := u.dU_pos I
  have hab : u.dU I < u.dU (I - L) := ins_dU_strictAnti u (by linarith)
  have ha : 0 < u.dU (I - L) := hb.trans hab
  have hK : 0 < (1 - θ₁) * (u.dU (I - L) - u.dU I) := mul_pos hθ1 (sub_pos.2 hab)
  have hl1 : lam < 1 := by
    by_contra h
    push Not at h
    have := mul_pos (sub_pos.2 h12) hb
    nlinarith [mul_pos hl0 hK]
  have hbound := ins_low_profit_bound u h0.le (by linarith) hIR1
  have hc : u.U (I - p₂s) = insEU u.U I L θ₂ 0 0 := by rw [← hp₂, ins_EU_full]
  have hcl : I - L ≤ I - p₂s := by
    apply u.mono.le_iff_le.1
    have := u.mono.monotone (show I - L ≤ I by linarith)
    rw [hc, ins_EU_E]; nlinarith
  have hdc : u.dU (I - p₂s) ≤ u.dU (I - L) := (ins_dU_strictAnti u).antitone hcl
  have hdcpos := u.dU_pos (I - p₂s)
  have hJ : insEU u.U I L θ₂ p₂ s₂ ≤
      u.U (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂)) := ins_jensen u (by linarith) h1.le _ _
  have htan := ins_tangent u (I - p₂s) (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂))
  have hm2c : I - p₂s ≤ θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) :=
    u.mono.le_iff_le.1 (by rw [hc]; exact hIR2.trans hJ)
  have hprof : insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ - (1 - lam) * (p₂s - θ₂ * L) =
      lam * insProfit θ₁ p₁ s₁ +
        (1 - lam) * ((I - p₂s) - (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂))) := by
    simp only [insMenuProfit, insProfit]; ring
  rcases lt_or_ge 0 p₁ with hp | hp
  · -- the low risks buy positive premium: strictly worse than exclusion
    have tB := ins_tangent u I (I - p₁)
    rw [show I - p₁ - I = -p₁ by ring] at tB
    have hIR1' := hIR1
    simp only [InsIR, insEU, sub_zero, add_zero] at hIR1'
    have hBneg : u.U (I - p₁) - u.U I ≤ -(u.dU I * p₁) := by linarith
    have hbp : 0 < u.dU I * p₁ := mul_pos hb hp
    have hA : u.U (I - L) ≤ u.U (I - p₁ - L + s₁) := by
      by_contra h
      push Not at h
      nlinarith [mul_pos h0 (sub_pos.2 h), mul_pos hθ1 (show 0 < u.U I - u.U (I - p₁) by linarith)]
    have hΔ : (θ₂ - θ₁) * (u.dU I * p₁) ≤
        insEU u.U I L θ₂ p₁ s₁ - insEU u.U I L θ₂ 0 0 := by
      rw [ins_EU_E]
      simp only [insEU]
      nlinarith [mul_nonneg (sub_nonneg.2 h12.le) (sub_nonneg.2 hA),
        mul_le_mul_of_nonneg_left hBneg (sub_nonneg.2 h12.le)]
    have hstep : (θ₂ - θ₁) * (u.dU I * p₁) ≤ u.dU (I - p₂s) *
        (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) - (I - p₂s)) := by
      linarith
    have hlhs : 0 < (θ₂ - θ₁) * (u.dU I * p₁) := mul_pos (sub_pos.2 h12) hbp
    have hgap := pos_of_mul_pos_right (hlhs.trans_le hstep) hdcpos.le
    have ha2 := mul_le_mul_of_nonneg_right hdc hgap.le
    have X1 := mul_le_mul_of_nonneg_left hbound hl0.le
    have X2 := mul_le_mul_of_nonneg_left (hstep.trans ha2) (sub_nonneg.2 hl1.le)
    have X3 := mul_lt_mul_of_pos_right hthr hp
    have key : u.dU (I - L) *
        (insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ - (1 - lam) * (p₂s - θ₂ * L)) < 0 := by
      rw [hprof]; linarith
    have hneg := neg_of_mul_neg_right key ha.le
    exact ⟨by linarith, fun h => absurd h (by linarith)⟩
  · -- the low risks pay `p₁ ≤ 0`: they earn the firm at most zero
    have hπ1 : insProfit θ₁ p₁ s₁ ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos ha h, mul_nonpos_of_nonneg_of_nonpos hK.le hp]
    have Y1 := mul_nonpos_of_nonneg_of_nonpos hl0.le hπ1
    have Y2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hl1.le) (sub_nonpos.2 hm2c)
    refine ⟨by linarith, fun h => ?_⟩
    have hπ0 : insProfit θ₁ p₁ s₁ = 0 := by
      refine le_antisymm hπ1 ?_
      by_contra h'
      push Not at h'
      nlinarith [mul_neg_of_pos_of_neg hl0 h']
    rw [hπ0, mul_zero] at hbound
    have hp0 : p₁ = 0 := by
      refine le_antisymm hp ?_
      by_contra h'
      push Not at h'
      nlinarith [mul_pos hK (neg_pos.2 h')]
    refine ⟨hp0, ?_⟩
    simp only [insProfit, hp0, zero_sub, neg_eq_zero, mul_eq_zero] at hπ0
    exact hπ0.resolve_left h0.ne'

/-- **Figure 3.8c** (Tirole, p. 162): "`lam` small. Low-risk consumers do not buy insurance";
the high risks get full insurance at zero net surplus (point `c₂ = A₂`). Precisely: let `L > 0`,
`0 < θ₁ < θ₂ < 1`, `0 < lam` and
`lam (1 − θ₁)(U'(I − L) − U'(I)) < (1 − lam)(θ₂ − θ₁)U'(I)`, and let `p₂*` be the high risk's
full-information premium. Then excluding the low risks (null contract `(0, 0)`) and selling
`(p₂*, L)` to the high risks is optimal, and every optimal menu gives the low risks `(0, 0)`. -/
theorem figure_3_8_c (u : InsUtility) {I L θ₁ θ₂ lam p₂s : ℝ} (hL : 0 < L) (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam)
    (hthr : lam * (1 - θ₁) * (u.dU (I - L) - u.dU I) < (1 - lam) * (θ₂ - θ₁) * u.dU I)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0) :
    InsOptimal u.U I L θ₁ θ₂ lam 0 0 p₂s L ∧
      ∀ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ → p₁ = 0 ∧ s₁ = 0 := by
  have hFE : InsFeasible u.U I L θ₁ θ₂ 0 0 p₂s L := by
    refine ⟨le_rfl, hp₂.ge, ?_, hp₂.ge⟩
    rw [ins_EU_full, ← ins_EU_full u.U I L θ₂ p₂s, hp₂]
    exact ins_EU_E_le u hL.le h12.le
  have hE : insMenuProfit lam θ₁ θ₂ 0 0 p₂s L = (1 - lam) * (p₂s - θ₂ * L) := by
    simp only [insMenuProfit, insProfit]; ring
  refine ⟨⟨hFE, fun q₁ t₁ q₂ t₂ hq => ?_⟩, fun p₁ s₁ p₂ s₂ hO => ?_⟩
  · rw [hE]; exact (ins_exclusion_bound u hL h0 h12 h1 hl0 hthr hp₂ hq).1
  · refine (ins_exclusion_bound u hL h0 h12 h1 hl0 hthr hp₂ hO.1).2 ?_
    rw [← hE]; exact hO.2 _ _ _ _ hFE

/-- **Figure 3.8c, threshold** (Tirole, p. 162): the condition of `figure_3_8_c` holds for every
`lam` below the explicit threshold
`(θ₂ − θ₁)U'(I) / ((1 − θ₁)(U'(I − L) − U'(I)) + (θ₂ − θ₁)U'(I)) > 0`. -/
theorem figure_3_8_c_threshold (u : InsUtility) {I L θ₁ θ₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂)
    (h1 : θ₂ < 1) : ∃ lbar, 0 < lbar ∧ ∀ lam, lam < lbar →
      lam * (1 - θ₁) * (u.dU (I - L) - u.dU I) < (1 - lam) * (θ₂ - θ₁) * u.dU I := by
  have hK1 : 0 < (1 - θ₁) * (u.dU (I - L) - u.dU I) :=
    mul_pos (by linarith) (sub_pos.2 (ins_dU_strictAnti u (by linarith)))
  have hK2 : 0 < (θ₂ - θ₁) * u.dU I := mul_pos (sub_pos.2 h12) (u.dU_pos I)
  refine ⟨(θ₂ - θ₁) * u.dU I / ((1 - θ₁) * (u.dU (I - L) - u.dU I) + (θ₂ - θ₁) * u.dU I),
    div_pos hK2 (add_pos hK1 hK2), fun lam hlam => ?_⟩
  rw [lt_div_iff₀ (add_pos hK1 hK2)] at hlam
  nlinarith

/-- In every optimal menu (`L > 0`, `0 < θ₁ < θ₂ < 1`, `0 < lam < 1`) the low risks either get
the null contract `(0, 0)` or buy positive insurance `s₁ > 0`. -/
theorem ins_optimal_dichotomy (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) : (p₁ = 0 ∧ s₁ = 0) ∨ 0 < s₁ := by
  rcases lt_or_ge 0 s₁ with h | h
  · exact Or.inr h
  left
  obtain ⟨hF, hmax⟩ := hO
  obtain ⟨r, hr, hR, -⟩ := claim_3_5_3_a u (I := I) hL.le (h0.trans h12) h1
  have hFE : InsFeasible u.U I L θ₁ θ₂ 0 0 r L := by
    refine ⟨le_rfl, hr.ge, ?_, hr.ge⟩
    rw [ins_EU_full, ← ins_EU_full u.U I L θ₂ r, hr]
    exact ins_EU_E_le u hL.le h12.le
  have hle := hmax _ _ _ _ hFE
  have hπ1 := claim_3_5_3_h u h0.le (by linarith) hL.le h hF.1
  have hπ2 := hR p₂ s₂ hF.2.1
  simp only [insMenuProfit] at hle
  have hπ1' : 0 ≤ insProfit θ₁ p₁ s₁ := by
    by_contra h'
    push Not at h'
    have := mul_le_mul_of_nonneg_left hπ2 (sub_nonneg.2 hl1.le)
    simp only [insProfit] at hle this h' ⊢
    nlinarith [mul_neg_of_pos_of_neg hl0 h']
  have hπ0 : insProfit θ₁ p₁ s₁ = 0 := le_antisymm hπ1 hπ1'
  have hbound := ins_low_profit_bound u h0.le (by linarith) hF.1
  rw [hπ0, mul_zero] at hbound
  have hK : 0 < (1 - θ₁) * (u.dU (I - L) - u.dU I) :=
    mul_pos (by linarith) (sub_pos.2 (ins_dU_strictAnti u (by linarith)))
  have hp : 0 ≤ p₁ := by
    by_contra h'
    push Not at h'
    nlinarith [mul_pos hK (neg_pos.2 h')]
  simp only [insProfit] at hπ0
  have hp0 : p₁ = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos h0.le h]
  refine ⟨hp0, ?_⟩
  rw [hp0, zero_sub, neg_eq_zero, mul_eq_zero] at hπ0
  exact hπ0.resolve_left h0.ne'

/-- Boundedness: the contracts satisfying a participation constraint `u(p, s, θ) ≥ v₀` and a
profit floor `p − θs ≥ K` form a bounded set (`0 < θ < 1`; strict concavity of `U`). -/
theorem ins_bounded (u : InsUtility) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (I L v₀ K : ℝ) :
    ∃ B, ∀ p s, v₀ ≤ insEU u.U I L θ p s → K ≤ insProfit θ p s → |p| ≤ B ∧ |s| ≤ B := by
  have hd : u.dU 1 < u.dU 0 := ins_dU_strictAnti u zero_lt_one
  have hd1 := u.dU_pos 1
  have hθ' : 0 < 1 - θ := by linarith
  have hy : 0 < θ * (u.dU 0 - u.dU 1) := mul_pos h0 (sub_pos.2 hd)
  have hx : 0 < (1 - θ) * (u.dU 0 - u.dU 1) := mul_pos hθ' (sub_pos.2 hd)
  obtain ⟨ylo, hylo⟩ : ∃ ylo, ylo * (θ * (u.dU 0 - u.dU 1)) =
      v₀ - θ * u.U 0 - (1 - θ) * (u.U 1 - u.dU 1) - u.dU 1 * (I - θ * L - K) :=
    ⟨_, div_mul_cancel₀ _ hy.ne'⟩
  obtain ⟨xlo, hxlo⟩ : ∃ xlo, xlo * ((1 - θ) * (u.dU 0 - u.dU 1)) =
      v₀ - (1 - θ) * u.U 0 - θ * (u.U 1 - u.dU 1) - u.dU 1 * (I - θ * L - K) :=
    ⟨_, div_mul_cancel₀ _ hx.ne'⟩
  obtain ⟨xhi, hxhi⟩ : ∃ xhi, xhi * (1 - θ) = (I - θ * L - K) - θ * ylo :=
    ⟨_, div_mul_cancel₀ _ hθ'.ne'⟩
  obtain ⟨yhi, hyhi⟩ : ∃ yhi, yhi * θ = (I - θ * L - K) - (1 - θ) * xlo :=
    ⟨_, div_mul_cancel₀ _ h0.ne'⟩
  refine ⟨|I - xhi| + |I - xlo| + |ylo - xhi + L| + |yhi - xlo + L|, fun p s hv hK => ?_⟩
  rw [ins_profit_mean I L] at hK
  have hm : θ * (I - p - L + s) + (1 - θ) * (I - p) ≤ I - θ * L - K := by linarith
  have t0y := ins_tangent u 0 (I - p - L + s)
  have t1x := ins_tangent u 1 (I - p)
  have t0x := ins_tangent u 0 (I - p)
  have t1y := ins_tangent u 1 (I - p - L + s)
  simp only [insEU] at hv
  have hyl : ylo ≤ I - p - L + s := by
    refine le_of_mul_le_mul_right ?_ hy
    rw [hylo]
    nlinarith [mul_le_mul_of_nonneg_left t0y h0.le, mul_le_mul_of_nonneg_left t1x hθ'.le,
      mul_le_mul_of_nonneg_left hm hd1.le]
  have hxl : xlo ≤ I - p := by
    refine le_of_mul_le_mul_right ?_ hx
    rw [hxlo]
    nlinarith [mul_le_mul_of_nonneg_left t0x hθ'.le, mul_le_mul_of_nonneg_left t1y h0.le,
      mul_le_mul_of_nonneg_left hm hd1.le]
  have hxh : I - p ≤ xhi := by
    refine le_of_mul_le_mul_right ?_ hθ'
    rw [hxhi]
    nlinarith [mul_le_mul_of_nonneg_left hyl h0.le]
  have hyh : I - p - L + s ≤ yhi := by
    refine le_of_mul_le_mul_right ?_ h0
    rw [hyhi]
    nlinarith [mul_le_mul_of_nonneg_left hxl hθ'.le]
  have a1 := neg_abs_le (I - xhi)
  have a2 := le_abs_self (I - xlo)
  have a3 := neg_abs_le (ylo - xhi + L)
  have a4 := le_abs_self (yhi - xlo + L)
  have b1 := abs_nonneg (I - xhi)
  have b2 := abs_nonneg (I - xlo)
  have b3 := abs_nonneg (ylo - xhi + L)
  have b4 := abs_nonneg (yhi - xlo + L)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Existence of an optimal menu** (Tirole, p. 162; Stiglitz 1977). For every utility
`InsUtility`, `L ≥ 0`, `0 < θ₁ < θ₂ < 1` and `0 < lam < 1` the monopoly insurer's problem has a
solution: the feasible menus earning nonnegative profit form a compact set (`ins_bounded`) and
profit is continuous. So the "every optimal menu" results above are not vacuous. -/
theorem ins_optimal_exists (u : InsUtility) {I L θ₁ θ₂ lam : ℝ} (hL : 0 ≤ L) (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ := by
  obtain ⟨r₁, -, hR₁, -⟩ := claim_3_5_3_a u (I := I) hL h0 (h12.trans h1)
  obtain ⟨r₂, -, hR₂, -⟩ := claim_3_5_3_a u (I := I) hL (h0.trans h12) h1
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ * lam = -((1 - lam) * insProfit θ₂ r₂ L) :=
    ⟨_, div_mul_cancel₀ _ hl0.ne'⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ * (1 - lam) = -(lam * insProfit θ₁ r₁ L) :=
    ⟨_, div_mul_cancel₀ _ (sub_pos.2 hl1).ne'⟩
  obtain ⟨B₁, hB₁⟩ := ins_bounded u h0 (h12.trans h1) I L (insEU u.U I L θ₁ 0 0) K₁
  obtain ⟨B₂, hB₂⟩ := ins_bounded u (h0.trans h12) h1 I L (insEU u.U I L θ₂ 0 0) K₂
  set S : Set (ℝ × ℝ × ℝ × ℝ) := {v | InsFeasible u.U I L θ₁ θ₂ v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
    0 ≤ insMenuProfit lam θ₁ θ₂ v.1 v.2.1 v.2.2.1 v.2.2.2} with hS
  have hU := u.continuous
  have hcE : ∀ θ, Continuous (fun v : ℝ × ℝ × ℝ × ℝ => insEU u.U I L θ v.1 v.2.1) :=
    fun θ => by simp only [insEU]; fun_prop
  have hcE2 : ∀ θ, Continuous (fun v : ℝ × ℝ × ℝ × ℝ => insEU u.U I L θ v.2.2.1 v.2.2.2) :=
    fun θ => by simp only [insEU]; fun_prop
  have hcP : Continuous
      (fun v : ℝ × ℝ × ℝ × ℝ => insMenuProfit lam θ₁ θ₂ v.1 v.2.1 v.2.2.1 v.2.2.2) := by
    simp only [insMenuProfit, insProfit]; fun_prop
  have hclosed : IsClosed S :=
    ((isClosed_le continuous_const (hcE θ₁)).inter ((isClosed_le continuous_const (hcE2 θ₂)).inter
      ((isClosed_le (hcE2 θ₁) (hcE θ₁)).inter (isClosed_le (hcE θ₂) (hcE2 θ₂))))).inter
      (isClosed_le continuous_const hcP)
  have hsub : S ⊆ Set.Icc (-B₁, -B₁, -B₂, -B₂) (B₁, B₁, B₂, B₂) := by
    rintro ⟨p₁, s₁, p₂, s₂⟩ ⟨hF, hP⟩
    have hπ1 := hR₁ p₁ s₁ hF.1
    have hπ2 := hR₂ p₂ s₂ hF.2.1
    simp only [insMenuProfit] at hP
    have k1 : K₁ ≤ insProfit θ₁ p₁ s₁ := by
      refine le_of_mul_le_mul_right ?_ hl0
      rw [hK₁]
      nlinarith [mul_le_mul_of_nonneg_left hπ2 (sub_nonneg.2 hl1.le)]
    have k2 : K₂ ≤ insProfit θ₂ p₂ s₂ := by
      refine le_of_mul_le_mul_right ?_ (sub_pos.2 hl1)
      rw [hK₂]
      nlinarith [mul_le_mul_of_nonneg_left hπ1 hl0.le]
    obtain ⟨c1, c2⟩ := hB₁ p₁ s₁ hF.1 k1
    obtain ⟨c3, c4⟩ := hB₂ p₂ s₂ hF.2.1 k2
    rw [abs_le] at c1 c2 c3 c4
    simp only [Set.mem_Icc, Prod.mk_le_mk]
    exact ⟨⟨c1.1, c2.1, c3.1, c4.1⟩, c1.2, c2.2, c3.2, c4.2⟩
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ S :=
    ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by simp only [insMenuProfit, insProfit]; ring_nf; rfl⟩
  obtain ⟨v, hvS, hvmax⟩ := hcomp.exists_isMaxOn ⟨_, hne⟩ hcP.continuousOn
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hvS.1, fun q₁ t₁ q₂ t₂ hq => ?_⟩
  by_cases hq0 : 0 ≤ insMenuProfit lam θ₁ θ₂ q₁ t₁ q₂ t₂
  · exact isMaxOn_iff.1 hvmax (q₁, t₁, q₂, t₂) ⟨hq, hq0⟩
  · exact (not_le.1 hq0).le.trans hvS.2

/-- **Figure 3.8d** (Tirole, p. 162): "`lam` large. Low-risk consumers buy a suboptimal amount
of insurance": they buy positive insurance `0 < s₁ < L` at zero net surplus, and the high risks
are fully insured. Precisely: with `L > 0`, `0 < θ₁ < θ₂ < 1`, `0 < lam < 1`, the
full-information premiums `p₁*`, `p₂*` and `(1 − lam)(p₂* − p₁*) < lam(p₁* − θ₁L)` (pooling both
types at the low risk's full-information contract beats exclusion), an optimal menu exists and
every optimal menu has `0 < s₁ < L`, `s₂ = L` and (3.16) binding for the low risks. -/
theorem figure_3_8_d (u : InsUtility) {I L θ₁ θ₂ lam p₁s p₂s : ℝ} (hL : 0 < L) (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hp₁ : insEU u.U I L θ₁ p₁s L = insEU u.U I L θ₁ 0 0)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0)
    (hthr : (1 - lam) * (p₂s - p₁s) < lam * (p₁s - θ₁ * L)) :
    (∃ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) ∧
      ∀ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ →
        0 < s₁ ∧ s₁ < L ∧ s₂ = L ∧ insEU u.U I L θ₁ p₁ s₁ = insEU u.U I L θ₁ 0 0 := by
  refine ⟨ins_optimal_exists u hL.le h0 h12 h1 hl0 hl1, fun p₁ s₁ p₂ s₂ hO => ?_⟩
  refine ⟨?_, claim_3_5_3_j u hL h0 h12 h1 hl0.le hl1 hO,
    (claim_3_5_3_i u hL.le h0 h12 h1 hl0.le hl1 hO).2.1,
    claim_3_5_3_k u hL h0 h12 h1 hl0 hl1 hO⟩
  by_contra h
  push Not at h
  obtain ⟨hF, hmax⟩ := hO
  have hpool : InsFeasible u.U I L θ₁ θ₂ p₁s L p₁s L := by
    refine ⟨hp₁.ge, ?_, le_rfl, le_rfl⟩
    simp only [InsIR]
    rw [ins_EU_full, ← ins_EU_full u.U I L θ₁ p₁s, hp₁]
    exact ins_EU_E_le u hL.le h12.le
  have hle := hmax _ _ _ _ hpool
  have hπ1 := claim_3_5_3_h u h0.le (by linarith) hL.le h hF.1
  have hπ2 : insProfit θ₂ p₂ s₂ ≤ p₂s - θ₂ * L := by
    have hJ : insEU u.U I L θ₂ p₂ s₂ ≤
        u.U (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂)) := ins_jensen u (by linarith) h1.le _ _
    have hc : u.U (I - p₂s) = insEU u.U I L θ₂ 0 0 := by rw [← hp₂, ins_EU_full]
    have := u.mono.le_iff_le.1 (hc.trans_le (hF.2.1.trans hJ))
    rw [ins_profit_mean I L]; linarith
  simp only [insMenuProfit] at hle
  have Z1 := mul_le_mul_of_nonneg_left hπ1 hl0.le
  have Z2 := mul_le_mul_of_nonneg_left hπ2 (sub_nonneg.2 hl1.le)
  simp only [insProfit] at hle Z1 Z2
  nlinarith

/-- **Figure 3.8d, threshold** (Tirole, p. 162): with `L > 0` the low risk's full-information
profit `p₁* − θ₁L` is positive, so the condition of `figure_3_8_d` holds for every `lam` above
the explicit threshold `(p₂* − p₁*)/((p₁* − θ₁L) + (p₂* − p₁*)) < 1`. -/
theorem figure_3_8_d_threshold (u : InsUtility) {I L θ₁ θ₂ p₁s p₂s : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1)
    (hp₁ : insEU u.U I L θ₁ p₁s L = insEU u.U I L θ₁ 0 0)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0) :
    θ₁ * L < p₁s ∧ ∃ lund, lund < 1 ∧ ∀ lam, lund < lam →
      (1 - lam) * (p₂s - p₁s) < lam * (p₁s - θ₁ * L) := by
  have hR : θ₁ * L < p₁s := by
    have hJ := ins_jensen_strict u h0 (h12.trans h1) (y := I - L) (x := I) (by linarith)
    have hc : u.U (I - p₁s) = insEU u.U I L θ₁ 0 0 := by rw [← hp₁, ins_EU_full]
    rw [ins_EU_E] at hc
    rw [← hc] at hJ
    have := u.mono.lt_iff_lt.1 hJ
    nlinarith
  have hD : p₁s < p₂s := footnote_3_69 u hL h12 hp₁ hp₂
  refine ⟨hR, (p₂s - p₁s) / ((p₁s - θ₁ * L) + (p₂s - p₁s)), ?_, fun lam hlam => ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)] at hlam; nlinarith

/-- **Footnote 68** (Tirole, p. 161): "the type who is most eager to buy the services benefits
from the asymmetry of information if and only if the other type is served by the monopolist".
At every optimal menu (`L > 0`, `0 < θ₁ < θ₂ < 1`, `0 < lam < 1`) the high risks get strictly
more than their no-insurance utility iff the low risks do not get the null contract `(0, 0)`. -/
theorem footnote_3_68 (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) :
    insEU u.U I L θ₂ 0 0 < insEU u.U I L θ₂ p₂ s₂ ↔ ¬(p₁ = 0 ∧ s₁ = 0) := by
  have hv := (claim_3_5_3_i u hL.le h0 h12 h1 hl0.le hl1 hO).2.2
  have hk := claim_3_5_3_k u hL h0 h12 h1 hl0 hl1 hO
  have hd := ins_optimal_dichotomy u hL h0 h12 h1 hl0 hl1 hO
  rw [hv]
  constructor
  · rintro h ⟨rfl, rfl⟩
    simp only [max_self, lt_self_iff_false] at h
  · intro hne
    have hs : 0 < s₁ := hd.resolve_left hne
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [ins_EU_E] at hk ⊢
    simp only [insEU] at hk ⊢
    have hθ1 : 0 < 1 - θ₁ := by linarith
    have hA : u.U (I - L) < u.U (I - p₁ - L + s₁) := by
      by_contra hA
      push Not at hA
      have hB : u.U I ≤ u.U (I - p₁) := by
        by_contra hB
        push Not at hB
        nlinarith [mul_nonneg h0.le (sub_nonneg.2 hA), mul_pos hθ1 (sub_pos.2 hB)]
      have := u.mono.le_iff_le.1 hB
      have := u.mono (show I - L < I - p₁ - L + s₁ by linarith)
      linarith
    have hX : (1 - θ₁) * (θ₂ * (u.U (I - p₁ - L + s₁) - u.U (I - L)) +
        (1 - θ₂) * (u.U (I - p₁) - u.U I)) =
        (θ₂ - θ₁) * (u.U (I - p₁ - L + s₁) - u.U (I - L)) := by
      linear_combination (1 - θ₂) * hk
    have hpos := pos_of_mul_pos_right
      (hX ▸ mul_pos (sub_pos.2 h12) (sub_pos.2 hA)) hθ1.le
    nlinarith

/-- **Figure 3.8c-d on a concrete instance** (Tirole, p. 162; also the counterexample for the
misprint "when the proportion of low-risk consumers is smaller" on p. 162). For CARA utility
`U(x) = −e^{−x}` (`insCARA`) with `I = L = 1`, `θ₁ = 1/4`, `θ₂ = 1/2` there are proportions
`0 < lam₀ < lam₁ < 1` of low risks such that optimal menus exist for both; at the smaller
`lam₀` every optimal menu excludes the low risks, and at the larger `lam₁` every optimal menu
sells them positive but incomplete insurance `0 < s₁ < L`. -/
theorem figure_3_8_cd_instance :
    ∃ lam₀ lam₁ : ℝ, 0 < lam₀ ∧ lam₀ < lam₁ ∧ lam₁ < 1 ∧
      (∃ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₀ p₁ s₁ p₂ s₂) ∧
      (∀ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₀ p₁ s₁ p₂ s₂ →
        p₁ = 0 ∧ s₁ = 0) ∧
      (∃ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₁ p₁ s₁ p₂ s₂) ∧
      (∀ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₁ p₁ s₁ p₂ s₂ →
        0 < s₁ ∧ s₁ < 1) := by
  have hL : (0 : ℝ) < 1 := one_pos
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h12 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨p₁s, hp₁, -, -⟩ := claim_3_5_3_a insCARA (I := 1) hL.le h0 (h12.trans h1)
  obtain ⟨p₂s, hp₂, -, -⟩ := claim_3_5_3_a insCARA (I := 1) hL.le (h0.trans h12) h1
  obtain ⟨lbar, hlbar, hc⟩ := figure_3_8_c_threshold insCARA (I := 1) hL h12 h1
  obtain ⟨-, lund, hlund, hd⟩ := figure_3_8_d_threshold insCARA hL h0 h12 h1 hp₁ hp₂
  have m1 : 0 < min lbar (1 / 2) := lt_min hlbar (by norm_num)
  have m2 : min lbar (1 / 2) ≤ lbar := min_le_left _ _
  have m3 : min lbar (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have n1 : lund ≤ max lund (1 / 2) := le_max_left _ _
  have n2 : (1 / 2 : ℝ) ≤ max lund (1 / 2) := le_max_right _ _
  have n3 : max lund (1 / 2) < 1 := max_lt hlund (by norm_num)
  have a0 : 0 < min lbar (1 / 2) / 2 := by positivity
  have a1 : (max lund (1 / 2) + 1) / 2 < 1 := by linarith
  have hc' := figure_3_8_c insCARA hL h0 h12 h1 a0 (hc _ (by linarith)) hp₂
  have hd' := figure_3_8_d insCARA hL h0 h12 h1 (by linarith) a1 hp₁ hp₂ (hd _ (by linarith))
  refine ⟨min lbar (1 / 2) / 2, (max lund (1 / 2) + 1) / 2, a0, by linarith, a1,
    ⟨_, _, _, _, hc'.1⟩, hc'.2, hd'.1, fun p₁ s₁ p₂ s₂ hO => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := hd'.2 p₁ s₁ p₂ s₂ hO
  exact ⟨h₁, h₂⟩

end TIO.PriceDiscrimination
