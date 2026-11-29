/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.SignalingExamplesTwo
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Exercises 11.13 and 11.14

Tirole, Exercises 11.13-11.14 (pp. 452-453, footnote 38) and their Answers (pp. 456-457), and
a semi-separating PBE of Example 1 for footnote 35 (p. 450).

* **Exercise 11.13** (continuum of types): firm 2's reaction to a revealing output
  (`answer_11_13_i`); the first-order condition gives `q₁T'(q₁) = T(q₁) − 2q₁`
  (`exercise_11_13_i`); the boundary condition `T(H/2) = H` and the solution
  `T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁` (`exercise_11_13_ii`, `exT`); the second-order condition
  (global optimality on `(0, H/2)`, `answer_11_13_soc`, `exT_mono`); `T(s) > L` for all
  `0 < L < H` (`exercise_11_13_iii`, via `log_ge_two_mul_div`) and the numerical case
  (`answer_11_13_iii`).
* **Exercise 11.14** (two-part tariff): the retail stage (`exercise_11_14_retail`); full
  information `p_w = c`, `A = (t₁ − c)²/4` (`exercise_11_14_i`); the signalling game
  (`exFr`); monotonicity (`exercise_11_14_ii_mono`); in every separating PBE `p_w(L) = c` and
  `p_w(H) > c` (`exercise_11_14_ii_sep`); every pooling PBE fails the intuitive criterion
  (`exercise_11_14_ii_pool`); the least-cost separating PBE (`exLCS`, `exLCS_isSigPBE`) satisfies
  it, and every PBE satisfying it has `p_w(L) = c < p_w(H)` (`exercise_11_14_ii`).
* **Footnote 35** (Example 1 with `L = 1`, `H = 2`, `α = 1/2`): type `L` randomises between
  `(0, 1)` and `(2/3, 5/3)`, which `H` sends; this is a hybrid PBE and it fails the intuitive
  criterion (`footnote_11_35_instance`, via `footnote_11_35`).

Departures: in Exercise 11.14 the retailer's pricing stage (after it learns `t₁`) is solved
first and the signalling game is played in reduced form; `c < L` is assumed.
-/

namespace TIO.GameTheoryManual

open MWG.AdverseSelection

/-! ### Exercise 11.13: a continuum of types -/

/-- **Exercise 11.13** (Tirole, pp. 452-453; Answer, p. 456). With a separating schedule whose
inverse is `T` (`T(q₁)` the type choosing `q₁`), firm 2 infers the type `T(q₁)` and reacts
`q₂ = (T(q₁) − q₁)/2`; type `t₁` then earns `q₁(t₁ − q₁ − (T(q₁) − q₁)/2)`. -/
noncomputable def ex13Pay (T : ℝ → ℝ) (t x : ℝ) : ℝ := x * (t - x - (T x - x) / 2)

/-- **Answer 11.13 (i)** (Tirole, p. 456): firm 2's reaction to `q₁` revealing type `T(q₁)` is
`(T(q₁) − q₁)/2`, and type `t₁`'s profit is then `ex13Pay T t₁ q₁`. -/
theorem answer_11_13_i (L H : ℝ) (T : ℝ → ℝ) (t : Bool) (q : ℝ) :
    (∀ b, (∀ x, (T q - (q + x)) * x ≤ (T q - (q + b)) * b) ↔ b = (T q - q) / 2) ∧
      (galOr L H).pay1 q ((T q - q) / 2) t = ex13Pay T (spTy L H t) q := by
  refine ⟨(claim_11_6_t (T q) q).1, ?_⟩
  simp only [galOr, ex13Pay]
  ring

/-- The derivative of `x ↦ x(t − x − (T(x) − x)/2)`. -/
theorem ex13Pay_hasDerivAt {T : ℝ → ℝ} {T' t x : ℝ} (hT : HasDerivAt T T' x) :
    HasDerivAt (ex13Pay T t) (t - x - (T x - x) / 2 + x * (-1 - (T' - 1) / 2)) x := by
  have hg : HasDerivAt (fun y => t - y - (T y - y) / 2) (-1 - (T' - 1) / 2) x := by
    have := ((hasDerivAt_const x t).sub (hasDerivAt_id' x)).sub
      ((hT.sub (hasDerivAt_id' x)).div_const 2)
    exact this.congr_deriv (by ring)
  exact ((hasDerivAt_id' x).mul hg).congr_deriv (by ring)

/-- **Exercise 11.13 (i)** (Tirole, p. 452). If `T` is differentiable at `q₁` and type
`t₁ = T(q₁)` maximises (locally) `x(t₁ − x − (T(x) − x)/2)` at `x = q₁` (the separating
equilibrium condition), the first-order condition gives `q₁T'(q₁) = T(q₁) − 2q₁`. -/
theorem exercise_11_13_i {T : ℝ → ℝ} {q T' : ℝ} (hT : HasDerivAt T T' q)
    (hmax : IsLocalMax (ex13Pay T (T q)) q) : q * T' = T q - 2 * q := by
  have := hmax.hasDerivAt_eq_zero (ex13Pay_hasDerivAt (t := T q) hT)
  linear_combination (-2) * this

/-- **Exercise 11.13 (ii)** (Tirole, p. 453): the solution `T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁`. -/
noncomputable def exT (H q : ℝ) : ℝ := (2 + 2 * Real.log (H / 2 / q)) * q

/-- **Exercise 11.13 (ii)** (Tirole, p. 453; Answer, p. 456). The boundary condition is
`T(H/2) = H` (type `H` "might as well choose its full-information output `H/2`"), and
`T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁` solves `q₁T'(q₁) = T(q₁) − 2q₁` with `T'(q₁) = 2 ln((H/2)/q₁)`. -/
theorem exercise_11_13_ii {H : ℝ} (hH : 0 < H) :
    exT H (H / 2) = H ∧ ∀ q, 0 < q → HasDerivAt (exT H) (2 * Real.log (H / 2 / q)) q ∧
      q * (2 * Real.log (H / 2 / q)) = exT H q - 2 * q := by
  refine ⟨?_, fun q hq => ⟨?_, by unfold exT; ring⟩⟩
  · unfold exT
    rw [div_self (by positivity), Real.log_one]
    ring
  · have h1 : HasDerivAt (fun y => H / 2 / y) (-(H / 2) / q ^ 2) q := by
      have := (hasDerivAt_inv hq.ne').const_mul (H / 2)
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun y => by simp [div_eq_mul_inv]
    have h2 := h1.log (by positivity)
    have h3 : HasDerivAt (fun y => (2 + 2 * Real.log (H / 2 / y)) * y)
        ((2 * (-(H / 2) / q ^ 2 / (H / 2 / q))) * q + (2 + 2 * Real.log (H / 2 / q)) * 1) q :=
      ((h2.const_mul 2).const_add 2).mul (hasDerivAt_id' q)
    refine h3.congr_deriv ?_
    field_simp
    ring

/-- `T` is nondecreasing on `(0, H/2]` (`T'(q) = 2 ln((H/2)/q) ≥ 0`). -/
theorem exT_mono {H y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hz : z ≤ H / 2) : exT H y ≤ exT H z := by
  have hz0 : 0 < z := hy.trans_le hyz
  have hK : 0 < H / 2 := hz0.trans_le hz
  have hsplit : Real.log (H / 2 / y) = Real.log (H / 2 / z) + Real.log (z / y) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog1 : Real.log (z / y) ≤ z / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : 0 ≤ Real.log (H / 2 / z) := Real.log_nonneg (by rw [le_div_iff₀ hz0]; linarith)
  have hyl : y * Real.log (z / y) ≤ z - y := by
    have := mul_le_mul_of_nonneg_left hlog1 hy.le
    rwa [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at this
  unfold exT
  rw [hsplit]
  nlinarith [mul_nonneg (sub_nonneg.2 hyz) hlog2]

/-- **Answer 11.13 (i)** (Tirole, p. 456): "it is easily checked (using the first-order condition
as an identity) that the second-order condition is satisfied". For the solution of (ii) the
derivative of type `T(q)`'s profit at `x` is `T(q) − T(x)`, so each type `T(q)`, `0 < q < H/2`,
maximises its profit over `(0, H/2)` at `x = q`: the hypothesis of `exercise_11_13_i` holds. -/
theorem answer_11_13_soc {H q : ℝ} (hq : 0 < q) (hqH : q < H / 2) :
    IsMaxOn (ex13Pay (exT H) (exT H q)) (Set.Ioo 0 (H / 2)) q ∧
      IsLocalMax (ex13Pay (exT H) (exT H q)) q := by
  have hH : 0 < H := by linarith
  have hd : ∀ x, 0 < x → HasDerivAt (ex13Pay (exT H) (exT H q)) (exT H q - exT H x) x := by
    intro x hx
    obtain ⟨hT, hode⟩ := (exercise_11_13_ii hH).2 x hx
    refine (ex13Pay_hasDerivAt hT).congr_deriv ?_
    linear_combination (-1 / 2) * hode
  have hcont : ContinuousAt (ex13Pay (exT H) (exT H q)) q := (hd q hq).continuousAt
  have hdiff : ∀ a b, 0 ≤ a → DifferentiableOn ℝ (ex13Pay (exT H) (exT H q)) (Set.Ioo a b) :=
    fun a b ha x hx => (hd x (ha.trans_lt hx.1)).differentiableAt.differentiableWithinAt
  have h0 : ∀ x ∈ Set.Ioo 0 q, 0 ≤ deriv (ex13Pay (exT H) (exT H q)) x := fun x hx => by
    rw [(hd x hx.1).deriv]
    linarith [exT_mono hx.1 hx.2.le hqH.le]
  have h1 : ∀ x ∈ Set.Ioo q (H / 2), deriv (ex13Pay (exT H) (exT H q)) x ≤ 0 := fun x hx => by
    rw [(hd x (hq.trans hx.1)).deriv]
    linarith [exT_mono hq hx.1.le hx.2.le]
  exact ⟨isMaxOn_Ioo_of_deriv hcont (hdiff 0 q le_rfl) (hdiff q (H / 2) hq.le) h0 h1,
    isLocalMax_of_deriv_Ioo hq hqH hcont (hdiff 0 q le_rfl) (hdiff q (H / 2) hq.le) h0 h1⟩

/-- The hypotheses of `exercise_11_13_i` are met: the solution of (ii) satisfies it at every
`0 < q < H/2`, and the conclusion is the differential equation. -/
theorem exercise_11_13_i_example {H q : ℝ} (hq : 0 < q) (hqH : q < H / 2) :
    q * (2 * Real.log (H / 2 / q)) = exT H q - 2 * q :=
  exercise_11_13_i ((exercise_11_13_ii (by linarith)).2 q hq).1 (answer_11_13_soc hq hqH).2

/-- `ln k ≥ 2(k − 1)/(k + 1)` for `k ≥ 1`. -/
theorem log_ge_two_mul_div {k : ℝ} (hk : 1 ≤ k) : 2 * (k - 1) / (k + 1) ≤ Real.log k := by
  set φ : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1) with hφ
  have hd : ∀ x, 0 < x → HasDerivAt φ (x⁻¹ - 4 / (x + 1) ^ 2) x := by
    intro x hx
    have h1 := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun y => 2 * (y - 1) / (y + 1)) (4 / (x + 1) ^ 2) x := by
      have := (((hasDerivAt_id' x).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' x).add_const 1) (by linarith)
      refine this.congr_deriv ?_
      field_simp
      ring
    exact h1.sub h2
  have hmono : MonotoneOn φ (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hd x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hd x (by linarith [Set.mem_Ioi.1 hx])).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx1 : 1 < x := hx
      rw [(hd x (by linarith)).deriv]
      have : x⁻¹ - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) hk hk
  simp only [hφ, Real.log_one] at this
  norm_num at this
  linarith

/-- `s < H/2`: the least-cost separating output of the two-type case is below `H/2`. -/
theorem galS_lt_half {L H : ℝ} (hL : 0 < L) (hLH : L < H) : galS L H < H / 2 := by
  obtain ⟨-, -, hs'H, -⟩ := galS_props hL hLH
  have hf := galS_factor hL hLH (H / 2)
  have : (H / 2 - galS L H) * (H / 2 - galS' L H) < 0 := by nlinarith
  by_contra hn
  push Not at hn
  nlinarith

/-- **Exercise 11.13 (iii)** (Tirole, p. 453): "argue that `T(s) > L`, where `s` is the least-cost
separating output in the discrete case". Proved for all `0 < L < H` (with
`ln k ≥ 2(k − 1)/(k + 1)` at `k = (H/2)/s`). Consequently, if type `L`'s output `q_L ∈ (0, H/2]`
in the continuum equilibrium satisfies `T(q_L) = L`, then `q_L < s`: with a continuum of types
`L` must distort its output further. -/
theorem exercise_11_13_iii {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    L < exT H (galS L H) ∧ ∀ q, 0 < q → q ≤ H / 2 → exT H q = L → q < galS L H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hs0, -, -, -⟩ := galS_props hL hLH
  have hsH := galS_lt_half hL hLH
  set s := galS L H with hs
  have hroot : s ^ 2 = (2 * H - L) * s - H ^ 2 / 4 := by
    have := galS_factor hL hLH s
    rw [sub_self, zero_mul, zero_div] at this
    linarith
  have hk : 1 ≤ H / 2 / s := by rw [le_div_iff₀ hs0]; linarith
  have hlog := log_ge_two_mul_div hk
  have hkk : 2 * (H / 2 / s - 1) / (H / 2 / s + 1) = 2 * (H - 2 * s) / (H + 2 * s) := by
    field_simp
  rw [hkk] at hlog
  have hmain : L < (2 + 2 * (2 * (H - 2 * s) / (H + 2 * s))) * s := by
    have e : (2 + 2 * (2 * (H - 2 * s) / (H + 2 * s))) * s - L =
        (H - L) * (H - 2 * s) / (H + 2 * s) := by
      field_simp
      linear_combination (-4) * hroot
    have : 0 < (H - L) * (H - 2 * s) / (H + 2 * s) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hTs : L < exT H s := by
    unfold exT
    nlinarith
  refine ⟨hTs, fun q hq hqH hTq => ?_⟩
  by_contra hge
  push Not at hge
  have := exT_mono hs0 hge hqH
  linarith

/-- **Answer 11.13 (iii)** (Tirole, p. 457): for `H = 4`, `L = 3`: `s = 1` and
`T(1) = 2 + 2 ln 2 > L`. -/
theorem answer_11_13_iii : galS 3 4 = 1 ∧ exT 4 1 = 2 + 2 * Real.log 2 ∧
    (3 : ℝ) < 2 + 2 * Real.log 2 := by
  have hs1 := (claim_11_6_y (L := 3) (H := 4) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hT : exT 4 1 = 2 + 2 * Real.log 2 := by unfold exT; norm_num
  refine ⟨hs1, hT, ?_⟩
  have := (exercise_11_13_iii (L := 3) (H := 4) (by norm_num) (by norm_num)).1
  rwa [hs1, hT] at this

/-! ### Exercise 11.14: signalling through a two-part tariff -/

/-- **Exercise 11.14** (Tirole, p. 453; Answer, p. 457), retailing stage: after accepting
`{A, p_w}` and learning `t₁`, the retailer's profit `(p − p_w)(t₁ − p) − A` is uniquely maximised
at `p = (t₁ + p_w)/2`, giving `(t₁ − p_w)²/4 − A`; the quantity sold is `(t₁ − p_w)/2`. -/
theorem exercise_11_14_retail (t pw A : ℝ) :
    (∀ p, (p - pw) * (t - p) - A ≤ (t - pw) ^ 2 / 4 - A) ∧
      (∀ p, (p - pw) * (t - p) - A = (t - pw) ^ 2 / 4 - A → p = (t + pw) / 2) ∧
      ((t + pw) / 2 - pw) * (t - (t + pw) / 2) - A = (t - pw) ^ 2 / 4 - A ∧
      t - (t + pw) / 2 = (t - pw) / 2 :=
  ⟨fun p => by nlinarith [sq_nonneg (p - (t + pw) / 2)],
    fun p hp => by nlinarith [sq_nonneg (p - (t + pw) / 2)], by ring, by ring⟩

/-- **Exercise 11.14 (i)** (Tirole, p. 453; Answer, p. 457). Under full information the
retailer accepts iff `A ≤ A(p_w) = (t₁ − p_w)²/4`; the manufacturer's profit
`A + (p_w − c)(t₁ − p_w)/2` is then at most `(t₁ − c)²/4`, attained only by `p_w = c`,
`A = (t₁ − c)²/4`. -/
theorem exercise_11_14_i (t c : ℝ) :
    (∀ pw, (t - pw) ^ 2 / 4 + (pw - c) * (t - pw) / 2 = ((t - c) ^ 2 - (pw - c) ^ 2) / 4) ∧
      (∀ A pw, A ≤ (t - pw) ^ 2 / 4 → A + (pw - c) * (t - pw) / 2 ≤ (t - c) ^ 2 / 4) ∧
      (∀ A pw, A ≤ (t - pw) ^ 2 / 4 → A + (pw - c) * (t - pw) / 2 = (t - c) ^ 2 / 4 →
        pw = c ∧ A = (t - c) ^ 2 / 4) ∧
      (t - c) ^ 2 / 4 + (c - c) * (t - c) / 2 = (t - c) ^ 2 / 4 := by
  refine ⟨fun pw => by ring, fun A pw hA => by nlinarith [sq_nonneg (pw - c)],
    fun A pw hA heq => ?_, by ring⟩
  have h1 : (pw - c) ^ 2 ≤ 0 := by nlinarith
  have h2 : pw = c := by nlinarith [sq_nonneg (pw - c)]
  subst h2
  constructor
  · rfl
  · linarith

/-- **Exercise 11.14 (ii)** (Tirole, p. 453), reduced form: the manufacturer (types `L < H`, the
demand intercept) offers `a₁ = (A, p_w)`; the retailer accepts or refuses, and after accepting
learns `t₁` and sets `p = (t₁ + p_w)/2` (`exercise_11_14_retail`). Payoffs if accepted:
manufacturer `A + (p_w − c)(t₁ − p_w)/2`, retailer `(t₁ − p_w)²/4 − A`; `0` otherwise. -/
noncomputable def exFr (L H c : ℝ) : TSigGame Bool (ℝ × ℝ) Bool where
  pay1 a b t := if b then a.1 + (a.2 - c) * (spTy L H t - a.2) / 2 else 0
  pay2 a b t := if b then (spTy L H t - a.2) ^ 2 / 4 - a.1 else 0

/-- The retailer's expected profit from accepting `(A, p_w)`. -/
noncomputable def exFrV (L H : ℝ) (μ : Bool → ℝ) (pw : ℝ) : ℝ :=
  (μ false * (L - pw) ^ 2 + μ true * (H - pw) ^ 2) / 4

/-- The retailer accepts only if `A ≤ E[(t₁ − p_w)²]/4` and refuses only if `A ≥` it. -/
theorem exFr_BR (L H c : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (a : ℝ × ℝ) (b : Bool) :
    b ∈ (exFr L H c).BR μ a ↔
      (b = true → a.1 ≤ exFrV L H μ a.2) ∧ (b = false → exFrV L H μ a.2 ≤ a.1) := by
  have hE : ∀ b', (exFr L H c).expPay2 μ a b' = if b' then exFrV L H μ a.2 - a.1 else 0 := by
    intro b'
    cases b'
    · simp [TSigGame.expPay2, exFr]
    · simp only [TSigGame.expPay2, exFr, Fintype.sum_bool, spTy, ite_true, Bool.false_eq_true,
        ite_false, exFrV]
      linear_combination (-a.1) * hμ
  simp only [TSigGame.BR, Set.mem_ofPred_eq, hE]
  constructor
  · intro h
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := h false; simp [hb] at this; linarith
    · have := h true; simp [hb] at this; linarith
  · rintro ⟨h1, h2⟩ b'
    cases b <;> cases b' <;> simp at h1 h2 ⊢ <;> linarith

/-- The response of the retailer to beliefs `η` (probability of `L`): accept iff
`A ≤ E[(t₁ − p_w)²]/4`. -/
noncomputable def exFrResp (L H : ℝ) (η : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : Bool :=
  decide (a.1 ≤ exFrV L H (spBelief (η a)) a.2)

theorem exFrResp_mem_BR (L H c : ℝ) (η : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    exFrResp L H η a ∈ (exFr L H c).BR (spBelief (η a)) a := by
  rw [exFr_BR L H c _ (by simp [spBelief]) a]
  unfold exFrResp
  by_cases h : a.1 ≤ exFrV L H (spBelief (η a)) a.2
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, false_implies, true_and]
    intro _
    linarith

/-- With beliefs concentrated on type `t₁ ∈ I` the retailer's response "accept iff
`A ≤ (t₁ − p_w)²/4`" is in `BR(I, a₁)`. -/
theorem exFr_mem_BRon {L H c : ℝ} {K : Set Bool} {t : Bool} (ht : t ∈ K) (a : ℝ × ℝ) :
    decide (a.1 ≤ (spTy L H t - a.2) ^ 2 / 4) ∈ (exFr L H c).BRon K a := by
  refine ⟨_, spence_pointBelief K t ht, (exFr_BR L H c _ (by cases t <;> simp) a _).2 ?_⟩
  have hV : exFrV L H (fun t' => if t' = t then 1 else 0) a.2 = (spTy L H t - a.2) ^ 2 / 4 := by
    cases t <;> simp [exFrV, spTy]
  rw [hV]
  by_cases h : a.1 ≤ (spTy L H t - a.2) ^ 2 / 4
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, false_implies, true_and]
    intro _
    linarith

/-- With beliefs concentrated on `H` and `A < (H − p_w)²/4` the retailer accepts. -/
theorem exFr_BRon_H {L H c : ℝ} {a : ℝ × ℝ} (hA : a.1 < (H - a.2) ^ 2 / 4) {b : Bool}
    (hb : b ∈ (exFr L H c).BRon {false}ᶜ a) : b = true := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have h0 : μ false = 0 :=
    le_antisymm (not_lt.1 fun hp => hμ.2.2 false hp rfl) (hμ.1 false)
  have h1 : μ true = 1 := by have := hμ.2.1; rw [Fintype.sum_bool, h0] at this; linarith
  have := (exFr_BR L H c μ (by rw [h0, h1]; norm_num) a b).1 hbr
  cases b
  · have := this.2 rfl
    simp only [exFrV, h0, h1] at this
    linarith
  · rfl

/-- In a PBE (`c < L`) every type earns at least `(L − c)²/4` (a contract `(A', c)` with
`A' < (L − c)²/4` is accepted whatever the retailer believes), every equilibrium contract is
accepted, and type `t₁` earns `A + (p_w − c)(t₁ − p_w)/2`. -/
theorem exFr_pbe_facts {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) (t : Bool) :
    (L - c) ^ 2 / 4 ≤ (exFr L H c).eqPay aS sS t ∧ sS (aS t) = true ∧
      (exFr L H c).eqPay aS sS t = (aS t).1 + ((aS t).2 - c) * (spTy L H t - (aS t).2) / 2 := by
  have hacc : ∀ A', A' < (L - c) ^ 2 / 4 → sS (A', c) = true := by
    intro A' hA'
    obtain ⟨h1, -, -⟩ := spence_mean_mem hLH (h.2.2.1 (A', c))
    have hbr := (exFr_BR L H c _ h1 _ _).1 (h.1 (A', c))
    cases hs : sS (A', c)
    · have := hbr.2 hs
      simp only [exFrV] at this
      have hμ0 := (h.2.2.1 (A', c)).1
      have : (L - c) ^ 2 ≤ (H - c) ^ 2 := by nlinarith
      nlinarith [hμ0 false, hμ0 true]
    · rfl
  have hge : (L - c) ^ 2 / 4 ≤ (exFr L H c).eqPay aS sS t := by
    by_contra hlt
    push Not at hlt
    set u := (exFr L H c).eqPay aS sS t
    have hdev := h.2.1 t (((u + (L - c) ^ 2 / 4) / 2), c)
    rw [hacc _ (by linarith)] at hdev
    simp only [exFr, ite_true, sub_self, zero_mul, zero_div, add_zero] at hdev
    change _ ≤ u at hdev
    linarith
  have hpos : 0 < (L - c) ^ 2 / 4 := by have : 0 < L - c := by linarith
                                        positivity
  have hon : sS (aS t) = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    have : (exFr L H c).eqPay aS sS t = 0 := by simp [TSigGame.eqPay, hne, exFr]
    linarith
  refine ⟨hge, hon, ?_⟩
  simp [TSigGame.eqPay, hon, exFr]

/-- **Exercise 11.14 (ii)** (Tirole, p. 453; Answer, p. 457), monotonicity: "the intermediate
price is a nondecreasing function of `t₁`" — in every PBE (`c < L`), `p_w(L) ≤ p_w(H)`, from
the two incentive constraints. -/
theorem exercise_11_14_ii_mono {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) : (aS false).2 ≤ (aS true).2 := by
  obtain ⟨-, hL1, hL2⟩ := exFr_pbe_facts hcL hLH h false
  obtain ⟨-, hH1, hH2⟩ := exFr_pbe_facts hcL hLH h true
  have icL := h.2.1 false (aS true)
  have icH := h.2.1 true (aS false)
  change _ ≤ (exFr L H c).eqPay aS sS false at icL
  change _ ≤ (exFr L H c).eqPay aS sS true at icH
  rw [hH1, hL2] at icL
  rw [hL1, hH2] at icH
  simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false] at icL icH
  have : 0 ≤ ((aS true).2 - (aS false).2) * (H - L) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_right (sub_pos.2 hLH)).1 this]

/-- **Exercise 11.14 (ii)** (Tirole, p. 453): in every separating PBE (`c < L`, `0 < α < 1`)
type `L` is revealed and charges `p_w = c` (with `A = (L − c)²/4`: efficiency), and type `H`
charges an intermediate price strictly above `c`. -/
theorem exercise_11_14_ii_sep {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS false = ((L - c) ^ 2 / 4, c) ∧ c < (aS true).2 := by
  obtain ⟨b1, b2, -, -⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  obtain ⟨hgeL, hL1, hL2⟩ := exFr_pbe_facts hcL hLH h false
  obtain ⟨-, hH1, hH2⟩ := exFr_pbe_facts hcL hLH h true
  have hbr := ((exFr_BR L H c _ (by rw [b1, b2]; norm_num) _ _).1 (hL1 ▸ h.1 (aS false))).1 rfl
  simp only [exFrV, b1, b2] at hbr
  rw [hL2] at hgeL
  simp only [spTy, Bool.false_eq_true, ite_false] at hgeL hL2
  have hpc : (aS false).2 = c := by nlinarith [sq_nonneg ((aS false).2 - c)]
  have hA : (aS false).1 = (L - c) ^ 2 / 4 := by
    rw [hpc] at hbr hgeL
    simp only [sub_self, zero_mul, zero_div, add_zero] at hgeL
    linarith
  have hLc : aS false = ((L - c) ^ 2 / 4, c) := Prod.ext hA hpc
  refine ⟨hLc, ?_⟩
  have hmono := exercise_11_14_ii_mono hcL hLH h
  rw [hpc] at hmono
  rcases eq_or_lt_of_le hmono with heq | hlt
  · exfalso
    have icL := h.2.1 false (aS true)
    have icH := h.2.1 true (aS false)
    change _ ≤ (exFr L H c).eqPay aS sS false at icL
    change _ ≤ (exFr L H c).eqPay aS sS true at icH
    rw [hH1, hL2] at icL
    rw [hL1, hH2] at icH
    simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false, ← heq, hpc, hA, sub_self,
      zero_mul, zero_div, add_zero] at icL icH
    apply hne
    rw [hLc]
    refine Prod.ext ?_ heq
    simp only
    linarith
  · exact hlt

/-- **The intuitive criterion in Exercise 11.14.** A PBE fails it if an off-path contract that
the retailer accepts when it believes `H` (strictly) gives `L` less and `H` more than in
equilibrium: take `J = {L}`. -/
theorem exFr_failsIC_of_dev {L H c : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    (a : ℝ × ℝ) (hoff : ∀ t, aS t ≠ a) (hacc : a.1 < (H - a.2) ^ 2 / 4)
    (hUL : 0 < (exFr L H c).eqPay aS sS false)
    (hLd : (exFr L H c).pay1 a true false < (exFr L H c).eqPay aS sS false)
    (hHd : (exFr L H c).eqPay aS sS true < (exFr L H c).pay1 a true true) :
    (exFr L H c).FailsIC ((exFr L H c).eqPay aS sS) aS := by
  have hT : true ∈ (exFr L H c).BRon Set.univ a := by
    have := exFr_mem_BRon (L := L) (H := H) (c := c) (Set.mem_univ true) a
    simpa [spTy, hacc.le] using this
  refine ⟨a, hoff, {false}, ⟨true, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun b _ => ?_, true, hT, hLd⟩
    cases b
    · simp only [exFr, Bool.false_eq_true, ite_false]; exact hUL.le
    · exact hLd.le
  · rw [exFr_BRon_H hacc hb]
    exact ⟨true, by simp, hHd⟩

/-- **Exercise 11.14 (ii)** (Tirole, p. 453; Answer, p. 457): "to eliminate the pooling
equilibria using the intuitive criterion, start from a pooling contract `{p_w, A}` and consider
a new contract with a slightly higher intermediate price and a slightly lower franchise fee,
which type `H` (but not type `L`) prefers to the pooling contract". Every pooling PBE
(`c < L`, `0 < α < 1`) fails the intuitive criterion. -/
theorem exercise_11_14_ii_pool {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) (hpool : aS false = aS true) :
    (exFr L H c).FailsIC ((exFr L H c).eqPay aS sS) aS := by
  rcases hx : aS true with ⟨A, p⟩
  have haS : aS = fun _ => ((A, p) : ℝ × ℝ) := by
    funext t; cases t
    · rw [hpool, hx]
    · exact hx
  have h' : (exFr L H c).IsSigPBE (spPrior α) (fun _ => ((A, p) : ℝ × ℝ)) sS μ := haS ▸ h
  obtain ⟨b1, b2⟩ := spence_pbe_pool_beliefs h'
  obtain ⟨hgeL, hacc, hUL⟩ := exFr_pbe_facts hcL hLH h' false
  obtain ⟨-, -, hUH⟩ := exFr_pbe_facts hcL hLH h' true
  have hbr := ((exFr_BR L H c _ (by rw [b1, b2]; ring) _ _).1 (hacc ▸ h'.1 (A, p))).1 rfl
  simp only [exFrV, b1, b2] at hbr
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at hUL hUH hgeL
  rw [hUL] at hgeL
  -- the pooling price is below `(L + H)/2`
  have hp : 2 * p < L + H := by
    by_contra hn
    push Not at hn
    have hx0 : 0 < p - c := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hα1.le) (mul_nonneg (sub_nonneg.2 hLH.le)
      (sub_nonneg.2 hn)), sq_nonneg (p - c), mul_pos hx0 hx0]
  have hsq : (L - p) ^ 2 < (H - p) ^ 2 := by nlinarith
  set G := (H - p) ^ 2 / 4 - A with hG
  have hG0 : 0 < G := by nlinarith
  set K := (p - c) / 2 + (H - L) / 4 with hK
  set δ := min 1 (G / (2 * (|K| + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hG0 (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * (|K| + 1)) ≤ G := by
    have := min_le_right 1 (G / (2 * (|K| + 1)))
    rwa [← hδ, le_div_iff₀ (by positivity)] at this
  set a : ℝ × ℝ := (A + δ * (2 * p - c - L + δ) / 2 - δ * (H - L) / 4, p + δ) with ha
  have hpayL : (exFr L H c).pay1 a true false =
      A + (p - c) * (L - p) / 2 - δ * (H - L) / 4 := by
    simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false, ha]
    ring
  have hpayH : (exFr L H c).pay1 a true true =
      A + (p - c) * (H - p) / 2 + δ * (H - L) / 4 := by
    simp only [exFr, ite_true, spTy, ha]
    ring
  have hKabs : δ * K ≤ δ * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hδ0.le
  refine exFr_failsIC_of_dev a (fun t ht => ?_) ?_ ?_ ?_ ?_
  · have := congrArg Prod.snd ht
    rw [haS] at this
    simp only [ha] at this
    linarith
  · simp only [ha]
    nlinarith [abs_nonneg K]
  · rw [haS, hUL]; nlinarith [sq_nonneg (L - c)]
  · rw [hpayL, haS, hUL]
    nlinarith
  · rw [hpayH, haS, hUH]
    nlinarith

/-- The least-cost separating margin `x* = p_w(H) − c`: the positive root of `L`'s binding
incentive constraint `x² + 2(H − L)x = (H − c)² − (L − c)²`, i.e.
`x* = √(2(H − c)(H − L)) − (H − L)`. -/
noncomputable def exXs (L H c : ℝ) : ℝ := Real.sqrt (2 * (H - c) * (H - L)) - (H - L)

theorem exXs_props {L H c : ℝ} (hcL : c < L) (hLH : L < H) :
    0 < exXs L H c ∧ exXs L H c ^ 2 + 2 * (H - L) * exXs L H c = (H - c) ^ 2 - (L - c) ^ 2 := by
  have hD : 0 ≤ 2 * (H - c) * (H - L) := by
    have : 0 ≤ H - c := by linarith
    have : 0 ≤ H - L := by linarith
    positivity
  have hs := Real.sq_sqrt hD
  refine ⟨?_, by unfold exXs; linear_combination hs⟩
  unfold exXs
  have : H - L < Real.sqrt (2 * (H - c) * (H - L)) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  linarith

/-- The least-cost separating contracts: `L` offers `((L − c)²/4, c)`, `H` offers
`((H − c − x*)²/4, c + x*)`. -/
noncomputable def exLCS (L H c : ℝ) (t : Bool) : ℝ × ℝ :=
  if t then ((H - c - exXs L H c) ^ 2 / 4, c + exXs L H c) else ((L - c) ^ 2 / 4, c)

/-- The supporting beliefs: `H` after `H`'s contract; off the path, `L` after
`p_w ≤ c + x*` and `H` after `p_w > c + x*`. -/
noncomputable def exLCSη (L H c : ℝ) (a : ℝ × ℝ) : ℝ :=
  if a = exLCS L H c true then 0 else if a.2 ≤ c + exXs L H c then 1 else 0

/-- **Exercise 11.14 (ii)**: the least-cost separating contracts with the beliefs `exLCSη` form a
PBE (type `L` is indifferent between its contract and `H`'s), and type `t₁`'s payoff from any
contract is at most its equilibrium payoff. -/
theorem exLCS_isSigPBE {L H c α : ℝ} (hcL : c < L) (hLH : L < H) :
    (exFr L H c).IsSigPBE (spPrior α) (exLCS L H c) (exFrResp L H (exLCSη L H c))
      (fun a => spBelief (exLCSη L H c a)) ∧
      (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) false = (L - c) ^ 2 / 4 ∧
      (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) true =
        ((H - c) ^ 2 - exXs L H c ^ 2) / 4 := by
  obtain ⟨hx0, hxid⟩ := exXs_props hcL hLH
  have hne : exLCS L H c false ≠ exLCS L H c true := by
    intro h'
    have := congrArg Prod.snd h'
    simp only [exLCS, Bool.false_eq_true, ite_false, ite_true] at this
    linarith
  have hηL : exLCSη L H c (exLCS L H c false) = 1 := by
    have : (exLCS L H c false).2 ≤ c + exXs L H c := by simp [exLCS]; linarith
    simp [exLCSη, hne, this]
  have hηH : exLCSη L H c (exLCS L H c true) = 0 := by simp [exLCSη]
  have hrL : exFrResp L H (exLCSη L H c) (exLCS L H c false) = true := by
    rw [exFrResp, hηL, decide_eq_true_eq]
    simp only [exFrV, spBelief, exLCS, Bool.false_eq_true, ite_false, ite_true]
    apply le_of_eq; ring
  have hrH : exFrResp L H (exLCSη L H c) (exLCS L H c true) = true := by
    rw [exFrResp, hηH, decide_eq_true_eq]
    simp only [exFrV, spBelief, exLCS, ite_true, Bool.false_eq_true, ite_false]
    apply le_of_eq; ring
  have hUL : (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) false =
      (L - c) ^ 2 / 4 := by
    simp only [TSigGame.eqPay, hrL]
    simp only [exFr, exLCS, ite_true, Bool.false_eq_true, ite_false, spTy]
    ring
  have hUH : (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) true =
      ((H - c) ^ 2 - exXs L H c ^ 2) / 4 := by
    simp only [TSigGame.eqPay, hrH]
    simp only [exFr, exLCS, ite_true, spTy]
    ring
  refine ⟨⟨fun a => exFrResp_mem_BR L H c _ a, fun t a => ?_, fun a => spBelief_isBelief
    (by unfold exLCSη; split_ifs <;> norm_num) (by unfold exLCSη; split_ifs <;> norm_num),
    spence_bayes_sep hne hηL hηH⟩, hUL, hUH⟩
  change _ ≤ (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) t
  have hpay : ∀ b : Bool, (exFr L H c).pay1 a b t =
      if b then a.1 + (a.2 - c) * (spTy L H t - a.2) / 2 else 0 := fun b => rfl
  rw [hpay]
  have hU0 : ∀ t', 0 ≤ (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) t' := by
    intro t'
    cases t'
    · rw [hUL]; positivity
    · rw [hUH]; nlinarith
  split_ifs with hacc
  · rw [exFrResp, decide_eq_true_eq] at hacc
    by_cases haH : a = exLCS L H c true
    · subst haH
      cases t
      · rw [hUL]
        simp only [exLCS, ite_true, spTy, Bool.false_eq_true, ite_false]
        nlinarith
      · rw [hUH]
        simp only [exLCS, ite_true, spTy]
        nlinarith
    · by_cases hlow : a.2 ≤ c + exXs L H c
      · have hη : exLCSη L H c a = 1 := by simp [exLCSη, haH, hlow]
        rw [hη] at hacc
        simp only [exFrV, spBelief, Bool.false_eq_true, ite_false, ite_true, sub_self,
          zero_mul, one_mul, add_zero] at hacc
        cases t
        · rw [hUL]
          simp only [spTy, Bool.false_eq_true, ite_false]
          nlinarith [sq_nonneg (a.2 - c)]
        · rw [hUH]
          simp only [spTy, ite_true]
          nlinarith [sq_nonneg (a.2 - c)]
      · have hη : exLCSη L H c a = 0 := by simp [exLCSη, haH, hlow]
        rw [hη] at hacc
        simp only [exFrV, spBelief, Bool.false_eq_true, ite_false, ite_true, sub_zero,
          zero_mul, one_mul, zero_add] at hacc
        push Not at hlow
        cases t
        · rw [hUL]
          simp only [spTy, Bool.false_eq_true, ite_false]
          nlinarith [mul_pos hx0 (sub_pos.2 hLH)]
        · rw [hUH]
          simp only [spTy, ite_true]
          nlinarith
  · exact hU0 t

/-- **Exercise 11.14 (ii)** (Tirole, p. 453): the least-cost separating PBE (`p_w(L) = c`,
`p_w(H) = c + x* > c`) satisfies the intuitive criterion; and every PBE (`c < L`, `0 < α < 1`)
satisfying it is separating, with type `L` charging `p_w = c` and type `H` charging
`p_w > c`. -/
theorem exercise_11_14_ii {L H c α : ℝ} (hcL : c < L) (hLH : L < H) (hα0 : 0 < α)
    (hα1 : α < 1) :
    ((exFr L H c).IsSigPBE (spPrior α) (exLCS L H c) (exFrResp L H (exLCSη L H c))
        (fun a => spBelief (exLCSη L H c a)) ∧
      ¬ (exFr L H c).FailsIC ((exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)))
        (exLCS L H c) ∧ (exLCS L H c false).2 = c ∧ c < (exLCS L H c true).2) ∧
      ∀ (aS : Bool → ℝ × ℝ) (sS : ℝ × ℝ → Bool) (μ : ℝ × ℝ → Bool → ℝ),
        (exFr L H c).IsSigPBE (spPrior α) aS sS μ →
          ¬ (exFr L H c).FailsIC ((exFr L H c).eqPay aS sS) aS →
            (aS false).2 = c ∧ c < (aS true).2 := by
  obtain ⟨hx0, hxid⟩ := exXs_props hcL hLH
  obtain ⟨hpbe, hUL, hUH⟩ := exLCS_isSigPBE (α := α) hcL hLH
  refine ⟨⟨hpbe, ?_, by simp [exLCS], by simpa [exLCS] using hx0⟩, fun aS sS μ h hIC => ?_⟩
  · have hl0 : 0 < L - c := by linarith
    have hUL0 : 0 < (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) false := by
      rw [hUL]; positivity
    have hUH0 : 0 < (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) true := by
      rw [hUH]; nlinarith
    rintro ⟨a, -, J, ⟨t0, ht0⟩, hJ, hck⟩
    by_cases hLJ : false ∈ J
    · have hHJ : true ∉ J := by
        cases t0
        · exact absurd hLJ ht0
        · exact ht0
      have hmem := exFr_mem_BRon (L := L) (H := H) (c := c) (show true ∈ Jᶜ from hHJ) a
      obtain ⟨t, htJ, hlt⟩ := hck _ hmem
      cases t
      · exact htJ hLJ
      rw [hUH] at hlt
      by_cases hacc : a.1 ≤ (H - a.2) ^ 2 / 4
      · simp only [exFr, ite_true, spTy, hacc, decide_true] at hlt
        have hT : true ∈ (exFr L H c).BRon Set.univ a := by
          have := exFr_mem_BRon (L := L) (H := H) (c := c) (Set.mem_univ true) a
          simpa [spTy, hacc] using this
        have hdom := (hJ false hLJ).1 true hT
        rw [hUL] at hdom
        simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false] at hdom
        by_cases hxx : exXs L H c ≤ a.2 - c
        · nlinarith [sq_nonneg (a.2 - c - exXs L H c)]
        · push Not at hxx
          nlinarith
      · simp only [exFr, ite_true, spTy, hacc, decide_false, Bool.false_eq_true,
          ite_false] at hlt
        nlinarith
    · by_cases hHJ : true ∈ J
      · have hmem := exFr_mem_BRon (L := L) (H := H) (c := c) (show false ∈ Jᶜ from hLJ) a
        obtain ⟨t, htJ, hlt⟩ := hck _ hmem
        cases t
        · rw [hUL] at hlt
          by_cases hacc : a.1 ≤ (L - a.2) ^ 2 / 4
          · simp only [exFr, spTy, Bool.false_eq_true, ite_false, hacc, decide_true,
              ite_true] at hlt
            nlinarith [sq_nonneg (a.2 - c)]
          · simp only [exFr, spTy, Bool.false_eq_true, ite_false, hacc, decide_false] at hlt
            nlinarith [sq_nonneg (L - c)]
        · exact htJ hHJ
      · have hall : ∀ t, t ∈ Jᶜ := fun t => by cases t <;> assumption
        have hmem : exFrResp L H (exLCSη L H c) a ∈ (exFr L H c).BRon Jᶜ a :=
          ⟨_, ⟨(spBelief_isBelief (η := exLCSη L H c a) (by unfold exLCSη; split_ifs <;> norm_num)
            (by unfold exLCSη; split_ifs <;> norm_num)).1, (spBelief_isBelief (η := exLCSη L H c a)
            (by unfold exLCSη; split_ifs <;> norm_num)
            (by unfold exLCSη; split_ifs <;> norm_num)).2.1, fun t _ => hall t⟩,
            exFrResp_mem_BR L H c _ a⟩
        obtain ⟨t, -, hlt⟩ := hck _ hmem
        exact absurd hlt (not_lt.2 (hpbe.2.1 t a))
  · by_cases hpool : aS false = aS true
    · exact absurd (exercise_11_14_ii_pool hcL hLH hα0 hα1 h hpool) hIC
    · obtain ⟨hL, hH⟩ := exercise_11_14_ii_sep hcL hLH hα0 hα1 h hpool
      exact ⟨by rw [hL], hH⟩

/-! ### Footnote 35: a semi-separating PBE of Example 1 -/

/-- The pooled action `(2/3, 5/3)` of the semi-separating instance (`L = 1`, `H = 2`). -/
noncomputable def spHybA : NNReal × ℝ := (⟨2 / 3, by norm_num⟩, 5 / 3)

/-- The separating action `(0, 1)` of the semi-separating instance. -/
def spHybB : NNReal × ℝ := (0, 1)

/-- The semi-separating sender strategy (`L = 1`, `H = 2`, `α = 1/2`): `L` sends `(0, 1)` and
`(2/3, 5/3)` with probability `1/2` each, `H` sends `(2/3, 5/3)`. -/
noncomputable def spHybσ (t : Bool) (a : NNReal × ℝ) : ℝ :=
  if t then (if a = spHybA then 1 else 0)
  else (if a = spHybA then 1 / 2 else if a = spHybB then 1 / 2 else 0)

/-- The belief `p̃₁(L | a₁)`: `1/3` after `(2/3, 5/3)` (Bayes), `1` otherwise. -/
noncomputable def spHybη (a : NNReal × ℝ) : ℝ := if a = spHybA then 1 / 3 else 1

theorem spHybA_ne_B : spHybA ≠ spHybB := by
  intro h
  have := congrArg Prod.snd h
  norm_num [spHybA, spHybB] at this

/-- **Footnote 35** (Tirole, p. 450), instance: Example 1 with `L = 1`, `H = 2`, `α = 1/2` has a
genuinely semi-separating PBE (type `L` randomises between `(0, 1)` and the pooled action
`(2/3, 5/3)`, which `H` sends; the firm accepts both), so `footnote_11_35` is not vacuous; and
this hybrid PBE fails the intuitive criterion, with equilibrium payoffs `1` and `4/3`. -/
theorem footnote_11_35_instance :
    (spence 1 2).IsSigHybridPBE (spPrior (1 / 2)) spHybσ (spResp 1 2 spHybη)
        (fun a => spBelief (spHybη a)) ∧
      0 < spHybσ false spHybA ∧ 0 < spHybσ true spHybA ∧ 0 < spHybσ false spHybB ∧
      (spence 1 2).FailsICHybrid (fun t => if t then 4 / 3 else 1) spHybσ := by
  have hAB := spHybA_ne_B
  have hBA := hAB.symm
  have hrA : spResp 1 2 spHybη spHybA = true := by
    simp [spResp, spHybη, spHybA]
    norm_num
  have hrB : spResp 1 2 spHybη spHybB = true := by
    simp only [spResp, spHybη, hBA, ↓reduceIte, decide_eq_true_eq]
    norm_num [spHybB]
  have hpA : ∀ t, (spence 1 2).pay1 spHybA true t = if t then 4 / 3 else 1 := by
    intro t
    have hA1 : ((spHybA.1 : NNReal) : ℝ) = 2 / 3 := rfl
    have hA2 : spHybA.2 = 5 / 3 := rfl
    rw [spence_pay1_true, hA1, hA2]
    cases t <;> simp only [spTy, ite_true, Bool.false_eq_true, ite_false] <;> norm_num
  have hpB : (spence 1 2).pay1 spHybB true false = 1 := by simp [spence, spHybB, spTy]
  -- every action gives at most `1` to both types except `(2/3, 5/3)`
  have hother : ∀ a t, a ≠ spHybA →
      (spence 1 2).pay1 a (spResp 1 2 spHybη a) t ≤ 1 := by
    intro a t ha
    have hη : spHybη a = 1 := by simp [spHybη, ha]
    have hd : 0 ≤ (a.1 : ℝ) / spTy 1 2 t := div_nonneg a.1.coe_nonneg (spTy_pos one_pos
      one_lt_two t).le
    cases hr : spResp 1 2 spHybη a
    · linarith [spence_pay1_false_nonpos one_pos one_lt_two a t]
    · rw [spence_pay1_true]
      have : a.2 ≤ 1 := by
        simp only [spResp, hη, decide_eq_true_eq] at hr
        linarith
      linarith
  have hH : (spence 1 2).IsSigHybridPBE (spPrior (1 / 2)) spHybσ (spResp 1 2 spHybη)
      (fun a => spBelief (spHybη a)) := by
    refine ⟨fun t a => ?_, ⟨{spHybA, spHybB}, fun t => ⟨fun a ha => ?_, ?_⟩⟩,
      fun a => spResp_mem_BR 1 2 spHybη a, fun t a ha a' => ?_, fun a => ?_, fun a t => ?_⟩
    · unfold spHybσ; split_ifs <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      cases t <;> simp [spHybσ, ha.1, ha.2]
    · rw [Finset.sum_pair hAB]
      cases t <;> norm_num [spHybσ, hBA]
    · have hu : (spence 1 2).pay1 a (spResp 1 2 spHybη a) t = if t then 4 / 3 else 1 := by
        by_cases haA : a = spHybA
        · rw [haA, hrA, hpA]
        · have haB : a = spHybB := by
            by_contra hne
            cases t <;> simp [spHybσ, haA, hne] at ha
          have ht : t = false := by
            cases t
            · rfl
            · simp [spHybσ, haA] at ha
          rw [haB, hrB, ht, hpB]
          simp
      rw [hu]
      by_cases ha' : a' = spHybA
      · rw [ha', hrA, hpA]
      · have := hother a' t ha'
        cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
    · change SignalingGame.IsBeliefOn Set.univ (spBelief (spHybη a))
      exact spBelief_isBelief (by unfold spHybη; split_ifs <;> norm_num)
        (by unfold spHybη; split_ifs <;> norm_num)
    · simp only [Fintype.sum_bool, spPrior, spHybσ, spHybη, spBelief, ite_true,
        Bool.false_eq_true, ite_false]
      by_cases haA : a = spHybA
      · cases t <;> simp [haA] <;> norm_num
      · by_cases haB : a = spHybB
        · cases t <;> simp [haB, hBA]
        · cases t <;> simp [haA, haB]
  refine ⟨hH, by simp [spHybσ], by simp [spHybσ], by simp [spHybσ, hBA], ?_⟩
  refine footnote_11_35 one_pos one_lt_two (by norm_num) (by norm_num) hH
    (e := spHybA.1) (w := spHybA.2) (by simp [spHybσ]) (by simp [spHybσ]) ?_
  intro t a ha
  by_cases haA : a = spHybA
  · rw [haA, hrA, hpA]
  · have haB : a = spHybB := by
      by_contra hne
      cases t <;> simp [spHybσ, haA, hne] at ha
    have ht : t = false := by
      cases t
      · rfl
      · simp [spHybσ, haA] at ha
    rw [haB, hrB, ht, hpB]
    simp

end TIO.GameTheoryManual
