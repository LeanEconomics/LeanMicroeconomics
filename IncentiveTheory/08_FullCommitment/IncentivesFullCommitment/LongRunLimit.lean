/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.QuadraticLongRun
import Mathlib.Analysis.Convex.Continuous

/-!
# Patient relationships: Proposition 8.5

Laffont and Martimort, (8.74) and Proposition 8.5 (pp. 316-317): as `δ` goes to one, the principal's
per-period profit converges to the first-best profit `W* = π₁S̄ + (1 - π₁)S̲ - h(ψ)`.

The proposition is proved for **every** convex cost of utility, not only the quadratic one: it is
enough that the utility levels of the static contract of Chapter 4 are interior. The proof uses the
contract `fading`, in which the reward for an output is paid over many periods at a rate that fades
slowly: the levels stay near the static ones and their variance is small. With the fading rate
`ρ = 1` it is the optimal contract of the quadratic model.

* `claim_8_first_best`: the first-best cost, the lower bound for all contracts.
* `fading_spec`: incentive compatibility and cost of the fading contract.
* `proposition_8_5`: the general result, uniform over bounded promises.
* `proposition_8_5_utility`, `proposition_8_5_quadratic`: the agent of Chapter 4 (which includes the
  quadratic utility on its true range `u ≥ -1/r`), and the quadratic model of the book.
* `equation_8_74`, `claim_8_uniform_printed_false`: the per-period value function, and the failure
  of uniform convergence over all promises.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- The infinitely repeated relationship with cost of utility `h` on the levels `L`. -/
def longRun (B : Binary) (h : ℝ → ℝ) (L : Set ℝ) (hc : ConvexOn ℝ L h) (δ : ℝ) (h0 : 0 < δ)
    (h1 : δ < 1) : LongRun := ⟨B, δ, h0, h1, h, L, hc⟩

variable {B : Binary} {h : ℝ → ℝ} {L : Set ℝ} {hc : ConvexOn ℝ L h} {δ : ℝ} {h0 : 0 < δ}
  {h1 : δ < 1} {S : Pair} {U m : ℝ} {v : Contract}

/-! ### The first best -/

/-- A supporting line of the cost of utility bounds the cost of every contract that gives the agent
at least `U` under high effort, incentive compatible or not. -/
theorem cost_ge_line (hm0 : 0 ≤ m) {c : ℝ} (hline : ∀ w ∈ L, h c + m * (w - c) ≤ h w)
    (hL : ∀ k, (v k).InSet L)
    (hF : Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).flow v always))
    (hP : Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).pay v always))
    (hU : U ≤ (longRun B h L hc δ h0 h1).value v always) :
    (h c + m * (B.psi + (1 - δ) * U - c)) / (1 - δ) ≤ (longRun B h L hc δ h0 h1).cost v always := by
  set M := longRun B h L hc δ h0 h1 with hM
  have hp := LongRun.pr_isProb (M := M) always
  have h1' := sub_pos.2 h1
  have a1 := abs_const h0.le h1 (M.pr always) (h c + m * (B.psi - c))
  have a2 := hF.const_mul m
  have hmono := disc_mono h0.le hp (a1.add h0.le hp a2) hP fun k => by
    have e1 : M.flow v always k = (v k).mean B.p1 - B.psi := LongRun.flow_always v k
    have e2 : M.pay v always k = ((v k).map h).mean B.p1 := LongRun.pay_always v k
    have k1 := mul_le_mul_of_nonneg_left (hline _ (hL k).1) B.p1_pos.le
    have k2 := mul_le_mul_of_nonneg_left (hline _ (hL k).2) (sub_pos.2 B.p1_lt_one).le
    rw [e1, e2]
    simp only [Pair.mean, Pair.map]
    linarith
  rw [disc_add h0.le hp a1 a2, disc_const h0.le h1, disc_const_mul] at hmono
  have e : disc δ (M.pr always) (M.flow v always) = M.value v always := rfl
  have e' : disc δ (M.pr always) (M.pay v always) = M.cost v always := rfl
  rw [e, e'] at hmono
  refine le_trans ?_ hmono
  have := mul_le_mul_of_nonneg_left hU hm0
  have e2 : (h c + m * (B.psi + (1 - δ) * U - c)) / (1 - δ) =
      (h c + m * (B.psi - c)) / (1 - δ) + m * U := by field_simp; ring
  rw [e2]; linarith

/-- **The first-best profit** (Laffont-Martimort, p. 316, "the complete information expected
surplus"). If effort is observed, no contract that gives the agent at least `U` with high effort in
every period costs less than the constant level `c = ψ + (1 - δ) U`, whose cost per period is
`h(c)`; the constant contract is available and gives exactly `U`. For `U = 0` the first-best profit
per period is `W* = π₁S̄ + (1 - π₁)S̲ - h(ψ)`. -/
theorem claim_8_first_best (hm0 : 0 ≤ m) (hcL : B.psi + (1 - δ) * U ∈ L)
    (hline : ∀ w ∈ L, h (B.psi + (1 - δ) * U) + m * (w - (B.psi + (1 - δ) * U)) ≤ h w) :
    (∀ v : Contract, (∀ k, (v k).InSet L) →
      Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).flow v always) →
      Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).pay v always) →
      U ≤ (longRun B h L hc δ h0 h1).value v always →
      h (B.psi + (1 - δ) * U) / (1 - δ) ≤ (longRun B h L hc δ h0 h1).cost v always) ∧
    (List Bool → (Pair.const (B.psi + (1 - δ) * U)).InSet L) ∧
    (longRun B h L hc δ h0 h1).value (fun _ => Pair.const (B.psi + (1 - δ) * U)) always = U ∧
    (longRun B h L hc δ h0 h1).cost (fun _ => Pair.const (B.psi + (1 - δ) * U)) always =
      h (B.psi + (1 - δ) * U) / (1 - δ) := by
  have h1' := (sub_pos.2 h1).ne'
  refine ⟨fun v hL hF hP hU => ?_, fun _ => ⟨hcL, hcL⟩, ?_, ?_⟩
  · have := cost_ge_line hm0 hline hL hF hP hU
    rwa [sub_self, mul_zero, add_zero] at this
  · have e : (longRun B h L hc δ h0 h1).flow (fun _ => Pair.const (B.psi + (1 - δ) * U)) always =
        fun _ => (1 - δ) * U := by
      funext k; rw [LongRun.flow_always, Pair.mean_const]
      change B.psi + (1 - δ) * U - B.psi = _
      ring
    unfold LongRun.value
    rw [e]
    exact (disc_const h0.le h1 _ _).trans (by field_simp)
  · have e : (longRun B h L hc δ h0 h1).pay (fun _ => Pair.const (B.psi + (1 - δ) * U)) always =
        fun _ => h (B.psi + (1 - δ) * U) := by
      funext k; rw [LongRun.pay_always]
      change (Pair.const (h (B.psi + (1 - δ) * U))).mean _ = _
      rw [Pair.mean_const]
    unfold LongRun.cost
    rw [e]
    exact disc_const h0.le h1 _ _

/-! ### The fading contract -/

/-- The credit after a history: each reward or punishment is added, and a share `1 - ρ` of the
credit is lost from one period to the next. -/
noncomputable def fade (B : Binary) (ρ : ℝ) (x : ℝ) : List Bool → ℝ
  | [] => x
  | b :: k => fade B ρ (ρ * (x + shock B b)) k

/-- The contract that pays the share `1 - δρ` of the credit in each period, on top of the constant
level `ψ + (1 - δ) U`. -/
noncomputable def fading (B : Binary) (δ ρ U : ℝ) : Contract := fun k =>
  ⟨B.psi + (1 - δ) * U + (1 - δ * ρ) * (fade B ρ 0 k + shock B true),
    B.psi + (1 - δ) * U + (1 - δ * ρ) * (fade B ρ 0 k + shock B false)⟩

theorem fade_snoc (ρ x : ℝ) (k : List Bool) (b : Bool) :
    fade B ρ x (k ++ [b]) = ρ * (fade B ρ x k + shock B b) := by
  induction k generalizing x with
  | nil => rfl
  | cons a k ih => exact ih _

/-- The credit after the current output stays between the static punishment and reward, scaled by
`1 / (1 - ρ)`. -/
theorem fade_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : List Bool) (b : Bool) :
    -(B.p1 * (B.psi / B.dp)) / (1 - ρ) ≤ fade B ρ 0 k + shock B b ∧
      fade B ρ 0 k + shock B b ≤ (1 - B.p1) * (B.psi / B.dp) / (1 - ρ) := by
  have hq := sub_pos.2 hρ1
  have a1 := mul_pos B.p1_pos B.spread_pos
  have a2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  have hs : ∀ b, -(B.p1 * (B.psi / B.dp)) ≤ shock B b ∧
      shock B b ≤ (1 - B.p1) * (B.psi / B.dp) := by
    intro b
    cases b <;> simp only [shock, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  have e : ∀ a : ℝ, a / (1 - ρ) = a + ρ * (a / (1 - ρ)) := fun a => by field_simp; ring
  have key : ρ * (-(B.p1 * (B.psi / B.dp)) / (1 - ρ)) ≤ fade B ρ 0 k ∧
      fade B ρ 0 k ≤ ρ * ((1 - B.p1) * (B.psi / B.dp) / (1 - ρ)) := by
    induction k using List.reverseRecOn with
    | nil =>
      have k1 := mul_nonneg hρ0 (div_pos a1 hq).le
      have k2 := mul_nonneg hρ0 (div_pos a2 hq).le
      change _ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ _
      rw [neg_div]
      constructor <;> linarith
    | append_singleton k c ih =>
      rw [fade_snoc]
      constructor
      · refine mul_le_mul_of_nonneg_left ?_ hρ0
        rw [e]; exact (add_le_add (hs c).1 ih.1).trans_eq (add_comm _ _)
      · refine mul_le_mul_of_nonneg_left ?_ hρ0
        rw [e]; exact (add_comm _ _).trans_le (add_le_add (hs c).2 ih.2)
  constructor
  · rw [e]; linarith [(hs b).1, key.1]
  · rw [e]; linarith [(hs b).2, key.2]

/-- **The fading contract** is incentive compatible against all strategies and worth exactly `U`. If
its levels stay in an interval `J` of available levels on which `h` is bounded by
`h(ψ) + m (w - ψ) + ε + K (w - ψ)²`, its cost per period exceeds `h(ψ)` by little. -/
theorem fading_spec {ρ ε K lo hi : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hK : 0 ≤ K)
    (hJ : Set.Icc lo hi ⊆ L)
    (hlo : lo ≤ B.psi + (1 - δ) * U + (1 - δ * ρ) * (-(B.p1 * (B.psi / B.dp)) / (1 - ρ)))
    (hhi : B.psi + (1 - δ) * U + (1 - δ * ρ) * ((1 - B.p1) * (B.psi / B.dp) / (1 - ρ)) ≤ hi)
    (hbd : ∀ w ∈ Set.Icc lo hi, h w ≤ h B.psi + m * (w - B.psi) + ε + K * (w - B.psi) ^ 2)
    (hcont : ∃ C, ∀ w ∈ Set.Icc lo hi, |h w| ≤ C) :
    (longRun B h L hc δ h0 h1).Feasible U (fading B δ ρ U) always ∧
      (1 - δ) * (longRun B h L hc δ h0 h1).cost (fading B δ ρ U) always ≤
        h B.psi + ε + m * ((1 - δ) * U) + 2 * K * ((1 - δ) * U) ^ 2 +
          2 * K * (1 - δ * ρ) ^ 2 / (1 - δ * ρ ^ 2) *
            (B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2) := by
  set M := longRun B h L hc δ h0 h1 with hM
  have hp := LongRun.pr_isProb (M := M) always
  have h1' := sub_pos.2 h1
  have hκ : 0 < 1 - δ * ρ := by
    have := mul_le_mul_of_nonneg_left hρ1.le h0.le; linarith
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hd : 0 < 1 - δ * ρ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hρ2 h0.le; linarith
  set x := fade B ρ 0 with hx
  -- the levels stay in the interval
  have hlev : ∀ k b, (fading B δ ρ U k).toFun b ∈ Set.Icc lo hi := by
    intro k b
    obtain ⟨b1, b2⟩ := fade_bounds (B := B) hρ0 hρ1 k b
    have k1 := mul_le_mul_of_nonneg_left b1 hκ.le
    have k2 := mul_le_mul_of_nonneg_left b2 hκ.le
    have e : (fading B δ ρ U k).toFun b =
        B.psi + (1 - δ) * U + (1 - δ * ρ) * (fade B ρ 0 k + shock B b) := by
      cases b <;> simp [fading, Pair.toFun]
    rw [e]
    exact ⟨by linarith, by linarith⟩
  have hhi' : ∀ k, (fading B δ ρ U k).hi ∈ Set.Icc lo hi := fun k => hlev k true
  have hlo' : ∀ k, (fading B δ ρ U k).lo ∈ Set.Icc lo hi := fun k => hlev k false
  have hpr := B.p1_pos
  have hqr := sub_pos.2 B.p1_lt_one
  have habs : ∀ {a b : ℝ} {D : ℝ}, |a| ≤ D → |b| ≤ D → |B.p1 * a + (1 - B.p1) * b| ≤ D := by
    intro a b D ha hb
    have a1 := abs_le.1 ha
    have a2 := abs_le.1 hb
    rw [abs_le]
    have := mul_le_mul_of_nonneg_left a1.1 hpr.le
    have := mul_le_mul_of_nonneg_left a1.2 hpr.le
    have := mul_le_mul_of_nonneg_left a2.1 hqr.le
    have := mul_le_mul_of_nonneg_left a2.2 hqr.le
    constructor <;> linarith
  have hflow : Abs δ (M.pr always) (M.flow (fading B δ ρ U) always) := by
    refine abs_of_linear h0.le h1 hp (a := max |lo| |hi| + B.psi) (b := 0) fun k => ?_
    have e : M.flow (fading B δ ρ U) always k = (fading B δ ρ U k).mean B.p1 - B.psi :=
      LongRun.flow_always _ k
    have k1 := habs (abs_le_max_abs_abs (hhi' k).1 (hhi' k).2)
      (abs_le_max_abs_abs (hlo' k).1 (hlo' k).2)
    rw [e, zero_mul, add_zero]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos B.psi_pos]
    exact add_le_add_left k1 _
  have hpay : Abs δ (M.pr always) (M.pay (fading B δ ρ U) always) := by
    obtain ⟨C, hC⟩ := hcont
    refine abs_of_linear h0.le h1 hp (a := C) (b := 0) fun k => ?_
    have e : M.pay (fading B δ ρ U) always k = ((fading B δ ρ U k).map h).mean B.p1 :=
      LongRun.pay_always _ k
    rw [e, zero_mul, add_zero]
    exact habs (hC _ (hhi' k)) (hC _ (hlo' k))
  -- bounded credits
  have hxb : ∃ D, ∀ k, |x k| ≤ D + 0 * (k.length : ℝ) := by
    refine ⟨max |-(B.p1 * (B.psi / B.dp)) / (1 - ρ)| |(1 - B.p1) * (B.psi / B.dp) / (1 - ρ)| +
      |shock B true|, fun k => ?_⟩
    obtain ⟨b1, b2⟩ := fade_bounds (B := B) hρ0 hρ1 k true
    have k1 := abs_le_max_abs_abs b1 b2
    have k2 := abs_sub (x k + shock B true) (shock B true)
    rw [add_sub_cancel_right] at k2
    rw [zero_mul, add_zero]; exact k2.trans (add_le_add_left k1 _)
  obtain ⟨D, hD⟩ := hxb
  have hrec : ∀ k, (U + x k) = B.p1 * ((fading B δ ρ U k).hi + δ * (U + x (k ++ [true]))) +
      (1 - B.p1) * ((fading B δ ρ U k).lo + δ * (U + x (k ++ [false]))) - B.psi := by
    intro k
    simp only [hx, fade_snoc, fading, shock, Bool.false_eq_true, ↓reduceIte]; ring
  obtain ⟨hI, hval⟩ := LongRun.implements_of_oneShot (M := M) (v := fading B δ ρ U)
    (W := fun k => U + x k) hflow hrec
    (fun k => by
      refine le_of_eq ?_
      simp only [hx, fade_snoc, fading, shock, Bool.false_eq_true, ↓reduceIte]
      change B.psi / B.dp = _ + δ * _ - (_ + δ * _)
      ring)
    (LongRun.tendsto_of_linear (a := |U| + D) (b := 0) fun k => by
      have := abs_add_le U (x k); have := hD k; linarith)
  have hval' : M.value (fading B δ ρ U) always = U := by
    rw [hval]; simp [hx, fade]
  refine ⟨⟨fun k => ⟨hJ (hhi' k), hJ (hlo' k)⟩, hI, hpay, hval'.ge⟩, ?_⟩
  -- a quadratic function of the credit bounds the cost
  set κ := 1 - δ * ρ with hκdef
  set σ := B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2 with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg (mul_pos hpr hqr).le (sq_nonneg _)
  set b := 2 * K * κ ^ 2 / (1 - δ * ρ ^ 2) with hb
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hd.le
  have hbeq : b * (1 - δ * ρ ^ 2) = 2 * K * κ ^ 2 := by rw [hb]; field_simp
  set g := h B.psi + ε + m * ((1 - δ) * U) + 2 * K * ((1 - δ) * U) ^ 2 + b * σ with hg
  have hlim := quad_tendsto h0.le h1 hp (W := x)
    (LongRun.tendsto_of_linear (M := M) hD always)
    ((abs_of_linear (a := D ^ 2) (b := 0) h0.le h1 hp fun k => by
      have := hD k
      rw [zero_mul, add_zero] at this ⊢
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2).tendsto_zero h0.le hp)
    (g / (1 - δ)) m b
  have hle := disc_le_of_bellman (X := fun k => g / (1 - δ) + m * x k + b * x k ^ 2) h0.le hp hpay
    (fun k => by
      have e1 : M.pay (fading B δ ρ U) always k = ((fading B δ ρ U k).map h).mean B.p1 :=
        LongRun.pay_always _ k
      have e2 : M.pr always k = B.p1 := congrFun LongRun.pr_always k
      have k1 := mul_le_mul_of_nonneg_left (hbd _ (hhi' k)) hpr.le
      have k2 := mul_le_mul_of_nonneg_left (hbd _ (hlo' k)) hqr.le
      have e3 : B.p1 * ((fading B δ ρ U k).hi - B.psi) +
          (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi) = (1 - δ) * U + κ * x k := by
        simp only [fading, shock, Bool.false_eq_true, ↓reduceIte]; ring
      have e4 : B.p1 * ((fading B δ ρ U k).hi - B.psi) ^ 2 +
          (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi) ^ 2 =
            ((1 - δ) * U + κ * x k) ^ 2 + κ ^ 2 * σ := by
        simp only [fading, shock, Bool.false_eq_true, ↓reduceIte, hσ]; ring
      have e5 : ((1 - δ) * U + κ * x k) ^ 2 ≤ 2 * ((1 - δ) * U) ^ 2 + 2 * (κ ^ 2 * x k ^ 2) := by
        nlinarith [sq_nonneg ((1 - δ) * U - κ * x k)]
      have e6 := mul_le_mul_of_nonneg_left e5 hK
      have e7 : 0 ≤ K * (κ ^ 2 * σ) := mul_nonneg hK (mul_nonneg (sq_nonneg _) hσ0)
      have hpaybd : M.pay (fading B δ ρ U) always k ≤ h B.psi + ε + m * ((1 - δ) * U + κ * x k) +
          2 * K * ((1 - δ) * U) ^ 2 + 2 * K * κ ^ 2 * (x k ^ 2 + σ) := by
        rw [e1]
        simp only [Pair.mean, Pair.map]
        have k3 : m * (B.p1 * ((fading B δ ρ U k).hi - B.psi) +
            (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi)) = m * ((1 - δ) * U + κ * x k) := by
          rw [e3]
        have k4 : K * (B.p1 * ((fading B δ ρ U k).hi - B.psi) ^ 2 +
            (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi) ^ 2) =
            K * (((1 - δ) * U + κ * x k) ^ 2 + κ ^ 2 * σ) := by rw [e4]
        linarith
      have e8 : B.p1 * (g / (1 - δ) + m * x (k ++ [true]) + b * x (k ++ [true]) ^ 2) +
          (1 - B.p1) * (g / (1 - δ) + m * x (k ++ [false]) + b * x (k ++ [false]) ^ 2) =
          g / (1 - δ) + m * ρ * x k + b * ρ ^ 2 * (x k ^ 2 + σ) := by
        simp only [hx, fade_snoc, shock, Bool.false_eq_true, ↓reduceIte, hσ]; ring
      have e9 : g / (1 - δ) = g + δ * (g / (1 - δ)) := by field_simp; ring
      rw [e2, e8]
      rw [← hbeq] at hpaybd
      have e10 : m * (κ * x k) = m * x k - δ * (m * ρ * x k) := by rw [hκdef]; ring
      linarith) hlim
  have e : disc δ (M.pr always) (M.pay (fading B δ ρ U) always) =
      M.cost (fading B δ ρ U) always := rfl
  have e0 : x [] = 0 := rfl
  rw [e, e0] at hle
  have h3 : M.cost (fading B δ ρ U) always ≤ g / (1 - δ) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 h1'.le
  rw [mul_div_cancel₀ _ h1'.ne'] at h4
  exact h4

/-! ### The limit -/

/-- A function continuous on a compact interval around `a` is below a line through its value at `a`,
up to `ε` and a multiple of the squared distance. -/
theorem quad_majorant {lo hi a ε : ℝ} (hcont : ContinuousOn h (Set.Icc lo hi)) (h1 : lo < a)
    (h2 : a < hi) (hε : 0 < ε) (m : ℝ) : ∃ K, 0 ≤ K ∧
      ∀ w ∈ Set.Icc lo hi, h w ≤ h a + m * (w - a) + ε + K * (w - a) ^ 2 := by
  have hc2 : ContinuousOn (fun w => h w - h a - m * (w - a)) (Set.Icc lo hi) := by fun_prop
  have ha : ContinuousAt (fun w => h w - h a - m * (w - a)) a :=
    hc2.continuousAt (Icc_mem_nhds h1 h2)
  obtain ⟨η, hη, hη2⟩ := Metric.continuousAt_iff.1 ha ε hε
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨h1.le, h2.le⟩)
  refine ⟨C / η ^ 2, by positivity, fun w hw => ?_⟩
  have k0 : 0 ≤ C / η ^ 2 * (w - a) ^ 2 := by positivity
  rcases lt_or_ge |w - a| η with h | h
  · have := hη2 (by rwa [Real.dist_eq] : dist w a < η)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    simp only [sub_self, mul_zero] at this
    linarith
  · have k1 := (le_abs_self _).trans (hC w hw)
    have k2 : η ^ 2 ≤ (w - a) ^ 2 := by
      rw [← sq_abs (w - a)]; exact pow_le_pow_left₀ hη.le h 2
    have k3 : C ≤ C / η ^ 2 * (w - a) ^ 2 := by
      have := mul_le_mul_of_nonneg_left k2 (div_nonneg hC0 (sq_nonneg η))
      rwa [div_mul_cancel₀ _ (pow_pos hη 2).ne'] at this
    linarith

/-- A convex function lies above its tangent lines. -/
theorem line_le (hc : ConvexOn ℝ L h) {a : ℝ} (ha : a ∈ L) (hm : HasDerivAt h m a) :
    ∀ w ∈ L, h a + m * (w - a) ≤ h w := by
  intro w hw
  rcases lt_trichotomy w a with hl | hl | hl
  · have := hc.slope_le_of_hasDerivAt hw ha hl hm
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hl)] at this
    linarith
  · rw [hl]; simp
  · have := hc.le_slope_of_hasDerivAt ha hw hl hm
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hl)] at this
    linarith

/-- **Proposition 8.5** (Laffont-Martimort, p. 316), for every convex cost of utility `h`,
differentiable and nondecreasing at `ψ`, whose static second-best levels `B.binding 0` of Chapter 4
are interior. For every `ε > 0` and every bound `K` on the promise there is a discount factor beyond
which, for all promises with `|U| ≤ K`, no long-term contract that induces high effort gives a
per-period profit above the first best `W* = π₁S̄ + (1 - π₁)S̲ - h(ψ)` by more than `ε`, and some
such contract gives at least `W* - ε`. So the optimal per-period profit converges to `W*`, uniformly
over bounded promises. -/
theorem proposition_8_5 (B : Binary) (hc : ConvexOn ℝ L h) (hm : HasDerivAt h m B.psi)
    (hm0 : 0 ≤ m) (hi : (B.binding 0).InSet (interior L)) (S : Pair) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hK : 0 ≤ K) : ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ U, |U| ≤ K →
      (∀ v, (longRun B h L hc δ h0 h1).Feasible U v always →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always ≤ S.mean B.p1 - h B.psi + ε) ∧
      (∃ v, (longRun B h L hc δ h0 h1).Feasible U v always ∧
        S.mean B.p1 - h B.psi - ε ≤ (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always) ∧
      ∀ v, (longRun B h L hc δ h0 h1).IsOptimal S U v →
        |(1 - δ) * (longRun B h L hc δ h0 h1).profit S v always - (S.mean B.p1 - h B.psi)| ≤ ε := by
  have hs := B.spread_pos
  have hpr := B.p1_pos
  have hqr := sub_pos.2 B.p1_lt_one
  set s := B.psi / B.dp with hsdef
  have ps := mul_pos hpr hs
  have qs := mul_pos hqr hs
  -- an interval of interior levels around the static levels
  have eh : (B.binding 0).hi = B.psi + (1 - B.p1) * s := by simp only [Binary.binding]; ring
  have el : (B.binding 0).lo = B.psi - B.p1 * s := by simp only [Binary.binding]; ring
  obtain ⟨η1, hη1, hb1⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi.1
  obtain ⟨η2, hη2, hb2⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi.2
  set η := min η1 η2 / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hη1 hη2)
  have hconv : Convex ℝ (interior L) := hc.1.interior
  have hhi : B.psi + (1 - B.p1) * s + η ∈ interior L := hb1 (by
    rw [Metric.mem_ball, Real.dist_eq, eh, add_sub_cancel_left, abs_of_pos hη0]
    linarith [min_le_left η1 η2])
  have hlo : B.psi - B.p1 * s - η ∈ interior L := hb2 (by
    rw [Metric.mem_ball, Real.dist_eq, el, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]
    linarith [min_le_right η1 η2])
  have hJ : Set.Icc (B.psi - B.p1 * s - η) (B.psi + (1 - B.p1) * s + η) ⊆ interior L :=
    hconv.ordConnected.out hlo hhi
  have hψL : B.psi ∈ interior L := hJ ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn h (Set.Icc (B.psi - B.p1 * s - η) (B.psi + (1 - B.p1) * s + η)) :=
    ((hc.subset interior_subset hconv).continuousOn isOpen_interior).mono hJ
  obtain ⟨C, hC0, hC⟩ := quad_majorant hcont (a := B.psi) (by linarith) (by linarith)
    (by linarith : (0 : ℝ) < ε / 4) m
  -- the supporting line at `ψ`
  have hline := line_le hc (interior_subset hψL) hm
  set σ := B.p1 * (1 - B.p1) * s ^ 2 with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg (mul_pos hpr hqr).le (sq_nonneg _)
  -- a fading rate that makes the variance small
  set z := min (1 / 2) (ε / (4 * (8 * C * σ + 1))) with hz
  have hCσ : 0 ≤ 8 * C * σ := mul_nonneg (by linarith) hσ0
  have hz0 : 0 < z := lt_min (by norm_num) (div_pos hε (by linarith))
  have hz1 : z ≤ 1 / 2 := min_le_left _ _
  have hz2 : 8 * C * σ * z ≤ ε / 4 := by
    have h2 : z ≤ ε / (4 * (8 * C * σ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h2
    linarith
  set ρ := 1 - z with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  -- how patient the relationship must be
  set d := min z (min (η / (s / z + K + 1)) (ε / (4 * (m * K + 2 * C * K ^ 2 + 1)))) with hd
  have hsz : 0 < s / z := div_pos hs hz0
  have hmK := mul_nonneg hm0 hK
  have hCK : 0 ≤ 2 * C * K ^ 2 := by positivity
  have hd0 : 0 < d := lt_min hz0 (lt_min (div_pos hη0 (by linarith)) (div_pos hε (by linarith)))
  have key : ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ U, |U| ≤ K →
      (∀ v, (longRun B h L hc δ h0 h1).Feasible U v always →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always ≤ S.mean B.p1 - h B.psi + ε) ∧
      ∃ v, (longRun B h L hc δ h0 h1).Feasible U v always ∧
        S.mean B.p1 - h B.psi - ε ≤ (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always := by
    intro δ h0 h1 hδ U hU
    have h1' := sub_pos.2 h1
    have hU' := abs_le.1 hU
    have hy : 1 - δ < d := by linarith
    have d1 : 1 - δ ≤ z := hy.le.trans (min_le_left _ _)
    have d2 : (1 - δ) * (s / z + K + 1) ≤ η := by
      have := hy.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ (by linarith)] at this
    have d3 : (1 - δ) * (4 * (m * K + 2 * C * K ^ 2 + 1)) ≤ ε := by
      have := hy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by linarith)] at this
    have hprof : ∀ v, (longRun B h L hc δ h0 h1).Feasible U v always →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always =
          S.mean B.p1 - (1 - δ) * (longRun B h L hc δ h0 h1).cost v always := by
      intro v hv
      have := LongRun.profit_always (M := longRun B h L hc δ h0 h1) (S := S) hv.2.2.1
      rw [this]
      change (1 - δ) * (S.mean B.p1 / (1 - δ) - _) = _
      rw [mul_sub, mul_div_cancel₀ _ h1'.ne']
    have hmU : -(m * K) ≤ m * U ∧ m * U ≤ m * K :=
      ⟨by have := mul_le_mul_of_nonneg_left hU'.1 hm0; linarith,
        mul_le_mul_of_nonneg_left hU'.2 hm0⟩
    have hmU1 := mul_le_mul_of_nonneg_left hmU.1 h1'.le
    have hmU2 := mul_le_mul_of_nonneg_left hmU.2 h1'.le
    have hCK' := mul_nonneg h1'.le hCK
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [hprof v hv]
      have := cost_ge_line (h0 := h0) (h1 := h1) (hc := hc) hm0 hline hv.1 hv.2.1.1 hv.2.2.1
        hv.2.2.2
      rw [div_le_iff₀ h1'] at this
      linarith
    · -- the levels of the fading contract stay in the interval
      have hκz : 1 - δ * ρ = z + (1 - δ) * ρ := by rw [hρ]; ring
      have hz' : 1 - ρ = z := by rw [hρ]; ring
      have hκ1 : (1 - δ * ρ) * (1 / z) ≤ 1 + (1 - δ) * (1 / z) := by
        rw [hκz]
        have e : (z + (1 - δ) * ρ) * (1 / z) = 1 + (1 - δ) * (1 / z) * ρ := by field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_left hρ1.le (mul_pos h1' (one_div_pos.2 hz0)).le
        linarith
      have hdev : (1 - δ) * |U| + (1 - δ) * (1 / z) * s ≤ η := by
        have k1 := mul_le_mul_of_nonneg_left hU h1'.le
        have e : (1 - δ) * (s / z + K + 1) = (1 - δ) * (1 / z) * s + (1 - δ) * K + (1 - δ) := by
          ring
        rw [e] at d2; linarith
      have hUabs := abs_le.1 (le_refl (|U|))
      have u1 := mul_le_mul_of_nonneg_left hUabs.1 h1'.le
      have u2 := mul_le_mul_of_nonneg_left hUabs.2 h1'.le
      have w0 : 0 ≤ (1 - δ) * (1 / z) * s := (mul_pos (mul_pos h1' (one_div_pos.2 hz0)) hs).le
      have hp1 := B.p1_lt_one.le
      have g1 : B.p1 * ((1 - δ) * (1 / z) * s) ≤ (1 - δ) * (1 / z) * s := by
        have := mul_le_mul_of_nonneg_right hp1 w0; linarith
      have g2 : (1 - B.p1) * ((1 - δ) * (1 / z) * s) ≤ (1 - δ) * (1 / z) * s := by
        have := mul_nonneg hpr.le w0; linarith
      have g3 := mul_le_mul_of_nonneg_left hκ1 ps.le
      have g4 := mul_le_mul_of_nonneg_left hκ1 qs.le
      have hspec := fading_spec (hc := hc) (h0 := h0) (h1 := h1) (U := U) hρ0 hρ1 hC0
        (hJ.trans interior_subset)
        (by
          rw [hz']
          have e : (1 - δ * ρ) * (-(B.p1 * (B.psi / B.dp)) / z) =
              -(B.p1 * s * ((1 - δ * ρ) * (1 / z))) := by rw [← hsdef]; ring
          rw [e]; linarith)
        (by
          rw [hz']
          have e : (1 - δ * ρ) * ((1 - B.p1) * (B.psi / B.dp) / z) =
              (1 - B.p1) * s * ((1 - δ * ρ) * (1 / z)) := by rw [← hsdef]; ring
          rw [e]; linarith)
        hC (isCompact_Icc.exists_bound_of_continuousOn hcont)
      refine ⟨_, hspec.1, ?_⟩
      rw [hprof _ hspec.1]
      have hcost := hspec.2
      -- the variance term
      have hκ2 : 1 - δ * ρ ≤ 2 * z := by
        rw [hκz]
        have := mul_le_mul_of_nonneg_left hρ1.le h1'.le; linarith
      have hκ0 : 0 ≤ 1 - δ * ρ := by
        rw [hκz]; exact add_nonneg hz0.le (mul_nonneg h1'.le hρ0)
      have hden : z ≤ 1 - δ * ρ ^ 2 := by
        have k1 : δ * ρ ^ 2 ≤ 1 * (ρ * 1) := by
          have : ρ ^ 2 ≤ ρ * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left hρ1.le hρ0
          exact mul_le_mul h1.le this (sq_nonneg _) (by norm_num)
        linarith
      have hvar : 2 * C * (1 - δ * ρ) ^ 2 / (1 - δ * ρ ^ 2) * σ ≤ ε / 4 := by
        have k1 : 2 * C * (1 - δ * ρ) ^ 2 / (1 - δ * ρ ^ 2) ≤ 8 * C * z := by
          rw [div_le_iff₀ (hz0.trans_le hden)]
          have k2 : (1 - δ * ρ) ^ 2 ≤ (2 * z) ^ 2 := pow_le_pow_left₀ hκ0 hκ2 2
          have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 2 * C)
          have k4 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 8 * C * z)
          linarith
        have := mul_le_mul_of_nonneg_right k1 hσ0
        linarith
      have hsq : 2 * C * ((1 - δ) * U) ^ 2 ≤ (1 - δ) * (2 * C * K ^ 2) := by
        have k1 : U ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hU 2
        have k2 : (1 - δ) ^ 2 ≤ 1 - δ := by
          rw [sq]; have := mul_nonneg h1'.le h0.le; linarith
        have k3 : (1 - δ) ^ 2 * U ^ 2 ≤ (1 - δ) * K ^ 2 :=
          mul_le_mul k2 k1 (sq_nonneg _) h1'.le
        have := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ 2 * C)
        rw [mul_pow]; linarith
      linarith
  refine ⟨d, hd0, fun δ h0 h1 hδ U hU => ?_⟩
  obtain ⟨k1, v0, k2, k3⟩ := key δ h0 h1 hδ U hU
  refine ⟨k1, ⟨v0, k2, k3⟩, fun v hv => ?_⟩
  have k4 := k1 v hv.1
  have k5 := mul_le_mul_of_nonneg_left (hv.2 v0 k2) (sub_pos.2 h1).le
  have k5' : (1 - δ) * (longRun B h L hc δ h0 h1).profit S v0 always ≤
    (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always := k5
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 8.5 for the agent of Chapter 4**: `h = u⁻¹` on the levels that `u` can take. It
includes the quadratic utility on its true range `u ≥ -1/r`, where the contract (8.69)-(8.72) is not
available. -/
theorem proposition_8_5_utility (B : Binary) (U : Utility) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hi : (B.binding 0).InSet (interior U.levels)) (S : Pair) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hK : 0 ≤ K) : ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ x, |x| ≤ K →
      (∀ v, (LongRun.ofUtility B U δ h0 h1).Feasible x v always →
        (1 - δ) * (LongRun.ofUtility B U δ h0 h1).profit S v always ≤
          S.mean B.p1 - U.h B.psi + ε) ∧
      (∃ v, (LongRun.ofUtility B U δ h0 h1).Feasible x v always ∧
        S.mean B.p1 - U.h B.psi - ε ≤
          (1 - δ) * (LongRun.ofUtility B U δ h0 h1).profit S v always) ∧
      ∀ v, (LongRun.ofUtility B U δ h0 h1).IsOptimal S x v →
        |(1 - δ) * (LongRun.ofUtility B U δ h0 h1).profit S v always -
          (S.mean B.p1 - U.h B.psi)| ≤ ε := by
  have hψ : B.psi ∈ interior U.levels := by
    have a1 := mul_pos B.p1_pos B.spread_pos
    have a2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
    refine U.levels_convex.interior.ordConnected.out hi.2 hi.1 ⟨?_, ?_⟩ <;>
      simp only [Binary.binding] <;> linarith
  exact proposition_8_5 B U.h_convex (U.hasDerivAt_h hdu hψ) (Utility.inv_marginal_pos hdu hψ).le hi
    S hε hK

/-! ### The quadratic model -/

/-- **(8.74), corrected** (Laffont-Martimort, p. 316): the per-period value function of the
quadratic model is `W* - (1 - δ) r π₁(1 - π₁)ψ² / (2Δπ²) - (1 - δ)(1 + rψ) U - r (1 - δ)² U² / 2`.
-/
theorem equation_8_74 {r : ℝ} {hr : 0 < r} (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U)) (S : Pair)
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) :
    (1 - δ) * (quadRun B r δ hr h0 h1).profit S v always =
      (S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2) -
        (1 - δ) * (r * (B.p1 * (1 - B.p1)) * B.psi ^ 2 / (2 * B.dp ^ 2)) -
        (1 - δ) * (1 + r * B.psi) * U - r * (1 - δ) ^ 2 / 2 * U ^ 2 := by
  obtain ⟨-, h2, h3⟩ := equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S
  rw [(h2 v).1 hv, h3]
  have := (sub_pos.2 h1).ne'
  field_simp

/-- **Proposition 8.5 for the quadratic model of the book**, uniformly over bounded promises. -/
theorem proposition_8_5_quadratic (B : Binary) {r : ℝ} (hr : 0 < r) (S : Pair) {ε : ℝ} (hε : 0 < ε)
    {K : ℝ} (hK : 0 ≤ K) : ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ →
      ∀ U, |U| ≤ K → ∀ v, (quadRun B r δ hr h0 h1).IsOptimal S U v →
        |(1 - δ) * (quadRun B r δ hr h0 h1).profit S v always -
          (S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2)| ≤ ε := by
  have hm : HasDerivAt (fun u : ℝ => u + r * u ^ 2 / 2) (1 + r * B.psi) B.psi := by
    have := (hasDerivAt_id' B.psi).add (((hasDerivAt_pow 2 B.psi).const_mul r).div_const 2)
    refine this.congr_deriv ?_
    norm_num; ring
  obtain ⟨d, h1, h2⟩ := proposition_8_5 B (quad_convex hr) hm
    (add_pos one_pos (mul_pos hr B.psi_pos)).le (by simp [Pair.InSet]) S hε hK
  refine ⟨d, h1, fun δ h0 h1 hδ U hU v hv => ?_⟩
  have := (h2 δ h0 h1 hδ U hU).2.2 v hv
  have e : S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2 =
      S.mean B.p1 - (B.psi + r * B.psi ^ 2 / 2) := by ring
  rw [e]; exact this

/-- **"Converges uniformly" is false over all promises** (Laffont-Martimort, p. 316). For every
discount factor the per-period value function is arbitrarily far from the first best at some
positive promises: the convergence is uniform only over bounded sets. -/
theorem claim_8_uniform_printed_false {r : ℝ} {hr : 0 < r} (h0 : 0 < δ) (h1 : δ < 1) (S : Pair)
    (A : ℝ) : ∃ U, 0 < U ∧ ∀ v, (quadRun B r δ hr h0 h1).IsOptimal S U v →
      A < |(1 - δ) * (quadRun B r δ hr h0 h1).profit S v always -
        (S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2)| := by
  have h1' := sub_pos.2 h1
  refine ⟨(|A| + 1) / (1 - δ), div_pos (by positivity) h1', fun v hv => ?_⟩
  set U := (|A| + 1) / (1 - δ) with hUdef
  have e : (1 - δ) * U = |A| + 1 := by rw [hUdef]; field_simp
  have hA := le_abs_self A
  have hA0 := abs_nonneg A
  have hrψ := mul_pos hr B.psi_pos
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U) := by
    rw [e]
    have := mul_pos hr (by linarith [B.psi_pos] : 0 < B.psi + (|A| + 1))
    linarith
  rw [equation_8_74 (hr := hr) (h0 := h0) (h1 := h1) hU S hv]
  have k1 : 0 ≤ (1 - δ) * (r * (B.p1 * (1 - B.p1)) * B.psi ^ 2 / (2 * B.dp ^ 2)) :=
    mul_nonneg h1'.le (div_nonneg (mul_nonneg (mul_nonneg hr.le
      (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le) (sq_nonneg _)) (by positivity))
  have k2 : 0 ≤ r * (1 - δ) ^ 2 / 2 * U ^ 2 := by positivity
  have k3 : (1 - δ) * (1 + r * B.psi) * U = (|A| + 1) * (1 + r * B.psi) := by
    rw [mul_right_comm, e]
  have k4 := mul_pos (by linarith : 0 < |A| + 1) hrψ
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith

/-- **p. 317** (Laffont-Martimort): "the risk borne by the agent in each period is made arbitrarily
close to zero", `ū(U) - u̲(U) = (1 - δ) ψ / Δπ → 0`. -/
theorem claim_8_vanishing_risk (U : ℝ) :
    (∀ δ, (optimalLevels B δ U).hi - (optimalLevels B δ U).lo = (1 - δ) * (B.psi / B.dp)) ∧
      Filter.Tendsto (fun δ => (optimalLevels B δ U).hi - (optimalLevels B δ U).lo)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have e : ∀ δ, (optimalLevels B δ U).hi - (optimalLevels B δ U).lo = (1 - δ) * (B.psi / B.dp) :=
    fun δ => by simp only [optimalLevels]; ring
  refine ⟨e, ?_⟩
  simp only [e]
  have : Continuous fun δ : ℝ => (1 - δ) * (B.psi / B.dp) := by fun_prop
  have h2 := this.tendsto 1
  rw [sub_self, zero_mul] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- **The printed contract leaves the range of the utility function** (Laffont-Martimort, pp.
315-318). The book uses `h(u) = u + r u² / 2` "for all `u` where `h` is increasing", that is `u ≥
-1/r`, and lets the promise be any real number. After enough low outputs the levels (8.71)-(8.72)
fall below `-1/r`, whatever the initial promise. -/
theorem claim_8_range_printed_false {r : ℝ} (h1 : δ < 1) (U : ℝ) :
    ∃ k, (optimalContract B δ U k).lo < -(1 / r) := by
  have h1' := sub_pos.2 h1
  have ps := mul_pos (mul_pos h1' B.p1_pos) B.spread_pos
  have hw : ∀ n : ℕ, ∀ U, walk B U (List.replicate n false) = U - n * (B.p1 * (B.psi / B.dp)) := by
    intro n
    induction n with
    | zero => intro U; simp [walk]
    | succ n ih =>
      intro U
      change walk B (U + shock B false) (List.replicate n false) = _
      rw [ih]; simp only [shock, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.psi + U * (1 - δ) + 1 / r) /
    ((1 - δ) * B.p1 * (B.psi / B.dp)))
  rw [div_lt_iff₀ ps] at hn
  refine ⟨List.replicate n false, ?_⟩
  simp only [optimalContract, optimalLevels, hw]
  linarith

end Incentives.FullCommitment
