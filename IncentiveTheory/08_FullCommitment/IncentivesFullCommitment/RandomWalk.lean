/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.QuadraticLongRun
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists

/-!
# The distribution of promised utilities

Laffont and Martimort, (8.66)-(8.68), Figure 8.4 and (8.75)-(8.76) (pp. 315-319), for the optimal
contract of the quadratic model.

* `equation_8_66_8_68`: the martingale properties of the marginal value, of the promise and of the
  marginal cost of utility.
* `claim_8_expected_promise`, `claim_8_state_count`, `figure_8_4`: the expected promise is constant,
  and a promise depends only on the number of high outputs.
* `claim_8_binomial`: the probability of `n` high outputs, with the printed exponents refuted.
* `equation_8_75_8_76`: the transfers.
* `OutputProcess`, `claim_8_clt`: the central limit theorem for the promises.
* `claim_8_transfers_printed_false`: the transfers have no limit distribution.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints MeasureTheory ProbabilityTheory

variable {B : Binary} {r δ : ℝ} {hr : 0 < r} {h0 : 0 < δ} {h1 : δ < 1} {S : Pair} {U : ℝ}
  {v : Contract}

theorem shock_mean : B.p1 * shock B true + (1 - B.p1) * shock B false = 0 := by
  simp only [shock, Bool.false_eq_true, ↓reduceIte]; ring

/-- The marginal value `V'(U) = -(β + γ U)` of a promise in the quadratic model. -/
noncomputable def marginalValue (B : Binary) (r δ U : ℝ) : ℝ :=
  -(1 + r * B.psi + r * (1 - δ) * U)

/-- `marginalValue` is the derivative of the value function (8.73). -/
theorem marginalValue_hasDerivAt (U : ℝ) :
    HasDerivAt (fun U => -quadCost B r δ U) (marginalValue B r δ U) U := by
  have h2 := (((hasDerivAt_id' U).const_mul (1 + r * B.psi)).add
    ((hasDerivAt_pow 2 U).const_mul (r * (1 - δ) / 2))).const_add
      ((B.psi + r * B.psi ^ 2 / 2) / (1 - δ) + r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2)
  have e : (fun U => -quadCost B r δ U) = fun U => -((B.psi + r * B.psi ^ 2 / 2) / (1 - δ) +
      r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2 +
        ((1 + r * B.psi) * U + r * (1 - δ) / 2 * U ^ 2)) := by
    funext U; unfold quadCost; ring
  rw [e]
  refine h2.neg.congr_deriv ?_
  unfold marginalValue; norm_num; ring

/-- **(8.66)-(8.68)** (Laffont-Martimort, p. 315). Along the optimal contract, after every history:
`V'(U) = E[V'(Ũ)]`, `U = E[Ũ]`, `r (ū - u̲) = γ (Ū - U̲)`, and the marginal cost of the current
utility is minus the marginal value of the promise made with it, which are (8.59)-(8.60) with
(8.62)-(8.63). The current spread is `(1 - δ) ψ / Δπ` (p. 317), and the contract has memory. -/
theorem equation_8_66_8_68 (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (k : List Bool) :
    let P := (quadRun B r δ hr h0 h1).promised v
    marginalValue B r δ (P k) = B.p1 * marginalValue B r δ (P (k ++ [true])) +
        (1 - B.p1) * marginalValue B r δ (P (k ++ [false])) ∧
      P k = B.p1 * P (k ++ [true]) + (1 - B.p1) * P (k ++ [false]) ∧
      r * ((v k).hi - (v k).lo) = r * (1 - δ) * (P (k ++ [true]) - P (k ++ [false])) ∧
      (1 + r * (v k).hi = -marginalValue B r δ (P (k ++ [true])) ∧
        1 + r * (v k).lo = -marginalValue B r δ (P (k ++ [false]))) ∧
      (v k).hi - (v k).lo = (1 - δ) * (B.psi / B.dp) ∧
      (v k).lo < (v k).hi ∧ P (k ++ [false]) < P (k ++ [true]) := by
  intro P
  obtain ⟨e1, e2, -⟩ := claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv k
  have s := B.spread_pos
  have h1' := sub_pos.2 h1
  have k1 := mul_pos h1' s
  simp only [P, e2, e1, optimalLevels, shock, marginalValue, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by ring, by ring, by ring, ⟨by ring, by ring⟩, by ring, by linarith, by linarith⟩

/-- **p. 317** (Laffont-Martimort): the expected promise at every date, over all histories, is the
initial promise; with the reservation utility `U = 0` it is always zero. -/
theorem claim_8_expected_promise (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (i : ℕ) :
    expect i (fun _ => B.p1) ((quadRun B r δ hr h0 h1).promised v) = U := by
  induction i with
  | zero => exact (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv []).2.2
  | succ i ih =>
    rw [expect_succ_last]
    refine Eq.trans ?_ ih
    congr 1
    funext k
    exact (equation_8_66_8_68 (hr := hr) (h0 := h0) (h1 := h1) hU hv k).2.1.symm

theorem walk_count (U : ℝ) (k : List Bool) : walk B U k = U +
    k.count true * ((1 - B.p1) * B.psi / B.dp) +
      (k.length - k.count true) * (-(B.p1 * B.psi / B.dp)) := by
  induction k generalizing U with
  | nil => simp [walk]
  | cons b k ih =>
    change walk B (U + shock B b) k = _
    rw [ih]
    cases b <;> simp [shock] <;> ring

/-- **`U(hᵢ) = Uᵢ(n)`** (Laffont-Martimort, p. 318): the promise after a history of `i` outputs with
`n` high ones is `U + n (1 - π₁)ψ/Δπ - (i - n) π₁ψ/Δπ`. -/
theorem claim_8_state_count (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (k : List Bool) :
    (quadRun B r δ hr h0 h1).promised v k = U + k.count true * ((1 - B.p1) * B.psi / B.dp) +
      (k.length - k.count true) * (-(B.p1 * B.psi / B.dp)) := by
  rw [← walk_count]
  induction k using List.reverseRecOn with
  | nil => exact (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv []).2.2
  | append_singleton k b ih =>
    rw [(claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv k).2.1, ih, walk_snoc]

/-- **Figure 8.4** (Laffont-Martimort, p. 318): the promises up to period 3 from `U = 0`. The book's
histories list the latest output first; the promise does not depend on the order. -/
theorem figure_8_4 (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) :
    let P := (quadRun B r δ hr h0 h1).promised v
    P [] = 0 ∧ P [true] = (1 - B.p1) * B.psi / B.dp ∧ P [false] = -(B.p1 * B.psi / B.dp) ∧
      P [true, true] = 2 * (1 - B.p1) * B.psi / B.dp ∧
      P [true, false] = (1 - 2 * B.p1) * B.psi / B.dp ∧ P [false, true] = P [true, false] ∧
      P [false, false] = -2 * B.p1 * B.psi / B.dp := by
  intro P
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have key := fun k => claim_8_state_count (hr := hr) (h0 := h0) (h1 := h1) hU hv k
  simp only [P, key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- **The binomial distribution** (Laffont-Martimort, p. 318), corrected: the probability of `n`
high outputs in `i` periods is `C(i, n) π₁ⁿ (1 - π₁)^(i - n)`. -/
theorem claim_8_binomial (p : ℝ) (i n : ℕ) :
    expect i (fun _ => p) (fun k => if k.count true = n then 1 else 0) =
      (i.choose n : ℝ) * p ^ n * (1 - p) ^ (i - n) := by
  induction i generalizing n with
  | zero =>
    cases n <;> simp [expect]
  | succ i ih =>
    have e1 : after true (fun k : List Bool => if k.count true = n then (1 : ℝ) else 0) =
        fun k => if k.count true + 1 = n then 1 else 0 := by funext k; simp [after]
    have e2 : after false (fun k : List Bool => if k.count true = n then (1 : ℝ) else 0) =
        fun k => if k.count true = n then 1 else 0 := by funext k; simp [after]
    have e3 : ∀ b, after b (fun _ : List Bool => p) = fun _ => p := fun _ => rfl
    rw [expect, e1, e2, e3, e3, ih]
    cases n with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, expect_const,
        Nat.choose_zero_right, pow_zero, Nat.sub_zero]
      push_cast; ring
    | succ n =>
      simp only [Nat.add_right_cancel_iff, ih, Nat.choose_succ_succ, Nat.add_sub_add_right]
      rcases lt_or_ge i (n + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; push_cast; ring
      · have e4 : i - n = (i - (n + 1)) + 1 := by omega
        rw [e4]; push_cast; ring

/-- **The printed probability is wrong** (Laffont-Martimort, p. 318): `C(i, n) π₁^i (1 - π₁)^(n -
i)` is not the probability of `n` high outputs in `i` periods. -/
theorem claim_8_binomial_printed_false : ∃ (p : ℝ) (i n : ℕ), 0 < p ∧ p < 1 ∧ n ≤ i ∧
    expect i (fun _ => p) (fun k => if k.count true = n then 1 else 0) ≠
      (i.choose n : ℝ) * p ^ i * (1 - p) ^ ((n : ℤ) - i) := by
  refine ⟨1 / 2, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [claim_8_binomial]
  norm_num [Nat.choose]

/-- **(8.75)-(8.76)** (Laffont-Martimort, p. 318): after a history of `i` outputs with `n` high
ones, starting from `U = 0`, the transfers of the optimal contract are
`h(ψ + (1 - δ)((1 - π₁)ψ/Δπ + Uᵢ(n)))` and `h(ψ + (1 - δ)(-π₁ψ/Δπ + Uᵢ(n)))`. -/
theorem equation_8_75_8_76 (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) (k : List Bool) :
    let h := (quadRun B r δ hr h0 h1).h
    let Ui := k.count true * ((1 - B.p1) * B.psi / B.dp) +
      (k.length - k.count true) * (-(B.p1 * B.psi / B.dp))
    h (v k).hi = h (B.psi + (1 - δ) * ((1 - B.p1) * B.psi / B.dp + Ui)) ∧
      h (v k).lo = h (B.psi + (1 - δ) * (-(B.p1 * B.psi / B.dp) + Ui)) := by
  intro h Ui
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have e := (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv k).1
  rw [claim_8_state_count (hr := hr) (h0 := h0) (h1 := h1) hU hv k] at e
  constructor
  · congr 1; rw [e]; simp only [optimalLevels, Ui]; ring
  · congr 1; rw [e]; simp only [optimalLevels, Ui]; ring

/-! ### The central limit theorem -/

/-- The outputs of successive periods under high effort on a probability space: independent, each
high with probability `p`. -/
structure OutputProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) where
  /-- The output of each period. -/
  q : ℕ → Ω → Bool
  measurable : ∀ i, Measurable (q i)
  indep : iIndepFun q P
  high : ∀ i, P.real (q i ⁻¹' {true}) = p

/-- Such a process exists for every probability `p`. -/
theorem outputProcess_exists {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      Nonempty (OutputProcess P p) := by
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]; simp
  obtain ⟨Ω, m, P, X, hX, hXμ, hi, hP⟩ := exists_iid ℕ μ
  refine ⟨Ω, m, P, hP, ⟨⟨X, hX, hi, fun i => ?_⟩⟩⟩
  rw [measureReal_def, ← Measure.map_apply (hX i) (measurableSet_singleton _), (hXμ i).map_eq]
  simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    MeasurableSpace.measurableSet_top, Measure.dirac_apply', Set.indicator, Set.mem_singleton_iff,
    smul_eq_mul, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal hp0

namespace OutputProcess

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}

/-- The history of the first `i` outputs. -/
def hist (Q : OutputProcess P p) (i : ℕ) (ω : Ω) : List Bool :=
  (List.range i).map fun j => Q.q j ω

theorem hist_succ (Q : OutputProcess P p) (i : ℕ) (ω : Ω) :
    Q.hist (i + 1) ω = Q.hist i ω ++ [Q.q i ω] := by simp [hist, List.range_succ]

/-- A function of the first `i` outputs is a measurable function of the vector of these outputs. -/
theorem hist_factor (Q : OutputProcess P p) (i : ℕ) (f : List Bool → ℝ) :
    ∃ g : (Finset.range i → Bool) → ℝ, Measurable g ∧
      (fun ω => f (Q.hist i ω)) = g ∘ fun ω (j : Finset.range i) => Q.q j ω := by
  refine ⟨fun x => f ((List.range i).map fun j =>
    if h : j ∈ Finset.range i then x ⟨j, h⟩ else false), measurable_of_countable _, ?_⟩
  funext ω
  simp only [Function.comp, hist]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have : j ∈ Finset.range i := Finset.mem_range.2 (List.mem_range.1 hj)
  simp [this]

theorem integrable_hist [IsProbabilityMeasure P] (Q : OutputProcess P p) (i : ℕ)
    (f : List Bool → ℝ) : Integrable (fun ω => f (Q.hist i ω)) P := by
  obtain ⟨g, hg, e⟩ := Q.hist_factor i f
  have hm : Measurable fun ω (j : Finset.range i) => Q.q j ω :=
    Measurable.of_eval fun j => Q.measurable j
  rw [e]
  obtain ⟨C, hC⟩ := (Set.finite_range fun x => ‖g x‖).bddAbove
  exact Integrable.of_bound (hg.comp hm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC ⟨_, rfl⟩)

/-- The expectations over histories of the model are the integrals over this probability space. -/
theorem integral_hist [IsProbabilityMeasure P] (Q : OutputProcess P p) (i : ℕ)
    (f : List Bool → ℝ) : ∫ ω, f (Q.hist i ω) ∂P = expect i (fun _ => p) f := by
  induction i generalizing f with
  | zero => simp [hist, expect]
  | succ i ih =>
    have hm : ∀ b : Bool, Measurable fun x : Bool => if x = b then (1 : ℝ) else 0 := fun b =>
      measurable_of_countable _
    -- the last output is independent of the earlier ones
    have hind : ∀ (b : Bool) (f : List Bool → ℝ),
        ∫ ω, f (Q.hist i ω) * (if Q.q i ω = b then 1 else 0) ∂P =
          (∫ ω, f (Q.hist i ω) ∂P) * ∫ ω, (if Q.q i ω = b then (1 : ℝ) else 0) ∂P := by
      intro b f
      obtain ⟨g, hg, e⟩ := Q.hist_factor i f
      have h1 := Q.indep.indepFun_finset (Finset.range i) {i} (by simp) Q.measurable
      have h2 := h1.comp (φ := g)
        (ψ := fun x : ({i} : Finset ℕ) → Bool => if x ⟨i, by simp⟩ = b then (1 : ℝ) else 0) hg
        (measurable_of_countable _)
      rw [← e] at h2
      exact h2.integral_fun_mul_eq_mul_integral
        (Q.integrable_hist i f).aestronglyMeasurable
        ((hm b).comp (Q.measurable i)).aestronglyMeasurable
    have ht : ∫ ω, (if Q.q i ω = true then (1 : ℝ) else 0) ∂P = p := by
      have h := integral_indicator_one (μ := P) ((Q.measurable i) (measurableSet_singleton true))
      rw [Q.high i] at h
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) h
      simp [Set.indicator]
    have hf : ∫ ω, (if Q.q i ω = false then (1 : ℝ) else 0) ∂P = 1 - p := by
      have e : (fun ω => if Q.q i ω = false then (1 : ℝ) else 0) =
          fun ω => 1 - if Q.q i ω = true then (1 : ℝ) else 0 := by
        funext ω; cases Q.q i ω <;> simp
      rw [e, integral_sub (integrable_const _), ht]
      · simp
      · exact Integrable.of_bound ((hm true).comp (Q.measurable i)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by cases Q.q i ω <;> simp)
    have e : (fun ω => f (Q.hist (i + 1) ω)) = fun ω =>
        f (Q.hist i ω ++ [true]) * (if Q.q i ω = true then 1 else 0) +
          f (Q.hist i ω ++ [false]) * (if Q.q i ω = false then 1 else 0) := by
      funext ω; rw [hist_succ]; cases Q.q i ω <;> simp
    have hi : ∀ b : Bool, Integrable (fun ω =>
        f (Q.hist i ω ++ [b]) * (if Q.q i ω = b then 1 else 0)) P := fun b =>
      (Q.integrable_hist i fun k => f (k ++ [b])).mul_of_top_left
        (memLp_top_of_bound ((hm b).comp (Q.measurable i)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by split_ifs <;> simp))
    rw [e, integral_add (hi true) (hi false), hind true fun k => f (k ++ [true]),
      hind false fun k => f (k ++ [false]), ht, hf,
      ih fun k => f (k ++ [true]), ih fun k => f (k ++ [false]), expect_succ_last, expect_add]
    have c1 := expect_const_mul i (fun _ => p) (fun k => f (k ++ [true])) p
    have c2 := expect_const_mul i (fun _ => p) (fun k => f (k ++ [false])) (1 - p)
    rw [c1, c2]; ring

theorem walk_hist (Q : OutputProcess P p) (U : ℝ) (i : ℕ) (ω : Ω) :
    walk B U (Q.hist i ω) = U + ∑ j ∈ Finset.range i, shock B (Q.q j ω) := by
  induction i with
  | zero => simp [hist, walk]
  | succ i ih => rw [hist_succ, walk_snoc, ih, Finset.sum_range_succ]; ring

end OutputProcess

/-- The standard deviation `(ψ / Δπ) √(π₁(1 - π₁))` of the change of the promise in one period. -/
noncomputable def shockSd (B : Binary) : ℝ := B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1))

theorem shockSd_pos : 0 < shockSd B :=
  mul_pos B.spread_pos (Real.sqrt_pos.2 (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)))

/-- **The central limit theorem for promises** (Laffont-Martimort, p. 319). Along the optimal
contract from `U = 0`, the promise `Ũᵢ` divided by `(ψ / Δπ) √(π₁(1 - π₁) i)` converges in law to
the standard normal distribution. -/
theorem claim_8_clt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : OutputProcess P B.p1) (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) :
    TendstoInDistribution
      (fun (i : ℕ) ω => (quadRun B r δ hr h0 h1).promised v (Q.hist i ω) /
        (B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1) * i)))
      Filter.atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have hsd := shockSd_pos (B := B)
  let X : ℕ → Ω → ℝ := fun i ω => shock B (Q.q i ω) / shockSd B
  let g : Bool → ℝ := fun b => shock B b / shockSd B
  have hg : Measurable g := measurable_of_countable _
  have hmap : ∀ i, P.map (Q.q i) = P.map (Q.q 0) := by
    intro i
    have hr1 : ∀ j, P (Q.q j ⁻¹' {true}) = ENNReal.ofReal B.p1 := fun j => by
      have h := Q.high j
      rw [measureReal_def] at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Q.q j ⁻¹' {true})), h]
    have hr2 : ∀ j, P (Q.q j ⁻¹' {false}) = 1 - ENNReal.ofReal B.p1 := fun j => by
      have : Q.q j ⁻¹' {false} = (Q.q j ⁻¹' {true})ᶜ := by ext ω; simp
      rw [this, prob_compl_eq_one_sub ((Q.measurable j) (measurableSet_singleton _)), hr1]
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (Q.measurable i) (measurableSet_singleton _),
      Measure.map_apply (Q.measurable 0) (measurableSet_singleton _)]
    cases b
    · rw [hr2, hr2]
    · rw [hr1, hr1]
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    IdentDistrib.comp ⟨(Q.measurable i).aemeasurable, (Q.measurable 0).aemeasurable, hmap i⟩ hg
  have hind : iIndepFun X P := Q.indep.comp (fun _ => g) fun _ => hg
  -- mean and variance of one shock
  have hint : ∀ f : Bool → ℝ, ∫ ω, f (Q.q 0 ω) ∂P = B.p1 * f true + (1 - B.p1) * f false := by
    intro f
    have := Q.integral_hist 1 fun k => f (k.headD true)
    simpa [OutputProcess.hist, expect, after] using this
  have hm0 : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hint g]
    have := shock_mean (B := B)
    simp only [g]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, this, zero_div]
  have hm1 : ∫ ω, (X 0 ^ 2) ω ∂P = 1 := by
    have e : (fun ω => (X 0 ^ 2) ω) = fun ω => (fun b => g b ^ 2) (Q.q 0 ω) := rfl
    rw [e, hint fun b => g b ^ 2]
    have hs : shockSd B ^ 2 = (B.psi / B.dp) ^ 2 * (B.p1 * (1 - B.p1)) := by
      unfold shockSd
      rw [mul_pow, Real.sq_sqrt (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le]
    simp only [g, div_pow]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq (pow_pos hsd 2).ne', hs]
    simp only [shock, Bool.false_eq_true, ↓reduceIte]; ring
  have h := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (P' := gaussianReal 0 1) (X := X)
    (Y := (id : ℝ → ℝ)) ⟨aemeasurable_id, Measure.map_id⟩ hm0 hm1 hind hid
  have e : (fun (i : ℕ) ω => (quadRun B r δ hr h0 h1).promised v (Q.hist i ω) /
      (B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1) * i))) =
      fun (i : ℕ) ω => (Real.sqrt i)⁻¹ * ∑ k ∈ Finset.range i, X k ω := by
    funext i ω
    rw [claim_8_state_count (hr := hr) (h0 := h0) (h1 := h1) hU hv, ← walk_count, Q.walk_hist,
      zero_add, Real.sqrt_mul (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le, ← mul_assoc,
      ← Finset.sum_div]
    change _ / (shockSd B * Real.sqrt i) = _
    rw [div_mul_eq_div_div]; ring
  rw [e]
  exact h

/-- **The transfers have no limit distribution** (Laffont-Martimort, p. 319: the convergence "allows
also to obtain the convergence of the random transfers `t̄ᵢ` and `t̲ᵢ` towards two limit
distributions"). The spread of the promises grows without bound, and with it that of the transfers:
whatever the current output `b`, the transfer of period `i` converges in law to no random
variable. -/
theorem claim_8_transfers_printed_false {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : OutputProcess P B.p1)
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) (b : Bool) :
    ¬ ∃ (T : ℝ → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), TendstoInDistribution
      (fun (i : ℕ) ω => (quadRun B r δ hr h0 h1).h ((v (Q.hist i ω)).toFun b))
      Filter.atTop T (fun _ => P) μ := by
  rintro ⟨T, μ, hμ, hT⟩
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have h1' := sub_pos.2 h1
  have hsd := shockSd_pos (B := B)
  -- the numbers `1 / √i` converge to zero in probability
  have hc : Filter.Tendsto (fun i : ℕ => (Real.sqrt i)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc' : ∀ a : ℝ, TendstoInMeasure P (fun (i : ℕ) (_ : Ω) => a * (Real.sqrt i)⁻¹) Filter.atTop
      fun _ => (0 : ℝ) := by
    intro a
    refine tendstoInMeasure_of_tendsto_ae (fun i => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => ?_)
    simpa using hc.const_mul a
  -- `√(1 + 2 r t) = |1 + r u|`
  set a := 1 + r * B.psi + r * (1 - δ) * shock B b
  have hval : ∀ (i : ℕ) ω, Real.sqrt |1 + 2 * r * (quadRun B r δ hr h0 h1).h
      ((v (Q.hist i ω)).toFun b)| = |a + r * (1 - δ) *
        (quadRun B r δ hr h0 h1).promised v (Q.hist i ω)| := by
    intro i ω
    have e := (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv (Q.hist i ω)).1
    set W := (quadRun B r δ hr h0 h1).promised v (Q.hist i ω)
    have e1 : (v (Q.hist i ω)).toFun b = B.psi + W * (1 - δ) + (1 - δ) * shock B b := by
      rw [e]
      cases b <;> simp only [optimalLevels, Pair.toFun, shock, Bool.false_eq_true, ↓reduceIte] <;>
        ring
    have e2 : 1 + 2 * r * (quadRun B r δ hr h0 h1).h ((v (Q.hist i ω)).toFun b) =
        (a + r * (1 - δ) * W) ^ 2 := by
      change 1 + 2 * r * ((v (Q.hist i ω)).toFun b + r * (v (Q.hist i ω)).toFun b ^ 2 / 2) = _
      rw [e1]; simp only [a]; ring
    rw [e2, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- scaled by `1 / √i` this has limit zero if the transfers converge
  have l1 := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.2 * Real.sqrt |1 + 2 * r * x.1|) (by fun_prop) (hc' 1)
    fun i => aemeasurable_const
  -- and the limit law of `|r (1 - δ) N|` by the central limit theorem
  have l2 := (claim_8_clt (hr := hr) (h0 := h0) (h1 := h1) Q hv
    ).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => |x.2 + r * (1 - δ) * shockSd B * x.1|) (by fun_prop) (hc' a)
    fun i => aemeasurable_const
  have e : (fun (i : ℕ) ω => |a * (Real.sqrt i)⁻¹ + r * (1 - δ) * shockSd B *
      ((quadRun B r δ hr h0 h1).promised v (Q.hist i ω) /
        (B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1) * i)))|) =
      fun (i : ℕ) ω => 1 * (Real.sqrt i)⁻¹ * Real.sqrt |1 + 2 * r *
        (quadRun B r δ hr h0 h1).h ((v (Q.hist i ω)).toFun b)| := by
    funext i ω
    rw [hval, Real.sqrt_mul (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le, ← mul_assoc (_ / _)]
    change |a * (Real.sqrt i)⁻¹ + r * (1 - δ) * shockSd B * (_ / (shockSd B * Real.sqrt i))| = _
    rw [one_mul, ← abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (i : ℝ))), ← abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (i : ℝ)))]
    congr 1
    rw [div_mul_eq_div_div]
    field_simp
  rw [e] at l2
  have huniq := tendstoInDistribution_unique _ l1 l2
  -- the first limit is zero, the second is not
  have m1 : μ.map (fun ω => (0 : ℝ) * Real.sqrt |1 + 2 * r * T ω|) {0} = 1 := by
    simp only [zero_mul]
    rw [Measure.map_const]; simp
  have m2 : (gaussianReal 0 1).map (fun ω => |(0 : ℝ) + r * (1 - δ) * shockSd B * id ω|) {0} =
      0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have e3 : (fun ω : ℝ => |(0 : ℝ) + r * (1 - δ) * shockSd B * id ω|) ⁻¹' {0} = {0} := by
      ext x
      have : r * (1 - δ) * shockSd B ≠ 0 := (mul_pos (mul_pos hr h1') hsd).ne'
      simp [hr.ne', h1'.ne', hsd.ne']
    rw [e3]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have := congrArg (fun m : Measure ℝ => m {0}) huniq
  simp only at this
  rw [m1, m2] at this
  exact one_ne_zero this

end Incentives.FullCommitment
