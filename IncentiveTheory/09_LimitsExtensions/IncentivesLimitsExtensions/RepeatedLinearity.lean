/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.RepeatedEffort

/-!
# Linear sharing rules (Proposition 9.7)

Laffont and Martimort, pp. 350-353: the repeated model with two outcomes and a binary effort, for
which the static problem was solved in Section 5.4.2.

* `binaryEffort`, `binaryEffort_static`: the static model of Section 5.4.2 as a `StaticEffort`.
* `proposition_9_7`: the two-period statement; `proposition_9_7_general`: any number of periods;
  both characterise the optimal contracts among all contracts and all effort strategies.
* `equation_9_59`: the sharing rule as a linear function of aggregate output.
* `claim_9_fixed_fee`: its fixed fee is unbounded in the number of periods unless it is zero.
* `claim_9_program`: the program (P) of p. 352.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- The model of Section 5.4.2: outcome `true` is the high output, effort `true` is high effort,
which the principal wants to induce. -/
noncomputable def binaryEffort (r : ℝ) (hr : 0 < r) (B : Binary) : StaticEffort Bool Bool where
  r := r
  p := fun e ω => if ω then B.prob e else 1 - B.prob e
  ψ := B.disutility
  star := true
  r_pos := hr
  p_nonneg := fun e ω => by
    have := B.prob_mem e
    cases ω
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; exact this.1
  p_sum := fun e => by simp
  star_pos := fun ω => by
    cases ω
    · simp only [Bool.false_eq_true, ↓reduceIte, Binary.prob]; linarith [B.p1_lt_one]
    · simp only [↓reduceIte, Binary.prob]; exact B.p1_pos

variable {r : ℝ} (hr : 0 < r) (B : Binary)

/-- Static feasibility is (5.82)-(5.83). -/
theorem binaryEffort_static (w : ℝ) (t : Bool → ℝ) :
    (binaryEffort r hr B).StaticFeasible w t ↔ CaraFeasible r B w ⟨t true, t false⟩ := by
  have e1 : (binaryEffort r hr B).utility t true =
      B.p1 * caraU r (t true - B.psi) + (1 - B.p1) * caraU r (t false - B.psi) := by
    simp [StaticEffort.utility, binaryEffort, Binary.prob, Binary.disutility]
  have e0 : (binaryEffort r hr B).utility t false =
      B.p0 * caraU r (t true) + (1 - B.p0) * caraU r (t false) := by
    simp [StaticEffort.utility, binaryEffort, Binary.prob, Binary.disutility]
  have es : (binaryEffort r hr B).star = true := rfl
  have er : (binaryEffort r hr B).r = r := rfl
  unfold StaticEffort.StaticFeasible CaraFeasible
  rw [es, er, Bool.forall_bool, e0, e1]
  simp

/-- The static optimal transfers `t̄^SB`, `t̲^SB` of (5.89)-(5.90), as a function of the outcome. -/
noncomputable def staticTransfer (r : ℝ) (B : Binary) (ω : Bool) : ℝ :=
  if ω then (caraContract r B 0).hi else (caraContract r B 0).lo

theorem staticTransfer_optimal (hi : CaraInducible r B) :
    (binaryEffort r hr B).StaticFeasible 0 (staticTransfer r B) ∧
      ∀ t, (binaryEffort r hr B).StaticFeasible 0 t →
        (binaryEffort r hr B).mean (staticTransfer r B) ≤ (binaryEffort r hr B).mean t ∧
          ((binaryEffort r hr B).mean t ≤ (binaryEffort r hr B).mean (staticTransfer r B) →
            t = staticTransfer r B) := by
  obtain ⟨h1, -, h2, -, -⟩ := equation_5_89_5_90 hr hi 0
  have em : ∀ t, (binaryEffort r hr B).mean t = (⟨t true, t false⟩ : Pair).mean B.p1 := by
    intro t
    simp [StaticEffort.mean, binaryEffort, Binary.prob, Pair.mean]
  have es : (⟨staticTransfer r B true, staticTransfer r B false⟩ : Pair) = caraContract r B 0 := by
    simp [staticTransfer]
  refine ⟨(binaryEffort_static hr B 0 _).2 (by rw [es]; exact h1), fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := h2 _ ((binaryEffort_static hr B 0 t).1 ht)
  rw [em, em, es]
  refine ⟨h3, fun h5 => ?_⟩
  have h6 := h4 h5
  funext ω
  cases ω
  · exact congrArg Pair.lo h6
  · exact congrArg Pair.hi h6

theorem sum_staticTransfer (h : List Bool) : (h.map (staticTransfer r B)).sum =
    h.count true * (caraContract r B 0).hi +
      (h.length - h.count true) * (caraContract r B 0).lo := by
  induction h with
  | nil => simp
  | cons ω h ih =>
    cases ω
    · simp only [List.map_cons, List.sum_cons, ih, staticTransfer, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, ne_eq, not_false_eq_true, List.count_cons_of_ne]
      push_cast
      ring
    · simp only [List.map_cons, List.sum_cons, ih, staticTransfer, ↓reduceIte,
        List.length_cons, List.count_cons_self]
      push_cast
      ring

/-- **Proposition 9.7 for `T` periods** (Laffont-Martimort, pp. 352-353). Suppose that effort can be
induced in the static model. Among all contracts that depend on the whole history of outputs, and
for which effort in every period is the agent's best strategy, a contract is optimal iff after
every history with `n` successes it pays `n t̄^SB + (T - n) t̲^SB`. So the dates of the successes do
not matter. -/
theorem proposition_9_7_general (hi : CaraInducible r B) (R : Bool → ℝ) (T : ℕ)
    (t : List Bool → ℝ) :
    IsBest ((binaryEffort r hr B).Feasible T 0) ((binaryEffort r hr B).payoff R T) t ↔
      ∀ h : List Bool, h.length = T → t h = h.count true * (caraContract r B 0).hi +
        (T - h.count true) * (caraContract r B 0).lo := by
  obtain ⟨h1, h2⟩ := staticTransfer_optimal hr B hi
  rw [(binaryEffort r hr B).repeated_optimal h1 h2 R T 0 t]
  refine forall_congr' fun h => imp_congr_right fun hT => ?_
  rw [sum_staticTransfer, zero_add, hT]

/-- **Proposition 9.7** (Laffont-Martimort, p. 352): two periods. The optimal transfers are `2
t̄^SB` after two successes, `t̄^SB + t̲^SB` after one success, whichever period it occurs in, and `2
t̲^SB` after two failures; and an optimal contract exists. -/
theorem proposition_9_7 (hi : CaraInducible r B) (R : Bool → ℝ) :
    (∃ t, IsBest ((binaryEffort r hr B).Feasible 2 0) ((binaryEffort r hr B).payoff R 2) t) ∧
      ∀ t, IsBest ((binaryEffort r hr B).Feasible 2 0) ((binaryEffort r hr B).payoff R 2) t ↔
        t [true, true] = 2 * (caraContract r B 0).hi ∧
        t [true, false] = (caraContract r B 0).hi + (caraContract r B 0).lo ∧
        t [false, true] = (caraContract r B 0).hi + (caraContract r B 0).lo ∧
        t [false, false] = 2 * (caraContract r B 0).lo := by
  refine ⟨⟨_, (proposition_9_7_general hr B hi R 2 _).2 fun h _ => rfl⟩, fun t => ?_⟩
  rw [proposition_9_7_general hr B hi R 2 t]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h _ rfl]; norm_num
    · rw [h _ rfl]; norm_num
    · rw [h _ rfl]; norm_num [List.count_cons]
    · rw [h _ rfl]; norm_num [List.count_cons]
  · rintro ⟨h1, h2, h3, h4⟩ h hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    cases a <;> cases b
    · rw [h4]; norm_num [List.count_cons]
    · rw [h3]; norm_num [List.count_cons]
    · rw [h2]; norm_num
    · rw [h1]; norm_num

/-- **(9.59)** (Laffont-Martimort, p. 353). If the output is `q̄` after a success and `q̲ ≠ q̄`
after a failure, the optimal transfer over `T` periods is a linear function of the aggregate output
`X`, with the slope `(t̄^SB - t̲^SB)/(q̄ - q̲)` and the fixed fee `T (t̲^SB - q̲ (t̄^SB - t̲^SB)/(q̄
- q̲))`. -/
theorem equation_9_59 (hi : CaraInducible r B) (R : Bool → ℝ) (T : ℕ) {qH qL : ℝ} (hq : qH ≠ qL)
    {t : List Bool → ℝ}
    (ht : IsBest ((binaryEffort r hr B).Feasible T 0) ((binaryEffort r hr B).payoff R T) t)
    {h : List Bool} (hT : h.length = T) :
    let slope := ((caraContract r B 0).hi - (caraContract r B 0).lo) / (qH - qL)
    t h = T * ((caraContract r B 0).lo - qL * slope) +
      slope * (h.map fun ω => if ω then qH else qL).sum := by
  intro slope
  have hs : slope * (qH - qL) = (caraContract r B 0).hi - (caraContract r B 0).lo :=
    div_mul_cancel₀ _ (sub_ne_zero.2 hq)
  have hX : (h.map fun ω => if ω then qH else qL).sum =
      h.count true * qH + (h.length - h.count true) * qL := by
    clear ht hT
    induction h with
    | nil => simp
    | cons ω h ih =>
      cases ω
      · simp only [List.map_cons, List.sum_cons, ih, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, ne_eq, not_false_eq_true, List.count_cons_of_ne]
        push_cast
        ring
      · simp only [List.map_cons, List.sum_cons, ih, ↓reduceIte, List.length_cons,
          List.count_cons_self]
        push_cast
        ring
  rw [(proposition_9_7_general hr B hi R T t).1 ht h hT, hX, hT]
  linear_combination (-(h.count true : ℝ)) * hs

/-- **The fixed fee** (Laffont-Martimort, p. 353): `T k` is unbounded as the number of periods goes
to infinity, unless `k = 0`. Its sign is the sign of `k`, so it can go to minus infinity. -/
theorem claim_9_fixed_fee (k : ℝ) :
    (0 < k → Filter.Tendsto (fun T : ℕ => (T : ℝ) * k) Filter.atTop Filter.atTop) ∧
      (k < 0 → Filter.Tendsto (fun T : ℕ => (T : ℝ) * k) Filter.atTop Filter.atBot) ∧
      (k = 0 → ∀ T : ℕ, (T : ℝ) * k = 0) :=
  ⟨fun h => tendsto_natCast_atTop_atTop.atTop_mul_const h,
    fun h => tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h, fun h T => by rw [h, mul_zero]⟩

/-- **The program (P)** (Laffont-Martimort, p. 352): the payoff of a contract that is the sum of a
pair of transfers for each period. -/
theorem claim_9_program (S t1 t2 : Pair) :
    (binaryEffort r hr B).payoff (fun ω => if ω then S.hi else S.lo) 2
        (fun h => (if h.head? = some true then t1.hi else t1.lo) +
          if h.getLast? = some true then t2.hi else t2.lo) =
      B.p1 ^ 2 * (2 * S.hi - t1.hi - t2.hi) +
        B.p1 * (1 - B.p1) * (2 * S.hi + 2 * S.lo - t1.hi - t1.lo - t2.hi - t2.lo) +
        (1 - B.p1) ^ 2 * (2 * S.lo - t1.lo - t2.lo) := by
  simp [StaticEffort.payoff, StaticEffort.expect, StaticEffort.always, binaryEffort, Binary.prob]
  ring

/-- The hypothesis of Proposition 9.7 holds in the example `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`, for the
coefficient of risk aversion `r = 1/4`. -/
theorem proposition_9_7_instance : CaraInducible (1 / 4) Binary.instanceA := by
  rw [caraInducible_instance, Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.add_one_le_exp (-(1 / 4) : ℝ)
  rw [Real.exp_neg] at h
  have h1 := Real.exp_pos (1 / 4 : ℝ)
  have h2 : (Real.exp (1 / 4 : ℝ))⁻¹ * Real.exp (1 / 4) = 1 := inv_mul_cancel₀ h1.ne'
  nlinarith

end Incentives.LimitsExtensions
