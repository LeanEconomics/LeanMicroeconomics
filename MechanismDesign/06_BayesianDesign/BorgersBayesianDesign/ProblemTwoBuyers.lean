/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.TwoAgents
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Two buyers with slightly correlated valuations

Börgers, *An Introduction to the Theory of Mechanism Design*, Problem (a) of Section 6.6
(pp. 128-129), a complete solution. The valuation of buyer 1 is 3 or 4, that of buyer 2 is 1 or 2.
The types are the elements of `Fin 2`, and the book's buyers 1 and 2 are the agents `0` and `1`.

* `buyersPrior` (Figure 6.6): the pairs `(3, 1)` and `(4, 2)` have probability `1/4 + ε`, the other
  two `1/4 - ε`, with `0 < ε < 1/4`.
* `problem_6_a_i`: the Crémer-McLean condition, for buyer 1 and also for buyer 2.
* `problem_6_a_ii`: a scheme with expected payment zero after truthful reports, and `4 ε` after
  false ones.
* `problem_6_a_iii`: the good always goes to buyer 1, who pays the valuation in expectation; the
  mechanism is incentive-compatible and individually rational, and its revenue `7/2` is the largest
  of all individually rational mechanisms.
* `problem_6_a_iv`: as `ε → 0` the payments diverge to `-∞` and `+∞`, while the interim expected
  payments do not depend on `ε`.
* `problem_6_a_iv_necessary`: this is so for every mechanism as in (iii), not only for ours.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue)
open Krishna.MechanismDesign (saleAlloc)
open Filter Topology

/-- **Figure 6.6** (Börgers, p. 129): the joint distribution of the valuations. -/
noncomputable def buyersPrior (ε : ℝ) (h : 0 < ε ∧ ε < 1 / 4) :
    SignalLaw fun _ : Fin 2 => Fin 2 where
  p θ := if θ 0 = θ 1 then 1 / 4 + ε else 1 / 4 - ε
  nonneg θ := by
    split_ifs <;> linarith [h.1, h.2]
  total := by
    rw [sum_pair 0]
    simp only [pair_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
    norm_num

/-- The valuations: 3 or 4 for buyer 1, and 1 or 2 for buyer 2. -/
def buyersValue (i x : Fin 2) : ℝ := ![![3, 4], ![1, 2]] i x

/-- A buyer's utility from an allocation. -/
def buyersUtility (i : Fin 2) (a : Fin 2 → ℝ) (x : Fin 2) : ℝ := buyersValue i x * a i

/-- The good always goes to buyer 1. -/
def buyersRule (_ : Fin 2 → Fin 2) : Fin 2 → ℝ := ![1, 0]

/-- The scheme for the revelation of beliefs, for the report `r` and the type `s` of the other
buyer: who reports the same index receives `1/2 - 2ε`, otherwise the payment is `1/2 + 2ε`. -/
noncomputable def buyersSchemeValue (ε : ℝ) (r s : Fin 2) : ℝ :=
  if r = s then -(1 / 2 - 2 * ε) else 1 / 2 + 2 * ε

/-- The scheme as a function of the own report and the other buyer's type. -/
noncomputable def buyersScheme (ε : ℝ) (i r : Fin 2) (o : Others (fun _ : Fin 2 => Fin 2) i) : ℝ :=
  buyersSchemeValue ε r (typeOfOther i o)

/-- The payments of the solution of (iii): buyer 1 pays the valuation plus `1/(4ε)` times the
scheme, buyer 2 pays nothing. -/
noncomputable def buyersPayment (ε : ℝ) (i : Fin 2) (θ : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then buyersValue 0 (θ 0) + 1 / (4 * ε) * buyersSchemeValue ε (θ 0) (θ 1) else 0

variable {ε : ℝ} (h : 0 < ε ∧ ε < 1 / 4)

theorem buyersPrior_pair (i x y : Fin 2) :
    (buyersPrior ε h).p (pair i x y) = if x = y then 1 / 4 + ε else 1 / 4 - ε := by
  change (if pair i x y 0 = pair i x y 1 then 1 / 4 + ε else 1 / 4 - ε) = _
  fin_cases i <;> simp [pair, eq_comm]

theorem buyersPrior_vec (x y : Fin 2) :
    (buyersPrior ε h).p ![x, y] = if x = y then 1 / 4 + ε else 1 / 4 - ε := by
  rw [← pair_zero, buyersPrior_pair]

theorem buyersPrior_marginal (i x : Fin 2) : (buyersPrior ε h).marginal i x = 1 / 2 := by
  rw [marginal_two]
  simp only [buyersPrior_pair, Fin.sum_univ_two]
  fin_cases x <;> norm_num

theorem buyersPrior_marginal_pos (i x : Fin 2) : 0 < (buyersPrior ε h).marginal i x := by
  rw [buyersPrior_marginal]
  norm_num

/-- Interim expectations: the other buyer's type has the same index with probability `1/2 + 2ε`. -/
theorem buyersPrior_mean (i x : Fin 2) (f : Others (fun _ : Fin 2 => Fin 2) i → ℝ) :
    interimMean (buyersPrior ε h) i x f =
      (1 / 2 + 2 * ε) * f (otherType i x) + (1 / 2 - 2 * ε) * f (otherType i (1 - x)) := by
  have h1 := marginal_mul_mean_two (P := buyersPrior ε h) i x f
  rw [buyersPrior_marginal] at h1
  simp only [buyersPrior_pair, Fin.sum_univ_two] at h1
  revert h1
  fin_cases x <;> norm_num <;> intro h1 <;> linarith

/-- **Problem (a)(ii)** (Börgers, p. 128). The scheme has expected payment zero if the buyer reports
the own type, and `4ε > 0` otherwise. It works for both buyers; the problem asks for buyer 1. -/
theorem problem_6_a_ii (i r : Fin 2) :
    interimMean (buyersPrior ε h) i r (buyersScheme ε i r) = 0 ∧
      ∀ x, x ≠ r → interimMean (buyersPrior ε h) i x (buyersScheme ε i r) = 4 * ε := by
  constructor
  · rw [buyersPrior_mean]
    simp only [buyersScheme, typeOfOther_otherType, buyersSchemeValue]
    fin_cases r <;> norm_num <;> ring
  · intro x hx
    rw [buyersPrior_mean]
    simp only [buyersScheme, typeOfOther_otherType, buyersSchemeValue]
    revert hx
    fin_cases r <;> fin_cases x <;> norm_num <;> ring

/-- **Problem (a)(i)** (Börgers, p. 128): the prior of Figure 6.6 satisfies the Crémer-McLean
condition. For buyer 1 this is the first half of the statement: neither belief is a nonnegative
multiple of the other one. -/
theorem problem_6_a_i :
    (∀ x y : Fin 2, x ≠ y → ¬ ∃ l : ℝ, 0 ≤ l ∧ ∀ o, (buyersPrior ε h).beliefs 0 x o =
      l * (buyersPrior ε h).beliefs 0 y o) ∧ CremerMcLean (buyersPrior ε h) := by
  have hc : CremerMcLean (buyersPrior ε h) :=
    (cremerMcLean_iff_scheme (buyersPrior_marginal_pos h)).2 fun i r =>
      ⟨buyersScheme ε i r, (problem_6_a_ii h i r).1, fun x hx => by
        rw [(problem_6_a_ii h i r).2 x hx]; linarith [h.1]⟩
  refine ⟨fun x y hxy => ?_, hc⟩
  rintro ⟨l, hl, h1⟩
  refine hc 0 x ⟨fun z => if z = y then l else 0, fun z => ?_, by simp [hxy], fun o => ?_⟩
  · dsimp only
    split_ifs
    exacts [hl, le_rfl]
  · simp [h1 o]

/-- The four payments of buyer 1 in the solution of (iii). -/
theorem buyersPayment_values (h0 : ε ≠ 0) :
    buyersPayment ε 0 ![0, 0] = 7 / 2 - 1 / (8 * ε) ∧
    buyersPayment ε 0 ![0, 1] = 7 / 2 + 1 / (8 * ε) ∧
    buyersPayment ε 0 ![1, 0] = 9 / 2 + 1 / (8 * ε) ∧
    buyersPayment ε 0 ![1, 1] = 9 / 2 - 1 / (8 * ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [buyersPayment, buyersSchemeValue, buyersValue] <;> field_simp <;> ring

theorem buyersPayment_mean (x r : Fin 2) :
    interimMean (buyersPrior ε h) 0 x (fun o => buyersPayment ε 0 (glue 0 r o)) =
      buyersValue 0 r + if x = r then 0 else 1 := by
  have h0 := h.1.ne'
  rw [buyersPrior_mean]
  simp only [glue_otherType, pair_zero]
  obtain ⟨h1, h2, h3, h4⟩ := buyersPayment_values h.1.ne'
  fin_cases x <;> fin_cases r <;>
    simp [h1, h2, h3, h4, buyersValue] <;> field_simp <;> ring

/-- **Problem (a)(iii)** (Börgers, p. 129). With the payments `buyersPayment` the rule that always
gives the good to buyer 1 is Bayesian incentive-compatible; both types of buyer 1 expect to pay
their valuation; every type of both buyers has interim expected utility zero, so the mechanism is
individually rational; the expected revenue is `7/2`; and no individually rational mechanism has a
larger one. -/
theorem problem_6_a_iii :
    IsBICFin (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) ∧
    (∀ x, interimMean (buyersPrior ε h) 0 x (fun o => buyersPayment ε 0 (glue 0 x o)) =
      buyersValue 0 x) ∧
    (∀ i x, interimMean (buyersPrior ε h) i x (fun o =>
      buyersUtility i (buyersRule (glue i x o)) x - buyersPayment ε i (glue i x o)) = 0) ∧
    IsIRFin (buyersPrior ε h) buyersUtility buyersRule (buyersPayment ε) (fun _ _ => 0) ∧
    expectedRevenue (buyersPrior ε h) (buyersPayment ε) = 7 / 2 ∧
    ∀ (q : (Fin 2 → Fin 2) → Fin 2 → ℝ) (t : Fin 2 → (Fin 2 → Fin 2) → ℝ),
      (∀ θ, q θ ∈ saleAlloc (Fin 2)) →
      IsIRFin (buyersPrior ε h) buyersUtility q t (fun _ _ => 0) →
        expectedRevenue (buyersPrior ε h) t ≤ 7 / 2 := by
  have hu : ∀ i x r, interimMean (buyersPrior ε h) i x (fun o =>
      buyersUtility i (buyersRule (glue i r o)) x - buyersPayment ε i (glue i r o)) =
      if i = 0 then buyersValue 0 x - (buyersValue 0 r + if x = r then 0 else 1) else 0 := by
    intro i x r
    rw [interimMean_sub]
    have e : ∀ o : Others (fun _ : Fin 2 => Fin 2) i,
        buyersUtility i (buyersRule (glue i r o)) x = buyersValue i x * ![1, 0] i := fun _ => rfl
    simp only [e]
    rw [interimMean_const (buyersPrior_marginal_pos h i x).ne']
    fin_cases i
    · have := buyersPayment_mean h x r
      simp only [Fin.zero_eta] at this ⊢
      rw [this]
      simp
    · have e2 : ∀ o : Others (fun _ : Fin 2 => Fin 2) 1,
          buyersPayment ε 1 (glue 1 r o) = 0 := fun _ => rfl
      simp only [Fin.mk_one, e2]
      rw [interimMean_const (buyersPrior_marginal_pos h 1 x).ne']
      simp
  have h0 : ∀ i x, interimMean (buyersPrior ε h) i x (fun o =>
      buyersUtility i (buyersRule (glue i x o)) x - buyersPayment ε i (glue i x o)) = 0 := by
    intro i x
    rw [hu]
    simp
  refine ⟨fun i x r => ?_, fun x => by rw [buyersPayment_mean]; simp, h0, fun i x => (h0 i x).ge,
    ?_, fun q t hq hIR => ?_⟩
  · rw [h0, hu]
    fin_cases i <;> fin_cases x <;> fin_cases r <;> norm_num [buyersValue]
  · obtain ⟨h1, h2, h3, h4⟩ := buyersPayment_values h.1.ne'
    have e : ∀ θ, buyersPayment ε 1 θ = 0 := fun _ => rfl
    rw [expectedRevenue, sum_pair 0]
    simp only [pair_zero, buyersPrior_vec, Fin.sum_univ_two, e, h1, h2, h3, h4]
    have h0 := h.1.ne'
    norm_num
    field_simp
    ring
  · have hv : ∀ i x, 0 ≤ buyersValue i x := by
      intro i x
      fin_cases i <;> fin_cases x <;> norm_num [buyersValue]
    refine (revenue_le_expectedSurplus (v := buyersValue) hv hq hIR).trans_eq ?_
    rw [expectedSurplus, sum_pair 0]
    simp only [pair_zero, buyersPrior_vec, iSup_two 0, Fin.sum_univ_two]
    norm_num [buyersValue]
    ring

omit h in
/-- **Problem (a)(iv)** (Börgers, p. 129). As `ε` tends to zero, the payments of buyer 1 tend to
`-∞` if the valuations are `(3, 1)` or `(4, 2)`, and to `+∞` if they are `(3, 2)` or `(4, 1)`. The
interim expected payments stay at 3 and 4 by `problem_6_a_iii`; in the limit `ε = 0` the types are
independent, and the condition fails. -/
theorem problem_6_a_iv :
    Tendsto (fun ε => buyersPayment ε 0 ![0, 0]) (𝓝[>] 0) atBot ∧
    Tendsto (fun ε => buyersPayment ε 0 ![0, 1]) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε => buyersPayment ε 0 ![1, 0]) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε => buyersPayment ε 0 ![1, 1]) (𝓝[>] 0) atBot := by
  have hlim : Tendsto (fun ε : ℝ => 1 / (8 * ε)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ => (1 / 8 : ℝ) * ε⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
    refine h1.congr fun ε => ?_
    rw [one_div, one_div, mul_inv]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 4 := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (tendsto_atBot_add_const_left _ (7 / 2) (tendsto_neg_atTop_atBot.comp hlim)).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').1]
    rfl
  · refine (tendsto_atTop_add_const_left _ (7 / 2) hlim).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').2.1]
  · refine (tendsto_atTop_add_const_left _ (9 / 2) hlim).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').2.2.1]
  · refine (tendsto_atBot_add_const_left _ (9 / 2) (tendsto_neg_atTop_atBot.comp hlim)).congr' ?_
    filter_upwards [hev] with ε h
    rw [(buyersPayment_values h.1.ne').2.2.2]
    rfl

/-- **Large payments cannot be avoided** (Börgers, Problem (a)(iv), p. 129, and Section 6.4.6,
p. 127). Every incentive-compatible mechanism that always gives the good to buyer 1, for an expected
payment equal to the valuation of each type, has payments of the type 3 that differ by at least
`1/(4ε)` between the two types of buyer 2. So one of them is at least `1/(8ε)` in absolute value. -/
theorem problem_6_a_iv_necessary {t : Fin 2 → (Fin 2 → Fin 2) → ℝ}
    (hB : IsBICFin (buyersPrior ε h) buyersUtility buyersRule t)
    (hm : ∀ x, interimMean (buyersPrior ε h) 0 x (fun o => t 0 (glue 0 x o)) = buyersValue 0 x) :
    1 / (4 * ε) ≤ t 0 ![0, 1] - t 0 ![0, 0] ∧
      1 / (8 * ε) ≤ max |t 0 ![0, 0]| |t 0 ![0, 1]| := by
  have h1 := hB 0 1 0
  rw [interimMean_sub, interimMean_sub, hm] at h1
  have e : ∀ x (r : Fin 2), interimMean (buyersPrior ε h) 0 x (fun o =>
      buyersUtility 0 (buyersRule (glue 0 r o)) x) = buyersValue 0 x := by
    intro x r
    have e : ∀ o : Others (fun _ : Fin 2 => Fin 2) 0,
        buyersUtility 0 (buyersRule (glue 0 r o)) x = buyersValue 0 x * 1 := fun _ => rfl
    simp only [e, mul_one]
    exact interimMean_const (buyersPrior_marginal_pos h 0 x).ne' _
  rw [e, e] at h1
  have h2 := hm 0
  rw [buyersPrior_mean] at h1 h2
  simp only [glue_otherType, pair_zero, sub_zero, sub_self] at h1 h2
  norm_num [buyersValue] at h1 h2
  have h3 : 1 / (4 * ε) ≤ t 0 ![0, 1] - t 0 ![0, 0] := by
    rw [div_le_iff₀ (by linarith [h.1])]
    linarith
  refine ⟨h3, ?_⟩
  have h4 : 1 / (4 * ε) = 2 * (1 / (8 * ε)) := by
    have := h.1.ne'
    field_simp
    norm_num
  have h5 := neg_abs_le (t 0 ![0, 0])
  have h6 := le_abs_self (t 0 ![0, 1])
  have h7 := le_max_left |t 0 ![0, 0]| |t 0 ![0, 1]|
  have h8 := le_max_right |t 0 ![0, 0]| |t 0 ![0, 1]|
  linarith

end Borgers.BayesianDesign
