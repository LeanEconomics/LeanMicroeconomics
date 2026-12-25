/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.TwoAgents

/-!
# A numerical example of the construction of Crémer and McLean

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.4.4, Example 6.1
(pp. 124-126). Two agents with the types `1, 2, 3`; in the formal statements the type `k` is the
element `k - 1` of `Fin 3`.

* `examplePrior` (Figure 6.1), `exampleRule` (Figure 6.2), `examplePayment` (Figure 6.3),
  `exampleRevelation` (Figure 6.4).
* `example_6_1_cremerMcLean`: the prior satisfies the Crémer-McLean condition.
* `example_6_1_not_bic`: with the payments of Figure 6.3 the types 2 and 3 have an incentive to
  report lower types.
* `example_6_1_scheme`, `example_6_1_costs`: the required properties of Figure 6.4.
* `example_6_1_bic_iff`, `example_6_1_strict_iff`: with `c` times Figure 6.4 the mechanism is
  incentive-compatible if and only if `c ≥ 2`, strictly so if and only if `c > 2`. So 3 is the
  smallest integer for *strict* incentives, and 2 the smallest for Definition 6.3
  (`example_6_1_smallest_integer`).
* `example_6_1_figure_6_5`, `example_6_1_final`: the modified payments and their properties.
-/

namespace Borgers.BayesianDesign

open Krishna.InterdependentMechanisms (SignalLaw glue)
open Krishna.MechanismDesign (saleAlloc)

/-- The entries of Figure 6.1, times 20. -/
def exampleMatrix : Fin 3 → Fin 3 → ℝ := ![![4, 2, 1], ![2, 2, 2], ![1, 2, 4]]

/-- **Figure 6.1** (Börgers, p. 125): the joint distribution of the two types. -/
noncomputable def examplePrior : SignalLaw fun _ : Fin 2 => Fin 3 where
  p θ := exampleMatrix (θ 0) (θ 1) / 20
  nonneg θ := by
    have : ∀ x y, 0 ≤ exampleMatrix x y := by
      intro x y; fin_cases x <;> fin_cases y <;> norm_num [exampleMatrix]
    exact div_nonneg (this _ _) (by norm_num)
  total := by
    rw [sum_pair 0]
    simp only [pair_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_three]
    norm_num [exampleMatrix]

theorem examplePrior_pair (i : Fin 2) (x y : Fin 3) :
    examplePrior.p (pair i x y) = exampleMatrix x y / 20 := by
  fin_cases i
  · change exampleMatrix (pair 0 x y 0) (pair 0 x y 1) / 20 = _
    simp [pair]
  · change exampleMatrix (pair 1 x y 0) (pair 1 x y 1) / 20 = _
    fin_cases x <;> fin_cases y <;> norm_num [pair, exampleMatrix]

theorem examplePrior_marginal (i : Fin 2) (x : Fin 3) :
    examplePrior.marginal i x = ![7 / 20, 6 / 20, 7 / 20] x := by
  rw [marginal_two]
  simp only [examplePrior_pair, Fin.sum_univ_three]
  fin_cases x <;> norm_num [exampleMatrix]

theorem examplePrior_marginal_pos (i : Fin 2) (x : Fin 3) : 0 < examplePrior.marginal i x := by
  rw [examplePrior_marginal]
  fin_cases x <;> norm_num

/-- The valuation of the type with index `x` is `x + 1`. -/
def exampleValue (x : Fin 3) : ℝ := ![1, 2, 3] x

/-- **Figure 6.2** (Börgers, p. 125): the good goes to the agent with the higher type, and each
agent gets it with probability `1/2` if the types are equal. -/
noncomputable def exampleRule (θ : Fin 2 → Fin 3) (i : Fin 2) : ℝ :=
  if θ (1 - i) < θ i then 1 else if θ i < θ (1 - i) then 0 else 1 / 2

/-- **Figure 6.3** (Börgers, p. 125): an agent pays the type times the probability of getting the
good. -/
noncomputable def examplePayment (i : Fin 2) (θ : Fin 2 → Fin 3) : ℝ :=
  exampleValue (θ i) * exampleRule θ i

/-- The entries of Figure 6.4; the row is the own report. -/
def exampleSchemeMatrix : Fin 3 → Fin 3 → ℝ := ![![-1, 1, 2], ![1, -2, 1], ![2, 1, -1]]

/-- **Figure 6.4** (Börgers, p. 125): the belief revelation scheme of agent 1, and the symmetric one
of agent 2. -/
def exampleRevelation (i : Fin 2) (r : Fin 3) (o : Others (fun _ : Fin 2 => Fin 3) i) : ℝ :=
  exampleSchemeMatrix r (typeOfOther i o)

/-- The utility from an allocation `a`: the valuation times the probability of getting the good. -/
def exampleUtility (i : Fin 2) (a : Fin 2 → ℝ) (x : Fin 3) : ℝ := exampleValue x * a i

/-- **The properties of Figure 6.4** (Börgers, p. 125): the expected payment of a truthful agent is
zero, and every false report has a positive expected payment. -/
theorem example_6_1_scheme (i : Fin 2) (r : Fin 3) :
    interimMean examplePrior i r (exampleRevelation i r) = 0 ∧
      ∀ x, x ≠ r → 0 < interimMean examplePrior i x (exampleRevelation i r) := by
  refine ⟨(interimMean_eq_zero_two examplePrior_marginal_pos i r _).2 ?_, fun x hx =>
    (interimMean_pos_two examplePrior_marginal_pos i x _).2 ?_⟩
  · simp only [examplePrior_pair, exampleRevelation, typeOfOther_otherType, Fin.sum_univ_three]
    fin_cases r <;> norm_num [exampleMatrix, exampleSchemeMatrix]
  · simp only [examplePrior_pair, exampleRevelation, typeOfOther_otherType, Fin.sum_univ_three]
    revert hx
    fin_cases r <;> fin_cases x <;> norm_num [exampleMatrix, exampleSchemeMatrix]

/-- **The prior of Figure 6.1 satisfies the Crémer-McLean condition** (Börgers, p. 125). -/
theorem example_6_1_cremerMcLean : CremerMcLean examplePrior :=
  (cremerMcLean_iff_scheme examplePrior_marginal_pos).2 fun i r =>
    ⟨exampleRevelation i r, example_6_1_scheme i r⟩

/-- The expected costs, by Figure 6.4, of the type with index `x` who reports `r`. -/
theorem example_6_1_costs (i : Fin 2) (x r : Fin 3) :
    interimMean examplePrior i x (exampleRevelation i r) =
      ![![0, 1 / 7, 9 / 7], ![2 / 3, 0, 2 / 3], ![9 / 7, 1 / 7, 0]] x r := by
  have h := marginal_mul_mean_two (P := examplePrior) i x (exampleRevelation i r)
  rw [examplePrior_marginal] at h
  simp only [examplePrior_pair, exampleRevelation, typeOfOther_otherType, Fin.sum_univ_three] at h
  revert h
  fin_cases x <;> fin_cases r <;> norm_num [exampleMatrix, exampleSchemeMatrix] <;> intro h <;>
    linarith

/-- The expected utility of the type `x` after the report `r`, times the probability of `x`, when
`c` times Figure 6.4 is added to the payments. -/
theorem example_6_1_values (c : ℝ) (i : Fin 2) (x r : Fin 3) :
    ∑ y, examplePrior.p (pair i x y) * (exampleUtility i (exampleRule (pair i r y)) x -
      addScheme examplePayment c exampleRevelation i (pair i r y)) =
    ![![0, -(10 + 2 * c) / 40, -(26 + 18 * c) / 40],
      ![(2 - 8 * c) / 40, 0, -(10 + 8 * c) / 40],
      ![(2 - 18 * c) / 40, (4 - 2 * c) / 40, 0]] x r := by
  simp only [examplePrior_pair, addScheme_two, exampleUtility, examplePayment, exampleRule,
    exampleRevelation, typeOfOther_otherType, pair_self, pair_other, Fin.sum_univ_three]
  fin_cases x <;> fin_cases r <;>
    norm_num [exampleMatrix, exampleSchemeMatrix, exampleValue] <;> ring

/-- Adding `0` times a scheme changes nothing. -/
theorem addScheme_zero {ι : Type*} {Θ : ι → Type*}
    (t : ι → ((i : ι) → Θ i) → ℝ) (z : (i : ι) → Θ i → Others Θ i → ℝ) :
    addScheme t 0 z = t := by
  funext i θ
  simp [addScheme]

/-- **Example 6.1** (Börgers, p. 125): with the payments of Figure 6.3 plus `c` times Figure 6.4 the
mechanism is Bayesian incentive-compatible if and only if `c ≥ 2`. The binding constraint is that
type 3 does not report type 2. -/
theorem example_6_1_bic_iff (c : ℝ) :
    IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment c exampleRevelation) ↔ 2 ≤ c := by
  rw [isBICFin_two examplePrior_marginal_pos]
  simp only [example_6_1_values]
  constructor
  · intro h
    have := h 0 2 1
    norm_num at this
    linarith
  · intro h _ x r
    fin_cases x <;> fin_cases r <;> norm_num <;> linarith

/-- With `c` times Figure 6.4 every false report is strictly worse than the truth if and only if
`c > 2`. -/
theorem example_6_1_strict_iff (c : ℝ) :
    IsStrictBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment c exampleRevelation) ↔ 2 < c := by
  rw [isStrictBICFin_two examplePrior_marginal_pos]
  simp only [example_6_1_values]
  constructor
  · intro h
    have := h 0 2 1 (by decide)
    norm_num at this
    linarith
  · intro h _ x r
    fin_cases x <;> fin_cases r <;> norm_num <;> linarith

/-- **The rule of Figures 6.2 and 6.3 is not incentive-compatible** (Börgers, p. 125): types 2 and 3
of each agent gain from reporting a lower type. The gains, times the probability of the type, are
`1/20` for type 2 who reports 1, `1/20` for type 3 who reports 1 and `1/10` for type 3 who
reports 2. -/
theorem example_6_1_not_bic :
    ¬ IsBICFin examplePrior exampleUtility exampleRule examplePayment ∧
    (∀ i, ∑ y, examplePrior.p (pair i 1 y) * (exampleUtility i (exampleRule (pair i 0 y)) 1 -
      examplePayment i (pair i 0 y)) = 1 / 20) ∧
    (∀ i, ∑ y, examplePrior.p (pair i 2 y) * (exampleUtility i (exampleRule (pair i 0 y)) 2 -
      examplePayment i (pair i 0 y)) = 1 / 20) ∧
    (∀ i, ∑ y, examplePrior.p (pair i 2 y) * (exampleUtility i (exampleRule (pair i 1 y)) 2 -
      examplePayment i (pair i 1 y)) = 1 / 10) ∧
    ∀ i x, ∑ y, examplePrior.p (pair i x y) * (exampleUtility i (exampleRule (pair i x y)) x -
      examplePayment i (pair i x y)) = 0 := by
  have h := example_6_1_values 0
  simp only [addScheme_zero] at h
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i x => ?_⟩
  · have := (example_6_1_bic_iff 0).not.2 (by norm_num)
    rwa [addScheme_zero] at this
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; fin_cases x <;> norm_num

/-- **"3 is the smallest integer"** (Börgers, p. 125) is right for strict incentives. For incentive
compatibility as in Definition 6.3 the smallest integer is 2: then type 3 is indifferent between the
truth and the report 2. -/
theorem example_6_1_smallest_integer :
    IsLeast {n : ℤ | IsStrictBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment n exampleRevelation)} 3 ∧
    IsLeast {n : ℤ | IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment n exampleRevelation)} 2 := by
  simp only [example_6_1_bic_iff, example_6_1_strict_iff]
  refine ⟨⟨by norm_num, fun n hn => ?_⟩, by norm_num, fun n hn => ?_⟩
  · have h : (2 : ℤ) < n := by exact_mod_cast hn
    omega
  · have h : (2 : ℤ) ≤ n := by exact_mod_cast hn
    exact h

/-- The claim that 3 is the smallest integer multiple that eliminates all incentives to lie
(Börgers, p. 125) fails if "incentive-compatible" has the meaning of Definition 6.3. -/
theorem example_6_1_printed_false :
    ¬ IsLeast {n : ℤ | IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment n exampleRevelation)} 3 := fun h => by
  have := h.2 example_6_1_smallest_integer.2.1
  norm_num at this

/-- **Figure 6.5** (Börgers, p. 125): the modified payments, Figure 6.3 plus 3 times Figure 6.4. The
rows are the types of agent 1, the columns those of agent 2; the first matrix is the payment of
agent 1, the second that of agent 2. -/
theorem example_6_1_figure_6_5 (x y : Fin 3) :
    addScheme examplePayment 3 exampleRevelation 0 ![x, y] =
      ![![-5 / 2, 3, 6], ![5, -5, 3], ![9, 6, -3 / 2]] x y ∧
    addScheme examplePayment 3 exampleRevelation 1 ![x, y] =
      ![![-5 / 2, 5, 9], ![3, -5, 6], ![6, 3, -3 / 2]] x y := by
  have h : ∀ (i : Fin 2) (r s : Fin 3),
      addScheme examplePayment 3 exampleRevelation i (pair i r s) =
        ![![-5 / 2, 3, 6], ![5, -5, 3], ![9, 6, -3 / 2]] r s := by
    intro i r s
    simp only [addScheme_two, examplePayment, exampleRule, exampleRevelation,
      typeOfOther_otherType, pair_self, pair_other]
    fin_cases r <;> fin_cases s <;> norm_num [exampleSchemeMatrix, exampleValue]
  constructor
  · rw [← pair_zero, h]
  · rw [← pair_one, h]
    fin_cases x <;> fin_cases y <;> rfl

theorem exampleRule_mem (θ : Fin 2 → Fin 3) : exampleRule θ ∈ saleAlloc (Fin 2) := by
  constructor
  · intro i
    unfold exampleRule
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [exampleRule, sub_zero, sub_self]
    generalize θ 0 = x
    generalize θ 1 = y
    fin_cases x <;> fin_cases y <;> norm_num

theorem exampleRule_efficient (θ : Fin 2 → Fin 3) :
    ∑ i, exampleValue (θ i) * exampleRule θ i = ⨆ i, exampleValue (θ i) := by
  rw [Fin.sum_univ_two, iSup_two 0]
  simp only [exampleRule, sub_zero, sub_self]
  generalize θ 0 = x
  generalize θ 1 = y
  fin_cases x <;> fin_cases y <;> norm_num [exampleValue]

/-- **The auction with the payments of Figure 6.5** (Börgers, p. 125) is incentive-compatible, with
strict incentives; it is individually rational at the interim level, where all types have expected
utility zero; it earns the full expected surplus `23/10`; and it is not individually rational ex
post: if the types are 1 and 2, agent 1 gets nothing and pays 3. -/
theorem example_6_1_final :
    IsBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment 3 exampleRevelation) ∧
    IsStrictBICFin examplePrior exampleUtility exampleRule
      (addScheme examplePayment 3 exampleRevelation) ∧
    (∀ i x, interimMean examplePrior i x (fun o => exampleUtility i (exampleRule (glue i x o)) x -
      addScheme examplePayment 3 exampleRevelation i (glue i x o)) = 0) ∧
    expectedRevenue examplePrior (addScheme examplePayment 3 exampleRevelation) = 23 / 10 ∧
    expectedSurplus examplePrior (fun _ => exampleValue) = 23 / 10 ∧
    exampleRule ![0, 1] 0 = 0 ∧
    addScheme examplePayment 3 exampleRevelation 0 ![0, 1] = 3 := by
  have h0 : IsInterimEquivalentFin examplePrior exampleRule
      (fun i θ => exampleValue (θ i) * exampleRule θ i) exampleRule
      (addScheme examplePayment 3 exampleRevelation) := by
    refine ⟨rfl, fun i x => ?_⟩
    simp only [addScheme_glue]
    rw [interimMean_add, interimMean_const_mul, (example_6_1_scheme i x).1, mul_zero, add_zero]
    rfl
  have h1 := full_extraction_of_equivalent (v := fun _ => exampleValue) h0 exampleRule_efficient
  have h2 : expectedSurplus examplePrior (fun _ => exampleValue) = 23 / 10 := by
    rw [expectedSurplus, sum_pair 0]
    simp only [examplePrior_pair, iSup_two 0, pair_self, pair_other, Fin.sum_univ_three]
    norm_num [exampleMatrix, exampleValue]
  refine ⟨(example_6_1_bic_iff 3).2 (by norm_num), (example_6_1_strict_iff 3).2 (by norm_num),
    h1.1, h1.2.trans h2, h2, by norm_num [exampleRule], ?_⟩
  rw [(example_6_1_figure_6_5 0 1).1]
  norm_num

end Borgers.BayesianDesign
