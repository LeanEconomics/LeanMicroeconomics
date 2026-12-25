/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.ENNReal.BigOperators
import StrzaleckiRationalInattention.PriorIndependentCosts

/-!
# Relative entropy costs

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (pp. 92-93).

* `klDivergence` is the relative entropy with values in `[0, ∞]`. The condition for a finite value
  is reversed in the book (`relativeEntropy_printed_false`).
* `weightedRelativeEntropy` is the WRE cost of an experiment. It satisfies the two axioms of
  constant marginal cost (`claim_6_4_wre_twice`, `claim_6_4_wre_half`), it is a prior-independent
  cost function (`claim_6_4_wre`), and for experiments with positive probabilities it has the
  posterior-separable form (`claim_6_4_wre_ps_form`). It is not PS in the sense of Definition 6.9,
  since it is infinite for full information (`claim_6_4_wre_printed_false`).
* `totalInformation`: the same for total information costs, with the prior as a weight.
* `claim_6_4_cmc_printed_false`: indifference to sequential learning alone does not imply that an
  experiment that is run twice costs twice as much; `claim_6_4_twice` needs prior independence.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice
open scoped ENNReal NNReal

variable {S K : Type*} [Fintype S] [Fintype K]

/-! ### Relative entropy with the value infinity -/

open Classical in
/-- **Relative entropy** `R(a‖b)` (Strzalecki, p. 92), with the corrected condition: it is
`∑ x, a x log (a x / b x)` if `b x = 0` implies `a x = 0`, and `∞` otherwise. -/
noncomputable def klDivergence (a b : K → ℝ) : ℝ≥0∞ :=
  if ∀ x, b x = 0 → a x = 0 then ENNReal.ofReal (relEntropy a b) else ⊤

open Classical in
/-- Relative entropy with the condition that is printed (Strzalecki, p. 92): `b x > 0` implies
`a x > 0`. -/
noncomputable def printedDivergence (a b : K → ℝ) : ℝ≥0∞ :=
  if ∀ x, 0 < b x → 0 < a x then ENNReal.ofReal (relEntropy a b) else ⊤

/-- **The condition in the definition of relative entropy is reversed** (Strzalecki, p. 92). For
`a = (1, 0)` and `b = (1/2, 1/2)` the sum is `log 2` and all its terms are defined, but the printed
condition gives `∞`. For `(1/2, 1/2)` and `(1, 0)` the printed condition holds, although the sum has
the term `1/2 log (1/2 / 0)`. -/
theorem relativeEntropy_printed_false :
    klDivergence ![(1 : ℝ), 0] ![1 / 2, 1 / 2] = ENNReal.ofReal (Real.log 2) ∧
      printedDivergence ![(1 : ℝ), 0] ![1 / 2, 1 / 2] = ⊤ ∧
        klDivergence ![(1 / 2 : ℝ), 1 / 2] ![1, 0] = ⊤ ∧
          printedDivergence ![(1 / 2 : ℝ), 1 / 2] ![1, 0] ≠ ⊤ := by
  refine ⟨?_, ite_eq_right fun h => ?_, ite_eq_right fun h => ?_, ?_⟩
  · rw [klDivergence, ite_eq_left]
    · simp [relEntropy, Fin.sum_univ_two]
    · intro x hx
      fin_cases x <;> simp at hx
  · have h1 := h 1
    simp at h1
  · have h1 := h 1
    simp at h1
  · rw [printedDivergence, ite_eq_left]
    · exact ENNReal.ofReal_ne_top
    · intro x _
      fin_cases x <;> simp

theorem klDivergence_of_pos {a b : K → ℝ} (h : ∀ x, 0 < b x) :
    klDivergence a b = ENNReal.ofReal (relEntropy a b) :=
  ite_eq_left fun x hx => absurd hx (h x).ne'

/-- **Data processing**: a garbling does not increase relative entropy. -/
theorem klDivergence_garble_le {K' : Type*} [Fintype K'] {a b : K → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) {G : K → K' → ℝ} (hG : IsExperiment G) :
    klDivergence (fun y => ∑ x, G x y * a x) (fun y => ∑ x, G x y * b x) ≤ klDivergence a b := by
  classical
  by_cases h : ∀ x, b x = 0 → a x = 0
  swap
  · exact le_top.trans (ite_eq_right h : klDivergence a b = ⊤).ge
  have h0 : ∀ y, ∑ x, G x y * b x = 0 → ∀ x, G x y * a x = 0 := by
    intro y hy x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg ((hG x).1 y) (hb x)).1 hy x
      (Finset.mem_univ x)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2, zero_mul]
    · rw [h x h2, mul_zero]
  have h1 : ∀ y, ∑ x, G x y * b x = 0 → ∑ x, G x y * a x = 0 := fun y hy =>
    Finset.sum_eq_zero fun x _ => h0 y hy x
  rw [klDivergence, klDivergence, ite_eq_left h, ite_eq_left h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : relEntropy a b = ∑ y, ∑ x, G x y * (a x * Real.log (a x / b x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, (hG x).2, one_mul]
  rw [h2]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  set A := ∑ x, G x y * a x with hA
  set B := ∑ x, G x y * b x with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg ((hG x).1 y) (ha x)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg ((hG x).1 y) (hb x)
  rcases hA0.eq_or_lt with h3 | h3
  · -- all terms are zero
    rw [← h3, zero_mul]
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg ((hG x).1 y) (ha x)).1 h3.symm
    refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [← mul_assoc, h4 x hx, zero_mul]
  have hB1 : 0 < B := lt_of_le_of_ne hB0 fun h4 => h3.ne' (h1 y h4.symm)
  have hc : 0 < A / B := div_pos h3 hB1
  have h5 : ∀ x, G x y * (a x - b x * (A / B)) ≤
      G x y * (a x * Real.log (a x / b x)) - G x y * a x * Real.log (A / B) := by
    intro x
    have h6 := sub_le_mul_log_div (ha x) (mul_nonneg (hb x) hc.le) fun h7 =>
      h x ((mul_eq_zero.1 h7).resolve_right hc.ne')
    have h7 : a x * Real.log (a x / (b x * (A / B))) =
        a x * Real.log (a x / b x) - a x * Real.log (A / B) := by
      by_cases h8 : a x = 0
      · simp [h8]
      · have h9 : b x ≠ 0 := fun h10 => h8 (h x h10)
        rw [← div_div, Real.log_div (div_ne_zero h8 h9) hc.ne']
        ring
    rw [h7] at h6
    calc G x y * (a x - b x * (A / B)) ≤
          G x y * (a x * Real.log (a x / b x) - a x * Real.log (A / B)) :=
        mul_le_mul_of_nonneg_left h6 ((hG x).1 y)
      _ = _ := by ring
  have h6 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h5 x
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h6
  have h7 : ∑ x, G x y * (a x - b x * (A / B)) = 0 := by
    have h8 : ∀ x, G x y * (a x - b x * (A / B)) = G x y * a x - G x y * b x * (A / B) :=
      fun x => by ring
    simp only [h8]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA, ← hB, mul_div_cancel₀ A hB1.ne', sub_self]
  rw [h7] at h6
  linarith

/-! ### Weighted relative entropy and constant marginal cost -/

/-- **Weighted relative entropy** (Strzalecki, p. 92): `h(β) = ∑_{s, s'} α s s' R(β s ‖ β s')`. -/
noncomputable def weightedRelativeEntropy (α : S → S → ℝ≥0) (β : S → K → ℝ) : ℝ≥0∞ :=
  ∑ s, ∑ s', (α s s' : ℝ≥0∞) * klDivergence (β s) (β s')

omit [Fintype S] in
theorem klDivergence_isGarbling_le {K' : Type*} [Fintype K'] {β : S → K → ℝ} {β' : S → K' → ℝ}
    (hβ : IsExperiment β) (h : IsGarbling β' β) (s s' : S) :
    klDivergence (β' s) (β' s') ≤ klDivergence (β s) (β s') := by
  obtain ⟨G, hG, h1⟩ := h
  rw [funext (h1 s), funext (h1 s')]
  exact klDivergence_garble_le (hβ s).1 (hβ s').1 hG

theorem garblingMonotone_wre (α : S → S → ℝ≥0) :
    GarblingMonotone fun (n : ℕ) (β : S → Fin n → ℝ) => weightedRelativeEntropy α β :=
  fun _ _ _ _ hβ _ h => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
    mul_le_mul' le_rfl (klDivergence_isGarbling_le hβ h s s')

/-- **WRE is a prior-independent cost function** (Strzalecki, p. 92). -/
theorem claim_6_4_wre (α : S → S → ℝ≥0) : ∃ c : CostFunction S, PriorIndependent c ∧
    ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      c (experimentLaw p β hβ) = weightedRelativeEntropy α β := by
  obtain ⟨h1, h2⟩ := claim_6_2_cost_of_experiments (garblingMonotone_wre α)
  exact ⟨_, h2, h1⟩

/-- The experiment `β` run twice, independently conditional on the state. -/
def twice (β : S → K → ℝ) : S → K × K → ℝ := sequentialExperiment β fun _ => β

omit [Fintype S] in
theorem isExperiment_twice {β : S → K → ℝ} (hβ : IsExperiment β) : IsExperiment (twice β) :=
  isExperiment_sequential hβ fun _ => hβ

/-- Relative entropy is additive for independent repetitions. -/
theorem klDivergence_twice {a b : K → ℝ} (ha : a ∈ beliefSet K) :
    klDivergence (fun z : K × K => a z.1 * a z.2) (fun z : K × K => b z.1 * b z.2) =
      2 * klDivergence a b := by
  by_cases h : ∀ x, b x = 0 → a x = 0
  · have h1 : ∀ z : K × K, b z.1 * b z.2 = 0 → a z.1 * a z.2 = 0 := fun z hz => by
      rcases mul_eq_zero.1 hz with h2 | h2
      · rw [h _ h2, zero_mul]
      · rw [h _ h2, mul_zero]
    have h2 : relEntropy (fun z : K × K => a z.1 * a z.2) (fun z : K × K => b z.1 * b z.2) =
        2 * relEntropy a b := by
      have h3 : ∀ x y, a x * a y * Real.log (a x * a y / (b x * b y)) =
          a x * Real.log (a x / b x) * a y + a x * (a y * Real.log (a y / b y)) := by
        intro x y
        by_cases h4 : a x * a y = 0
        · rcases mul_eq_zero.1 h4 with h5 | h5 <;> simp [h5]
        · have h5 := left_ne_zero_of_mul h4
          have h6 := right_ne_zero_of_mul h4
          rw [mul_div_mul_comm, Real.log_mul (div_ne_zero h5 fun h7 => h5 (h x h7))
            (div_ne_zero h6 fun h7 => h6 (h y h7))]
          ring
      rw [relEntropy, Fintype.sum_prod_type]
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, mul_one]
      rw [← Finset.sum_mul, ha.2, one_mul, two_mul]
      rfl
    rw [klDivergence, klDivergence, ite_eq_left h, ite_eq_left h1, h2,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · have h1 : ¬ ∀ z : K × K, b z.1 * b z.2 = 0 → a z.1 * a z.2 = 0 := fun h2 =>
      h fun x hx => mul_self_eq_zero.1 (h2 (x, x) (by rw [hx, zero_mul]))
    rw [klDivergence, klDivergence, ite_eq_right h, ite_eq_right h1, ENNReal.mul_top two_ne_zero]

/-- **The first axiom of constant marginal cost** (Strzalecki, p. 92): running an experiment twice
costs twice as much, for WRE. -/
theorem claim_6_4_wre_twice (α : S → S → ℝ≥0) {β : S → K → ℝ} (hβ : IsExperiment β) :
    weightedRelativeEntropy α (twice β) = 2 * weightedRelativeEntropy α β := by
  simp only [weightedRelativeEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [mul_left_comm, ← klDivergence_twice (hβ s)]
  rfl

/-- The null experiment, with only one message. -/
def nullExperiment (_ : S) (_ : Unit) : ℝ := 1

omit [Fintype S] in
theorem isExperiment_null : IsExperiment (nullExperiment (S := S)) := fun _ =>
  ⟨fun _ => zero_le_one, by simp [nullExperiment]⟩

theorem experimentLaw_null (p : beliefSet S) :
    experimentLaw p nullExperiment isExperiment_null = pointLaw p := by
  refine law_ext fun φ hφ => ?_
  have h1 : messageProb (p : S → ℝ) nullExperiment () = 1 := by
    simp [messageProb, nullExperiment, p.2.2]
  have h2 : posterior (p : S → ℝ) nullExperiment () = p := by
    funext s
    rw [posterior_eq_div (h1.trans_ne one_ne_zero), h1]
    simp [nullExperiment]
  rw [expect_experimentLaw p _ hφ, expect_pointLaw p hφ, Finset.univ_unique, Finset.sum_singleton]
  exact (congrArg₂ (· * φ ·) h1 h2).trans (one_mul _)

/-- **The second axiom of constant marginal cost** (Strzalecki, p. 92), for every probability
`a > 0` and not only for one half: running an experiment with probability `a`, and the null
experiment otherwise, costs `a` times as much, for WRE. -/
theorem claim_6_4_wre_half (α : S → S → ℝ≥0) {β : S → K → ℝ} {a : ℝ} (h0 : 0 < a) :
    weightedRelativeEntropy α (randomizedExperiment a β nullExperiment) =
      ENNReal.ofReal a * weightedRelativeEntropy α β := by
  simp only [weightedRelativeEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [mul_left_comm]
  congr 1
  have h1 : relEntropy (randomizedExperiment a β nullExperiment s)
      (randomizedExperiment a β nullExperiment s') = a * relEntropy (β s) (β s') := by
    rw [relEntropy, Fintype.sum_sum_type, relEntropy, Finset.mul_sum]
    simp only [randomizedExperiment, Sum.elim_inl, Sum.elim_inr, nullExperiment]
    have h2 : ∑ _ : Unit, (1 - a) * 1 * Real.log ((1 - a) * 1 / ((1 - a) * 1)) = 0 := by
      refine Finset.sum_eq_zero fun _ _ => ?_
      by_cases h3 : (1 - a) * 1 = 0
      · rw [h3, zero_mul]
      · rw [div_self h3, Real.log_one, mul_zero]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_mul_left _ _ h0.ne', mul_assoc]
  by_cases h : ∀ x, β s' x = 0 → β s x = 0
  · have h2 : ∀ x, randomizedExperiment a β nullExperiment s' x = 0 →
        randomizedExperiment a β nullExperiment s x = 0 := by
      rintro (m | m) hm
      · have h3 : a * β s' m = 0 := hm
        change a * β s m = 0
        rw [h m ((mul_eq_zero.1 h3).resolve_left h0.ne'), mul_zero]
      · exact hm
    rw [klDivergence, klDivergence, ite_eq_left h, ite_eq_left h2, h1, ENNReal.ofReal_mul h0.le]
  · have h2 : ¬ ∀ x, randomizedExperiment a β nullExperiment s' x = 0 →
        randomizedExperiment a β nullExperiment s x = 0 := fun h3 => h fun m hm => by
      have h4 : a * β s m = 0 := h3 (Sum.inl m) (by
        change a * β s' m = 0
        rw [hm, mul_zero])
      exact (mul_eq_zero.1 h4).resolve_left h0.ne'
    rw [klDivergence, klDivergence, ite_eq_right h, ite_eq_right h2,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']

/-! ### Constant marginal cost and the two indifference conditions -/

/-- **The second axiom is implied by indifference to randomization** (Strzalecki, p. 92), if no
information is free. -/
theorem claim_6_4_half {c : CostFunction S} (h : IndifferentToRandomization c)
    (hc : Normalized c) (p : beliefSet S) {β : S → K → ℝ} (hβ : IsExperiment β) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    c (experimentLaw p (randomizedExperiment a β nullExperiment)
      (isExperiment_randomized h0 h1 hβ isExperiment_null)) =
        ENNReal.ofReal a * c (experimentLaw p β hβ) := by
  rw [claim_6_4_randomized_law p h0 h1 hβ isExperiment_null, h a h0 h1 _ _ (by
    rw [barycenter_experimentLaw, barycenter_experimentLaw]), experimentLaw_null, hc, mul_zero,
    add_zero]

/-- **The first axiom is implied by indifference to sequential learning if the cost is
prior-independent** (Strzalecki, p. 92). The book does not mention prior independence here. The
probabilities of the experiment are positive, so that all posteriors have full support. -/
theorem claim_6_4_twice {M : Type} [Fintype M] {c : CostFunction S}
    (h : IndifferentToSequentialLearning c) (hc : PriorIndependent c) {p : beliefSet S}
    (hp : FullSupport p) {β : S → M → ℝ} (hβ : IsExperiment β) (hpos : ∀ s m, 0 < β s m) :
    c (experimentLaw p (twice β) (isExperiment_twice hβ)) = 2 * c (experimentLaw p β hβ) := by
  have h1 : experimentLaw p (twice β) (isExperiment_twice hβ) =
      finMix (messageProb (p : S → ℝ) β) (messageProb_mem p hβ) fun m =>
        experimentLaw (posteriorPoint p hβ m) β hβ :=
    claim_6_4_sequential_law p hβ fun _ => hβ
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h2 := p.2.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h2
    exact zero_ne_one h2
  have h2 : ∀ m, FullSupport (posteriorPoint p hβ m) := by
    intro m s
    have h3 : 0 < messageProb (p : S → ℝ) β m :=
      Finset.sum_pos (fun s _ => mul_pos (hp s) (hpos s m)) Finset.univ_nonempty
    change 0 < posterior (p : S → ℝ) β m s
    rw [posterior_eq_div h3.ne']
    exact div_pos (mul_pos (hp s) (hpos s m)) h3
  rw [h1, h M inferInstance _ _ (posteriorPoint p hβ) _ fun m => barycenter_experimentLaw _ hβ,
    Finset.sum_congr rfl fun m _ => by rw [hc M inferInstance β hβ _ p (h2 m) hp],
    ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => (messageProb_mem p hβ).1 m,
    (messageProb_mem p hβ).2, ENNReal.ofReal_one, one_mul, two_mul]
  rfl

/-- **Indifference to sequential learning does not imply the first axiom** (Strzalecki, p. 92):
mutual information is indifferent to sequential learning, but learning the state twice costs the
same as learning it once, and this cost is positive. -/
theorem claim_6_4_cmc_printed_false :
    ∃ (c : CostFunction (Fin 2)) (β : Fin 2 → Fin 2 → ℝ) (hβ : IsExperiment β),
      IndifferentToSequentialLearning c ∧
        c (experimentLaw halfBelief (twice β) (isExperiment_twice hβ)) ≠
          2 * c (experimentLaw halfBelief β hβ) := by
  let β : Fin 2 → Fin 2 → ℝ := fun s m => if m = s then 1 else 0
  have hβ : IsExperiment β := fun s =>
    ⟨fun m => by simp only [β]; split_ifs <;> norm_num, by simp [β]⟩
  refine ⟨miCost 1, β, hβ, (isUPS_miCost zero_le_one).indifferentToSequentialLearning,
    fun h => ?_⟩
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, toReal_miCost_experimentLaw zero_le_one,
    toReal_miCost_experimentLaw zero_le_one, one_mul, one_mul] at h1
  have h2 : mutualInformation (halfBelief : Fin 2 → ℝ) β = Real.log 2 := by
    simp [mutualInformation, relEntropy, messageProb, β, halfBelief]
  have h3 : mutualInformation (halfBelief : Fin 2 → ℝ) (twice β) = Real.log 2 := by
    simp [mutualInformation, relEntropy, messageProb, twice, sequentialExperiment, β, halfBelief,
      Fintype.sum_prod_type]
  rw [h2, h3, ENNReal.toReal_ofNat] at h1
  linarith [Real.log_pos one_lt_two]

/-! ### The posterior-separable forms -/

/-- The function `∑_{s, s'} γ s s' q s log (q s / q s')`. With `γ = α` it is `L` for total
information, and with `γ s s' = α s s' / p s` it is `D(q, p)` for WRE (Strzalecki, pp. 92-93). -/
noncomputable def logRatioSum (γ : S → S → ℝ) (q : S → ℝ) : ℝ :=
  ∑ s, ∑ s', γ s s' * (q s * Real.log (q s / q s'))

/-- `logRatioSum` is convex on the beliefs with full support. -/
theorem convexOn_logRatioSum {γ : S → S → ℝ} (hγ : ∀ s s', 0 ≤ γ s s') :
    ConvexOn ℝ {q | q ∈ beliefSet S ∧ ∀ s, 0 < q s} (logRatioSum γ) := by
  have key : ∀ x₁ y₁ x₂ y₂ a b : ℝ, 0 < x₁ → 0 < y₁ → 0 < x₂ → 0 < y₂ → 0 ≤ a → 0 ≤ b →
      a + b = 1 → (a * x₁ + b * x₂) * Real.log ((a * x₁ + b * x₂) / (a * y₁ + b * y₂)) ≤
        a * (x₁ * Real.log (x₁ / y₁)) + b * (x₂ * Real.log (x₂ / y₂)) := by
    intro x₁ y₁ x₂ y₂ a b h1 h2 h3 h4 ha hb hab
    have pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := by
      intro u v hu hv
      rcases ha.eq_or_lt with h5 | h5
      · have : b = 1 := by linarith
        rw [← h5, this, zero_mul, zero_add, one_mul]
        exact hv
      · exact add_pos_of_pos_of_nonneg (mul_pos h5 hu) (mul_nonneg hb hv.le)
    have hX := pos x₁ x₂ h1 h3
    have hY := pos y₁ y₂ h2 h4
    set X := a * x₁ + b * x₂ with hX'
    set Y := a * y₁ + b * y₂ with hY'
    have hc := div_pos hX hY
    have tang : ∀ x y : ℝ, 0 < x → 0 < y →
        x - y * (X / Y) + x * Real.log (X / Y) ≤ x * Real.log (x / y) := by
      intro x y hx hy
      have h5 := sub_le_mul_log_div hx.le (mul_pos hy hc).le
        fun h6 => absurd h6 (mul_pos hy hc).ne'
      rw [← div_div, Real.log_div (div_pos hx hy).ne' hc.ne'] at h5
      linarith
    have h5 := mul_le_mul_of_nonneg_left (tang x₁ y₁ h1 h2) ha
    have h6 := mul_le_mul_of_nonneg_left (tang x₂ y₂ h3 h4) hb
    have h7 : a * (x₁ - y₁ * (X / Y) + x₁ * Real.log (X / Y)) +
        b * (x₂ - y₂ * (X / Y) + x₂ * Real.log (X / Y)) =
          X - Y * (X / Y) + X * Real.log (X / Y) := by
      rw [hX', hY']
      ring
    rw [mul_div_cancel₀ X hY.ne', sub_self, zero_add] at h7
    linarith
  refine ⟨fun x hx y hy a b ha hb hab => ⟨convex_beliefSet S hx.1 hy.1 ha hb hab, fun s => ?_⟩,
    fun x hx y hy a b ha hb hab => ?_⟩
  · rcases ha.eq_or_lt with h5 | h5
    · have : b = 1 := by linarith
      simpa [← h5, this] using hy.2 s
    · exact add_pos_of_pos_of_nonneg (mul_pos h5 (hx.2 s)) (mul_nonneg hb (hy.2 s).le)
  · simp only [logRatioSum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (key (x s) (x s') (y s) (y s') a b (hx.2 s) (hx.2 s')
      (hy.2 s) (hy.2 s') ha hb hab) (hγ s s')
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- The expected change of `logRatioSum` is a weighted sum of relative entropies. -/
theorem logRatioSum_experiment (γ : S → S → ℝ) {p : beliefSet S} (hp : FullSupport p)
    {β : S → K → ℝ} (hβ : IsExperiment β) (hpos : ∀ s m, 0 < β s m) :
    ∑ m, messageProb (p : S → ℝ) β m * logRatioSum γ (posterior (p : S → ℝ) β m) -
      logRatioSum γ (p : S → ℝ) =
        ∑ s, ∑ s', γ s s' * ((p : S → ℝ) s * relEntropy (β s) (β s')) := by
  have hm : ∀ m, S → 0 < messageProb (p : S → ℝ) β m := fun m s =>
    Finset.sum_pos (fun s _ => mul_pos (hp s) (hpos s m)) ⟨s, Finset.mem_univ s⟩
  simp only [logRatioSum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have h1 : ∀ m, messageProb (p : S → ℝ) β m * (γ s s' * (posterior (p : S → ℝ) β m s *
      Real.log (posterior (p : S → ℝ) β m s / posterior (p : S → ℝ) β m s'))) =
        γ s s' * ((p : S → ℝ) s * (β s m * Real.log (β s m / β s' m))) +
          β s m * (γ s s' * ((p : S → ℝ) s * Real.log ((p : S → ℝ) s / (p : S → ℝ) s'))) := by
    intro m
    have h2 := messageProb_mul_posterior p.2.1 (fun s => (hβ s).1 m) s
    have h3 : posterior (p : S → ℝ) β m s / posterior (p : S → ℝ) β m s' =
        ((p : S → ℝ) s / (p : S → ℝ) s') * (β s m / β s' m) := by
      rw [posterior_eq_div (hm m s).ne', posterior_eq_div (hm m s).ne',
        div_div_div_cancel_right₀ (hm m s).ne', mul_div_mul_comm]
    rw [h3, Real.log_mul (div_pos (hp s) (hp s')).ne' (div_pos (hpos s m) (hpos s' m)).ne']
    linear_combination γ s s' * (Real.log ((p : S → ℝ) s / (p : S → ℝ) s') +
      Real.log (β s m / β s' m)) * h2
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hβ s).2, one_mul, add_sub_cancel_right,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- **The posterior-separable form of WRE** (Strzalecki, p. 92), for priors with full support and
experiments with positive probabilities: `h(β) = ∫ [D(q, p) - D(p, p)] (p ⊕ β)(dq)` with
`D(q, p) = ∑ α s s' (q s / p s) log (q s / q s')`, which is convex in `q`. -/
theorem claim_6_4_wre_ps_form (α : S → S → ℝ≥0) {p : beliefSet S} (hp : FullSupport p) :
    ConvexOn ℝ {q | q ∈ beliefSet S ∧ ∀ s, 0 < q s}
      (logRatioSum fun s s' => α s s' / (p : S → ℝ) s) ∧
    ∀ {β : S → K → ℝ}, IsExperiment β → (∀ s m, 0 < β s m) →
      weightedRelativeEntropy α β = ENNReal.ofReal
        (∑ m, messageProb (p : S → ℝ) β m *
          logRatioSum (fun s s' => α s s' / (p : S → ℝ) s) (posterior (p : S → ℝ) β m) -
            logRatioSum (fun s s' => α s s' / (p : S → ℝ) s) (p : S → ℝ)) := by
  refine ⟨convexOn_logRatioSum fun s s' => div_nonneg (α s s').2 (hp s).le,
    fun {β} hβ hpos => ?_⟩
  have hnn : ∀ s s', 0 ≤ relEntropy (β s) (β s') := fun s s' =>
    relEntropy_nonneg (hβ s) (hβ s') fun x hx => absurd hx (hpos s' x).ne'
  have h1 : ∀ s s', 0 ≤ (α s s' : ℝ) / (p : S → ℝ) s *
      ((p : S → ℝ) s * relEntropy (β s) (β s')) := fun s s' =>
    mul_nonneg (div_nonneg (α s s').2 (hp s).le) (mul_nonneg (hp s).le (hnn s s'))
  rw [logRatioSum_experiment _ hp hβ hpos, weightedRelativeEntropy,
    ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [klDivergence_of_pos (hpos s'), ← mul_assoc, div_mul_cancel₀ _ (hp s).ne',
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

omit [Fintype S] in
/-- Full information has an infinite relative entropy between two states. -/
theorem klDivergence_full {n : ℕ} (e : S ≃ Fin n) {s s' : S} (h : s ≠ s') :
    klDivergence (fullExperiment e s) (fullExperiment e s') = ⊤ := by
  refine ite_eq_right fun h1 => ?_
  have h2 := h1 (e s) (by simp [fullExperiment, certainty, h])
  simp [fullExperiment, certainty] at h2

/-- **WRE is not PS in the sense of Definition 6.9** (Strzalecki, p. 92), if a weight `α s s'` with
`s ≠ s'` is positive: the function `D` in Definition 6.9 is real-valued and continuous on the whole
simplex, so PS costs are finite, but WRE is infinite for full information. -/
theorem claim_6_4_wre_printed_false {α : S → S → ℝ≥0} {s s' : S} (hs : s ≠ s') (hα : α s s' ≠ 0)
    {c : CostFunction S} (hc : ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ)
      (hβ : IsExperiment β), c (experimentLaw p β hβ) = weightedRelativeEntropy α β) :
    ¬ IsPS c := by
  intro h
  have : Nonempty S := ⟨s⟩
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  refine h.properties.1 (experimentLaw u (fullExperiment (Fintype.equivFin S))
    (isExperiment_full _)) ?_
  rw [hc u fun _ => (uniform_mem S).2]
  refine ENNReal.sum_eq_top.2 ⟨s, Finset.mem_univ s, ENNReal.sum_eq_top.2 ⟨s', Finset.mem_univ s',
    ?_⟩⟩
  rw [klDivergence_full _ hs]
  exact ENNReal.mul_top (ENNReal.coe_ne_zero.2 hα)

/-! ### Total information -/

/-- **Total information** (Strzalecki, p. 93): `∑_{s, s'} p(s) α s s' R(β s ‖ β s')`. -/
noncomputable def totalInformation (α : S → S → ℝ≥0) (p : S → ℝ) (β : S → K → ℝ) : ℝ≥0∞ :=
  ∑ s, ∑ s', ENNReal.ofReal (p s) * (α s s' : ℝ≥0∞) * klDivergence (β s) (β s')

theorem garblingMonotone_totalInformation (α : S → S → ℝ≥0) (p : S → ℝ) :
    GarblingMonotone fun (n : ℕ) (β : S → Fin n → ℝ) => totalInformation α p β :=
  fun _ _ _ _ hβ _ h => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
    mul_le_mul' le_rfl (klDivergence_isGarbling_le hβ h s s')

/-- Total information is a well-defined cost function (Strzalecki, p. 93). -/
theorem claim_6_4_total_information (α : S → S → ℝ≥0) : ∃ c : CostFunction S,
    ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      c (experimentLaw p β hβ) = totalInformation α (p : S → ℝ) β := by
  refine ⟨fun μ => costOfExperiments (fun _ β => totalInformation α (barycenter μ) β) μ,
    fun p hp n β hβ => ?_⟩
  dsimp only
  rw [barycenter_experimentLaw]
  exact costOfExperiments_eq (garblingMonotone_totalInformation α p) hp hβ

/-- **The UPS form of total information** (Strzalecki, p. 93), for priors with full support and
experiments with positive probabilities: `L(q) = ∑ α s s' q s log (q s / q s')`, which is convex and
does not depend on the prior. -/
theorem claim_6_4_total_information_ups_form (α : S → S → ℝ≥0) :
    ConvexOn ℝ {q | q ∈ beliefSet S ∧ ∀ s, 0 < q s} (logRatioSum fun s s' => α s s') ∧
    ∀ {p : beliefSet S}, FullSupport p → ∀ {β : S → K → ℝ}, IsExperiment β →
      (∀ s m, 0 < β s m) → totalInformation α (p : S → ℝ) β = ENNReal.ofReal
        (∑ m, messageProb (p : S → ℝ) β m *
          logRatioSum (fun s s' => α s s') (posterior (p : S → ℝ) β m) -
            logRatioSum (fun s s' => α s s') (p : S → ℝ)) := by
  refine ⟨convexOn_logRatioSum fun s s' => (α s s').2, fun {p} hp {β} hβ hpos => ?_⟩
  have hnn : ∀ s s', 0 ≤ relEntropy (β s) (β s') := fun s s' =>
    relEntropy_nonneg (hβ s) (hβ s') fun x hx => absurd hx (hpos s' x).ne'
  have h1 : ∀ s s', 0 ≤ (α s s' : ℝ) * ((p : S → ℝ) s * relEntropy (β s) (β s')) := fun s s' =>
    mul_nonneg (α s s').2 (mul_nonneg (hp s).le (hnn s s'))
  rw [logRatioSum_experiment _ hp hβ hpos, totalInformation,
    ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [klDivergence_of_pos (hpos s'), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_mul (hp s).le, ENNReal.ofReal_coe_nnreal]
  ring

/-- **Total information is not UPS in the sense of Definition 6.8** (Strzalecki, p. 93), and not
even PS: it is infinite for full information. -/
theorem claim_6_4_total_information_printed_false {α : S → S → ℝ≥0} {s s' : S} (hs : s ≠ s')
    (hα : α s s' ≠ 0) {c : CostFunction S} (hc : ∀ p : beliefSet S, FullSupport p →
      ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
        c (experimentLaw p β hβ) = totalInformation α (p : S → ℝ) β) : ¬ IsPS c := by
  intro h
  have : Nonempty S := ⟨s⟩
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  refine h.properties.1 (experimentLaw u (fullExperiment (Fintype.equivFin S))
    (isExperiment_full _)) ?_
  rw [hc u fun _ => (uniform_mem S).2]
  refine ENNReal.sum_eq_top.2 ⟨s, Finset.mem_univ s, ENNReal.sum_eq_top.2 ⟨s', Finset.mem_univ s',
    ?_⟩⟩
  rw [klDivergence_full _ hs]
  exact ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (uniform_mem S).2).ne'
    (ENNReal.coe_ne_zero.2 hα))

end Strzalecki.RationalInattention
