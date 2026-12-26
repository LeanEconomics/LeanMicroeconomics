/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.Examples

/-!
# A finite exchangeable family need not be a mixture

A companion to Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 65). The book
states de Finetti's theorem for an infinite sequence `X_1, ..., X_n, ...`, and this matters: two
draws without replacement from an urn that contains one ball marked 0 and one ball marked 1 are
exchangeable, but their joint distribution is not a mixture of i.i.d. distributions, and they are
not the first two terms of any infinite exchangeable sequence of 0-1 variables. Their covariance is
`-1/4`, while in an infinite exchangeable sequence it is never negative.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory

/-- The order in which the two balls are drawn: the state `true` means that the ball marked 1 comes
first. The two orders have the same probability. -/
noncomputable abbrev urnMeasure : Measure Bool := bernoulliMeasure true false oneHalf

/-- The marks of the two balls drawn without replacement. -/
def urnDraw (i : Fin 2) (b : Bool) : ℝ := if i = 0 then (if b then 1 else 0) else
  (if b then 0 else 1)

/-- The law of the two draws: `(1, 0)` and `(0, 1)` with probability `1/2` each. -/
theorem urnDraw_law :
    urnMeasure.map (fun b i => urnDraw i b) =
      bernoulliMeasure (fun i => urnDraw i true) (fun i => urnDraw i false) oneHalf :=
  map_bernoulliMeasure' true false (measurable_of_countable _) oneHalf

/-- Two draws without replacement are **exchangeable**. -/
theorem claim_6_3_3_urn_exchangeable : ExchangeableFin urnDraw urnMeasure := by
  intro σ
  have h1 : urnMeasure.map (fun b i => urnDraw (σ i) b) =
      bernoulliMeasure (fun i => urnDraw (σ i) true) (fun i => urnDraw (σ i) false) oneHalf :=
    map_bernoulliMeasure' true false (measurable_of_countable _) oneHalf
  rw [h1, urnDraw_law]
  have hhalf : unitInterval.symm oneHalf = oneHalf := by
    refine Subtype.ext ?_
    simp only [oneHalf, unitInterval.coe_symm_eq]
    norm_num
  have hσ : (∀ i, σ i = i) ∨ (∀ i, σ i = 1 - i) := by
    clear h1
    revert σ
    decide
  rcases hσ with h | h
  · simp_rw [h]
  · simp_rw [h, bernoulliMeasure_def, hhalf]
    rw [add_comm]
    congr 3 <;> funext i <;> fin_cases i <;> simp [urnDraw]

/-- The two draws are never equal: the pairs `(1, 1)` and `(0, 0)` have probability zero. -/
theorem urnDraw_pair_zero :
    (urnMeasure.map (fun b i => urnDraw i b)).real {x | x 0 = 1 ∧ x 1 = 1} = 0 ∧
      (urnMeasure.map (fun b i => urnDraw i b)).real {x | x 0 = 0 ∧ x 1 = 0} = 0 := by
  have hm : ∀ c : ℝ, MeasurableSet {x : Fin 2 → ℝ | x 0 = c ∧ x 1 = c} := fun c =>
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
  constructor <;> rw [urnDraw_law] <;>
    exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ (hm _) (by simp [urnDraw])
      (by simp [urnDraw])

/-- **A finite exchangeable family need not be a mixture of i.i.d. families**: no probability `μ`
on `[0, 1]` gives the two draws without replacement as the first two of a mixture of Bernoulli
sequences. -/
theorem claim_6_3_3_urn_not_mixture :
    ¬ ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      urnMeasure.map (fun b i => urnDraw i b) =
        (coinMixture μ).map (fun x (i : Fin 2) => x i) := by
  rintro ⟨μ, hμ, h⟩
  obtain ⟨h1, h0⟩ := urnDraw_pair_zero
  have hm : ∀ c : ℝ, MeasurableSet {x : Fin 2 → ℝ | x 0 = c ∧ x 1 = c} := fun c =>
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
  rw [h, map_measureReal_apply (by fun_prop) (hm _)] at h1 h0
  obtain ⟨g0, -, -, g1, -⟩ := pair_table (P := coinMixture μ) (X := fun i x => x i)
    (fun i => measurable_pi_apply i) (μ := μ) Measure.map_id (zero_ne_one (α := ℕ))
  have e1 : ∫ p : unitInterval, (p : ℝ) ^ 2 ∂μ = 0 := g1.symm.trans h1
  have e0 : ∫ p : unitInterval, (1 - p : ℝ) ^ 2 ∂μ = 0 := g0.symm.trans h0
  have i1 : Integrable (fun p : unitInterval => (p : ℝ) ^ 2) μ :=
    (by fun_prop : Continuous fun p : unitInterval => (p : ℝ) ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i0 : Integrable (fun p : unitInterval => (1 - p : ℝ) ^ 2) μ :=
    (by fun_prop : Continuous fun p : unitInterval =>
      (1 - p : ℝ) ^ 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ _p : unitInterval, (1 / 2 : ℝ) ∂μ ≤
      ∫ p : unitInterval, ((p : ℝ) ^ 2 + (1 - p) ^ 2) ∂μ :=
    integral_mono (integrable_const _) (i1.add i0) fun p => by
      simp only
      nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  rw [integral_add i1 i0, e1, e0] at h2
  norm_num at h2

/-- The two draws without replacement are not the first two terms of any infinite exchangeable
sequence of 0-1 variables. -/
theorem claim_6_3_3_urn_not_extendable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    P.map (fun ω (i : Fin 2) => X i ω) ≠ urnMeasure.map (fun b i => urnDraw i b) := by
  intro heq
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  refine claim_6_3_3_urn_not_mixture ⟨μ, hμ, ?_⟩
  rw [← heq, ← hlaw, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The covariance of the two draws without replacement is `-1/4`: it is negative, which is
impossible for two variables of an infinite exchangeable sequence. -/
theorem claim_6_3_3_urn_covariance : cov[urnDraw 0, urnDraw 1; urnMeasure] = -(1 / 4) := by
  have hL : ∀ i, MemLp (urnDraw i) 2 urnMeasure := fun i =>
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by
        fin_cases i <;> cases b <;> simp [urnDraw])
  rw [covariance_eq_sub (hL 0) (hL 1)]
  simp only [urnMeasure, integral_bernoulliMeasure, Pi.mul_apply, urnDraw, oneHalf]
  norm_num

end Gilboa.Exchangeability
