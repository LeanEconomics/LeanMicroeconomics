/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.PerceptionThurstone
import StrzaleckiCitedResults.BayesConsistency

/-!
# Information and randomness of choice: examples

Strzalecki, *Stochastic Choice Theory*, Section 5.3.4 (pp. 78-79).

* The Normal-Normal model of perception: the probability of the correct choice increases to one as
  the noise vanishes (`claim_5_3_less_noise`, `claim_5_3_no_noise`), but the average choice is
  always half-half (`claim_5_3_average_choice`).
* Example 5.22: more information makes the average choice less random.
* Example 5.24: a lender's approvals reveal the distribution of the lender's posteriors.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory Filter

/-! ### The Normal-Normal model -/

/-- **Less noise leads to less stochastic choice** (Strzalecki, p. 78): if the left weight is
larger, `d = γ(s(l)) - γ(s(r)) > 0`, then the probability `Φ(d / (√2 σ))` of choosing the left
object, see `claim_5_2_thurstone`, is strictly decreasing in the noise `σ`. -/
theorem claim_5_3_less_noise {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun σ : ℝ => normalCDF (d / (√2 * σ))) (Set.Ioi 0) := by
  intro σ hσ σ' _ h
  have hσ0 : (0 : ℝ) < σ := hσ
  have h2 : (0 : ℝ) < √2 := by positivity
  exact strictMono_normalCDF (div_lt_div_of_pos_left hd (mul_pos h2 hσ0)
    (mul_lt_mul_of_pos_left h h2))

/-- **As the noise vanishes the choice becomes deterministic** (Strzalecki, p. 78): the probability
`Φ(d / (√2 σ))` of choosing the heavier object converges to one as `σ → 0`. -/
theorem claim_5_3_no_noise {d : ℝ} (hd : 0 < d) :
    Tendsto (fun σ : ℝ => normalCDF (d / (√2 * σ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 : Tendsto normalCDF atTop (nhds 1) := by
    have h2 := ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)
    exact h2.congr fun t => (normalCDF_eq_cdf t).symm
  refine h1.comp ?_
  have h3 : ∀ σ : ℝ, d / (√2 * σ) = d / √2 * σ⁻¹ := fun σ => by
    rw [div_mul_eq_div_div, div_eq_mul_inv (d / √2)]
  simp only [h3]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)

/-- **The average choice is half-half however informative the signal is** (Strzalecki, p. 78): if
the states in which the left and in which the right object is heavier, by the same `d`, are equally
likely, an analyst who does not observe the state sees the left object chosen with probability one
half. -/
theorem claim_5_3_average_choice (d σ : ℝ) :
    1 / 2 * normalCDF (d / (√2 * σ)) + 1 / 2 * normalCDF (-d / (√2 * σ)) = 1 / 2 := by
  rw [neg_div, normalCDF_neg]
  ring

/-! ### Example 5.22 -/

variable {S M : Type*} [Fintype S]

/-- The experiment that reveals the cell `c s` of the state `s` in a partition. -/
def partitionExperiment [DecidableEq M] (c : S → M) (s : S) (m : M) : ℝ :=
  if c s = m then 1 else 0

omit [Fintype S] in
theorem isExperiment_partition [DecidableEq M] [Fintype M] (c : S → M) :
    IsExperiment (partitionExperiment c) := fun s => ⟨fun m => by
  rw [partitionExperiment]
  split_ifs <;> norm_num, by simp [partitionExperiment]⟩

open Classical in
/-- The probability, for an analyst who does not observe the state, of a message after which the act
`x` is strictly better than the act `y`. -/
noncomputable def averageStrict [Fintype M] {X : Type*} (p : S → ℝ) (β : S → M → ℝ)
    (v : X → S → ℝ) (x y : X) : ℝ :=
  ∑ m with expectedUtility v (posterior p β m) y < expectedUtility v (posterior p β m) x,
    messageProb p β m

/-- Expected utilities at a posterior are compared with the joint probabilities. -/
theorem expectedUtility_posterior_lt {X : Type*} {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) {β : S → M → ℝ}
    {m : M} (hβ : ∀ s, 0 ≤ β s m) (h : 0 < messageProb p β m) (v : X → S → ℝ) (x y : X) :
    expectedUtility v (posterior p β m) y < expectedUtility v (posterior p β m) x ↔
      ∑ s, p s * β s m * v y s < ∑ s, p s * β s m * v x s := by
  have e : ∀ z, ∑ s, p s * β s m * v z s =
      messageProb p β m * expectedUtility v (posterior p β m) z := fun z => by
    rw [expectedUtility, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, messageProb_mul_posterior hp hβ s]
  rw [e, e]
  exact (mul_lt_mul_iff_right₀ h).symm

/-- The prior `(.49, .01, .01, .49)` of Example 5.22. -/
noncomputable def priorExample : Fin 4 → ℝ := ![49 / 100, 1 / 100, 1 / 100, 49 / 100]

/-- Table 5.1: the payoffs of the acts `f` (index `0`) and `g` (index `1`). -/
def payoffExample : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, 1], ![0, 1, 50, 0]]

theorem priorExample_mem : priorExample ∈ beliefSet (Fin 4) := by
  refine ⟨fun s => ?_, ?_⟩
  · fin_cases s <;> simp [priorExample] <;> norm_num
  · simp only [priorExample, Fin.sum_univ_four, Matrix.cons_val]
    norm_num

/-- **Example 5.22** (Strzalecki, p. 78): the first experiment reveals whether the state is in
`{s₁, s₂}` or in `{s₃, s₄}`, the second one reveals the state. For an analyst who does not observe
the state, `f` and `g` are chosen with the probabilities `(.5, .5)` in the first case and
`(.98, .02)` in the second one. There are no ties: the act that is counted is strictly better. -/
theorem example_5_22 :
    averageStrict priorExample (partitionExperiment ![(0 : Fin 2), 0, 1, 1]) payoffExample 0 1 =
      1 / 2 ∧
    averageStrict priorExample (partitionExperiment ![(0 : Fin 2), 0, 1, 1]) payoffExample 1 0 =
      1 / 2 ∧
    averageStrict priorExample (partitionExperiment (id : Fin 4 → Fin 4)) payoffExample 0 1 =
      98 / 100 ∧
    averageStrict priorExample (partitionExperiment (id : Fin 4 → Fin 4)) payoffExample 1 0 =
      2 / 100 := by
  classical
  have h1 : ∀ m : Fin 2, messageProb priorExample
      (partitionExperiment ![(0 : Fin 2), 0, 1, 1]) m = 1 / 2 := by
    intro m
    fin_cases m <;> simp [messageProb, priorExample, partitionExperiment, Fin.sum_univ_four] <;>
      norm_num
  have h2 : ∀ m : Fin 4, messageProb priorExample
      (partitionExperiment (id : Fin 4 → Fin 4)) m = priorExample m := by
    intro m
    simp [messageProb, partitionExperiment]
  have hpos : ∀ m, 0 < priorExample m := by
    intro m
    fin_cases m <;> simp [priorExample]
  have c1 := fun (m : Fin 2) (x y : Fin 2) => expectedUtility_posterior_lt priorExample_mem.1
    (fun s => (isExperiment_partition ![(0 : Fin 2), 0, 1, 1] s).1 m)
    (by rw [h1]; norm_num) payoffExample x y
  have c2 := fun (m : Fin 4) (x y : Fin 2) => expectedUtility_posterior_lt priorExample_mem.1
    (fun s => (isExperiment_partition (id : Fin 4 → Fin 4) s).1 m)
    (by rw [h2]; exact hpos m) payoffExample x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [averageStrict, c1, h1, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num
  · simp only [averageStrict, c1, h1, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num
  · simp only [averageStrict, c2, h2, Finset.sum_filter, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num
  · simp only [averageStrict, c2, h2, Finset.sum_filter, Fin.sum_univ_four]
    simp [priorExample, payoffExample, partitionExperiment]
    norm_num

/-! ### Example 5.24 -/

/-- **Representations modulo ties exist for an arbitrary set of prizes**: ties are broken with equal
probabilities. (The axioms are not claimed for this rule.) -/
theorem exists_aaRep {Z : Type*} {v : Z → ℝ} (hv : ∃ x y, v x < v y) (μ : Measure (beliefSet S))
    [hμ : IsProbabilityMeasure μ] : ∃ ρ : SCF (Act S Z), AARep v μ ρ := by
  classical
  let τ : SCF (Act S Z) :=
    { P := fun A f => if f ∈ A then (A.card : ℝ)⁻¹ else 0
      nonneg := fun A f => by
        split_ifs
        exacts [by positivity, le_rfl]
      eq_zero := fun A f hf => ite_eq_right hf
      sum_eq_one := fun A hA => by
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne') }
  let ρ : SCF (Act S Z) :=
    { P := fun A f => ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ
      nonneg := fun A f => integral_nonneg fun q => τ.nonneg _ _
      eq_zero := fun A f hf => by
        have h1 : ∀ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f = 0 := fun q =>
          τ.eq_zero _ _ fun h => hf (mem_maximizers.1 h).1
        simp only [h1, integral_zero]
      sum_eq_one := fun A hA => by
        rw [← integral_finsetSum _ fun f _ => integrable_tie v μ τ A f]
        have h1 : ∀ q : beliefSet S, ∑ f ∈ A, τ.P (maximizers (aaValue v q) A) f = 1 :=
          fun q => by
            rw [← τ.sum_eq_one _ (maximizers_nonempty (aaValue v q) hA)]
            exact (Finset.sum_subset (fun f hf => (mem_maximizers.1 hf).1)
              fun f _ hf => τ.eq_zero _ _ hf).symm
        simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one] }
  refine ⟨ρ, hμ, hv, fun A f hf => ?_, fun A f hf => ?_⟩
  · change _ ≤ ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ
    have hm := (isOpen_uniqueBestBeliefs v A f).measurableSet
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const 1).indicator hm) (integrable_tie v μ τ A f) fun q => ?_
    by_cases hq : q ∈ uniqueBestBeliefs v A f
    · have e : maximizers (aaValue v q) A = {f} := by
        ext g
        rw [mem_maximizers_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, h2⟩
          by_contra hne
          exact absurd (h2 f hf) (not_le.2 (hq g hg hne))
        · rintro rfl
          exact ⟨hf, uniqueBest_subset v A g hq⟩
      have h1 := τ.sum_eq_one {f} ⟨f, Finset.mem_singleton_self f⟩
      rw [Finset.sum_singleton] at h1
      simp only [Set.indicator_of_mem hq, e, h1, Pi.one_apply, le_refl]
    · simp only [Set.indicator_of_notMem hq]
      exact τ.nonneg _ _
  · change ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ ≤ _
    have hm := (isClosed_bestBeliefs v A f).measurableSet
    rw [← integral_indicator_one hm]
    refine integral_mono (integrable_tie v μ τ A f) ((integrable_const 1).indicator hm) fun q => ?_
    by_cases hq : q ∈ bestBeliefs v A f
    · simp only [Set.indicator_of_mem hq, Pi.one_apply]
      exact actProb_le_one τ (mem_maximizers_iff.2 ⟨hf, hq⟩)
    · simp only [Set.indicator_of_notMem hq]
      exact (τ.eq_zero _ _ fun h => hq (mem_maximizers_iff.1 h).2).le

/-- Approving the loan in Example 5.24: the payoff is one without default (state `0`) and zero with
default (state `1`). -/
noncomputable def approveAct : Act (Fin 2) ℝ := ![pointMass 1, pointMass 0]

/-- Declining the loan in Example 5.24: the payoff is `1 - α` in both states. -/
noncomputable def declineAct (α : ℝ) : Act (Fin 2) ℝ := constAct (Fin 2) (pointMass (1 - α))

/-- **The lender approves iff the probability of no default is at least `1 - α`** (Strzalecki,
p. 79). The lender is risk neutral, `v(x) = x`. -/
theorem example_5_24_threshold (q : beliefSet (Fin 2)) (α : ℝ) :
    aaValue id q approveAct - aaValue id q (declineAct α) = q.1 0 - (1 - α) := by
  rw [declineAct, aaValue_const id q.2.2, EU_pointMass, aaValue, Fin.sum_univ_two]
  simp [approveAct, EU_pointMass]

theorem approveAct_ne (α : ℝ) : approveAct ≠ declineAct α := fun h => by
  have h0 : pointMass (1 : ℝ) = pointMass (1 - α) := congrFun h 0
  have h1 : pointMass (0 : ℝ) = pointMass (1 - α) := congrFun h 1
  exact one_ne_zero (pointMass_injective (h0.trans h1.symm))

open Classical in
/-- **Example 5.24, the approval probability** (Strzalecki, p. 79): the lender with the information
`μ` approves with the probability `μ{q : q(0) ≥ 1 - α}`, up to ties `q(0) = 1 - α`. -/
theorem example_5_24 {μ : Measure (beliefSet (Fin 2))} {ρ : SCF (Act (Fin 2) ℝ)}
    (h : AARep id μ ρ) (α : ℝ) :
    μ.real {q | 1 - α < q.1 0} ≤ ρ.P {approveAct, declineAct α} approveAct ∧
      ρ.P {approveAct, declineAct α} approveAct ≤ μ.real {q | 1 - α ≤ q.1 0} := by
  have := h.prob
  have hf : approveAct ∈ ({approveAct, declineAct α} : Finset (Act (Fin 2) ℝ)) := by simp
  refine ⟨le_trans (measureReal_mono ?_) (h.lower _ _ hf),
    (h.upper _ _ hf).trans (measureReal_mono ?_)⟩
  · intro q hq g hg hne
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hg, ← sub_pos, example_5_24_threshold]
      exact sub_pos.2 hq
  · intro q hq
    have h1 := sub_nonneg.2 (hq (declineAct α) (by simp))
    rw [example_5_24_threshold] at h1
    exact sub_nonneg.1 h1

open Classical in
/-- **Example 5.24, identification** (Strzalecki, p. 79): if the regulator can vary `α` in `[0, 1]`,
the approval probabilities determine the distribution `μ` of the lender's posteriors. -/
theorem example_5_24_identification {μ μ' : Measure (beliefSet (Fin 2))}
    {ρ ρ' : SCF (Act (Fin 2) ℝ)} (h : AARep id μ ρ) (h' : AARep id μ' ρ')
    (he : ∀ α ∈ Set.Icc (0 : ℝ) 1, ρ.P {approveAct, declineAct α} approveAct =
      ρ'.P {approveAct, declineAct α} approveAct) : μ = μ' := by
  have := h.prob
  have := h'.prob
  have := compactSpace_beliefSet (S := Fin 2)
  have hc : Continuous fun q : beliefSet (Fin 2) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hinj : Function.Injective fun q : beliefSet (Fin 2) => q.1 0 := by
    intro q r hqr
    have h1 := q.2.2
    have h2 := r.2.2
    rw [Fin.sum_univ_two] at h1 h2
    have h3 : q.1 0 = r.1 0 := hqr
    refine Subtype.ext (funext fun s => ?_)
    fin_cases s
    · exact h3
    · change q.1 1 = r.1 1
      linarith
  have key : ∀ {ν ν' : Measure (beliefSet (Fin 2))} {σ σ' : SCF (Act (Fin 2) ℝ)},
      AARep id ν σ → AARep id ν' σ' → (∀ α ∈ Set.Icc (0 : ℝ) 1,
        σ.P {approveAct, declineAct α} approveAct = σ'.P {approveAct, declineAct α} approveAct) →
      ∀ c, (ν.map fun q => q.1 0) (Set.Ioi c) ≤ (ν'.map fun q => q.1 0) (Set.Ici c) := by
    intro ν ν' σ σ' hν hν' hσ c
    have := hν.prob
    have := hν'.prob
    rw [Measure.map_apply hc.measurable measurableSet_Ioi,
      Measure.map_apply hc.measurable measurableSet_Ici]
    by_cases h0 : c < 0
    · have e : (fun q : beliefSet (Fin 2) => q.1 0) ⁻¹' Set.Ici c = Set.univ :=
        Set.eq_univ_of_forall fun q => h0.le.trans (q.2.1 0)
      rw [e, measure_univ]
      exact prob_le_one
    by_cases h1 : 1 < c
    · have e : (fun q : beliefSet (Fin 2) => q.1 0) ⁻¹' Set.Ioi c = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq =>
          absurd (lt_trans h1 hq) (not_lt.2 (beliefSet_le_one q.2 0))
      rw [e, measure_empty]
      exact zero_le
    have h2 := (example_5_24 hν (1 - c)).1
    have h3 := (example_5_24 hν' (1 - c)).2
    rw [hσ (1 - c) ⟨by linarith, by linarith⟩] at h2
    simp only [sub_sub_cancel] at h2 h3
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h2.trans h3)
  refine (hc.isClosedEmbedding hinj).measurableEmbedding.map_injective ?_
  have := Measure.isFiniteMeasure_map μ fun q : beliefSet (Fin 2) => q.1 0
  have := Measure.isFiniteMeasure_map μ' fun q : beliefSet (Fin 2) => q.1 0
  exact Measure.ext_of_Ici _ _ fun c => le_antisymm (measure_Ici_le_of_Ioi (key h h' he) c)
    (measure_Ici_le_of_Ioi (key h' h fun α hα => (he α hα).symm) c)

end Strzalecki.CitedResults
