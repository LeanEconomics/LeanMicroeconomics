/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.IndependentTypes
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Revenue equivalence with independent types

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 6.2 (p. 117): with
independent types, convex type sets and convex utilities the interim decision rules determine the
interim payments up to a constant for each agent.

* `proposition_6_2_printed_false`: false as printed, for the same reason as Proposition 5.8: a
  convex function on a convex set can jump at the boundary. In the counterexample the two types at
  which the payment differences differ both have positive probability.
* `proposition_6_2`: true if `uᵢ(a, ·)` is also continuous on `Θᵢ`. Continuity along the line
  segments in `Θᵢ` is enough (`proposition_6_2_lineSegments`), and so is continuity along these
  segments of the interim expected utilities (`proposition_6_2_segment`).
* `proposition_6_2_instance`: the hypotheses hold for two agents, a divisible good and types that
  are uniform on `[0, 1]`.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open IncentiveCompatibility
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι A : Type*} [DecidableEq ι] [MeasurableSpace A] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] {S : (i : ι) → Set (E i)}
  [∀ i, MeasurableSpace (S i)] {μ : Measure ((i : ι) → S i)}
  {β : (i : ι) → S i → Measure (Others (fun i => S i) i)} {u : (i : ι) → A → E i → ℝ}

/-- **Proposition 6.2** (Börgers, p. 117), corrected, in the form with the weakest continuity
assumption. Types are independent, `Θᵢ = S i` is a convex subset of a real vector space, `uᵢ(a, ·)`
is convex on it, and for every report the interim expected utility is continuous in the type along
each segment in `Θᵢ`. If two Bayesian incentive-compatible mechanisms have the same interim decision
rules, their interim payments differ by a constant for each agent. -/
theorem proposition_6_2_segment (hI : TypesIndependent μ β)
    (hS : ∀ i, Convex ℝ (S i)) (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    {q q' : ((i : ι) → S i) → A} {t t' : ι → ((i : ι) → S i) → ℝ}
    (hcont : ∀ i r, ∀ x ∈ S i, ∀ y ∈ S i, ContinuousOn (fun s : ℝ =>
      ∫ o, u i (q (glue i r o)) (AffineMap.lineMap x y s) ∂β i r) (Set.Icc 0 1))
    (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q)
    (hq' : IsRegularRule β (fun i a (x : S i) => u i a x) q')
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (hB : IsBIC β (fun i a (x : S i) => u i a x) q t)
    (hB' : IsBIC β (fun i a (x : S i) => u i a x) q' t')
    (hQ : ∀ i r, interimDecision β q' i r r = interimDecision β q i r r) (i : ι) :
    ∃ τ : ℝ, ∀ x, interimPayment β t' i x x = interimPayment β t i x x + τ := by
  let U : S i → E i → ℝ := fun r x => ∫ o, u i (q (glue i r o)) x ∂β i r
  have hU : ∀ r (x : S i), lotteryUtility (fun i a (x : S i) => u i a x) i
      (interimDecision β q i r r) x = U r x := fun r x => lotteryUtility_interimDecision hq i r x r
  have h1 : IsIncentiveCompatible (fun r (x : S i) => U r x) id
      (fun r => interimPayment β t i r r) := by
    intro x r
    have := (isBIC_iff_interim hI hq ht).1 hB i x r
    simp only [hU] at this
    exact this
  have h2 : IsIncentiveCompatible (fun r (x : S i) => U r x) id
      (fun r => interimPayment β t' i r r) := by
    intro x r
    have := (isBIC_iff_interim hI hq' ht').1 hB' i x r
    simp only [hQ, hU] at this
    exact this
  have hUc : ∀ r, ConvexOn ℝ (S i) (U r) := by
    intro r
    refine ⟨hS i, fun x hx y hy a b ha hb hab => ?_⟩
    have ix : Integrable (fun o => u i (q (glue i r o)) x) (β i r) := by
      have := hq.integrable i ⟨x, hx⟩ r
      rwa [hI.belief_eq i _ r] at this
    have iy : Integrable (fun o => u i (q (glue i r o)) y) (β i r) := by
      have := hq.integrable i ⟨y, hy⟩ r
      rwa [hI.belief_eq i _ r] at this
    have iz : Integrable (fun o => u i (q (glue i r o)) (a • x + b • y)) (β i r) := by
      have := hq.integrable i ⟨_, hS i hx hy ha hb hab⟩ r
      rwa [hI.belief_eq i _ r] at this
    change ∫ o, u i (q (glue i r o)) (a • x + b • y) ∂β i r ≤ _
    refine (integral_mono iz ((ix.const_mul a).add (iy.const_mul b))
      fun o => (hconv i (q (glue i r o))).2 hx hy ha hb hab).trans_eq ?_
    simp only [Pi.add_apply, smul_eq_mul, U]
    rw [integral_add (ix.const_mul a) (iy.const_mul b), integral_const_mul, integral_const_mul]
  exact (proposition_5_8_segment (hS i) hUc (hcont i) h1 _).1 h2

/-- A convex function on `[0, 1]` is bounded by its values at three points. -/
theorem convexOn_Icc_abs_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : |f s| ≤ 2 * (|f 0| + |f (1 / 2)| + |f 1|) := by
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a0 := abs_nonneg (f 0)
  have a1 := abs_nonneg (f 1)
  have ah := abs_nonneg (f (1 / 2))
  have b0 := le_abs_self (f 0)
  have b1 := le_abs_self (f 1)
  have bh := neg_abs_le (f (1 / 2))
  obtain ⟨h0, h1⟩ := hs
  have hup : f s ≤ (1 - s) * f 0 + s * f 1 := by
    have := hf.2 m0 m1 (sub_nonneg.2 h1) h0 (by ring)
    simpa using this
  rw [abs_le]
  constructor
  · rcases le_total s (1 / 2) with h | h
    · have hd : 0 < 1 - s := by linarith
      have h2 := hf.2 ⟨h0, h1⟩ m1
        (show (0 : ℝ) ≤ 1 / 2 / (1 - s) by positivity)
        (show (0 : ℝ) ≤ (1 / 2 - s) / (1 - s) from div_nonneg (by linarith) hd.le)
        (by field_simp; ring)
      have e : (1 / 2 / (1 - s)) • s + ((1 / 2 - s) / (1 - s)) • (1 : ℝ) = 1 / 2 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e] at h2
      simp only [smul_eq_mul] at h2
      have h3 : (1 - s) * f (1 / 2) ≤ 1 / 2 * f s + (1 / 2 - s) * f 1 := by
        have := mul_le_mul_of_nonneg_left h2 hd.le
        refine this.trans_eq ?_
        field_simp
      nlinarith
    · have hd : 0 < s := by linarith
      have h2 := hf.2 ⟨h0, h1⟩ m0
        (show (0 : ℝ) ≤ 1 / 2 / s by positivity)
        (show (0 : ℝ) ≤ (s - 1 / 2) / s from div_nonneg (by linarith) hd.le)
        (by field_simp; ring)
      have e : (1 / 2 / s) • s + ((s - 1 / 2) / s) • (0 : ℝ) = 1 / 2 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e] at h2
      simp only [smul_eq_mul] at h2
      have h3 : s * f (1 / 2) ≤ 1 / 2 * f s + (s - 1 / 2) * f 0 := by
        have := mul_le_mul_of_nonneg_left h2 hd.le
        refine this.trans_eq ?_
        field_simp
      nlinarith
  · nlinarith

/-- If all utilities `uᵢ(a, ·)` are convex and continuous along the segments in `Θᵢ`, so is the
interim expected utility of every report. -/
theorem interim_continuousOn_segment (hI : TypesIndependent μ β) (hS : ∀ i, Convex ℝ (S i))
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun s : ℝ => u i a (AffineMap.lineMap x y s)) (Set.Icc 0 1))
    {q : ((i : ι) → S i) → A} (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q) (i : ι)
    (r : S i) {x y : E i} (hx : x ∈ S i) (hy : y ∈ S i) : ContinuousOn (fun s : ℝ =>
      ∫ o, u i (q (glue i r o)) (AffineMap.lineMap x y s) ∂β i r) (Set.Icc 0 1) := by
  have hi : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun o => u i (q (glue i r o)) (AffineMap.lineMap x y s)) (β i r) := by
    intro s hs
    have := hq.integrable i ⟨_, (hS i).lineMap_mem hx hy hs⟩ r
    rwa [hI.belief_eq i _ r] at this
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine continuousOn_of_dominated (bound := fun o =>
    2 * (|u i (q (glue i r o)) (AffineMap.lineMap x y (0 : ℝ))| +
      |u i (q (glue i r o)) (AffineMap.lineMap x y (1 / 2 : ℝ))| +
      |u i (q (glue i r o)) (AffineMap.lineMap x y (1 : ℝ))|))
    (fun s hs => (hi s hs).aestronglyMeasurable)
    (fun s hs => Filter.Eventually.of_forall fun o => ?_)
    ((((hi 0 m0).abs.add (hi _ mh).abs).add (hi 1 m1).abs).const_mul 2)
    (Filter.Eventually.of_forall fun o => hcont i _ x hx y hy)
  exact convexOn_Icc_abs_le (revenue_convexOn_segment (hS i) (hconv i _) ⟨x, hx⟩ ⟨y, hy⟩) hs

/-- **Proposition 6.2** (Börgers, p. 117), corrected: utilities are convex in the type and
continuous along each line segment in the convex set of types. -/
theorem proposition_6_2_lineSegments (hI : TypesIndependent μ β)
    (hS : ∀ i, Convex ℝ (S i)) (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a))
    (hcont : ∀ i a, ∀ x ∈ S i, ∀ y ∈ S i,
      ContinuousOn (fun s : ℝ => u i a (AffineMap.lineMap x y s)) (Set.Icc 0 1))
    {q q' : ((i : ι) → S i) → A} {t t' : ι → ((i : ι) → S i) → ℝ}
    (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q)
    (hq' : IsRegularRule β (fun i a (x : S i) => u i a x) q')
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (hB : IsBIC β (fun i a (x : S i) => u i a x) q t)
    (hB' : IsBIC β (fun i a (x : S i) => u i a x) q' t')
    (hQ : ∀ i r, interimDecision β q' i r r = interimDecision β q i r r) (i : ι) :
    ∃ τ : ℝ, ∀ x, interimPayment β t' i x x = interimPayment β t i x x + τ :=
  proposition_6_2_segment hI hS hconv
    (fun i r _ hx _ hy => interim_continuousOn_segment hI hS hconv hcont hq i r hx hy)
    hq hq' ht ht' hB hB' hQ i

/-- **Proposition 6.2** (Börgers, p. 117), corrected. Types are independent, each `Θᵢ` is a convex
subset of a finite-dimensional Euclidean space, and each `uᵢ(a, ·)` is convex and *continuous* on
`Θᵢ`. If two Bayesian incentive-compatible mechanisms have the same interim decision rules, then for
every agent the interim expected payments differ by a constant. The book omits continuity. -/
theorem proposition_6_2 {n : ι → ℕ} {S : (i : ι) → Set (EuclideanSpace ℝ (Fin (n i)))}
    {μ : Measure ((i : ι) → S i)} {β : (i : ι) → S i → Measure (Others (fun i => S i) i)}
    {u : (i : ι) → A → EuclideanSpace ℝ (Fin (n i)) → ℝ} (_hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (hS : ∀ i, Convex ℝ (S i))
    (hconv : ∀ i a, ConvexOn ℝ (S i) (u i a)) (hcont : ∀ i a, ContinuousOn (u i a) (S i))
    {q q' : ((i : ι) → S i) → A} {t t' : ι → ((i : ι) → S i) → ℝ}
    (hq : IsRegularRule β (fun i a (x : S i) => u i a x) q)
    (hq' : IsRegularRule β (fun i a (x : S i) => u i a x) q')
    (ht : HasInterimPayments β t) (ht' : HasInterimPayments β t')
    (hB : IsBIC β (fun i a (x : S i) => u i a x) q t)
    (hB' : IsBIC β (fun i a (x : S i) => u i a x) q' t')
    (hQ : ∀ i r, interimDecision β q' i r r = interimDecision β q i r r) :
    ∀ i, ∃ τ : ℝ, ∀ x, interimPayment β t' i x x = interimPayment β t i x x + τ :=
  proposition_6_2_lineSegments hI hS hconv
    (fun i a _ hx _ hy => (hcont i a).comp AffineMap.lineMap_continuous.continuousOn
      fun _ hr => (hS i).lineMap_mem hx hy hr) hq hq' ht ht' hB hB' hQ

/-! ## The printed statement fails -/

/-- The distribution of each type in the counterexample: the types `0` and `1` of `[0, 1]` have
probability one half each. -/
noncomputable def endpointLaw : Measure (Set.Icc (0 : ℝ) 1) :=
  (2 : ENNReal)⁻¹ • Measure.dirac ⟨0, le_rfl, zero_le_one⟩ +
    (2 : ENNReal)⁻¹ • Measure.dirac ⟨1, zero_le_one, le_rfl⟩

theorem isProbabilityMeasure_endpointLaw : IsProbabilityMeasure endpointLaw :=
  ⟨by simp [endpointLaw, ENNReal.inv_two_add_inv_two]⟩

/-- Utilities of the counterexample: agent `0` has the convex utility that jumps at the type `1`,
agent `1` is indifferent. -/
noncomputable def twoAgentJump (i : Fin 2) (a : Bool) (x : ℝ) : ℝ :=
  if i = 0 then revenueJumpUtility a x else 0

/-- Payments of the counterexample: agent `0` pays `c` if the type is `1`. -/
noncomputable def twoAgentJumpPayment (c : ℝ) (i : Fin 2) (θ : Fin 2 → Set.Icc (0 : ℝ) 1) : ℝ :=
  if i = 0 ∧ 1 ≤ (θ 0 : ℝ) then c else 0

/-- **Proposition 6.2** (Börgers, p. 117) is false as printed. Two agents have independent types in
the convex set `[0, 1]` and utilities that are convex in the type. There are two Bayesian
incentive-compatible mechanisms with the same decision rule for which the interim payments of agent
`0` are equal at the type `0` and differ by one at the type `1`; both types have positive
probability. -/
theorem proposition_6_2_printed_false :
    ∃ (μ : Measure (Fin 2 → Set.Icc (0 : ℝ) 1))
      (β : (i : Fin 2) → Set.Icc (0 : ℝ) 1 → Measure (Others (fun _ => Set.Icc (0 : ℝ) 1) i))
      (u : Fin 2 → Bool → ℝ → ℝ) (q : (Fin 2 → Set.Icc (0 : ℝ) 1) → Bool)
      (t t' : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ),
      IsProbabilityMeasure μ ∧ IsConditional μ β ∧ TypesIndependent μ β ∧
      (∀ i a, ConvexOn ℝ (Set.Icc 0 1) (u i a)) ∧
      IsRegularRule β (fun i a (x : Set.Icc (0 : ℝ) 1) => u i a x) q ∧
      HasInterimPayments β t ∧ HasInterimPayments β t' ∧
      IsBIC β (fun i a (x : Set.Icc (0 : ℝ) 1) => u i a x) q t ∧
      IsBIC β (fun i a (x : Set.Icc (0 : ℝ) 1) => u i a x) q t' ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) = 0 ∨ (x : ℝ) = 1 → 0 < μ {θ | θ 0 = x}) ∧
      ¬ ∃ τ : ℝ, ∀ x, interimPayment β t' 0 x x = interimPayment β t 0 x x + τ := by
  have hp := isProbabilityMeasure_endpointLaw
  have hβ := isProbabilityMeasure_productBelief fun _ : Fin 2 => endpointLaw
  have hq1 : MeasurableSet {θ : Fin 2 → Set.Icc (0 : ℝ) 1 | 1 ≤ (θ 0 : ℝ)} :=
    measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply 0))
  have hq : Measurable fun θ : Fin 2 → Set.Icc (0 : ℝ) 1 => decide (1 ≤ (θ 0 : ℝ)) :=
    measurable_to_bool (by simpa [Set.preimage] using hq1)
  have hub : ∀ i a x, |twoAgentJump i a x| ≤ 1 := by
    intro i a x
    unfold twoAgentJump revenueJumpUtility
    split_ifs <;> simp
  have hreg : IsRegularRule (productBelief fun _ : Fin 2 => endpointLaw)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => twoAgentJump i a x)
      (fun θ => decide (1 ≤ (θ 0 : ℝ))) := by
    refine ⟨hq, fun i x => measurable_of_finite _, fun i x r => ?_⟩
    have := hβ i x
    exact Integrable.of_bound ((measurable_of_finite fun a : Bool => twoAgentJump i a x).comp
      (measurable_section hq i r)).aestronglyMeasurable 1 (Filter.Eventually.of_forall
        fun o => hub _ _ _)
  have hpay : ∀ c, HasInterimPayments (productBelief fun _ : Fin 2 => endpointLaw)
      (twoAgentJumpPayment c) := by
    intro c i x r
    have := hβ i x
    have hm : Measurable (twoAgentJumpPayment c i) := by
      by_cases h : i = 0
      · have e : twoAgentJumpPayment c i = fun θ => if 1 ≤ (θ 0 : ℝ) then c else 0 := by
          funext θ; simp [twoAgentJumpPayment, h]
        rw [e]
        exact Measurable.ite hq1 measurable_const measurable_const
      · have e : twoAgentJumpPayment c i = fun _ => 0 := by
          funext θ; simp [twoAgentJumpPayment, h]
        rw [e]
        exact measurable_const
    have hm' : Measurable fun o => twoAgentJumpPayment c i (glue i r o) :=
      hm.comp (measurable_glue_right (Θ := fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) i r)
    refine Integrable.of_bound hm'.aestronglyMeasurable |c|
      (Filter.Eventually.of_forall fun o => ?_)
    simp only [twoAgentJumpPayment]
    split_ifs <;> simp
  have hBIC : ∀ c, 0 ≤ c → c ≤ 1 → IsBIC (productBelief fun _ : Fin 2 => endpointLaw)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => twoAgentJump i a x)
      (fun θ => decide (1 ≤ (θ 0 : ℝ))) (twoAgentJumpPayment c) := by
    intro c hc hc' i x r
    have := hβ i x
    by_cases h : i = 0
    · subst h
      have := revenueJump_incentiveCompatible hc hc' x r
      simp only [interimUtility, twoAgentJump, twoAgentJumpPayment, glue_self, true_and,
        ↓reduceIte, integral_const, probReal_univ, one_smul]
      exact this
    · simp [interimUtility, twoAgentJump, twoAgentJumpPayment, h]
  refine ⟨Measure.pi fun _ => endpointLaw, productBelief fun _ => endpointLaw, twoAgentJump,
    fun θ => decide (1 ≤ (θ 0 : ℝ)), twoAgentJumpPayment 0, twoAgentJumpPayment 1, inferInstance,
    isConditional_productPrior _, typesIndependent_productPrior _, fun i a => ?_, hreg, hpay 0,
    hpay 1, hBIC 0 le_rfl zero_le_one, hBIC 1 zero_le_one le_rfl, fun x hx => ?_, ?_⟩
  · by_cases h : i = 0
    · have : twoAgentJump i a = revenueJumpUtility a := by funext x; simp [twoAgentJump, h]
      rw [this]
      exact revenueJumpUtility_convexOn a
    · have : twoAgentJump i a = fun _ => 0 := by funext x; simp [twoAgentJump, h]
      rw [this]
      exact convexOn_const 0 (convex_Icc 0 1)
  · have h1 := (measurePreserving_eval (fun _ : Fin 2 => endpointLaw) 0).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet
    have h2 : (Measure.pi fun _ : Fin 2 => endpointLaw) {θ | θ 0 = x} = endpointLaw {x} := h1
    rw [h2, endpointLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    rcases hx with hx | hx
    · have : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = x := Subtype.ext hx.symm
      rw [← this]
      simp
    · have : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) = x := Subtype.ext hx.symm
      rw [← this]
      simp
  · rintro ⟨τ, hτ⟩
    have key : ∀ c (x : Set.Icc (0 : ℝ) 1), interimPayment (productBelief fun _ : Fin 2 =>
        endpointLaw) (twoAgentJumpPayment c) 0 x x = if 1 ≤ (x : ℝ) then c else 0 := by
      intro c x
      have := hβ 0 x
      simp only [interimPayment, twoAgentJumpPayment, glue_self, true_and, integral_const,
        probReal_univ, one_smul]
    have h0 := hτ ⟨0, le_rfl, zero_le_one⟩
    have h1 := hτ ⟨1, zero_le_one, le_rfl⟩
    rw [key, key] at h0 h1
    norm_num at h0 h1
    linarith

/-! ## An instance -/

/-- **An instance of the assumptions of Sections 6.2 and 6.3.** Two agents have independent types,
uniform on `[0, 1]`. A quantity `a ∈ ℝ` is chosen, worth `a θ₀` to agent `0` and
nothing to agent `1`. The rule `q = θ₀`, with the payment `θ₀²/2` of agent `0`, is Bayesian
incentive-compatible, and every other payment scheme which makes it so has the interim
payment `x²/2 + τ` for agent `0`. -/
theorem proposition_6_2_instance (t' : Fin 2 → (Fin 2 → Set.Icc (0 : ℝ) 1) → ℝ)
    (ht' : HasInterimPayments (productBelief fun _ : Fin 2 => volume) t')
    (hB' : IsBIC (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) t') :
    IsRegularRule (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) ∧
    IsBIC (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) (fun i θ => if i = 0 then (θ 0 : ℝ) ^ 2 / 2 else 0) ∧
    ∃ τ : ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      interimPayment (productBelief fun _ : Fin 2 => volume) t' 0 x x = (x : ℝ) ^ 2 / 2 + τ := by
  have hβ := isProbabilityMeasure_productBelief
    fun _ : Fin 2 => (volume : Measure (Set.Icc (0 : ℝ) 1))
  have hq : Measurable fun θ : Fin 2 → Set.Icc (0 : ℝ) 1 => (θ 0 : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hreg : IsRegularRule (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) := by
    refine ⟨hq, fun i x => by split_ifs <;> fun_prop, fun i x r => ?_⟩
    have := hβ i x
    by_cases h : i = 0
    · subst h
      simp only [↓reduceIte, glue_self]
      exact integrable_const _
    · simp only [h, ↓reduceIte]
      exact integrable_const _
  have hpay := (ownPayment_interim (Θ := fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) hβ
    fun i x => if i = 0 then (x : ℝ) ^ 2 / 2 else 0)
  have e : (fun (i : Fin 2) (θ : Fin 2 → Set.Icc (0 : ℝ) 1) =>
      if i = 0 then (θ 0 : ℝ) ^ 2 / 2 else 0) =
      fun i θ => (fun i (x : Set.Icc (0 : ℝ) 1) =>
        if i = 0 then (x : ℝ) ^ 2 / 2 else 0) i (θ i) := by
    funext i θ
    by_cases h : i = 0
    · subst h; rfl
    · simp [h]
  have hB : IsBIC (productBelief fun _ : Fin 2 => volume)
      (fun i a (x : Set.Icc (0 : ℝ) 1) => if i = 0 then a * (x : ℝ) else 0)
      (fun θ => (θ 0 : ℝ)) (fun i θ => if i = 0 then (θ 0 : ℝ) ^ 2 / 2 else 0) := by
    intro i x r
    have := hβ i x
    by_cases h : i = 0
    · subst h
      simp only [interimUtility, glue_self, ↓reduceIte, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg ((x : ℝ) - r)]
    · simp [interimUtility, h]
  refine ⟨hreg, hB, ?_⟩
  obtain ⟨τ, hτ⟩ := proposition_6_2_lineSegments (S := fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
    (u := fun i a (x : ℝ) => if i = 0 then a * x else 0)
    (typesIndependent_productPrior _) (fun _ => convex_Icc 0 1)
    (fun i a => by
      by_cases h : i = 0
      · simp only [h, ↓reduceIte]
        exact ⟨convex_Icc 0 1, fun x _ y _ b c _ _ _ => by
          simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩
      · simp only [h, ↓reduceIte]
        exact convexOn_const 0 (convex_Icc 0 1))
    (fun i a x _ y _ => by
      by_cases h : i = 0
      · simp only [h, ↓reduceIte]
        exact (continuous_const.mul AffineMap.lineMap_continuous).continuousOn
      · simp only [h, ↓reduceIte]
        exact continuousOn_const)
    hreg hreg (e ▸ hpay.1) ht' hB hB' (fun _ _ => rfl) 0
  refine ⟨τ, fun x => ?_⟩
  rw [hτ, e, hpay.2]
  simp

end Borgers.BayesianDesign
