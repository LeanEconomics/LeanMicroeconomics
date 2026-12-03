/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.InputGeometry

/-!
# Costs with varying output requirements

Kreps, Proposition 9.26 and Problem 9.13, pp. 228, 232. The compact-budget
subsequence proof adapts Chapter 10's `upperSemicontinuous_expenditure_lower`
(at commit `ff573ad`) to arbitrary output parameters and input correspondences.
It proves a stronger result: nesting and the restriction to outputs dominated by
another feasible output are unnecessary when the stated sequential continuity
conditions hold. Nonnegative inputs and strictly positive prices supply compactness.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

/-- Joint parameter-price cost on an arbitrary feasible output-parameter domain. -/
noncomputable def ParametricCost (V : P → Set (Fin n → ℝ)) (z : P × posPrices n) : ℝ :=
  supportFn (V z.1) z.2.val

/-- Upper sequential continuity of input requirements gives lower semicontinuous cost. -/
theorem parametricCost_lowerSemicontinuous {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hu : SequentialUpper V) : LowerSemicontinuous (ParametricCost V) := by
  classical
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  apply isSeqClosed_iff_isClosed.mp
  intro z z₀ hz ht
  have hp := z₀.2.property
  have hp_lim : Tendsto (fun j => (z j).2.val) atTop (𝓝 z₀.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp ht
  have hy_lim : Tendsto (fun j => (z j).1) atTop (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hp_event : ∀ᶠ j in atTop, ∀ i, z₀.2.val i / 2 ≤ (z j).2.val i := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hp_lim).eventually
      (eventually_ge_nhds (half_lt_self (hp i)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp_event
  choose x hx using fun j => proposition_9_24_b (hu.isClosed (z j).1)
    (hV (z j).1) (hne (z j).1) (z j).2.property
  have hcost : ∀ j, (z j).2.val ⬝ᵥ x j ≤ r := by
    intro j
    rw [← supportFn_eq_of_mem_argmin (hx j)]
    exact hz j
  have hbound : ∀ j, x (j + N) ∈ budgetSet z₀.2.val (2 * r) := by
    intro j
    refine ⟨hV _ (hx _).1, ?_⟩
    have hcomp : z₀.2.val ⬝ᵥ x (j + N) ≤ 2 * ((z (j + N)).2.val ⬝ᵥ x (j + N)) := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hpi := hN (j + N) (Nat.le_add_left N j) i
      have hxi := hV _ (hx (j + N)).1 i
      change 0 ≤ x (j + N) i at hxi
      nlinarith
    exact hcomp.trans (mul_le_mul_of_nonneg_left (hcost _) (by norm_num))
  obtain ⟨x₀, _, φ, hφ, hxt⟩ := (isCompact_budgetSet hp (2 * r)).tendsto_subseq hbound
  have htN : Tendsto (fun j : ℕ => φ j + N) atTop atTop :=
    Filter.tendsto_add_atTop_nat N |>.comp hφ.tendsto_atTop
  have hfeas : x₀ ∈ V z₀.1 := hu (fun j => (z (φ j + N)).1)
    (fun j => x (φ j + N)) z₀.1 x₀ (hy_lim.comp htN) hxt (fun j => (hx _).1)
  have hdot : Tendsto (fun j => (z (φ j + N)).2.val ⬝ᵥ x (φ j + N))
      atTop (𝓝 (z₀.2.val ⬝ᵥ x₀)) := by
    have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
    exact hc.continuousAt.tendsto.comp ((hp_lim.comp htN).prodMk_nhds hxt)
  have hr : z₀.2.val ⬝ᵥ x₀ ≤ r := le_of_tendsto hdot
    (Eventually.of_forall fun j => hcost (φ j + N))
  exact (supportFn_le (bddBelow_of_subset_nonneg (hV _) (fun i => (hp i).le)) hfeas).trans hr

/-- Lower sequential continuity gives upper semicontinuous cost when minimizers exist. -/
theorem parametricCost_upperSemicontinuous {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hcl : ∀ y, IsClosed (V y)) (hl : SequentialLower V) :
    UpperSemicontinuous (ParametricCost V) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  apply isSeqClosed_iff_isClosed.mp
  intro z z₀ hz ht
  have hp_lim : Tendsto (fun j => (z j).2.val) atTop (𝓝 z₀.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp ht
  have hy_lim : Tendsto (fun j => (z j).1) atTop (𝓝 z₀.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  obtain ⟨x₀, hx₀⟩ := proposition_9_24_b (hcl z₀.1) (hV z₀.1) (hne z₀.1) z₀.2.property
  obtain ⟨x, hx, hxt⟩ := hl (fun j => (z j).1) z₀.1 hy_lim x₀ hx₀.1
  have hdot : Tendsto (fun j => (z j).2.val ⬝ᵥ x j) atTop (𝓝 (z₀.2.val ⬝ᵥ x₀)) := by
    have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
    exact hc.continuousAt.tendsto.comp (hp_lim.prodMk_nhds hxt)
  have hr : r ≤ z₀.2.val ⬝ᵥ x₀ := le_of_tendsto_of_tendsto tendsto_const_nhds hdot
    (hx.mono fun j hj => (hz j).trans (supportFn_le
      (bddBelow_of_subset_nonneg (hV _) (fun i => ((z j).2.property i).le)) hj))
  change r ≤ supportFn (V z₀.1) z₀.2.val
  rwa [supportFn_eq_of_mem_argmin hx₀]

omit [FirstCountableTopology P] in
/-- Joint parameter-price minimizers have a sequentially closed graph. -/
theorem parametricCost_argmin_sequentialUpper {V : P → Set (Fin n → ℝ)}
    (hu : SequentialUpper V) (hl : SequentialLower V) :
    SequentialUpper (fun z : P × posPrices n => supportArgmin (V z.1) z.2.val) := by
  intro z x z₀ x₀ hz hx hm
  have hy := continuous_fst.continuousAt.tendsto.comp hz
  have hp := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hz
  refine ⟨hu (fun j => (z j).1) x z₀.1 x₀ hy hx (fun j => (hm j).1), ?_⟩
  intro w hw
  obtain ⟨wseq, hwseq, hwt⟩ := hl (fun j => (z j).1) z₀.1 hy w hw
  have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (hp.prodMk_nhds hx))
    (hc.continuousAt.tendsto.comp (hp.prodMk_nhds hwt))
    (hwseq.mono fun j hj => (hm j).2 (wseq j) hj)

/-- Proposition 9.26's first conclusion, on any feasible parameter domain. -/
theorem proposition_9_26_lower {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hu : SequentialUpper V) : LowerSemicontinuous (ParametricCost V) :=
  parametricCost_lowerSemicontinuous hV hne hu

/-- Proposition 9.26's continuous-cost and upper-semicontinuous-minimizer conclusions. -/
theorem proposition_9_26_continuous {V : P → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hne : ∀ y, (V y).Nonempty)
    (hu : SequentialUpper V) (hl : SequentialLower V) :
    Continuous (ParametricCost V) ∧
      SequentialUpper (fun z : P × posPrices n => supportArgmin (V z.1) z.2.val) :=
  ⟨continuous_iff_lower_upperSemicontinuous.mpr
    ⟨parametricCost_lowerSemicontinuous hV hne hu,
      parametricCost_upperSemicontinuous hV hne hu.isClosed hl⟩,
    parametricCost_argmin_sequentialUpper hu hl⟩

omit [TopologicalSpace P] [FirstCountableTopology P] in
/-- Problem 9.14: closed convex joint production possibilities give convex cost in output. -/
theorem problem_9_14 {m : ℕ} {V : (Fin m → ℝ) → Set (Fin n → ℝ)}
    (hV : ∀ y, NonnegativeInputs (V y)) (hcl : IsClosed (InputGraph V))
    (hc : Convex ℝ (InputGraph V)) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    ConvexOn ℝ (FeasibleOutputs V) (fun y => supportFn (V y) p) := by
  obtain ⟨hY, hmix⟩ := (proposition_9_23_d V).mp hc
  refine ⟨hY, ?_⟩
  intro y hy y' hy' a b ha hb hab
  have hclosed := ((proposition_9_23_e V).mpr hcl).isClosed
  obtain ⟨x, hx⟩ := proposition_9_24_b (hclosed y) (hV y) hy hp
  obtain ⟨x', hx'⟩ := proposition_9_24_b (hclosed y') (hV y') hy' hp
  have hm := hmix y y' x x' hx.1 hx'.1 a b ha hb hab
  have hbnd := supportFn_le
    (bddBelow_of_subset_nonneg (hV _) (fun i => (hp i).le)) hm
  dsimp only
  rw [supportFn_eq_of_mem_argmin hx, supportFn_eq_of_mem_argmin hx']
  simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using hbnd

end Kreps.CompetitiveFirms
