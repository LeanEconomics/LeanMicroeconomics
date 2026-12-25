/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.BudgetBalance

/-!
# Mechanisms for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.3.1-3.3.4 (pp. 45-50, 54).

* `PublicMechanism` (Definition 3.4): one decision `q θ` for all agents and a payment for every
  agent. `IsDecisionRule` allows random decisions `q θ ∈ [0, 1]`; `IsDeterministic` is the condition
  `q θ ∈ {0, 1}` of the book. All optimality results of this section compare with random rules too,
  as announced on p. 47.
* `welfare` (3.17), `profit`, `equation_3_20`: the expected budget surplus of an incentive
  compatible mechanism is `E[q (∑ ψ_i(θ_i) - c)] - ∑ U_i(lo_i)`.
* `firstBestRule` (3.21), `IsFirstBest` ((3.21) and (3.22)), `claim_3_3_first_best`: these
  mechanisms maximise welfare at every type vector among those that cover the cost.
* `exists_balanced_mechanism`: a decision rule with increasing `Q_i` can be combined with payments
  that make it incentive compatible, add up to the cost at every type vector, and give the lowest
  types any utilities with the sum `E[q (∑ ψ_i - c)]`.
* `welfare_le`, `claim_3_3_exact_balance`: exact budget balance is no loss (p. 54).

The agents may have different type intervals `[lo_i, hi_i]`; the book has a common interval. The
sign of the types does not matter.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

/-- **Definition 3.4** (Börgers, p. 47). A direct mechanism for the public good: the decision `q θ`
and the payment `t θ i` of every agent. -/
structure PublicMechanism (ι : Type*) where
  q : (ι → ℝ) → ℝ
  t : (ι → ℝ) → ι → ℝ

/-- The mechanism in the notation of Section 3.2: every agent has the same allocation. -/
def PublicMechanism.toDirect {ι : Type*} (M : PublicMechanism ι) : DirectMechanism ι :=
  ⟨fun θ _ => M.q θ, M.t⟩

variable {ι : Type*}

/-- A measurable decision rule, possibly random: `g θ` is the probability that the public good is
produced. -/
structure IsDecisionRule (D : ι → TypeDensity) (g : (ι → ℝ) → ℝ) : Prop where
  measurable : Measurable g
  mem_Icc : ∀ θ, IsProfile D θ → g θ ∈ Set.Icc (0 : ℝ) 1

/-- The condition `q : Θ → {0, 1}` of Definition 3.4. -/
def IsDeterministic (D : ι → TypeDensity) (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → g θ = 0 ∨ g θ = 1

variable [Fintype ι]

/-- The social surplus of the public good, `∑_i θ_i - c`. -/
def socialSurplus (c : ℝ) (θ : ι → ℝ) : ℝ := ∑ i, θ i - c

/-- The surplus in terms of the virtual valuations, `∑_i (θ_i - (1 - F_i(θ_i)) / f_i(θ_i)) - c`. -/
noncomputable def virtualSurplus (D : ι → TypeDensity) (c : ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ i, (D i).virtualValue (θ i) - c

theorem measurable_socialSurplus (c : ℝ) : Measurable (socialSurplus (ι := ι) c) :=
  (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).sub_const c

theorem measurable_virtualSurplus (D : ι → TypeDensity) (c : ℝ) :
    Measurable (virtualSurplus D c) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    (MWG.MechanismDesign.mss_measurable_virtualValue (D i)).comp
      (measurable_pi_apply i)).sub_const c

theorem integrable_socialSurplus (D : ι → TypeDensity) (c : ℝ) :
    Integrable (socialSurplus c) (prior D) := by
  have := isProbabilityMeasure_prior D
  refine (integrable_finsetSum _ fun i _ => ?_).sub (integrable_const c)
  refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable
    (|(D i).lo| + |(D i).hi|) ?_
  filter_upwards [ae_isProfile D] with θ hθ using MWG.MechanismDesign.re_abs_le_of_mem (hθ i)

theorem integrable_virtualSurplus (D : ι → TypeDensity) (c : ℝ) :
    Integrable (virtualSurplus D c) (prior D) := by
  have := isProbabilityMeasure_prior D
  exact (integrable_finsetSum _ fun i _ =>
    (measurePreserving_type D i).integrable_comp_of_integrable
      (MWG.MechanismDesign.mss_integrable_virtualValue (D i))).sub (integrable_const c)

namespace IsDecisionRule

variable {D : ι → TypeDensity} {g : (ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem isAdmissibleRule (hg : IsDecisionRule D g) : IsAdmissibleRule D fun θ (_ : ι) => g θ :=
  ⟨fun _ => hg.measurable, fun _ => ⟨1, fun θ hθ => abs_le.2
    ⟨by linarith [(hg.mem_Icc θ hθ).1], (hg.mem_Icc θ hθ).2⟩⟩⟩

theorem integrable_mul (hg : IsDecisionRule D g) {W : (ι → ℝ) → ℝ} (hW : Integrable W (prior D)) :
    Integrable (fun θ => g θ * W θ) (prior D) := by
  refine hW.bdd_mul (c := 1) hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_isProfile D] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.mem_Icc θ hθ).1]
  exact (hg.mem_Icc θ hθ).2

theorem integrable (hg : IsDecisionRule D g) : Integrable g (prior D) := by
  have := isProbabilityMeasure_prior D
  simpa using hg.integrable_mul (integrable_const (1 : ℝ))

omit [Fintype ι] in
theorem indicator {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    IsDecisionRule D (S.indicator 1) ∧ IsDeterministic D (S.indicator 1) := by
  refine ⟨⟨measurable_one.indicator hS, fun θ _ => ?_⟩, fun θ _ => ?_⟩ <;>
    by_cases h : θ ∈ S <;> simp [h]

end IsDecisionRule

namespace PublicMechanism

/-- Welfare (3.17) at a type vector: `(∑_i θ_i) g - ∑_i t_i`. -/
def welfareAt (θ : ι → ℝ) (g : ℝ) (t : ι → ℝ) : ℝ := (∑ i, θ i) * g - ∑ i, t i

/-- The expected value of (3.17) (Börgers, p. 46). -/
noncomputable def welfare (D : ι → TypeDensity) (M : PublicMechanism ι) : ℝ :=
  ∫ θ, welfareAt θ (M.q θ) (M.t θ) ∂prior D

/-- The expected budget surplus, which is the designer's expected profit: revenue minus cost. -/
noncomputable def profit (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : ℝ :=
  M.toDirect.revenue D - ∫ θ, c * M.q θ ∂prior D

variable [DecidableEq ι] {D : ι → TypeDensity} {c : ℝ} {M : PublicMechanism ι}

/-- The mechanisms among which the designer of Section 3.3.5 chooses: the decision is a probability,
expectations exist, and the mechanism is incentive compatible and individually rational. -/
structure IsImplementable (D : ι → TypeDensity) (M : PublicMechanism ι) : Prop where
  rule : IsDecisionRule D M.q
  admissible : M.toDirect.IsAdmissible D
  isIC : M.toDirect.IsIC D
  isIR : M.toDirect.IsIR D

/-- The mechanisms of Section 3.3.4: they are also ex ante budget balanced. -/
structure IsFeasible (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop where
  implementable : M.IsImplementable D
  balanced : IsExAnteBalanced D M.toDirect fun θ => c * M.q θ

omit [DecidableEq ι] in
/-- `E[q (∑ ψ_i - c)]` is the expectation of `∑ ψ_i q` minus the expected cost. -/
theorem integral_mul_virtualSurplus (hg : IsDecisionRule D M.q) :
    ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D =
      ∫ θ, ∑ i, (D i).virtualValue (θ i) * M.q θ ∂prior D - ∫ θ, c * M.q θ ∂prior D := by
  rw [← integral_sub (integrable_finsetSum _ fun i _ =>
    hg.isAdmissibleRule.integrable_virtualValue_mul i) (hg.integrable.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [virtualSurplus, ← Finset.sum_mul]
  ring

/-- **(3.20)** (Börgers, p. 50): the expected revenue minus the expected cost of an incentive
compatible mechanism is `-∑ U_i(lo_i) + E[q(θ) (∑ (θ_i - (1 - F_i) / f_i) - c)]`. -/
theorem equation_3_20 (hg : IsDecisionRule D M.q) (hM : M.toDirect.IsAdmissible D)
    (h : M.toDirect.IsIC D) : M.profit D c =
      ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D - ∑ i, M.toDirect.U D i (D i).lo := by
  rw [profit, DirectMechanism.revenue_eq hM h, integral_mul_virtualSurplus hg]
  simp only [toDirect]
  ring

theorem isExAnteBalanced_iff_profit (hM : M.toDirect.IsAdmissible D) :
    (IsExAnteBalanced D M.toDirect fun θ => c * M.q θ) ↔ 0 ≤ M.profit D c := by
  rw [isExAnteBalanced_iff hM, profit, sub_nonneg]

/-- Expected welfare is the expected social surplus minus the budget surplus. If the budget is
balanced exactly, it is (3.26). -/
theorem welfare_eq (hg : IsDecisionRule D M.q) (hM : M.toDirect.IsAdmissible D) :
    M.welfare D = ∫ θ, M.q θ * socialSurplus c θ ∂prior D - M.profit D c := by
  have h1 := hg.integrable_mul (integrable_socialSurplus D c)
  have h2 := hg.integrable.const_mul c
  have h3 := integrable_finsetSum Finset.univ fun i _ => hM.integrable_t i
  have h4 : ∫ θ, ∑ i, M.t θ i ∂prior D = M.toDirect.revenue D := integral_sum_payments hM
  rw [profit, ← h4, welfare]
  have h5 : ∀ θ, welfareAt θ (M.q θ) (M.t θ) =
      M.q θ * socialSurplus c θ + c * M.q θ - ∑ i, M.t θ i := fun θ => by
    simp only [welfareAt, socialSurplus]; ring
  simp only [h5]
  have h6 : ∫ θ, (M.q θ * socialSurplus c θ + c * M.q θ - ∑ i, M.t θ i) ∂prior D =
      ∫ θ, (M.q θ * socialSurplus c θ + c * M.q θ) ∂prior D - ∫ θ, ∑ i, M.t θ i ∂prior D :=
    integral_sub (h1.add h2) h3
  rw [h6, integral_add h1 h2]
  ring

/-- **(3.26)** (Börgers, p. 54): welfare is at most the expected social surplus, with equality iff
the budget is balanced exactly ex ante. -/
theorem welfare_le (h : M.IsFeasible D c) :
    M.welfare D ≤ ∫ θ, M.q θ * socialSurplus c θ ∂prior D ∧
      (M.welfare D = ∫ θ, M.q θ * socialSurplus c θ ∂prior D ↔ M.profit D c = 0) := by
  have h1 := welfare_eq (c := c) h.implementable.rule h.implementable.admissible
  have h2 := (isExAnteBalanced_iff_profit h.implementable.admissible).1 h.balanced
  exact ⟨by linarith, ⟨fun h3 => by linarith, fun h3 => by linarith⟩⟩

/-- For individually rational mechanisms (3.30) follows from (3.28) and budget balance. -/
theorem profit_le (h : M.IsImplementable D) :
    M.profit D c ≤ ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D := by
  rw [equation_3_20 h.rule h.admissible h.isIC]
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.isIR i _ (lo_mem (D i))
  change 0 ≤ ∑ i, M.toDirect.U D i (D i).lo at this
  linarith

end PublicMechanism

open PublicMechanism

variable [DecidableEq ι] {D : ι → TypeDensity} {c : ℝ}

/-! ### Mechanisms with bounded payments, ex post conditions -/

/-- Payments that are measurable and bounded at the possible profiles have all expectations. -/
theorem admissible_of_bounded {K : DirectMechanism ι} (hq : IsAdmissibleRule D K.q)
    (hm : ∀ i, Measurable fun θ => K.t θ i)
    (hb : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |K.t θ i| ≤ B) : K.IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have ht : IsAdmissibleRule D K.t := ⟨hm, hb⟩
  refine ⟨hq, hm, fun i => ?_, fun i z hz => ht.integrable_interim hz⟩
  obtain ⟨B, hB⟩ := hb i
  refine Integrable.of_bound (hm i).aestronglyMeasurable B ?_
  filter_upwards [ae_isProfile D] with θ hθ using hB θ hθ

/-- If truth telling is optimal whatever the types of the others, it is a Bayesian equilibrium
(Börgers, p. 51). -/
theorem isIC_of_expost {K : DirectMechanism ι} (hK : K.IsAdmissible D)
    (h : ∀ i, ∀ y, IsProfile D y → ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      ∀ z ∈ Set.Icc (D i).lo (D i).hi,
        x * K.q (Function.update y i z) i - K.t (Function.update y i z) i ≤
          x * K.q (Function.update y i x) i - K.t (Function.update y i x) i) : K.IsIC D := by
  rw [DirectMechanism.isIC_iff_equilibrium hK]
  intro i x hx z hz
  refine integral_mono_ae (((hK.rule.integrable_interim hz).const_mul x).sub (hK.interim_t i z hz))
    (((hK.rule.integrable_interim hx).const_mul x).sub (hK.interim_t i x hx)) ?_
  filter_upwards [ae_isProfile D] with y hy using h i y hy x hx z hz

/-- Ex post individual rationality implies interim individual rationality. -/
theorem isIR_of_expost {K : DirectMechanism ι} (hK : K.IsAdmissible D)
    (h : ∀ θ, IsProfile D θ → ∀ i, 0 ≤ θ i * K.q θ i - K.t θ i) : K.IsIR D := by
  rw [DirectMechanism.isIR_iff_forall]
  intro i x hx
  have h1 := DirectMechanism.expectedUtility_eq hK x hx
  change 0 ≤ x * K.Q D i x - K.T D i x
  rw [← h1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_isProfile_update D hx] with y hy
  have := h _ hy i
  rwa [Function.update_self] at this

/-! ### The first best -/

omit [DecidableEq ι] in
/-- **(3.21)** (Börgers, p. 50): produce iff `∑ θ_i ≥ c`. Endnote 2: that the good is produced in
the case of equality is arbitrary. -/
noncomputable def firstBestRule (c : ℝ) : (ι → ℝ) → ℝ := {θ | c ≤ ∑ i, θ i}.indicator 1

omit [DecidableEq ι] in
theorem firstBestRule_of_le {θ : ι → ℝ} (h : c ≤ ∑ i, θ i) : firstBestRule c θ = 1 :=
  Set.indicator_of_mem (s := {θ : ι → ℝ | c ≤ ∑ i, θ i}) h 1

omit [DecidableEq ι] in
theorem firstBestRule_of_lt {θ : ι → ℝ} (h : ∑ i, θ i < c) : firstBestRule c θ = 0 :=
  Set.indicator_of_notMem (s := {θ : ι → ℝ | c ≤ ∑ i, θ i}) (not_le.2 h) 1

omit [DecidableEq ι] in
theorem firstBestRule_isDecisionRule (D : ι → TypeDensity) (c : ℝ) :
    IsDecisionRule D (firstBestRule c) ∧ IsDeterministic D (firstBestRule c) :=
  IsDecisionRule.indicator (measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i))

omit [DecidableEq ι] in
/-- **(3.21)** and **(3.22)** (Börgers, p. 50): the first best direct mechanisms. -/
def IsFirstBest (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  ∀ θ, IsProfile D θ → M.q θ = firstBestRule c θ ∧ ∑ i, M.t θ i = c * firstBestRule c θ

omit [DecidableEq ι] in
/-- Börgers, p. 50: at the types `θ`, a decision `g ∈ [0, 1]` and payments that cover the cost give
at most the welfare `max(∑ θ_i - c, 0)`. The maximum is attained exactly if the payments are equal
to the cost, the good is produced when `∑ θ_i > c` and is not produced when `∑ θ_i < c`. -/
theorem claim_3_3_first_best (θ : ι → ℝ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) {t : ι → ℝ}
    (ht : c * g ≤ ∑ i, t i) : welfareAt θ g t ≤ max (∑ i, θ i - c) 0 ∧
      (welfareAt θ g t = max (∑ i, θ i - c) 0 ↔
        ∑ i, t i = c * g ∧ (c < ∑ i, θ i → g = 1) ∧ (∑ i, θ i < c → g = 0)) := by
  have h1 : welfareAt θ g t = (∑ i, θ i - c) * g - (∑ i, t i - c * g) := by
    simp only [welfareAt]; ring
  set S := ∑ i, θ i
  set P := ∑ i, t i
  rw [h1]
  obtain ⟨h2, h3⟩ := hg
  rcases lt_trichotomy S c with h | h | h
  · rw [max_eq_right (by linarith)]
    have h4 : (S - c) * g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
    refine ⟨by linarith, fun h5 => ⟨by linarith, fun h6 => absurd h h6.not_gt, fun _ => ?_⟩, ?_⟩
    · exact (mul_eq_zero.1 (show (S - c) * g = 0 by linarith)).resolve_left (by linarith)
    · rintro ⟨h5, -, h6⟩
      rw [h6 h] at h5 ⊢
      linarith
  · rw [h, sub_self, max_self]
    refine ⟨by linarith, fun h5 => ⟨by linarith, fun h6 => absurd h6 (lt_irrefl _),
      fun h6 => absurd h6 (lt_irrefl _)⟩, fun h5 => by linarith [h5.1]⟩
  · rw [max_eq_left (by linarith)]
    have h4 : (S - c) * g ≤ S - c := mul_le_of_le_one_right (by linarith) h3
    refine ⟨by linarith, fun h5 => ⟨by linarith, fun _ => ?_, fun h6 => absurd h h6.not_gt⟩, ?_⟩
    · have h6 : (S - c) * (g - 1) = 0 := by linarith
      have := (mul_eq_zero.1 h6).resolve_left (by linarith)
      linarith
    · rintro ⟨h5, h6, -⟩
      rw [h6 h] at h5 ⊢
      linarith

omit [DecidableEq ι] in
/-- Börgers, p. 50: first best mechanisms maximise welfare at every type vector among all mechanisms
that are ex post budget balanced. -/
theorem claim_3_3_first_best_optimal {M : PublicMechanism ι} (hM : IsFirstBest D c M)
    {M' : PublicMechanism ι} (hg : IsDecisionRule D M'.q)
    (hb : IsExPostBalanced D M'.toDirect fun θ => c * M'.q θ) {θ : ι → ℝ} (hθ : IsProfile D θ) :
    welfareAt θ (M'.q θ) (M'.t θ) ≤ welfareAt θ (M.q θ) (M.t θ) := by
  obtain ⟨h1, h2⟩ := hM θ hθ
  refine (claim_3_3_first_best θ (hg.mem_Icc θ hθ) (hb θ hθ)).1.trans_eq ?_
  have h3 := (firstBestRule_isDecisionRule D c).1.mem_Icc θ hθ
  rw [h1]
  refine ((claim_3_3_first_best θ h3 h2.ge).2.2 ⟨h2, fun h => firstBestRule_of_le h.le,
    fun h => firstBestRule_of_lt h⟩).symm

/-! ### Payments for a given decision rule -/

/-- A decision rule that is increasing in the type of agent `i`, whatever the types of the others,
has an increasing `Q_i`. -/
theorem monotoneOn_interimAlloc_public {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g) {i : ι}
    (h : ∀ y, IsProfile D y →
      MonotoneOn (fun z => g (Function.update y i z)) (Set.Icc (D i).lo (D i).hi)) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => g θ) i) (Set.Icc (D i).lo (D i).hi) :=
  hg.isAdmissibleRule.monotoneOn_interimAlloc h

theorem interimAlloc_public_nonneg {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g) (i : ι) :
    ∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ interimAlloc D (fun θ (_ : ι) => g θ) i z := fun _ hz =>
  (hg.isAdmissibleRule.interimAlloc_mem (a := 0) (b := 1) hg.mem_Icc hz).1

/-- Every decision rule with increasing `Q_i` is part of an incentive compatible mechanism whose
payments are equal to the cost at every type vector. The utilities `u i` of the lowest types can be
chosen freely, as long as their sum is `E[g (∑ ψ_i - c)]`; if they are nonnegative, the mechanism is
individually rational. -/
theorem exists_balanced_mechanism [Nontrivial ι] {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g)
    (hmono : ∀ i, MonotoneOn (interimAlloc D (fun θ (_ : ι) => g θ) i)
      (Set.Icc (D i).lo (D i).hi)) {u : ι → ℝ}
    (hu : ∑ i, u i = ∫ θ, g θ * virtualSurplus D c θ ∂prior D) :
    ∃ M : PublicMechanism ι, M.q = g ∧ M.toDirect.IsAdmissible D ∧ M.toDirect.IsIC D ∧
      ((∀ i, 0 ≤ u i) → M.toDirect.IsIR D) ∧ (∀ i, M.toDirect.U D i (D i).lo = u i) ∧
      ∀ θ, ∑ i, M.t θ i = c * g θ := by
  set K := canonical D (fun θ (_ : ι) => g θ) u
  have hA : K.IsAdmissible D := hg.isAdmissibleRule.canonical_isAdmissible u
  have hC : K.IsIC D := canonical_isIC D hmono u
  have hrev : K.revenue D = ∫ θ, c * g θ ∂prior D := by
    have h1 := equation_3_20 (c := c) (M := ⟨g, K.t⟩) hg hA hC
    have h2 : ∀ i, (PublicMechanism.toDirect ⟨g, K.t⟩).U D i (D i).lo = u i := fun i =>
      canonical_U_lowest D _ u i
    simp only [h2, hu, sub_self] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨K', h1, h2, h3⟩ := proposition_3_6_equality hA (hg.measurable.const_mul c)
    (hg.integrable.const_mul c) hrev
  have h4 : (⟨g, K'.t⟩ : PublicMechanism ι).toDirect = K' := by
    have : K'.q = fun θ _ => g θ := h2.1
    simp only [PublicMechanism.toDirect, ← this]
  refine ⟨⟨g, K'.t⟩, rfl, ?_, ?_, ?_, ?_, h3⟩
  · rw [h4]; exact h1
  · rw [h4]; exact (claim_3_3_equivalent_isIC h2).2 hC
  · intro h
    rw [h4]
    exact (claim_3_3_equivalent_isIR h2).2 (canonical_isIR (interimAlloc_public_nonneg hg) h)
  · intro i
    rw [h4, h2.U_eq (lo_mem _)]
    exact canonical_U_lowest D _ u i

/-- Börgers, p. 54: it is no loss to balance the budget exactly at every type vector. For every
feasible mechanism there is a feasible one with the same decision rule and at least the same welfare
whose payments are equal to the cost in every state: a surplus is returned to the agents, whose
lowest types then have a higher utility (p. 55 says that the utilities are reduced). -/
theorem claim_3_3_exact_balance [Nontrivial ι] {M : PublicMechanism ι} (hM : M.IsFeasible D c) :
    ∃ M' : PublicMechanism ι, M'.q = M.q ∧ M'.IsFeasible D c ∧
      (∀ θ, ∑ i, M'.t θ i = c * M'.q θ) ∧ M'.profit D c = 0 ∧ M.welfare D ≤ M'.welfare D ∧
      ∀ i, M.toDirect.U D i (D i).lo ≤ M'.toDirect.U D i (D i).lo := by
  obtain ⟨⟨hg, hA, hC, hR⟩, hB⟩ := hM
  have h0 := (isExAnteBalanced_iff_profit hA).1 hB
  have h1 := equation_3_20 (c := c) hg hA hC
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set u : ι → ℝ := fun i => M.toDirect.U D i (D i).lo + M.profit D c / Fintype.card ι
  have hle : ∀ i, M.toDirect.U D i (D i).lo ≤ u i := fun i =>
    le_add_of_nonneg_right (div_nonneg h0 hN.le)
  have hu : ∑ i, u i = ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D := by
    simp only [u, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN.ne', h1]
    ring
  obtain ⟨M', h2, h3, h4, h5, h6, h7⟩ := exists_balanced_mechanism hg
    (fun i => DirectMechanism.lemma_3_1 hC i) hu
  have hg' : IsDecisionRule D M'.q := h2 ▸ hg
  have hp : M'.profit D c = 0 := by
    have h8 := equation_3_20 (c := c) hg' h3 h4
    rw [h8, h2, ← hu]
    simp only [h6, sub_self]
  have h8 := welfare_eq (c := c) hg hA
  have h9 := welfare_eq (c := c) hg' h3
  refine ⟨M', h2, ⟨⟨hg', h3, h4, h5 fun i => (hR i _ (lo_mem _)).trans (hle i)⟩,
    (isExAnteBalanced_iff_profit h3).2 hp.ge⟩, fun θ => by rw [h7, h2], hp, ?_, fun i => ?_⟩
  · rw [h9, h2, hp, h8]
    linarith
  · rw [h6]; exact hle i

end Borgers.BayesianExamples
