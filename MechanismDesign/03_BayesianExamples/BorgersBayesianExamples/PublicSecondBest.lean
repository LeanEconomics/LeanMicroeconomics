/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicPivot
import BorgersBayesianExamples.SecondBest

/-!
# The second best rule for a public good and its multiplier

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.3.4 (pp. 54-56). Assumption
3.2 (regularity) is the hypothesis that every virtual valuation is strictly increasing.

* `secondBestRule D c l` (3.34), `profitRule D c` (p. 57), `equation_3_33`.
* `equation_3_35`: under Assumption 3.2 the weighted virtual valuations are strictly increasing, and
  therefore the rules satisfy the monotonicity constraint (3.27): `secondBestRule_monotone`,
  `profitRule_monotone`.
* `unanimityMechanism`: the good is produced iff every agent agrees to pay a fixed share. Its
  positive expected surplus gives Slater's condition (`slater_public`).
* `claim_3_3_kkt`: the Kuhn-Tucker conditions for the relaxed problem, corrected.
* `claim_3_3_multiplier`: if `∑ lo_i < c < ∑ hi_i`, there is `l > 0` for which (3.34) satisfies the
  budget constraint with equality.
* `isIC_and_lowest_zero_iff`: the payment formula (iii) of Proposition 3.8.

**Corrections.** The complementary slackness on p. 55 is printed the wrong way round
(`claim_3_3_kkt`; a counterexample is `claim_3_3_kkt_printed_false` in `PublicExample`). The set of
rules with values in `{0, 1}` is not convex (`claim_3_3_deterministic_not_convex`); random rules are
allowed here.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] {D : ι → TypeDensity} {c l : ℝ}

/-! ### The rules -/

/-- **(3.34)** (Börgers, p. 56), the second best rule for the multiplier `l`: produce iff
`∑ θ_i > c + ∑ (l / (1 + l)) (1 - F_i(θ_i)) / f_i(θ_i)`. -/
noncomputable def secondBestRule (D : ι → TypeDensity) (c l : ℝ) : (ι → ℝ) → ℝ :=
  {θ | c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i}.indicator 1

/-- The profit maximising rule (Börgers, p. 57): produce iff
`∑ θ_i > c + ∑ (1 - F_i(θ_i)) / f_i(θ_i)`. -/
noncomputable def profitRule (D : ι → TypeDensity) (c : ℝ) : (ι → ℝ) → ℝ :=
  {θ | c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i}.indicator 1

theorem virtualSurplus_eq (D : ι → TypeDensity) (c : ℝ) (θ : ι → ℝ) :
    virtualSurplus D c θ =
      ∑ i, θ i - ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) - c := by
  rw [← Finset.sum_sub_distrib]; rfl

/-- **(3.33)** (Börgers, p. 55): the integrand of the Lagrange function. -/
theorem equation_3_33 (D : ι → TypeDensity) (c : ℝ) (hl : 0 ≤ l) (θ : ι → ℝ) :
    socialSurplus c θ + l * virtualSurplus D c θ = (1 + l) *
      (∑ i, (θ i - l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i))) - c) := by
  have h : 1 + l ≠ 0 := by linarith
  rw [virtualSurplus_eq, socialSurplus, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- Rule (3.34) maximises the Lagrange function pointwise. -/
theorem secondBestRule_eq (D : ι → TypeDensity) (c : ℝ) (hl : 0 ≤ l) :
    secondBestRule D c l = lagrangeRule (socialSurplus c) (virtualSurplus D c) l := by
  have : {θ : ι → ℝ | c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) <
      ∑ i, θ i} = {θ | 0 < socialSurplus c θ + l * virtualSurplus D c θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    rw [equation_3_33 D c hl, mul_pos_iff_of_pos_left (by linarith), Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  rw [secondBestRule, lagrangeRule, this]

theorem profitRule_eq (D : ι → TypeDensity) (c : ℝ) :
    profitRule D c = lagrangeRule (virtualSurplus D c) (virtualSurplus D c) 0 := by
  have : {θ : ι → ℝ | c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i} =
      {θ | 0 < virtualSurplus D c θ + 0 * virtualSurplus D c θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq, zero_mul, add_zero, virtualSurplus_eq]
    constructor <;> intro h <;> linarith
  rw [profitRule, lagrangeRule, this]

/-- `(1 - F(x)) / f(x)` is positive below the highest type and zero at the highest type. -/
theorem inverseHazard_nonneg (E : TypeDensity) {x : ℝ} (hx : x ∈ Set.Icc E.lo E.hi) :
    0 ≤ (1 - E.cdf x) / E.dens x ∧ (x < E.hi → 0 < (1 - E.cdf x) / E.dens x) ∧
      (1 - E.cdf E.hi) / E.dens E.hi = 0 := by
  refine ⟨div_nonneg (sub_nonneg.2 (MWG.MechanismDesign.mss_cdf_mem E x).2) (E.dens_nonneg x),
    fun h => div_pos (MWG.MechanismDesign.mss_one_sub_cdf_pos E h) (E.dens_pos x hx), ?_⟩
  rw [MWG.MechanismDesign.mss_cdf_hi, sub_self, zero_div]

/-- **(3.35)** (Börgers, p. 56): if `ψ_i` is strictly increasing, so is
`θ_i - (l / (1 + l)) (1 - F_i) / f_i` for every `l ≥ 0`. -/
theorem equation_3_35 {E : TypeDensity}
    (hE : StrictMonoOn E.virtualValue (Set.Icc E.lo E.hi)) (hl : 0 ≤ l) :
    StrictMonoOn (fun x => x - l / (1 + l) * ((1 - E.cdf x) / E.dens x))
      (Set.Icc E.lo E.hi) := by
  intro x hx y hy hxy
  have h1 := hE hx hy hxy
  simp only [TypeDensity.virtualValue] at h1
  have h2 : 0 ≤ l / (1 + l) := by positivity
  have h3 : l / (1 + l) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e : ∀ x, x - l / (1 + l) * ((1 - E.cdf x) / E.dens x) =
      (1 - l / (1 + l)) * x + l / (1 + l) * (x - (1 - E.cdf x) / E.dens x) := fun x => by ring
  simp only [e]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sub_pos.2 h3))
    (mul_le_mul_of_nonneg_left h1.le h2)

/-- Rules of the form "produce iff `∑ w_i(θ_i) > c`". -/
theorem sumRule_facts {w : ι → ℝ → ℝ} (hwm : ∀ i, Measurable (w i)) (D : ι → TypeDensity)
    (c : ℝ) : IsDecisionRule D ({θ | c < ∑ i, w i (θ i)}.indicator 1) ∧
      IsDeterministic D ({θ | c < ∑ i, w i (θ i)}.indicator 1) :=
  IsDecisionRule.indicator (measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => (hwm i).comp (measurable_pi_apply i)))

variable [DecidableEq ι]

theorem sumRule_monotone {w : ι → ℝ → ℝ} (hwm : ∀ i, Measurable (w i))
    (hw : ∀ i, MonotoneOn (w i) (Set.Icc (D i).lo (D i).hi)) (c : ℝ) (i : ι) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => {θ | c < ∑ i, w i (θ i)}.indicator 1 θ) i)
      (Set.Icc (D i).lo (D i).hi) := by
  refine monotoneOn_interimAlloc_public (sumRule_facts hwm D c).1 fun y _ a ha b hb hab => ?_
  have h1 : ∑ j, w j (Function.update y i a j) ≤ ∑ j, w j (Function.update y i b j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simpa using hw j ha hb hab
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  by_cases h2 : c < ∑ j, w j (Function.update y i a j)
  · simp only [Set.indicator, Set.mem_ofPred_eq, h2, h2.trans_le h1, ↓reduceIte, Pi.one_apply,
      le_refl]
  · simp only [Set.indicator, Set.mem_ofPred_eq, h2, ↓reduceIte]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

omit [DecidableEq ι] in
/-- A sum of strictly increasing functions of the types is equal to a given number with probability
zero. -/
theorem sum_strictMono_ne [Nonempty ι] {w : ι → ℝ → ℝ} (hwm : ∀ i, Measurable (w i))
    (hw : ∀ i, StrictMonoOn (w i) (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∀ᵐ θ ∂prior D, ∑ i, w i (θ i) ≠ c := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ae_notMem_of_sections D i (S := {θ | ∑ i, w i (θ i) = c}) (measurableSet_eq_fun
    (Finset.measurable_fun_sum _ fun i _ => (hwm i).comp (measurable_pi_apply i))
    measurable_const) (Eventually.of_forall fun y => ?_)
  set S := {z | Function.update y i z ∈ {θ : ι → ℝ | ∑ i, w i (θ i) = c}}
  have e : ∀ z, ∑ j, w j (Function.update y i z j) =
      w i z + ∑ j ∈ Finset.univ.erase i, w j (y j) := fun z => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 : (S ∩ Set.Icc (D i).lo (D i).hi).Subsingleton := by
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    have ha : ∑ j, w j (Function.update y i a j) = c := ha
    have hb : ∑ j, w j (Function.update y i b j) = c := hb
    rw [e] at ha hb
    exact (hw i).injOn ha' hb' (by linarith)
  have h2 : (D i).measure (S ∩ Set.Icc (D i).lo (D i).hi) = 0 := by
    rcases h1.eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h, measure_empty]
    · rw [h, (D i).measure_singleton]
  refine measure_mono_null (t := (S ∩ Set.Icc (D i).lo (D i).hi) ∪
    (Set.Icc (D i).lo (D i).hi)ᶜ) (fun z hz => ?_)
    (measure_union_null h2 (D i).measure_compl_Icc)
  by_cases h : z ∈ Set.Icc (D i).lo (D i).hi
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr h

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_weighted (D : ι → TypeDensity) (l : ℝ) (i : ι) :
    Measurable fun x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x) :=
  measurable_id.sub ((((D i).continuous_cdf.measurable.const_sub 1).div
    (D i).measurable_dens).const_mul _)

omit [DecidableEq ι] in
theorem secondBestRule_eq_sumRule (D : ι → TypeDensity) (c l : ℝ) :
    secondBestRule D c l = {θ | c < ∑ i, (fun i x =>
      x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) i (θ i)}.indicator 1 := by
  have : {θ : ι → ℝ | c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) <
      ∑ i, θ i} = {θ | c < ∑ i, (fun i x =>
        x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) i (θ i)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]
    exact lt_sub_iff_add_lt.symm
  rw [secondBestRule, this]

omit [DecidableEq ι] in
theorem profitRule_eq_sumRule (D : ι → TypeDensity) (c : ℝ) :
    profitRule D c = {θ | c < ∑ i, (D i).virtualValue (θ i)}.indicator 1 := by
  have : {θ : ι → ℝ | c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i} =
      {θ | c < ∑ i, (D i).virtualValue (θ i)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, TypeDensity.virtualValue, Finset.sum_sub_distrib]
    exact lt_sub_iff_add_lt.symm
  rw [profitRule, this]

omit [DecidableEq ι] in
theorem secondBestRule_isDecisionRule (D : ι → TypeDensity) (c l : ℝ) :
    IsDecisionRule D (secondBestRule D c l) ∧ IsDeterministic D (secondBestRule D c l) := by
  rw [secondBestRule_eq_sumRule]
  exact sumRule_facts (measurable_weighted D l) D c

omit [DecidableEq ι] in
theorem profitRule_isDecisionRule (D : ι → TypeDensity) (c : ℝ) :
    IsDecisionRule D (profitRule D c) ∧ IsDeterministic D (profitRule D c) := by
  rw [profitRule_eq_sumRule]
  exact sumRule_facts (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)) D c

/-- Under Assumption 3.2 the rule (3.34) satisfies the monotonicity constraint (3.27) (Börgers,
p. 56). -/
theorem secondBestRule_monotone
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ)
    (hl : 0 ≤ l) (i : ι) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => secondBestRule D c l θ) i)
      (Set.Icc (D i).lo (D i).hi) := by
  rw [secondBestRule_eq_sumRule]
  exact sumRule_monotone (measurable_weighted D l) (fun i => (equation_3_35 (hreg i) hl).monotoneOn)
    c i

theorem profitRule_monotone
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) (i : ι) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => profitRule D c θ) i)
      (Set.Icc (D i).lo (D i).hi) := by
  rw [profitRule_eq_sumRule]
  exact sumRule_monotone (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    (fun i => (hreg i).monotoneOn) c i

omit [DecidableEq ι] in
theorem IsDecisionRule.isUnitRule {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g) :
    IsUnitRule (prior D) g :=
  ⟨hg.measurable, (ae_isProfile D).mono fun θ hθ => hg.mem_Icc θ hθ⟩

/-! ### A mechanism with a positive expected surplus -/

/-- The unanimity mechanism: agent `i` is asked whether she is willing to pay `r i`, and the good is
produced, and paid for, iff everybody agrees. -/
noncomputable def unanimityMechanism (r : ι → ℝ) : PublicMechanism ι where
  q := {θ | ∀ i, r i ≤ θ i}.indicator 1
  t θ i := r i * {θ | ∀ i, r i ≤ θ i}.indicator 1 θ

omit [Fintype ι] [DecidableEq ι] in
theorem unanimity_q_apply (r θ : ι → ℝ) [Decidable (∀ i, r i ≤ θ i)] :
    (unanimityMechanism r).q θ = if ∀ i, r i ≤ θ i then 1 else 0 := by
  simp only [unanimityMechanism, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem unanimity_isDecisionRule [Finite ι] (D : ι → TypeDensity) (r : ι → ℝ) :
    IsDecisionRule D (unanimityMechanism r).q := by
  refine (IsDecisionRule.indicator (S := {θ : ι → ℝ | ∀ i, r i ≤ θ i}) ?_).1
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

/-- The unanimity mechanism is incentive compatible and individually rational, and its expected
surplus is `(∑ r_i - c)` times the probability of production. -/
theorem unanimity_implementable (D : ι → TypeDensity) (r : ι → ℝ) (c : ℝ) :
    (unanimityMechanism r).IsImplementable D ∧ (unanimityMechanism r).profit D c =
      (∑ i, r i - c) * ∫ θ, (unanimityMechanism r).q θ ∂prior D := by
  classical
  have hr := unanimity_isDecisionRule D r
  have hA : (unanimityMechanism r).toDirect.IsAdmissible D := by
    refine admissible_of_bounded hr.isAdmissibleRule (fun i => hr.measurable.const_mul (r i))
      fun i => ⟨|r i| * 1, fun θ hθ => ?_⟩
    change |r i * (unanimityMechanism r).q θ| ≤ _
    have := hr.mem_Icc θ hθ
    rw [abs_mul, abs_of_nonneg this.1]
    exact mul_le_mul_of_nonneg_left this.2 (abs_nonneg _)
  refine ⟨⟨hr, hA, isIC_of_expost hA fun i y _ x _ z _ => ?_,
    isIR_of_expost hA fun θ _ i => ?_⟩, ?_⟩
  · change x * (unanimityMechanism r).q _ - r i * (unanimityMechanism r).q _ ≤
      x * (unanimityMechanism r).q _ - r i * (unanimityMechanism r).q _
    have hup : ∀ z, (∀ j, r j ≤ Function.update y i z j) ↔
        r i ≤ z ∧ ∀ j, j ≠ i → r j ≤ y j := fun z => by
      constructor
      · intro h
        exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h1
        · simpa [hj] using h2 j hj
    rw [unanimity_q_apply, unanimity_q_apply]
    simp only [hup]
    by_cases h2 : ∀ j, j ≠ i → r j ≤ y j
    · simp only [eq_true h2, and_true]
      split_ifs <;> linarith
    · simp [h2]
  · change 0 ≤ θ i * (unanimityMechanism r).q θ - r i * (unanimityMechanism r).q θ
    rw [unanimity_q_apply]
    split_ifs with h
    · linarith [h i]
    · simp
  · have h1 : (unanimityMechanism r).toDirect.revenue D =
        ∫ θ, ∑ i, r i * (unanimityMechanism r).q θ ∂prior D := (integral_sum_payments hA).symm
    rw [PublicMechanism.profit, h1]
    simp only [← Finset.sum_mul, integral_const_mul]
    ring

omit [DecidableEq ι] in
/-- Slater's condition for the relaxed problem: if `c < ∑ hi_i`, some decision rule has a positive
expected virtual surplus. -/
theorem slater_public [Nonempty ι] (h : c < ∑ i, (D i).hi) : ∃ g, IsUnitRule (prior D) g ∧
    0 < ∫ θ, g θ * virtualSurplus D c θ ∂prior D := by
  classical
  have := isProbabilityMeasure_prior D
  have hlt : ∑ i, (D i).lo < ∑ i, (D i).hi :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (D i).lo_lt_hi
  obtain ⟨r, hr, hrs⟩ := exists_types_with_sum D
    (v := max (∑ i, (D i).lo) ((c + ∑ i, (D i).hi) / 2)) (le_max_left _ _)
    (max_lt hlt (by linarith))
  have hv : c < ∑ i, r i := by
    rw [hrs]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨h1, h2⟩ := unanimity_implementable D r c
  have hq := h1.rule
  have h3 : 0 < ∫ θ, (unanimityMechanism r).q θ ∂prior D := by
    have h0 : 0 ≤ᵐ[prior D] (unanimityMechanism r).q :=
      (ae_isProfile D).mono fun θ hθ => (hq.mem_Icc θ hθ).1
    refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h4 => ?_
    have h5 := (integral_eq_zero_iff_of_nonneg_ae h0 hq.integrable).1 h4.symm
    refine (prior_above_pos D hr).ne' (measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h5))
    have h6 : ∀ i, r i ≤ θ i := fun i => (hθ i (Set.mem_univ i)).1.le
    simp [unanimity_q_apply, h6]
  refine ⟨_, hq.isUnitRule, ?_⟩
  refine lt_of_lt_of_le ?_ (PublicMechanism.profit_le (c := c) h1)
  rw [h2]
  exact mul_pos (by linarith) h3

omit [DecidableEq ι] in
/-- **The Kuhn-Tucker conditions of p. 55, corrected.** If `c < ∑ hi_i`, a decision rule `g`
maximises (3.26) subject to (3.30) iff it satisfies (3.30) and for some `l ≥ 0` it maximises the
Lagrange function (3.31), where `l > 0` only if (3.30) holds with equality. The book prints "`l = 0`
only if (3.30) is strict" and does not mention (3.30) itself. -/
theorem claim_3_3_kkt [Nonempty ι] (h : c < ∑ i, (D i).hi) {g : (ι → ℝ) → ℝ}
    (hg : IsDecisionRule D g) :
    IsConstrainedMax (prior D) (socialSurplus c) (virtualSurplus D c) g ↔
      0 ≤ ∫ θ, g θ * virtualSurplus D c θ ∂prior D ∧ ∃ l : ℝ, 0 ≤ l ∧
        (∀ g', IsUnitRule (prior D) g' →
          ∫ θ, g' θ * socialSurplus c θ ∂prior D + l * ∫ θ, g' θ * virtualSurplus D c θ ∂prior D ≤
          ∫ θ, g θ * socialSurplus c θ ∂prior D + l * ∫ θ, g θ * virtualSurplus D c θ ∂prior D) ∧
        (0 < l → ∫ θ, g θ * virtualSurplus D c θ ∂prior D = 0) :=
  kkt_iff (integrable_socialSurplus D c) (integrable_virtualSurplus D c) (slater_public h)
    hg.isUnitRule

omit [Fintype ι] [DecidableEq ι] in
/-- The set of the rules with values in `{0, 1}` is not convex, contrary to p. 55 with Definition
3.4: never and always producing are such rules, but their average is not. The set of random rules is
convex (`IsUnitRule.mix`). -/
theorem claim_3_3_deterministic_not_convex (D : ι → TypeDensity) :
    ¬Convex ℝ {g : (ι → ℝ) → ℝ | IsDecisionRule D g ∧ IsDeterministic D g} := fun h => by
  have h0 : (fun _ => 0 : (ι → ℝ) → ℝ) ∈ {g | IsDecisionRule D g ∧ IsDeterministic D g} :=
    ⟨⟨measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, fun _ _ => Or.inl rfl⟩
  have h1 : (fun _ => 1 : (ι → ℝ) → ℝ) ∈ {g | IsDecisionRule D g ∧ IsDeterministic D g} :=
    ⟨⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩, fun _ _ => Or.inr rfl⟩
  have h2 := h h0 h1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.2 (fun i => (D i).lo) fun i => lo_mem (D i)
  norm_num at h3

/-! ### Payments that give the lowest types utility zero -/

/-- Condition (iii) of Proposition 3.8, together with increasing `Q_i`, says that the mechanism is
incentive compatible and that the lowest types have utility zero. -/
theorem isIC_and_lowest_zero_iff {K : DirectMechanism ι} :
    (K.IsIC D ∧ ∀ i, K.U D i (D i).lo = 0) ↔
      (∀ i, MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
        ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
          K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  rw [DirectMechanism.isIC_iff_utility]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (h1 i).1, fun i x hx => ?_⟩
    have h3 := (h1 i).2 x hx
    rw [h2 i, zero_add, DirectMechanism.U] at h3
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.U D i x = ∫ s in (D i).lo..x, K.Q D i s :=
      fun i x hx => by rw [DirectMechanism.U, h2 i x hx]; ring
    have h4 : ∀ i, K.U D i (D i).lo = 0 := fun i => by rw [h3 i _ (lo_mem _)]; simp
    exact ⟨fun i => ⟨h1 i, fun x hx => by rw [h4 i, zero_add, h3 i x hx]⟩, h4⟩

theorem isIR_of_lowest_nonneg {M : PublicMechanism ι} (hg : IsDecisionRule D M.q)
    (h : M.toDirect.IsIC D) (h0 : ∀ i, 0 ≤ M.toDirect.U D i (D i).lo) : M.toDirect.IsIR D :=
  fun i _ hx => (h0 i).trans
    (DirectMechanism.U_lowest_le h (interimAlloc_public_nonneg hg i) hx)

/-! ### Welfare maximisation: Proposition 3.8 -/

/-- A second best mechanism (Börgers, p. 54): it maximises expected welfare among all incentive
compatible, individually rational and ex ante budget balanced mechanisms. -/
def IsSecondBest (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  M.IsFeasible D c ∧ ∀ M' : PublicMechanism ι, M'.IsFeasible D c → M'.welfare D ≤ M.welfare D

omit [DecidableEq ι] in
/-- Under Assumption 3.2 ties have probability zero, for every weight of the virtual valuations. -/
theorem weighted_ne [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂prior D, (1 - m) * socialSurplus c θ + m * virtualSurplus D c θ ≠ 0 := by
  have h1 := sum_strictMono_ne (D := D) (w := fun i x => (1 - m) * x + m * (D i).virtualValue x)
    (fun i => (measurable_id.const_mul _).add
      ((MWG.MechanismDesign.mss_measurable_virtualValue (D i)).const_mul m))
    (fun i x hx y hy hxy => by
      have h2 := hreg i hx hy hxy
      rcases hm.2.eq_or_lt with h | h
      · subst h; simpa using h2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sub_pos.2 h))
          (mul_le_mul_of_nonneg_left h2.le hm.1)) c
  filter_upwards [h1] with θ hθ h0
  refine hθ ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [socialSurplus, virtualSurplus] at h0
  linarith

omit [DecidableEq ι] in
theorem lagrange_ne [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ)
    (hl : 0 ≤ l) : ∀ᵐ θ ∂prior D, socialSurplus c θ + l * virtualSurplus D c θ ≠ 0 := by
  have hp : 0 < 1 + l := by linarith
  filter_upwards [weighted_ne hreg c (m := l / (1 + l))
    ⟨div_nonneg hl hp.le, (div_le_one hp).2 (by linarith)⟩] with θ hθ h0
  refine hθ ?_
  have : (1 - l / (1 + l)) * socialSurplus c θ + l / (1 + l) * virtualSurplus D c θ =
      (socialSurplus c θ + l * virtualSurplus D c θ) / (1 + l) := by field_simp; ring
  rw [this, h0, zero_div]

omit [DecidableEq ι] in
/-- With `l = 0` rule (3.34) is the first best rule except for ties. -/
theorem lagrangeRule_zero_ae [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∀ᵐ θ ∂prior D, lagrangeRule (socialSurplus c) (virtualSurplus D c) 0 θ =
      firstBestRule c θ := by
  filter_upwards [lagrange_ne hreg c le_rfl] with θ hθ
  rw [zero_mul, add_zero] at hθ
  rcases lt_or_gt_of_ne hθ with h | h
  · rw [lagrangeRule_of_nonpos (by rw [zero_mul, add_zero]; exact h.le),
      firstBestRule_of_lt (sub_neg.1 h)]
  · rw [lagrangeRule_of_pos (by rwa [zero_mul, add_zero]), firstBestRule_of_le (sub_pos.1 h).le]

omit [DecidableEq ι] in
/-- **Existence of the multiplier** (Börgers, pp. 55-56). If `∑ lo_i < c < ∑ hi_i` and Assumption
3.2 holds, there is `l > 0` such that rule (3.34) satisfies the budget constraint (3.30) with
equality. -/
theorem claim_3_3_multiplier [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) :
    ∃ l : ℝ, 0 < l ∧ ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0 := by
  have h3 : ∫ θ, lagrangeRule (socialSurplus c) (virtualSurplus D c) 0 θ *
      virtualSurplus D c θ ∂prior D < 0 := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) (firstBest_virtual_neg h1 h2)
    filter_upwards [lagrangeRule_zero_ae hreg c] with θ hθ
    rw [hθ]
  obtain ⟨l, hl, h4⟩ := exists_multiplier (measurable_socialSurplus c)
    (measurable_virtualSurplus D c) (integrable_virtualSurplus D c) h3 (slater_public h2)
    fun m hm => weighted_ne hreg c hm
  exact ⟨l, hl, by rw [secondBestRule_eq D c hl.le]; exact h4⟩

end Borgers.BayesianExamples
