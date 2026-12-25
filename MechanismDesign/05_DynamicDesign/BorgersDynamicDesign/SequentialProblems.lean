/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqExamples

/-!
# Problems (a) and (b) of Chapter 11

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.5 (p. 233).

* Problem (a): the model `linModel 1`, that is `τ` uniform on `[0, 1]` and
  `F(θ|τ) = θ + τ ((θ - 1/2)² - 1/4)`. `problem_11_a_i`, `problem_11_a_ii`, `problem_11_a_iii`.
* Problem (b): deterministic mechanisms. The printed statement is false in both directions
  (`problem_11_b_only_if_printed_false`, `problem_11_b_if_printed_false`). `problem_11_b` is the
  correct one: under strict first-order stochastic dominance a deterministic mechanism is incentive
  compatible iff it is a decreasing cut-off with the transfers of Proposition 11.5.
  `problem_11_b_monotone`: then `q` is increasing in `τ` for all `θ` but at most one.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-! ### Problem (a) -/

theorem prob_one_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The model of Problem (a) (Börgers, p. 233). The density `f(θ|τ) = 1 + τ (2 θ - 1)` vanishes at
`τ = 1`, `θ = 0`, against the assumptions of p. 205; at this point `linModel 1` uses another value,
which changes neither `F` nor `ψ`. -/
noncomputable def problemModel : SeqModel := linModel 1 prob_one_mem

/-- `problemModel` has the distribution functions of Problem (a). -/
theorem problemModel_F {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    problemModel.ante.cdf τ = τ ∧
      problemModel.F τ θ = θ + τ * ((θ - 1 / 2) ^ 2 - 1 / 4) := by
  refine ⟨MWG.MechanismDesign.uniform01_cdf hτ, ?_⟩
  rw [problemModel, linModel_F prob_one_mem hτ hθ]
  ring

/-- `ψ(τ, θ) = θ² (1 + τ) / (1 + τ (2 θ - 1))`. -/
theorem problemModel_virt {τ θ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    problemModel.virt τ θ = θ ^ 2 * (1 + τ) / (1 + τ * (2 * θ - 1)) := by
  rw [problemModel, linModel_virt prob_one_mem hτ hθ]
  ring

/-- **Problem 11.5(a)(i)** (Börgers, p. 233): `ψ` is increasing in `τ` and `θ`, so Assumption 11.1
holds; `F` has the properties that Section 11.2.1 needs, with strict first-order stochastic
dominance. -/
theorem problem_11_a_i : problemModel.IsRegular ∧ problemModel.IsStrictRegular ∧
    problemModel.IsSmooth 1 ∧ problemModel.IsStrictFOSD ∧ problemModel.HasContinuousDF :=
  ⟨linModel_isRegular _, linModel_isStrictRegular _, linModel_isSmooth _,
    linModel_isStrictFOSD _ zero_lt_one, linModel_hasContinuousDF _⟩

/-- **Problem 11.5(a)(ii)** (Börgers, p. 233): without an opportunity cost the optimal mechanism is
ex post efficient. Every buyer with a positive valuation gets the good with probability one under
every optimal mechanism (up to probability zero), and selling to all types at the price `1/2`, paid
before `θ` is known, is optimal; the profit is `1/2`. -/
theorem problem_11_a_ii :
    (∀ K : SeqMechanism, K.IsProfitMax problemModel 0 →
      ∀ᵐ z ∂problemModel.law, K.q z.1 z.2 = 1) ∧
    (advanceSale 1).IsProfitMax problemModel 0 ∧ (∀ τ θ, (advanceSale 1).q τ θ = 1) ∧
    (advanceSale 1).profit problemModel 0 = 1 / 2 := by
  refine ⟨fun K hK => ?_, (linModel_advanceSale prob_one_mem prob_one_mem).1, fun τ θ => ?_,
    (linModel_advanceSale prob_one_mem prob_one_mem).2⟩
  · have h1 := ((proposition_11_8_iff problem_11_a_i.2.2.1 problem_11_a_i.1 0).1 hK).2.2
    rw [SeqMechanism.IsPointwiseMax, problemModel.ae_law_iff] at h1
    rw [problemModel.ae_law_iff]
    filter_upwards [h1, problemModel.ae_rect_mem_Ioo] with z hz hm
    exact hz.1 (linModel_virt_pos prob_one_mem (Set.Ioo_subset_Icc_self hm.1)
      (Set.Ioo_subset_Icc_self hm.2) hm.2.1)
  · simp [advanceSale]

/-- The cut-off of Problem (a)(iii). -/
noncomputable def problemCutoff (c τ : ℝ) : ℝ :=
  (c * τ + √(c - (1 - c) * c * τ ^ 2)) / (1 + τ)

theorem problemCutoff_iff {c τ θ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (c < problemModel.virt τ θ ↔ problemCutoff c τ < θ) ∧
      (problemModel.virt τ θ < c ↔ θ < problemCutoff c τ) := by
  have h1 : 0 < 1 + τ := by linarith [hτ.1]
  have hD : 0 < 1 + τ * (2 * θ - 1) := by
    have := linModel_denom_pos prob_one_mem hτ (Set.Ioc_subset_Icc_self hθ) (Or.inr hθ.1)
    rwa [one_mul] at this
  set R := c - (1 - c) * c * τ ^ 2 with hR
  have hR0 : (c * τ) ^ 2 ≤ R := by
    have : 0 ≤ c * ((1 - τ) * (1 + τ)) :=
      mul_nonneg hc.1.le (mul_nonneg (sub_nonneg.2 hτ.2) h1.le)
    nlinarith
  have hs := Real.sqrt_nonneg R
  have hsq : √R * √R = R := Real.mul_self_sqrt ((sq_nonneg _).trans hR0)
  have hs1 : c * τ ≤ √R := Real.le_sqrt_of_sq_le hR0
  have hpos : 0 < (1 + τ) * θ - c * τ + √R := by
    have := mul_pos h1 hθ.1
    linarith
  have key : (1 + τ) * (θ ^ 2 * (1 + τ) - c * (1 + τ * (2 * θ - 1))) =
      ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) := by
    have : ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) =
      ((1 + τ) * θ - c * τ) ^ 2 - √R * √R := by ring
    rw [this, hsq, hR]
    ring
  rw [problemModel_virt hτ (Set.Ioc_subset_Icc_self hθ), lt_div_iff₀ hD, div_lt_iff₀ hD,
    problemCutoff, ← hR, div_lt_iff₀ h1, lt_div_iff₀ h1]
  constructor
  · constructor
    · intro h
      have h2 := mul_pos h1 (sub_pos.2 h)
      rw [key] at h2
      have := pos_of_mul_pos_left h2 hpos.le
      linarith
    · intro h
      have h2 : 0 < ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) :=
        mul_pos (by linarith) hpos
      rw [← key] at h2
      have := pos_of_mul_pos_right h2 h1.le
      linarith
  · constructor
    · intro h
      by_contra hcon
      have h2 : 0 ≤ ((1 + τ) * θ - c * τ - √R) * ((1 + τ) * θ - c * τ + √R) :=
        mul_nonneg (by linarith) hpos.le
      rw [← key] at h2
      have := nonneg_of_mul_nonneg_right h2 h1
      linarith
    · intro h
      by_contra hcon
      have h2 : 0 ≤ (1 + τ) * (θ ^ 2 * (1 + τ) - c * (1 + τ * (2 * θ - 1))) :=
        mul_nonneg h1.le (by linarith)
      rw [key] at h2
      have := nonneg_of_mul_nonneg_left h2 hpos
      linarith

/-- The cut-off is above the efficient one, `c`, for every ex ante type but the highest. -/
theorem lt_problemCutoff {c τ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    c ≤ problemCutoff c τ ∧ (τ < 1 → c < problemCutoff c τ) := by
  have h1 : 0 < 1 + τ := by linarith [hτ.1]
  have e : c ^ 2 ≤ c - (1 - c) * c * τ ^ 2 ∧ (τ < 1 → c ^ 2 < c - (1 - c) * c * τ ^ 2) := by
    have h2 : 0 < c * (1 - c) := mul_pos hc.1 (sub_pos.2 hc.2)
    have h3 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    refine ⟨by nlinarith [mul_nonneg h2.le (sub_nonneg.2 h3)], fun h => ?_⟩
    have h4 : τ ^ 2 < 1 := by nlinarith [hτ.1]
    nlinarith [mul_pos h2 (sub_pos.2 h4)]
  unfold problemCutoff
  refine ⟨?_, fun h => ?_⟩
  · rw [le_div_iff₀ h1]
    linarith [Real.le_sqrt_of_sq_le e.1]
  · rw [lt_div_iff₀ h1]
    linarith [Real.lt_sqrt_of_sq_lt (e.2 h)]

/-- **Problem 11.5(a)(iii)** (Börgers, p. 233). Let the seller have the opportunity cost
`c ∈ (0, 1)`. The rule `q*(τ, θ) = 1` if `θ > (cτ + √(c - (1 - c) c τ²))/(1 + τ)` and `0` otherwise
is optimal, with suitable transfers. Every optimal mechanism has this rule up to probability zero.
None is ex post efficient: with positive probability the valuation exceeds `c` but the good is not
sold. -/
theorem problem_11_a_iii {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ t : ℝ → ℝ → ℝ, (⟨fun τ θ => if problemCutoff c τ < θ then 1 else 0, t⟩ :
      SeqMechanism).IsProfitMax problemModel c) ∧
    ∀ K : SeqMechanism, K.IsProfitMax problemModel c →
      (∀ᵐ z ∂problemModel.law, K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0) ∧
      problemModel.law {z | c < z.2 ∧ K.q z.1 z.2 = 0} ≠ 0 := by
  obtain ⟨hr, -, hM, -⟩ := problem_11_a_i
  have hpos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < problemCutoff c τ := fun τ hτ =>
    hc.1.trans_le (lt_problemCutoff hc hτ).1
  have hrule : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (c < problemModel.virt τ θ ↔ problemCutoff c τ < θ) := by
    intro τ hτ θ hθ
    rcases hθ.1.eq_or_lt with h | h
    · have h0 : problemModel.virt τ 0 = 0 := problemModel.virt_lo τ
      rw [← h, h0]
      exact ⟨fun h' => absurd h' (not_lt.2 hc.1.le),
        fun h' => absurd h' (not_lt.2 (hpos τ hτ).le)⟩
    · exact (problemCutoff_iff hc hτ ⟨h, hθ.2⟩).1
  refine ⟨?_, fun K hK => ?_⟩
  · obtain ⟨-, h2⟩ := claim_11_2_equation_11_9 hM hr c
    set q : ℝ → ℝ → ℝ := fun τ θ => if c < problemModel.virt τ θ then 1 else 0 with hq
    have hag : (problemModel.implement q (problemModel.zeroRent q)).Agree
        ⟨fun τ θ => if problemCutoff c τ < θ then 1 else 0,
          problemModel.transfer q (problemModel.zeroRent q)⟩ problemModel := by
      refine fun τ hτ θ hθ => ⟨?_, rfl⟩
      change (if c < problemModel.virt τ θ then (1 : ℝ) else 0) =
        if problemCutoff c τ < θ then 1 else 0
      simp only [hrule τ hτ θ hθ]
    exact ⟨_, hag.isProfitMax h2⟩
  · have h1 := ((proposition_11_8_iff hM hr c).1 hK).2.2
    rw [SeqMechanism.IsPointwiseMax, problemModel.ae_law_iff] at h1
    have hne : ∀ᵐ z ∂problemModel.rect, z.2 ≠ problemCutoff c z.1 := by
      have hm : Measurable (problemCutoff c) := by
        unfold problemCutoff
        fun_prop
      have hS : MeasurableSet {z : ℝ × ℝ | z.2 ≠ problemCutoff c z.1} :=
        (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
      refine (Measure.ae_prod_iff_ae_ae hS).2 (Filter.Eventually.of_forall fun τ => ?_)
      refine ae_restrict_of_ae ?_
      simp [ae_iff]
    have h2 : ∀ᵐ z ∂problemModel.law,
        K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0 := by
      rw [problemModel.ae_law_iff]
      filter_upwards [h1, problemModel.ae_rect_mem_Ioo, hne] with z hz hm hn
      have hi := problemCutoff_iff hc (Set.Ioo_subset_Icc_self hm.1) (θ := z.2)
        (Set.Ioo_subset_Ioc_self hm.2)
      rcases lt_or_gt_of_ne hn with h | h
      · rw [hz.2 (hi.2.2 h)]
        simp only [not_lt.2 h.le, ↓reduceIte]
      · rw [hz.1 (hi.1.2 h)]
        simp only [h, ↓reduceIte]
    refine ⟨h2, fun h0 => ?_⟩
    -- near the lowest ex ante type the cut-off is above `m`, the midpoint of `c` and `√c`
    have hsq : c < √c := by
      refine Real.lt_sqrt_of_sq_lt ?_
      nlinarith [mul_pos hc.1 (sub_pos.2 hc.2)]
    have h00 : problemCutoff c 0 = √c := by simp [problemCutoff]
    have hcont : ContinuousAt (problemCutoff c) 0 := by
      unfold problemCutoff
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hev := hcont.eventually_const_lt (u := (c + √c) / 2) (by rw [h00]; linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hs1 : √c ≤ 1 := Real.sqrt_le_one.2 hc.2.le
    refine problemModel.law_rectangle_ne_zero (a := 0) (b := min δ 1) (a' := c)
      (b' := (c + √c) / 2) le_rfl (lt_min hδ zero_lt_one) (min_le_right _ _) hc.1.le
      (by linarith) (by change (c + √c) / 2 ≤ 1; linarith [hc.2])
      (measure_mono_null (t := {z | c < z.2 ∧ K.q z.1 z.2 = 0} ∪
        {z | ¬K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0}) (fun z hz => ?_)
        (measure_union_null h0 (ae_iff.1 h2)))
    by_cases hq : K.q z.1 z.2 = if problemCutoff c z.1 < z.2 then 1 else 0
    · refine Or.inl ⟨hz.2.1, ?_⟩
      have h3 := hball (y := z.1) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hz.1.1]
        exact hz.1.2.trans_le (min_le_left _ _))
      rw [hq]
      simp only [not_lt.2 (hz.2.2.trans h3).le, ↓reduceIte]
    · exact Or.inr hq

/-! ### Problem (b) -/

/-- A mechanism is deterministic if `q(τ, θ) ∈ {0, 1}` for all types (Börgers, p. 233). -/
def SeqMechanism.IsDeterministic (K : SeqMechanism) (M : SeqModel) : Prop :=
  ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.q τ θ = 0 ∨ K.q τ θ = 1

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

theorem SeqMechanism.IsDeterministic.isUnitAlloc (h : K.IsDeterministic M) : K.IsUnitAlloc M :=
  fun τ hτ θ hθ => by
    rcases h τ hτ θ hθ with h | h <;> rw [h] <;> norm_num

/-- **Problem 11.5(b), corrected** (Börgers, p. 233). Let first-order stochastic dominance be
strict. A deterministic direct mechanism is incentive compatible iff there is a decreasing cut-off
`p(τ)` such that ex post types above it get the good and those below it do not, and the transfers
are those of Proposition 11.5 for the given `t(τ̲, θ̲)`. The type `θ = p(τ)` may be treated in any
way, and Proposition 11.4(ii) alone, as printed, does not determine the transfers. -/
theorem problem_11_b (hM : M.IsSmooth C) (hs : M.IsStrictFOSD) (hd : K.IsDeterministic M) :
    K.IsIC M ↔ ∃ p : ℝ → ℝ, AntitoneOn p M.anteSet ∧
      (∀ τ ∈ M.anteSet, p τ ∈ M.postSet ∧ M.IsThreshold (K.q τ) (p τ)) ∧
      ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, K.t τ θ = M.transfer K.q (K.t M.ante.lo M.lo) τ θ := by
  have hu := hd.isUnitAlloc
  constructor
  · intro h
    have h1 : ∀ τ, ∃ p, τ ∈ M.anteSet → p ∈ M.postSet ∧ M.IsThreshold (K.q τ) p := by
      intro τ
      by_cases hτ : τ ∈ M.anteSet
      · obtain ⟨p, hp, h2⟩ := (Screening.claim_2_2_nonstochastic M.lo_lt_hi.le
          (hd τ hτ)).1 (h.1.monotoneOn_q hτ)
        exact ⟨p, fun _ => ⟨hp, h2⟩⟩
      · exact ⟨0, fun h' => absurd h' hτ⟩
    choose p hp using h1
    refine ⟨p, fun τ hτ τ' hτ' hle => ?_, fun τ hτ => hp τ hτ, fun τ hτ θ hθ =>
      proposition_11_5 hM hu h τ hτ θ hθ⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨p1, t1⟩ := hp τ hτ
    obtain ⟨p2, t2⟩ := hp τ' hτ'
    have hlt : τ < τ' := lt_of_le_of_ne hle fun h' => by
      rw [h'] at hcon
      exact lt_irrefl _ hcon
    have a1 := h.U_sub_ge hu hτ hτ'
    have a2 := h.U_sub_ge hu hτ' hτ
    rw [t2.surplus_eq p2, t2.surplus_eq p2] at a1
    rw [t1.surplus_eq p1, t1.surplus_eq p1] at a2
    have hi : ∀ s a b, IntervalIntegrable (fun θ => 1 - M.F s θ) volume a b := fun s a b =>
      (continuous_const.sub (M.continuous_F s)).intervalIntegrable _ _
    have b1 := intervalIntegral.integral_add_adjacent_intervals (hi τ (p τ) (p τ'))
      (hi τ (p τ') M.hi)
    have b2 := intervalIntegral.integral_add_adjacent_intervals (hi τ' (p τ) (p τ'))
      (hi τ' (p τ') M.hi)
    have b3 := intervalIntegral.integral_sub (hi τ' (p τ) (p τ')) (hi τ (p τ) (p τ'))
    have b4 : 0 < ∫ θ in p τ..p τ', ((1 - M.F τ' θ) - (1 - M.F τ θ)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hi τ' _ _).sub (hi τ _ _)) (fun θ hθ => ?_) hcon
      have := hs.strictAntiOn_F hM (θ := θ) ⟨p1.1.trans_lt hθ.1, hθ.2.trans_le p2.2⟩ hτ hτ' hlt
      change M.F τ' θ < M.F τ θ at this
      linarith
    linarith
  · rintro ⟨p, hanti, hp, ht⟩
    have hrule : ∀ τ ∈ M.anteSet, M.IsRule (K.q τ) := fun τ hτ =>
      ⟨(Screening.claim_2_2_nonstochastic M.lo_lt_hi.le (hd τ hτ)).2 ⟨p τ, hp τ hτ⟩, hu τ hτ⟩
    set r : ℝ → ℝ → ℝ := fun τ θ => if p τ ≤ θ then 1 else 0 with hr
    have hr1 : ∀ τ, M.IsRule (r τ) ∧ M.IsThreshold (r τ) (p τ) := fun τ => M.isRule_cutoff (p τ)
    have hr2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => r τ θ) M.anteSet := by
      intro θ _ τ hτ τ' hτ' hle
      have := hanti hτ hτ' hle
      simp only [hr]
      split_ifs with a b
      · exact le_rfl
      · exact absurd (this.trans a) b
      · exact zero_le_one
      · exact le_rfl
    have he : ∀ τ ∈ M.anteSet, ∀ s ∈ M.anteSet, M.marg (K.q τ) s = M.marg (r τ) s :=
      fun τ hτ s hs => by
        rw [(hp τ hτ).2.marg_eq hM (hp τ hτ).1 hs, (hr1 τ).2.marg_eq hM (hp τ hτ).1 hs]
    have hv : IntervalIntegrable (fun s => M.marg (K.q s) s) volume M.ante.lo M.ante.hi := by
      refine (hM.intervalIntegrable_marg (q := r) (fun τ _ => (hr1 τ).1.2)
        (M.aestronglyMeasurable_of_monotone (fun τ _ => (hr1 τ).1.1) hr2)).congr fun s hs => ?_
      rw [Set.uIoc_of_le M.ante.lo_lt_hi.le] at hs
      exact (he s (Set.Ioc_subset_Icc_self hs) s (Set.Ioc_subset_Icc_self hs)).symm
    have hic := M.implement_isIC hM hrule hv (fun τ hτ s hs hle => by
        rw [he τ hτ s hs, he s hs s hs]
        exact hM.marg_mono (hr1 τ).1 (hr1 s).1 hs fun θ hθ => hr2 θ hθ hτ hs hle)
      (fun τ hτ s hs hle => by
        rw [he τ hτ s hs, he s hs s hs]
        exact hM.marg_mono (hr1 s).1 (hr1 τ).1 hs fun θ hθ => hr2 θ hθ hs hτ hle)
      (K.t M.ante.lo M.lo)
    have hag : (M.implement K.q (K.t M.ante.lo M.lo)).Agree K M :=
      fun τ hτ θ hθ => ⟨rfl, (ht τ hτ θ hθ).symm⟩
    exact hag.isIC hic

/-- **Problem 11.5(b), monotonicity in `τ`** (Börgers, p. 233). In an incentive compatible
deterministic mechanism, for ex ante types `τ < τ'` there is at most one ex post type `θ` with
`q(τ', θ) < q(τ, θ)`. -/
theorem problem_11_b_monotone (hM : M.IsSmooth C) (hs : M.IsStrictFOSD)
    (hd : K.IsDeterministic M) (h : K.IsIC M) :
    ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, τ < τ' →
      {θ ∈ M.postSet | K.q τ' θ < K.q τ θ}.Subsingleton := by
  obtain ⟨p, hanti, hp, -⟩ := (problem_11_b hM hs hd).1 h
  have hu := hd.isUnitAlloc
  intro τ hτ τ' hτ' hlt
  have key : ∀ θ ∈ {θ ∈ M.postSet | K.q τ' θ < K.q τ θ}, θ = p τ := by
    rintro θ ⟨hθ, h1⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · rw [((hp τ hτ).2 θ hθ).1 h2] at h1
      exact absurd (hu τ' hτ' θ hθ).1 (not_le.2 h1)
    · rw [((hp τ' hτ').2 θ hθ).2 ((hanti hτ hτ' hlt.le).trans_lt h2)] at h1
      exact absurd (hu τ hτ θ hθ).2 (not_le.2 h1)
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- The posted price `1/2`; the indifferent type `θ = 1/2` is served iff `τ < 1/2`. -/
noncomputable def splitIndifferent : SeqMechanism where
  q τ θ := if θ < 1 / 2 ∨ (θ = 1 / 2 ∧ 1 / 2 ≤ τ) then 0 else 1
  t τ θ := if θ < 1 / 2 ∨ (θ = 1 / 2 ∧ 1 / 2 ≤ τ) then 0 else 1 / 2

theorem prob_half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- **Problem 11.5(b), "only if", as printed is false** (Börgers, p. 233). In a model that satisfies
all assumptions of p. 205 the mechanism `splitIndifferent` is deterministic and incentive
compatible, but `q` is not increasing in `τ`. -/
theorem problem_11_b_only_if_printed_false :
    (linModel (1 / 2) prob_half_mem).IsPrinted 1 ∧
      splitIndifferent.IsDeterministic (linModel (1 / 2) prob_half_mem) ∧
      splitIndifferent.IsIC (linModel (1 / 2) prob_half_mem) ∧
      ¬∀ θ ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun τ => splitIndifferent.q τ θ) (Set.Icc 0 1) := by
  have hu : ∀ τ θ, splitIndifferent.u τ θ = max (θ - 1 / 2) 0 := by
    intro τ θ
    simp only [SeqMechanism.u, splitIndifferent]
    split_ifs with h
    · rw [max_eq_right (by rcases h with h | h <;> linarith)]
      ring
    · rw [not_or, not_lt] at h
      rw [max_eq_left (by linarith [h.1])]
      ring
  refine ⟨linModel_isPrinted _ (by norm_num) (by norm_num), fun τ _ θ _ => ?_,
    proposition_11_2.2 ⟨fun τ _ θ _ θ' _ => ?_, fun τ _ τ' _ => ?_⟩, fun h => ?_⟩
  · simp only [splitIndifferent]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hu]
    simp only [splitIndifferent]
    split_ifs
    · simp
    · linarith [le_max_left (θ - 1 / 2) 0]
  · refine le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_)
    simp only [hu]
  · have := h (1 / 2) prob_half_mem ⟨le_rfl, zero_le_one⟩ prob_half_mem (by norm_num)
    norm_num [splitIndifferent] at this

/-- The good is never sold; the payment depends on the report `θ` and has the mean zero. -/
noncomputable def meanZeroPayment : SeqMechanism where
  q _ _ := 0
  t _ θ := θ * (1 - θ) - 1 / 6

/-- **Problem 11.5(b), "if", as printed is false** (Börgers, p. 233). In the same model the
mechanism `meanZeroPayment` is deterministic, `q` is increasing in both types, and `t` satisfies the
formula of Proposition 11.4(ii), but it is not incentive compatible. (The formula fixes only the
expected transfer of every ex ante type.) -/
theorem problem_11_b_if_printed_false : (linModel (1 / 2) prob_half_mem).IsPrinted 1 ∧
    meanZeroPayment.IsDeterministic (linModel (1 / 2) prob_half_mem) ∧
    (∀ τ, Monotone (meanZeroPayment.q τ)) ∧ (∀ θ, Monotone fun τ => meanZeroPayment.q τ θ) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..1, meanZeroPayment.t τ θ * (linModel (1 / 2) prob_half_mem).dens τ θ =
        (∫ θ in (0 : ℝ)..1,
          θ * meanZeroPayment.q τ θ * (linModel (1 / 2) prob_half_mem).dens τ θ) +
        (∫ θ in (0 : ℝ)..1, (meanZeroPayment.t 0 θ - θ * meanZeroPayment.q 0 θ) *
          (linModel (1 / 2) prob_half_mem).dens 0 θ) +
        ∫ s in (0 : ℝ)..τ, ∫ θ in (0 : ℝ)..1,
          meanZeroPayment.q s θ * (linModel (1 / 2) prob_half_mem).dF s θ) ∧
    ¬meanZeroPayment.IsIC (linModel (1 / 2) prob_half_mem) := by
  have key : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ θ in (0 : ℝ)..1,
      (θ * (1 - θ) - 1 / 6) * (linModel (1 / 2) prob_half_mem).dens τ θ = 0 := by
    intro τ hτ
    have e : ∫ θ in (0 : ℝ)..1, (θ * (1 - θ) - 1 / 6) *
        (linModel (1 / 2) prob_half_mem).dens τ θ =
        ∫ θ in (0 : ℝ)..1, (θ * (1 - θ) - 1 / 6) * (1 + 1 / 2 * τ * (2 * θ - 1)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le zero_le_one] at hθ
      rw [linModel_dens prob_half_mem hτ hθ (Or.inl (by norm_num))]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x : ℝ => (x ^ 2 / 2 - x ^ 3 / 3 - x / 6) + 1 / 2 * τ *
          (-(x ^ 4 / 2) + x ^ 3 - 2 / 3 * x ^ 2 + x / 6))
        ((x * (1 - x) - 1 / 6) * (1 + 1 / 2 * τ * (2 * x - 1))) x := fun x _ => by
      have d1 := hasDerivAt_id' x
      have h1 := (((d1.pow 2).div_const 2).sub ((d1.pow 3).div_const 3)).sub (d1.div_const 6)
      have h2 := (((((d1.pow 4).div_const 2).neg).add (d1.pow 3)).sub
        ((d1.pow 2).const_mul (2 / 3))).add (d1.div_const 6)
      convert h1.add (h2.const_mul (1 / 2 * τ)) using 1
      norm_num
      ring
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  refine ⟨linModel_isPrinted _ (by norm_num) (by norm_num), fun _ _ _ _ => Or.inl rfl,
    fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun τ hτ => ?_, fun h => ?_⟩
  · simp only [meanZeroPayment, mul_zero, zero_mul, sub_zero, intervalIntegral.integral_zero,
      zero_add, add_zero]
    rw [key τ hτ, key 0 ⟨le_rfl, zero_le_one⟩]
  · have := h.1 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) prob_half_mem 0 ⟨le_rfl, zero_le_one⟩
    norm_num [SeqMechanism.u, meanZeroPayment] at this

end Borgers.DynamicDesign
