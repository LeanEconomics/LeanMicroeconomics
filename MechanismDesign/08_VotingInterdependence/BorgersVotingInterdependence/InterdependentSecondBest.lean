/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.InterdependentExample
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The second-best mechanism of the example

Problem 9.6(a) of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 163): the direct
mechanism which maximizes expected welfare among all incentive-compatible direct mechanisms in the
example of Section 9.2. Welfare is the expected sum of the utilities, not counting payments.

The optimal mechanism is a price for the alternative `a`. For a price `c - 1/2` agent 1 buys `a` if
`θ₁ > c`; he is indifferent if `θ₁ = c`, and then the decision can be the first best one
(`interdependentPriceRule`).

* `problem_9_a`: for every distribution of the signal on the square, also with atoms or dependent
  components, some price rule with `c` in `[0, 1]` maximizes expected welfare among all measurable
  incentive-compatible mechanisms.
* `problem_9_a_independent`: if `θ₁` and `θ₂` are independent and the distribution of `θ₁` has no
  atoms, then `c = 1 - E θ₂` is optimal, and every optimal rule agrees with this one almost surely.
* `problem_9_a_uniform`: for the uniform distribution no payments are needed. Agent 1 chooses his
  preferred alternative, and expected welfare is `9/8`; `problem_9_a_uniform_first_best`: the first
  best gives `7/6`.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- The gain in the sum of the utilities if `a` is chosen instead of `b`. -/
def interdependentGain (θ : ℝ × ℝ) : ℝ := θ.1 + θ.2 - 1

/-- The rule for the price `c - 1/2` of the alternative `a`: agent 1 gets `a` if `θ₁ > c`, and in
the case of indifference `θ₁ = c` the first best alternative is chosen. -/
noncomputable def interdependentPriceRule (c : ℝ) (θ : ℝ × ℝ) : ℝ :=
  if c < θ.1 then 1 else if θ.1 = c ∧ 1 < θ.1 + θ.2 then 1 else 0

/-- Expected welfare of the rule `q` if the signal has the distribution `P`. -/
noncomputable def interdependentExpectedWelfare (P : Measure (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) : ℝ :=
  ∫ θ, interdependentExampleWelfare (q θ) θ ∂P

theorem interdependentPriceRule_mem (c : ℝ) (θ : ℝ × ℝ) :
    interdependentPriceRule c θ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold interdependentPriceRule
  split_ifs <;> constructor <;> norm_num

theorem interdependentPriceRule_measurable (c : ℝ) : Measurable (interdependentPriceRule c) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
    (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

/-- The price rule with the price `c - 1/2` for `a` is incentive-compatible. -/
theorem interdependentPriceRule_ic (c : ℝ) :
    IsInterdependentExampleIC (interdependentPriceRule c)
      (fun θ => (c - 1 / 2) * interdependentPriceRule c θ) := by
  intro θ _ θ' _
  have e : ∀ θ' : ℝ × ℝ, interdependentExamplePayoff (interdependentPriceRule c)
      (fun θ => (c - 1 / 2) * interdependentPriceRule c θ) θ θ' =
        interdependentPriceRule c θ' * (θ.1 - c) + 1 / 2 := by
    intro θ'
    unfold interdependentExamplePayoff
    ring
  rw [e, e]
  have h := interdependentPriceRule_mem c θ'
  have h1 : interdependentPriceRule c θ' * (θ.1 - c) ≤
      interdependentPriceRule c θ * (θ.1 - c) := by
    rcases lt_trichotomy c θ.1 with hc | hc | hc
    · have : interdependentPriceRule c θ = 1 := by
        unfold interdependentPriceRule
        simp only [hc, ↓reduceIte]
      rw [this]
      exact mul_le_mul_of_nonneg_right h.2 (by linarith)
    · rw [← hc, sub_self, mul_zero, mul_zero]
    · have : interdependentPriceRule c θ = 0 := by
        unfold interdependentPriceRule
        simp only [hc.asymm, hc.ne, false_and, ↓reduceIte]
      rw [this, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos h.1 (by linarith)
  linarith

theorem interdependentGain_abs_le {θ : ℝ × ℝ} (hθ : θ ∈ interdependentSquare) :
    |interdependentGain θ| ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
  unfold interdependentGain
  rw [abs_le]
  constructor <;> linarith

theorem interdependentGain_measurable : Measurable interdependentGain :=
  (measurable_fst.add measurable_snd).sub_const 1

variable {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]

theorem interdependentGain_integrable (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) {q : ℝ × ℝ → ℝ}
    (hqm : Measurable q) (hq : IsInterdependentExampleRule q) :
    Integrable (fun θ => q θ * interdependentGain θ) P := by
  refine Integrable.of_bound (hqm.mul interdependentGain_measurable).aestronglyMeasurable 1 ?_
  filter_upwards [hP] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq θ hθ).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq θ hθ).2).trans (interdependentGain_abs_le hθ)

/-- Expected welfare is one plus the expected gain. -/
theorem interdependentExpectedWelfare_eq (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) {q : ℝ × ℝ → ℝ}
    (hqm : Measurable q) (hq : IsInterdependentExampleRule q) :
    interdependentExpectedWelfare P q = 1 + ∫ θ, q θ * interdependentGain θ ∂P := by
  have e : ∀ θ, interdependentExampleWelfare (q θ) θ = 1 + q θ * interdependentGain θ := by
    intro θ
    unfold interdependentExampleWelfare interdependentGain
    ring
  unfold interdependentExpectedWelfare
  simp only [e]
  rw [integral_add (integrable_const _) (interdependentGain_integrable hP hqm hq)]
  simp

/-- Among the prices there is a best one: the expected gain of the price rules attains its maximum
over `[0, 1]`. -/
theorem interdependentPriceRule_exists_max (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ d ∈ Set.Icc (0 : ℝ) 1,
      ∫ θ, interdependentPriceRule d θ * interdependentGain θ ∂P ≤
        ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P := by
  let G : ℝ → ℝ := fun c => ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P
  have hint : ∀ c, Integrable (fun θ => interdependentPriceRule c θ * interdependentGain θ) P :=
    fun c => interdependentGain_integrable hP (interdependentPriceRule_measurable c)
      fun θ _ => interdependentPriceRule_mem c θ
  have h1 : ∀ c, ∀ θ ∈ interdependentSquare,
      interdependentPriceRule c θ * interdependentGain θ ≤ 1 := fun c θ hθ =>
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (interdependentPriceRule_mem c θ).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (interdependentPriceRule_mem c θ).2).trans
        (interdependentGain_abs_le hθ))
  have husc : UpperSemicontinuousOn G (Set.Icc 0 1) := by
    refine UpperSemicontinuous.upperSemicontinuousOn (fun c y hy => ?_) _
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨u, hu, hu'⟩ := Filter.exists_seq_forall_of_frequently hcon
    -- Fatou's lemma for the nonnegative functions `1 - gain`
    let F : ℝ → ℝ × ℝ → ENNReal := fun c θ =>
      ENNReal.ofReal (1 - interdependentPriceRule c θ * interdependentGain θ)
    have hF : ∀ c, ∫⁻ θ, F c θ ∂P = ENNReal.ofReal (1 - G c) := by
      intro c
      have h2 : Integrable (fun θ => 1 - interdependentPriceRule c θ * interdependentGain θ) P :=
        (integrable_const (1 : ℝ)).sub (hint c)
      have h3 := ofReal_integral_eq_lintegral_ofReal h2 (by
        filter_upwards [hP] with θ hθ
        exact sub_nonneg.2 (h1 c θ hθ))
      rw [integral_sub (integrable_const _) (hint c), integral_const, probReal_univ,
        one_smul] at h3
      exact h3.symm
    have hFm : ∀ c, Measurable (F c) := fun c =>
      ENNReal.measurable_ofReal.comp (measurable_const.sub
        ((interdependentPriceRule_measurable c).mul interdependentGain_measurable))
    have hpt : ∀ θ, F c θ ≤ Filter.liminf (fun n => F (u n) θ) Filter.atTop := by
      intro θ
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      have key : ∀ᶠ d in nhds c, interdependentPriceRule d θ * interdependentGain θ ≤
          interdependentPriceRule c θ * interdependentGain θ := by
        rcases lt_trichotomy c θ.1 with hc | hc | hc
        · filter_upwards [gt_mem_nhds hc] with d hd
          unfold interdependentPriceRule
          simp only [hc, hd, ↓reduceIte, le_refl]
        · refine Filter.Eventually.of_forall fun d => ?_
          have hd := interdependentPriceRule_mem d θ
          rcases le_or_gt (interdependentGain θ) 0 with hg | hg
          · have : interdependentPriceRule c θ = 0 := by
              unfold interdependentPriceRule interdependentGain at *
              have h2 : ¬ 1 < θ.1 + θ.2 := by linarith
              simp only [hc, lt_irrefl, h2, and_false, ↓reduceIte]
            rw [this, zero_mul]
            exact mul_nonpos_of_nonneg_of_nonpos hd.1 hg
          · have : interdependentPriceRule c θ = 1 := by
              unfold interdependentPriceRule interdependentGain at *
              have h2 : 1 < θ.1 + θ.2 := by linarith
              simp only [hc, lt_irrefl, h2, and_self, ↓reduceIte]
            rw [this]
            exact mul_le_mul_of_nonneg_right hd.2 hg.le
        · filter_upwards [lt_mem_nhds hc] with d hd
          unfold interdependentPriceRule
          simp only [hc.asymm, hd.asymm, hc.ne, hd.ne, false_and, ↓reduceIte, le_refl]
      filter_upwards [hu.eventually key] with n hn
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (1 - G c) ≤ ENNReal.ofReal (1 - y) := by
      calc ENNReal.ofReal (1 - G c) = ∫⁻ θ, F c θ ∂P := (hF c).symm
        _ ≤ ∫⁻ θ, Filter.liminf (fun n => F (u n) θ) Filter.atTop ∂P := lintegral_mono hpt
        _ ≤ Filter.liminf (fun n => ∫⁻ θ, F (u n) θ ∂P) Filter.atTop :=
          lintegral_liminf_le fun n => hFm (u n)
        _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (1 - y)) Filter.atTop := by
          refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
          rw [hF]
          exact ENNReal.ofReal_le_ofReal (by linarith [not_lt.1 (hu' n)])
        _ = ENNReal.ofReal (1 - y) := Filter.liminf_const _
    have h3 : G c ≤ 1 := by
      calc G c ≤ ∫ _, (1 : ℝ) ∂P := by
            refine integral_mono_ae (hint c) (integrable_const _) ?_
            filter_upwards [hP] with θ hθ
            exact h1 c θ hθ
        _ = 1 := by simp
    have hy' : G c < y := hy
    rcases le_or_gt y 1 with h4 | h4
    · rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
      linarith
    · -- no price rule has a gain above one
      have h5 : G (u 0) ≤ 1 := by
        calc G (u 0) ≤ ∫ _, (1 : ℝ) ∂P := by
              refine integral_mono_ae (hint _) (integrable_const _) ?_
              filter_upwards [hP] with θ hθ
              exact h1 _ θ hθ
          _ = 1 := by simp
      linarith [not_lt.1 (hu' 0)]
  obtain ⟨c, hc, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (Set.nonempty_Icc.2 zero_le_one) isCompact_Icc husc
  exact ⟨c, hc, fun d hd => hmax hd⟩

/-- **Problem 9.6(a)** (Börgers, p. 163), for an arbitrary distribution `P` of the signal on the
square. There is a price `c - 1/2` for the alternative `a`, with `c` in `[0, 1]`, such that the
price rule maximizes expected welfare among all measurable decision rules which are part of an
incentive-compatible mechanism. -/
theorem problem_9_a (hP : ∀ᵐ θ ∂P, θ ∈ interdependentSquare) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      IsInterdependentExampleIC (interdependentPriceRule c)
        (fun θ => (c - 1 / 2) * interdependentPriceRule c θ) ∧
      ∀ q t : ℝ × ℝ → ℝ, Measurable q → IsInterdependentExampleRule q →
        IsInterdependentExampleIC q t → interdependentExpectedWelfare P q ≤
          interdependentExpectedWelfare P (interdependentPriceRule c) := by
  obtain ⟨c, hc, hmax⟩ := interdependentPriceRule_exists_max hP
  refine ⟨c, hc, interdependentPriceRule_ic c, fun q t hqm hq hIC => ?_⟩
  rw [interdependentExpectedWelfare_eq hP hqm hq, interdependentExpectedWelfare_eq hP
    (interdependentPriceRule_measurable c) fun θ _ => interdependentPriceRule_mem c θ]
  refine add_le_add le_rfl ?_
  have hm := claim_9_2_monotone hIC
  -- every upper level set of the rule is dominated by a price rule
  have hlevel : ∀ s : ℝ, 0 ≤ s → ∃ d ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ interdependentSquare,
      {θ | s < q θ}.indicator interdependentGain θ ≤
        interdependentPriceRule d θ * interdependentGain θ := by
    intro s _
    let S : Set ℝ := insert 1 {x | ∃ θ ∈ interdependentSquare, θ.1 = x ∧ s < q θ}
    have hS0 : ∀ x ∈ S, 0 ≤ x := by
      rintro x (rfl | ⟨θ, hθ, rfl, -⟩)
      · exact zero_le_one
      · exact hθ.1.1
    have hSb : BddBelow S := ⟨0, hS0⟩
    refine ⟨sInf S, ⟨le_csInf ⟨1, Set.mem_insert _ _⟩ hS0, csInf_le hSb (Set.mem_insert _ _)⟩,
      fun θ hθ => ?_⟩
    rcases lt_trichotomy (sInf S) θ.1 with hd | hd | hd
    · obtain ⟨x, hx, hxθ⟩ := exists_lt_of_csInf_lt ⟨1, Set.mem_insert _ _⟩ hd
      have h1 : s < q θ := by
        rcases hx with rfl | ⟨θ', hθ', rfl, hs'⟩
        · exact absurd hxθ (not_lt.2 hθ.1.2)
        · exact hs'.trans_le (hm θ' hθ' θ hθ hxθ)
      rw [Set.indicator_of_mem (by exact h1)]
      unfold interdependentPriceRule
      simp only [hd, ↓reduceIte, one_mul, le_refl]
    · by_cases hg : 0 < interdependentGain θ
      · have : interdependentPriceRule (sInf S) θ = 1 := by
          unfold interdependentPriceRule
          unfold interdependentGain at hg
          have h2 : 1 < θ.1 + θ.2 := by linarith
          simp only [hd, lt_irrefl, h2, and_self, ↓reduceIte]
        rw [this, one_mul]
        exact Set.indicator_le_self' (fun _ _ => hg.le) θ
      · have : interdependentPriceRule (sInf S) θ = 0 := by
          unfold interdependentPriceRule
          unfold interdependentGain at hg
          have h2 : ¬ 1 < θ.1 + θ.2 := by linarith
          simp only [hd, lt_irrefl, h2, and_false, ↓reduceIte]
        rw [this, zero_mul]
        by_cases h1 : θ ∈ {θ | s < q θ}
        · rw [Set.indicator_of_mem h1]
          exact not_lt.1 hg
        · rw [Set.indicator_of_notMem h1]
    · have h1 : θ ∉ {θ | s < q θ} := fun h1 =>
        absurd (csInf_le hSb (Set.mem_insert_of_mem _ ⟨θ, hθ, rfl, h1⟩)) (not_le.2 hd)
      rw [Set.indicator_of_notMem h1]
      unfold interdependentPriceRule
      simp only [hd.asymm, hd.ne, false_and, ↓reduceIte, zero_mul, le_refl]
  -- the gain is the integral of the gains of the level sets
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hνp : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let H : ℝ × ℝ → ℝ → ℝ := fun θ s => {θ | s < q θ}.indicator interdependentGain θ
  have hHm : Measurable (Function.uncurry H) := by
    have : Function.uncurry H = {p : (ℝ × ℝ) × ℝ | p.2 < q p.1}.indicator
        (fun p => interdependentGain p.1) := by
      funext p
      simp only [Function.uncurry, H, Set.indicator, Set.mem_ofPred_eq]
    rw [this]
    exact (interdependentGain_measurable.comp measurable_fst).indicator
      (measurableSet_lt measurable_snd (hqm.comp measurable_fst))
  have hHi : Integrable (Function.uncurry H) (P.prod ν) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable 1 ?_
    have : ∀ᵐ p ∂P.prod ν, p.1 ∈ interdependentSquare :=
      Measure.quasiMeasurePreserving_fst.ae hP
    filter_upwards [this] with p hp
    change ‖{θ | p.2 < q θ}.indicator interdependentGain p.1‖ ≤ 1
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact interdependentGain_abs_le hp
  have e1 : ∫ θ, q θ * interdependentGain θ ∂P = ∫ θ, ∫ s, H θ s ∂ν ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hP] with θ hθ
    have hqθ := hq θ hθ
    have e2 : ∀ s, H θ s = (Set.Iio (q θ)).indicator (fun _ => interdependentGain θ) s := by
      intro s
      simp only [H, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio]
    simp only [e2]
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul]
    congr 1
    have e3 : Set.Iio (q θ) ∩ Set.Ioc 0 1 =ᵐ[volume] Set.Ioc 0 (q θ) := by
      have h1 : Set.Iio (q θ) ∩ Set.Ioc 0 1 = Set.Ioo 0 (q θ) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hqθ.2⟩⟩
      rw [h1]
      exact Ioo_ae_eq_Ioc
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, measure_congr e3,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hqθ.1]
  rw [e1, integral_integral_swap hHi]
  calc ∫ s, ∫ θ, H θ s ∂P ∂ν
      ≤ ∫ _, ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P ∂ν := by
        refine integral_mono_ae hHi.integral_prod_right (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hHi.prod_left_ae] with s hs hsi
        obtain ⟨d, hd, hle⟩ := hlevel s hs.1.le
        refine le_trans (integral_mono_ae hsi (interdependentGain_integrable hP
          (interdependentPriceRule_measurable d) fun θ _ => interdependentPriceRule_mem d θ) ?_)
          (hmax d hd)
        filter_upwards [hP] with θ hθ
        exact hle θ hθ
    _ = ∫ θ, interdependentPriceRule c θ * interdependentGain θ ∂P := by simp

/-- **Problem 9.6(a)** (Börgers, p. 163) for independent components: `θ₁` has the distribution `P₁`
without atoms and `θ₂` the distribution `P₂` with mean `m`. The optimal mechanism chooses `a` if
`θ₁ > 1 - m`, for the payment `1/2 - m` of agent 1, and every optimal incentive-compatible rule
agrees with this rule almost surely. -/
theorem problem_9_a_independent {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [NullSingletonClass P₁] (h₁ : ∀ᵐ x ∂P₁, x ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : ∀ᵐ y ∂P₂, y ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : ∫ y, y ∂P₂ = m) :
    let r : ℝ × ℝ → ℝ := fun θ => if 1 - m < θ.1 then 1 else 0
    IsInterdependentExampleIC r (fun θ => (1 / 2 - m) * r θ) ∧
      interdependentExpectedWelfare (P₁.prod P₂) r = 1 + ∫ x, max 0 (x + m - 1) ∂P₁ ∧
      ∀ q t : ℝ × ℝ → ℝ, Measurable q → IsInterdependentExampleRule q →
        IsInterdependentExampleIC q t →
          interdependentExpectedWelfare (P₁.prod P₂) q ≤
            interdependentExpectedWelfare (P₁.prod P₂) r ∧
          (interdependentExpectedWelfare (P₁.prod P₂) q =
            interdependentExpectedWelfare (P₁.prod P₂) r → q =ᵐ[P₁.prod P₂] r) := by
  intro r
  have hP : ∀ᵐ θ ∂P₁.prod P₂, θ ∈ interdependentSquare := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
      Measure.quasiMeasurePreserving_snd.ae h₂] with θ h h'
    exact ⟨h, h'⟩
  have hrm : Measurable r :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      measurable_const
  have hr : IsInterdependentExampleRule r := by
    intro θ _
    simp only [r]
    split_ifs <;> constructor <;> norm_num
  have hrIC : IsInterdependentExampleIC r (fun θ => (1 / 2 - m) * r θ) := by
    intro θ _ θ' _
    unfold interdependentExamplePayoff
    simp only [r]
    split_ifs <;> linarith
  have hint₂ : Integrable (fun y : ℝ => y) P₂ := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [h₂] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  -- the gain of a rule which depends on the first component only
  have hgain : ∀ f : ℝ → ℝ, Integrable (fun θ : ℝ × ℝ => f θ.1 * interdependentGain θ)
      (P₁.prod P₂) → ∫ θ, f θ.1 * interdependentGain θ ∂P₁.prod P₂ =
        ∫ x, f x * (x + m - 1) ∂P₁ := by
    intro f hf
    rw [integral_prod _ hf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [interdependentGain]
    rw [integral_const_mul]
    congr 1
    have e : ∀ y : ℝ, x + y - 1 = (x - 1) + y := fun y => by ring
    simp only [e]
    rw [integral_add (integrable_const _) hint₂, hm, integral_const, probReal_univ, one_smul]
  have hpos : Integrable (fun x => max 0 (x + m - 1)) P₁ := by
    refine Integrable.of_bound (by fun_prop) (1 + |m|) ?_
    filter_upwards [h₁] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) ?_
    linarith [hx.2, le_abs_self m]
  have hrW : interdependentExpectedWelfare (P₁.prod P₂) r = 1 + ∫ x, max 0 (x + m - 1) ∂P₁ := by
    rw [interdependentExpectedWelfare_eq hP hrm hr]
    congr 1
    refine (hgain (fun x => if 1 - m < x then 1 else 0)
      (interdependentGain_integrable hP hrm hr)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    split_ifs with h
    · rw [one_mul, max_eq_right (by linarith)]
    · rw [zero_mul, max_eq_left (by linarith)]
  refine ⟨hrIC, hrW, fun q t hqm hq hIC => ?_⟩
  obtain ⟨C, hC, hCq⟩ := (claim_9_2_dimension hIC).2
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hae : q =ᵐ[P₁.prod P₂] fun θ => q (θ.1, 0) := by
    filter_upwards [hP, Measure.quasiMeasurePreserving_fst.ae (hC.ae_notMem P₁)] with θ hθ hθC
    exact hCq θ.1 ⟨hθ.1, hθC⟩ θ.2 hθ.2 0 h0
  have hqm' : Measurable fun x : ℝ => q (x, 0) := hqm.comp (measurable_id.prodMk measurable_const)
  have hqI : Integrable (fun θ : ℝ × ℝ => q (θ.1, 0) * interdependentGain θ) (P₁.prod P₂) :=
    (interdependentGain_integrable hP hqm hq).congr (by
      filter_upwards [hae] with θ hθ
      rw [hθ])
  have hqW : interdependentExpectedWelfare (P₁.prod P₂) q =
      1 + ∫ x, q (x, 0) * (x + m - 1) ∂P₁ := by
    rw [interdependentExpectedWelfare_eq hP hqm hq, ← hgain _ hqI]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with θ hθ
    rw [← hθ]
  have hqb : ∀ᵐ x ∂P₁, 0 ≤ max 0 (x + m - 1) - q (x, 0) * (x + m - 1) := by
    filter_upwards [h₁] with x hx
    have h := hq (x, 0) ⟨hx, h0⟩
    rcases le_total 0 (x + m - 1) with h' | h'
    · rw [max_eq_right h']
      nlinarith [h.2]
    · rw [max_eq_left h']
      nlinarith [h.1]
  have hqI' : Integrable (fun x => q (x, 0) * (x + m - 1)) P₁ := by
    refine Integrable.of_bound (hqm'.mul (by fun_prop)).aestronglyMeasurable (1 + |m|) ?_
    filter_upwards [h₁] with x hx
    have h := hq (x, 0) ⟨hx, h0⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
    have h3 : |x + m - 1| ≤ 1 + |m| := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, le_abs_self m, neg_abs_le m]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans h3
  have hdiff : ∫ x, (max 0 (x + m - 1) - q (x, 0) * (x + m - 1)) ∂P₁ =
      ∫ x, max 0 (x + m - 1) ∂P₁ - ∫ x, q (x, 0) * (x + m - 1) ∂P₁ := integral_sub hpos hqI'
  constructor
  · rw [hqW, hrW]
    have := integral_nonneg_of_ae hqb
    linarith
  · intro heq
    rw [hqW, hrW] at heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hqb (hpos.sub hqI')).1 (by
      rw [hdiff]
      linarith)
    have hx : ∀ᵐ x ∂P₁, q (x, 0) = if 1 - m < x then 1 else 0 := by
      filter_upwards [hz, (Set.countable_singleton (1 - m)).ae_notMem P₁] with x hx hne
      have hne' : x ≠ 1 - m := hne
      have hx' : max 0 (x + m - 1) - q (x, 0) * (x + m - 1) = 0 := hx
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [max_eq_left (by linarith)] at hx'
        simp only [h.asymm, ↓reduceIte]
        have : q (x, 0) * (x + m - 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      · rw [max_eq_right (by linarith)] at hx'
        simp only [h, ↓reduceIte]
        have : (1 - q (x, 0)) * (x + m - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
    filter_upwards [hae, Measure.quasiMeasurePreserving_fst.ae hx] with θ h h'
    rw [h]
    exact h'

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def interdependentUnitUniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem interdependentUnitUniform_prob : IsProbabilityMeasure interdependentUnitUniform :=
  ⟨by simp [interdependentUnitUniform]⟩

theorem interdependentUnitUniform_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂interdependentUnitUniform = ∫ x in (0 : ℝ)..1, f x := by
  rw [interdependentUnitUniform, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- **Problem 9.6(a)** (Börgers, p. 163) for the uniform distribution on the square: the optimal
mechanism has no payments, `a` is chosen if `θ₁ > 1/2`, which is the choice agent 1 makes himself.
Expected welfare is `9/8`, and every optimal rule agrees with this one almost surely. -/
theorem problem_9_a_uniform :
    let P := interdependentUnitUniform.prod interdependentUnitUniform
    let r : ℝ × ℝ → ℝ := fun θ => if 1 / 2 < θ.1 then 1 else 0
    IsInterdependentExampleIC r (fun _ => 0) ∧ interdependentExpectedWelfare P r = 9 / 8 ∧
      ∀ q t : ℝ × ℝ → ℝ, Measurable q → IsInterdependentExampleRule q →
        IsInterdependentExampleIC q t → interdependentExpectedWelfare P q ≤ 9 / 8 ∧
          (interdependentExpectedWelfare P q = 9 / 8 → q =ᵐ[P] r) := by
  intro P r
  have := interdependentUnitUniform_prob
  have : NullSingletonClass interdependentUnitUniform := by
    unfold interdependentUnitUniform
    infer_instance
  have hmem : ∀ᵐ x ∂interdependentUnitUniform, x ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hmean : ∫ y, y ∂interdependentUnitUniform = 1 / 2 := by
    rw [interdependentUnitUniform_integral, integral_id]
    norm_num
  have key := problem_9_a_independent hmem hmem hmean
  have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e2 : (1 : ℝ) / 2 - 1 / 2 = 0 := by norm_num
  simp only [e1, e2, zero_mul] at key
  have hval : ∫ x, max 0 (x + 1 / 2 - 1) ∂interdependentUnitUniform = 1 / 8 := by
    rw [interdependentUnitUniform_integral]
    have hc : Continuous fun x : ℝ => max 0 (x + 1 / 2 - 1) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), max 0 (x + 1 / 2 - 1) =
        ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      exact max_eq_left (by linarith [hx.2])
    have h2 : ∫ x in (1 / 2 : ℝ)..1, max 0 (x + 1 / 2 - 1) =
        ∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [max_eq_right (by linarith [hx.1])]
      ring
    rw [h1, h2, intervalIntegral.integral_zero, intervalIntegral.integral_sub
      intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const]
    norm_num
  obtain ⟨k1, k2, k3⟩ := key
  rw [hval] at k2
  have k2' : interdependentExpectedWelfare P r = 9 / 8 := k2.trans (by norm_num)
  refine ⟨k1, k2', fun q t hqm hq hIC => ?_⟩
  have h := k3 q t hqm hq hIC
  rw [← k2']
  exact h

/-- For the uniform distribution the first best rules have the expected welfare `7/6`, which is more
than the maximum `9/8` for incentive-compatible mechanisms (Börgers, pp. 157 and 163). -/
theorem problem_9_a_uniform_first_best {q : ℝ × ℝ → ℝ}
    (hq : IsInterdependentExampleFirstBest q) :
    interdependentExpectedWelfare (interdependentUnitUniform.prod interdependentUnitUniform) q =
      7 / 6 := by
  have := interdependentUnitUniform_prob
  have hmem : ∀ᵐ x ∂interdependentUnitUniform, x ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hP : ∀ᵐ θ ∂interdependentUnitUniform.prod interdependentUnitUniform,
      θ ∈ interdependentSquare := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae hmem] with θ h h'
    exact ⟨h, h'⟩
  have e : interdependentExpectedWelfare
      (interdependentUnitUniform.prod interdependentUnitUniform) q =
        ∫ θ : ℝ × ℝ, max 1 (θ.1 + θ.2)
          ∂interdependentUnitUniform.prod interdependentUnitUniform := by
    refine integral_congr_ae ?_
    filter_upwards [hP] with θ hθ
    unfold interdependentExampleWelfare
    rcases lt_trichotomy 1 (θ.1 + θ.2) with h | h | h
    · rw [(hq θ hθ).1 h, max_eq_right h.le]
      ring
    · rw [← h, max_self]
      ring
    · rw [(hq θ hθ).2 h, max_eq_left h.le]
      ring
  have hint : Integrable (fun θ : ℝ × ℝ => max 1 (θ.1 + θ.2))
      (interdependentUnitUniform.prod interdependentUnitUniform) := by
    refine Integrable.of_bound (by fun_prop) 2 ?_
    filter_upwards [hP] with θ hθ
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    exact max_le (by norm_num) (by linarith)
  rw [e, integral_prod _ hint]
  have hin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∫ y, max 1 (x + y) ∂interdependentUnitUniform = 1 + x ^ 2 / 2 := by
    intro x hx
    rw [interdependentUnitUniform_integral]
    have hc : Continuous fun y : ℝ => max 1 (x + y) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - x)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ y in (0 : ℝ)..(1 - x), max 1 (x + y) = ∫ _ in (0 : ℝ)..(1 - x), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith [hx.2])] at hy
      exact max_eq_left (by linarith [hy.2])
    have h2 : ∫ y in (1 - x)..1, max 1 (x + y) = ∫ y in (1 - x)..1, (x + y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith [hx.1])] at hy
      exact max_eq_right (by linarith [hy.1])
    rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_add
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  calc ∫ x, ∫ y, max 1 (x + y) ∂interdependentUnitUniform ∂interdependentUnitUniform
      = ∫ x, (1 + x ^ 2 / 2) ∂interdependentUnitUniform := by
        refine integral_congr_ae ?_
        filter_upwards [hmem] with x hx
        exact hin x hx
    _ = 7 / 6 := by
        rw [interdependentUnitUniform_integral, intervalIntegral.integral_add
          intervalIntegrable_const ((continuous_pow 2).div_const 2 |>.intervalIntegrable _ _),
          intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
        norm_num

end Borgers.VotingInterdependence
