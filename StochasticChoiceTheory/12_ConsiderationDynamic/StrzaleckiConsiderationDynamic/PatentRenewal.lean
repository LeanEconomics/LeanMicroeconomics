/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import StrzaleckiConsiderationDynamic.UniformShocks

/-!
# Patent renewal

Strzalecki, *Stochastic Choice Theory*, Example 12.2 (p. 160), after Pakes (1986): in every period
the owner of a patent can renew it at the cost `c_t` and receive the reward `ε_t`, or let it lapse
forever. The rewards follow a Markov process.

* The horizon is finite; `renewalValue n` is the utility of renewing if `n` further periods follow,
  and `c n` is the cost in this period.
* The optimal decision has a threshold (`example_12_2_threshold`) if a higher reward today makes
  high rewards tomorrow more likely (`StochMono`). The book does not state this assumption, and
  without it the claim fails (`example_12_2_no_threshold`).
* The book says that the thresholds decrease. This is false even for independent uniform rewards and
  a constant cost (`example_12_2_decreasing_printed_false`). If the costs do not fall over time and
  the Markov process is the same in all periods, then the thresholds do not decrease
  (`example_12_2_thresholds_increase`).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory

/-- The **utility of renewing the patent** in Example 12.2 (Strzalecki, p. 160) if `n` further
periods follow and the current reward is `s`: the reward minus the cost plus the discounted expected
value of the better decision in the next period, where lapsing has the value zero. -/
noncomputable def renewalValue (κ : Kernel ℝ ℝ) (c : ℕ → ℝ) (δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => s - c 0
  | n + 1 => fun s => s - c (n + 1) + δ * ∫ t, max (renewalValue κ c δ n t) 0 ∂κ s

/-- A Markov kernel is **stochastically monotone** if a higher state today makes high states
tomorrow more likely. -/
def StochMono (κ : Kernel ℝ ℝ) : Prop :=
  ∀ s s' : ℝ, s ≤ s' → ∀ S : Set ℝ, IsUpperSet S → κ s S ≤ κ s' S

/-- The expected size of the reward tomorrow is finite and grows at most linearly in the reward
today. -/
def LinearGrowth (κ : Kernel ℝ ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, Integrable id (κ s) ∧ ∫ t, |t| ∂κ s ≤ A + B * |s|

/-- **Autoregressive rewards** `ε' = a ε + η` with `a ≥ 0`, where `η` has the distribution `μ` with
a mean, are an instance of the two assumptions. -/
theorem autoregressive_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      (∀ s, κ s = μ.map fun t => a * s + t) ∧ LinearGrowth κ ∧ StochMono κ := by
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ μ).map fun p => a * p.1 + p.2
  have h1 : ∀ s, κ s = μ.map fun t => a * s + t := by
    intro s
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine ⟨κ, Kernel.IsMarkovKernel.map _ (by fun_prop), h1,
    ⟨∫ t, |t| ∂μ, a, integral_nonneg fun _ => abs_nonneg _, ha, fun s => ?_⟩,
    fun s s' hs S hS => ?_⟩
  · have hi : Integrable (fun t => a * s + t) μ := (integrable_const _).add hμ
    rw [h1]
    refine ⟨(integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 hi, ?_⟩
    rw [integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
    have h2 : Integrable (fun t : ℝ => |t|) μ := hμ.abs
    refine (integral_mono hi.abs ((integrable_const (a * |s|)).add h2) fun t => ?_).trans_eq ?_
    · refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg ha]
      rfl
    · rw [integral_add' (integrable_const _) h2, integral_const, probReal_univ, one_smul, add_comm]
  · have hm : MeasurableSet S := hS.ordConnected.measurableSet
    rw [h1, h1, Measure.map_apply (by fun_prop) hm, Measure.map_apply (by fun_prop) hm]
    refine measure_mono fun t ht => hS ?_ ht
    have h2 := mul_le_mul_of_nonneg_left hs ha
    simp only
    linarith

/-- Under a stochastically monotone kernel the expectation of a nonnegative increasing function is
increasing. -/
theorem StochMono.integral_mono {κ : Kernel ℝ ℝ} (h : StochMono κ) {f : ℝ → ℝ} (hf : Monotone f)
    (h0 : ∀ t, 0 ≤ f t) (hi : ∀ s, Integrable f (κ s)) : Monotone fun s => ∫ t, f t ∂κ s := by
  intro s s' hs
  have key : ∀ s, ∫⁻ t, ENNReal.ofReal (f t) ∂κ s = ∫⁻ a in Set.Ioi (0 : ℝ), κ s {t | a < f t} :=
    fun s => lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0)
      hf.measurable.aemeasurable
  simp only
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hf.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
      hf.measurable.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [← ofReal_integral_eq_lintegral_ofReal (hi s') (Filter.Eventually.of_forall h0)]
    exact ENNReal.ofReal_ne_top
  · rw [key, key]
    exact lintegral_mono fun a => h s s' hs _ fun t t' ht hat => lt_of_lt_of_le hat (hf ht)

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]

/-- The utility of renewing is measurable and grows at most linearly, so that all expectations are
finite. -/
theorem renewalValue_growth (hg : LinearGrowth κ) (c : ℕ → ℝ) (δ : ℝ) (n : ℕ) :
    Measurable (renewalValue κ c δ n) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, |renewalValue κ c δ n s| ≤ A + B * |s|) ∧
      ∀ s, Integrable (fun t => max (renewalValue κ c δ n t) 0) (κ s) := by
  obtain ⟨A, B, hA, hB, hκ⟩ := hg
  have hint : ∀ {f : ℝ → ℝ}, Measurable f →
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, |f s| ≤ A + B * |s|) →
        ∀ s, Integrable (fun t => max (f t) 0) (κ s) := by
    rintro f hf ⟨A', B', -, -, hf'⟩ s
    have h1 : Integrable (fun t : ℝ => A' + B' * |t|) (κ s) :=
      (integrable_const A').add ((hκ s).1.abs.const_mul B')
    refine (Integrable.mono' h1 hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hf')).sup (integrable_const 0)
  induction n with
  | zero =>
    have hm : Measurable (renewalValue κ c δ 0) := measurable_id.sub_const (c 0)
    have hb : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s, |renewalValue κ c δ 0 s| ≤ A + B * |s| := by
      refine ⟨|c 0|, 1, abs_nonneg _, zero_le_one, fun s => ?_⟩
      change |s - c 0| ≤ _
      rw [one_mul, add_comm]
      exact abs_sub s (c 0)
    exact ⟨hm, hb, hint hm hb⟩
  | succ n ih =>
    obtain ⟨hm, ⟨A', B', hA', hB', hW⟩, hi⟩ := ih
    have hmax : Measurable fun t => max (renewalValue κ c δ n t) 0 := hm.max measurable_const
    have hm' : Measurable (renewalValue κ c δ (n + 1)) :=
      (measurable_id.sub_const (c (n + 1))).add
        ((hmax.stronglyMeasurable.integral_kernel (κ := κ)).measurable.const_mul δ)
    have hb : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ s, |renewalValue κ c δ (n + 1) s| ≤ A + B * |s| := by
      refine ⟨|c (n + 1)| + |δ| * (A' + B' * A), 1 + |δ| * (B' * B), by positivity, by positivity,
        fun s => ?_⟩
      have h1 : |∫ t, max (renewalValue κ c δ n t) 0 ∂κ s| ≤ A' + B' * (A + B * |s|) := by
        have h2 : Integrable (fun t : ℝ => A' + B' * |t|) (κ s) :=
          (integrable_const A').add ((hκ s).1.abs.const_mul B')
        have h3 : |∫ t, max (renewalValue κ c δ n t) 0 ∂κ s| ≤ ∫ t, (A' + B' * |t|) ∂κ s :=
          norm_integral_le_of_norm_le (f := fun t => max (renewalValue κ c δ n t) 0) h2
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              exact max_le ((le_abs_self _).trans (hW t))
                (add_nonneg hA' (mul_nonneg hB' (abs_nonneg t))))
        refine h3.trans ?_
        have h6 : Integrable (fun t : ℝ => |t|) (κ s) := (hκ s).1.abs
        rw [integral_add (integrable_const A') (h6.const_mul B'), integral_const,
          probReal_univ, one_smul, integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hκ s).2 hB')
      have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
      change |s - c (n + 1) + δ * ∫ t, max (renewalValue κ c δ n t) 0 ∂κ s| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h5 := abs_sub s (c (n + 1))
      nlinarith
    exact ⟨hm', hb, hint hm' hb⟩

/-- The utility of renewing increases in the reward at least one for one. -/
theorem renewalValue_mono (hg : LinearGrowth κ) (hκ : StochMono κ) (c : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) : Monotone fun s => renewalValue κ c δ n s - s := by
  induction n with
  | zero =>
    intro s s' _
    change s - c 0 - s ≤ s' - c 0 - s'
    linarith
  | succ n ih =>
    intro s s' hs
    have h1 : Monotone fun t => max (renewalValue κ c δ n t) 0 := by
      intro t t' ht
      have h2 := ih ht
      simp only at h2
      exact max_le_max (by linarith) le_rfl
    have h3 := mul_le_mul_of_nonneg_left (hκ.integral_mono h1 (fun _ => le_max_right _ _)
      (renewalValue_growth hg c δ n).2.2 hs) hδ
    simp only at h3
    change s - c (n + 1) + δ * _ - s ≤ s' - c (n + 1) + δ * _ - s'
    linarith

/-- The number `τ` is the **threshold** of the decision with `n` further periods: renewing is
strictly better above `τ` and strictly worse below `τ`. -/
def IsThreshold (κ : Kernel ℝ ℝ) (c : ℕ → ℝ) (δ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  (∀ s, τ < s → 0 < renewalValue κ c δ n s) ∧ ∀ s, s < τ → renewalValue κ c δ n s < 0

/-- **Example 12.2, the optimal decision has a threshold** (Strzalecki, p. 160; Pakes, 1986), for a
stochastically monotone Markov process of the rewards and every horizon. The threshold is
deterministic, unique and at most the cost. -/
theorem example_12_2_threshold (hg : LinearGrowth κ) (hκ : StochMono κ) (c : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) : ∃ τ, IsThreshold κ c δ n τ ∧ τ ≤ c n ∧
      ∀ τ', IsThreshold κ c δ n τ' → τ' = τ := by
  have hm := renewalValue_mono hg hκ c hδ n
  have hstrict : ∀ s s', s < s' → renewalValue κ c δ n s < renewalValue κ c δ n s' := by
    intro s s' hs
    have h1 := hm hs.le
    simp only at h1
    linarith
  let S : Set ℝ := {s | 0 ≤ renewalValue κ c δ n s}
  have hcS : c n ∈ S := by
    cases n with
    | zero =>
      change 0 ≤ c 0 - c 0
      rw [sub_self]
    | succ n =>
      change 0 ≤ c (n + 1) - c (n + 1) + δ * _
      rw [sub_self, zero_add]
      exact mul_nonneg hδ (integral_nonneg fun _ => le_max_right _ _)
  have hlow : BddBelow S := by
    refine ⟨min 0 (-renewalValue κ c δ n 0), fun s hs => ?_⟩
    by_contra hlt
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 hlt)
    have h3 := hm h1.le
    simp only at h3
    have h4 : 0 ≤ renewalValue κ c δ n s := hs
    linarith
  have hτ : IsThreshold κ c δ n (sInf S) := by
    constructor
    · intro s hs
      obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨_, hcS⟩ hs
      exact lt_of_le_of_lt ht (hstrict t s hts)
    · intro s hs
      exact not_le.1 fun h1 => absurd (csInf_le hlow h1) (not_le.2 hs)
  refine ⟨sInf S, hτ, csInf_le hlow hcS, fun τ' hτ' => ?_⟩
  rcases lt_trichotomy τ' (sInf S) with h1 | h1 | h1
  · obtain ⟨s, h2, h3⟩ := exists_between h1
    exact absurd (hτ'.1 s h2) (not_lt.2 (hτ.2 s h3).le)
  · exact h1
  · obtain ⟨s, h2, h3⟩ := exists_between h1
    exact absurd (hτ.1 s h2) (not_lt.2 (hτ'.2 s h3).le)

/-- **Example 12.2, the thresholds do not decrease over time** if the cost of renewing does not
fall over time and the Markov process of the rewards is the same in all periods: with `n + 1`
further periods the threshold is at most as high as with `n` further periods. -/
theorem example_12_2_thresholds_increase (hg : LinearGrowth κ) {c : ℕ → ℝ} (hc : Antitone c)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} {τ τ' : ℝ} (hτ : IsThreshold κ c δ n τ)
    (hτ' : IsThreshold κ c δ (n + 1) τ') : τ' ≤ τ := by
  have key : ∀ n s, renewalValue κ c δ n s ≤ renewalValue κ c δ (n + 1) s := by
    intro n
    induction n with
    | zero =>
      intro s
      have h1 : 0 ≤ δ * ∫ t, max (renewalValue κ c δ 0 t) 0 ∂κ s :=
        mul_nonneg hδ (integral_nonneg fun _ => le_max_right _ _)
      have h2 := hc (Nat.zero_le 1)
      change s - c 0 ≤ s - c 1 + _
      linarith
    | succ n ih =>
      intro s
      have h1 := mul_le_mul_of_nonneg_left (integral_mono
        ((renewalValue_growth hg c δ n).2.2 s) ((renewalValue_growth hg c δ (n + 1)).2.2 s)
          fun t => max_le_max (ih t) le_rfl) hδ
      have h2 := hc (Nat.le_succ (n + 1))
      change s - c (n + 1) + δ * _ ≤ s - c (n + 2) + δ * _
      linarith
  by_contra hlt
  obtain ⟨s, h1, h2⟩ := exists_between (not_le.1 hlt)
  exact absurd ((hτ.1 s h1).trans_le (key n s)) (not_lt.2 (hτ'.2 s h2).le)

omit κ in
theorem integral_uniform_option : ∫ t, max (t - 1 / 2) 0 ∂uniformLaw = 1 / 8 := by
  have hc : Continuous fun t : ℝ => max (t - 1 / 2) 0 := by fun_prop
  rw [integral_uniformLaw, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..1 / 2, max (t - 1 / 2) 0 = ∫ _ in (0 : ℝ)..1 / 2, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact max_eq_right (by linarith [ht.2])
  have h2 : ∫ t in (1 / 2 : ℝ)..1, max (t - 1 / 2) 0 = ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact max_eq_left (by linarith [ht.1])
  rw [h1, h2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_sub (by simp)
    (by simp), integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

omit κ in
/-- **The thresholds need not decrease** (Strzalecki, p. 160, claims that they do): for two periods,
independent rewards that are uniform on `[0, 1]`, the constant cost `1/2` and no discounting, the
threshold is `3/8` in the first period and `1/2` in the second period. The process satisfies the
assumptions of `example_12_2_threshold`. -/
theorem example_12_2_decreasing_printed_false :
    letI := isProbabilityMeasure_uniformLaw
    LinearGrowth (Kernel.const ℝ uniformLaw) ∧ StochMono (Kernel.const ℝ uniformLaw) ∧
      IsThreshold (Kernel.const ℝ uniformLaw) (fun _ => 1 / 2) 1 1 (3 / 8) ∧
      IsThreshold (Kernel.const ℝ uniformLaw) (fun _ => 1 / 2) 1 0 (1 / 2) := by
  have h0 := isProbabilityMeasure_uniformLaw
  have h1 : ∀ s, renewalValue (Kernel.const ℝ uniformLaw) (fun _ => 1 / 2) 1 1 s = s - 3 / 8 := by
    intro s
    change s - 1 / 2 + 1 * ∫ t, max (t - 1 / 2) 0 ∂Kernel.const ℝ uniformLaw s = _
    rw [Kernel.const_apply, integral_uniform_option]
    ring
  refine ⟨⟨∫ t, |t| ∂uniformLaw, 0, integral_nonneg fun _ => abs_nonneg _, le_rfl, fun s => ?_⟩,
    fun s s' _ S _ => ?_, ⟨fun s hs => ?_, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [Kernel.const_apply, zero_mul, add_zero]
    exact ⟨integrable_uniformLaw, le_rfl⟩
  · rw [Kernel.const_apply, Kernel.const_apply]
  · rw [h1]
    linarith
  · rw [h1]
    linarith
  · exact sub_pos.2 hs
  · exact sub_neg.2 hs

omit κ in
/-- **Without stochastic monotonicity there need not be a threshold**: if the reward `s` today
implies the reward `-2s` tomorrow, the costs are `1` today and `0` tomorrow, and there is no
discounting, then the owner renews for `s = -2` and lets the patent lapse for `s = 0`. -/
theorem example_12_2_no_threshold :
    let κ : Kernel ℝ ℝ := Kernel.deterministic (fun s => -2 * s) (by fun_prop)
    LinearGrowth κ ∧ ¬ ∃ τ, IsThreshold κ (fun n => n) 1 1 τ := by
  intro κ
  have h1 : ∀ s, renewalValue κ (fun n => n) 1 1 s = s - 1 + max (-2 * s) 0 := by
    intro s
    have hm : StronglyMeasurable fun t : ℝ => max (t - ((0 : ℕ) : ℝ)) 0 :=
      (by fun_prop : Measurable fun t : ℝ => max (t - ((0 : ℕ) : ℝ)) 0).stronglyMeasurable
    change s - ((1 : ℕ) : ℝ) + 1 * ∫ t, max (t - ((0 : ℕ) : ℝ)) 0 ∂κ s = _
    rw [Kernel.integral_deterministic' (by fun_prop) hm]
    simp
  refine ⟨⟨0, 2, le_rfl, two_pos.le, fun s => ?_⟩, ?_⟩
  · have hs : StronglyMeasurable fun t : ℝ => |t| := continuous_abs.stronglyMeasurable
    refine ⟨?_, ?_⟩
    · rw [Kernel.deterministic_apply]
      exact integrable_dirac (by finiteness)
    · rw [Kernel.integral_deterministic' (by fun_prop) hs, abs_mul, abs_neg, abs_two, zero_add]
  · rintro ⟨τ, h2, h3⟩
    have h4 : 0 < renewalValue κ (fun n => n) 1 1 (-2) := by
      rw [h1]
      norm_num
    have h5 : renewalValue κ (fun n => n) 1 1 0 < 0 := by
      rw [h1]
      norm_num
    have h6 : τ ≤ -2 := not_lt.1 fun h => lt_asymm h4 (h3 _ h)
    have h7 : 0 ≤ τ := not_lt.1 fun h => lt_asymm h5 (h2 _ h)
    linarith

end Strzalecki.ConsiderationDynamic
