/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Gamma
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiRandomUtility.IndependentShocks
import StrzaleckiRandomUtility.SocialSurplus

/-!
# Shocks that are independent and identically distributed across alternatives

Tools for Strzalecki, *Stochastic Choice Theory*, Chapter 12: the consequences of the assumption
that the shocks of the alternatives of a menu are independent with the same distribution `ν`.

* `diffProb ν t`: the probability that an alternative whose deterministic utility is higher by `t`
  is at least as good as another one.
* `gain ν a = E (a + ε₁ - ε₂)⁺`: the expected gain from adding an alternative whose deterministic
  utility is higher by `a` to a menu with one alternative.
* For shocks with an extreme value type I (Gumbel) distribution: the expected maximum is the
  logarithm of the sum of the exponentials, plus the mean of a shock (the "log-sum" expression that
  is used on p. 162).
-/

namespace Strzalecki.ConsiderationDynamic

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility

universe u

/-! ### The difference of two shocks -/

/-- A probability measure on the real line has **full support** if every nonempty open interval has
positive probability. -/
def FullSupport (ν : Measure ℝ) : Prop := ∀ a b : ℝ, a < b → 0 < ν.real (Set.Ioo a b)

/-- A probability measure on the real line has **unbounded support** if shocks above every bound, or
shocks below every bound, have positive probability (Strzalecki, p. 162). -/
def UnboundedSupport (ν : Measure ℝ) : Prop :=
  (∀ K : ℝ, 0 < ν.real (Set.Ioi K)) ∨ ∀ K : ℝ, 0 < ν.real (Set.Iio K)

/-- The probability that `t + ε₁ ≥ ε₂` for two independent shocks with the distribution `ν`. -/
noncomputable def diffProb (ν : Measure ℝ) (t : ℝ) : ℝ :=
  (ν.prod ν).real {p | p.2 - p.1 ≤ t}

/-- The **expected gain** `E (a + ε₁ - ε₂)⁺` for two independent shocks with the distribution
`ν`. -/
noncomputable def gain (ν : Measure ℝ) (a : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, max (a + (p.1 - p.2)) 0 ∂ν.prod ν

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Full support implies unbounded support. -/
theorem FullSupport.unbounded (h : FullSupport ν) : UnboundedSupport ν :=
  Or.inl fun K => lt_of_lt_of_le (h K (K + 1) (lt_add_one K))
    (measureReal_mono fun _ ht => ht.1)

/-- With unbounded support one shock exceeds another one by more than any given number, with
positive probability. -/
theorem UnboundedSupport.exists_gap (h : UnboundedSupport ν) (K : ℝ) :
    ∃ s : ℝ, 0 < ν.real (Set.Iio s) ∧ 0 < ν.real (Set.Ioi (s + K)) := by
  have h1 : ∃ s : ℝ, 0 < ν.real (Set.Iio s) := by
    by_contra hno
    push Not at hno
    have h2 : ν (⋃ n : ℕ, Set.Iio (n : ℝ)) = 0 := measure_iUnion_null fun n =>
      (measureReal_eq_zero_iff).1 (le_antisymm (hno n) measureReal_nonneg)
    have h3 : (⋃ n : ℕ, Set.Iio (n : ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 (exists_nat_gt t)
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  have h1' : ∃ s : ℝ, 0 < ν.real (Set.Ioi s) := by
    by_contra hno
    push Not at hno
    have h2 : ν (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = 0 := measure_iUnion_null fun n =>
      (measureReal_eq_zero_iff).1 (le_antisymm (hno _) measureReal_nonneg)
    have h3 : (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 <| by
        obtain ⟨n, hn⟩ := exists_nat_gt (-t)
        exact ⟨n, neg_lt.1 hn⟩
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  rcases h with h | h
  · obtain ⟨s, hs⟩ := h1
    exact ⟨s, hs, h _⟩
  · obtain ⟨s, hs⟩ := h1'
    exact ⟨s - K, h _, by rwa [sub_add_cancel]⟩

theorem integrable_diff (hν : Integrable id ν) :
    Integrable (fun p : ℝ × ℝ => p.1 - p.2) (ν.prod ν) :=
  (hν.comp_fst ν).sub (hν.comp_snd ν)

theorem integrable_gain (hν : Integrable id ν) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (a + (p.1 - p.2)) 0) (ν.prod ν) :=
  ((integrable_const a).add (integrable_diff hν)).sup (integrable_const 0)

omit [IsProbabilityMeasure ν] in
theorem gain_nonneg (ν : Measure ℝ) (a : ℝ) : 0 ≤ gain ν a :=
  integral_nonneg fun _ => le_max_right _ _

theorem gain_mono (hν : Integrable id ν) : Monotone (gain ν) := fun a b hab =>
  integral_mono (integrable_gain hν a) (integrable_gain hν b) fun p =>
    max_le_max (by simpa using hab) le_rfl

theorem integral_diff (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ∂ν.prod ν = 0 := by
  have h1 := integral_prod_swap (μ := ν) (ν := ν) (fun p : ℝ × ℝ => p.1 - p.2)
  have h2 : ∫ p : ℝ × ℝ, (p.swap.1 - p.swap.2) ∂ν.prod ν = -∫ p : ℝ × ℝ, (p.1 - p.2) ∂ν.prod ν := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => (neg_sub _ _).symm)
  linarith

/-- The two alternatives play symmetric roles. -/
theorem gain_neg (hν : Integrable id ν) (a : ℝ) : gain ν (-a) = gain ν a - a := by
  have h1 := integral_prod_swap (μ := ν) (ν := ν) (fun p : ℝ × ℝ => max (-a + (p.1 - p.2)) 0)
  have h2 : ∀ p : ℝ × ℝ, max (-a + (p.swap.1 - p.swap.2)) 0 =
      max (a + (p.1 - p.2)) 0 - (a + (p.1 - p.2)) := by
    intro p
    have h3 : -a + (p.swap.1 - p.swap.2) = -(a + (p.1 - p.2)) := by
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    rw [h3]
    rcases le_total 0 (a + (p.1 - p.2)) with h4 | h4
    · rw [max_eq_left h4, max_eq_right (neg_nonpos.2 h4), sub_self]
    · rw [max_eq_right h4, max_eq_left (neg_nonneg.2 h4), zero_sub]
  have h5 : Integrable (fun p : ℝ × ℝ => a + (p.1 - p.2)) (ν.prod ν) :=
    (integrable_const a).add (integrable_diff hν)
  rw [gain, ← h1, integral_congr_ae (Filter.Eventually.of_forall h2),
    integral_sub (integrable_gain hν a) h5,
    integral_add (integrable_const a) (integrable_diff hν), integral_diff, integral_const,
    probReal_univ, one_smul, add_zero]
  rfl

theorem real_rectangle (S T : Set ℝ) : (ν.prod ν).real (S ×ˢ T) = ν.real S * ν.real T :=
  measureReal_prod_prod S T

/-- With full support every nondegenerate interval of differences has positive probability. -/
theorem FullSupport.diff_pos (h : FullSupport ν) {a b : ℝ} (hab : a < b) :
    0 < (ν.prod ν).real {p | a < p.1 - p.2 ∧ p.1 - p.2 < b} := by
  let c := (a + b) / 2
  let r := (b - a) / 4
  have hr : 0 < r := by simp only [r]; linarith
  have h1 : Set.Ioo (c - r) (c + r) ×ˢ Set.Ioo (-r) r ⊆
      {p : ℝ × ℝ | a < p.1 - p.2 ∧ p.1 - p.2 < b} := by
    rintro ⟨x, y⟩ ⟨⟨h2, h3⟩, h4, h5⟩
    simp only [c, r] at h2 h3 h4 h5
    constructor
    · simp only
      linarith
    · simp only
      linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono h1)
  rw [real_rectangle]
  exact mul_pos (h _ _ (by linarith)) (h _ _ (by linarith))

/-- With unbounded support the difference of two shocks exceeds any given number, with positive
probability. -/
theorem UnboundedSupport.diff_pos (h : UnboundedSupport ν) (K : ℝ) :
    0 < (ν.prod ν).real {p | K < p.1 - p.2} := by
  obtain ⟨s, h1, h2⟩ := h.exists_gap K
  have h3 : Set.Ioi (s + K) ×ˢ Set.Iio s ⊆ {p : ℝ × ℝ | K < p.1 - p.2} := by
    rintro ⟨x, y⟩ ⟨h4, h5⟩
    simp only [Set.mem_Ioi, Set.mem_Iio] at h4 h5
    simp only [Set.mem_ofPred_eq]
    linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono h3)
  rw [real_rectangle]
  exact mul_pos h2 h1

/-- **Two i.i.d. shocks are arbitrarily close to each other with positive probability**, for every
distribution. -/
theorem diff_near_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] {D : ℝ} (hD : 0 < D) :
    0 < (ν.prod ν).real {p | -D < p.1 - p.2 ∧ p.1 - p.2 < D} := by
  have h1 : ∃ q : ℚ, 0 < ν.real (Set.Ioo ((q : ℝ) - D / 2) (q + D / 2)) := by
    by_contra hno
    push Not at hno
    have h2 : ν (⋃ q : ℚ, Set.Ioo ((q : ℝ) - D / 2) (q + D / 2)) = 0 :=
      measure_iUnion_null fun q =>
        (measureReal_eq_zero_iff).1 (le_antisymm (hno q) measureReal_nonneg)
    have h3 : (⋃ q : ℚ, Set.Ioo ((q : ℝ) - D / 2) (q + D / 2)) = Set.univ :=
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 <| by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - D / 2 < t + D / 2 by linarith)
        exact ⟨q, by linarith, by linarith⟩
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  obtain ⟨q, hq⟩ := h1
  have h3 : Set.Ioo ((q : ℝ) - D / 2) (q + D / 2) ×ˢ Set.Ioo ((q : ℝ) - D / 2) (q + D / 2) ⊆
      {p : ℝ × ℝ | -D < p.1 - p.2 ∧ p.1 - p.2 < D} := by
    rintro ⟨x, y⟩ ⟨⟨h4, h5⟩, h6, h7⟩
    simp only at h4 h5 h6 h7
    constructor <;> simp only <;> linarith
  refine lt_of_lt_of_le ?_ (measureReal_mono h3)
  rw [real_rectangle]
  exact mul_pos hq hq

/-- With unbounded support the expected gain is positive. -/
theorem gain_pos (hν : Integrable id ν) (h : UnboundedSupport ν) (a : ℝ) : 0 < gain ν a := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => le_max_right _ _)
    (integrable_gain hν a)).2 ?_
  have h1 := h.diff_pos (-a)
  refine lt_of_lt_of_le ((measureReal_ne_zero_iff (by finiteness)).1 h1.ne').bot_lt
    (measure_mono ?_)
  intro p h2
  have h3 : -a < p.1 - p.2 := h2
  exact (lt_max_of_lt_left (by linarith) : (0 : ℝ) < _).ne'

/-- With full support the expected gain is strictly convex. -/
theorem gain_strictConvexOn (hν : Integrable id ν) (h : FullSupport ν) :
    StrictConvexOn ℝ Set.univ (gain ν) := by
  have key : ∀ a b : ℝ, a < b → ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
      gain ν (s * a + t * b) < s * gain ν a + t * gain ν b := by
    intro a b hab s t hs ht hst
    have h1 := integrable_gain hν (s * a + t * b)
    have h2 : Integrable (fun p : ℝ × ℝ => s * max (a + (p.1 - p.2)) 0 +
        t * max (b + (p.1 - p.2)) 0) (ν.prod ν) :=
      ((integrable_gain hν a).const_mul s).add ((integrable_gain hν b).const_mul t)
    have h3 : 0 < ∫ p : ℝ × ℝ, ((s * max (a + (p.1 - p.2)) 0 + t * max (b + (p.1 - p.2)) 0) -
        max (s * a + t * b + (p.1 - p.2)) 0) ∂ν.prod ν := by
      have h4 : ∀ p : ℝ × ℝ, s * a + t * b + (p.1 - p.2) =
          s * (a + (p.1 - p.2)) + t * (b + (p.1 - p.2)) := by
        intro p
        linear_combination (-(p.1 - p.2)) * hst
      refine (integral_pos_iff_support_of_nonneg (fun p => ?_) (h2.sub h1)).2 ?_
      · refine sub_nonneg.2 (max_le ?_ ?_)
        · rw [h4]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs.le)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le)
        · exact add_nonneg (mul_nonneg hs.le (le_max_right _ _))
            (mul_nonneg ht.le (le_max_right _ _))
      · have h5 := h.diff_pos (neg_lt_neg hab)
        refine lt_of_lt_of_le ((measureReal_ne_zero_iff (by finiteness)).1 h5.ne').bot_lt
          (measure_mono ?_)
        rintro p ⟨h6, h7⟩
        refine (sub_pos.2 ?_).ne'
        beta_reduce
        rw [max_eq_right (by linarith : a + (p.1 - p.2) ≤ 0),
          max_eq_left (by linarith : 0 ≤ b + (p.1 - p.2)), mul_zero, zero_add]
        refine max_lt ?_ (mul_pos ht (by linarith))
        rw [h4]
        have h8 : s * (a + (p.1 - p.2)) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
        linarith
    rw [integral_sub h2 h1, integral_add ((integrable_gain hν a).const_mul s)
      ((integrable_gain hν b).const_mul t), integral_const_mul, integral_const_mul] at h3
    exact sub_pos.1 h3
  refine ⟨convex_univ, fun a _ b _ hne s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact key a b hab s t hs ht hst
  · have h1 := key b a hab t s ht hs ((add_comm t s).trans hst)
    linarith [add_comm (t * b) (s * a) ▸ h1]

/-- With full support the expected gain is strictly increasing. -/
theorem gain_strictMono (hν : Integrable id ν) (h : FullSupport ν) : StrictMono (gain ν) := by
  intro a b hab
  have h1 := (gain_strictConvexOn hν h).2 (Set.mem_univ (a - (b - a))) (Set.mem_univ b)
    (by linarith) one_half_pos one_half_pos (add_halves 1)
  have h2 := gain_mono hν (show a - (b - a) ≤ a by linarith)
  simp only [smul_eq_mul] at h1
  rw [show 1 / 2 * (a - (b - a)) + 1 / 2 * b = a by ring] at h1
  linarith

theorem diffProb_mono (ν : Measure ℝ) [IsProbabilityMeasure ν] : Monotone (diffProb ν) :=
  fun _ _ hab => measureReal_mono fun _ hp => le_trans hp hab

/-- The choice probability increases strictly if differences of the shocks between the two bounds
have positive probability. -/
theorem diffProb_lt {a b : ℝ} (hab : a < b)
    (h1 : 0 < (ν.prod ν).real {p | -b < p.1 - p.2 ∧ p.1 - p.2 < -a}) :
    diffProb ν a < diffProb ν b := by
  have h2 : Disjoint {p : ℝ × ℝ | p.2 - p.1 ≤ a} {p | -b < p.1 - p.2 ∧ p.1 - p.2 < -a} := by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    have h3 : p.2 - p.1 ≤ a := hp
    linarith [hq.2]
  have h3 : MeasurableSet {p : ℝ × ℝ | -b < p.1 - p.2 ∧ p.1 - p.2 < -a} :=
    (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)).inter
      (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const)
  have h4 : {p : ℝ × ℝ | p.2 - p.1 ≤ a} ∪ {p | -b < p.1 - p.2 ∧ p.1 - p.2 < -a} ⊆
      {p | p.2 - p.1 ≤ b} := by
    rintro p (hp | hp)
    · exact le_trans hp hab.le
    · change p.2 - p.1 ≤ b
      linarith [hp.1]
  have h5 := measureReal_mono (μ := ν.prod ν) h4
  rw [measureReal_union h2 h3] at h5
  exact lt_of_lt_of_le (lt_add_of_pos_right _ h1) h5

/-- With full support the choice probability is strictly increasing in the difference of the
utilities. -/
theorem FullSupport.diffProb_strictMono (h : FullSupport ν) : StrictMono (diffProb ν) := by
  intro a b hab
  exact diffProb_lt hab (h.diff_pos (neg_lt_neg hab))

/-- With unbounded support no difference of utilities leads to a certain choice. -/
theorem UnboundedSupport.diffProb_pos (h : UnboundedSupport ν) (t : ℝ) : 0 < diffProb ν t := by
  refine lt_of_lt_of_le (h.diff_pos (-t)) (measureReal_mono fun p hp => ?_)
  have h1 : -t < p.1 - p.2 := hp
  change p.2 - p.1 ≤ t
  linarith

/-! ### Scaling the shocks -/

omit [IsProbabilityMeasure ν] in
theorem integrable_scaled (hν : Integrable id ν) (c : ℝ) :
    Integrable id (ν.map fun t => c * t) :=
  (integrable_map_measure aestronglyMeasurable_id (measurable_const_mul c).aemeasurable).2
    (hν.const_mul c)

theorem scaled_prod (c : ℝ) : (ν.map fun t => c * t).prod (ν.map fun t => c * t) =
    (ν.prod ν).map (Prod.map (fun t => c * t) fun t => c * t) :=
  Measure.map_prod_map ν ν (measurable_const_mul c) (measurable_const_mul c)

/-- The choice probability for shocks that are multiplied by `c`. -/
theorem diffProb_scaled {c : ℝ} (hc : 0 < c) (t : ℝ) :
    diffProb (ν.map fun t => c * t) t = diffProb ν (t / c) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ t} :=
    measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
  rw [diffProb, scaled_prod, map_measureReal_apply (by fun_prop) h1, diffProb]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd]
  rw [le_div_iff₀ hc, ← mul_sub, mul_comm]

/-- The expected gain for shocks that are multiplied by `c`. -/
theorem gain_scaled {c : ℝ} (hc : 0 < c) (a : ℝ) :
    gain (ν.map fun t => c * t) a = c * gain ν (a / c) := by
  have h1 : Measurable fun p : ℝ × ℝ => max (a + (p.1 - p.2)) 0 := by fun_prop
  rw [gain, scaled_prod, integral_map (by fun_prop) h1.aestronglyMeasurable, gain,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.map_fst, Prod.map_snd]
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  congr 1
  field_simp

omit [IsProbabilityMeasure ν] in
/-- Scaling keeps full support. -/
theorem FullSupport.scaled (h : FullSupport ν) {c : ℝ} (hc : 0 < c) :
    FullSupport (ν.map fun t => c * t) := by
  intro a b hab
  rw [map_measureReal_apply (measurable_const_mul c) measurableSet_Ioo]
  have h1 : (fun t => c * t) ⁻¹' Set.Ioo a b = Set.Ioo (a / c) (b / c) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo, div_lt_iff₀ hc, lt_div_iff₀ hc, mul_comm c]
  rw [h1]
  exact h _ _ (div_lt_div_of_pos_right hab hc)

/-! ### Shocks for every alternative -/

/-- The joint distribution of shocks that are independent and identically distributed across the
alternatives. The set of alternatives is arbitrary. -/
noncomputable def iidShocks (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : Type u) :
    Measure (X → ℝ) := Measure.infinitePi fun _ => ν

variable {X : Type u}

theorem isProbabilityMeasure_iidShocks (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : Type u) :
    IsProbabilityMeasure (iidShocks ν X) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem iidShocks_eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : X) :
    (iidShocks ν X).map (fun e => e x) = ν := Measure.infinitePi_map_eval (fun _ => ν) x

/-- The joint distribution of the shocks of two alternatives. -/
theorem iidShocks_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] {x y : X} (hxy : x ≠ y) :
    (iidShocks ν X).map (fun e => (e x, e y)) = ν.prod ν := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  have h1 := (CE.StochasticChoice.canonical_shocks (X := X) ν).1.indepFun hxy
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply x).aemeasurable
    (measurable_pi_apply y).aemeasurable).1 h1
  refine h2.trans ?_
  rw [(CE.StochasticChoice.canonical_shocks (X := X) ν).2 x,
    (CE.StochasticChoice.canonical_shocks (X := X) ν).2 y]

/-- Independent shocks of the alternatives of a finite set take values in given events with positive
probability if each event has positive probability. -/
theorem iidShocks_box (ν : Measure ℝ) [IsProbabilityMeasure ν] (A : Finset X) (S : X → Set ℝ)
    (hS : ∀ x, MeasurableSet (S x)) (h : ∀ x, 0 < ν.real (S x)) :
    0 < iidShocks ν X (⋂ x ∈ A, (fun e : X → ℝ => e x) ⁻¹' S x) := by
  have h1 := (CE.StochasticChoice.canonical_shocks (X := X) ν).1.measure_inter_preimage_eq_mul A
    fun x _ => hS x
  refine lt_of_lt_of_eq ?_ h1.symm
  refine (Finset.prod_ne_zero_iff.2 fun x _ => ?_).bot_lt
  have h2 := Measure.map_apply (μ := iidShocks ν X) (measurable_pi_apply x) (hS x)
  rw [iidShocks_eval] at h2
  refine fun h3 => (h x).ne' ?_
  rw [measureReal_def, h2]
  exact (congrArg ENNReal.toReal h3).trans ENNReal.toReal_zero

theorem integrable_shock (hν : Integrable id ν) (x : X) :
    Integrable (fun e : X → ℝ => e x) (iidShocks ν X) := by
  have h1 : Integrable id ((iidShocks ν X).map fun e => e x) := by rwa [iidShocks_eval]
  exact (integrable_map_measure aestronglyMeasurable_id
    (measurable_pi_apply x).aemeasurable).1 h1

theorem integral_shock (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : X) :
    ∫ e, e x ∂iidShocks ν X = ∫ t, t ∂ν := by
  have h1 := integral_map (μ := iidShocks ν X) (φ := fun e => e x)
    (measurable_pi_apply x).aemeasurable (f := fun t : ℝ => t) aestronglyMeasurable_id
  rw [iidShocks_eval] at h1
  exact h1.symm

/-- The expected utility of a menu with one alternative. -/
theorem surplus_single (hν : Integrable id ν) (w : X → ℝ) (x : X) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) ⟨{x}, Finset.singleton_nonempty x⟩ =
      w x + ∫ t, t ∂ν := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  simp only [socialSurplus, Finset.sup'_singleton]
  rw [integral_add (integrable_const _) (integrable_shock hν x), integral_const, probReal_univ,
    one_smul, integral_shock]

/-- The expected utility of a menu with two alternatives. -/
theorem surplus_pair [DecidableEq X] (hν : Integrable id ν) (w : X → ℝ) {x y : X} (hxy : x ≠ y) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) ⟨{x, y}, Finset.insert_nonempty x _⟩ =
      w y + ∫ t, t ∂ν + gain ν (w x - w y) := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  have hm : Measurable fun e : X → ℝ => (e x, e y) := by fun_prop
  have hg : Measurable fun p : ℝ × ℝ => max (w x - w y + (p.1 - p.2)) 0 := by fun_prop
  have h1 : gain ν (w x - w y) = ∫ e, max (w x - w y + (e x - e y)) 0 ∂iidShocks ν X := by
    rw [gain, ← iidShocks_pair ν hxy, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  have h2 : Integrable (fun e : X → ℝ => max (w x - w y + (e x - e y)) 0) (iidShocks ν X) :=
    ((integrable_const _).add ((integrable_shock hν x).sub (integrable_shock hν y))).sup
      (integrable_const 0)
  rw [← surplus_single hν w y, h1, socialSurplus, socialSurplus, ← integral_add ?_ h2]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    have h3 : (({x, y} : Finset X).sup' (Finset.insert_nonempty x _) fun x => w x + e x) =
        max (w x + e x) (w y + e y) := by
      rw [Finset.sup'_insert (Finset.singleton_nonempty y), Finset.sup'_singleton]
    simp only [h3, Finset.sup'_singleton]
    rw [← max_add_add_left, add_zero]
    congr 1
    ring
  · simp only [Finset.sup'_singleton]
    exact (integrable_const _).add (integrable_shock hν y)

/-- The choice probabilities from a menu with two alternatives. -/
theorem choice_pair [DecidableEq X] {w : X → ℝ} {ρ : SCF X}
    (h : RURep (iidShocks ν X) (fun e x => w x + e x) ρ) {x y : X} (hxy : x ≠ y) :
    ρ.P {x, y} x = diffProb ν (w x - w y) := by
  have hm : Measurable fun e : X → ℝ => (e x, e y) := by fun_prop
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ w x - w y} :=
    measurableSet_le (measurable_snd.sub measurable_fst) measurable_const
  rw [h.prob_eq _ x (Finset.mem_insert_self x _), diffProb, ← iidShocks_pair ν hxy,
    map_measureReal_apply hm hS]
  congr 1
  ext e
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, le_refl, true_and, Set.mem_preimage]
  constructor <;> intro h1 <;> linarith

/-- **An alternative is chosen from a pair with a probability above one half iff its utility is
higher**, for every distribution of the shocks. -/
theorem half_lt_choice_pair [DecidableEq X] {w : X → ℝ} {ρ : SCF X}
    (h : RURep (iidShocks ν X) (fun e x => w x + e x) ρ) {x y : X}
    (hxy : x ≠ y) : 1 / 2 < ρ.P {x, y} x ↔ w y < w x := by
  have h1 := ρ.pair_add hxy
  have h2 := choice_pair h hxy
  have h3 := choice_pair h hxy.symm
  rw [Finset.pair_comm] at h3
  constructor
  · intro h4
    by_contra hle
    have h5 := diffProb_mono ν (show w x - w y ≤ w y - w x by linarith)
    rw [← h2, ← h3] at h5
    linarith
  · intro hlt
    have h5 := diffProb_lt (show w y - w x < w x - w y by linarith)
      (by simpa only [neg_sub] using diff_near_zero ν (sub_pos.2 hlt))
    rw [← h2, ← h3] at h5
    linarith

/-- **I.i.d. shocks without atoms cause no ties**, for every deterministic utility and every set of
alternatives. -/
theorem isProper_iid [NullSingletonClass ν] (w : X → ℝ) :
    IsProper (iidShocks ν X) fun e x => w x + e x := by
  refine isProper_iff.2 fun x y hxy => ?_
  have hm : Measurable fun e : X → ℝ => (e x, e y) := by fun_prop
  have hS : MeasurableSet {p : ℝ × ℝ | w x + p.1 = w y + p.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : (ν.prod ν) {p : ℝ × ℝ | w x + p.1 = w y + p.2} = 0 := by
    refine (Measure.measure_prod_null hS).2 (Filter.Eventually.of_forall fun s => ?_)
    have h2 : Prod.mk s ⁻¹' {p : ℝ × ℝ | w x + p.1 = w y + p.2} = {w x + s - w y} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h3 <;> linarith
    change ν (Prod.mk s ⁻¹' {p : ℝ × ℝ | w x + p.1 = w y + p.2}) = 0
    rw [h2]
    exact measure_singleton _
  rw [← iidShocks_pair ν hxy, Measure.map_apply hm hS] at h1
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- I.i.d. shocks without atoms represent a stochastic choice function, for every deterministic
utility. -/
theorem exists_iid_rep [NullSingletonClass ν] (w : X → ℝ) :
    ∃ ρ : SCF X, RURep (iidShocks ν X) (fun e x => w x + e x) ρ := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  have h1 : Measurable fun (e : X → ℝ) x => w x + e x := by fun_prop
  exact ⟨_, ruRep_scfOfProper _ _ h1 (isProper_iid w)⟩

/-! ### Gumbel shocks -/

/-- The Gumbel distribution has full support. -/
theorem fullSupport_gumbel : FullSupport (CE.StochasticChoice.gumbelMeasure 1) := by
  intro a b hab
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine lt_of_le_of_ne measureReal_nonneg fun h1 => ?_
  have h2 := volume_absolutelyContinuous_gumbel ((measureReal_eq_zero_iff).1 h1.symm)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- The mean of the Gumbel distribution exists. -/
theorem integrable_gumbel : Integrable id (CE.StochasticChoice.gumbelMeasure 1) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-t)) (CE.StochasticChoice.gumbelMeasure 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [CE.StochasticChoice.integral_gumbel one_pos (by fun_prop)]
    have h2 : ∫ d in Set.Ioi (0 : ℝ), 1 * Real.exp (-(1 * d)) * Real.exp (-(-Real.log d)) =
        Real.Gamma 2 := by
      rw [Real.Gamma_eq_integral two_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
      simp only [one_mul, neg_neg]
      rw [Real.exp_log hd, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [h2]
    exact (Real.Gamma_pos_of_pos two_pos).ne'
  have h3 : Integrable (fun t : ℝ => Real.exp (t / 2)) (CE.StochasticChoice.gumbelMeasure 1) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [CE.StochasticChoice.integral_gumbel one_pos (by fun_prop)]
    have h2 : ∫ d in Set.Ioi (0 : ℝ), 1 * Real.exp (-(1 * d)) * Real.exp (-Real.log d / 2) =
        Real.Gamma (1 / 2) := by
      rw [Real.Gamma_eq_integral one_half_pos]
      refine setIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
      simp only [one_mul]
      rw [Real.rpow_def_of_pos hd]
      congr 2
      ring
    rw [h2]
    exact (Real.Gamma_pos_of_pos one_half_pos).ne'
  refine Integrable.mono' (h1.add (h3.const_mul 2)) aestronglyMeasurable_id
    (Filter.Eventually.of_forall fun t => ?_)
  have h4 := Real.add_one_le_exp (-t)
  have h5 := Real.add_one_le_exp (t / 2)
  have h6 := Real.exp_pos (-t)
  have h7 := Real.exp_pos (t / 2)
  simp only [id, Real.norm_eq_abs, Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The maximal utility in a menu is a measurable function of the shocks. -/
theorem measurable_menu_max (w : X → ℝ) (A : Menu X) :
    Measurable fun e : X → ℝ => A.1.sup' A.2 fun x => w x + e x := by
  have h1 := Finset.measurable_sup' A.2 (f := fun x (e : X → ℝ) => w x + e x)
    fun x _ => measurable_const.add (measurable_pi_apply x)
  convert h1 using 1
  ext e
  simp

/-- The maximal utility in a menu has a finite expected value. -/
theorem integrable_menu_max (hν : Integrable id ν) (w : X → ℝ) (A : Menu X) :
    Integrable (fun e : X → ℝ => A.1.sup' A.2 fun x => w x + e x) (iidShocks ν X) := by
  have h0 := isProbabilityMeasure_iidShocks ν X
  exact claim_1_8_integrable (U := fun (e : X → ℝ) x => w x + e x) A fun x _ =>
    (integrable_const _).add (integrable_shock hν x)

/-- **A larger menu has a strictly higher expected maximum** if the shocks have unbounded support.
-/
theorem surplus_strictMono (hν : Integrable id ν) (h : UnboundedSupport ν) (w : X → ℝ)
    {A B : Menu X} (hAB : A.1 ⊂ B.1) :
    socialSurplus (iidShocks ν X) (fun e x => w x + e x) A <
      socialSurplus (iidShocks ν X) (fun e x => w x + e x) B := by
  classical
  have h0 := isProbabilityMeasure_iidShocks ν X
  obtain ⟨b, hbB, hbA⟩ := Finset.exists_of_ssubset hAB
  let M := A.1.sup' A.2 w
  obtain ⟨s, h1, h2⟩ := h.exists_gap (M - w b)
  have hiA := integrable_menu_max hν w A
  have hiB := integrable_menu_max hν w B
  refine sub_pos.1 ?_
  rw [socialSurplus, socialSurplus, ← integral_sub hiB hiA]
  refine (integral_pos_iff_support_of_nonneg (fun e => sub_nonneg.2
    (Finset.sup'_mono _ hAB.subset A.2)) (hiB.sub hiA)).2 ?_
  refine lt_of_lt_of_le (iidShocks_box ν B.1
    (fun x => if x = b then Set.Ioi (s + (M - w b)) else Set.Iio s) (fun x => ?_) fun x => ?_)
    (measure_mono fun e he => ?_)
  · split_ifs
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  · split_ifs
    · exact h2
    · exact h1
  · simp only [Set.mem_iInter, Set.mem_preimage] at he
    have h3 := he b hbB
    rw [ite_eq_left rfl] at h3
    have h4 : s + (M - w b) < e b := h3
    refine (sub_pos.2 (lt_of_lt_of_le ?_
      (Finset.le_sup' (fun x => w x + e x) hbB))).ne'
    refine (Finset.sup'_lt_iff A.2).2 fun x hx => ?_
    have h5 := he x (hAB.subset hx)
    rw [ite_eq_right fun h6 => hbA (by rw [← h6]; exact hx)] at h5
    have h6 : e x < s := h5
    have h7 : w x ≤ M := Finset.le_sup' w hx
    linarith

/-- **The maximum of independent Gumbel shocks with different locations** has a Gumbel distribution,
shifted by `log ∑ exp`. The set of alternatives is arbitrary. -/
theorem gumbel_max_law (w : X → ℝ) (A : Menu X) :
    letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
    (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X).map (fun e =>
      A.1.sup' A.2 (fun x => w x + e x) - Real.log (∑ x ∈ A.1, Real.exp (w x))) =
        CE.StochasticChoice.gumbelMeasure 1 := by
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have hP := isProbabilityMeasure_iidShocks (CE.StochasticChoice.gumbelMeasure 1) X
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  let S := ∑ x ∈ A.1, Real.exp (w x)
  have hS : 0 < S := Finset.sum_pos (fun x _ => Real.exp_pos _) A.2
  have hm : Measurable fun e : X → ℝ => A.1.sup' A.2 (fun x => w x + e x) - Real.log S :=
    (measurable_menu_max w A).sub_const _
  refine map_eq_gumbel hm fun t => ?_
  have h1 : {e : X → ℝ | A.1.sup' A.2 (fun x => w x + e x) - Real.log S ≤ t} =
      ⋂ x ∈ A.1, (fun e : X → ℝ => e x) ⁻¹' Set.Iic (t + Real.log S - w x) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
      sub_le_iff_le_add, Finset.sup'_le_iff]
    exact forall₂_congr fun x _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h2 : ∀ x, (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
      ((fun e : X → ℝ => e x) ⁻¹' Set.Iic (t + Real.log S - w x)) =
        ENNReal.ofReal (Real.exp (-(Real.exp (-t) * (Real.exp (w x) / S)))) := by
    intro x
    have h3 := map_measureReal_apply (μ := iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
      (measurable_pi_apply x) (measurableSet_Iic (a := t + Real.log S - w x))
    rw [show (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X).map (fun e => e x) = _ from
      hlaw x, CE.StochasticChoice.gumbel_real_Iic one_pos] at h3
    rw [← ofReal_measureReal]
    refine congrArg _ (h3.symm.trans ?_)
    congr 1
    rw [neg_one_mul, show -(t + Real.log S - w x) = -t + (w x - Real.log S) by ring, Real.exp_add,
      Real.exp_sub, Real.exp_log hS]
  rw [h1, measureReal_def]
  refine (congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul A.1
    fun x _ => measurableSet_Iic)).trans ?_
  refine (congrArg ENNReal.toReal (Finset.prod_congr rfl fun x _ => h2 x)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun x _ => (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ => (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, div_self hS.ne',
    mul_one]

/-- **The log-sum expression** for the expected maximum of utilities with independent Gumbel shocks,
which the book uses on p. 162. The constant is the mean of a shock. -/
theorem gumbel_surplus (w : X → ℝ) (A : Menu X) :
    letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
    socialSurplus (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X) (fun e x => w x + e x) A =
      Real.log (∑ x ∈ A.1, Real.exp (w x)) + ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 := by
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have hP := isProbabilityMeasure_iidShocks (CE.StochasticChoice.gumbelMeasure 1) X
  have hi := integrable_menu_max integrable_gumbel w A
  have hm : Measurable fun e : X → ℝ =>
      A.1.sup' A.2 (fun x => w x + e x) - Real.log (∑ x ∈ A.1, Real.exp (w x)) :=
    (measurable_menu_max w A).sub_const _
  have h1 := integral_map (μ := iidShocks (CE.StochasticChoice.gumbelMeasure 1) X)
    hm.aemeasurable (f := fun t : ℝ => t) aestronglyMeasurable_id
  have h2 := gumbel_max_law w A
  have h3 : ∫ t, t ∂CE.StochasticChoice.gumbelMeasure 1 = ∫ e : X → ℝ,
      (A.1.sup' A.2 (fun x => w x + e x) - Real.log (∑ x ∈ A.1, Real.exp (w x)))
        ∂iidShocks (CE.StochasticChoice.gumbelMeasure 1) X := by
    refine Eq.trans ?_ h1
    exact congrArg (fun m : Measure ℝ => ∫ t, t ∂m) h2.symm
  rw [h3, integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    socialSurplus]
  ring

/-- The logit formula for the choice probabilities with independent Gumbel shocks. -/
theorem gumbel_choice {w : X → ℝ} {ρ : SCF X}
    (h : letI := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
      RURep (iidShocks (CE.StochasticChoice.gumbelMeasure 1) X) (fun e x => w x + e x) ρ)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = Real.exp (w x) / ∑ y ∈ A, Real.exp (w y) := by
  have h0 := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  rw [h.prob_eq A x hx]
  exact CE.StochasticChoice.gumbel_choice_probability one_pos hind
    (fun x => measurable_pi_apply x) hlaw w hx

end Strzalecki.ConsiderationDynamic
