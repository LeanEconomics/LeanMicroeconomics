/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.HighestRivalValue
import KrishnaSequentialSales.HighestRemoved

/-!
# The bidding strategies of the sequential auctions

Krishna, *Auction Theory*, (15.3), (15.5), (15.6), (15.9), (15.10) and Proposition 15.3
(pp. 215-223).

`restMean D r q t` is the expected `q`-th highest of `r` independent draws, given that all of them
are below `t`; for `q = 0` it is `t`. It is defined by the recursion (15.9). With it

* `firstBid D N K k = restMean D (N - 1 - k) (K - k)` is the bid in auction `k + 1` of a sequence of
  `K` first-price auctions with `N` bidders, `k = 0, …, K - 1`;
* `secondBid D N K k = restMean D (N - 2 - k) (K - 1 - k)` is the bid in auction `k + 1` of a
  sequence of second-price auctions; `secondBid D N K k = firstBid D N K (k + 1)`, and the bid in
  the last auction is the value.

The bids are continuous, increasing on `[0, ω]`, positive and less than the value (except in the
last second-price auction). `setIntegral_kth` shows that `restMean` is the conditional expectation
that it should be. `BookFormulas` has the formulas of the text for the bids.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

open scoped Topology

/-! ### Conditional expectations of increasing functions -/

variable {E : ValueDist} {φ : ℝ → ℝ}

theorem condBelow_of_nonpos {x : ℝ} (hx : x ≤ 0) : E.condBelow φ x = 0 := by
  rw [ValueDist.condBelow, E.F_eq_zero hx, div_zero, zero_mul]

theorem F_mul_condBelow {x : ℝ} (hx : 0 ≤ x) :
    E.F x * E.condBelow φ x = ∫ t in (0 : ℝ)..x, φ t * E.f t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, E.F_zero]; simp
  · rw [ValueDist.condBelow, ← mul_assoc, mul_one_div_cancel (E.F_pos h).ne', one_mul]

/-- The properties of a bid function: continuous, nondecreasing, increasing on `[0, ω]`, and `0` at
the value `0`. -/
structure IsBidFunction (ω : EReal) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  mono : Monotone φ
  strict : StrictMonoOn φ (closedSupport ω)
  zero : φ 0 = 0

theorem isBidFunction_id (ω : EReal) : IsBidFunction ω fun t => t where
  cont := continuous_id
  mono := monotone_id
  strict := strictMono_id.strictMonoOn _
  zero := rfl

variable (hφ : IsBidFunction E.ω φ)

include hφ

theorem IsBidFunction.nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ φ x := hφ.zero ▸ hφ.mono hx

theorem intervalIntegrable_mul_f (a b : ℝ) :
    IntervalIntegrable (fun t => φ t * E.f t) volume a b :=
  (E.f_int.intervalIntegrable).continuousOn_mul hφ.cont.continuousOn

/-- For a positive `y`, the increasing function `φ` is less than `φ(y)` on average below `y`, and
positive on average. -/
theorem condBelow_mem_Ioo {y : ℝ} (hy : 0 < y) : E.condBelow φ y ∈ Set.Ioo 0 (φ y) := by
  obtain ⟨c, hc⟩ := openSupport_nonempty E.ω_pos
  set m := min y c with hm
  have hm0 : 0 < m := lt_min hy hc.1
  have hmω : (m : EReal) < E.ω := lt_of_le_of_lt (by exact_mod_cast min_le_right y c) hc.2
  have hin : ∀ t ∈ Set.Ioo 0 m, t ∈ openSupport E.ω := fun t ht =>
    ⟨ht.1, lt_trans (by exact_mod_cast ht.2) hmω⟩
  have h0c : (0 : ℝ) ∈ closedSupport E.ω := ⟨le_rfl, by exact_mod_cast E.ω_pos.le⟩
  have hmc : m ∈ closedSupport E.ω := ⟨hm0.le, hmω.le⟩
  have hi := intervalIntegrable_mul_f hφ
  have hF := E.F_pos hy
  have h1 := F_mul_condBelow (E := E) (φ := φ) hy.le
  constructor
  · have hp : 0 < ∫ t in (0 : ℝ)..m, φ t * E.f t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi 0 m) (fun t ht => ?_) hm0
      refine mul_pos ?_ (E.f_pos_of_mem (hin t ht))
      have := hφ.strict h0c (openSupport_subset_closedSupport _ (hin t ht)) ht.1
      rwa [hφ.zero] at this
    have hq : 0 ≤ ∫ t in m..y, φ t * E.f t :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun t ht =>
        mul_nonneg (hφ.nonneg (hm0.le.trans ht.1)) (E.f_nonneg t)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 m) (hi m y)] at h1
    exact pos_of_mul_pos_right (by rw [h1]; linarith) hF.le
  · have hi' : ∀ a b, IntervalIntegrable (fun t => (φ y - φ t) * E.f t) volume a b := fun a b =>
      (E.f_int.intervalIntegrable).continuousOn_mul (continuous_const.sub hφ.cont).continuousOn
    have hp : 0 < ∫ t in (0 : ℝ)..m, (φ y - φ t) * E.f t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi' 0 m) (fun t ht => ?_) hm0
      refine mul_pos (sub_pos.2 ?_) (E.f_pos_of_mem (hin t ht))
      exact (hφ.strict (openSupport_subset_closedSupport _ (hin t ht)) hmc ht.2).trans_le
        (hφ.mono (min_le_left _ _))
    have hq : 0 ≤ ∫ t in m..y, (φ y - φ t) * E.f t :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun t ht =>
        mul_nonneg (sub_nonneg.2 (hφ.mono ht.2)) (E.f_nonneg t)
    have h2 : ∫ t in (0 : ℝ)..y, (φ y - φ t) * E.f t =
        φ y * E.F y - E.F y * E.condBelow φ y := by
      rw [h1, E.F_eq_integral y, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((E.f_int.intervalIntegrable).const_mul _) (hi 0 y)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi' 0 m) (hi' m y)] at h2
    have h3 : E.F y * E.condBelow φ y < E.F y * φ y := by linarith
    exact lt_of_mul_lt_mul_left h3 hF.le

theorem condBelow_nonneg (x : ℝ) : 0 ≤ E.condBelow φ x := by
  rcases le_or_gt x 0 with h | h
  · rw [condBelow_of_nonpos h]
  · exact (condBelow_mem_Ioo hφ h).1.le

/-- `φ(x) (F(y) - F(x)) ≤ F(y) E[φ(X) | X < y] - F(x) E[φ(X) | X < x]` for `0 ≤ x ≤ y`. -/
theorem condBelow_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ x * (E.F y - E.F x) ≤ E.F y * E.condBelow φ y - E.F x * E.condBelow φ x := by
  have hi := intervalIntegrable_mul_f hφ
  rw [F_mul_condBelow hx, F_mul_condBelow (hx.trans hxy), E.F_sub_F,
    intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hxy ((E.f_int.intervalIntegrable).const_mul _) (hi x y)
    fun t ht => mul_le_mul_of_nonneg_right (hφ.mono ht.1) (E.f_nonneg t)

/-- The conditional expectation `E[φ(X) | X < x]` of a bid function is a bid function. -/
theorem IsBidFunction.condBelow : IsBidFunction E.ω (E.condBelow φ) where
  cont := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy using (condBelow_of_nonpos (le_of_lt hy)).symm
    · subst hx
      rw [ContinuousAt, condBelow_of_nonpos le_rfl]
      refine squeeze_zero (condBelow_nonneg hφ) (g := fun y => φ (max y 0)) (fun y => ?_) ?_
      · rcases le_or_gt y 0 with h | h
        · rw [condBelow_of_nonpos h, max_eq_right h, hφ.zero]
        · rw [max_eq_left h.le]; exact (condBelow_mem_Ioo hφ h).2.le
      · have : Continuous fun y : ℝ => φ (max y 0) :=
          hφ.cont.comp (continuous_id.max continuous_const)
        have h := this.tendsto 0
        simpa [hφ.zero] using h
    · have h1 : ContinuousAt (fun y => 1 / E.F y * ∫ t in (0 : ℝ)..y, φ t * E.f t) x :=
        (continuousAt_const.div E.F_continuous.continuousAt (E.F_pos hx).ne').mul
          (intervalIntegral.continuous_primitive (intervalIntegrable_mul_f hφ) 0).continuousAt
      exact h1
  mono := by
    intro x y hxy
    rcases le_or_gt x 0 with hx | hx
    · rw [condBelow_of_nonpos hx]; exact condBelow_nonneg hφ y
    · have h1 := condBelow_increment hφ hx.le hxy
      have h2 := (condBelow_mem_Ioo hφ hx).2
      have hy := E.F_pos (hx.trans_le hxy)
      have h3 := E.F_mono hxy
      have h4 : 0 ≤ E.F y * (E.condBelow φ y - E.condBelow φ x) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h3)]
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h4 hy)
  strict := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with h | h
    · rw [condBelow_of_nonpos h.symm.le]
      exact (condBelow_mem_Ioo hφ (hx.1.trans_lt hxy)).1
    · have h1 := condBelow_increment hφ hx.1 hxy.le
      have h2 := (condBelow_mem_Ioo hφ h).2
      have h3 := E.F_strictMonoOn hx hy hxy
      have hyp := E.F_pos (h.trans hxy)
      have h4 : 0 < E.F y * (E.condBelow φ y - E.condBelow φ x) := by
        nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]
      exact sub_pos.1 (pos_of_mul_pos_right h4 hyp.le)
  zero := condBelow_of_nonpos le_rfl

omit hφ

/-! ### The recursion -/

variable {D : ValueDist}

/-- The expected `q`-th highest of `r` independent draws from `D`, given that all are below `t`,
defined by the recursion (15.9): the highest `u` of the `r` draws is distributed according to
`F(u)^r / F(t)^r`, and the other `r - 1` draws are below `u`. For `q = 0` it is `t`. -/
noncomputable def restMean (D : ValueDist) : ℕ → ℕ → ℝ → ℝ
  | _, 0, t => t
  | r, q + 1, t => (D.F t ^ r)⁻¹ *
      ∫ u in Set.Iio t, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law

@[simp] theorem restMean_zero (D : ValueDist) (r : ℕ) (t : ℝ) : restMean D r 0 t = t := by
  cases r <;> rfl

theorem restMean_succ (D : ValueDist) (r q : ℕ) (t : ℝ) : restMean D r (q + 1) t =
    (D.F t ^ r)⁻¹ * ∫ u in Set.Iio t, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law := by
  cases r <;> rfl

/-- The recursion is the conditional expectation `E[φ(Y₁) | Y₁ < t]` for the highest `Y₁` of `r`
draws. -/
theorem restMean_succ_eq (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    restMean D r (q + 1) = (highestDist D r hr).condBelow (restMean D (r - 1) q) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · rw [condBelow_of_nonpos ht, restMean_succ, D.F_eq_zero ht, zero_pow (by omega), inv_zero,
      zero_mul]
  · rw [restMean_succ, D.setIntegral_law_Iio _ ht.le, ValueDist.condBelow, highestDist_F, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    change _ = _ * highestPDF D r u
    unfold highestPDF
    ring

/-- `restMean D r q` is a bid function if `q ≤ r`. -/
theorem isBidFunction_restMean (D : ValueDist) (q : ℕ) :
    ∀ r, q ≤ r → IsBidFunction D.ω (restMean D r q) := by
  induction q with
  | zero =>
    intro r _
    have : restMean D r 0 = fun t => t := funext (restMean_zero D r)
    rw [this]
    exact isBidFunction_id _
  | succ q ih =>
    intro r hr
    rw [restMean_succ_eq D (by omega) q]
    exact IsBidFunction.condBelow (E := highestDist D r (by omega)) (ih (r - 1) (by omega))

/-- `0 < restMean D r (q + 1) t < restMean D (r - 1) q t` at positive values `t`. -/
theorem restMean_succ_mem_Ioo (D : ValueDist) {r q : ℕ} (hq : q + 1 ≤ r) {t : ℝ} (ht : 0 < t) :
    restMean D r (q + 1) t ∈ Set.Ioo 0 (restMean D (r - 1) q t) := by
  rw [restMean_succ_eq D (by omega) q]
  exact condBelow_mem_Ioo (E := highestDist D r (by omega))
    (isBidFunction_restMean D q (r - 1) (by omega)) ht

theorem restMean_nonneg (D : ValueDist) {r q : ℕ} (hq : q ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ restMean D r q t := (isBidFunction_restMean D q r hq).nonneg (E := D) ht

theorem restMean_le (D : ValueDist) (q : ℕ) :
    ∀ r, q ≤ r → ∀ {t : ℝ}, 0 ≤ t → restMean D r q t ≤ t := by
  induction q with
  | zero => exact fun r _ t _ => (restMean_zero D r t).le
  | succ q ih =>
    intro r hr t ht
    rcases ht.eq_or_lt with h | h
    · rw [← h, (isBidFunction_restMean D (q + 1) r hr).zero]
    · exact (restMean_succ_mem_Ioo D hr h).2.le.trans (ih (r - 1) (by omega) ht)

theorem restMean_lt (D : ValueDist) {r q : ℕ} (hq : q + 1 ≤ r) {t : ℝ} (ht : 0 < t) :
    restMean D r (q + 1) t < t :=
  (restMean_succ_mem_Ioo D hq ht).2.trans_le (restMean_le D q (r - 1) (by omega) ht.le)

theorem integrable_restMean (hD : Integrable (fun x => x) D.law) {r q : ℕ} (hq : q ≤ r) :
    Integrable (restMean D r q) D.law := by
  refine hD.mono' (isBidFunction_restMean D q r hq).cont.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_openSupport] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (restMean_nonneg D hq ht.1.le)]
  exact restMean_le D q r hq ht.1.le

theorem integrable_weight_mul {g : ℝ → ℝ} (hg : Integrable g D.law) (r : ℕ) :
    Integrable (fun u => r * D.F u ^ (r - 1) * g u) D.law := by
  refine hg.bdd_mul (c := r) ((continuous_const.mul
    (D.F_continuous.pow _)).aestronglyMeasurable) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (D.F_nonneg u) _))]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (D.F_nonneg u) (D.F_le_one u))

/-- `∫_{u < t} r F(u)^{r-1} M(u) dF(u) = F(t)^r restMean D r (q + 1) t`. -/
theorem setIntegral_weight (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) (q : ℕ) (t : ℝ) :
    ∫ u in Set.Iio t, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law =
      D.F t ^ r * restMean D r (q + 1) t := by
  rcases le_or_gt t 0 with ht | ht
  · have h0 : D.law (Set.Iio t) = 0 := measure_mono_null Set.Iio_subset_Iic_self (by
      rw [D.law_Iic, D.F_eq_zero ht, ENNReal.ofReal_zero])
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, D.F_eq_zero ht, zero_pow (by omega),
      zero_mul]
  · rw [restMean_succ, mul_inv_cancel_left₀ (pow_ne_zero _ (D.F_pos ht).ne')]

/-- `∫_{u < t} r F(u)^{r-1} dF(u) = F(t)^r`. -/
theorem setIntegral_weight_one (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    ∫ u in Set.Iio t, r * D.F u ^ (r - 1) ∂D.law = D.F t ^ r := by
  have h := (highestDist D r hr).law_real_Iio t
  rw [highestDist_F, measureReal_def, ← ENNReal.toReal_ofReal (r := D.F t ^ r)
    (pow_nonneg (D.F_nonneg t) _)] at h
  rcases le_or_gt t 0 with ht | ht
  · have h0 : D.law (Set.Iio t) = 0 := measure_mono_null Set.Iio_subset_Iic_self (by
      rw [D.law_Iic, D.F_eq_zero ht, ENNReal.ofReal_zero])
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, D.F_eq_zero ht, zero_pow (by omega)]
  · rw [D.setIntegral_law_Iio _ ht.le, ← highestDist_F D hr, ValueDist.F_eq_integral]
    exact intervalIntegral.integral_congr fun u _ => rfl

/-- A bid `b` that is at least the bid `restMean D r (q + 1) t` for every `t` in the lower set `T`
is at least the average of `restMean D (r - 1) q` on the event that the highest of `r` draws lies in
`T`. This is where the bid in the first-price auction pays for the option to wait. -/
theorem setIntegral_weight_le (hD : Integrable (fun x => x) D.law) {r q : ℕ} (hq : q + 1 ≤ r)
    {T : Set ℝ} (hT : IsLowerSet T) {b : ℝ} (hb : ∀ t ∈ T, restMean D r (q + 1) t ≤ b) :
    ∫ u in T, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law ≤
      ∫ u in T, r * D.F u ^ (r - 1) * b ∂D.law := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hi1 := integrable_weight_mul (integrable_restMean hD (r := r - 1) (q := q) (by omega)) r
  have hi2 := integrable_weight_mul (D := D) (integrable_const b) r
  have hi := hi1.sub hi2
  set g : ℝ → ℝ := fun u => r * D.F u ^ (r - 1) * restMean D (r - 1) q u -
    r * D.F u ^ (r - 1) * b with hg
  have key : ∀ z ∈ T, ∫ u in Set.Iio z, g u ∂D.law ≤ 0 := by
    intro z hz
    rw [integral_sub hi1.integrableOn hi2.integrableOn, setIntegral_weight D (by omega),
      integral_mul_const, setIntegral_weight_one D (by omega), ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (D.F_nonneg z) _) (sub_nonpos.2 (hb z hz))
  suffices h : ∫ u in T, g u ∂D.law ≤ 0 by
    rw [integral_sub hi1.integrableOn hi2.integrableOn] at h
    linarith
  rcases T.eq_empty_or_nonempty with h | hne
  · simp [h]
  by_cases hbdd : BddAbove T
  · have hsub1 : Set.Iio (sSup T) ⊆ T := fun u hu => by
      obtain ⟨z, hz, huz⟩ := exists_lt_of_lt_csSup hne hu
      exact hT huz.le hz
    have hae : T =ᵐ[D.law] Set.Iio (sSup T) := by
      have h1 : ∀ᵐ u ∂D.law, u ≠ sSup T := by
        rw [ae_iff]; simp
      filter_upwards [h1] with u hu
      exact propext ⟨fun h => lt_of_le_of_ne (le_csSup hbdd h) hu, fun h => hsub1 h⟩
    rw [setIntegral_congr_set hae]
    obtain ⟨z, hzm, hzlim, hzmem⟩ := exists_seq_tendsto_sSup hne hbdd
    have hU : Set.Iio (sSup T) =ᵐ[D.law] ⋃ n, Set.Iio (z n) := by
      refine Filter.Eventually.of_forall fun u => propext ⟨fun hu => ?_, fun hu => ?_⟩
      · obtain ⟨n, hn⟩ := (hzlim.eventually (lt_mem_nhds hu)).exists
        exact Set.mem_iUnion.2 ⟨n, hn⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hu
        exact lt_of_lt_of_le hn (le_csSup hbdd (hzmem n))
    rw [setIntegral_congr_set hU]
    exact le_of_tendsto' (tendsto_setIntegral_of_monotone (fun n => measurableSet_Iio)
      (fun m n hmn => Set.Iio_subset_Iio (hzm hmn)) hi.integrableOn) fun n => key _ (hzmem n)
  · have hU : T = Set.univ := Set.eq_univ_of_forall fun u => by
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨z, hz, huz⟩ := hbdd u
      exact hT huz.le hz
    rw [hU, Measure.restrict_univ]
    refine le_of_tendsto' ((aecover_Iio (μ := D.law)
      Filter.tendsto_id).integral_tendsto_of_countably_generated hi) fun z => key z ?_
    rw [hU]; trivial

/-! ### The meaning of `restMean` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `Prob[all values in A below t] = F(t)^{|A|}`. -/
theorem prob_below_Iio (D : ValueDist) (A : Finset ι) (t : ℝ) :
    (Measure.pi fun _ : ι => D.law).real (Below A (Set.Iio t)) = D.F t ^ A.card := by
  have := D.isProbabilityMeasure_law
  rw [measureReal_below, D.law_real_Iio]

/-- The integral of the `q + 1`-st highest value over the event that `j` has the highest value `t`,
and the same for all lower ranks. This and `setIntegral_kth` are proved together. -/
theorem setIntegral_kth_aux (hD : Integrable (fun x => x) D.law) (q : ℕ) :
    (∀ (A : Finset ι) (j : ι), j ∈ A → q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1) (Function.update w j t)
        ∂(Measure.pi fun _ => D.law) =
          D.F t ^ (A.card - 1) * restMean D (A.card - 1) q t) ∧
    (∀ A : Finset ι, q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ v in Below A (Set.Iio t), kth A (q + 1) v ∂(Measure.pi fun _ => D.law) =
        D.F t ^ A.card * restMean D A.card (q + 1) t) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have step : ∀ q : ℕ, (∀ (A : Finset ι) (j : ι), j ∈ A → q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1) (Function.update w j t)
        ∂(Measure.pi fun _ => D.law) =
          D.F t ^ (A.card - 1) * restMean D (A.card - 1) q t) →
      ∀ A : Finset ι, q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ v in Below A (Set.Iio t), kth A (q + 1) v ∂(Measure.pi fun _ => D.law) =
        D.F t ^ A.card * restMean D A.card (q + 1) t := by
    intro q h A hA t
    rw [setIntegral_below (Finset.card_pos.1 (by omega)) (isLowerSet_Iio t)
      (integrable_kth hD A _).integrableOn, Finset.sum_congr rfl fun j hj =>
        setIntegral_congr_fun measurableSet_Iio fun u _ => h A j hj hA u,
      Finset.sum_const, nsmul_eq_mul, ← integral_const_mul,
      ← setIntegral_weight D (by omega)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (mul_assoc _ _ _).symm)
  induction q with
  | zero =>
    refine ⟨fun A j hj hA t => ?_, step 0 fun A j hj hA t => ?_⟩ <;>
    · rw [setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio)
        fun w hw => kth_one_update hj hw, setIntegral_const, prob_below_Iio,
        Finset.card_erase_of_mem hj, smul_eq_mul, restMean_zero]
  | succ q ih =>
    have h1 : ∀ (A : Finset ι) (j : ι), j ∈ A → q + 1 + 1 ≤ A.card → ∀ t : ℝ,
        ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1 + 1) (Function.update w j t)
          ∂(Measure.pi fun _ => D.law) =
            D.F t ^ (A.card - 1) * restMean D (A.card - 1) (q + 1) t := by
      intro A j hj hA t
      have hc := Finset.card_erase_of_mem hj
      rw [setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio)
        fun w hw => kth_update (by omega) hA hj hw,
        ih.2 (A.erase j) (by omega) t, hc]
    exact ⟨h1, step _ h1⟩

omit [DecidableEq ι] in
/-- The expected `q + 1`-st highest value in `A`, integrated over the event that all values in `A`
are below `t`: `F(t)^r restMean D r (q + 1) t` for `r = |A|`. -/
theorem setIntegral_kth (hD : Integrable (fun x => x) D.law) {q : ℕ} {A : Finset ι}
    (hA : q + 1 ≤ A.card) (t : ℝ) :
    ∫ v in Below A (Set.Iio t), kth A (q + 1) v ∂(Measure.pi fun _ => D.law) =
      D.F t ^ A.card * restMean D A.card (q + 1) t := by
  classical
  exact (setIntegral_kth_aux hD q).2 A hA t

/-- The same integral over the event that `j` has the highest value `t`. -/
theorem setIntegral_kth_update (hD : Integrable (fun x => x) D.law) {q : ℕ} {A : Finset ι} {j : ι}
    (hj : j ∈ A) (hA : q + 1 ≤ A.card) (t : ℝ) :
    ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1) (Function.update w j t)
      ∂(Measure.pi fun _ => D.law) = D.F t ^ (A.card - 1) * restMean D (A.card - 1) q t :=
  (setIntegral_kth_aux hD q).1 A j hj hA t

theorem integrable_kth_update (hD : Integrable (fun x => x) D.law) (A : Finset ι) {q : ℕ}
    (hA : q + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t : ℝ) :
    IntegrableOn (fun w => kth A (q + 1) (Function.update w j t))
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have hm := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    exact (integrableOn_const (C := t)).congr_fun (fun w hw => (kth_one_update hj hw).symm) hm
  · exact (integrable_kth hD (A.erase j) q).integrableOn.congr_fun
      (fun w hw => (kth_update h hA hj hw).symm) hm

/-! ### The bids -/

/-- The bid of a bidder with value `x` in auction `k + 1` (`k = 0, …, K - 1`) of `K` sequential
first-price auctions with `N` bidders. In that auction `N - 1 - k` rivals are left and `K - k`
objects are still to be sold, including the present one. -/
noncomputable def firstBid (D : ValueDist) (N K k : ℕ) : ℝ → ℝ := restMean D (N - 1 - k) (K - k)

/-- The bid of a bidder with value `x` in auction `k + 1` (`k = 0, …, K - 1`) of `K` sequential
second-price auctions with `N` bidders. -/
noncomputable def secondBid (D : ValueDist) (N K k : ℕ) : ℝ → ℝ :=
  restMean D (N - 2 - k) (K - 1 - k)

/-- **(15.11)** (Krishna, p. 222): `β^II_k = β^I_{k+1}`. -/
theorem secondBid_eq_firstBid (D : ValueDist) (N K k : ℕ) :
    secondBid D N K k = firstBid D N K (k + 1) := by
  unfold secondBid firstBid
  congr 1 <;> omega

/-- Krishna, p. 222: in the last second-price auction the bid is the value. -/
theorem secondBid_last (D : ValueDist) (N : ℕ) {K k : ℕ} (hk : K ≤ k + 1) (x : ℝ) :
    secondBid D N K k x = x := by
  rw [secondBid, show K - 1 - k = 0 by omega, restMean_zero]

theorem isBidFunction_firstBid (D : ValueDist) {N K : ℕ} (hK : K < N) (k : ℕ) :
    IsBidFunction D.ω (firstBid D N K k) := isBidFunction_restMean D _ _ (by omega)

theorem isBidFunction_secondBid (D : ValueDist) {N K : ℕ} (hK : K < N) (k : ℕ) :
    IsBidFunction D.ω (secondBid D N K k) := isBidFunction_restMean D _ _ (by omega)

/-- **p. 219** (Krishna): `β^I_{k+1}(x) > β^I_k(x)`, and **p. 224**: `β^II_k(x) > β^I_k(x)`, for
`x > 0`. -/
theorem firstBid_mem_Ioo (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : 0 < x) : firstBid D N K k x ∈ Set.Ioo 0 (firstBid D N K (k + 1) x) := by
  have h := restMean_succ_mem_Ioo D (r := N - 1 - k) (q := K - 1 - k) (by omega) hx
  unfold firstBid
  rwa [show K - k = K - 1 - k + 1 by omega, show N - 1 - (k + 1) = N - 1 - k - 1 by omega,
    show K - (k + 1) = K - 1 - k by omega]

end Krishna.SequentialSales
