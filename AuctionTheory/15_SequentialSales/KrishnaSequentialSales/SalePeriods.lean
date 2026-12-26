/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.PriceMartingale

/-!
# The auction in which a bidder wins

Krishna, *Auction Theory*, pp. 215-219, 222. A bidder with value `x` wins auction `k` if
`Y_k < x < Y_{k-1}`, where `Y_1 ≥ Y_2 ≥ ⋯` are the values of the rivals. As everywhere in this
project, periods are counted from `0`: `WinsAt A k x` is the event that the bidder wins auction
`k + 1` against the rivals in `A`.

* `measureReal_winsAt`: the probability of the event, `C(n, k) (1 - F(x))^k F(x)^{n-k}`.
* `setIntegral_winsAt`: given the event, `Y_{k+1}` is distributed as the highest of `n - k` draws,
  given that it is below `x`.
* `setIntegral_winsAt_kth`, `condExp_winsAt`: the expectation of a later `Y_{k+q}` given the event
  is `restMean D (n - k) q x`. These are the conditional expectations of the book, taken with
  respect to `ProbabilityTheory.cond` on an event of positive probability.
* `setIntegral_next_lt`: the distribution of `Y_{k+2}` given `Y_1, …, Y_{k+1}`, equation (15.2).
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] {D : ValueDist}

omit [Fintype ι] in
/-- The event `Y_{k+1} < x < Y_k` (without the upper bound if `k = 0`): a bidder with value `x` wins
auction `k + 1` against the rivals in `A`, if the objects are sold in the order of values. -/
def WinsAt (A : Finset ι) (k : ℕ) (x : ℝ) : Set (ι → ℝ) :=
  {v | kth A (k + 1) v < x ∧ (1 ≤ k → x < kth A k v)}

omit [Fintype ι] in
theorem measurableSet_winsAt (A : Finset ι) (k : ℕ) (x : ℝ) : MeasurableSet (WinsAt A k x) := by
  refine (measurableSet_lt (measurable_kth A _) measurable_const).inter ?_
  by_cases hk : 1 ≤ k
  · simp only [hk, forall_const]
    exact measurableSet_lt measurable_const (measurable_kth A k)
  · simp only [hk, false_imp_iff]
    exact MeasurableSet.univ

omit [Fintype ι] in
theorem winsAt_zero {A : Finset ι} (hA : A.Nonempty) (x : ℝ) :
    WinsAt A 0 x = Below A (Set.Iio x) := by
  ext v
  have : Nonempty {j // j ∈ A} := hA.coe_sort
  simp [WinsAt, kth, orderStat_one_lt_iff, mem_below]

/-- A function of one of the ordered values is integrable if it is integrable for one draw. -/
theorem integrable_comp_kth {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (hm : Measurable φ)
    {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (hA : m ≤ A.card) :
    Integrable (fun v => φ (kth A m v)) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hs : Integrable (fun v : ι → ℝ => ∑ l, |φ (v l)|) (Measure.pi fun _ : ι => D.law) := by
    refine integrable_finsetSum _ fun l _ => ?_
    exact ((measurePreserving_eval (fun _ : ι => D.law) l).integrable_comp
      hφ.aestronglyMeasurable).2 hφ |>.abs
  refine hs.mono' (hm.comp (measurable_kth A m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  obtain ⟨j, -, hj⟩ := exists_kth_eq h1 hA v
  rw [hj, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun l => |φ (v l)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

theorem setIntegral_winsAt_aux {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (hm : Measurable φ) (x : ℝ)
    (k : ℕ) : ∀ (A : Finset ι) (s : Set ℝ), k + 1 ≤ A.card → IsLowerSet s → x ∈ s →
      D.F x ^ (A.card - k) * ∫ v in Below A s,
        (WinsAt A k x).indicator (fun v => φ (kth A (k + 1) v)) v ∂(Measure.pi fun _ => D.law) =
      (∫ v in Below A s, (WinsAt A k x).indicator (fun _ => 1) v ∂(Measure.pi fun _ => D.law)) *
        ∫ u in Set.Iio x, (A.card - k : ℕ) * D.F u ^ (A.card - k - 1) * φ u ∂D.law := by
  classical
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  induction k with
  | zero =>
    intro A s hA hs hx
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hsub : WinsAt A 0 x ∩ Below A s = Below A (Set.Iio x) := by
      rw [winsAt_zero hne]
      exact Set.inter_eq_left.2 fun v hv j hj => hs (le_of_lt (hv j hj)) hx
    have hmW := measurableSet_winsAt A 0 x
    rw [integral_indicator hmW, integral_indicator hmW, Measure.restrict_restrict hmW, hsub,
      setIntegral_const, smul_eq_mul, mul_one, prob_below_Iio]
    have hi := (integrable_comp_kth hφ hm (A := A) (m := 0 + 1) le_rfl hA).integrableOn
      (s := Below A (Set.Iio x))
    rw [setIntegral_below hne (isLowerSet_Iio x) hi]
    have hj : ∀ j ∈ A, ∫ t in Set.Iio x, ∫ w in Below (A.erase j) (Set.Iio t),
        φ (kth A (0 + 1) (Function.update w j t)) ∂(Measure.pi fun _ => D.law) ∂D.law =
        ∫ u in Set.Iio x, D.F u ^ (A.card - 1) * φ u ∂D.law := by
      intro j hj
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
      simp only
      rw [setIntegral_congr_fun hmB (g := fun _ => φ t) fun w hw => by
          simp only [zero_add, kth_one_update hj hw],
        setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul]
    rw [Finset.sum_congr rfl hj, Finset.sum_const, nsmul_eq_mul, Nat.sub_zero,
      ← integral_const_mul]
    simp only [mul_assoc]
  | succ k ih =>
    intro A s hA hs hx
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hmW := measurableSet_winsAt A (k + 1) x
    have i1 := ((integrable_comp_kth hφ hm (A := A) (m := k + 1 + 1) (by omega) hA).indicator
      hmW).integrableOn (s := Below A s)
    have i2 := ((integrable_const (μ := Measure.pi fun _ : ι => D.law) (1 : ℝ)).indicator
      hmW).integrableOn (s := Below A s)
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := D.law) x))] with t ht
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hc := Finset.card_erase_of_mem hj
    rcases lt_or_gt_of_ne (show t ≠ x from ht) with htx | htx
    · have h0 : ∀ g : (ι → ℝ) → ℝ, ∀ w ∈ Below (A.erase j) (Set.Iio t),
          (WinsAt A (k + 1) x).indicator g (Function.update w j t) = 0 := fun g w hw => by
        refine Set.indicator_of_notMem (fun h => ?_) _
        have h1 := h.2 (by omega)
        exact absurd (h1.trans_le (kth_update_le (by omega) (by omega) hw)) htx.not_gt
      rw [setIntegral_eq_zero_of_forall_eq_zero (h0 _),
        setIntegral_eq_zero_of_forall_eq_zero (h0 _)]
      simp
    · have hiff : ∀ w ∈ Below (A.erase j) (Set.Iio t),
          (Function.update w j t ∈ WinsAt A (k + 1) x ↔ w ∈ WinsAt (A.erase j) k x) := by
        intro w hw
        simp only [WinsAt, Set.mem_ofPred_eq]
        rw [kth_update (by omega) (by omega) hj hw]
        refine and_congr_right fun _ => ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [zero_add, le_refl, forall_const, kth_one_update hj hw]
          simpa using htx
        · rw [kth_update hk (by omega) hj hw]
          exact ⟨fun h _ => h (by omega), fun h _ => h hk⟩
      have h1 : ∀ (g g' : (ι → ℝ) → ℝ), (∀ w ∈ Below (A.erase j) (Set.Iio t),
          g (Function.update w j t) = g' w) → ∀ w ∈ Below (A.erase j) (Set.Iio t),
          (WinsAt A (k + 1) x).indicator g (Function.update w j t) =
            (WinsAt (A.erase j) k x).indicator g' w := fun g g' hg w hw => by
        by_cases h : w ∈ WinsAt (A.erase j) k x
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff w hw).2 h), hg w hw]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hiff w hw).1 h')]
      have h := ih (A.erase j) (Set.Iio t) (by omega) (isLowerSet_Iio t) htx
      rw [hc, show A.card - 1 - k = A.card - (k + 1) by omega] at h
      rw [setIntegral_congr_fun hmB (h1 _ (fun w => φ (kth (A.erase j) (k + 1) w)) fun w hw => by
          rw [kth_update (by omega) (by omega) hj hw]),
        setIntegral_congr_fun hmB (h1 _ (fun _ => 1) fun _ _ => rfl)]
      exact h

/-- Given that `Y_{k+1} < x < Y_k`, the value `Y_{k+1}` is distributed as the highest of `n - k`
independent draws, given that it is below `x` (Krishna, pp. 215, 218). -/
theorem setIntegral_winsAt {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (hm : Measurable φ) (x : ℝ)
    {A : Finset ι} {k : ℕ} (hA : k + 1 ≤ A.card) :
    D.F x ^ (A.card - k) * ∫ v in WinsAt A k x, φ (kth A (k + 1) v)
        ∂(Measure.pi fun _ => D.law) =
      (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) *
        ∫ u in Set.Iio x, (A.card - k : ℕ) * D.F u ^ (A.card - k - 1) * φ u ∂D.law := by
  have := D.isProbabilityMeasure_law
  have h := setIntegral_winsAt_aux hφ hm x k A Set.univ hA isLowerSet_univ (Set.mem_univ x)
  simp only [below_univ, Measure.restrict_univ] at h
  rw [integral_indicator (measurableSet_winsAt A k x),
    integral_indicator (measurableSet_winsAt A k x)] at h
  simpa using h

/-! ### The probability of winning auction `k + 1` -/

theorem measureReal_kth_le (D : ValueDist) (A : Finset ι) (m : ℕ) (x : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {v | kth A m v ≤ x} = orderStatCDF D.law A.card m x := by
  have := D.isProbabilityMeasure_law
  rw [orderStatCDF_eq D.law (ι := {j // j ∈ A}) (Fintype.card_coe A)]
  have hs : MeasurableSet {y : {j // j ∈ A} → ℝ | orderStat m y ≤ x} :=
    measurableSet_le (measurable_orderStat m) measurable_const
  rw [← (measurePreserving_restrict (μ := D.law) A).measureReal_preimage hs.nullMeasurableSet]
  rfl

/-- The values below and at most `x` have the same probability. -/
theorem kth_lt_ae_eq (D : ValueDist) {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (hA : m ≤ A.card) (x : ℝ) :
    ({v | kth A m v < x} : Set (ι → ℝ)) =ᵐ[Measure.pi fun _ : ι => D.law] {v | kth A m v ≤ x} := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h : ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ l, v l ≠ x :=
    ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : ι => D.law) l).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) x))
  filter_upwards [h] with v hv
  obtain ⟨j, -, hj⟩ := exists_kth_eq h1 hA v
  refine propext (show kth A m v < x ↔ kth A m v ≤ x from ?_)
  rw [hj]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hv j)⟩

/-- The probability that a bidder with value `x` wins auction `k + 1` against `n` rivals is
`C(n, k) (1 - F(x))^k F(x)^{n-k}`. -/
theorem measureReal_winsAt {A : Finset ι} {k : ℕ} (hA : k + 1 ≤ A.card) (x : ℝ) :
    (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) =
      A.card.choose k * (D.F x ^ (A.card - k) * (1 - D.F x) ^ k) := by
  have := D.isProbabilityMeasure_law
  have hlt : ∀ m, 1 ≤ m → m ≤ A.card → (Measure.pi fun _ : ι => D.law).real {v | kth A m v < x} =
      ∑ j ∈ Finset.range m, (A.card.choose j : ℝ) * (D.F x ^ (A.card - j) * (1 - D.F x) ^ j) := by
    intro m h1 h2
    rw [measureReal_congr (kth_lt_ae_eq D h1 h2 x), measureReal_kth_le,
      orderStatCDF_eq_sum D.law h1 h2, D.F_eq_measureReal]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : (WinsAt A 0 x : Set (ι → ℝ)) = {v | kth A (0 + 1) v < x} := by
      ext v; simp [WinsAt]
    rw [this, hlt _ (by omega) hA]
    simp
  · have hset : (WinsAt A k x : Set (ι → ℝ)) = {v | kth A (k + 1) v < x} \ {v | kth A k v ≤ x} := by
      ext v; simp [WinsAt, Nat.one_le_iff_ne_zero.2 hk.ne']
    have hsub : {v : ι → ℝ | kth A k v < x} ⊆ {v | kth A (k + 1) v < x} := fun v hv =>
      lt_of_le_of_lt (orderStat_anti hk (Nat.le_succ k) (by rwa [Fintype.card_coe]) _) hv
    have hae : ({v | kth A (k + 1) v < x} \ {v | kth A k v < x} : Set (ι → ℝ))
        =ᵐ[Measure.pi fun _ : ι => D.law] {v | kth A (k + 1) v < x} \ {v | kth A k v ≤ x} := by
      filter_upwards [kth_lt_ae_eq (A := A) D hk (by omega) x] with v hv
      have hv' : (v ∈ {v | kth A k v < x}) = (v ∈ {v | kth A k v ≤ x}) := hv
      exact congrArg (fun p : Prop => v ∈ {v | kth A (k + 1) v < x} ∧ ¬ p) hv'
    rw [hset, ← measureReal_congr hae, measureReal_sdiff hsub
      (measurableSet_lt (measurable_kth A k) measurable_const), hlt _ (by omega) hA,
      hlt _ hk (by omega), Finset.sum_range_succ]
    ring

theorem winsAt_pos {A : Finset ι} {k : ℕ} (hA : k + 1 ≤ A.card) {x : ℝ}
    (hx : x ∈ openSupport D.ω) : 0 < (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) := by
  rw [measureReal_winsAt hA]
  have h := D.F_mem_Ioo hx
  exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega))
    (mul_pos (pow_pos h.1 _) (pow_pos (sub_pos.2 h.2) _))

/-! ### Later values given that auction `k + 1` is won -/

/-- For every `x`, the expectation of `restMean D (n - k - 1) q Y_{k+1}` on the event
`Y_{k+1} < x < Y_k` is `P(Y_{k+1} < x < Y_k) restMean D (n - k) (q + 1) x`. -/
theorem setIntegral_winsAt_restMean (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) (x : ℝ) :
    ∫ v in WinsAt A k x, restMean D (A.card - k - 1) q (kth A (k + 1) v)
        ∂(Measure.pi fun _ => D.law) =
      (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) *
        restMean D (A.card - k) (q + 1) x := by
  have h := setIntegral_winsAt (A := A) (k := k)
    (integrable_restMean hD (show q ≤ A.card - k - 1 by omega))
    (isBidFunction_restMean D q _ (by omega)).cont.measurable x (by omega)
  rw [setIntegral_weight D (by omega) q x] at h
  by_cases h0 : D.F x = 0
  · have h1 : (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) = 0 := by
      rw [measureReal_winsAt (by omega), h0, zero_pow (by omega)]; simp
    have := D.isProbabilityMeasure_law
    rw [h1, zero_mul, setIntegral_measure_zero]
    exact (measureReal_eq_zero_iff).1 h1
  · refine mul_left_cancel₀ (pow_ne_zero (A.card - k) h0) ?_
    rw [h]; ring

/-- For every `x`, the expectation of `Y_{k+1+q}` on the event `Y_{k+1} < x < Y_k` is
`P(Y_{k+1} < x < Y_k) restMean D (n - k) (q + 1) x`. -/
theorem setIntegral_winsAt_kth (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) (x : ℝ) :
    ∫ v in WinsAt A k x, kth A (k + 1 + q) v ∂(Measure.pi fun _ => D.law) =
      (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) *
        restMean D (A.card - k) (q + 1) x := by
  rw [← setIntegral_winsAt_restMean hD hA x]
  set B : Set (Fin (k + 1) → ℝ) := {z | z ⟨k, by omega⟩ < x ∧
    ∀ h : 1 ≤ k, x < z ⟨k - 1, by omega⟩} with hB
  have hBm : MeasurableSet B := by
    refine (measurableSet_lt (measurable_pi_apply _) measurable_const).inter ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, forall_true_left]
      exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · simp only [hk, IsEmpty.forall_iff]
      exact MeasurableSet.univ
  have hiff : ∀ v : ι → ℝ, (fun l : Fin (k + 1) => kth A (l + 1) v) ∈ B ↔ v ∈ WinsAt A k x := by
    intro v
    simp only [hB, WinsAt, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h hk => ?_, fun h hk => ?_⟩
    · have := h hk; rwa [Nat.sub_add_cancel hk] at this
    · have := h hk; rwa [Nat.sub_add_cancel hk]
  have h := setIntegral_rank hD q k A Set.univ (B.indicator fun _ => 1) isLowerSet_univ
    (measurable_const.indicator hBm)
    ⟨1, fun z => by by_cases hz : z ∈ B <;> simp [hz]⟩ hA
  simp only [below_univ, Measure.restrict_univ] at h
  have e : ∀ g : (ι → ℝ) → ℝ, ∫ v in WinsAt A k x, g v ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v, B.indicator (fun _ => (1 : ℝ)) (fun l : Fin (k + 1) => kth A (l + 1) v) * g v
        ∂(Measure.pi fun _ : ι => D.law) := fun g => by
    rw [← integral_indicator (measurableSet_winsAt A k x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ WinsAt A k x
    · simp only [Set.indicator_of_mem hv, Set.indicator_of_mem ((hiff v).2 hv), one_mul]
    · simp only [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem fun h' => hv ((hiff v).1 h'), zero_mul]
  rw [e, e, h, show A.card - k - 1 = A.card - (k + 1) by omega]

/-- The conditional expectation of `g` given the event `Y_{k+1} < x < Y_k` for the values of the
rivals in `A`. -/
noncomputable def condWin (D : ValueDist) (A : Finset ι) (k : ℕ) (x : ℝ) (g : (ι → ℝ) → ℝ) : ℝ :=
  ∫ v, g v ∂(ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law) (WinsAt A k x))

theorem condWin_eq (A : Finset ι) (k : ℕ) (x : ℝ) (g : (ι → ℝ) → ℝ) :
    condWin D A k x g = ((Measure.pi fun _ : ι => D.law).real (WinsAt A k x))⁻¹ *
      ∫ v in WinsAt A k x, g v ∂(Measure.pi fun _ => D.law) := by
  rw [condWin, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

/-- `E[Y_{k+1+q} given Y_{k+1} < x < Y_k] = restMean D (n - k) (q + 1) x`. -/
theorem condWin_kth (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    condWin D A k x (kth A (k + 1 + q)) = restMean D (A.card - k) (q + 1) x := by
  rw [condWin_eq, setIntegral_winsAt_kth hD hA, inv_mul_cancel_left₀]
  exact (winsAt_pos (by omega) hx).ne'

theorem condWin_restMean (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    condWin D A k x (fun v => restMean D (A.card - k - 1) q (kth A (k + 1) v)) =
      restMean D (A.card - k) (q + 1) x := by
  rw [condWin_eq, setIntegral_winsAt_restMean hD hA, inv_mul_cancel_left₀]
  exact (winsAt_pos (by omega) hx).ne'

/-! ### The next value given the highest ones -/

/-- **Equation (15.2) and p. 218** (Krishna), with `n = N - 1` rivals. Given `Y₁, …, Y_{k+1}`, the
probability that `Y_{k+2} < z` is `F(min(z, Y_{k+1}))^{n-k-1} / F(Y_{k+1})^{n-k-1}`; it depends on
`Y_{k+1}` only. The statement gives all integrals of bounded functions of `(Y₁, …, Y_{k+1})`. -/
theorem setIntegral_next_lt (z : ℝ) (k : ℕ) : ∀ (A : Finset ι)
    (s : Set ℝ) (G : (Fin (k + 1) → ℝ) → ℝ), IsLowerSet s → Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
      k + 2 ≤ A.card →
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) *
        {v | kth A (k + 2) v < z}.indicator (fun _ => 1) v ∂(Measure.pi fun _ => D.law) =
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) *
        (D.F (min z (kth A (k + 1) v)) ^ (A.card - (k + 1)) /
          D.F (kth A (k + 1) v) ^ (A.card - (k + 1))) ∂(Measure.pi fun _ => D.law) := by
  classical
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hfrac : ∀ (r : ℕ) (y : ℝ), D.F (min z y) ^ r / D.F y ^ r ∈ Set.Icc (0 : ℝ) 1 := fun r y =>
    ⟨div_nonneg (pow_nonneg (D.F_nonneg _) _) (pow_nonneg (D.F_nonneg _) _),
      div_le_one_of_le₀ (pow_le_pow_left₀ (D.F_nonneg _) (D.F_mono (min_le_right _ _)) _)
        (pow_nonneg (D.F_nonneg _) _)⟩
  have hint : ∀ (k : ℕ) (A : Finset ι) (s : Set ℝ) (G : (Fin (k + 1) → ℝ) → ℝ), Measurable G →
      (∃ C, ∀ z, |G z| ≤ C) →
      IntegrableOn (fun v => G (fun l => kth A (l + 1) v) *
        {v | kth A (k + 2) v < z}.indicator (fun _ => 1) v) (Below A s)
        (Measure.pi fun _ : ι => D.law) ∧
      IntegrableOn (fun v => G (fun l => kth A (l + 1) v) *
        (D.F (min z (kth A (k + 1) v)) ^ (A.card - (k + 1)) /
          D.F (kth A (k + 1) v) ^ (A.card - (k + 1)))) (Below A s)
        (Measure.pi fun _ : ι => D.law) := by
    intro k A s G hG ⟨C, hC⟩
    have hGm := (hG.comp (measurable_kths A (k + 1))).aestronglyMeasurable
      (μ := Measure.pi fun _ : ι => D.law)
    constructor
    · exact (((integrable_const (1 : ℝ)).indicator (measurableSet_lt (measurable_kth A _)
        measurable_const)).bdd_mul (c := C) hGm
        (Filter.Eventually.of_forall fun v => hC _)).integrableOn
    · refine (Integrable.bdd_mul (c := C) ?_ hGm
        (Filter.Eventually.of_forall fun v => hC _)).integrableOn
      refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
      · have h1 := measurable_kth A (k + 1)
        have h2 := D.F_continuous.measurable
        exact (((h2.comp (measurable_const.min h1)).pow_const _).div
          ((h2.comp h1).pow_const _)).aestronglyMeasurable
      · have := hfrac (A.card - (k + 1)) (kth A (k + 1) v)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  induction k with
  | zero =>
    intro A s G hs hG hC hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i1, i2⟩ := hint 0 A s G hG hC
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hne' : (A.erase j).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hj]; omega)
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) = fun _ => t := by
      intro w hw
      funext l
      have : (l : ℕ) = 0 := by omega
      rw [this]
      exact kth_one_update hj hw
    have e1 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          {v | kth A (0 + 2) v < z}.indicator (fun _ => (1 : ℝ)) (Function.update w j t) =
        (Below (A.erase j) (Set.Iio z)).indicator (fun _ => G fun _ => t) w := fun w hw => by
      have h1 : Function.update w j t ∈ {v | kth A (0 + 2) v < z} ↔
          w ∈ Below (A.erase j) (Set.Iio z) := by
        rw [← winsAt_zero hne']
        simp only [WinsAt, Set.mem_ofPred_eq]
        rw [kth_update le_rfl hA hj hw]
        simp
      rw [hv w hw]
      by_cases h : w ∈ Below (A.erase j) (Set.Iio z)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.2 h), mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h1.1 h'), mul_zero]
    have hk1 : ∀ w ∈ Below (A.erase j) (Set.Iio t), kth A (0 + 1) (Function.update w j t) = t :=
      fun w hw => kth_one_update hj hw
    have e2 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          (D.F (min z (kth A (0 + 1) (Function.update w j t))) ^ (A.card - (0 + 1)) /
            D.F (kth A (0 + 1) (Function.update w j t)) ^ (A.card - (0 + 1))) =
        G (fun _ => t) * (D.F (min z t) ^ (A.card - (0 + 1)) / D.F t ^ (A.card - (0 + 1))) :=
      fun w hw => by simp only [hk1 w hw, hv w hw]
    have hinter : Below (A.erase j) (Set.Iio z) ∩ Below (A.erase j) (Set.Iio t) =
        Below (A.erase j) (Set.Iio (min z t)) := by
      ext w; simp only [Set.mem_inter_iff, mem_below, Set.mem_Iio, lt_min_iff]
      exact ⟨fun h l hl => ⟨h.1 l hl, h.2 l hl⟩, fun h => ⟨fun l hl => (h l hl).1,
        fun l hl => (h l hl).2⟩⟩
    simp only
    rw [setIntegral_congr_fun hmB e1, setIntegral_congr_fun hmB e2,
      integral_indicator (measurableSet_below _ measurableSet_Iio),
      Measure.restrict_restrict (measurableSet_below _ measurableSet_Iio), hinter,
      setIntegral_const, setIntegral_const, prob_below_Iio, prob_below_Iio,
      Finset.card_erase_of_mem hj, smul_eq_mul, smul_eq_mul]
    change _ = D.F t ^ (A.card - 1) *
      (G (fun _ => t) * (D.F (min z t) ^ (A.card - 1) / D.F t ^ (A.card - 1)))
    by_cases h0 : D.F t = 0
    · have h1 : D.F (min z t) = 0 := le_antisymm
        ((D.F_mono (min_le_right z t)).trans_eq h0) (D.F_nonneg _)
      rw [h0, h1, zero_pow (by omega)]; simp
    · have := pow_ne_zero (A.card - 1) h0
      field_simp
  | succ k ih =>
    intro A s G hs hG hC hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i1, i2⟩ := hint (k + 1) A s G hG hC
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hc := Finset.card_erase_of_mem hj
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (k + 1 + 1) => kth A (l + 1) (Function.update w j t)) =
          Fin.cons t fun l : Fin (k + 1) => kth (A.erase j) (l + 1) w := by
      intro w hw
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.val_zero, zero_add, Fin.cons_zero]
        exact kth_one_update hj hw
      · simp only [Fin.val_succ, Fin.cons_succ]
        exact kth_update (by omega) (by omega) hj hw
    have hcons : Measurable fun z : Fin (k + 1) → ℝ => (Fin.cons t z : Fin (k + 1 + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun l => ?_
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.cons_zero]; exact measurable_const
      · simp only [Fin.cons_succ]; exact measurable_pi_apply l
    obtain ⟨C, hC⟩ := hC
    have h := ih (A.erase j) (Set.Iio t) (fun z => G (Fin.cons t z)) (isLowerSet_Iio t)
      (hG.comp hcons) ⟨C, fun z => hC _⟩ (by omega)
    simp only
    rw [setIntegral_congr_fun hmB (g := fun w => G (Fin.cons t fun l : Fin (k + 1) =>
        kth (A.erase j) (l + 1) w) *
          {v | kth (A.erase j) (k + 2) v < z}.indicator (fun _ => 1) w) fun w hw => by
          simp only [hv w hw, Set.indicator, Set.mem_ofPred_eq]
          rw [show k + 1 + 2 = k + 2 + 1 by omega, kth_update (by omega) (by omega) hj hw],
      h]
    refine setIntegral_congr_fun hmB fun w hw => ?_
    simp only [hv w hw]
    rw [kth_update (by omega) (by omega) hj hw, hc,
      show A.card - 1 - (k + 1) = A.card - (k + 1 + 1) by omega]

end Krishna.SequentialSales
