/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.RingAuction
import KrishnaMechanismDesign.UniformValues

/-!
# The expected gains and losses from collusion

Krishna, *Auction Theory*, §11.1 (pp. 159-160). The values are independent, with a density
`f_i` on `[0, ω_i]` that may differ among the bidders; the reserve price is `r ≥ 0`.

* `ringGain`: the difference (11.1) of the expected payments `m_i(x_i)` without the ring and
  `m̂_i(x_i)` with the ring. `equation_11_1`: it is the expected fall in the price upon winning.
* `claim_11_j`: `m̂_i(x_i) < m_i(x_i)` for `x_i > r`. This needs another member with values above
  `r`.
* `claim_11_k`: the ring does not affect the outsiders.
* `spoils`: the total expected gains `t_I`; `claim_11_l`: they equal the seller's loss.
* `claim_11_m_*`: a larger ring gains more.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### Ties have probability zero -/

omit [DecidableEq ι] in
/-- Almost surely no other bidder has the value `z`. -/
theorem ae_ne_value (D : ι → ValueDist) (z : ℝ) :
    ∀ᵐ y ∂(Env.ofDists D).prior, ∀ j, y j ≠ z := by
  refine ae_all_iff.2 fun j => (Env.ofDists D).ae_prior (i := j) (p := fun t => t ≠ z) ?_
  have := (D j).noAtoms_law
  exact Measure.ae_ne (D j).law z

omit [DecidableEq ι] in
/-- Almost surely all values are positive and possible. -/
theorem ae_open_values (D : ι → ValueDist) :
    ∀ᵐ y ∂(Env.ofDists D).prior, ∀ j, y j ∈ openSupport (D j).ω :=
  ae_all_iff.2 fun j => (Env.ofDists D).ae_prior (i := j) (p := fun t => t ∈ openSupport (D j).ω)
    (D j).ae_mem_openSupport

omit [DecidableEq ι] in
/-- Almost surely no two values are equal. -/
theorem ae_no_ties (D : ι → ValueDist) :
    ∀ᵐ y ∂(Env.ofDists D).prior, ∀ i j, i ≠ j → y i ≠ y j := by
  classical
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have h2 : ∀ i, NullSingletonClass (D i).law := fun i => (D i).noAtoms_law
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun y hne => absurd h hne
  · exact (ae_ne_of_ne (fun i => (D i).law) h).mono fun y hy _ => hy

/-- A bidder with less than the reserve price, or with less than another bidder, does not get the
object and pays nothing, with or without the ring. -/
theorem collusive_of_beaten [Nontrivial ι] {x : ι → ℝ} {i : ι}
    (h : x i < r ∨ ∃ j, x i < x j) :
    (collusive C r).Q x i = 0 ∧ (collusive C r).M x i = 0 := by
  have key : ∀ k ∈ C, repChance C x k * winProb r (ringBids r C k x) i = 0 := fun k hk => by
    by_cases ht : k ∈ ringTop C x
    · obtain ⟨-, hkm⟩ := mem_ringTop.1 ht
      refine mul_eq_zero_of_right _ ?_
      by_cases hi : i ∈ C ∧ i ≠ k
      · exact winProb_of_lt_reserve (by rw [ringBids_of_ne hi.1 hi.2]; linarith)
      · have hxi : ringBids r C k x i = x i := by simp only [ringBids, hi, ↓reduceIte]
        rcases h with h | ⟨j, hj⟩
        · exact winProb_of_lt_reserve (by rwa [hxi])
        · by_cases hjC : j ∈ C
          · exact winProb_of_lt (j := k) (by
              rw [hxi, ringBids_self]; exact hj.trans_le (hkm j hjC))
          · exact winProb_of_lt (j := j) (by rwa [hxi, ringBids_of_notMem hjC])
    · rw [repChance_of_notMem ht, zero_mul]
  refine ⟨Finset.sum_eq_zero key, Finset.sum_eq_zero fun k hk => ?_⟩
  rw [secondPrice_payment, ← mul_assoc, key k hk, zero_mul]

/-- **p. 159** (Krishna): an outsider who has a higher value than all others gets the object and
pays `max {Y₁^{N∖j}, r}`, with and without the ring. -/
theorem collusive_outsider_wins [Nontrivial ι] (hC : C.Nonempty) {x : ι → ℝ} {j : ι} (hj : j ∉ C)
    (hr : r ≤ x j) (hx : ∀ i, i ≠ j → x i < x j) :
    (collusive C r).Q x j = 1 ∧
      (collusive C r).M x j = topOr r (Finset.univ.erase j) x := by
  have hw : ∀ k ∈ ringTop C x, winProb r (ringBids r C k x) j = 1 := fun k hk => by
    refine winProb_of_forall_lt (by rwa [ringBids_of_notMem hj]) fun i hi => ?_
    rw [ringBids_of_notMem hj]
    by_cases h : i ∈ C ∧ i ≠ k
    · rw [ringBids_of_ne h.1 h.2]; linarith
    · have : ringBids r C k x i = x i := by simp only [ringBids, h, ↓reduceIte]
      rw [this]; exact hx i hi
  refine ⟨sum_repChance_mul hC hw, sum_repChance_mul hC fun k hk => ?_⟩
  rw [secondPrice_payment, hw k hk, one_mul, max_highestRival_eq, claim_11_b_outsider hj hk]

/-- **p. 161** (Krishna): neglecting ties, the probability that bidder `i` gets the object is the
same with and without the ring. An outsider's payment is also the same. A member who wins pays
`P̂_I` instead of `P_i`. -/
theorem collusive_of_no_tie [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) {x : ι → ℝ} {i : ι}
    (hx : ∀ j, j ≠ i → x j ≠ x i) :
    (collusive C r).Q x i = (secondPriceDirect ι r).Q x i ∧
      (i ∉ C → (collusive C r).M x i = (secondPriceDirect ι r).M x i) ∧
      (i ∈ C → (collusive C r).M x i =
        if topOr r (Finset.univ.erase i) x ≤ x i then topOr r (Finset.univ \ C) x else 0) := by
  have h0 : secondPriceDirect ι r = collusive {i} r := (collusive_singleton i r).symm
  by_cases h : x i < r ∨ ∃ j, x i < x j
  · have h1 := collusive_of_beaten (C := C) h
    have h2 := collusive_of_beaten (C := {i}) h
    rw [h0, h1.1, h1.2, h2.1, h2.2]
    refine ⟨rfl, fun _ => rfl, fun _ => ?_⟩
    have h3 : ¬ topOr r (Finset.univ.erase i) x ≤ x i := by
      rw [topOr_le_iff]
      rintro ⟨h3, h4⟩
      rcases h with h | ⟨j, hj⟩
      · exact absurd h3 (not_le.2 h)
      · exact absurd (h4 j (Finset.mem_erase.2 ⟨fun e => by simp [e] at hj, Finset.mem_univ j⟩))
          (not_le.2 hj)
    simp only [h3, ↓reduceIte]
  · push Not at h
    have hlt : ∀ j, j ≠ i → x j < x i := fun j hj => lt_of_le_of_ne (h.2 j) (hx j hj)
    have h3 : topOr r (Finset.univ.erase i) x ≤ x i :=
      topOr_le_iff.2 ⟨h.1, fun j _ => h.2 j⟩
    have hw : winProb r x i = 1 := winProb_of_forall_lt h.1 hlt
    have hQ : (secondPriceDirect ι r).Q x i = 1 := hw
    have hM : (secondPriceDirect ι r).M x i = topOr r (Finset.univ.erase i) x := by
      rw [secondPriceDirect_M, hw, one_mul, max_highestRival_eq]
    simp only [h3, ↓reduceIte, hQ, hM]
    by_cases hi : i ∈ C
    · refine ⟨?_, fun h' => absurd hi h', fun _ => ?_⟩
      all_goals
        have hrep : repChance C x i = 1 := repChance_of_forall_lt hi fun j _ hne => hlt j hne
        have h0 : ∀ k ∈ C, k ≠ i → repChance C x k = 0 := fun k hk hne =>
          repChance_of_notMem fun h => absurd ((mem_ringTop.1 h).2 i hi) (not_le.2 (hlt k hne))
        have hw' : winProb r (ringBids r C i x) i = 1 := by
          refine winProb_of_forall_lt (by rw [ringBids_self]; exact h.1) fun j hj => ?_
          rw [ringBids_self]
          by_cases hjC : j ∈ C
          · rw [ringBids_of_ne hjC hj]; linarith [h.1]
          · rw [ringBids_of_notMem hjC]; exact hlt j hj
      · change ∑ k ∈ C, _ = _
        rw [Finset.sum_eq_single_of_mem i hi fun k hk hne => by rw [h0 k hk hne, zero_mul], hrep,
          hw', one_mul]
      · change ∑ k ∈ C, _ = _
        rw [Finset.sum_eq_single_of_mem i hi fun k hk hne => by rw [h0 k hk hne, zero_mul], hrep,
          secondPrice_payment, hw', max_highestRival_eq, claim_11_b_member hi, one_mul, one_mul]
    · have h4 := collusive_outsider_wins hC hi h.1 hlt
      exact ⟨h4.1, fun _ => h4.2, fun h' => absurd h' hi⟩

/-! ### Measurability and expectations -/

omit [Fintype ι] in
theorem measurable_repChance (C : Finset ι) (k : ι) :
    Measurable fun x : ι → ℝ => repChance C x k := by
  have hs : ∀ j : ι, MeasurableSet {x : ι → ℝ | j ∈ ringTop C x} := fun j => by
    have : {x : ι → ℝ | j ∈ ringTop C x} =
        {x | j ∈ C} ∩ ⋂ i ∈ C, {x : ι → ℝ | x i ≤ x j} := by
      ext x; simp [mem_ringTop]
    rw [this]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun i _ =>
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  have hc : Measurable fun x : ι → ℝ => ((ringTop C x).card : ℝ) := by
    have : (fun x : ι → ℝ => ((ringTop C x).card : ℝ)) =
        fun x => ∑ j ∈ C, if j ∈ ringTop C x then (1 : ℝ) else 0 := by
      funext x
      have : C ∩ ringTop C x = ringTop C x := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
      rw [Finset.sum_ite_mem, this]
      simp
    rw [this]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (hs j) measurable_const measurable_const
  exact Measurable.ite (hs k) hc.inv measurable_const

omit [Fintype ι] in
theorem measurable_ringBids (r : ℝ) (C : Finset ι) (k : ι) :
    Measurable fun x : ι → ℝ => ringBids r C k x := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j ∈ C ∧ j ≠ k
  · have : (fun x : ι → ℝ => ringBids r C k x j) = fun _ => r - 1 :=
      funext fun x => ringBids_of_ne h.1 h.2 x
    rw [this]; exact measurable_const
  · simp only [ringBids, h, ↓reduceIte]; exact measurable_pi_apply j

theorem measurable_collusive (C : Finset ι) (r : ℝ) (i : ι) :
    (Measurable fun x => (collusive C r).Q x i) ∧ Measurable fun x => (collusive C r).M x i :=
  ⟨Finset.measurable_sum _ fun k _ => (measurable_repChance C k).mul
      ((measurable_winProb r i).comp (measurable_ringBids r C k)),
    Finset.measurable_sum _ fun k _ => (measurable_repChance C k).mul
      (((secondPrice_isMeasurable r).payment i).comp (measurable_ringBids r C k))⟩

/-- Probabilities and payments with a ring: nobody pays more than his value. -/
theorem collusive_bounds (hC : C.Nonempty) (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    0 ≤ (collusive C r).Q x i ∧ (collusive C r).Q x i ≤ 1 ∧ 0 ≤ (collusive C r).M x i ∧
      (collusive C r).M x i ≤ (collusive C r).Q x i * x i := by
  have h1 : ∀ k, 0 ≤ (secondPrice ι r).payment (ringBids r C k x) i ∧
      (secondPrice ι r).payment (ringBids r C k x) i ≤
        winProb r (ringBids r C k x) i * x i := fun k => by
    have h := secondPriceDirect_M_mem hr (ringBids r C k x) i
    refine ⟨h.1, h.2.trans ?_⟩
    by_cases hi : i ∈ C ∧ i ≠ k
    · rw [winProb_of_lt_reserve (by rw [ringBids_of_ne hi.1 hi.2]; linarith), zero_mul, zero_mul]
    · have : ringBids r C k x i = x i := by simp only [ringBids, hi, ↓reduceIte]
      rw [this]
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (repChance_nonneg _ _ _) (winProb_nonneg _ _ _),
    ?_, Finset.sum_nonneg fun k _ => mul_nonneg (repChance_nonneg _ _ _) (h1 k).1, ?_⟩
  · rw [← sum_repChance hC x]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_of_le_one_right (repChance_nonneg _ _ _) (winProb_le_one _ _ _)
  · change _ ≤ (∑ k ∈ C, _) * _
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 k).2 (repChance_nonneg _ _ _)

theorem abs_collusive_M_le (hC : C.Nonempty) (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    |(collusive C r).M x i| ≤ |x i| := by
  obtain ⟨h1, h2, h3, h4⟩ := collusive_bounds hC hr x i
  rw [abs_of_nonneg h3]
  refine h4.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_left (abs_nonneg _) h2

theorem collusive_isRegular (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist) :
    (collusive C r).IsRegular (Env.ofDists D) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine ⟨fun i z _ => Integrable.of_bound (C := 1)
      ((measurable_collusive C r i).1.comp measurable_update_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_), fun i z _ => Integrable.of_bound (C := |z|)
      ((measurable_collusive C r i).2.comp measurable_update_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)⟩
  · have h := collusive_bounds hC hr (Function.update y i z) i
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.1
  · have h := abs_collusive_M_le hC hr (Function.update y i z) i
    rwa [Function.update_self] at h

theorem collusive_M_integrable (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable (fun x => (collusive C r).M x i) (Env.ofDists D).prior :=
  Integrable.mono' (Env.integrable_eval (E := Env.ofDists D) hD i).abs
    (measurable_collusive C r i).2.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => abs_collusive_M_le hC hr x i)

/-- **p. 161** (Krishna): the expected probability of winning is the same with and without the
ring. -/
theorem q_collusive [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (D : ι → ValueDist) (i : ι) (z : ℝ) :
    (collusive C r).q (Env.ofDists D) i z =
      (secondPriceDirect ι r).q (Env.ofDists D) i z := by
  refine integral_congr_ae ((ae_ne_value D z).mono fun y hy => ?_)
  exact (collusive_of_no_tie hC r fun j hj => by
    rw [Function.update_self, Function.update_of_ne hj]; exact hy j).1

/-! ### The gains of a ring member -/

/-- **(11.1)** (Krishna, p. 159): `t_i(x_i) = m_i(x_i) - m̂_i(x_i)`, the fall in the expected
payment to the seller of bidder `i` with value `x_i` when the ring `C` operates. -/
noncomputable def ringGain (D : ι → ValueDist) (C : Finset ι) (r : ℝ) (i : ι) (x : ℝ) : ℝ :=
  (secondPriceDirect ι r).m (Env.ofDists D) i x - (collusive C r).m (Env.ofDists D) i x

/-- The expected payment of a ring member with value `z`: he pays `P̂_I` if `z ≥ P_i`. -/
theorem m_collusive_member [Nontrivial ι] {i : ι} (hi : i ∈ C) (r : ℝ) (D : ι → ValueDist)
    (z : ℝ) : (collusive C r).m (Env.ofDists D) i z =
      ∫ y, (if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C) y else 0)
        ∂(Env.ofDists D).prior := by
  refine integral_congr_ae ((ae_ne_value D z).mono fun y hy => ?_)
  have h := (collusive_of_no_tie (C := C) (i := i) ⟨i, hi⟩ r (x := Function.update y i z)
    fun j hj => by rw [Function.update_self, Function.update_of_ne hj]; exact hy j).2.2 hi
  rwa [Function.update_self, topOr_update_of_notMem (by simp),
    topOr_update_of_notMem fun h => (Finset.mem_sdiff.1 h).2 hi] at h

/-- The integrand of `m_collusive_member` is integrable. -/
theorem integrable_memberPayment {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    Integrable (fun y : ι → ℝ => if topOr r (Finset.univ.erase i) y ≤ z then
      topOr r (Finset.univ \ C) y else 0) (Env.ofDists D).prior := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  refine Integrable.of_bound (C := |z|) (Measurable.ite (measurableSet_le
    (measurable_topOr _ _) measurable_const) (measurable_topOr _ _)
    measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  split_ifs with h
  · have h1 : topOr r (Finset.univ \ C) y ≤ topOr r (Finset.univ.erase i) y :=
      topOr_mono (fun j hj => Finset.mem_erase.2
        ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩) y
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.trans (le_topOr _ _ _))]
    exact (h1.trans h).trans (le_abs_self z)
  · simp

/-- **(11.1)** (Krishna, p. 159): the gain `t_i(z)` is the expected fall `P_i - P̂_I` in the price
in the event `P_i ≤ z` that the member gets the object. -/
theorem equation_11_1 [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist)
    (z : ℝ) : ringGain D C r i z =
      ∫ y, (if topOr r (Finset.univ.erase i) y ≤ z then
        topOr r (Finset.univ.erase i) y - topOr r (Finset.univ \ C) y else 0)
          ∂(Env.ofDists D).prior := by
  have h0 : Finset.univ \ {i} = Finset.univ.erase i := by ext j; simp
  rw [ringGain, ← collusive_singleton i r, m_collusive_member (Finset.mem_singleton_self i),
    m_collusive_member hi, ← integral_sub (integrable_memberPayment (by simp) hr D z)
    (integrable_memberPayment hi hr D z), h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (if _ then _ else _) - (if _ then _ else _) = if _ then _ else _
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- An event that puts every value in a set of positive probability has positive probability. -/
theorem prior_box_ne_zero (D : ι → ValueDist) {s : ι → Set ℝ} (h : ∀ k, (D k).law (s k) ≠ 0) :
    (Env.ofDists D).prior (Set.univ.pi s) ≠ 0 := by
  have h1 : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  change Measure.pi (fun i => (D i).law) (Set.univ.pi s) ≠ 0
  rw [Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.2 fun k _ => h k

omit [Fintype ι] [DecidableEq ι] in
theorem law_Iio_ne_zero (D : ValueDist) {m : ℝ} (hm : 0 < m) : D.law (Set.Iio m) ≠ 0 := by
  have := D.isProbabilityMeasure_law
  intro h
  have h1 := D.law_real_Iio m
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  exact (D.F_pos hm).ne h1

omit [Fintype ι] [DecidableEq ι] in
theorem law_Ioc_ne_zero (D : ValueDist) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : (b : EReal) < D.ω) : D.law (Set.Ioc a b) ≠ 0 := by
  intro h
  have h1 := D.law_real_Ioc hab.le
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  have := D.F_strictMonoOn_of_lt ha (mem_openSupport.2 ⟨ha.trans_lt hab, hb⟩) hab
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Strict monotonicity of the integral. -/
theorem integral_lt_of_measure_ne_zero {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    (h : μ {x | f x < g x} ≠ 0) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun he => h ?_
  have h1 := (integral_eq_iff_of_ae_le hf hg hle).1 he
  exact measure_mono_null (fun x hx => ne_of_lt hx) h1

/-- **p. 160** (Krishna): a larger ring lowers the expected payment of each member of the original
ring, and strictly so for a value above the reserve price if a bidder whose value can exceed `r`
joins. -/
theorem claim_11_m_member [Nontrivial ι] {C' : Finset ι} (h : C ⊆ C') {i : ι} (hi : i ∈ C)
    (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    (collusive C' r).m (Env.ofDists D) i z ≤ (collusive C r).m (Env.ofDists D) i z ∧
      ((∃ j ∈ C' \ C, (r : EReal) < (D j).ω) → r < z →
        (collusive C' r).m (Env.ofDists D) i z < (collusive C r).m (Env.ofDists D) i z) := by
  have hle : ∀ y : ι → ℝ, (if topOr r (Finset.univ.erase i) y ≤ z then
        topOr r (Finset.univ \ C') y else 0) ≤
      if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C) y else 0 :=
    fun y => by
      split_ifs
      · exact claim_11_f_price h r y
      · exact le_rfl
  have hI := integrable_memberPayment hi hr D z
  have hI' := integrable_memberPayment (h hi) hr D z
  rw [m_collusive_member hi, m_collusive_member (h hi)]
  refine ⟨integral_mono hI' hI hle, ?_⟩
  rintro ⟨j, hj, hjω⟩ hz
  obtain ⟨hj', hjC⟩ := Finset.mem_sdiff.1 hj
  have hji : j ≠ i := fun e => hjC (e ▸ hi)
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, r < c ∧ (c : EReal) < (D j).ω := exists_real_between hjω
  -- the event that `j` is second, above everybody else and above `r`
  obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hz hc1)
  obtain ⟨w, hw1, hw2⟩ := exists_between hm2
  have hm0 : 0 < m := hr.trans_lt hm1
  let s : ι → Set ℝ := fun k => if k = i then Set.univ else if k = j then Set.Ioc m w else Set.Iio m
  have hs : (Env.ofDists D).prior (Set.univ.pi s) ≠ 0 := prior_box_ne_zero D fun k => by
    have := (D i).isProbabilityMeasure_law
    by_cases hk : k = i
    · simp only [s, hk, ↓reduceIte, measure_univ]
      exact one_ne_zero
    · by_cases hkj : k = j
      · subst hkj
        simp only [s, hk, ↓reduceIte]
        exact law_Ioc_ne_zero _ hm0.le hw1
          (lt_trans (EReal.coe_lt_coe_iff.2 (hw2.trans_le (min_le_right _ _))) hc2)
      · simp only [s, hk, hkj, ↓reduceIte]
        exact law_Iio_ne_zero _ hm0
  refine integral_lt_of_measure_ne_zero hI' hI
    (Filter.Eventually.of_forall hle) fun h0 => hs (measure_mono_null (fun y hy => ?_) h0)
  have hyj : y j ∈ Set.Ioc m w := by
    have := hy j (Set.mem_univ j); simpa [s, hji] using this
  have hyk : ∀ k, k ≠ i → k ≠ j → y k < m := fun k h1 h2 => by
    have := hy k (Set.mem_univ k); simpa [s, h1, h2] using this
  have hwz : w ≤ z := (hw2.trans_le (min_le_left _ _)).le
  have h1 : topOr r (Finset.univ.erase i) y ≤ z := topOr_le_iff.2 ⟨hz.le, fun k hk => by
    by_cases e : k = j
    · rw [e]; exact hyj.2.trans hwz
    · exact ((hyk k (Finset.ne_of_mem_erase hk) e).le.trans hw1.le).trans hwz⟩
  change (if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C') y else 0) <
    if topOr r (Finset.univ.erase i) y ≤ z then topOr r (Finset.univ \ C) y else 0
  simp only [h1, ↓reduceIte]
  refine lt_of_le_of_lt (topOr_le_iff.2 ⟨hm1.le, fun k hk => ?_⟩)
    (hyj.1.trans_le (le_topOr_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjC⟩)))
  have hk' := (Finset.mem_sdiff.1 hk).2
  exact (hyk k (fun e => hk' (e ▸ h hi)) fun e => hk' (e ▸ hj')).le

/-- **p. 159** (Krishna): for all ring members `m̂_i(x_i) ≤ m_i(x_i)`, and `m̂_i(x_i) < m_i(x_i)`
for all `x_i > r`. The strict inequality needs a second member, whose value exceeds `r` with
positive probability; with a common interval of values this is the case for every `r < ω`. -/
theorem claim_11_j [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    (collusive C r).m (Env.ofDists D) i z ≤ (secondPriceDirect ι r).m (Env.ofDists D) i z ∧
      ((∃ j ∈ C, j ≠ i ∧ (r : EReal) < (D j).ω) → r < z →
        (collusive C r).m (Env.ofDists D) i z < (secondPriceDirect ι r).m (Env.ofDists D) i z) := by
  have h := claim_11_m_member (C := {i}) (C' := C) (Finset.singleton_subset_iff.2 hi)
    (Finset.mem_singleton_self i) hr D z
  rw [collusive_singleton] at h
  refine ⟨h.1, fun ⟨j, hj, hne, hω⟩ => h.2 ⟨j, Finset.mem_sdiff.2 ⟨hj, by simpa using hne⟩, hω⟩⟩

/-- The gain (11.1) is nonnegative; it is zero for `x_i ≤ r` and positive for `x_i > r`. In
particular it depends on the value. -/
theorem ringGain_sign [Nontrivial ι] {i : ι} (hi : i ∈ C) (hr : 0 ≤ r) (D : ι → ValueDist)
    (z : ℝ) : 0 ≤ ringGain D C r i z ∧ (z ≤ r → ringGain D C r i z = 0) ∧
      ((∃ j ∈ C, j ≠ i ∧ (r : EReal) < (D j).ω) → r < z → 0 < ringGain D C r i z) := by
  have h := claim_11_j hi hr D z
  refine ⟨sub_nonneg.2 h.1, fun hz => ?_, fun h1 h2 => sub_pos.2 (h.2 h1 h2)⟩
  rw [equation_11_1 hi hr]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  change (if _ then _ else _) = (0 : ℝ)
  split_ifs with h1
  · have h2 := le_topOr r (Finset.univ \ C) y
    have h3 : topOr r (Finset.univ \ C) y ≤ topOr r (Finset.univ.erase i) y :=
      topOr_mono (fun j hj => Finset.mem_erase.2
        ⟨fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hi), Finset.mem_univ j⟩) y
    linarith
  · rfl

/-! ### The outsiders -/

/-- **p. 159** (Krishna): for a bidder `j` outside the ring and for every value, neither the
probability of winning nor the expected payment is affected, `m̂_j(x_j) = m_j(x_j)`, and so his
expected profit from any report is unaffected too. -/
theorem claim_11_k [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (D : ι → ValueDist) {j : ι}
    (hj : j ∉ C) (z : ℝ) :
    (collusive C r).q (Env.ofDists D) j z = (secondPriceDirect ι r).q (Env.ofDists D) j z ∧
      (collusive C r).m (Env.ofDists D) j z = (secondPriceDirect ι r).m (Env.ofDists D) j z ∧
      ∀ x, (collusive C r).interimPayoff (Env.ofDists D) j x z =
        (secondPriceDirect ι r).interimPayoff (Env.ofDists D) j x z := by
  have key := (ae_ne_value D z).mono fun y hy => collusive_of_no_tie (C := C) (i := j) hC r
    (x := Function.update y j z) fun i hi => by
      rw [Function.update_self, Function.update_of_ne hi]; exact hy i
  refine ⟨q_collusive hC r D j z, integral_congr_ae (key.mono fun y hy => hy.2.1 hj),
    fun x => integral_congr_ae (key.mono fun y hy => ?_)⟩
  change _ * x - _ = _ * x - _
  rw [hy.1, hy.2.1 hj]

/-! ### The spoils of collusion and the seller's loss -/

/-- **p. 159** (Krishna): the total ex ante expected profits of the ring,
`t_I = ∑_{i ∈ I} E[t_i(X_i)]`. -/
noncomputable def spoils (D : ι → ValueDist) (C : Finset ι) (r : ℝ) : ℝ :=
  ∑ i ∈ C, ∫ x, ringGain D C r i x ∂(D i).law

theorem integrable_m_collusive (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable ((collusive C r).m (Env.ofDists D) i) (D i).law :=
  ((Env.ofDists D).integral_update i (collusive_M_integrable hC hr hD i)).1

theorem integrable_ringGain (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (i : ι) :
    Integrable (ringGain D C r i) (D i).law := by
  have h := integrable_m_collusive (C := {i}) (by simp) hr hD i
  rw [collusive_singleton] at h
  exact h.sub (integrable_m_collusive hC hr hD i)

/-- **p. 159** (Krishna): the expected gains accruing to the ring as a whole are equal to the
expected loss of the seller. -/
theorem claim_11_l [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    spoils D C r = (secondPriceDirect ι r).revenue (Env.ofDists D) -
      (collusive C r).revenue (Env.ofDists D) := by
  have h1 : spoils D C r = ∑ i, ∫ x, ringGain D C r i x ∂(D i).law := by
    refine Finset.sum_subset (Finset.subset_univ C) fun i _ hi => ?_
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    change _ - _ = (0 : ℝ)
    rw [(claim_11_k hC r D hi x).2.1, sub_self]
  rw [h1, DirectMechanism.revenue, DirectMechanism.revenue, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := integrable_m_collusive (C := {i}) (by simp) hr hD i
  rw [collusive_singleton] at h
  exact integral_sub h (integrable_m_collusive hC hr hD i)

/-- **p. 160** (Krishna): the bidder `j` who joins the ring also pays less in expectation than
otherwise, and strictly less if his value is above `r` and some old member's value can exceed
`r`. -/
theorem claim_11_m_joiner [Nontrivial ι] (hC : C.Nonempty) {j : ι} (hj : j ∉ C)
    (hr : 0 ≤ r) (D : ι → ValueDist) (z : ℝ) :
    (collusive (insert j C) r).m (Env.ofDists D) j z ≤ (collusive C r).m (Env.ofDists D) j z ∧
      ((∃ i ∈ C, (r : EReal) < (D i).ω) → r < z →
        (collusive (insert j C) r).m (Env.ofDists D) j z <
          (collusive C r).m (Env.ofDists D) j z) := by
  rw [(claim_11_k hC r D hj z).2.1]
  have h := claim_11_j (Finset.mem_insert_self j C) hr D z
  exact ⟨h.1, fun ⟨i, hi, hω⟩ => h.2 ⟨i, Finset.mem_insert_of_mem hi, fun e => hj (e ▸ hi), hω⟩⟩

/-- **p. 160** (Krishna): the expected profits of the ring increase with its membership, solely at
the expense of the seller, whose expected revenue falls by the same amount. The increase is strict
if the reserve price is below the highest possible value of some old and of some new member. -/
theorem claim_11_m_spoils [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C')
    (hr : 0 ≤ r) {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    spoils D C r ≤ spoils D C' r ∧
      spoils D C' r - spoils D C r = (collusive C r).revenue (Env.ofDists D) -
        (collusive C' r).revenue (Env.ofDists D) ∧
      ((∃ i ∈ C, (r : EReal) < (D i).ω) → (∃ j ∈ C' \ C, (r : EReal) < (D j).ω) →
        spoils D C r < spoils D C' r) := by
  have hC' := hC.mono h
  have hle : ∀ i ∈ C, ∀ x, ringGain D C r i x ≤ ringGain D C' r i x := fun i hi x =>
    sub_le_sub_left (claim_11_m_member h hi hr D x).1 _
  have h0 : ∀ i ∈ C, ∫ x, ringGain D C r i x ∂(D i).law ≤ ∫ x, ringGain D C' r i x ∂(D i).law :=
    fun i hi => integral_mono (integrable_ringGain hC hr hD i) (integrable_ringGain hC' hr hD i)
      (hle i hi)
  have h1 : ∑ i ∈ C, ∫ x, ringGain D C' r i x ∂(D i).law ≤ spoils D C' r :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _ =>
      integral_nonneg fun x => (ringGain_sign hi hr D x).1
  refine ⟨(Finset.sum_le_sum h0).trans h1, ?_, ?_⟩
  · rw [claim_11_l hC hr hD, claim_11_l hC' hr hD]; ring
  · rintro ⟨i, hi, hiω⟩ hj
    refine lt_of_lt_of_le (Finset.sum_lt_sum h0 ⟨i, hi, ?_⟩) h1
    refine integral_lt_of_measure_ne_zero
      (integrable_ringGain hC hr hD i) (integrable_ringGain hC' hr hD i)
      (Filter.Eventually.of_forall (hle i hi)) fun h2 => ?_
    obtain ⟨c, hc1, hc2⟩ := exists_real_between hiω
    refine law_Ioc_ne_zero (D i) hr hc1 hc2 (measure_mono_null (fun x hx => ?_) h2)
    exact sub_lt_sub_left ((claim_11_m_member h hi hr D x).2 hj hx.1) _

/-- **p. 160** (Krishna): the most effective ring is the one that includes all bidders. -/
theorem claim_11_m_all [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    spoils D C r ≤ spoils D Finset.univ r :=
  (claim_11_m_spoils hC (Finset.subset_univ C) hr hD).1

end Krishna.BiddingRings
