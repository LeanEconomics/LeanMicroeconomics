/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.BidFormulas

/-!
# Two units: the payoffs and the first-order conditions

Krishna, *Auction Theory*, §15.1.1 (pp. 214-217). Two objects are sold by sequential first-price
auctions. The others follow arbitrary increasing bid functions `b 0` in the first and `b 1` in the
second auction (`cappedStrategy b`), and the payoffs are computed in the game itself.

* `claim_15_last_payoff`: the payoff `F(z)^{N-2}/F(y₁)^{N-2} (x - β₂(z))` of the second auction;
  `claim_15_overbid`: bids above `β₂(y₁)` are never better.
* `claim_15_deviation_high`, `claim_15_deviation_low`: the payoff of bidding `β₁(z)` in the first
  auction and following `β₂` in the second one, for `z ≥ x` and for `z < x`.
* `claim_15_focs`: the two first-order conditions.
* `claim_15_second_necessary`, `claim_15_first_necessary`: differentiable increasing equilibrium
  bids satisfy (15.1) and (15.4), so they are the bids of Proposition 15.1.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist} {b : ℕ → ℝ → ℝ}

/-! ### The last auction -/

/-- The last auction after the record `r`: against rivals whose values are below everything that has
been revealed, the bid `b(u)` wins if all their values are below `u`. -/
theorem last_auction {ω : EReal} (hb : ∀ k, StrictMonoOn (b k) (closedSupport ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {a : List ℝ → ℝ} {u : ℝ} (hu : u ∈ closedSupport ω)
    (ha : a (announced r) = b r.length u) (x : ℝ) {w : ι → ℝ}
    (hw : w ∈ Below ((active r).erase i) (lowerBounds (revealed b ω (announced r))))
    (hwω : ∀ l, w l ∈ closedSupport ω) (hwu : ∀ l, w l ≠ u) :
    expect (firstRule ι) (plansAt (cappedStrategy b ω) i a w) (profit i x) 1 r =
      (Below ((active r).erase i) (Set.Iio u)).indicator (fun _ => x - b r.length u) w := by
  have hbid : ∀ l ∈ (active r).erase i, plansAt (cappedStrategy b ω) i a w l (announced r) =
      b r.length (w l) := fun l hl => by
    rw [plansAt_of_ne _ _ _ (Finset.mem_erase.1 hl).1, cappedStrategy_eq (hw l hl),
      length_announced]
  by_cases h : w ∈ Below ((active r).erase i) (Set.Iio u)
  · rw [Set.indicator_of_mem h, expect_succ_of_lt hi fun j hj hji => ?_]
    · rw [expect_profit_win x hi (Finset.card_pos.2 ⟨i, hi⟩), firstRule, plansAt_self, ha]
    · have hj' := Finset.mem_erase.2 ⟨hji, hj⟩
      rw [hbid j hj', plansAt_self, ha]
      exact hb _ (hwω j) hu (h j hj')
  · rw [Set.indicator_of_notMem h, expect_succ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l hl => ?_)
    have hli : l ≠ i := by
      rintro rfl
      refine h fun j hj => ?_
      have h1 := (mem_topBidders.1 hl).2 j (Finset.mem_of_mem_erase hj)
      rw [hbid j hj, plansAt_self, ha] at h1
      exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (hb _ hu (hwω j) h') h1.not_gt) (hwu j)
    rw [expect_zero, profit_append, profit_of_mem_active hi]
    simp [hli]

omit [DecidableEq ι] in
theorem ae_ne (D : ValueDist) (u : ℝ) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ l, v l ≠ u := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  exact ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : ι => D.law)
    l).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) u))

theorem setIntegral_last_auction (hb : ∀ k, StrictMonoOn (b k) (closedSupport D.ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {a : List ℝ → ℝ} {u : ℝ} (hu : u ∈ closedSupport D.ω)
    (ha : a (announced r) = b r.length u) (x : ℝ) {s : Set ℝ} (hsm : MeasurableSet s)
    (hs : s ⊆ lowerBounds (revealed b D.ω (announced r))) (hus : Set.Iio u ⊆ s) :
    ∫ w in Below ((active r).erase i) s, expect (firstRule ι)
      (plansAt (cappedStrategy b D.ω) i a w) (profit i x) 1 r ∂(Measure.pi fun _ => D.law) =
      D.F u ^ ((active r).erase i).card * (x - b r.length u) := by
  have hm := measurableSet_below ((active r).erase i) hsm
  have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below ((active r).erase i) s →
      expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i a w) (profit i x) 1 r =
        (Below ((active r).erase i) (Set.Iio u)).indicator (fun _ => x - b r.length u) w := by
    filter_upwards [ae_ne (ι := ι) D u, ae_mem_support (ι := ι) D] with w h1 h2 hw
    exact last_auction hb hi hu ha x (fun l hl => hs (hw l hl))
      (fun l => openSupport_subset_closedSupport _ (h2 l)) h1
  have hsub : Below ((active r).erase i) (Set.Iio u) ⊆ Below ((active r).erase i) s :=
    fun v hv l hl => hus (hv l hl)
  rw [setIntegral_congr_ae hm hae, integral_indicator (measurableSet_below _ measurableSet_Iio),
    Measure.restrict_restrict (measurableSet_below _ measurableSet_Iio),
    Set.inter_eq_left.2 hsub, setIntegral_const, prob_below_Iio,
    smul_eq_mul]

/-- **The payoff in the last auction** (Krishna, p. 214): if the values of the `n` active rivals are
independent draws below `y`, the bid `b(z)` with `z ≤ y` gives a bidder with value `x` the expected
payoff `F(z)^n / F(y)^n (x - b(z))`. For two objects `n = N - 2` and `y = y₁`. -/
theorem claim_15_last_payoff (hb : ∀ k, StrictMonoOn (b k) (closedSupport D.ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {y : ℝ}
    (hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced r))) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) (hzy : z ≤ y) (x : ℝ) :
    continuationPayoff (firstRule ι) (cappedStrategy b D.ω) (belief D r i (Set.Iio y)) 1 r i x
      (fun _ => b r.length z) =
      D.F z ^ ((active r).erase i).card / D.F y ^ ((active r).erase i).card *
        (x - b r.length z) := by
  have := D.isProbabilityMeasure_law
  rw [continuationPayoff, integral_belief, setIntegral_last_auction hb hi hz rfl x
    measurableSet_Iio hs (Set.Iio_subset_Iio hzy), ENNReal.toReal_inv, ← measureReal_def,
    prob_below_Iio, div_eq_inv_mul, mul_assoc]

/-- **p. 214** (Krishna): "it makes no sense to bid more than `β₂(y₁)`": a higher bid wins for sure,
as the bid `b(y)` does, and costs more. -/
theorem claim_15_overbid (hb : ∀ k, StrictMonoOn (b k) (closedSupport D.ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {y : ℝ} (hy : y ∈ closedSupport D.ω) (hy0 : 0 < y)
    (hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced r))) {c : ℝ}
    (hc : b r.length y < c) (x : ℝ) :
    continuationPayoff (firstRule ι) (cappedStrategy b D.ω) (belief D r i (Set.Iio y)) 1 r i x
      (fun _ => c) = x - c ∧
    x - c < continuationPayoff (firstRule ι) (cappedStrategy b D.ω) (belief D r i (Set.Iio y)) 1 r i
      x (fun _ => b r.length y) := by
  have := D.isProbabilityMeasure_law
  have hF := pow_ne_zero ((active r).erase i).card (D.F_pos hy0).ne'
  have hm := measurableSet_below (ι := ι) ((active r).erase i) (measurableSet_Iio (a := y))
  constructor
  · have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law),
        w ∈ Below ((active r).erase i) (Set.Iio y) → expect (firstRule ι)
          (plansAt (cappedStrategy b D.ω) i (fun _ => c) w) (profit i x) 1 r = x - c := by
      filter_upwards [ae_mem_support (ι := ι) D] with w h2 hw
      rw [expect_succ_of_lt hi fun j hj hji => ?_]
      · rw [expect_profit_win x hi (Finset.card_pos.2 ⟨i, hi⟩), firstRule, plansAt_self]
      · have hj' := Finset.mem_erase.2 ⟨hji, hj⟩
        rw [plansAt_of_ne _ _ _ hji, cappedStrategy_eq (hs (hw j hj')), length_announced,
          plansAt_self]
        exact (hb _ (openSupport_subset_closedSupport _ (h2 j)) hy (hw j hj')).trans hc
    rw [continuationPayoff, integral_belief, setIntegral_congr_ae hm hae, setIntegral_const,
      ENNReal.toReal_inv, ← measureReal_def, prob_below_Iio, smul_eq_mul, inv_mul_cancel_left₀ hF]
  · rw [claim_15_last_payoff hb hi hs hy le_rfl x, div_self hF, one_mul]
    linarith

/-! ### The first auction -/

/-- The plan of a bidder with value `x` who bids as if his value were `z` in the first auction, and
follows the common strategy afterwards. -/
noncomputable def pretendFirst (b : ℕ → ℝ → ℝ) (ω : EReal) (z x : ℝ) : List ℝ → ℝ :=
  fun h => if h = [] then b 0 z else cappedStrategy b ω x h

theorem pretendFirst_self (b : ℕ → ℝ → ℝ) (ω : EReal) (x : ℝ) :
    pretendFirst b ω x x = cappedStrategy b ω x := by
  funext h
  by_cases hh : h = []
  · subst hh
    simp only [pretendFirst, ↓reduceIte]
    exact (cappedStrategy_eq (β := b) (ω := ω) (x := x) (h := []) (by simp [revealed])).symm
  · simp [pretendFirst, hh]

theorem isMeasurablePlan_pretendFirst (hb : ∀ k, IsBidFunction D.ω (b k)) (z x : ℝ) :
    IsMeasurablePlan (pretendFirst b D.ω z x) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [List.ofFn_zero]
    exact measurable_const
  · have h : (fun p : Fin k → ℝ => pretendFirst b D.ω z x (List.ofFn p)) =
        fun p => cappedStrategy b D.ω x (List.ofFn p) := by
      funext p
      have : List.ofFn p ≠ [] := by simp [hk.ne']
      simp [pretendFirst, this]
    rw [h]
    exact (isMeasurableStrategy_capped (fun k => (hb k).strict)
      fun k => (hb k).cont.measurable).plan x k

theorem pretendFirst_mem (hb : ∀ k, IsBidFunction D.ω (b k)) {z x : ℝ}
    (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) {h : List ℝ} (hh : h.length ≤ 1) :
    pretendFirst b D.ω z x h ∈ Set.Icc 0 (b 0 z + b 1 x) := by
  have h1 := (hb 0).nonneg hz.1
  have h2 := (hb 1).nonneg hx.1
  by_cases h0 : h = []
  · simp only [pretendFirst, h0, ↓reduceIte]
    exact ⟨h1, by linarith⟩
  · have hl : h.length = 1 := le_antisymm hh (List.length_pos_iff.2 h0)
    simp only [pretendFirst, h0, ↓reduceIte, cappedStrategy, hl]
    have hc := cap_mem (β := b) hx h
    exact ⟨(hb 1).nonneg hc.1, by linarith [(hb 1).mono (cap_le (β := b) (ω := D.ω) x h)]⟩

theorem integrable_pretendFirst (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) :
    Integrable (fun y => expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i
      (pretendFirst b D.ω z x) y) (profit i x) 2 []) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hσ := isMeasurableStrategy_capped (fun k => (hb k).strict) fun k => (hb k).cont.measurable
  have hM : 0 ≤ b 0 z + b 1 x := add_nonneg ((hb 0).nonneg hz.1) ((hb 1).nonneg hx.1)
  refine Integrable.of_bound (C := x + (b 0 z + b 1 x)) (measurable_expect_profit
    isMeasurableRule_first hσ i x (isMeasurablePlan_pretendFirst hb z x) 2 []).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have key : ∀ m : ℕ, ∀ r : List (ι × ℝ), r.length + m = 2 → i ∈ active r →
      (active r).card + r.length = Fintype.card ι →
      expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) y)
        (profit i x) m r ∈ Set.Icc (-(x + (b 0 z + b 1 x))) (x + (b 0 z + b 1 x)) := by
    intro m
    induction m with
    | zero =>
      intro r _ hi _
      rw [expect_zero, profit_of_mem_active hi]
      exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
    | succ m ih =>
      intro r hr hi hcard
      refine expect_succ_mem ⟨i, hi⟩ (convex_Icc _ _) fun w hw => ?_
      have hw' := (mem_topBidders.1 hw).1
      by_cases hwi : w = i
      · subst hwi
        rw [expect_profit_win x hi (by omega), firstRule, plansAt_self]
        have h := pretendFirst_mem hb hz hx (h := announced r)
          (by rw [length_announced]; omega)
        exact ⟨by linarith [hx.1, h.2], by linarith [hx.1, h.1]⟩
      · refine ih _ (by simp only [List.length_append, List.length_singleton]; omega) ?_ ?_
        · rw [active_append]; exact Finset.mem_erase.2 ⟨Ne.symm hwi, hi⟩
        · rw [card_active_append hw']
          simp only [List.length_append, List.length_singleton]; omega
  have h := key 2 [] (by simp) (by simp) (by simp)
  rw [Real.norm_eq_abs]
  exact abs_le.2 h

theorem integrable_min_gain {c : ℝ → ℝ} (hc : IsBidFunction D.ω c) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t => D.F (min x t) ^ n * (x - c (min x t))) D.law := by
  have := D.isProbabilityMeasure_law
  have hcm : Continuous fun t => min x t := continuous_const.min continuous_id
  refine Integrable.of_bound (C := x + c x) (((D.F_continuous.comp hcm).pow _).mul
    (continuous_const.sub (hc.cont.comp hcm))).aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_openSupport] with t ht
  have hm0 : 0 ≤ min x t := le_min hx ht.1.le
  have h1 := hc.nonneg hm0
  have h2 := hc.mono (min_le_left x t)
  have h3 := pow_nonneg (D.F_nonneg (min x t)) n
  have h4 := pow_le_one₀ (n := n) (D.F_nonneg (min x t)) (D.F_le_one _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
  refine (mul_le_of_le_one_left (abs_nonneg _) h4).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- **The payoff of a deviation in the first auction**, for all `z` and `x`: the first term is the
profit from winning the first auction, the second one the profit from the second auction, in which
the bid is `β₂(min(x, y₁))`. -/
theorem claim_15_deviation (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) :
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) =
      D.F z ^ (Fintype.card ι - 1) * (x - b 0 z) +
      ∫ t in Set.Ioi z, (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^ (Fintype.card ι - 2) *
        (x - b 1 (min x t))) ∂D.law := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hc := card_rivals i
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
  have hstrict := fun k => (hb k).strict
  have hint := integrable_pretendFirst hb hN i hz hx
  have e1 := setIntegral_below hne isLowerSet_univ (hint.integrableOn (s := Below _ Set.univ))
  simp only [below_univ, Measure.restrict_univ] at e1
  have hrev : ∀ t : ℝ, t ∈ lowerBounds (revealed b D.ω (announced ([] : List (ι × ℝ)))) :=
    fun t => by simp [revealed]
  have hinner : ∀ j ∈ Finset.univ.erase i, ∀ᵐ t ∂D.law,
      ∫ w in Below ((Finset.univ.erase i).erase j) (Set.Iio t), expect (firstRule ι)
        (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) (Function.update w j t))
        (profit i x) 2 [] ∂(Measure.pi fun _ => D.law) =
      (Set.Iio z).indicator (fun t => D.F t ^ (Fintype.card ι - 2) * (x - b 0 z)) t +
        (Set.Ioi z).indicator (fun t => D.F (min x t) ^ (Fintype.card ι - 2) *
          (x - b 1 (min x t))) t := by
    intro j hj
    have hcj : ((Finset.univ.erase i).erase j).card = Fintype.card ι - 2 := by
      rw [Finset.card_erase_of_mem hj, hc]; omega
    filter_upwards [D.ae_mem_openSupport,
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) z)] with t ht htz
    have htω := openSupport_subset_closedSupport _ ht
    have hmB := measurableSet_below (ι := ι) ((Finset.univ.erase i).erase j)
      (measurableSet_Iio (a := t))
    rcases lt_or_gt_of_ne (show t ≠ z from htz) with h | h
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio z from h),
        Set.indicator_of_notMem (show t ∉ Set.Ioi z from h.not_gt), add_zero]
      have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law),
          w ∈ Below ((Finset.univ.erase i).erase j) (Set.Iio t) → expect (firstRule ι)
          (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) (Function.update w j t))
          (profit i x) 2 [] = x - b 0 z := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_win (m := 1) (r := []) hstrict (by simp) (by simp; omega) htω (hrev t)
          (by simpa using hw) (fun l => openSupport_subset_closedSupport _ (hwω l))
          (by simpa [pretendFirst] using hstrict 0 htω hz h)
      rw [setIntegral_congr_ae hmB hae, setIntegral_const, prob_below_Iio, hcj, smul_eq_mul]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio z from h.not_gt),
        Set.indicator_of_mem (show t ∈ Set.Ioi z from h), zero_add]
      have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law),
          w ∈ Below ((Finset.univ.erase i).erase j) (Set.Iio t) → expect (firstRule ι)
          (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) (Function.update w j t))
          (profit i x) 2 [] = expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i
            (pretendFirst b D.ω z x) w) (profit i x) 1 [(j, b 0 t)] := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_lose (m := 1) (r := []) hstrict (by simpa using hj) htω (hrev t)
          (by simpa using hw) (fun l => openSupport_subset_closedSupport _ (hwω l))
          (by simpa [pretendFirst] using hstrict 0 hz htω h)
      rw [setIntegral_congr_ae hmB hae]
      have hact : (active [(j, b 0 t)]).erase i = (Finset.univ.erase i).erase j := by
        have := active_append ([] : List (ι × ℝ)) j (b 0 t)
        rw [List.nil_append, active_nil] at this
        rw [this, Finset.erase_right_comm]
      have hiact : i ∈ active [(j, b 0 t)] := by
        have := active_append ([] : List (ι × ℝ)) j (b 0 t)
        rw [List.nil_append, active_nil] at this
        rw [this]
        exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1.symm, Finset.mem_univ i⟩
      have hs : Set.Iio t ⊆ lowerBounds (revealed b D.ω [b 0 t]) := by
        have := Iio_subset_lowerBounds_append hstrict htω (hrev t)
        simpa using this
      have hrevt : revealed b D.ω [b 0 t] = {t} := by
        ext u
        simp only [revealed, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hu, k, hk⟩
          rcases k with _ | k
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            exact ((hb 0).strict.injOn htω hu hk).symm
          · simp at hk
        · rintro rfl
          exact ⟨htω, 0, by simp⟩
      have hminω : min x t ∈ closedSupport D.ω := by
        rcases min_choice x t with h' | h' <;> rw [h'] <;> assumption
      have hlast := setIntegral_last_auction (r := [(j, b 0 t)]) hstrict hiact
        (a := pretendFirst b D.ω z x) (u := min x t) hminω (by
          simp only [announced, List.map_cons, List.map_nil, pretendFirst, List.cons_ne_nil,
            ↓reduceIte, cappedStrategy, cap, hrevt, List.length_singleton]
          congr 1
          exact csInf_pair x t) x (measurableSet_Iio (a := t)) hs
          (Set.Iio_subset_Iio (min_le_right x t))
      rw [hact, hcj] at hlast
      exact hlast
  have hF1 : Integrable (fun t => (Set.Iio z).indicator
      (fun t => D.F t ^ (Fintype.card ι - 2) * (x - b 0 z)) t) D.law := by
    refine Integrable.indicator ?_ measurableSet_Iio
    refine (Integrable.of_bound (C := 1) (D.F_continuous.pow _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)).mul_const _
    rw [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (pow_nonneg (D.F_nonneg t) _)]
    exact pow_le_one₀ (D.F_nonneg t) (D.F_le_one t)
  have hF2 : Integrable (fun t => (Set.Ioi z).indicator (fun t =>
      D.F (min x t) ^ (Fintype.card ι - 2) * (x - b 1 (min x t))) t) D.law := by
    exact (integrable_min_gain (hb 1) _ hx.1).indicator measurableSet_Ioi
  rw [interimPayoff, continuationPayoff, e1, Finset.sum_congr rfl fun j hj =>
    integral_congr_ae (hinner j hj), Finset.sum_const, hc, nsmul_eq_mul,
    integral_add hF1 hF2, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ioi, integral_mul_const, integral_const_mul, mul_add]
  congr 1
  rw [← mul_assoc, ← integral_const_mul]
  have h1 := setIntegral_weight_one D (show 1 ≤ Fintype.card ι - 1 by omega) z
  rw [show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega] at h1
  rw [h1]

/-- The formula for `z ≥ x` (Krishna, p. 216), as a function of the bid `β₁(z)`. -/
noncomputable def highFormula (D : ValueDist) (N : ℕ) (b₁ b₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  D.F z ^ (N - 1) * (x - b₁ z) +
    (N - 1 : ℕ) * (1 - D.F z) * D.F x ^ (N - 2) * (x - b₂ x)

/-- The formula for `z < x` (Krishna, p. 216). Here `F₁ = F^{N-1}` and `F₂` are the distribution
functions of `Y₁` and `Y₂`, and `f₁` is the density of `Y₁`. -/
noncomputable def lowFormula (D : ValueDist) (N : ℕ) (b₁ b₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  D.F z ^ (N - 1) * (x - b₁ z) + (orderStatCDF D.law (N - 1) 2 x - orderStatCDF D.law (N - 1) 1 x) *
    (x - b₂ x) + ∫ y in z..x, (x - b₂ y) * highestPDF D (N - 1) y

/-- **p. 216** (Krishna): for `z ≥ x` the payoff from bidding `β₁(z)` in the first auction is
`F₁(z) (x - β₁(z)) + (N - 1) (1 - F(z)) F(x)^{N-2} (x - β₂(x))`. -/
theorem claim_15_deviation_high (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) (hxz : x ≤ z) :
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) =
      highFormula D (Fintype.card ι) (b 0) (b 1) x z := by
  have := D.isProbabilityMeasure_law
  rw [claim_15_deviation hb hN i hz hx, highFormula]
  congr 1
  rw [setIntegral_congr_fun (g := fun _ => (Fintype.card ι - 1 : ℕ) *
      (D.F x ^ (Fintype.card ι - 2) * (x - b 1 x))) measurableSet_Ioi fun t ht => by
    simp only [min_eq_left (hxz.trans (le_of_lt ht))], setIntegral_const, smul_eq_mul]
  have h : D.law.real (Set.Ioi z) = 1 - D.F z := by
    rw [D.F_eq_measureReal, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h]; ring

/-- **p. 216** (Krishna): for `z ≤ x` the payoff from bidding `β₁(z)` in the first auction is
`F₁(z) (x - β₁(z)) + (F₂(x) - F₁(x)) (x - β₂(x)) + ∫_z^x (x - β₂(y)) f₁(y) dy`. -/
theorem claim_15_deviation_low (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) (hzx : z ≤ x) :
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) =
      lowFormula D (Fintype.card ι) (b 0) (b 1) x z := by
  have := D.isProbabilityMeasure_law
  rw [claim_15_deviation hb hN i hz hx, lowFormula, add_assoc]
  congr 1
  have h : D.law.real (Set.Ioi x) = 1 - D.F x := by
    rw [D.F_eq_measureReal, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have e1 : ∫ t in Set.Ioi x, (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^ (Fintype.card ι - 2) *
      (x - b 1 (min x t))) ∂D.law = (orderStatCDF D.law (Fintype.card ι - 1) 2 x -
        orderStatCDF D.law (Fintype.card ι - 1) 1 x) * (x - b 1 x) := by
    rw [setIntegral_congr_fun (g := fun _ => (Fintype.card ι - 1 : ℕ) *
        (D.F x ^ (Fintype.card ι - 2) * (x - b 1 x))) measurableSet_Ioi fun t ht => by
      simp only [min_eq_left (le_of_lt (show x < t from ht))], setIntegral_const, smul_eq_mul, h,
      orderStatCDF_two' D.law (by omega), orderStatCDF_one D.law (by omega), ← D.F_eq_measureReal,
      show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
    ring
  have e2 : ∫ t in Set.Ioc z x, (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^ (Fintype.card ι - 2) *
      (x - b 1 (min x t))) ∂D.law =
      ∫ y in z..x, (x - b 1 y) * highestPDF D (Fintype.card ι - 1) y := by
    rw [ValueDist.law, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      D.f_aemeasurable.ennreal_ofReal.restrict (Filter.Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top) _ measurableSet_Ioc, intervalIntegral.integral_of_le hzx]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [min_eq_right hy.2, smul_eq_mul, ENNReal.toReal_ofReal (D.f_nonneg y), highestPDF,
      show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
    ring
  have hbd : IntegrableOn (fun t => (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^
      (Fintype.card ι - 2) * (x - b 1 (min x t)))) (Set.Ioi z) D.law :=
    ((integrable_min_gain (hb 1) _ hx.1).const_mul _).integrableOn
  rw [← Set.Ioc_union_Ioi_eq_Ioi hzx, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hbd.mono_set Set.Ioc_subset_Ioi_self)
    (hbd.mono_set (Set.Ioi_subset_Ioi hzx)), e1, e2, add_comm]

/-! ### The first-order conditions -/

/-- **The first-order conditions** (Krishna, p. 216): the derivatives of the two formulas with
respect to `z`. At `z = x` both are `f₁(x) (x - β₁(x)) - F₁(x) β₁'(x) - f₁(x) (x - β₂(x))`. -/
theorem claim_15_focs {N : ℕ} (hN : 2 < N) {b₁ b₂ : ℝ → ℝ} (h₂ : Continuous b₂) {x z d : ℝ}
    (hz : z ∈ openSupport D.ω) (hd : HasDerivAt b₁ d z) :
    HasDerivAt (highFormula D N b₁ b₂ x) (highestPDF D (N - 1) z * (x - b₁ z) -
      D.F z ^ (N - 1) * d - (N - 1 : ℕ) * D.f z * D.F x ^ (N - 2) * (x - b₂ x)) z ∧
    HasDerivAt (lowFormula D N b₁ b₂ x) (highestPDF D (N - 1) z * (x - b₁ z) -
      D.F z ^ (N - 1) * d - highestPDF D (N - 1) z * (x - b₂ z)) z := by
  have hF := D.hasDerivAt_F hz
  have h1 : HasDerivAt (fun z => D.F z ^ (N - 1) * (x - b₁ z))
      (highestPDF D (N - 1) z * (x - b₁ z) - D.F z ^ (N - 1) * d) z := by
    refine ((hF.pow (N - 1)).mul (hd.const_sub x)).congr_deriv ?_
    simp only [Pi.pow_apply, highestPDF]; ring
  constructor
  · refine (h1.add ((((hF.const_sub 1).const_mul ((N - 1 : ℕ) : ℝ)).mul_const
      (D.F x ^ (N - 2))).mul_const (x - b₂ x))).congr_deriv ?_
    ring
  · have hpc : ContinuousOn (fun y => (x - b₂ y) * highestPDF D (N - 1) y) (openSupport D.ω) :=
      (continuous_const.sub h₂).continuousOn.mul
        ((continuousOn_const.mul (D.F_continuous.continuousOn.pow _)).mul D.f_cont)
    have hi : IntervalIntegrable (fun y => (x - b₂ y) * highestPDF D (N - 1) y) volume z x :=
      (highestPDF_integrable D (by omega)).1.intervalIntegrable.continuousOn_mul
        (continuous_const.sub h₂).continuousOn
    have h2 := intervalIntegral.integral_hasDerivAt_left hi
      (hpc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) z hz)
      (hpc.continuousAt ((isOpen_openSupport D.ω).mem_nhds hz))
    refine ((h1.add_const ((orderStatCDF D.law (N - 1) 2 x - orderStatCDF D.law (N - 1) 1 x) *
      (x - b₂ x))).add h2).congr_deriv ?_
    ring

/-- **Necessity of (15.4)** (Krishna, pp. 216-217). If increasing bid functions `β₁, β₂` (with
`β(0) = 0`) form a symmetric equilibrium of the two auctions and `β₁` is differentiable on `(0, ω)`,
then `β₁' = (f₁/F₁) (β₂ - β₁)` there. -/
theorem claim_15_first_ode (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (heq : IsSymmetricEq (firstRule ι) D 2 (cappedStrategy b D.ω)) {x d : ℝ}
    (hx : x ∈ openSupport D.ω) (hd : HasDerivAt (b 0) d x) :
    d = highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1) *
      (b 1 x - b 0 x) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have i : ι := Classical.arbitrary ι
  have hxc := openSupport_subset_closedSupport _ hx
  obtain ⟨h1, h2⟩ := claim_15_focs (D := D) (x := x) hN (hb 1).cont hx hd
  set P : ℝ → ℝ := fun z =>
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) with hP
  have hnh := (isOpen_openSupport D.ω).mem_nhds hx
  set c := highestPDF D (Fintype.card ι - 1) x * (x - b 0 x) - D.F x ^ (Fintype.card ι - 1) * d -
    highestPDF D (Fintype.card ι - 1) x * (x - b 1 x) with hc
  have hcc : highestPDF D (Fintype.card ι - 1) x * (x - b 0 x) -
      D.F x ^ (Fintype.card ι - 1) * d - (Fintype.card ι - 1 : ℕ) * D.f x *
        D.F x ^ (Fintype.card ι - 2) * (x - b 1 x) = c := by
    rw [hc, highestPDF, show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]; ring
  rw [hcc] at h1
  have hr : HasDerivWithinAt P c (Set.Ici x) x := by
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with z hz hzω
      exact claim_15_deviation_high hb hN i (openSupport_subset_closedSupport _ hzω) hxc hz
    · exact claim_15_deviation_high hb hN i hxc hxc le_rfl
  have hl : HasDerivWithinAt P c (Set.Iic x) x := by
    refine h2.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with z hz hzω
      exact claim_15_deviation_low hb hN i (openSupport_subset_closedSupport _ hzω) hxc hz
    · exact claim_15_deviation_low hb hN i hxc hxc le_rfl
  have hder : HasDerivAt P c x := by
    have := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  have hmax : IsLocalMax P x := Filter.Eventually.of_forall fun z => by
    simp only [hP]
    have := heq i x hxc (pretendFirst b D.ω z x)
    rwa [← pretendFirst_self b D.ω x] at this
  have h0 := hmax.hasDerivAt_eq_zero hder
  have hF := (pow_pos (D.F_pos hx.1) (Fintype.card ι - 1)).ne'
  rw [hc] at h0
  field_simp
  linarith

/-- **The first-period bid is determined** (Krishna, pp. 216-217): if, in addition, the second bid
is `β₂(x) = E[Y₂ given Y₂ < x < Y₁]`, then `β₁(x) = E[Y₂ given Y₁ < x]` on `(0, ω)`. -/
theorem claim_15_first_necessary (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (heq : IsSymmetricEq (firstRule ι) D 2 (cappedStrategy b D.ω))
    (hd : ∀ x ∈ openSupport D.ω, DifferentiableAt ℝ (b 0) x)
    (h₂ : ∀ x ∈ openSupport D.ω, b 1 x = firstBid D (Fintype.card ι) 2 1 x) {x : ℝ}
    (hx : x ∈ openSupport D.ω) : b 0 x = firstBid D (Fintype.card ι) 2 0 x := by
  have hB := isBidFunction_firstBid D hN 0
  have hr : ∀ x ∈ openSupport D.ω, highestPDF D (Fintype.card ι - 1) x /
      D.F x ^ (Fintype.card ι - 1) = (Fintype.card ι - 1 : ℕ) * D.f x / D.F x := fun x hx => by
    have hF := (D.F_pos hx.1).ne'
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι - 1 = m + 1 := ⟨Fintype.card ι - 1 - 1, by omega⟩
    simp only [highestPDF, hm, Nat.add_sub_cancel]
    field_simp
    ring
  refine claim_15_ode_unique D (r := Fintype.card ι - 1) (by omega)
    (g := firstBid D (Fintype.card ι) 2 1) (hb 0).zero hB.zero
    (hb 0).cont.continuousWithinAt hB.cont.continuousWithinAt (fun y hy => ?_)
    (fun y hy => ?_) x hx
  · have h1 := (hd y hy).hasDerivAt
    rwa [claim_15_first_ode hb hN heq hy h1, h₂ y hy, hr y hy] at h1
  · have h1 := (equation_15_4 D hN hy).1
    rwa [hr y hy] at h1

/-- **Necessity in the last auction** (Krishna, pp. 214-215). Let `n ≥ 1` rivals be active after the
record `r`, whose values are independent draws below `y`, and let the others follow increasing bids
`b`. If for the value `x < y` the bid `b(x)` is optimal among the bids `b(z)`, `z ≤ y`, and `b` is
differentiable at `x`, then `b'(x) = (n f(x) / F(x)) (x - b(x))`, the equation (15.1). -/
theorem claim_15_second_ode (hb : ∀ k, IsBidFunction D.ω (b k)) {i : ι} {r : List (ι × ℝ)}
    (hi : i ∈ active r) (hr : 1 ≤ ((active r).erase i).card) {y : ℝ} (hy : y ∈ openSupport D.ω)
    (hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced r))) {x d : ℝ} (hx : 0 < x)
    (hxy : x < y) (hd : HasDerivAt (b r.length) d x)
    (hopt : ∀ z ∈ Set.Icc 0 y, continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D r i (Set.Iio y)) 1 r i x (fun _ => b r.length z) ≤
      continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D r i (Set.Iio y)) 1 r i x (fun _ => b r.length x)) :
    d = ((active r).erase i).card * D.f x / D.F x * (x - b r.length x) := by
  have hxω : x ∈ openSupport D.ω := ⟨hx, (EReal.coe_lt_coe_iff.2 hxy).trans hy.2⟩
  have hF := D.F_pos hx
  have hFy := D.F_pos hy.1
  set n := ((active r).erase i).card with hn
  have hder : HasDerivAt (fun z => D.F z ^ n / D.F y ^ n * (x - b r.length z))
      (n * D.F x ^ (n - 1) * D.f x / D.F y ^ n * (x - b r.length x) -
        D.F x ^ n / D.F y ^ n * d) x := by
    refine ((((D.hasDerivAt_F hxω).pow n).div_const _).mul (hd.const_sub x)).congr_deriv ?_
    simp only [Pi.pow_apply]; ring
  have hmax : IsLocalMax (fun z => D.F z ^ n / D.F y ^ n * (x - b r.length z)) x := by
    filter_upwards [Ioo_mem_nhds hx hxy] with z hz
    have hzω : z ∈ closedSupport D.ω :=
      ⟨hz.1.le, ((EReal.coe_lt_coe_iff.2 hz.2).trans hy.2).le⟩
    have h := hopt z ⟨hz.1.le, hz.2.le⟩
    rwa [claim_15_last_payoff (fun k => (hb k).strict) hi hs hzω hz.2.le,
      claim_15_last_payoff (fun k => (hb k).strict) hi hs
        (openSupport_subset_closedSupport _ hxω) hxy.le] at h
  have h0 := hmax.hasDerivAt_eq_zero hder
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at h0
  rw [hm]
  have hp := pow_pos hF m
  field_simp at h0 ⊢
  rw [pow_succ] at h0
  have h1 : D.F x ^ m * (((m : ℝ) + 1) * D.f x * (x - b r.length x) - D.F x * d) = 0 := by
    push_cast at h0
    linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left hp.ne'
  push_cast
  linarith

/-- **The second-period bid is determined** (Krishna, pp. 214-215). Suppose that after every price
that reveals the value `y₁` of the winner `j`, it is optimal in the second auction for another
bidder `i` with a value `x < y₁` to bid `β₂(x)` among the bids `β₂(z)`, `z ≤ y₁`, and that `β₂` is
increasing and differentiable. Then `β₂(x) = E[Y₂ given Y₂ < x < Y₁]` on `(0, ω)`, for all
`y₁`. -/
theorem claim_15_second_necessary (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    {i j : ι} (hij : i ≠ j) (hd : ∀ x ∈ openSupport D.ω, DifferentiableAt ℝ (b 1) x)
    (hopt : ∀ y₁ ∈ openSupport D.ω, ∀ x ∈ Set.Ioo 0 y₁, ∀ z ∈ Set.Icc 0 y₁,
      continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D [(j, b 0 y₁)] i (Set.Iio y₁)) 1 [(j, b 0 y₁)] i x (fun _ => b 1 z) ≤
      continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D [(j, b 0 y₁)] i (Set.Iio y₁)) 1 [(j, b 0 y₁)] i x (fun _ => b 1 x))
    {x : ℝ} (hx : x ∈ openSupport D.ω) : b 1 x = firstBid D (Fintype.card ι) 2 1 x := by
  have hB := isBidFunction_firstBid D hN 1
  refine claim_15_ode_unique D (r := Fintype.card ι - 2) (by omega) (g := fun x => x) (hb 1).zero
    hB.zero (hb 1).cont.continuousWithinAt hB.cont.continuousWithinAt (fun x hx => ?_)
    (fun y hy => ?_) x hx
  · obtain ⟨y, hxy, hy⟩ := exists_real_between hx.2
    have hyω : y ∈ openSupport D.ω := ⟨hx.1.trans hxy, hy⟩
    have hact : active [(j, b 0 y)] = Finset.univ.erase j := by
      have := active_append ([] : List (ι × ℝ)) j (b 0 y)
      rwa [List.nil_append, active_nil] at this
    have hi : i ∈ active [(j, b 0 y)] := by
      rw [hact]; exact Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
    have hcard : ((active [(j, b 0 y)]).erase i).card = Fintype.card ι - 2 := by
      rw [Finset.card_erase_of_mem hi, hact, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ]
      omega
    have hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced [(j, b 0 y)])) := by
      have := Iio_subset_lowerBounds_append (h := []) (fun k => (hb k).strict)
        (openSupport_subset_closedSupport _ hyω) (by simp [revealed])
      simpa [announced] using this
    have h1 := (hd x hx).hasDerivAt
    have h2 := claim_15_second_ode (r := [(j, b 0 y)]) hb hi (by omega) hyω hs hx.1 hxy h1
      (fun z hz => hopt y hyω x ⟨hx.1, hxy⟩ z hz)
    rw [hcard] at h2
    exact h1.congr_deriv h2
  · have h := (equation_15_1 D hN hy hy.1).1
    rwa [(claim_15_ratio D (show 1 ≤ Fintype.card ι - 2 by omega) hy hy.1).2] at h

end Krishna.SequentialSales
