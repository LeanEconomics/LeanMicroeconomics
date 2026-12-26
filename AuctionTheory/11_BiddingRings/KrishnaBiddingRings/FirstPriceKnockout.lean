/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.ReservePrices

/-!
# Collusion in first-price auctions

Krishna, *Auction Theory*, §11.2 (pp. 166-168).

* `claim_11_first_price_cheating`: the agreement of an all-inclusive cartel is not self-enforcing in
  a first-price auction.
* `firstPricePakt`: the first-price preauction knockout. The winner pays his bid to *each* of the
  other `N - 1` members. `claim_11_pakt_balanced`: the payments add up to zero at every realization.
* `knockoutBid`: the strategy `β(x) = (1/N) E[max {Y - r, 0} | Y < x]`, where `Y` is the highest of
  `N` draws. For `r = 0` it is the strategy of Proposition 11.3.
* `knockoutBid_hasDerivAt`: the derivative of the strategy (p. 167), and `knockoutBid_identity`: the
  identity on which the equilibrium rests.

With `r > 0` all members with values up to `r` bid zero. A winner with a value below `r` does not
buy the object. That the strategy is an equilibrium is proved in the next module.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}

/-! ### The agreement is not self-enforcing -/

/-- **p. 166** (Krishna): in a first-price auction the agreement is not self-enforcing. The cartel
lets one member `k` bid the reserve price `r`, and the others submit bids below `r`. Then `k` gets
the object at the price `r`. But any other member `i` with a value `x_i > r` gets nothing, and by a
bid `b` slightly above `r`, `r < b < x_i`, he wins the object for sure and has a profit of
`x_i - b > 0`. -/
theorem claim_11_first_price_cheating {b : ι → ℝ} {i k : ι} (hik : i ≠ k) (hk : b k = r)
    (hb : ∀ j, j ≠ k → b j < r) {v : ℝ} :
    (∀ x, (firstPrice ι r).payoff b k x = x - r) ∧ (firstPrice ι r).payoff b i v = 0 ∧
      ∀ c, r < c → c < v → (firstPrice ι r).payoff (Function.update b i c) i v = v - c ∧
        0 < v - c := by
  refine ⟨fun x => ?_, ?_, fun c hc hcv => ⟨?_, by linarith⟩⟩
  · rw [firstPrice_payoff, winProb_of_forall_lt hk.ge fun j hj => hk ▸ hb j hj, hk, one_mul]
  · rw [firstPrice_payoff, winProb_of_lt_reserve (hb i hik), zero_mul]
  · rw [firstPrice_payoff, Function.update_self, winProb_of_forall_lt, one_mul]
    · rw [Function.update_self]; exact hc.le
    · intro j hj
      rw [Function.update_self, Function.update_of_ne hj]
      by_cases hjk : j = k
      · rw [hjk, hk]; exact hc
      · exact (hb j hjk).trans hc

/-! ### The knockout -/

variable (ι) in
/-- **p. 167** (Krishna): the first-price preauction knockout. The highest bidder wins the right to
represent the cartel and pays his bid to every other member; each loser receives the highest bid.
Bids are nonnegative; a negative bid cannot win. -/
noncomputable def firstPricePakt : Format ι where
  reserve := 0
  payWin b i := (Fintype.card ι - 1) * b i
  payLose b i := -max 0 (highestRival b i)

theorem firstPricePakt_isMeasurable : (firstPricePakt ι).IsMeasurable where
  win i := (measurable_pi_apply i).const_mul _
  lose i := (measurable_const.max (measurable_highestRival i)).neg

theorem firstPricePakt_payoff (b : ι → ℝ) (i : ι) (v : ℝ) :
    (firstPricePakt ι).payoff b i v = winProb 0 b i * (v - (Fintype.card ι - 1) * b i) +
      (1 - winProb 0 b i) * max 0 (highestRival b i) := by
  simp only [Format.payoff, firstPricePakt]
  ring

/-- **p. 168** (Krishna): the budget is always balanced: the payments of the members in the
first-price knockout add up to zero for all bids, whatever they are. -/
theorem claim_11_pakt_balanced [Nontrivial ι] (b : ι → ℝ) :
    ∑ i, (firstPricePakt ι).payment b i = 0 := by
  by_cases h : ∃ i, 0 ≤ b i
  · obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
    have hm' : ∀ j, b j ≤ b m := fun j => hm j (Finset.mem_univ j)
    have hm0 : 0 ≤ b m := by obtain ⟨i, hi⟩ := h; exact hi.trans (hm' i)
    have h1 : ∀ i, (firstPricePakt ι).payment b i =
        winProb 0 b i * (Fintype.card ι * b m) - b m := fun i => by
      simp only [Format.payment, firstPricePakt]
      by_cases hi : i ∈ winners 0 b
      · have hbi : b i = b m := le_antisymm (hm' i) ((mem_winners.1 hi).2 m)
        by_cases hu : ∃ j, j ≠ i ∧ b j = b m
        · obtain ⟨j, hj, hjm⟩ := hu
          have h2 : highestRival b i = b m := le_antisymm
            ((highestRival_le_iff b i _).2 fun k _ => hm' k) (hjm ▸ le_highestRival b hj)
          rw [h2, max_eq_right hm0, hbi]; ring
        · push Not at hu
          have h3 : winProb 0 b i = 1 := winProb_of_forall_lt (mem_winners.1 hi).1 fun j hj =>
            hbi ▸ lt_of_le_of_ne (hm' j) (hu j hj)
          rw [h3, hbi]; ring
      · have hmi : m ≠ i := fun e => hi (e ▸ mem_winners.2 ⟨hm0, hm'⟩)
        have h2 : highestRival b i = b m := le_antisymm
          ((highestRival_le_iff b i _).2 fun k _ => hm' k) (le_highestRival b hmi)
        rw [winProb_of_notMem hi, h2, max_eq_right hm0]; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_winProb h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · push Not at h
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Format.payment, firstPricePakt, winProb_eq_zero_of_forall_lt h i,
      max_eq_left ((highestRival_le_iff b i 0).2 fun j _ => (h j).le)]
    ring

/-! ### The strategy -/

/-- The equilibrium strategy in the first-price knockout when the reserve price at the main auction
is `r`: `β(x) = (1/N) E[max {Y - r, 0} | Y < x]`, where `Y = Y_1^{(N)}` is the highest of `N`
independent draws. -/
noncomputable def knockoutBid (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  1 / N * ∫ y, max (y - r) 0 ∂(ProbabilityTheory.cond (orderStatLaw D.law N 1) (Set.Iio x))

/-- With `r = 0` it is `(1/N) E[Y_1^{(N)} | Y_1^{(N)} < x]` (Krishna, p. 167). -/
theorem knockoutBid_zero (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    knockoutBid D N 0 x =
      1 / N * ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law N 1) (Set.Iio x)) := by
  rw [knockoutBid]
  congr 1
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂(orderStatLaw D.law N 1), 0 ≤ y := by
    rw [← highestDist_law D hN]
    exact (highestDist D N hN).ae_mem_openSupport.mono fun y hy => hy.1.le
  have h2 : ∀ᵐ y ∂(ProbabilityTheory.cond (orderStatLaw D.law N 1) (Set.Iio x)), 0 ≤ y :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le h1
  exact h2.mono fun y hy => by simp [max_eq_left hy]

theorem knockoutBid_of_nonpos (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {x : ℝ} (hx : x ≤ 0) :
    knockoutBid D N r x = 0 := by
  have h : orderStatLaw D.law N 1 (Set.Iio x) = 0 := by
    rw [← highestDist_law D hN]
    refine measure_mono_null (t := {y | ¬ y ∈ openSupport (highestDist D N hN).ω})
      (fun y hy h => ?_) (ae_iff.1 (highestDist D N hN).ae_mem_openSupport)
    have h1 : 0 < y := h.1
    have h2 : y < x := hy
    linarith
  rw [knockoutBid, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h, integral_zero_measure,
    mul_zero]

/-- `N F(x)^N β(x) = ∫_0^x max {y - r, 0} N F(y)^{N-1} f(y) dy`. -/
theorem knockoutBid_mul (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    N * D.F x ^ N * knockoutBid D N r x =
      ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D N y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, knockoutBid_of_nonpos D hN r le_rfl]; simp
  have hF : 0 < D.F x ^ N := pow_pos (D.F_pos h) _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (highestDist D N hN).condBelow_eq_cond (fun y => max (y - r) 0) hx
  rw [highestDist_law] at h1
  rw [knockoutBid, ← h1, ValueDist.condBelow, highestDist_F]
  change N * D.F x ^ N * (1 / N * (1 / D.F x ^ N *
    ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D N y)) = _
  field_simp

theorem knockout_intervalIntegrable (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.uIcc a b)) :
    IntervalIntegrable (fun y => g y * highestPDF D m y) volume a b :=
  ((highestPDF_integrable D hm).1.intervalIntegrable).continuousOn_mul hg

theorem continuous_gain (r : ℝ) : Continuous fun y : ℝ => max (y - r) 0 :=
  (continuous_id.sub continuous_const).max continuous_const

theorem integral_highestPDF (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    ∫ y in a..b, highestPDF D m y = D.F b ^ m - D.F a ^ m := by
  have h := (highestDist D m hm).F_sub_F a b
  rw [highestDist_F, highestDist_F] at h
  exact h.symm

/-- The bids are between `0` and `max {x - r, 0} / N`. -/
theorem knockoutBid_mem (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ knockoutBid D N r x ∧ N * knockoutBid D N r x ≤ max (x - r) 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · exact mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _)
  rcases hx.eq_or_lt with h | h
  · rw [← h, knockoutBid_of_nonpos D hN r le_rfl, mul_zero]; exact le_max_right _ _
  have hF : 0 < D.F x ^ N := pow_pos (D.F_pos h) _
  have h1 : ∫ y in (0 : ℝ)..x, max (y - r) 0 * highestPDF D N y ≤
      ∫ y in (0 : ℝ)..x, max (x - r) 0 * highestPDF D N y :=
    intervalIntegral.integral_mono_on hx
      (knockout_intervalIntegrable D hN (continuous_gain r).continuousOn)
      (knockout_intervalIntegrable D hN continuousOn_const) fun y hy =>
        mul_le_mul_of_nonneg_right (max_le_max (by linarith [hy.2]) le_rfl)
          (highestPDF_nonneg D N y)
  rw [intervalIntegral.integral_const_mul, integral_highestPDF D hN, D.F_zero, ← knockoutBid_mul
    D hN r hx, zero_pow (by omega), sub_zero] at h1
  refine le_of_mul_le_mul_right ?_ hF
  linarith

theorem knockoutBid_nonneg (D : ValueDist) (N : ℕ) (r x : ℝ) : 0 ≤ knockoutBid D N r x :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _)

/-- A member with a value of at most `r` bids zero. -/
theorem knockoutBid_of_le (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ≤ r) :
    knockoutBid D N r x = 0 := by
  rcases le_or_gt x 0 with h | h
  · exact knockoutBid_of_nonpos D hN r h
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := knockoutBid_mem D hN r h.le
    rw [max_eq_right (by linarith : x - r ≤ 0)] at h1
    nlinarith [h1.1, h1.2]

/-- The bids are strictly increasing in the values above `r`. -/
theorem knockoutBid_strict (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r) {x x' : ℝ}
    (hx' : x' ∈ closedSupport D.ω) (hr' : r < x') (h : x < x') :
    knockoutBid D N r x < knockoutBid D N r x' := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- it suffices to treat `x ≥ r`
  have key : ∀ x, r ≤ x → x < x' → knockoutBid D N r x < knockoutBid D N r x' := fun x hrx h => by
    have hx0 : 0 ≤ x := hr.trans hrx
    have hF : 0 < D.F x' ^ N := pow_pos (D.F_pos (hx0.trans_lt h)) _
    have hw := fun a b => knockout_intervalIntegrable (a := a) (b := b) D hN
      (continuous_gain r).continuousOn
    have h1 := knockoutBid_mul D hN r hx0
    have h2 := knockoutBid_mul D hN r (hx0.trans h.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hw 0 x) (hw x x'), ← h1] at h2
    have h3 : 0 < ∫ y in x..x', (max (y - r) 0 - max (x - r) 0) * highestPDF D N y := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (knockout_intervalIntegrable D hN ((continuous_gain r).sub continuous_const).continuousOn)
        (fun y hy => mul_pos ?_ ?_) h
      · rw [max_eq_left (by linarith [hy.1]), max_eq_left (by linarith)]; linarith [hy.1]
      · exact (highestDist D N hN).f_pos_of_mem ⟨hx0.trans_lt hy.1,
          (EReal.coe_lt_coe_iff.2 hy.2).trans_le hx'.2⟩
    simp only [sub_mul] at h3
    rw [intervalIntegral.integral_sub (hw x x') (knockout_intervalIntegrable D hN
      continuousOn_const), intervalIntegral.integral_const_mul, integral_highestPDF D hN] at h3
    have h4 := (knockoutBid_mem D hN r hx0).2
    have h5 : D.F x ^ N ≤ D.F x' ^ N := pow_le_pow_left₀ (D.F_nonneg x) (D.F_mono h.le) N
    have h6 : N * D.F x' ^ N * knockoutBid D N r x < N * D.F x' ^ N * knockoutBid D N r x' := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h5)]
    exact lt_of_mul_lt_mul_left h6 (by positivity)
  rcases le_or_gt r x with h' | h'
  · exact key x h' h
  · rw [knockoutBid_of_le D hN h'.le, ← knockoutBid_of_le D hN (le_refl r)]
    exact key r le_rfl hr'

theorem knockoutBid_monotoneOn (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r) :
    MonotoneOn (knockoutBid D N r) (closedSupport D.ω) := fun x _ x' hx' h => by
  rcases h.eq_or_lt with e | h
  · rw [e]
  · rcases le_or_gt x' r with h1 | h1
    · rw [knockoutBid_of_le D hN h1, knockoutBid_of_le D hN (h.le.trans h1)]
    · exact (knockoutBid_strict D hN hr hx' h1 h).le

theorem knockoutBid_continuousOn (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (hr : 0 ≤ r) :
    ContinuousOn (knockoutBid D N r) (Set.Ici 0) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro x hx
  rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with h | h
  · -- at zero: `0 ≤ N β(x) ≤ max {x - r, 0}`
    subst h
    have h1 : Filter.Tendsto (fun x : ℝ => 1 / N * max (x - r) 0) (nhdsWithin 0 (Set.Ici 0))
        (nhds 0) := by
      have := ((continuous_gain r).const_mul (1 / (N : ℝ))).tendsto 0
      rw [max_eq_right (by linarith : 0 - r ≤ 0), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    change Filter.Tendsto _ _ (nhds (knockoutBid D N r 0))
    rw [knockoutBid_of_nonpos D hN r le_rfl]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Filter.Eventually.of_forall fun y => knockoutBid_nonneg D N r y) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h2 := (knockoutBid_mem D hN r hy).2
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN0]
    linarith
  · have h1 : ∀ᶠ y in nhds x, (∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t) /
        (N * D.F y ^ N) = knockoutBid D N r y := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      have hF : 0 < D.F y ^ N := pow_pos (D.F_pos hy) _
      rw [← knockoutBid_mul D hN r (le_of_lt hy)]
      field_simp
    have h2 : Continuous fun y => ∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t :=
      intervalIntegral.continuous_primitive (fun a b =>
        knockout_intervalIntegrable D hN (continuous_gain r).continuousOn) 0
    have h3 : ContinuousAt (fun y => (∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t) /
        (N * D.F y ^ N)) x :=
      h2.continuousAt.div (continuous_const.mul (D.F_continuous.pow N)).continuousAt
        (mul_pos hN0 (pow_pos (D.F_pos h) _)).ne'
    exact (h3.congr h1).continuousWithinAt

/-- **p. 167** (Krishna): the derivative of the strategy,
`β'(z) = (f(z)/F(z)) (z - r) - N (f(z)/F(z)) β(z)` for `z > r`, with `max {z - r, 0}` in general.
For `r = 0` this is the formula in the text. -/
theorem knockoutBid_hasDerivAt (D : ValueDist) {N : ℕ} (hN : 1 ≤ N) (r : ℝ) {z : ℝ}
    (hz : z ∈ openSupport D.ω) :
    HasDerivAt (knockoutBid D N r) (D.f z / D.F z * max (z - r) 0 -
      N * (D.f z / D.F z) * knockoutBid D N r z) z := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hz0 : 0 < z := hz.1
  have hF : 0 < D.F z := D.F_pos hz0
  have hc : ContinuousOn (fun t => max (t - r) 0 * highestPDF D N t) (openSupport D.ω) :=
    (continuous_gain r).continuousOn.mul (highestDist D N hN).f_cont
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (knockout_intervalIntegrable (a := 0) (b := z) D hN (continuous_gain r).continuousOn)
    (hc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) z hz)
    (hc.continuousAt ((isOpen_openSupport D.ω).mem_nhds hz))
  have h2 := ((D.hasDerivAt_F hz).fun_pow N).const_mul (N : ℝ)
  have h3 := h1.div h2 (mul_pos hN0 (pow_pos hF _)).ne'
  have h4 : (knockoutBid D N r) =ᶠ[nhds z] fun y =>
      (∫ t in (0 : ℝ)..y, max (t - r) 0 * highestPDF D N t) / (N * D.F y ^ N) := by
    filter_upwards [Ioi_mem_nhds hz0] with y hy
    have hF : 0 < D.F y ^ N := pow_pos (D.F_pos hy) _
    rw [← knockoutBid_mul D hN r (le_of_lt hy)]
    field_simp
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  rw [← knockoutBid_mul D hN r hz0.le, highestPDF]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- The identity behind the equilibrium, for `z ∈ [0, ω]`: with `G = F^{N-1}` and `g = G'`,
`(N-1) G(z) β(z) + ∫_0^z β g = ∫_0^z max {y - r, 0} g(y) dy`. -/
theorem knockoutBid_identity (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (hr : 0 ≤ r) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    (N - 1) * D.F z ^ (N - 1) * knockoutBid D N r z +
        ∫ y in (0 : ℝ)..z, knockoutBid D N r y * highestPDF D (N - 1) y =
      ∫ y in (0 : ℝ)..z, max (y - r) 0 * highestPDF D (N - 1) y := by
  have hN1 : 1 ≤ N := by omega
  have hm : 1 ≤ N - 1 := by omega
  have hβ := knockoutBid_continuousOn D hN1 hr
  have hβz : ContinuousOn (knockoutBid D N r) (Set.Icc 0 z) := hβ.mono fun y hy => hy.1
  have i1 : ∀ y ∈ Set.Icc 0 z, IntervalIntegrable
      (fun y => knockoutBid D N r y * highestPDF D (N - 1) y) volume 0 y := fun y hy =>
    knockout_intervalIntegrable D hm (hβ.mono fun t ht => by
      rw [Set.uIcc_of_le hy.1] at ht; exact ht.1)
  have i2 : ∀ y, IntervalIntegrable
      (fun y => max (y - r) 0 * highestPDF D (N - 1) y) volume 0 y := fun y =>
    knockout_intervalIntegrable D hm (continuous_gain r).continuousOn
  set A : ℝ → ℝ := fun z => (N - 1) * D.F z ^ (N - 1) * knockoutBid D N r z +
      (∫ y in (0 : ℝ)..z, knockoutBid D N r y * highestPDF D (N - 1) y) -
        ∫ y in (0 : ℝ)..z, max (y - r) 0 * highestPDF D (N - 1) y with hA
  have hAc : ContinuousOn A (Set.Icc 0 z) := by
    refine (((continuous_const.mul (D.F_continuous.pow _)).continuousOn.mul hβz).add ?_).sub ?_
    · have := intervalIntegral.continuousOn_primitive_interval' (i1 z ⟨hz.1, le_rfl⟩)
        Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hz.1] at this
    · exact (intervalIntegral.continuous_primitive (fun a b =>
        knockout_intervalIntegrable D hm (continuous_gain r).continuousOn) 0).continuousOn
  have hAd : ∀ y ∈ Set.Ioo 0 z, HasDerivAt A 0 y := fun y hy => by
    have hy' : y ∈ openSupport D.ω := ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans_le hz.2⟩
    have hopen := isOpen_openSupport D.ω
    have hg : ContinuousOn (highestPDF D (N - 1)) (openSupport D.ω) :=
      (highestDist D (N - 1) hm).f_cont
    have c1 : ContinuousOn (fun t => knockoutBid D N r t * highestPDF D (N - 1) t)
        (openSupport D.ω) := (hβ.mono fun t ht => le_of_lt ht.1).mul hg
    have c2 : ContinuousOn (fun t => max (t - r) 0 * highestPDF D (N - 1) t)
        (openSupport D.ω) := (continuous_gain r).continuousOn.mul hg
    have d1 := intervalIntegral.integral_hasDerivAt_right (i1 y ⟨hy.1.le, hy.2.le⟩)
      (c1.stronglyMeasurableAtFilter hopen y hy') (c1.continuousAt (hopen.mem_nhds hy'))
    have d2 := intervalIntegral.integral_hasDerivAt_right (i2 y)
      (c2.stronglyMeasurableAtFilter hopen y hy') (c2.continuousAt (hopen.mem_nhds hy'))
    have d3 := (((D.hasDerivAt_F hy').fun_pow (N - 1)).const_mul ((N : ℝ) - 1)).mul
      (knockoutBid_hasDerivAt D hN1 r hy')
    refine ((d3.add d1).sub d2).congr_deriv ?_
    have hF : 0 < D.F y := D.F_pos hy.1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    simp only [highestPDF, show n + 2 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl]
    push_cast
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hAc hAd
    intervalIntegrable_const
  have h0 : A 0 = 0 := by simp [hA, knockoutBid_of_nonpos D hN1 r le_rfl]
  rw [h0, intervalIntegral.integral_zero, sub_zero] at h
  simp only [hA] at h
  linarith

end Krishna.BiddingRings
