/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.BidFormulas

/-!
# The loss and the gain from bidding slightly more

Krishna, *Auction Theory*, p. 218. In auction `k + 1`, given that the previous winner has the value
`y`, `F(z)^n / F(y)^n` with `n = N - k - 1` is the distribution function of the highest value of the
active rivals.

* `equation_15_7`, `equation_15_8`: the expected loss and the expected gain from bidding
  `β(x + ε)` instead of `β(x)`, divided by `ε`, have the same limit as `ε ↓ 0`; this is the
  differential equation `claim_15_ode`.
* `claim_15_two_in_interval`: the probability that the two highest values of the rivals are both in
  `(x, x + ε)` is of smaller order than `ε`, so that the approximation (15.8) is justified.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] {D : ValueDist}

/-- A difference quotient from the right converges to the derivative. -/
theorem tendsto_right_slope {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) :
    Filter.Tendsto (fun ε => (g (x + ε) - g x) / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds g') := by
  have h1 := h.tendsto_slope_zero_right
  refine h1.congr fun ε => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

/-- **Equation (15.7)** (Krishna, p. 218). The expected loss from bidding `β_{k+1}(x + ε)`, which is
`F_{k+1}(x given Y_k = y) (β_{k+1}(x + ε) - β_{k+1}(x))`, is
`f_{k+1}(x given Y_k = y) (β_{k+2}(x) - β_{k+1}(x)) ε + o(ε)` in equilibrium. -/
theorem equation_15_7 (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x y : ℝ}
    (hx : x ∈ openSupport D.ω) :
    Filter.Tendsto (fun ε => D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k) *
        (firstBid D N K k (x + ε) - firstBid D N K k x) / ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x / D.F y ^ (N - 1 - k) *
        (firstBid D N K (k + 1) x - firstBid D N K k x))) := by
  have h := (tendsto_right_slope (claim_15_ode D hK hk hx)).const_mul
    (D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k))
  have hF := (D.F_pos hx.1).ne'
  obtain ⟨m, hm⟩ : ∃ m, N - 1 - k = m + 1 := ⟨N - 1 - k - 1, by omega⟩
  have he : D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k) * ((N - 1 - k : ℕ) * D.f x / D.F x *
      (firstBid D N K (k + 1) x - firstBid D N K k x)) =
      (N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x / D.F y ^ (N - 1 - k) *
        (firstBid D N K (k + 1) x - firstBid D N K k x) := by
    simp only [hm, Nat.add_sub_cancel]
    field_simp
    ring
  rw [he] at h
  exact h.congr fun ε => by rw [mul_div_assoc]

/-- **Equation (15.8)** (Krishna, p. 218). The approximate expected gain from bidding
`β_{k+1}(x + ε)`, the probability that `x < Y_{k+1} < x + ε` times the difference between the price
paid in the next auction and the price paid now, has the same limit after division by `ε`, for
`y > 0`. -/
theorem equation_15_8 (D : ValueDist) {N K k : ℕ} {x y : ℝ} (hx : x ∈ openSupport D.ω) :
    Filter.Tendsto (fun ε => (D.F (x + ε) ^ (N - 1 - k) / D.F y ^ (N - 1 - k) -
        D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k)) *
        ((x - firstBid D N K k x) - (x - firstBid D N K (k + 1) x)) / ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x / D.F y ^ (N - 1 - k) *
        (firstBid D N K (k + 1) x - firstBid D N K k x))) := by
  have h := (tendsto_right_slope (((D.hasDerivAt_F hx).pow (N - 1 - k)).div_const
    (D.F y ^ (N - 1 - k)))).mul_const (firstBid D N K (k + 1) x - firstBid D N K k x)
  refine h.congr fun ε => ?_
  simp only [Pi.pow_apply]
  ring

/-- The probability that two of the values are in `(x, x + ε)`. -/
theorem two_in_interval_le {A : Finset ι} (hA : 2 ≤ A.card) (x ε : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {v | x < kth A 2 v ∧ kth A 1 v < x + ε} ≤
      A.card * A.card * (D.F (x + ε) - D.F x) ^ 2 := by
  have := D.isProbabilityMeasure_law
  classical
  have hsub : {v : ι → ℝ | x < kth A 2 v ∧ kth A 1 v < x + ε} ⊆
      ⋃ q ∈ A.offDiag, Below {q.1, q.2} (Set.Ioc x (x + ε)) := by
    rintro v ⟨h1, h2⟩
    have h3 : 1 < (A.filter fun j => x < v j).card := by
      have := mt (kth_le_iff (by norm_num) hA v x).2 h1.not_ge
      omega
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 h3
    have h4 : ∀ j ∈ A, v j ≤ x + ε := by
      have := (kth_le_iff (le_refl 1) (by omega) v (x + ε)).1 h2.le
      intro j hj
      by_contra hj'
      have : 0 < (A.filter fun j => x + ε < v j).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, not_le.1 hj'⟩⟩
      omega
    have ha' := Finset.mem_filter.1 ha
    have hc' := Finset.mem_filter.1 hc
    simp only [Set.mem_iUnion]
    refine ⟨(a, c), Finset.mem_offDiag.2 ⟨ha'.1, hc'.1, hac⟩, fun j hj => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨ha'.2, h4 _ ha'.1⟩
    · exact ⟨hc'.2, h4 _ hc'.1⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hp : D.law.real (Set.Ioc x (x + ε)) ^ 2 ≤ (D.F (x + ε) - D.F x) ^ 2 := by
    rcases le_total 0 ε with h0 | h0
    · have h5 : D.law.real (Set.Ioc x (x + ε)) = D.F (x + ε) - D.F x := by
        rw [D.F_eq_measureReal, D.F_eq_measureReal, ← Set.Iic_sdiff_Iic,
          measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
      rw [h5]
    · rw [Set.Ioc_eq_empty (by linarith)]
      simpa using sq_nonneg (D.F (x + ε) - D.F x)
  have hterm : ∀ q ∈ A.offDiag, (Measure.pi fun _ : ι => D.law).real
      (Below {q.1, q.2} (Set.Ioc x (x + ε))) ≤ (D.F (x + ε) - D.F x) ^ 2 := by
    intro q hq
    rw [measureReal_below, Finset.card_pair (Finset.mem_offDiag.1 hq).2.2]
    exact hp
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : A.offDiag.card ≤ A.card * A.card := by
    rw [Finset.offDiag_card]; exact Nat.sub_le _ _
  exact_mod_cast this

/-- **p. 218** (Krishna): given that the values of the rivals in `A` are below `y`, the probability
that the two highest of them lie in `(x, x + ε)`, so that a bidder with value `x` would lose this
auction and the next one, is `o(ε)`. -/
theorem claim_15_two_in_interval {A : Finset ι} (hA : 2 ≤ A.card) {x : ℝ}
    (hx : x ∈ openSupport D.ω) (y : ℝ) :
    Filter.Tendsto (fun ε => (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
        (Below A (Set.Iio y))).real {v | x < kth A 2 v ∧ kth A 1 v < x + ε} / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := D.isProbabilityMeasure_law
  have hd := D.hasDerivAt_F hx
  have h1 := tendsto_right_slope hd
  have h2 : Filter.Tendsto (fun ε => D.F (x + ε) - D.F x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Continuous fun ε => D.F (x + ε) - D.F x :=
      (D.F_continuous.comp (continuous_const.add continuous_id)).sub continuous_const
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  set c := ((Measure.pi fun _ : ι => D.law).real (Below A (Set.Iio y)))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 measureReal_nonneg
  have h3 := ((h1.mul h2).const_mul (c * (A.card * A.card)))
  rw [mul_zero, mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg measureReal_nonneg (le_of_lt hε)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hle : (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
        (Below A (Set.Iio y))).real {v | x < kth A 2 v ∧ kth A 1 v < x + ε} ≤
        c * (A.card * A.card * (D.F (x + ε) - D.F x) ^ 2) := by
      rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_below A measurableSet_Iio),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
      exact mul_le_mul_of_nonneg_left ((measureReal_mono Set.inter_subset_right).trans
        (two_in_interval_le hA x ε)) hc0
    rw [div_le_iff₀ hε0]
    refine hle.trans_eq ?_
    field_simp

end Krishna.SequentialSales
