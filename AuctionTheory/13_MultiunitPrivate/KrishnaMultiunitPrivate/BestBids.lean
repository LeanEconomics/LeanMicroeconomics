/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.TwoBidderDiscriminatory
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Best bids against a distribution of competing bids

Analytic tools for Krishna, *Auction Theory*, §13.5.1 (pp. 197-199).

`G` is the distribution function of the bid to be defeated for a unit. It is continuous, `G(0) = 0`,
and `G(z) > 0` for `z > 0`. The bid `b` is a best bid for a unit with the value `x` if it maximizes
`G(b) (x - b)`, without regard to the bids for other units. Such a bid need not be unique, and `G`
need not have a density. `topBid G x` and `lowBid G x` are the highest and the lowest best bid, and
`bestValue G x` is the maximum.

* `IsBestBid.lt_of_lt`, `IsBestBid.lt_of_gt`: single crossing. `IsBestBid.mono`: higher values have
  higher best bids.
* `tendsto_right`, `tendsto_left`: one-sided limits of best bids.
* `bestValue_hasDerivWithinAt`: the right derivative of `bestValue G` at `x` is `G (topBid G x)`.
-/

namespace Krishna.MultiunitPrivate

/-- `b` maximizes `G(b) (x - b)` over all bids `b ≥ 0`. -/
def IsBestBid (G : ℝ → ℝ) (x b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ b', 0 ≤ b' → G b' * (x - b') ≤ G b * (x - b)

/-- The properties of the distribution function of a nonnegative random variable without mass points
and with positive probability near zero. -/
structure IsBidCDF (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  mono : Monotone G
  zero : G 0 = 0
  pos : ∀ z, 0 < z → 0 < G z
  le_one : ∀ z, G z ≤ 1

/-- An instance: the uniform distribution on `[0, 1]`. -/
theorem isBidCDF_uniform : IsBidCDF fun z => max 0 (min z 1) where
  cont := by fun_prop
  mono := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  zero := by norm_num
  pos := fun _ hz => lt_max_of_lt_right (lt_min hz one_pos)
  le_one := fun _ => max_le zero_le_one (min_le_right _ _)

variable {G : ℝ → ℝ} (hG : IsBidCDF G) {x y b c : ℝ}

/-- The greatest best bid. -/
noncomputable def topBid (G : ℝ → ℝ) (x : ℝ) : ℝ := sSup {b | IsBestBid G x b}

/-- The least best bid. -/
noncomputable def lowBid (G : ℝ → ℝ) (x : ℝ) : ℝ := sInf {b | IsBestBid G x b}

/-- The maximum of `G(b) (x - b)`. -/
noncomputable def bestValue (G : ℝ → ℝ) (x : ℝ) : ℝ := G (topBid G x) * (x - topBid G x)

include hG

theorem IsBidCDF.nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ G z := hG.zero.symm.trans_le (hG.mono hz)

/-- A best bid for a positive value `x` is between `0` and `x` and gives a positive payoff. -/
theorem IsBestBid.pos (h : IsBestBid G x b) (hx : 0 < x) :
    0 < b ∧ b < x ∧ 0 < G b ∧ 0 < G b * (x - b) := by
  have h1 : 0 < G b * (x - b) := lt_of_lt_of_le (mul_pos (hG.pos (x / 2) (by linarith))
    (by linarith : 0 < x - x / 2)) (h.2 _ (by linarith))
  have hb : 0 < b := by
    rcases h.1.eq_or_lt with h2 | h2
    · rw [← h2, hG.zero, zero_mul] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h2
  have h3 := hG.pos b hb
  exact ⟨hb, sub_pos.1 ((pos_iff_pos_of_mul_pos h1).1 h3), h3, h1⟩

/-- For a value below `x`, a best bid for `x` is better than all higher bids. -/
theorem IsBestBid.lt_of_lt (h : IsBestBid G x b) (hx : 0 < x) (hy : y < x) (hc : b < c) :
    G c * (y - c) < G b * (y - b) := by
  have h1 := h.2 c (h.1.trans hc.le)
  have h2 := hG.mono hc.le
  have h3 := (h.pos hG hx).2.2.1
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_lt_mul_of_pos_left (by linarith) h3
  · nlinarith

/-- For a value above `x`, a best bid for `x` is better than all lower bids. -/
theorem IsBestBid.lt_of_gt (h : IsBestBid G x b) (hx : 0 < x) (hy : x < y) (hc0 : 0 ≤ c)
    (hc : c < b) : G c * (y - c) < G b * (y - b) := by
  have h1 := h.2 c hc0
  have h2 := hG.mono hc.le
  have h3 := (h.pos hG hx).2.2.1
  rcases h2.eq_or_lt with h4 | h4
  · rw [h4] at h1
    have := mul_lt_mul_of_pos_left (by linarith : x - b < x - c) h3
    linarith
  · nlinarith

/-- Best bids increase with the value. -/
theorem IsBestBid.mono (h : IsBestBid G x b) (h' : IsBestBid G y c) (hx : 0 < x) (hxy : x < y) :
    b ≤ c := not_lt.1 fun hlt => absurd (h'.2 b h.1) (not_le.2 (h.lt_of_gt hG hx hxy h'.1 hlt))

theorem isBestBid_isCompact (hx : 0 < x) : IsCompact {b | IsBestBid G x b} := by
  refine isCompact_Icc.of_isClosed_subset (s := Set.Icc 0 x) ?_ fun b hb =>
    ⟨hb.1, (hb.pos hG hx).2.1.le⟩
  have : {b | IsBestBid G x b} =
      Set.Ici 0 ∩ ⋂ b', {b | 0 ≤ b' → G b' * (x - b') ≤ G b * (x - b)} := by
    ext b; simp [IsBestBid]
  rw [this]
  refine isClosed_Ici.inter (isClosed_iInter fun b' => ?_)
  by_cases hb' : 0 ≤ b'
  · simp only [hb', true_imp_iff]
    exact isClosed_le continuous_const (hG.cont.mul (continuous_const.sub continuous_id))
  · simp [hb']

theorem exists_bestBid (hx : 0 < x) : ∃ b, IsBestBid G x b := by
  have h1 : ContinuousOn (fun b => G b * (x - b)) (Set.Icc 0 x) :=
    (hG.cont.mul (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hx.le) h1
  refine ⟨b, hb.1, fun b' hb' => ?_⟩
  rcases le_or_gt b' x with h | h
  · exact hmax ⟨hb', h⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (hG.nonneg _ hb') (by linarith)).trans
      (mul_nonneg (hG.nonneg _ hb.1) (sub_nonneg.2 hb.2))

theorem topBid_spec (hx : 0 < x) : IsBestBid G x (topBid G x) ∧
    ∀ b, IsBestBid G x b → b ≤ topBid G x := by
  have h := (isBestBid_isCompact hG hx).isGreatest_sSup (exists_bestBid hG hx)
  exact ⟨h.1, fun b hb => h.2 hb⟩

theorem lowBid_spec (hx : 0 < x) : IsBestBid G x (lowBid G x) ∧
    ∀ b, IsBestBid G x b → lowBid G x ≤ b := by
  have h := (isBestBid_isCompact hG hx).isLeast_sInf (exists_bestBid hG hx)
  exact ⟨h.1, fun b hb => h.2 hb⟩

theorem lowBid_le_topBid (hx : 0 < x) : lowBid G x ≤ topBid G x :=
  (lowBid_spec hG hx).2 _ (topBid_spec hG hx).1

theorem IsBestBid.value (h : IsBestBid G x b) (hx : 0 < x) : G b * (x - b) = bestValue G x :=
  le_antisymm ((topBid_spec hG hx).1.2 b h.1) (h.2 _ (topBid_spec hG hx).1.1)

theorem bestValue_pos (hx : 0 < x) : 0 < bestValue G x :=
  ((topBid_spec hG hx).1.pos hG hx).2.2.2

/-- `bestValue G` is convex: a best bid for `x` gives a lower bound for the other values. -/
theorem IsBestBid.value_le (h : IsBestBid G x b) (hx : 0 < x) (hy : 0 < y) :
    bestValue G x + G b * (y - x) ≤ bestValue G y := by
  have h1 := (topBid_spec hG hy).1.2 b h.1
  rw [← h.value hG hx]
  change _ ≤ G (topBid G y) * (y - topBid G y)
  linarith

/-! ### One-sided limits -/

/-- From the right, best bids converge to the greatest best bid. -/
theorem tendsto_right (hx : 0 < x) {q : ℝ → ℝ} (hq : ∀ y, x < y → IsBestBid G y (q y)) :
    Filter.Tendsto q (nhdsWithin x (Set.Ioi x)) (nhds (topBid G x)) := by
  have ht := topBid_spec hG hx
  set u := topBid G x with hu
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlow : ∀ y, x < y → u ≤ q y := fun y hy => ht.1.mono hG (hq y hy) hx hy
  have hub : ∀ y, x < y → q y < y := fun y hy => ((hq y hy).pos hG (hx.trans hy)).2.1
  -- there is a gap between the maximum and the payoffs from bids above `u + ε`
  obtain ⟨m, hm, hgap⟩ : ∃ m < bestValue G x, ∀ b ∈ Set.Icc (u + ε) (x + 1),
      G b * (x - b) ≤ m := by
    rcases Set.eq_empty_or_nonempty (Set.Icc (u + ε) (x + 1)) with h | h
    · exact ⟨bestValue G x - 1, by linarith, fun b hb => by rw [h] at hb; exact absurd hb id⟩
    · obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn h
        (f := fun b => G b * (x - b))
        (hG.cont.mul (continuous_const.sub continuous_id)).continuousOn
      refine ⟨G b * (x - b), ?_, fun b' hb' => hmax hb'⟩
      have hb0 : 0 ≤ b := ht.1.1.trans (by linarith [hb.1])
      refine lt_of_le_of_ne (ht.1.2 b hb0) fun heq => ?_
      have : IsBestBid G x b := ⟨hb0, fun b' hb' => (ht.1.2 b' hb').trans heq.ge⟩
      linarith [ht.2 b this, hb.1]
  have hδ : 0 < min 1 (bestValue G x - m) := lt_min one_pos (sub_pos.2 hm)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x hδ)] with y hy
  have h1 := min_le_left 1 (bestValue G x - m)
  have h2 := min_le_right 1 (bestValue G x - m)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hlow y hy.1))]
  by_contra hcon
  have h3 := hgap (q y) ⟨by linarith, by linarith [hub y hy.1, hy.2]⟩
  have h4 := (hq y hy.1).value hG (hx.trans hy.1)
  have h5 := ht.1.value_le hG hx (hx.trans hy.1)
  have h6 : 0 ≤ G u * (y - x) := mul_nonneg (hG.nonneg _ ht.1.1) (by linarith [hy.1])
  have h7 : G (q y) * (y - x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_right (hG.le_one (q y)) (by linarith [hy.1] : 0 ≤ y - x)
    linarith
  linarith [hy.2]

/-- From the left, best bids converge to the least best bid. -/
theorem tendsto_left (hx : 0 < x) {q : ℝ → ℝ} (hq : ∀ y, 0 < y → y < x → IsBestBid G y (q y)) :
    Filter.Tendsto q (nhdsWithin x (Set.Iio x)) (nhds (lowBid G x)) := by
  have ht := lowBid_spec hG hx
  set u := lowBid G x with hu
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hup : ∀ y, 0 < y → y < x → q y ≤ u := fun y hy0 hy => (hq y hy0 hy).mono hG ht.1 hy0 hy
  obtain ⟨m, hm, hgap⟩ : ∃ m < bestValue G x, ∀ b ∈ Set.Icc 0 (u - ε), G b * (x - b) ≤ m := by
    rcases Set.eq_empty_or_nonempty (Set.Icc 0 (u - ε)) with h | h
    · exact ⟨bestValue G x - 1, by linarith, fun b hb => by rw [h] at hb; exact absurd hb id⟩
    · obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn h
        (f := fun b => G b * (x - b))
        (hG.cont.mul (continuous_const.sub continuous_id)).continuousOn
      refine ⟨G b * (x - b), ?_, fun b' hb' => hmax hb'⟩
      rw [← ht.1.value hG hx]
      refine lt_of_le_of_ne (ht.1.2 b hb.1) fun heq => ?_
      have : IsBestBid G x b := ⟨hb.1, fun b' hb' => (ht.1.2 b' hb').trans heq.ge⟩
      linarith [ht.2 b this, hb.2]
  have hδ : 0 < min x (bestValue G x - m) := lt_min hx (sub_pos.2 hm)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x hδ)] with y hy
  have h1 := min_le_left x (bestValue G x - m)
  have h2 := min_le_right x (bestValue G x - m)
  have hy0 : 0 < y := by linarith [hy.1]
  have hb := hq y hy0 hy.2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hup y hy0 hy.2))]
  by_contra hcon
  have h3 := hgap (q y) ⟨hb.1, by linarith⟩
  have h4 := hb.value hG hy0
  have h5 := ht.1.value_le hG hx hy0
  have h6 : G u * (x - y) ≤ x - y := by
    have := mul_le_mul_of_nonneg_right (hG.le_one u) (by linarith [hy.2] : 0 ≤ x - y)
    linarith
  have h7 : G (q y) * (y - q y) ≤ G (q y) * (x - q y) :=
    mul_le_mul_of_nonneg_left (by linarith [hy.2]) (hG.nonneg _ hb.1)
  linarith [hy.1]

/-! ### The maximal payoff -/

theorem bestValue_lipschitz (hx : 0 < x) (hy : 0 < y) :
    |bestValue G y - bestValue G x| ≤ |y - x| := by
  have h1 := (topBid_spec hG hx).1.value_le hG hx hy
  have h2 := (topBid_spec hG hy).1.value_le hG hy hx
  have g1 := hG.nonneg _ (topBid_spec hG hx).1.1
  have g2 := hG.nonneg _ (topBid_spec hG hy).1.1
  have l1 := hG.le_one (topBid G x)
  have l2 := hG.le_one (topBid G y)
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem bestValue_continuousOn : ContinuousOn (bestValue G) (Set.Ioi 0) := by
  intro x hx
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε, hε, fun {y} hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact (bestValue_lipschitz hG hx hy).trans_lt hxy

/-- The envelope theorem: the right derivative of the maximal payoff at `x` is the probability of
winning with the greatest best bid. -/
theorem bestValue_hasDerivWithinAt (hx : 0 < x) :
    HasDerivWithinAt (bestValue G) (G (topBid G x)) (Set.Ici x) x := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope'
    (Set.notMem_Ioi.2 le_rfl)]
  have h1 := tendsto_right hG hx (q := topBid G) fun y hy => (topBid_spec hG (hx.trans hy)).1
  have h2 := (hG.cont.tendsto (topBid G x)).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.2 hy
    rw [slope_def_field, le_div_iff₀ hy']
    linarith [(topBid_spec hG hx).1.value_le hG hx (hx.trans hy)]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.2 hy
    rw [slope_def_field, div_le_iff₀ hy']
    have := (topBid_spec hG (hx.trans hy)).1.value_le hG (hx.trans hy) hx
    change _ ≤ G (topBid G y) * _
    linarith

end Krishna.MultiunitPrivate
