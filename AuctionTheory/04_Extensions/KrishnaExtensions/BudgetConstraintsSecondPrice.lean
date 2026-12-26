/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.BudgetConstraints
import KrishnaPrivateValues.EntryFees
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Revenue in the second-price auction with budget constraints

Krishna, *Auction Theory*, §4.2.1 (pp. 43-44), (4.8)-(4.12), and the remark on p. 45 on the
hypothetical auction without budgets in which the values are `Z = min{X, W}`.

* `integral_bids`, `IsBidLaw.winChance_eq`, `IsBidLaw.payment_eq`: the auctions with independent
  bids from an atomless law on `[0, 1]`.
* `integral_second_eq`: the expectation of the second-highest of `N` draws from a law on `[0, 1]`
  with distribution function `F` is `∫₀¹ Φ(F(t)) dt`, where `Φ(p) = 1 - N p^{N-1} + (N - 1) p^N`
  (`secondTail`) is strictly decreasing.
* `equation_4_8`, `equation_4_9`, `equation_4_10`, `equation_4_11`, `equation_4_12`. The printed
  (4.12) lacks the factor `N`: the ex ante expected payment of one bidder is `E[Y₂] / N`
  (`equation_4_12_printed_false`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Laws on `[0, 1]` without atoms -/

/-- A probability law on `[0, 1]` without atoms. The equilibrium bids in this section have such
laws. -/
structure IsBidLaw (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  mem : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1
  atomless : ∀ c, ν {c} = 0

/-- The smaller of value and budget has such a law. -/
theorem IsTypeLaw.isBidLaw_min {μ : Measure (ℝ × ℝ)} (h : IsTypeLaw μ) :
    IsBidLaw (μ.map fun t => min t.1 t.2) := by
  have := h.prob
  have hm : Measurable fun t : ℝ × ℝ => min t.1 t.2 := measurable_fst.min measurable_snd
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, fun c => ?_⟩
  · refine (ae_map_iff hm.aemeasurable measurableSet_Icc).2 (h.mem.mono fun t ht => ?_)
    exact ⟨le_min ht.1.1 ht.2.1, (min_le_left _ _).trans ht.1.2⟩
  · rw [Measure.map_apply hm (measurableSet_singleton c)]
    exact h.min_null c

variable {ν : Measure ℝ}

theorem IsBidLaw.real_Iic (h : IsBidLaw ν) (c : ℝ) : ν.real (Set.Iic c) = ν.real (Set.Iio c) := by
  have : (Set.Iio c : Set ℝ) =ᵐ[ν] Set.Iic c := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.atomless c)] with b hb
    exact propext ⟨fun h => Set.mem_Iic.2 (le_of_lt h), fun h => lt_of_le_of_ne h hb⟩
  exact (measureReal_congr this).symm

variable {ι : Type*} [Fintype ι]

/-- Expectations over independent types of functions of the bids. -/
theorem integral_bids {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {B : ℝ × ℝ → ℝ}
    (hB : AEMeasurable B μ) {Φ : (ι → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ y, Φ (fun j => B (y j)) ∂(Measure.pi fun _ : ι => μ) =
      ∫ b, Φ b ∂(Measure.pi fun _ : ι => μ.map B) := by
  have := (Measure.isProbabilityMeasure_map_iff hB).2 ‹_›
  have hm : AEMeasurable (fun (y : ι → ℝ × ℝ) j => B (y j)) (Measure.pi fun _ : ι => μ) :=
    aemeasurable_pi_iff.2 fun j => hB.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving
  rw [← Measure.pi_map_pi fun _ => hB]
  exact (integral_map hm hΦ.aestronglyMeasurable).symm

/-- Almost surely all bids are in `[0, 1]`. -/
theorem IsBidLaw.ae_mem (h : IsBidLaw ν) :
    ∀ᵐ b ∂(Measure.pi fun _ : ι => ν), ∀ j, b j ∈ Set.Icc (0 : ℝ) 1 := by
  have := h.prob
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν) h.mem

/-- Almost surely no bid is equal to `c`. -/
theorem IsBidLaw.ae_ne (h : IsBidLaw ν) (c : ℝ) :
    ∀ᵐ b ∂(Measure.pi fun _ : ι => ν), ∀ j, b j ≠ c := by
  have := h.prob
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν)
    (measure_eq_zero_iff_ae_notMem.1 (h.atomless c))

variable [DecidableEq ι]

/-- With independent bids from `ν` a bid `b ≥ 0` wins with probability `ν[0, b)^{N-1}`. -/
theorem IsBidLaw.winChance_eq (h : IsBidLaw ν) (i : ι) {b : ℝ} (hb : 0 ≤ b) :
    winChance 0 (fun _ : ι => ν) (fun _ y => y) i b =
      ν.real (Set.Iio b) ^ (Fintype.card ι - 1) := by
  have := h.prob
  rw [winChance_eq_prod (β := fun _ y => y) (fun _ => aemeasurable_id) hb
    fun _ _ => h.atomless b]
  have e : {y : ℝ | y < b} = Set.Iio b := rfl
  simp only [e, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- The highest of the rivals' bids has the law of the highest of `N - 1` draws. -/
theorem map_highestRival_bids [IsProbabilityMeasure ν] (i : ι) :
    (Measure.pi fun _ : ι => ν).map (fun y => highestRival y i) =
      orderStatLaw ν (Fintype.card ι - 1) 1 := by
  have h1 := (measurePreserving_own_others (fun _ : ι => ν) i).map_eq
  have h2 : Measurable fun y : ι → ℝ => (y i, fun j : {j // j ≠ i} => y j) :=
    (measurePreserving_own_others (fun _ : ι => ν) i).measurable
  have h3 : (Measure.pi fun _ : ι => ν).map (fun y => fun j : {j // j ≠ i} => y j) =
      Measure.pi fun _ : {j // j ≠ i} => ν := by
    have := congrArg (Measure.map Prod.snd) h1
    rwa [Measure.map_map measurable_snd h2, Measure.map_snd_prod, measure_univ, one_smul] at this
  have h4 : Measurable fun y : ι → ℝ => fun j : {j // j ≠ i} => y j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← map_orderStat_pi (ι := {j // j ≠ i}) ν (by simp) 1, ← h3,
    Measure.map_map (measurable_orderStat 1) h4]
  rfl

/-! ### The expected second-highest draw -/

/-- `Φ(p) = 1 - N p^{N-1} + (N - 1) p^N`: the probability that the second-highest of `N` draws
exceeds a number that each draw exceeds with probability `1 - p`. -/
def secondTail (N : ℕ) (p : ℝ) : ℝ := 1 - (N * p ^ (N - 1) - (N - 1) * p ^ N)

theorem secondTail_continuous (N : ℕ) : Continuous (secondTail N) := by
  unfold secondTail; fun_prop

theorem secondTail_strictAntiOn {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (secondTail N) (Set.Icc 0 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (secondTail_continuous _).continuousOn
    fun p hp => ?_
  rw [interior_Icc] at hp
  have hd : HasDerivAt (secondTail (m + 2))
      (-((m + 2) * (m + 1) * p ^ m * (1 - p))) p := by
    have h1 := (hasDerivAt_pow (m + 1) p).const_mul ((m : ℝ) + 2)
    have h2 := (hasDerivAt_pow (m + 2) p).const_mul ((m : ℝ) + 1)
    have h3 := (h1.sub h2).const_sub 1
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    · push_cast
      ring
    · simp only [secondTail, Pi.sub_apply]
      push_cast
      ring
  rw [hd.deriv, neg_neg_iff_pos]
  have := hp.1; have := sub_pos.2 hp.2
  positivity

theorem orderStat_ae_mem [IsProbabilityMeasure ν] (h : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1) {N k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ N) : ∀ᵐ y ∂(orderStatLaw ν N k), y ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff (measurable_orderStat k).aemeasurable measurableSet_Icc).2 ?_
  have : ∀ᵐ b ∂(Measure.pi fun _ : Fin N => ν), ∀ j, b j ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν) h
  filter_upwards [this] with b hb
  obtain ⟨j, hj⟩ := exists_orderStat_eq hk (hkN.trans_eq (Fintype.card_fin N).symm) b
  exact hj ▸ hb j

theorem integrable_id_of_unit {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ y ∂ρ, y ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun y => y) ρ :=
  Integrable.of_bound measurable_id.aestronglyMeasurable 1 (h.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)

/-- `E[Y] = ∫₀¹ (1 - F(t)) dt` for a law on `[0, 1]`. -/
theorem integral_unit_tail {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ y ∂ρ, y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, y ∂ρ = ∫ t in (0 : ℝ)..1, (1 - ρ.real (Set.Iic t)) := by
  rw [Integrable.integral_eq_integral_meas_lt (integrable_id_of_unit h) (h.mono fun y hy => hy.1),
    intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ t, ρ.real {y | t < y} = 1 - ρ.real (Set.Iic t) := fun t => by
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]; rfl
  simp only [e]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_
  have ht1 : 1 < t := not_le.1 fun h => ht.2 ⟨ht.1, h⟩
  have : ρ.real (Set.Iic t) = 1 := by
    rw [← probReal_univ (μ := ρ)]
    exact measureReal_congr (h.mono fun y hy =>
      propext ⟨fun _ => trivial, fun _ => hy.2.trans ht1.le⟩)
  rw [this, sub_self]

/-- `E[Y₂] = ∫₀¹ Φ(F(t)) dt` for the second-highest of `N` draws from a law on `[0, 1]`. -/
theorem integral_second_eq [IsProbabilityMeasure ν] (h : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 2 ≤ N) : ∫ y, y ∂(orderStatLaw ν N 2) =
      ∫ t in (0 : ℝ)..1, secondTail N (ν.real (Set.Iic t)) := by
  have := isProbabilityMeasure_orderStatLaw ν N 2
  rw [integral_unit_tail (orderStat_ae_mem h (by norm_num) hN)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := orderStatCDF_two ν hN t
  rw [orderStatCDF] at this
  simp only [this, secondTail]

/-- `E[Y₁] = ∫₀¹ (1 - F(t)^N) dt` for the highest of `N` draws from a law on `[0, 1]`. -/
theorem integral_first_eq [IsProbabilityMeasure ν] (h : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) : ∫ y, y ∂(orderStatLaw ν N 1) =
      ∫ t in (0 : ℝ)..1, (1 - ν.real (Set.Iic t) ^ N) := by
  have := isProbabilityMeasure_orderStatLaw ν N 1
  rw [integral_unit_tail (orderStat_ae_mem h le_rfl hN)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := orderStatCDF_one ν hN t
  rw [orderStatCDF] at this
  simp only [this]

/-! ### The equations (4.8)-(4.11) -/

variable {μ : Measure (ℝ × ℝ)}

/-- **Proposition 4.2** (Krishna, p. 42): the strategy `B^II(x, w) = min{x, w}`. -/
noncomputable def secondBudgetBid (t : ℝ × ℝ) : ℝ := min t.1 t.2

theorem measurable_secondBudgetBid : Measurable secondBudgetBid :=
  measurable_fst.min measurable_snd

/-- **p. 43** (Krishna): the expected payment `m^A` of bidder `i` from the bid `b` in the auction
`A`, if the others follow `B`. In equilibrium nobody defaults (`budget_no_default`). -/
noncomputable def budgetPayment (A : Format ι) (μ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ) (i : ι)
    (b : ℝ) : ℝ :=
  ∫ y, A.payment (Function.update (fun j => B (y j)) i b) i ∂(Measure.pi fun _ : ι => μ)

/-- **(4.9), (4.14)** (Krishna, pp. 43, 45): the set `L(z)` of types who bid less than type
`(z, 1)`. -/
def typesBelow (B : ℝ × ℝ → ℝ) (z : ℝ) : Set (ℝ × ℝ) := {t | B t < B (z, 1)}

/-- **(4.10)** (Krishna, p. 43): the probability `F^II(z)`, or `F^I(z)`, that type `(z, 1)` outbids
one other bidder. -/
noncomputable def outbidProb (μ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  μ.real (typesBelow B z)

/-- If all bids are at most the budgets, no winner defaults in the first-price and the second-price
auction. -/
theorem budget_no_default [Nontrivial ι] {b : ι → ℝ} {i : ι} {w : ℝ} (hw : b i ≤ w)
    (hi : i ∈ winners 0 b) :
    (firstPrice ι 0).payWin b i ≤ w ∧ (secondPrice ι 0).payWin b i ≤ w :=
  ⟨hw, (max_le (mem_winners.1 hi).1 (highestRival_le_of_mem_winners hi)).trans hw⟩

/-- The expected payment in terms of the law of the bids. -/
theorem budgetPayment_eq [IsProbabilityMeasure μ] {A : Format ι} (hA : A.IsMeasurable)
    {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ) (i : ι) (b : ℝ) :
    budgetPayment A μ B i b = A.interimPayment (fun _ => μ.map B) (fun _ y => y) i b :=
  integral_bids hB (Φ := fun y => A.payment (Function.update y i b) i)
    ((hA.payment i).comp measurable_update_left)

/-- **(4.8)** (Krishna, p. 43): `m^II(x, w) = m^II(x'', 1)` for `x'' = min{x, w}`, since both types
make the same bid. -/
theorem equation_4_8 {t : ℝ × ℝ} (ht : t ∈ typeSquare) (i : ι) :
    secondBudgetBid t = secondBudgetBid (min t.1 t.2, 1) ∧
      budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) =
        budgetPayment (secondPrice ι 0) μ secondBudgetBid i
          (secondBudgetBid (min t.1 t.2, 1)) := by
  have : secondBudgetBid t = secondBudgetBid (min t.1 t.2, 1) :=
    (min_eq_left ((min_le_left _ _).trans ht.1.2)).symm
  exact ⟨this, by rw [← this]⟩

/-- **(4.9)** (Krishna, p. 43): the types who bid less than `(z, 1)` in the second-price auction are
those with `min{X, W} < z`. -/
theorem equation_4_9 {z : ℝ} (hz : z ≤ 1) :
    typesBelow secondBudgetBid z = {t | min t.1 t.2 < z} := by
  have : secondBudgetBid (z, 1) = z := min_eq_left hz
  simp only [typesBelow, this]
  rfl

/-- **(4.10)** (Krishna, p. 43): `F^II(z) = ∫_{L^II(z)} f(X, W) dX dW` if the types have the density
`f` on `[0, 1]²`. This holds for any strategy `B` in place of `B^II`. -/
theorem equation_4_10 {f : ℝ × ℝ → ℝ} (hf : Measurable f) (h0 : ∀ t, 0 ≤ f t) {B : ℝ × ℝ → ℝ}
    (hB : Measurable B) (z : ℝ) :
    outbidProb ((volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (f t)) B z =
      ∫ t in typesBelow B z ∩ typeSquare, f t := by
  have hm : MeasurableSet (typesBelow B z) := measurableSet_lt hB measurable_const
  rw [outbidProb, measureReal_def, withDensity_apply _ hm, Measure.restrict_restrict hm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable]

/-- **p. 43** (Krishna): `F^II` "is indeed the distribution function of the random variable
`X'' = min{X, W}`". -/
theorem claim_4_2_b (h : IsTypeLaw μ) {z : ℝ} (hz : z ≤ 1) :
    outbidProb μ secondBudgetBid z = (μ.map secondBudgetBid).real (Set.Iio z) ∧
      outbidProb μ secondBudgetBid z = μ.real {t | min t.1 t.2 ≤ z} := by
  have e1 : outbidProb μ secondBudgetBid z = (μ.map secondBudgetBid).real (Set.Iio z) := by
    rw [outbidProb, equation_4_9 hz, map_measureReal_apply measurable_secondBudgetBid
      measurableSet_Iio]
    rfl
  refine ⟨e1, ?_⟩
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  rw [e1, ← h2.real_Iic, map_measureReal_apply measurable_secondBudgetBid measurableSet_Iic]
  rfl

/-- **p. 43** (Krishna): "the probability that a type `(x'', 1)` will actually win the auction is
just `(F^II(x''))^{N-1} ≡ G^II(x'')`". -/
theorem claim_4_2_c (h : IsTypeLaw μ) (i : ι) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, winProb 0 (Function.update (fun j => secondBudgetBid (y j)) i (secondBudgetBid (z, 1))) i
        ∂(Measure.pi fun _ : ι => μ) = outbidProb μ secondBudgetBid z ^ (Fintype.card ι - 1) := by
  have := h.prob
  have e : secondBudgetBid (z, 1) = z := min_eq_left hz.2
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  rw [(claim_4_2_b h hz.2).1, ← h2.winChance_eq i hz.1, e, integral_bids
    measurable_secondBudgetBid.aemeasurable (Φ := fun y => winProb 0 (Function.update y i z) i)
    ((measurable_winProb 0 i).comp measurable_update_left)]
  rfl

/-- The expected payment in a second-price auction with independent bids from `ν` is
`∫_{Y₁ < b} Y₁`, where `Y₁` is the highest of `N - 1` draws. -/
theorem IsBidLaw.payment_eq [Nontrivial ι] (h : IsBidLaw ν) (i : ι) {b : ℝ}
    (hb : 0 ≤ b) : (secondPrice ι 0).interimPayment (fun _ => ν) (fun _ y => y) i b =
      ∫ y in Set.Iio b, y ∂(orderStatLaw ν (Fintype.card ι - 1) 1) := by
  have := h.prob
  have h1 : (fun y : ι → ℝ => (secondPrice ι 0).payment (Function.update (fun j => y j) i b) i)
      =ᵐ[Measure.pi fun _ : ι => ν]
        fun y => (Set.Iio b).indicator (fun t => t) (highestRival y i) := by
    filter_upwards [h.ae_mem, h.ae_ne b] with y hy hy1
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
    have h0 : max 0 (highestRival y i) = highestRival y i := max_eq_right (hj ▸ (hy j).1)
    rw [secondPrice_payment, highestRival_update, h0]
    rcases lt_or_gt_of_ne (hj ▸ hy1 j : highestRival y i ≠ b) with h2 | h2
    · rw [budget_winProb_one hb h2, Set.indicator_of_mem (Set.mem_Iio.2 h2), one_mul]
    · rw [budget_winProb_zero h2, Set.indicator_of_notMem
        (show highestRival y i ∉ Set.Iio b from not_lt.2 h2.le), zero_mul]
  unfold Format.interimPayment
  rw [integral_congr_ae h1,
    ← integral_map (f := (Set.Iio b).indicator fun t => t) (measurable_highestRival i).aemeasurable
      (measurable_id.indicator measurableSet_Iio).aestronglyMeasurable,
    map_highestRival_bids, integral_indicator measurableSet_Iio]

/-- **p. 43** (Krishna): "we can write the expected utility of a type `(x'', 1)` when bidding
`B^II(z, 1)` as `G^II(z) x'' - m^II(z, 1)`". -/
theorem claim_4_2_d [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ] (δ : ℝ) (i : ι)
    (x : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (budgetGame (secondPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
        (fun _ => secondBudgetBid) i (x, 1) (secondBudgetBid (z, 1)) =
      outbidProb μ secondBudgetBid z ^ (Fintype.card ι - 1) * x -
        budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid (z, 1)) := by
  have hB := measurable_secondBudgetBid.aemeasurable (μ := μ)
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have hA := secondPrice_isMeasurable (ι := ι) 0
  have e : secondBudgetBid (z, 1) = z := min_eq_left hz.2
  rw [budgetGame_interim hA δ hB, budgetPayment_eq hA hB, e, (claim_4_2_b h hz.2).1,
    ← h2.winChance_eq i hz.1, integral_bids hB
      (Φ := fun y => budgetPayoff (secondPrice ι 0) δ (Function.update y i z) i (x, 1))
      ((measurable_budgetPayoff hA δ i (x, 1)).comp measurable_update_left)]
  have hint := Format.integrable_payment hA (μ := fun _ : ι => μ.map secondBudgetBid)
    (β := fun _ y => y) (fun _ => aemeasurable_id) i z (C := |z|) fun a ha => by
      rw [abs_of_nonneg (payment_bounds a i).2.1, ← ha]; exact (payment_bounds a i).2.2
  refine Eq.trans ?_ (Format.interimPayoff_eq (A := secondPrice ι 0) (β := fun _ y => y)
    (fun _ => aemeasurable_id) hint x)
  refine integral_congr_ae ?_
  filter_upwards [h2.ae_mem] with y hy
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
  refine budgetPayoff_of_le ?_
  change max 0 (highestRival (Function.update y i z) i) ≤ 1
  rw [highestRival_update]
  exact max_le zero_le_one (hj ▸ (hy j).2)

/-- **(4.11)** (Krishna, p. 43): `G^II` has a density `g^II`, and
`m^II(x'', 1) = ∫₀^{x''} y g^II(y) dy`. -/
theorem equation_4_11 [Nontrivial ι] (h : IsTypeLaw μ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        outbidProb μ secondBudgetBid x ^ (Fintype.card ι - 1) = ∫ y in (0 : ℝ)..x, g y ∧
          ∀ i : ι, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid (x, 1)) =
            ∫ y in (0 : ℝ)..x, y * g y := by
  have := h.prob
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  set ν := μ.map secondBudgetBid with hν
  set ρ := orderStatLaw ν (Fintype.card ι - 1) 1 with hρ
  have hρp : IsProbabilityMeasure ρ := isProbabilityMeasure_orderStatLaw _ _ _
  -- the laws of `min{X, W}` and of the highest of `N - 1` draws are absolutely continuous
  have hac : ν ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [hν, Measure.map_apply measurable_secondBudgetBid hs]
    refine h.ac (measure_mono_null (t := (s ×ˢ Set.univ) ∪ (Set.univ ×ˢ s)) (fun t ht => ?_)
      (measure_union_null ?_ ?_))
    · have ht' : min t.1 t.2 ∈ s := ht
      rcases min_choice t.1 t.2 with e | e <;> rw [e] at ht'
      · exact Or.inl ⟨ht', trivial⟩
      · exact Or.inr ⟨trivial, ht'⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]
  have hρac : ρ ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [hρ, orderStatLaw, Measure.map_apply (measurable_orderStat 1) hs]
    have h3 : ∀ᵐ b ∂(Measure.pi fun _ : Fin (Fintype.card ι - 1) => ν), ∀ j, b j ∉ s :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν)
        (measure_eq_zero_iff_ae_notMem.1 (hac h0))
    refine measure_eq_zero_iff_ae_notMem.2 (h3.mono fun b hb hbs => ?_)
    have : Nonempty (Fin (Fintype.card ι - 1)) := ⟨⟨0, hN⟩⟩
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos b
    exact hb j (hj ▸ hbs)
  have hmem : ∀ᵐ y ∂ρ, y ∈ Set.Icc (0 : ℝ) 1 := orderStat_ae_mem h2.mem le_rfl hN
  have key : ∀ (φ : ℝ → ℝ) {x : ℝ}, 0 ≤ x →
      ∫ y in Set.Iio x, φ y ∂ρ = ∫ y in (0 : ℝ)..x, φ y * (ρ.rnDeriv volume y).toReal := by
    intro φ x hx
    have h0 : ρ {0} = 0 := hρac Real.volume_singleton
    have h3 : ∫ y in Set.Iio x, φ y ∂ρ = ∫ y in Set.Ioo 0 x, φ y ∂ρ := by
      refine setIntegral_congr_set ?_
      filter_upwards [hmem, measure_eq_zero_iff_ae_notMem.1 h0] with y hy hy0
      exact propext ⟨fun h => ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), h⟩, fun h => h.2⟩
    rw [h3, ← setIntegral_rnDeriv_smul hρac measurableSet_Ioo, intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, mul_comm]
  refine ⟨fun y => (ρ.rnDeriv volume y).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun y => ENNReal.toReal_nonneg, fun x hx => ⟨?_, fun i => ?_⟩⟩
  · have h3 := key (fun _ => 1) hx.1
    simp only [one_mul] at h3
    rw [← h3, setIntegral_const, smul_eq_mul, mul_one, (claim_4_2_b h hx.2).1, ← hν,
      ← h2.real_Iic, ← orderStatCDF_one ν hN, orderStatCDF, ← hρ]
    refine (measureReal_congr ?_).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hρac (Real.volume_singleton (a := x)))]
      with y hy
    exact propext ⟨fun h => Set.mem_Iic.2 (le_of_lt h), fun h => lt_of_le_of_ne h hy⟩
  · have e : secondBudgetBid (x, 1) = x := min_eq_left hx.2
    rw [budgetPayment_eq (secondPrice_isMeasurable 0) measurable_secondBudgetBid.aemeasurable, e,
      h2.payment_eq i hx.1]
    exact key (fun y => y) hx.1

/-! ### Expected revenue, (4.12) -/

/-- The expected revenue of the seller, if the bidders follow the strategy `B` and nobody
defaults. -/
noncomputable def budgetRevenue (A : Format ι) (μ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y, A.revenueAt (fun j => B (y j)) ∂(Measure.pi fun _ : ι => μ)

omit [DecidableEq ι] in
theorem budgetRevenue_eq [IsProbabilityMeasure μ] {A : Format ι} (hA : A.IsMeasurable)
    {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ) :
    budgetRevenue A μ B = A.expRevenue (fun _ => μ.map B) (fun _ y => y) :=
  integral_bids hB hA.revenueAt

/-- The expected revenue is the sum of the ex ante expected payments of the bidders, in both
auctions. -/
theorem budgetRevenue_eq_sum [Nontrivial ι] [IsProbabilityMeasure μ] {A : Format ι}
    (hA : A = firstPrice ι 0 ∨ A = secondPrice ι 0) {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ)
    (hν : IsBidLaw (μ.map B)) :
    budgetRevenue A μ B = ∑ i, ∫ t, budgetPayment A μ B i (B t) ∂μ := by
  have := hν.prob
  have hAm : A.IsMeasurable := by
    rcases hA with rfl | rfl
    · exact firstPrice_isMeasurable 0
    · exact secondPrice_isMeasurable 0
  have hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => y j) i)
      (Measure.pi fun _ : ι => μ.map B) := fun i => by
    refine Integrable.of_bound (hAm.payment i).aestronglyMeasurable 1 ?_
    filter_upwards [hν.ae_mem] with y hy
    have h1 : 0 ≤ A.payment y i ∧ A.payment y i ≤ |y i| := by
      rcases hA with rfl | rfl
      · exact (payment_bounds y i).1
      · exact (payment_bounds y i).2
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    exact h1.2.trans ((abs_of_nonneg (hy i).1).trans_le (hy i).2)
  rw [budgetRevenue_eq hAm hB, Format.expRevenue_eq_sum hAm (β := fun _ y => y)
    (fun _ => aemeasurable_id) hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (Format.integral_payment_eq hAm (β := fun _ y => y) (fun _ => aemeasurable_id) i
    (hint i)).1
  rw [integral_map hB h2.aestronglyMeasurable]
  simp only [budgetPayment_eq hAm hB]

/-- **(4.12)** (Krishna, p. 44), corrected. The expected revenue of the second-price auction is
`E[Y₂]`, where `Y₂` is the second-highest of `N` draws from `F^II`, the law of `min{X, W}`. The ex
ante expected payment `R` of each bidder satisfies `N R = E[Y₂]`. -/
theorem equation_4_12 [Nontrivial ι] (h : IsTypeLaw μ) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
        ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) ∧
      ∀ i : ι, Fintype.card ι *
          ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) ∂μ =
        ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
  have := h.prob
  have hA := secondPrice_isMeasurable (ι := ι) 0
  have hB := measurable_secondBudgetBid.aemeasurable (μ := μ)
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have e1 : budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
      ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
    rw [budgetRevenue_eq hA hB, ← map_orderStat_pi (ι := ι) _ rfl 2, integral_map (f := fun y => y)
      (measurable_orderStat 2).aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_congr_ae (h2.ae_mem.mono fun y hy => secondPrice_revenueAt y fun j => (hy j).1)
  refine ⟨e1, fun i => ?_⟩
  rw [← e1, budgetRevenue_eq_sum (Or.inr rfl) hB h2]
  have h3 : ∀ k : ι, ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid k (secondBudgetBid t)
      ∂μ = ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) ∂μ :=
    fun k => integral_congr_ae (h.mem.mono fun t ht => by
      have h4 : 0 ≤ secondBudgetBid t := le_min ht.1.1 ht.2.1
      simp only [budgetPayment_eq hA hB, h2.payment_eq _ h4])
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **(4.12)** (Krishna, p. 44) is false as printed. There `R^II = ∫ m^II(x'', 1) f^II(x'') dx''` is
"the ex ante expected payment of a bidder", and is said to equal `E[Y₂]`. The two are never equal:
the factor `N` that (2.7) has is missing. -/
theorem equation_4_12_printed_false [Nontrivial ι] (h : IsTypeLaw μ) (i : ι) :
    ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) ∂μ <
      ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have e := (equation_4_12 (ι := ι) h).2 i
  have := isProbabilityMeasure_orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2
  have hmem := orderStat_ae_mem h2.mem (k := 2) (by norm_num) (Fintype.one_lt_card (α := ι))
  have hpos : 0 < ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hmem.mono fun y hy => hy.1)) fun e0 => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg_ae (hmem.mono fun y hy => hy.1)
      (integrable_id_of_unit hmem)).1 e0.symm
    have h4 : ∀ᵐ y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2), y ≠ 0 := by
      refine (ae_map_iff (measurable_orderStat 2).aemeasurable
        (measurableSet_singleton 0).compl).2 ?_
      filter_upwards [h2.ae_ne 0] with b hb
      obtain ⟨j, hj⟩ := exists_orderStat_eq (k := 2) (by norm_num)
        ((Fintype.one_lt_card (α := ι)).trans_eq (Fintype.card_fin _).symm) b
      exact hj ▸ hb j
    obtain ⟨y, hy1, hy2⟩ := (h3.and h4).exists
    exact hy2 hy1
  nlinarith

/-- **p. 45** (Krishna): the hypothetical situation in which the value of each bidder is
`Z = min{X, W}` and there are no budgets.

* With truthful bids the second-price auction gives the seller the same expected revenue as the
  original second-price auction, because "bids in the two are identical for every realization".
* If `Z` has a distribution `D` of the kind considered in Chapter 2, the first-price auction
  without budgets has this expected revenue `R` too. -/
theorem claim_4_2_e [Nontrivial ι] (h : IsTypeLaw μ) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
        (secondPrice ι 0).expRevenue (fun _ => μ.map fun t => min t.1 t.2) (fun _ z => z) ∧
      ∀ D : ValueDist, D.law = μ.map (fun t => min t.1 t.2) →
        (firstPrice ι 0).expRevenue (fun _ => D.law)
            (fun _ => firstPriceBid D (Fintype.card ι)) =
          budgetRevenue (secondPrice ι 0) μ secondBudgetBid := by
  have := h.prob
  have e := budgetRevenue_eq (secondPrice_isMeasurable (ι := ι) 0)
    (measurable_secondBudgetBid.aemeasurable (μ := μ))
  refine ⟨e, fun D hD => ?_⟩
  rw [(proposition_2_3 (ι := ι) D).1, e, hD]
  rfl

end Krishna.Extensions
