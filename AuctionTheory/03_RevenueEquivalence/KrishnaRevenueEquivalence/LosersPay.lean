/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.AllPay

/-!
# The losers-pay auction

Krishna, *Auction Theory*, Problem 3.2 (p. 34). The bidder with the highest bid wins and pays
nothing; every loser pays his own bid.

* `losersPay`: the auction; `losersPay_interimPayment`: the expected payment `(1 - G(z)) β(z)`.
* `losersPayBid`: `β(x) = (∫₀ˣ y g(y) dy) / (1 - G(x))` with `G = F^{N-1}`.
* `problem_3_2_a`: revenue equivalence gives this strategy, and only this one; it is an equilibrium
  against all bids, at every value below `ω`.
* `losersPayBid_unbounded`, `problem_3_2_top`: the bids are unbounded.
* `problem_3_2_b`: a closed form for `F(x) = 1 - exp(-a x)` and any number `N ≥ 2` of bidders, and
  `β(x) = (exp(a x) - 1 - a x) / a` for `N = 2`.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rules -/

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- **The losers-pay auction** (Krishna, Problem 3.2): the highest bidder gets the object and pays
nothing; a loser pays his own bid. A negative bid stands for staying out and costs nothing. -/
noncomputable def losersPay : Format ι where
  reserve := 0
  payWin _ _ := 0
  payLose b i := max (b i) 0

omit [Fintype ι] [DecidableEq ι] in
theorem losersPay_isMeasurable : (losersPay ι).IsMeasurable :=
  ⟨fun _ => measurable_const, fun i => (measurable_pi_apply i).max measurable_const⟩

omit [DecidableEq ι] in
theorem losersPay_paysAtMostBid : PaysAtMostBid (losersPay ι) :=
  ⟨fun _ _ _ => ⟨le_rfl, le_max_right _ _⟩, fun _ _ => ⟨le_max_right _ _, le_rfl⟩⟩

/-- The expected payment at a bid `b ≥ 0`: the bid times the probability of losing. -/
theorem losersPay_interimPayment {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (i : ι)
    {b : ℝ} (hb : 0 ≤ b) : (losersPay ι).interimPayment (fun _ => D.law) (fun _ => β) i b =
      (1 - winChance 0 (fun _ => D.law) (fun _ => β) i b) * b := by
  have := D.isProbabilityMeasure_law
  have hi : Integrable (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β (y j)) i b) i)
      (Measure.pi fun _ => D.law) := by
    have hu := aemeasurable_bids (β := fun _ => β) (fun _ => hβ) i b
    refine Integrable.of_bound ((measurable_winProb 0 i).comp_aemeasurable
      hu).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (winProb_nonneg _ _ _)]
    exact winProb_le_one _ _ _
  simp only [Format.interimPayment, Format.payment, losersPay, Function.update_self,
    max_eq_left hb, mul_zero, zero_add, winChance]
  rw [integral_mul_const, integral_sub (integrable_const _) hi, integral_const, probReal_univ,
    one_smul]

/-! ### The strategy -/

/-- **Problem 3.2 a** (Krishna, p. 34), the bid in the losers-pay auction with `N` bidders:
`β(x) = (∫₀ˣ y g(y) dy) / (1 - F(x)^{N-1})`, where `g` is the density of `G = F^{N-1}`. -/
noncomputable def losersPayBid (D : ValueDist) (N : ℕ) (x : ℝ) : ℝ :=
  allPayBid D N x / (1 - D.F x ^ (N - 1))

theorem losersPayBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    losersPayBid D N x =
      (∫ y in (0 : ℝ)..x, y * highestPDF D (N - 1) y) / (1 - D.F x ^ (N - 1)) := by
  rw [losersPayBid, (allPayBid_eq D hN hx).1]

theorem losersPayBid_zero (D : ValueDist) (N : ℕ) : losersPayBid D N 0 = 0 := by
  rw [losersPayBid, allPayBid_zero, zero_div]

theorem one_sub_F_pow_pos (D : ValueDist) {m : ℕ} (hm : m ≠ 0) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) : 0 < 1 - D.F x ^ m :=
  sub_pos.2 (pow_lt_one₀ (D.F_nonneg x) (D.F_lt_one hx.2) hm)

theorem losersPayBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (losersPayBid D N) (halfSupport D.ω) := by
  intro x hx y hy hxy
  have h1 := allPayBid_strictMonoOn D hN (halfSupport_subset_closed _ hx)
    (halfSupport_subset_closed _ hy) hxy
  have h2 := F_pow_mono D (N - 1) hxy.le
  exact div_lt_div₀ h1 (sub_le_sub_left h2 1) (allPayBid_nonneg D N hy.1)
    (one_sub_F_pow_pos D (by omega) hy)

theorem losersPayBid_continuousOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (losersPayBid D N) (openSupport D.ω) :=
  (allPayBid_continuous D N).continuousOn.div
    (continuous_const.sub (D.F_continuous.pow _)).continuousOn fun _ hx =>
      (one_sub_F_pow_pos D (by omega) (openSupport_subset_half _ hx)).ne'

/-- The bids in the losers-pay auction are unbounded, whatever the distribution of values. -/
theorem losersPayBid_unbounded (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (b : ℝ) :
    ∃ y ∈ openSupport D.ω, b ≤ losersPayBid D N y := by
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hc' := openSupport_subset_closedSupport _ hc
  have := upperEnd_neBot D.ω_pos
  have hpos : 0 < allPayBid D N c := by
    rw [← allPayBid_zero D N]
    exact allPayBid_strictMonoOn D hN
      (halfSupport_subset_closed _ (zero_mem_half D.ω_pos)) hc' hc.1
  have hlim : Tendsto (fun y => |b| * (1 - D.F y ^ (N - 1))) (upperEnd D.ω) (𝓝 0) := by
    simpa using ((D.F_tendsto_upperEnd.pow (N - 1)).const_sub 1).const_mul |b|
  obtain ⟨y, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and
    (eventually_upperEnd hc.2)).exists
  have hy : y ∈ openSupport D.ω := ⟨hc.1.trans h2.1, h2.2⟩
  have h3 := allPayBid_strictMonoOn D hN hc' (openSupport_subset_closedSupport _ hy) h2.1
  refine ⟨y, hy, (le_abs_self b).trans ?_⟩
  rw [losersPayBid, le_div_iff₀ (one_sub_F_pow_pos D (by omega) (openSupport_subset_half _ hy))]
  exact (h1.trans h3).le

/-! ### Problem 3.2 a -/

theorem losersPay_payment_eq [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (losersPay ι).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      (1 - D.F z ^ (Fintype.card ι - 1)) * β z := by
  have hz0 := h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hz hz.1)
  rw [losersPay_interimPayment (half_aemeasurable hβ.monotoneOn) i hz0,
    half_winChance hβ i hz hz0]

theorem losersPayBid_payment [Nontrivial ι] (D : ValueDist) (i : ι) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (losersPay ι).interimPayment (fun _ => D.law) (fun _ => losersPayBid D (Fintype.card ι)) i
      (losersPayBid D (Fintype.card ι) z) = envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [losersPay_payment_eq (losersPayBid_strictMonoOn D hN) (losersPayBid_zero D _).ge i hz,
    losersPayBid, mul_div_cancel₀ _ (one_sub_F_pow_pos D (by omega) hz).ne']
  rfl

/-- **Problem 3.2 a** (Krishna, p. 34), the equilibrium: in the losers-pay auction with `N ≥ 2`
bidders, `β(x) = (∫₀ˣ y g(y) dy) / (1 - F(x)^{N-1})` is a strictly increasing symmetric equilibrium.
For every value `x ∈ [0, ω)`, the bid `β(x)` is optimal against all bids. -/
theorem problem_3_2_a_isEq [Nontrivial ι] (D : ValueDist) :
    IsIncreasingEq (losersPay ι) D (losersPayBid D (Fintype.card ι)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine losersPay_paysAtMostBid.eq_of_payment losersPay_isMeasurable rfl
    (losersPayBid_strictMonoOn D hN) (losersPayBid_zero D _).ge (losersPayBid_continuousOn D hN)
    (fun i z hz => losersPayBid_payment D i hz) fun i b _ habove _ _ => ?_
  obtain ⟨y, hy, hle⟩ := losersPayBid_unbounded D hN b
  exact absurd (habove y hy) (not_lt.2 hle)

/-- **Problem 3.2 a** (Krishna, p. 34), the derivation from revenue equivalence: the losers-pay
auction has exactly one strictly increasing symmetric equilibrium with nonnegative bids,
`β(x) = (∫₀ˣ y g(y) dy) / (1 - F(x)^{N-1})` for `x ∈ [0, ω)`. -/
theorem problem_3_2_a [Nontrivial ι] (D : ValueDist) (β : ℝ → ℝ) :
    IsIncreasingEq (losersPay ι) D β ↔
      Set.EqOn β (losersPayBid D (Fintype.card ι)) (halfSupport D.ω) := by
  refine ⟨fun h x hx => ?_, fun h =>
    (problem_3_2_a_isEq D).congr losersPay_isMeasurable h.symm⟩
  have i : ι := Classical.arbitrary ι
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := increasingEq_payment losersPay_isMeasurable h i hx
  rw [losersPay_paysAtMostBid.payment_zero losersPay_isMeasurable h i, zero_add,
    losersPay_payment_eq h.strictMono (h.sold 0 (zero_mem_half D.ω_pos)) i hx] at h1
  rw [losersPayBid, eq_div_iff (one_sub_F_pow_pos D (by omega) hx).ne', mul_comm, h1]
  rfl

/-- If `ω` is finite, a bidder with value `ω` has no optimal bid in this equilibrium. -/
theorem problem_3_2_top [Nontrivial ι] (D : ValueDist) {w : ℝ} (hw : D.ω = w) (i : ι) (b : ℝ) :
    ∃ b', (losersPay ι).interimPayoff (fun _ => D.law)
        (fun _ => losersPayBid D (Fintype.card ι)) i w b <
      (losersPay ι).interimPayoff (fun _ => D.law)
        (fun _ => losersPayBid D (Fintype.card ι)) i w b' :=
  losersPay_paysAtMostBid.no_optimal_at_top losersPay_isMeasurable rfl hw
    (losersPayBid_strictMonoOn D Fintype.one_lt_card) (losersPayBid_zero D _).ge
    (losersPayBid_continuousOn D Fintype.one_lt_card)
    (fun i _ hz => losersPayBid_payment D i hz) (losersPayBid_unbounded D Fintype.one_lt_card) i b

/-! ### Problem 3.2 b -/

/-- For `F(x) = 1 - exp(-a x)`: `∫₀ˣ F^m = x - (1/a) ∑_{k=1}^m F(x)^k / k`. -/
theorem integral_exp_F_pow {a : ℝ} (ha : 0 < a) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (expDist a ha).F t ^ m =
      x - 1 / a * ∑ k ∈ Finset.range m, (expDist a ha).F x ^ (k + 1) / (k + 1) := by
  set F := (expDist a ha).F with hF
  have hc : Continuous F := (expDist a ha).F_continuous
  have hd : ∀ t ∈ Set.Ioo 0 x, HasDerivAt
      (fun x => x - 1 / a * ∑ k ∈ Finset.range m, F x ^ (k + 1) / ((k : ℝ) + 1)) (F t ^ m) t := by
    intro t ht
    have h0 : t ∈ openSupport (expDist a ha).ω := by
      rw [expDist_ω, openSupport_top]; exact ht.1
    have h1 : HasDerivAt F (a * (1 - F t)) t := by
      refine ((expDist a ha).hasDerivAt_F h0).congr_deriv ?_
      rw [expDist_f ha ht.1, hF, expDist_F ha ht.1.le]
      ring
    have h2 : HasDerivAt (fun x => ∑ k ∈ Finset.range m, F x ^ (k + 1) / ((k : ℝ) + 1))
        (∑ k ∈ Finset.range m, F t ^ k * (a * (1 - F t))) t := by
      refine HasDerivAt.fun_sum fun k _ => ((h1.pow (k + 1)).div_const _).congr_deriv ?_
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    refine ((hasDerivAt_id t).sub (h2.const_mul (1 / a))).congr_deriv ?_
    rw [← Finset.sum_mul]
    have h3 := geom_sum_mul_neg (F t) m
    have : (1 : ℝ) / a * ((∑ k ∈ Finset.range m, F t ^ k) * (a * (1 - F t))) =
        (∑ k ∈ Finset.range m, F t ^ k) * (1 - F t) := by field_simp
    rw [this, h3]
    ring
  have hF0 : F 0 = 0 := (expDist a ha).F_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (by fun_prop) hd ((hc.pow m).intervalIntegrable _ _)]
  simp [hF0]

/-- **Problem 3.2 b** (Krishna, p. 34), the bid in closed form: for `F(x) = 1 - exp(-a x)` and `N ≥
2` bidders, `β(x) = (1/a) (∑_{k=1}^{N-1} F(x)^k / k) / (1 - F(x)^{N-1}) - x`. -/
theorem losersPayBid_exponential {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    losersPayBid (expDist a ha) N x =
      1 / a * (∑ k ∈ Finset.range (N - 1), (1 - Real.exp (-(a * x))) ^ (k + 1) / (k + 1)) /
        (1 - (1 - Real.exp (-(a * x))) ^ (N - 1)) - x := by
  have hx' : x ∈ halfSupport (expDist a ha).ω := by rw [expDist_ω, halfSupport_top]; exact hx
  have h1 := (one_sub_F_pow_pos (expDist a ha) (show N - 1 ≠ 0 by omega) hx').ne'
  have h2 : (expDist a ha).F x = 1 - Real.exp (-(a * x)) := by rw [expDist_F ha hx]
  rw [losersPayBid, allPayBid, envPay, integral_exp_F_pow ha _ hx, ← h2, eq_sub_iff_add_eq,
    div_add' _ _ _ h1]
  congr 1
  ring

/-- **Problem 3.2 b** (Krishna, p. 34): if the values are distributed according to
`F(x) = 1 - exp(-a x)`, the symmetric equilibrium of the losers-pay auction with `N ≥ 2` bidders is

`β(x) = (1/a) (∑_{k=1}^{N-1} F(x)^k / k) / (1 - F(x)^{N-1}) - x`,

at all values `x ≥ 0`. For `N = 2` it is `β(x) = (exp(a x) - 1 - a x) / a`. -/
theorem problem_3_2_b [Nontrivial ι] {a : ℝ} (ha : 0 < a) :
    ((losersPay ι).IsSymmetricEq (expDist a ha) fun x =>
      1 / a * (∑ k ∈ Finset.range (Fintype.card ι - 1),
          (1 - Real.exp (-(a * x))) ^ (k + 1) / (k + 1)) /
        (1 - (1 - Real.exp (-(a * x))) ^ (Fintype.card ι - 1)) - x) ∧
      (Fintype.card ι = 2 → (losersPay ι).IsSymmetricEq (expDist a ha) fun x =>
        (Real.exp (a * x) - 1 - a * x) / a) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  constructor
  · rw [← symmetricEqBelow_iff_of_top (expDist_ω a ha)]
    refine ((problem_3_2_a_isEq _).congr losersPay_isMeasurable fun x hx => ?_).isEq
    exact losersPayBid_exponential ha hN hx.1
  · intro h2
    rw [← symmetricEqBelow_iff_of_top (expDist_ω a ha)]
    refine ((problem_3_2_a_isEq _).congr losersPay_isMeasurable fun x hx => ?_).isEq
    rw [losersPayBid_exponential ha hN hx.1, h2, Real.exp_neg]
    have := Real.exp_pos (a * x)
    simp
    field_simp

end Krishna.RevenueEquivalence
