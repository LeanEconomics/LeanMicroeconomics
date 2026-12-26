import KrishnaFoundations.Distributions
import KrishnaPrivateValues.SymmetricModel
import KrishnaPrivateValues.HighestRivalValue
import KrishnaPrivateValues.FirstPriceExamples
import KrishnaPrivateValues.SecondPrice
import KrishnaPrivateValues.FirstPrice
import KrishnaFoundations.OrderStatisticsDensities
import KrishnaFoundations.StochasticOrderExamples
import KrishnaFoundations.HazardRates
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Incentive compatibility pins down payments

The analytic core of Krishna, *Auction Theory*, §3.1 (p. 28), without auctions. A bidder who behaves
as if his value were `z` wins with probability `P z` and expects to pay `m z`. If behaving according
to the true value is optimal at every value, then

`m x = m 0 + x P(x) - ∫₀ˣ P(t) dt`.

The book differentiates `m`. Here nothing is assumed about `m` or `P` beyond optimality: `P` turns
out to be nondecreasing, and the formula follows from the two inequalities between any two values.

* `envelope_formula`: the integral formula for the profit.
* `envelope_payment`: the formula for the payment.
* `envelope_optimal`: conversely, if `P` is nondecreasing and the payments are given by the formula,
  then the true value is optimal.
* `halfSupport ω`: the values `[0, ω)`, that is, all values except possibly the highest one, which
  has probability zero. When `ω = ∞` this is the whole support.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations

/-- The values `[0, ω)`: the support without its upper end. -/
def halfSupport (ω : EReal) : Set ℝ := {x : ℝ | 0 ≤ x ∧ (x : EReal) < ω}

theorem halfSupport_top : halfSupport ⊤ = Set.Ici 0 := by
  ext x; simp [halfSupport, EReal.coe_lt_top]

theorem halfSupport_coe (w : ℝ) : halfSupport (w : EReal) = Set.Ico 0 w := by
  ext x; simp [halfSupport]

theorem halfSupport_subset_closed (ω : EReal) : halfSupport ω ⊆ closedSupport ω :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

theorem openSupport_subset_half (ω : EReal) : openSupport ω ⊆ halfSupport ω :=
  fun _ hx => ⟨hx.1.le, hx.2⟩

theorem halfSupport_eq_closed : halfSupport ⊤ = closedSupport ⊤ := by
  rw [halfSupport_top, closedSupport_top]

theorem zero_mem_half {ω : EReal} (h : 0 < ω) : (0 : ℝ) ∈ halfSupport ω :=
  ⟨le_rfl, by simpa using h⟩

/-- Values between `0` and a value in `[0, ω)` are in `[0, ω)`. -/
theorem half_of_le {ω : EReal} {x y : ℝ} (hx : x ∈ halfSupport ω) (h0 : 0 ≤ y) (h : y ≤ x) :
    y ∈ halfSupport ω :=
  ⟨h0, (EReal.coe_le_coe_iff.2 h).trans_lt hx.2⟩

theorem open_of_half {ω : EReal} {x : ℝ} (hx : x ∈ halfSupport ω) (h0 : 0 < x) :
    x ∈ openSupport ω := ⟨h0, hx.2⟩

/-- If the profit increments between any two points are at least `P(x) (y - x)`, then `P` is
nondecreasing. -/
theorem envelope_monotoneOn {P U : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, P x * (y - x) ≤ U y - U x) : MonotoneOn P S := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := h x hx y hy
    have h2 := h y hy x hx
    exact le_of_mul_le_mul_right (by linarith) (sub_pos.2 hlt)

/-- **The envelope formula.** If `P(x) (y - x) ≤ U(y) - U(x)` for all `x, y ∈ [a, b]`, then
`U(b) - U(a) = ∫ₐᵇ P`. Neither continuity nor differentiability is assumed. -/
theorem envelope_formula {P U : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, P x * (y - x) ≤ U y - U x) :
    U b - U a = ∫ t in a..b, P t := by
  have hP : MonotoneOn P (Set.Icc a b) := envelope_monotoneOn h
  have hi : ∀ c ∈ Set.Icc a b, ∀ d ∈ Set.Icc a b, IntervalIntegrable P volume c d :=
    fun c hc d hd => (hP.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.2 hab
  set W : ℝ → ℝ := fun y => U y - ∫ t in a..y, P t with hW
  have hbound : ∀ c ∈ Set.Icc a b, ∀ d ∈ Set.Icc a b, c ≤ d →
      |W d - W c| ≤ (P d - P c) * (d - c) := by
    intro c hc d hd hcd
    have h1 := h c hc d hd
    have h2 := h d hd c hc
    have hsub : ∀ t ∈ Set.Icc c d, t ∈ Set.Icc a b := fun t ht =>
      ⟨hc.1.trans ht.1, ht.2.trans hd.2⟩
    have h3 := intervalIntegral.integral_mono_on hcd
      (intervalIntegrable_const (μ := volume) (c := P c)) (hi c hc d hd)
      fun t ht => hP hc (hsub t ht) ht.1
    have h4 := intervalIntegral.integral_mono_on hcd (hi c hc d hd)
      (intervalIntegrable_const (μ := volume) (c := P d)) fun t ht => hP (hsub t ht) hd ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hi a ha c hc) (hi c hc d hd)
    simp only [hW]
    rw [abs_le]
    constructor <;> nlinarith
  have hmain : ∀ n : ℕ, 0 < n → |W b - W a| ≤ (b - a) * (P b - P a) / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set p : ℕ → ℝ := fun k => a + k * ((b - a) / n) with hp
    have hd : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn'.le
    have hstep : ∀ k, p (k + 1) - p k = (b - a) / n := fun k => by
      simp only [hp]; push_cast; ring
    have hpn : p n = b := by simp only [hp]; field_simp; ring
    have hp0 : p 0 = a := by simp [hp]
    have hpm : ∀ k ≤ n, p k ∈ Set.Icc a b := fun k hk => by
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      rw [← hpn]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' hd)
    have h1 : W b - W a = ∑ k ∈ Finset.range n, (W (p (k + 1)) - W (p k)) := by
      rw [Finset.sum_range_sub fun k => W (p k), hpn, hp0]
    have h2 : P b - P a = ∑ k ∈ Finset.range n, (P (p (k + 1)) - P (p k)) := by
      rw [Finset.sum_range_sub fun k => P (p k), hpn, hp0]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range n, |W (p (k + 1)) - W (p k)|
        ≤ ∑ k ∈ Finset.range n, (P (p (k + 1)) - P (p k)) * ((b - a) / n) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          have := hbound _ (hpm k hk'.le) _ (hpm (k + 1) hk') (by linarith [hstep k])
          rwa [hstep k] at this
      _ = (b - a) * (P b - P a) / n := by rw [← Finset.sum_mul, ← h2]; ring
  have hlim : Tendsto (fun n : ℕ => (b - a) * (P b - P a) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h0 := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hmain)
  have h1 := abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
  simp only [hW, intervalIntegral.integral_same, sub_zero] at h1
  linarith

/-- The payment `x P(x) - ∫₀ˣ P(t) dt` that goes with the winning probability `P` when the lowest
type pays nothing. If `P` has a density `p` this is `∫₀ˣ y p(y) dy`. -/
noncomputable def envPay (P : ℝ → ℝ) (x : ℝ) : ℝ := x * P x - ∫ t in (0 : ℝ)..x, P t

theorem envPay_zero (P : ℝ → ℝ) : envPay P 0 = 0 := by simp [envPay]

/-- **Payments are determined by the winning probabilities** (Krishna, p. 28), without assuming that
the payments are differentiable. If a bidder with value `x ∈ [0, ω)` does best to behave as a bidder
with value `x`, among all `z ∈ [0, ω)`, then `m(x) = m(0) + x P(x) - ∫₀ˣ P`. -/
theorem envelope_payment {P m : ℝ → ℝ} {ω : EReal}
    (h : ∀ x ∈ halfSupport ω, ∀ z ∈ halfSupport ω, P z * x - m z ≤ P x * x - m x) {x : ℝ}
    (hx : x ∈ halfSupport ω) : m x = m 0 + envPay P x := by
  have hmem : ∀ y ∈ Set.Icc 0 x, y ∈ halfSupport ω := fun y hy => half_of_le hx hy.1 hy.2
  have h1 := envelope_formula (P := P) (U := fun y => P y * y - m y) hx.1 fun y hy z hz => by
    have := h z (hmem z hz) y (hmem y hy)
    linarith
  simp only [mul_zero, zero_sub] at h1
  unfold envPay
  linarith

/-- Under the same hypothesis the winning probability is nondecreasing on `[0, ω)`. -/
theorem envelope_winning_mono {P m : ℝ → ℝ} {ω : EReal}
    (h : ∀ x ∈ halfSupport ω, ∀ z ∈ halfSupport ω, P z * x - m z ≤ P x * x - m x) :
    MonotoneOn P (halfSupport ω) :=
  envelope_monotoneOn (U := fun y => P y * y - m y) fun y hy z hz => by
    have := h z hz y hy
    linarith

/-- For a nondecreasing `P`: `x (P(y) - P(x)) ≤ m(y) - m(x) ≤ y (P(y) - P(x))` for the payments
`m = envPay P` and `0 ≤ x ≤ y`. -/
theorem envPay_increment {P : ℝ → ℝ} {S : Set ℝ} (hP : MonotoneOn P S) {x y : ℝ}
    (hS : Set.Icc 0 y ⊆ S) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (P y - P x) ≤ envPay P y - envPay P x ∧ envPay P y - envPay P x ≤ y * (P y - P x) := by
  have hm : ∀ t ∈ Set.Icc 0 y, t ∈ S := fun t ht => hS ht
  have hi : ∀ c ∈ Set.Icc 0 y, ∀ d ∈ Set.Icc 0 y, IntervalIntegrable P volume c d :=
    fun c hc d hd => (hP.mono ((Set.uIcc_subset_Icc hc hd).trans hS)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Set.Icc 0 y := ⟨le_rfl, hx.trans hxy⟩
  have hx' : x ∈ Set.Icc 0 y := ⟨hx, hxy⟩
  have hy' : y ∈ Set.Icc 0 y := ⟨hx.trans hxy, le_rfl⟩
  have h3 := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (μ := volume) (c := P x)) (hi x hx' y hy')
    fun t ht => hP (hm x hx') (hm t ⟨hx.trans ht.1, ht.2⟩) ht.1
  have h4 := intervalIntegral.integral_mono_on hxy (hi x hx' y hy')
    (intervalIntegrable_const (μ := volume) (c := P y))
    fun t ht => hP (hm t ⟨hx.trans ht.1, ht.2⟩) (hm y hy') ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi 0 h0 x hx') (hi x hx' y hy')
  unfold envPay
  constructor <;> nlinarith

/-- **The converse** (Krishna, p. 30, "for the same reasons as in Proposition 2.2"): with a
nondecreasing `P` and the payments `envPay P`, behaving according to one's value is optimal. -/
theorem envelope_optimal {P : ℝ → ℝ} {S : Set ℝ} (hP : MonotoneOn P S) {x z : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hSx : Set.Icc 0 x ⊆ S) (hSz : Set.Icc 0 z ⊆ S) :
    P z * x - envPay P z ≤ P x * x - envPay P x := by
  rcases le_total x z with h | h
  · have := (envPay_increment hP hSz hx h).1
    linarith
  · have := (envPay_increment hP hSx hz h).2
    linarith

/-- The payments are nondecreasing and nonnegative. -/
theorem envPay_mono {P : ℝ → ℝ} {S : Set ℝ} (hP : MonotoneOn P S) {x y : ℝ}
    (hS : Set.Icc 0 y ⊆ S) (hx : 0 ≤ x) (hxy : x ≤ y) : envPay P x ≤ envPay P y := by
  have h1 := (envPay_increment hP hS hx hxy).1
  have h2 := hP (hS ⟨hx, hxy⟩) (hS ⟨hx.trans hxy, le_rfl⟩) hxy
  have := mul_nonneg hx (sub_nonneg.2 h2)
  linarith

theorem envPay_nonneg {P : ℝ → ℝ} {S : Set ℝ} (hP : MonotoneOn P S) {x : ℝ}
    (hS : Set.Icc 0 x ⊆ S) (hx : 0 ≤ x) : 0 ≤ envPay P x := by
  have := envPay_mono hP hS le_rfl hx
  rwa [envPay_zero] at this

/-- The payments are strictly increasing if `P` is. -/
theorem envPay_strictMono {P : ℝ → ℝ} {S : Set ℝ} (hP : StrictMonoOn P S) {x y : ℝ}
    (hS : Set.Icc 0 y ⊆ S) (hx : 0 ≤ x) (hxy : x < y) : envPay P x < envPay P y := by
  have hm : (x + y) / 2 ∈ Set.Icc 0 y := ⟨by linarith, by linarith⟩
  have h1 := envPay_mono hP.monotoneOn ((Set.Icc_subset_Icc_right hm.2).trans hS) hx
    (show x ≤ (x + y) / 2 by linarith)
  have h2 := (envPay_increment hP.monotoneOn hS hm.1 hm.2).1
  have h3 := hP (hS hm) (hS ⟨hx.trans hxy.le, le_rfl⟩) (show (x + y) / 2 < y by linarith)
  have := mul_pos (show 0 < (x + y) / 2 by linarith) (sub_pos.2 h3)
  linarith

/-- If `P` has the integrable derivative `p`, the payment is `∫₀ˣ y p(y) dy` (Krishna, (3.2)). -/
theorem envPay_eq_integral {P p : ℝ → ℝ} (hc : Continuous P) {x : ℝ} (hx : 0 ≤ x) {s : Set ℝ}
    (hs : s.Countable) (hd : ∀ y ∈ Set.Ioo 0 x \ s, HasDerivAt P (p y) y)
    (hi : IntervalIntegrable p volume 0 x) : ∫ y in (0 : ℝ)..x, y * p y = envPay P x := by
  have hc' : Continuous (envPay P) :=
    (continuous_id.mul hc).sub (intervalIntegral.continuous_primitive
      (fun a b => hc.intervalIntegrable a b) 0)
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (envPay P)
    (fun y => y * p y) hx hs hc'.continuousOn (fun y hy => ?_)
    (hi.continuousOn_mul continuousOn_id)
  · rw [h, envPay_zero, sub_zero]
  · have h2 := (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
    exact (((hasDerivAt_id y).mul (hd y hy)).sub h2).congr_deriv (by simp only [id_eq]; ring)

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Standard auctions and their increasing equilibria

Krishna, *Auction Theory*, §3.1 (pp. 27-28). A standard auction is a `Format` of the project
`KrishnaPrivateValues`: the highest bidder gets the object, and what winners and losers pay is any
function of the bids.

* `IsStandardRule`: the property of allocation rules that defines standard auctions;
  `claim_3_a` shows that every `Format` has it, `claim_3_lottery` that a lottery does not.
* `IsSymmetricEqBelow A D β`: `β(x)` is optimal, against all bids, at every value `x ∈ [0, ω)`.
  This is the equilibrium notion of the chapter. It leaves out only the value `ω` when `ω` is
  finite, which has probability zero. In several auctions of this chapter bids are unbounded as
  `x → ω`, and a bidder with value `ω` would have no optimal bid. An equilibrium in the sense of
  Chapter 2 is one in this sense, and for `ω = ∞` the two notions agree.
* `IsIncreasingEq A D β`: an equilibrium that is strictly increasing, in which every bid reaches the
  reserve price, and in which the expected payments exist.
* `PaysAtMostBid A`: nobody pays more than what he bid, and nobody is paid. All formats of the
  chapter have this property. It guarantees that expected payments exist.
* `optimal_of_envPay`: a sufficient condition for an equilibrium in terms of winning probabilities
  and expected payments. It is used for every auction of this chapter.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Standard allocation rules, and the lottery -/

omit [Fintype ι] [DecidableEq ι] in
/-- An allocation rule gives the probability `q b i` that bidder `i` gets the object at the bids
`b`. It is **standard** (Krishna, p. 27) if only a highest bidder can get the object. Bids are
nonnegative. -/
def IsStandardRule (q : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∀ i, 0 < q b i → ∀ j, b j ≤ b i

omit [DecidableEq ι] in
/-- **p. 27** (Krishna): in a `Format` with any reserve price the object goes to a highest bidder,
so it is a standard auction. In particular first-price and second-price auctions are. -/
theorem claim_3_a (r : ℝ) : IsStandardRule fun (b : ι → ℝ) i => winProb r b i :=
  fun _ _ _ hi j => (mem_winners.1 (winProb_pos_iff.1 hi)).2 j

omit [DecidableEq ι] in
/-- **p. 27** (Krishna): in a lottery a bidder wins with probability equal to the ratio of his bid
to the sum of all bids. -/
noncomputable def lotteryProb (b : ι → ℝ) (i : ι) : ℝ := b i / ∑ j, b j

omit [DecidableEq ι] in
/-- The lottery is an allocation rule: the probabilities are nonnegative and add up to one if some
bid is positive. -/
theorem lotteryProb_sum {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (h : ∃ j, 0 < b j) :
    (∀ i, 0 ≤ lotteryProb b i) ∧ ∑ i, lotteryProb b i = 1 := by
  obtain ⟨j, hj⟩ := h
  have hs : 0 < ∑ j, b j := Finset.sum_pos' (fun j _ => hb j) ⟨j, Finset.mem_univ j, hj⟩
  refine ⟨fun i => div_nonneg (hb i) hs.le, ?_⟩
  simp only [lotteryProb]
  rw [← Finset.sum_div, div_self hs.ne']

omit [DecidableEq ι] in
/-- **p. 27** (Krishna): a lottery with at least two bidders is not a standard auction. A bidder who
bids a positive amount wins with positive probability even if somebody else bids more. -/
theorem claim_3_lottery [Nontrivial ι] :
    ¬ IsStandardRule (lotteryProb : (ι → ℝ) → ι → ℝ) ∧
      ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∀ i j, 0 < b i → b i < b j → 0 < lotteryProb b i := by
  have h2 : ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∀ i j, 0 < b i → b i < b j → 0 < lotteryProb b i :=
    fun b hb i _ hi _ => div_pos hi
      (Finset.sum_pos' (fun j _ => hb j) ⟨i, Finset.mem_univ i, hi⟩)
  classical
  refine ⟨fun h => ?_, h2⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  set b : ι → ℝ := fun k => if k = i then 1 else 2 with hbd
  have hb : ∀ k, 0 ≤ b k := fun k => by simp only [hbd]; split_ifs <;> norm_num
  have hbi : b i = 1 := by simp [hbd]
  have hbj : b j = 2 := by simp [hbd, hij.symm]
  have := h b hb i (h2 b hb i j (by rw [hbi]; norm_num) (by rw [hbi, hbj]; norm_num)) j
  rw [hbi, hbj] at this
  norm_num at this

/-! ### Winning probabilities of a strategy that is increasing on `[0, ω)` -/

/-- A strategy that is increasing on `[0, ω)` is measurable for the law of the values. -/
theorem half_aemeasurable {D : ValueDist} {β : ℝ → ℝ} (hβ : MonotoneOn β (halfSupport D.ω)) :
    AEMeasurable β D.law := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := D.law) (measurableSet_openSupport D.ω)
    (hβ.mono (openSupport_subset_half D.ω))
  rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport] at h

/-- No bid is made with positive probability. -/
theorem half_law_eq_zero {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    (b : ℝ) : D.law {y | β y = b} = 0 := by
  have := D.noAtoms_law
  have hs : ({y | β y = b} ∩ openSupport D.ω).Subsingleton := fun y hy z hz =>
    hβ.injOn (openSupport_subset_half _ hy.2) (openSupport_subset_half _ hz.2)
      (hy.1.trans hz.1.symm)
  refine measure_mono_null (t := ({y | β y = b} ∩ openSupport D.ω) ∪ (openSupport D.ω)ᶜ)
    (fun y hy => ?_) (measure_union_null (hs.measure_zero D.law) D.ae_mem_openSupport)
  by_cases h : y ∈ openSupport D.ω
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

/-- `Prob[β(X) < β(z)] = F(z)` for `z ∈ [0, ω)`. -/
theorem half_law_lt {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω)) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) : D.law.real {y | β y < β z} = D.F z := by
  rw [← D.law_real_Iio z]
  refine measureReal_congr ?_
  filter_upwards [D.ae_mem_openSupport] with y hy
  exact propext (hβ.lt_iff_lt (openSupport_subset_half _ hy) hz)

/-- If the others follow `β`, a bid `b ≥ r` wins with probability `Prob[β(X) < b]^{N-1}`. -/
theorem half_winChance' {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {b : ℝ} (hr : r ≤ b) :
    winChance r (fun _ => D.law) (fun _ => β) i b =
      D.law.real {y | β y < b} ^ (Fintype.card ι - 1) := by
  have := D.isProbabilityMeasure_law
  rw [winChance_eq_prod (fun _ => half_aemeasurable hβ.monotoneOn) hr
    fun _ _ => half_law_eq_zero hβ _]
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **p. 28** (Krishna): the bid `β(z)` wins with probability `G(z) = F(z)^{N-1}`. -/
theorem half_winChance {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ halfSupport D.ω)
    (hr : r ≤ β z) :
    winChance r (fun _ => D.law) (fun _ => β) i (β z) = D.F z ^ (Fintype.card ι - 1) := by
  rw [half_winChance' hβ i hr, half_law_lt hβ hz]

theorem winChance_nonneg' (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) :
    0 ≤ winChance r μ β i b := integral_nonneg fun _ => winProb_nonneg _ _ _

theorem winChance_le_one' (r : ℝ) (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) :
    winChance r (fun _ => D.law) (fun _ => β) i b ≤ 1 := by
  have := D.isProbabilityMeasure_law
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := 1)
    (Eventually.of_forall fun y => ?_)).trans (by simp))
  rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
  exact winProb_le_one _ _ _

/-- A bid below the bids of all positive values never wins if there is a rival. -/
theorem winChance_low [Nontrivial ι] {r : ℝ} {D : ValueDist} {β : ℝ → ℝ} (i : ι) {b : ℝ}
    (hb : ∀ y ∈ openSupport D.ω, b < β y) :
    winChance r (fun _ => D.law) (fun _ => β) i b = 0 := by
  have := D.isProbabilityMeasure_law
  obtain ⟨j, hj⟩ := exists_ne i
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_pi_of_ae (μ := fun _ : ι => D.law) (j := j) D.ae_mem_openSupport] with y hy
  refine winProb_of_lt (j := j) ?_
  rw [Function.update_self, Function.update_of_ne hj]
  exact hb _ hy

/-! ### Optimality from winning probabilities and payments -/

/-- A bid is `β(z)` for some `z ∈ (0, ω)`, or below all these bids, or above all of them. -/
theorem bid_cover {ω : EReal} {β : ℝ → ℝ} (hc : ContinuousOn β (openSupport ω)) (b : ℝ) :
    (∃ z ∈ openSupport ω, β z = b) ∨ (∀ y ∈ openSupport ω, b < β y) ∨
      ∀ y ∈ openSupport ω, β y < b := by
  by_cases h1 : ∀ y ∈ openSupport ω, b < β y
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∀ y ∈ openSupport ω, β y < b
  · exact Or.inr (Or.inr h2)
  push Not at h1 h2
  obtain ⟨y, hy, hyb⟩ := h1
  obtain ⟨z, hz, hzb⟩ := h2
  have := (openSupport_convex ω).isPreconnected.intermediate_value hy hz hc ⟨hyb, hzb⟩
  exact Or.inl this

/-- **Sufficient condition for an equilibrium.** Let `W b` and `M b` be the winning probability and
the expected payment at the bid `b`. Suppose that on the bids `β(z)`, `z ∈ [0, ω)`, they equal
`P(z)` and `envPay P z` for a nondecreasing `P` with limit `1` at `ω`; that low bids win at most
with probability `P(0)` and do not have a negative cost; and that bids above the range of `β` cost
at least as much as the bids in the range. Then `β(x)` is optimal against every bid. -/
theorem optimal_of_envPay {ω : EReal} (hω : 0 < ω) {P W M β : ℝ → ℝ} {r : ℝ}
    (hP : MonotoneOn P (halfSupport ω)) (hlim : Tendsto P (upperEnd ω) (𝓝 1))
    (hc : ContinuousOn β (openSupport ω)) (hW : ∀ z ∈ halfSupport ω, W (β z) = P z)
    (hM : ∀ z ∈ halfSupport ω, M (β z) = envPay P z) (hW1 : ∀ b, W b ≤ 1)
    (hlow : ∀ b, (b < r ∨ ∀ y ∈ openSupport ω, b < β y) → W b ≤ P 0 ∧ 0 ≤ M b)
    (hhigh : ∀ b, r ≤ b → (∀ y ∈ openSupport ω, β y < b) → ∀ z ∈ halfSupport ω,
      envPay P z ≤ M b)
    {x : ℝ} (hx : x ∈ halfSupport ω) (b : ℝ) : W b * x - M b ≤ W (β x) * x - M (β x) := by
  have hsub : ∀ z ∈ halfSupport ω, Set.Icc 0 z ⊆ halfSupport ω := fun z hz y hy =>
    half_of_le hz hy.1 hy.2
  have key : ∀ z ∈ halfSupport ω, P z * x - envPay P z ≤ P x * x - envPay P x := fun z hz =>
    envelope_optimal hP hx.1 hz.1 (hsub x hx) (hsub z hz)
  rw [hW x hx, hM x hx]
  have hlow' : (b < r ∨ ∀ y ∈ openSupport ω, b < β y) →
      W b * x - M b ≤ P x * x - envPay P x := fun h => by
    obtain ⟨h1, h2⟩ := hlow b h
    have h3 := key 0 (zero_mem_half hω)
    rw [envPay_zero] at h3
    have := mul_le_mul_of_nonneg_right h1 hx.1
    linarith
  rcases lt_or_ge b r with hr | hr
  · exact hlow' (Or.inl hr)
  rcases bid_cover hc b with ⟨z, hz, rfl⟩ | h | h
  · have hz' := openSupport_subset_half _ hz
    rw [hW z hz', hM z hz']
    exact key z hz'
  · exact hlow' (Or.inr h)
  · have := upperEnd_neBot hω
    have hl : Tendsto (fun z => P x * x - envPay P x + (1 - P z) * x) (upperEnd ω)
        (𝓝 (P x * x - envPay P x)) := by
      simpa using ((hlim.const_sub 1).mul_const x).const_add (P x * x - envPay P x)
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_upperEnd (x := 0) (by simpa using hω)] with z hz
    have hz' : z ∈ halfSupport ω := ⟨hz.1.le, hz.2⟩
    have h1 := key z hz'
    have h2 := hhigh b hr h z hz'
    have h3 := mul_le_mul_of_nonneg_right (hW1 b) hx.1
    linarith

/-- If `ω` is finite, `P` is strictly increasing and the bids `β(z)` are unbounded, then **a bidder
with value `ω` has no optimal bid**: every bid is beaten by a higher one. This is why equilibrium is
required at the values below `ω` only. -/
theorem no_optimal_at_top {w : ℝ} (hw : 0 < w) {P W M β : ℝ → ℝ} {r : ℝ}
    (hP : StrictMonoOn P (halfSupport (w : EReal)))
    (hc : ContinuousOn β (openSupport (w : EReal)))
    (hW : ∀ z ∈ halfSupport (w : EReal), W (β z) = P z)
    (hM : ∀ z ∈ halfSupport (w : EReal), M (β z) = envPay P z)
    (hlow : ∀ b, (b < r ∨ ∀ y ∈ openSupport (w : EReal), b < β y) → W b ≤ P 0 ∧ 0 ≤ M b)
    (hunb : ∀ b, ∃ y ∈ openSupport (w : EReal), b ≤ β y) (b : ℝ) :
    ∃ b', W b * w - M b < W b' * w - M b' := by
  have hsub : ∀ z ∈ halfSupport (w : EReal), Set.Icc 0 z ⊆ halfSupport (w : EReal) :=
    fun z hz y hy => half_of_le hz hy.1 hy.2
  have key : ∀ z ∈ halfSupport (w : EReal), ∃ b', P z * w - envPay P z < W b' * w - M b' := by
    intro z hz
    have hzw : z < w := EReal.coe_lt_coe_iff.1 hz.2
    have hz' : (z + w) / 2 ∈ halfSupport (w : EReal) :=
      ⟨by linarith [hz.1], EReal.coe_lt_coe_iff.2 (by linarith)⟩
    refine ⟨β ((z + w) / 2), ?_⟩
    rw [hW _ hz', hM _ hz']
    have h1 := (envPay_increment hP.monotoneOn (hsub _ hz') hz.1
      (show z ≤ (z + w) / 2 by linarith)).2
    have h2 := hP hz hz' (by linarith)
    have := mul_pos (show 0 < w - (z + w) / 2 by linarith) (sub_pos.2 h2)
    linarith
  have h0 : (0 : ℝ) ∈ halfSupport (w : EReal) := ⟨le_rfl, by exact_mod_cast hw⟩
  have hlow' : (b < r ∨ ∀ y ∈ openSupport (w : EReal), b < β y) →
      ∃ b', W b * w - M b < W b' * w - M b' := fun h => by
    obtain ⟨h1, h2⟩ := hlow b h
    obtain ⟨b', hb'⟩ := key 0 h0
    rw [envPay_zero] at hb'
    exact ⟨b', by linarith [mul_le_mul_of_nonneg_right h1 hw.le]⟩
  rcases bid_cover hc b with ⟨z, hz, rfl⟩ | h | h
  · have hz' := openSupport_subset_half _ hz
    rw [hW z hz', hM z hz']
    exact key z hz'
  · exact hlow' (Or.inr h)
  · obtain ⟨y, hy, hle⟩ := hunb b
    exact absurd (h y hy) (not_lt.2 hle)

/-! ### Equilibrium at the values below `ω` -/

variable (A : Format ι)

/-- **Symmetric equilibrium** at the values `x ∈ [0, ω)`: if all others follow `β`, the bid `β(x)`
is optimal against *all* bids for every value `x ∈ [0, ω)`, in the Bayesian game of the auction with
independent draws from `D`. -/
def IsSymmetricEqBelow (D : ValueDist) (β : ℝ → ℝ) : Prop :=
  (A.game (iidSignals ι D)).IsBNEOn (fun _ => halfSupport D.ω) fun _ => β

variable {A}

/-- The equilibrium condition in terms of the expected payoff as an integral over the others'
values. -/
theorem isSymmetricEqBelow_iff (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) :
    IsSymmetricEqBelow A D β ↔ ∀ i, ∀ x ∈ halfSupport D.ω, ∀ b,
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) := by
  have := D.isProbabilityMeasure_law
  have h : ∀ i x b, (A.game (iidSignals ι D)).interim (fun _ => β) i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := fun i x b =>
    Format.interim_eq_interimPayoff hA (fun _ => hβ) i x b
  simp only [IsSymmetricEqBelow, IncompleteGame.IsBNEOn, h]

/-- An equilibrium in the sense of Chapter 2, at all values in `[0, ω]`, is one at the values below
`ω`. -/
theorem symmetricEq_below {D : ValueDist} {β : ℝ → ℝ} (h : A.IsSymmetricEq D β) :
    IsSymmetricEqBelow A D β :=
  fun i x hx b => h i x (halfSupport_subset_closed _ hx) b

/-- For `ω = ∞` the two notions of equilibrium agree. -/
theorem symmetricEqBelow_iff_of_top {D : ValueDist} (hω : D.ω = ⊤) {β : ℝ → ℝ} :
    IsSymmetricEqBelow A D β ↔ A.IsSymmetricEq D β := by
  unfold IsSymmetricEqBelow Format.IsSymmetricEq
  rw [hω, halfSupport_eq_closed]

/-- In general the difference is a set of values of probability zero, so an equilibrium at the
values below `ω` is optimal ex ante for every bidder whenever expected payoffs exist. -/
theorem symmetricEqBelow_exAnte {D : ValueDist} {β : ℝ → ℝ} (h : IsSymmetricEqBelow A D β)
    (hint : ∀ i, Integrable (fun x : ι → ℝ => A.payoff (fun j => β (x j)) i (x i))
      (Measure.pi fun _ => D.law)) :
    (A.game (iidSignals ι D)).IsExAnteEq fun _ => β := by
  have := D.isProbabilityMeasure_law
  refine IncompleteGame.equation_F_2_on _ h (fun i => ?_) hint
  change ∀ᵐ t ∂((Measure.pi fun _ : ι => D.law).map fun x => x i), t ∈ halfSupport D.ω
  rw [(measurePreserving_eval (fun _ : ι => D.law) i).map_eq]
  exact D.ae_mem_openSupport.mono fun x hx => openSupport_subset_half _ hx

/-! ### Payments between zero and the bid -/

omit [DecidableEq ι] in
variable (A) in
/-- Nobody pays more than his bid, and nobody is paid. A bid below `0` stands for staying out and
costs nothing. The payment of a winner only matters at bids at which he can win. -/
structure PaysAtMostBid : Prop where
  win : ∀ b i, i ∈ winners A.reserve b → A.payWin b i ∈ Set.Icc 0 (max (b i) 0)
  lose : ∀ b i, A.payLose b i ∈ Set.Icc 0 (max (b i) 0)

omit [DecidableEq ι] in
theorem PaysAtMostBid.payment (h : PaysAtMostBid A) (b : ι → ℝ) (i : ι) :
    A.payment b i ∈ Set.Icc 0 (max (b i) 0) := by
  have hl := h.lose b i
  have h0 := winProb_nonneg A.reserve b i
  have h1 := winProb_le_one A.reserve b i
  unfold Format.payment
  by_cases hi : i ∈ winners A.reserve b
  · have hw := h.win b i hi
    constructor
    · exact add_nonneg (mul_nonneg h0 hw.1) (mul_nonneg (sub_nonneg.2 h1) hl.1)
    · have h2 := mul_le_mul_of_nonneg_left hw.2 h0
      have h3 := mul_le_mul_of_nonneg_left hl.2 (sub_nonneg.2 h1)
      linarith
  · rw [winProb_of_notMem hi, zero_mul, zero_add, sub_zero, one_mul]
    exact hl

/-- The payments of a bidder are integrable, whatever strategies the others use. -/
theorem PaysAtMostBid.integrable (h : PaysAtMostBid A) (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (i : ι) (b : ℝ) :
    Integrable (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i b) i)
      (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  refine Format.integrable_payment hA (μ := fun _ => D.law) (β := fun _ => β) (fun _ => hβ) i b
    (C := max b 0) fun a ha => ?_
  have := h.payment a i
  rw [abs_of_nonneg this.1, ← ha]
  exact this.2

theorem PaysAtMostBid.interim_nonneg (h : PaysAtMostBid A) (D : ValueDist) (β : ℝ → ℝ) (i : ι)
    (b : ℝ) : 0 ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b :=
  integral_nonneg fun _ => (h.payment _ i).1

/-- A bid of `0` or less costs nothing. -/
theorem PaysAtMostBid.interim_nonpos_bid (h : PaysAtMostBid A) (D : ValueDist) (β : ℝ → ℝ) (i : ι)
    {b : ℝ} (hb : b ≤ 0) : A.interimPayment (fun _ => D.law) (fun _ => β) i b = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have := h.payment (Function.update (fun j => β (y j)) i b) i
  rw [Function.update_self, max_eq_right hb] at this
  exact le_antisymm this.2 this.1

/-! ### Increasing equilibria -/

variable (A) in
/-- The equilibria of **Proposition 3.1** (Krishna, p. 28): a symmetric equilibrium `β` that is
strictly increasing. Two things that the book leaves implicit are part of the definition. The
object is always sold, that is, the bids reach the reserve price if there is one; and the expected
payments in equilibrium exist. -/
structure IsIncreasingEq (D : ValueDist) (β : ℝ → ℝ) : Prop where
  isEq : IsSymmetricEqBelow A D β
  strictMono : StrictMonoOn β (halfSupport D.ω)
  sold : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x
  integrable : ∀ i, ∀ x ∈ halfSupport D.ω,
    Integrable (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i (β x)) i)
      (Measure.pi fun _ => D.law)

/-- Being an increasing equilibrium depends only on the strategy on `[0, ω)`. -/
theorem IsIncreasingEq.congr (hA : A.IsMeasurable) {D : ValueDist} {β β' : ℝ → ℝ}
    (h : IsIncreasingEq A D β) (heq : Set.EqOn β β' (halfSupport D.ω)) :
    IsIncreasingEq A D β' := by
  have := D.isProbabilityMeasure_law
  have hs : StrictMonoOn β' (halfSupport D.ω) := h.strictMono.congr heq
  have hae : ∀ᵐ t ∂D.law, β t = β' t :=
    D.ae_mem_openSupport.mono fun x hx => heq (openSupport_subset_half _ hx)
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, β (y j) = β' (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
  have hpay : ∀ (i : ι) x b, A.interimPayoff (fun _ => D.law) (fun _ => β') i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := fun i x b =>
    integral_congr_ae (hall.mono fun y hy => by simp only [hy])
  refine ⟨(isSymmetricEqBelow_iff hA (half_aemeasurable hs.monotoneOn)).2 fun i x hx b => ?_, hs,
    fun x hx => (h.sold x hx).trans_eq (heq hx), fun i x hx => ?_⟩
  · rw [hpay, hpay, ← heq hx]
    exact (isSymmetricEqBelow_iff hA (half_aemeasurable h.strictMono.monotoneOn)).1 h.isEq i x hx b
  · refine (h.integrable i x hx).congr (hall.mono fun y hy => ?_)
    simp only [hy, heq hx]

/-- **p. 28** (Krishna): the expected payoff `G(z) x - m(z)` of a bidder with value `x` who bids
`β(z)`. The payment `m(z)` does not depend on `x`. -/
theorem claim_3_b {D : ValueDist} {β : ℝ → ℝ} (h : IsIncreasingEq A D β) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
      D.F z ^ (Fintype.card ι - 1) * x -
        A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) := by
  have := D.isProbabilityMeasure_law
  rw [Format.interimPayoff_eq (fun _ => half_aemeasurable h.strictMono.monotoneOn)
    (h.integrable i z hz), half_winChance h.strictMono i hz (h.sold z hz)]

/-- An equilibrium with payments between zero and the bid is an increasing equilibrium in the sense
of the definition if it is strictly increasing and its bids reach the reserve price. -/
theorem PaysAtMostBid.isIncreasingEq (hp : PaysAtMostBid A) (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (h : IsSymmetricEqBelow A D β) (hβ : StrictMonoOn β (halfSupport D.ω))
    (hs : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x) : IsIncreasingEq A D β :=
  ⟨h, hβ, hs, fun i x _ => hp.integrable hA (half_aemeasurable hβ.monotoneOn) i (β x)⟩

/-- If nobody pays more than his bid and nobody is paid, a bidder with value `0` pays nothing in
equilibrium: he could bid `0`. So the condition `m(0) = 0` of Proposition 3.1 is automatic. -/
theorem PaysAtMostBid.payment_zero (hp : PaysAtMostBid A) (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (h : IsIncreasingEq A D β) (i : ι) :
    A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0 := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have h1 := (isSymmetricEqBelow_iff hA hm).1 h.isEq i 0 (zero_mem_half D.ω_pos) 0
  rw [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _),
    Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _),
    hp.interim_nonpos_bid D β i le_rfl, mul_zero, mul_zero] at h1
  exact le_antisymm (by linarith) (hp.interim_nonneg D β i _)

/-- `F^m` is nondecreasing, and strictly increasing on the support if `m ≥ 1`. -/
theorem F_pow_mono (D : ValueDist) (m : ℕ) : Monotone fun y => D.F y ^ m := fun a _ hab =>
  pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _

theorem F_pow_strictMonoOn (D : ValueDist) {m : ℕ} (hm : m ≠ 0) :
    StrictMonoOn (fun y => D.F y ^ m) (halfSupport D.ω) := fun a ha _ hb hab =>
  pow_lt_pow_left₀ (D.F_strictMonoOn (halfSupport_subset_closed _ ha)
    (halfSupport_subset_closed _ hb) hab) (D.F_nonneg a) hm

/-- **Verification of an equilibrium** in a format without a reserve price in which nobody pays more
than his bid: it is enough that the expected payments at the bids `β(z)` are those of
revenue equivalence, and that bids above the range of `β` cost at least as much as those in the
range. -/
theorem PaysAtMostBid.eq_of_payment [Nontrivial ι] (hp : PaysAtMostBid A) (hA : A.IsMeasurable)
    (hr : A.reserve = 0) {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    (h0 : 0 ≤ β 0) (hc : ContinuousOn β (openSupport D.ω))
    (hpay : ∀ i, ∀ z ∈ halfSupport D.ω, A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z)
    (hhigh : ∀ i b, 0 ≤ b → (∀ y ∈ openSupport D.ω, β y < b) → ∀ z ∈ halfSupport D.ω,
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z ≤
        A.interimPayment (fun _ => D.law) (fun _ => β) i b) : IsIncreasingEq A D β := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable hβ.monotoneOn
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hz := zero_mem_half D.ω_pos
  have hs : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x := fun x hx => by
    rw [hr]; exact h0.trans (hβ.monotoneOn hz hx hx.1)
  refine hp.isIncreasingEq hA ((isSymmetricEqBelow_iff hA hm).2 fun i x hx b => ?_) hβ hs
  rw [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _),
    Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _)]
  refine optimal_of_envPay (P := fun y => D.F y ^ (Fintype.card ι - 1))
    (W := winChance A.reserve (fun _ => D.law) (fun _ => β) i)
    (M := A.interimPayment (fun _ => D.law) (fun _ => β) i) (r := 0) D.ω_pos
    ((F_pow_mono D _).monotoneOn _) (by simpa using D.F_tendsto_upperEnd.pow _) hc
    (fun z hz => half_winChance hβ i hz (hs z hz)) (hpay i)
    (winChance_le_one' _ D β i) (fun b hb => ⟨?_, hp.interim_nonneg D β i b⟩)
    (fun b hb h => hhigh i b hb h) hx b
  rcases hb with hb | hb
  · rw [winChance_of_lt_reserve _ _ i (by rwa [hr])]
    exact pow_nonneg (D.F_nonneg 0) _
  · rw [winChance_low i hb]
    exact pow_nonneg (D.F_nonneg 0) _

/-- In such an equilibrium with unbounded bids and a finite `ω`, a bidder with value `ω` has no
optimal bid. -/
theorem PaysAtMostBid.no_optimal_at_top [Nontrivial ι] (hp : PaysAtMostBid A)
    (hA : A.IsMeasurable) (hr : A.reserve = 0) {D : ValueDist} {w : ℝ} (hw : D.ω = w) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (hc : ContinuousOn β (openSupport D.ω))
    (hpay : ∀ i, ∀ z ∈ halfSupport D.ω, A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z)
    (hunb : ∀ b, ∃ y ∈ openSupport D.ω, b ≤ β y) (i : ι) (b : ℝ) :
    ∃ b', A.interimPayoff (fun _ => D.law) (fun _ => β) i w b <
      A.interimPayoff (fun _ => D.law) (fun _ => β) i w b' := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable hβ.monotoneOn
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hz := zero_mem_half D.ω_pos
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  have hs : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x := fun x hx => by
    rw [hr]; exact h0.trans (hβ.monotoneOn hz hx hx.1)
  simp only [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _)]
  refine Krishna.RevenueEquivalence.no_optimal_at_top (β := β)
    (P := fun y => D.F y ^ (Fintype.card ι - 1))
    (W := winChance A.reserve (fun _ => D.law) (fun _ => β) i)
    (M := A.interimPayment (fun _ => D.law) (fun _ => β) i) (r := 0) hw0
    (hw ▸ F_pow_strictMonoOn D hN) (hw ▸ hc)
    (fun z hz => half_winChance hβ i (hw ▸ hz) (hs z (hw ▸ hz))) (fun z hz => hpay i z (hw ▸ hz))
    (fun b hb => ⟨?_, hp.interim_nonneg D β i _⟩) (hw ▸ hunb) b
  rw [← hw] at hb
  rcases hb with hb | hb
  · rw [winChance_of_lt_reserve _ _ i (by rwa [hr])]
    exact pow_nonneg (D.F_nonneg 0) _
  · rw [winChance_low i hb]
    exact pow_nonneg (D.F_nonneg 0) _

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The revenue equivalence principle

Krishna, *Auction Theory*, §3.1 (pp. 27-29).

* `equation_3_2`: in an increasing equilibrium of any standard auction in which a bidder with value
  `0` expects to pay nothing, `m(x) = ∫₀ˣ y g(y) dy = G(x) E[Y₁ | Y₁ < x]` for `x ∈ [0, ω)`. The
  proof does not differentiate `m`; `equation_3_1` is the derivative as a consequence.
* `proposition_3_1`: all these equilibria give the same expected revenue, `N E[m(X)]`.
* `proposition_3_1_finite_mean`: if nobody pays more than his bid and nobody is paid, and values
  have a finite mean, the existence of the expectations and `m(0) = 0` need not be assumed.
* `firstPrice_isIncreasingEq`, `secondPrice_isIncreasingEq`: the hypotheses can be met.
* `example_3_1`: uniform values.
* `proposition_3_1_reserve_false`, `proposition_3_1_weakly_false`: the conclusion fails if the
  object may remain unsold, or if the strategy is only nondecreasing.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The equilibrium payments -/

/-- `∫₀ˣ y g(y) dy = x G(x) - ∫₀ˣ G(y) dy`, where `G = F^m` and `g` is its density. -/
theorem envPay_F_pow (D : ValueDist) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ m) x = ∫ y in (0 : ℝ)..x, y * highestPDF D m y := by
  have h := (highestDist D m hm).integral_id_mul_f hx
  simp only [highestDist_F] at h
  exact h.symm

/-- `x G(x) - ∫₀ˣ G(y) dy = G(x) E[Y₁ | Y₁ < x]`, where `Y₁` is the highest of `N - 1` values. -/
theorem envPay_eq_bid (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ (N - 1)) x = D.F x ^ (N - 1) * firstPriceBid D N x :=
  (firstPriceBid_F_mul D hN hx).symm

variable {A B : Format ι} {D : ValueDist} {β β' : ℝ → ℝ}

/-- The equilibrium condition for the bids in the range of `β`:
`G(z) x - m(z) ≤ G(x) x - m(x)`. -/
theorem increasingEq_condition (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι) {x z : ℝ}
    (hx : x ∈ halfSupport D.ω) (hz : z ∈ halfSupport D.ω) :
    D.F z ^ (Fintype.card ι - 1) * x - A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) ≤
      D.F x ^ (Fintype.card ι - 1) * x -
        A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) := by
  have h1 := (isSymmetricEqBelow_iff hA (half_aemeasurable h.strictMono.monotoneOn)).1 h.isEq i x
    hx (β z)
  rwa [claim_3_b h i x hz, claim_3_b h i x hx] at h1

/-- Expected payments in an increasing equilibrium of a standard auction, whatever the payment of a
bidder with value `0`: `m(x) = m(0) + x G(x) - ∫₀ˣ G`. -/
theorem increasingEq_payment (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) +
        envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x :=
  envelope_payment (P := fun y => D.F y ^ (Fintype.card ι - 1))
    (m := fun z => A.interimPayment (fun _ => D.law) (fun _ => β) i (β z))
    (fun _ hx _ hz => increasingEq_condition hA h i hx hz) hx

/-- **(3.2)** (Krishna, p. 28). In an increasing equilibrium of a standard auction in which a bidder
with value `0` expects to pay `0`, the expected payment of a bidder with value `x ∈ [0, ω)` is

`m(x) = ∫₀ˣ y g(y) dy = G(x) E[Y₁ | Y₁ < x]`,

where `g` is the density of `Y₁`, the highest of the other `N - 1` values. The right-hand side is
written with the strategy (2.4), `β^I(x) = E[Y₁ | Y₁ < x]`. -/
theorem equation_3_2 [Nontrivial ι] (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι)
    (h0 : A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
        ∫ y in (0 : ℝ)..x, y * highestPDF D (Fintype.card ι - 1) y ∧
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
        D.F x ^ (Fintype.card ι - 1) * firstPriceBid D (Fintype.card ι) x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := increasingEq_payment hA h i hx
  rw [h0, zero_add] at h1
  exact ⟨h1.trans (envPay_F_pow D (by omega) hx.1), h1.trans (envPay_eq_bid D hN hx.1)⟩

/-- **(3.1)** (Krishna, p. 28): `m'(y) = g(y) y` at every `y ∈ (0, ω)`. The differentiability of
`m`, which the book assumes, is part of the conclusion, and `m(0) = 0` is not needed. -/
theorem equation_3_1 [Nontrivial ι] (hA : A.IsMeasurable) (h : IsIncreasingEq A D β) (i : ι)
    {y : ℝ} (hy : y ∈ openSupport D.ω) :
    HasDerivAt (fun x => A.interimPayment (fun _ => D.law) (fun _ => β) i (β x))
      (highestPDF D (Fintype.card ι - 1) y * y) y := by
  have hc : Continuous fun y => D.F y ^ (Fintype.card ι - 1) := D.F_continuous.pow _
  have h1 : HasDerivAt (fun x => A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) +
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x)
      (highestPDF D (Fintype.card ι - 1) y * y) y := by
    have h2 := ((hasDerivAt_id y).mul (hasDerivAt_F_pow D (Fintype.card ι - 1) hy)).sub
      (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
    exact (h2.congr_deriv (by simp only [id_eq]; ring)).const_add _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openSupport D.ω).mem_nhds hy] with x hx
  exact increasingEq_payment hA h i (openSupport_subset_half _ hx)

/-! ### Expected revenue -/

/-- `x G(x) - ∫₀ˣ G ≤ x` for `x ≥ 0`: nobody expects to pay more than his value. -/
theorem envPay_F_pow_mem (D : ValueDist) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ m) x ∈ Set.Icc 0 x := by
  refine ⟨envPay_nonneg ((F_pow_mono D m).monotoneOn Set.univ) (Set.subset_univ _) hx, ?_⟩
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..x, D.F t ^ m :=
    intervalIntegral.integral_nonneg hx fun t _ => pow_nonneg (D.F_nonneg t) _
  have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := m) (D.F_nonneg x) (D.F_le_one x)) hx
  unfold envPay
  linarith

/-- The payments of a bidder are integrable ex ante if they are nonnegative and his interim expected
payments are bounded by an integrable function of his value. -/
theorem integrable_exAnte (hA : A.IsMeasurable) (hβ : AEMeasurable β D.law) (i : ι)
    (hnn : ∀ b, 0 ≤ A.payment b i) {γ : ℝ → ℝ} (hγ : Integrable γ D.law)
    (hint : ∀ᵐ x ∂D.law, Integrable
      (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i (β x)) i)
      (Measure.pi fun _ => D.law))
    (hle : ∀ᵐ x ∂D.law, A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) ≤ γ x) :
    Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  set β' : ℝ → ℝ := hβ.mk β
  have hm' : Measurable β' := hβ.measurable_mk
  have hae : ∀ᵐ t ∂D.law, β t = β' t := hβ.ae_eq_mk
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, β (y j) = β' (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
  have hh : Measurable fun y : ι → ℝ => A.payment (fun j => β' (y j)) i :=
    (hA.payment i).comp (measurable_pi_iff.2 fun j => hm'.comp (measurable_pi_apply j))
  have h1 : (fun y : ι → ℝ => A.payment (fun j => β' (y j)) i) =ᵐ[Measure.pi fun _ : ι => D.law]
      fun y => A.payment (fun j => β (y j)) i := by
    filter_upwards [hall] with y hy
    simp only [hy]
  refine Integrable.congr ⟨hh.aestronglyMeasurable, ?_⟩ h1
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => hnn _)]
  have h2 := (isPosterior_indepPost (fun _ : ι => D.law) i).average
  rw [(measurePreserving_eval (fun _ : ι => D.law) i).map_eq] at h2
  have h3 : ∫⁻ y : ι → ℝ, ENNReal.ofReal (A.payment (fun j => β' (y j)) i)
      ∂(Measure.pi fun _ => D.law) ≤ ∫⁻ x, ENNReal.ofReal (γ x) ∂D.law := by
    conv_lhs => rw [← h2]
    rw [Measure.lintegral_bind (indepPost _ i).aemeasurable hh.ennreal_ofReal.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hae, hint, hle] with t ht hi hl
    rw [indepPost_apply, lintegral_map hh.ennreal_ofReal measurable_update_left]
    have h4 : (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i (β t)) i)
        =ᵐ[Measure.pi fun _ : ι => D.law]
          fun y => A.payment (fun j => β' (Function.update y i t j)) i := by
      filter_upwards [hall] with y hy
      have : (fun j => β' (Function.update y i t j)) =
          Function.update (fun j => β (y j)) i (β t) := by
        funext j
        by_cases h : j = i
        · subst h; simp [ht]
        · rw [Function.update_of_ne h, Function.update_of_ne h, hy j]
      rw [this]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.congr h4) (Eventually.of_forall fun y => hnn _),
      ← integral_congr_ae h4]
    exact ENNReal.ofReal_le_ofReal hl
  exact h3.trans_lt hγ.lintegral_lt_top

/-- **Proposition 3.1**, the common value of the revenue: `E[R] = N E[m(X)]` with
`m(x) = x G(x) - ∫₀ˣ G`. -/
theorem proposition_3_1_revenue (hA : A.IsMeasurable) (h : IsIncreasingEq A D β)
    (h0 : ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0)
    (hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law)) :
    A.expRevenue (fun _ => D.law) (fun _ => β) =
      Fintype.card ι * ∫ x, envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x ∂D.law := by
  have := D.isProbabilityMeasure_law
  rw [Format.expRevenue_eq_sum hA (fun _ => half_aemeasurable h.strictMono.monotoneOn) hint]
  have h1 : ∀ i, ∫ x, A.interimPayment (fun _ => D.law) (fun _ => β) i (β x) ∂D.law =
      ∫ x, envPay (fun y => D.F y ^ (Fintype.card ι - 1)) x ∂D.law := fun i => by
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_openSupport] with x hx
    rw [increasingEq_payment hA h i (openSupport_subset_half _ hx), h0 i, zero_add]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Proposition 3.1** (Krishna, p. 28), the revenue equivalence principle. The values are
independent draws from one distribution and the bidders are risk neutral. Let `β` and `β'` be
symmetric equilibria of two standard auctions `A` and `B` which are strictly increasing, in which
the object is always sold, and in which a bidder with value `0` expects to pay `0`. Then the
expected revenues are the same.

The expected payments are assumed to exist, for every value (part of `IsIncreasingEq`) and ex ante.
Nothing is assumed about their differentiability, or that of the strategies. The auctions need not
be anonymous, payments may be negative, and `ω` may be infinite. -/
theorem proposition_3_1 (hA : A.IsMeasurable) (hB : B.IsMeasurable)
    (h : IsIncreasingEq A D β) (h' : IsIncreasingEq B D β')
    (h0 : ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0)
    (h0' : ∀ i, B.interimPayment (fun _ => D.law) (fun _ => β') i (β' 0) = 0)
    (hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law))
    (hint' : ∀ i, Integrable (fun y : ι → ℝ => B.payment (fun j => β' (y j)) i)
      (Measure.pi fun _ => D.law)) :
    A.expRevenue (fun _ => D.law) (fun _ => β) = B.expRevenue (fun _ => D.law) fun _ => β' := by
  rw [proposition_3_1_revenue hA h h0 hint, proposition_3_1_revenue hB h' h0' hint']

/-- If nobody pays more than his bid, nobody is paid, and the values have a finite mean, then the
payments in an increasing equilibrium are integrable ex ante. -/
theorem PaysAtMostBid.integrable_exAnte (hp : PaysAtMostBid A) (hA : A.IsMeasurable)
    (h : IsIncreasingEq A D β) (hD : Integrable (fun x => x) D.law) (i : ι) :
    Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law) := by
  have hm := half_aemeasurable h.strictMono.monotoneOn
  refine Krishna.RevenueEquivalence.integrable_exAnte hA hm i (fun b => (hp.payment b i).1) hD
    (Eventually.of_forall fun x => hp.integrable hA hm i _) ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  rw [increasingEq_payment hA h i (openSupport_subset_half _ hx), hp.payment_zero hA h i, zero_add]
  exact (envPay_F_pow_mem D _ hx.1.le).2

/-- **Proposition 3.1** when nobody pays more than his bid and nobody is paid, as in all auctions of
this chapter, and the values have a finite mean (the assumption of §2.1): any two strictly
increasing symmetric equilibria in which the object is always sold give the same expected revenue.
The expectations exist and `m(0) = 0` holds automatically. -/
theorem proposition_3_1_finite_mean (hD : Integrable (fun x => x) D.law) (hA : A.IsMeasurable)
    (hB : B.IsMeasurable) (hp : PaysAtMostBid A) (hp' : PaysAtMostBid B)
    (h : IsIncreasingEq A D β) (h' : IsIncreasingEq B D β') :
    A.expRevenue (fun _ => D.law) (fun _ => β) = B.expRevenue (fun _ => D.law) fun _ => β' :=
  proposition_3_1 hA hB h h' (hp.payment_zero hA h) (hp'.payment_zero hB h')
    (hp.integrable_exAnte hA h hD) (hp'.integrable_exAnte hB h' hD)

/-! ### First-price and second-price auctions -/

omit [DecidableEq ι] in
theorem firstPrice_paysAtMostBid : PaysAtMostBid (firstPrice ι 0) where
  win _ _ hi := ⟨(mem_winners.1 hi).1, le_max_left _ _⟩
  lose _ _ := ⟨le_rfl, le_max_right _ _⟩

theorem secondPrice_paysAtMostBid [Nontrivial ι] : PaysAtMostBid (secondPrice ι 0) where
  win _ _ hi := ⟨le_max_left _ _, max_le (le_max_right _ _)
    ((highestRival_le_of_mem_winners hi).trans (le_max_left _ _))⟩
  lose _ _ := ⟨le_rfl, le_max_right _ _⟩

/-- The equilibrium of the first-price auction satisfies the hypotheses of Proposition 3.1. -/
theorem firstPrice_isIncreasingEq [Nontrivial ι] (D : ValueDist) :
    IsIncreasingEq (firstPrice ι 0) D (firstPriceBid D (Fintype.card ι)) :=
  firstPrice_paysAtMostBid.isIncreasingEq (firstPrice_isMeasurable 0)
    (symmetricEq_below (proposition_2_2 D))
    ((firstPriceBid_strictMonoOn D Fintype.one_lt_card).mono (halfSupport_subset_closed _))
    fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x

/-- The equilibrium of the second-price auction satisfies the hypotheses of Proposition 3.1. -/
theorem secondPrice_isIncreasingEq [Nontrivial ι] (D : ValueDist) :
    IsIncreasingEq (secondPrice ι 0) D fun x => x :=
  secondPrice_paysAtMostBid.isIncreasingEq (secondPrice_isMeasurable 0)
    (symmetricEq_below (proposition_2_1_symmetricEq 0 D)) (fun _ _ _ _ h => h) fun _ hx => hx.1

/-- The equality of the revenues of the first-price and the second-price auction (Proposition 2.3),
as a case of revenue equivalence. -/
theorem claim_3_first_second [Nontrivial ι] (hD : Integrable (fun x => x) D.law) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D (Fintype.card ι)) =
      (secondPrice ι 0).expRevenue (fun _ => D.law) fun _ x => x :=
  proposition_3_1_finite_mean hD (firstPrice_isMeasurable 0) (secondPrice_isMeasurable 0)
    firstPrice_paysAtMostBid secondPrice_paysAtMostBid (firstPrice_isIncreasingEq D)
    (secondPrice_isIncreasingEq D)

/-! ### Example 3.1 -/

/-- `x G(x) - ∫₀ˣ G = (N-1)/N x^N` for uniform values on `[0, 1]`. -/
theorem envPay_uniform {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    envPay (fun y => (uniformDist 1 one_pos).F y ^ (N - 1)) x = ((N : ℝ) - 1) / N * x ^ N := by
  rw [envPay_eq_bid _ hN hx.1, example_2_1_bid hN hx, (example_2_1_F hx N).2]
  have h3 : x ^ N = x ^ (N - 1) * x := by rw [← pow_succ]; congr 1; omega
  rw [h3]; ring

/-- `E[(N-1)/N X^N] = (N-1) / (N (N+1))` for uniform `X`. -/
theorem integral_envPay_uniform {N : ℕ} (hN : 2 ≤ N) :
    ∫ x, envPay (fun y => (uniformDist 1 one_pos).F y ^ (N - 1)) x ∂(uniformDist 1 one_pos).law =
      ((N : ℝ) - 1) / (N * (N + 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [ValueDist.integral_law_openSupport, uniformDist_ω, openSupport_coe,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => ((N : ℝ) - 1) / N * x ^ N)
      (fun x hx => by
        simp only [ValueDist.uniformDist_f one_pos hx, envPay_uniform hN ⟨hx.1.le, hx.2.le⟩]
        ring),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  field_simp

/-- **Example 3.1** (Krishna, p. 29). Values are uniformly distributed on `[0, 1]`. In every
increasing equilibrium of a standard auction with `m(0) = 0`,

`m(x) = (N-1)/N x^N`, `E[m(X)] = (N-1) / (N (N+1))` and `E[R] = (N-1)/(N+1)`. -/
theorem example_3_1 [Nontrivial ι] (hA : A.IsMeasurable)
    (h : IsIncreasingEq A (uniformDist 1 one_pos) β)
    (h0 : ∀ i, A.interimPayment (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) i (β 0) = 0)
    (hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => β (y j)) i)
      (Measure.pi fun _ => (uniformDist 1 one_pos).law)) :
    (∀ i, ∀ x ∈ Set.Ico (0 : ℝ) 1,
        A.interimPayment (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) i (β x) =
          ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * x ^ Fintype.card ι) ∧
      (∀ i, ∫ x, A.interimPayment (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) i (β x)
          ∂(uniformDist 1 one_pos).law =
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι * (Fintype.card ι + 1))) ∧
      A.expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ => β) =
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hN1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨fun i x hx => ?_, fun i => ?_, ?_⟩
  · have hx' : x ∈ halfSupport (uniformDist 1 one_pos).ω := by
      rw [uniformDist_ω, halfSupport_coe]; exact hx
    rw [increasingEq_payment hA h i hx', h0 i, zero_add, envPay_uniform hN ⟨hx.1, hx.2.le⟩]
  · rw [← integral_envPay_uniform hN]
    refine integral_congr_ae ?_
    filter_upwards [(uniformDist 1 one_pos).ae_mem_openSupport] with x hx
    rw [increasingEq_payment hA h i (openSupport_subset_half _ hx), h0 i, zero_add]
  · rw [proposition_3_1_revenue hA h h0 hint, integral_envPay_uniform hN]
    field_simp

/-- Example 3.1 for the second-price auction, which satisfies all the hypotheses:
`E[R] = (N-1)/(N+1)`. -/
theorem example_3_1_secondPrice [Nontrivial ι] :
    (secondPrice ι 0).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) := by
  have hD : Integrable (fun x => x) (uniformDist 1 one_pos).law :=
    integrable_id_of_finite _ (by rw [uniformDist_ω]; exact EReal.coe_lt_top 1)
  have h := secondPrice_isIncreasingEq (ι := ι) (uniformDist 1 one_pos)
  have hm := secondPrice_isMeasurable (ι := ι) 0
  have hp := secondPrice_paysAtMostBid (ι := ι)
  have h0 := hp.payment_zero hm h
  have hi := hp.integrable_exAnte hm h hD
  have h1 := (example_3_1 hm h h0 hi).2.2
  exact h1

/-! ### The hypotheses that the book leaves implicit -/

/-- **The object must be sold.** In the second-price auction with reserve price `2` and uniform
values on `[0, 1]`, bidding one's value is a symmetric, strictly increasing equilibrium, and a
bidder with value `0` pays nothing, but the revenue is `0` and not `(N-1)/(N+1)`. So
Proposition 3.1 fails for auctions with a reserve price, although the highest bidder is the only one
who can get the object. -/
theorem proposition_3_1_reserve_false [Nontrivial ι] :
    IsSymmetricEqBelow (secondPrice ι 2) (uniformDist 1 one_pos) (fun x => x) ∧
      StrictMonoOn (fun x : ℝ => x) (halfSupport (uniformDist 1 one_pos).ω) ∧
      (∀ i, (secondPrice ι 2).interimPayment (fun _ => (uniformDist 1 one_pos).law)
        (fun _ x => x) i 0 = 0) ∧
      (secondPrice ι 2).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) ≠
        (secondPrice ι 0).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) := by
  have := (uniformDist 1 one_pos).isProbabilityMeasure_law
  refine ⟨symmetricEq_below (proposition_2_1_symmetricEq 2 _), fun _ _ _ _ h => h, fun i => ?_,
    ?_⟩
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    simp only [secondPrice_payment]
    rw [winProb_of_lt_reserve (by rw [Function.update_self]; norm_num), zero_mul]
    rfl
  · have h0 : (secondPrice ι 2).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ x => x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => (uniformDist 1 one_pos).law), ∀ j, y j < 1 :=
        ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => (uniformDist 1 one_pos).law)
          ((uniformDist 1 one_pos).ae_mem_openSupport.mono fun x hx => by
            rw [uniformDist_ω, openSupport_coe] at hx; exact hx.2)
      filter_upwards [hall] with y hy
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [secondPrice_payment, winProb_of_lt_reserve (by linarith [hy i]), zero_mul]
    rw [h0, example_3_1_secondPrice]
    have hN : (2 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card ι)
    exact (div_pos (by linarith) (by linarith)).ne

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- A standard auction with a prohibitive price for positive bids: a bidder who bids `0` or less
pays nothing, and a bidder who bids a positive amount pays `1`, win or lose. -/
noncomputable def entryFeeFormat : Format ι where
  reserve := 0
  payWin b i := if b i ≤ 0 then 0 else 1
  payLose b i := if b i ≤ 0 then 0 else 1

/-- **"Increasing" must be read as strictly increasing.** In the standard auction `entryFeeFormat`
with uniform values on `[0, 1]`, the constant strategy `β = 0` is a nondecreasing symmetric
equilibrium in which nobody pays anything and the object is always sold, by a random tie-break. The
revenue is `0` and not `(N-1)/(N+1)`. -/
theorem proposition_3_1_weakly_false [Nontrivial ι] :
    IsSymmetricEqBelow (entryFeeFormat ι) (uniformDist 1 one_pos) (fun _ => 0) ∧
      Monotone (fun _ : ℝ => (0 : ℝ)) ∧
      (∀ i, (entryFeeFormat ι).interimPayment (fun _ => (uniformDist 1 one_pos).law)
        (fun _ _ => 0) i 0 = 0) ∧
      (entryFeeFormat ι).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ _ => 0) ≠
        (secondPrice ι 0).expRevenue (fun _ => (uniformDist 1 one_pos).law) (fun _ x => x) := by
  have := (uniformDist 1 one_pos).isProbabilityMeasure_law
  have hm : (entryFeeFormat ι).IsMeasurable := by
    have h1 : ∀ i : ι, Measurable fun b : ι → ℝ => if b i ≤ 0 then (0 : ℝ) else 1 := fun i =>
      Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    exact ⟨h1, h1⟩
  have hpay : ∀ (b : ι → ℝ) i, (entryFeeFormat ι).payment b i = if b i ≤ 0 then 0 else 1 :=
    fun b i => by simp only [Format.payment, entryFeeFormat]; ring
  refine ⟨(isSymmetricEqBelow_iff hm measurable_const.aemeasurable).2 fun i x hx b => ?_,
    monotone_const, fun i => ?_, ?_⟩
  · rw [uniformDist_ω, halfSupport_coe] at hx
    have hint : ∀ b, Integrable (fun y : ι → ℝ => (entryFeeFormat ι).payment
        (Function.update (fun _ => (0 : ℝ)) i b) i)
        (Measure.pi fun _ => (uniformDist 1 one_pos).law) := fun b => integrable_const _
    have hW : ∀ b, (entryFeeFormat ι).interimPayment (fun _ => (uniformDist 1 one_pos).law)
        (fun _ _ => 0) i b = if b ≤ 0 then 0 else 1 := fun b => by
      simp only [Format.interimPayment, hpay, Function.update_self, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [Format.interimPayoff_eq (fun _ => measurable_const.aemeasurable) (hint b),
      Format.interimPayoff_eq (fun _ => measurable_const.aemeasurable) (hint 0), hW, hW]
    have h0 := winChance_nonneg' (entryFeeFormat ι).reserve
      (fun _ : ι => (uniformDist 1 one_pos).law) (fun _ _ => 0) i 0
    have h1 := winChance_le_one' (entryFeeFormat ι).reserve (uniformDist 1 one_pos)
      (fun _ => 0) i b
    have h2 := mul_nonneg h0 hx.1
    have h3 := mul_le_mul_of_nonneg_right h1 hx.1
    simp only [le_refl, ↓reduceIte, sub_zero]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [winChance_of_lt_reserve _ _ i (show b < (entryFeeFormat ι).reserve from hb)]
      simp only [hb.le, ↓reduceIte, zero_mul, sub_zero]
      exact h2
    · simp
    · simp only [not_le.2 hb, ↓reduceIte]
      linarith [hx.2]
  · simp only [Format.interimPayment, hpay, Function.update_self, le_refl, ↓reduceIte,
      integral_zero]
  · have h0 : (entryFeeFormat ι).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ _ => 0) = 0 := by
      simp only [Format.expRevenue, Format.revenueAt, hpay, le_refl, ↓reduceIte,
        Finset.sum_const_zero, integral_zero]
    rw [h0, example_3_1_secondPrice]
    have hN : (2 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card ι)
    exact (div_pos (by linarith) (by linarith)).ne

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# All-pay auctions

Krishna, *Auction Theory*, §3.2.1 (pp. 29-30). The highest bidder gets the object and everybody pays
what he bid.

* `allPay_necessary`: by revenue equivalence, a strictly increasing symmetric equilibrium can only
  be `β^AP(x) = ∫₀ˣ y g(y) dy` (`allPayBid`).
* `allPay_isSymmetricEq`: `β^AP` is a symmetric equilibrium: at every value in `[0, ω]` the bid is
  optimal against every other bid. So the increasing equilibrium exists and is unique
  (`allPay_unique`).
* `allPay_payoff_eq_firstPrice`: the comparison with the first-price auction on p. 30.
* `symmetricEq_of_below`: a criterion for optimality at the value `ω` itself.

A negative bid stands for staying out, as in the project `KrishnaPrivateValues`: it never wins and
costs nothing. Therefore the payment is `max(b, 0)`.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The value `ω` -/

/-- An increasing equilibrium at the values below `ω` is also optimal at a finite `ω` if the
strategy is strictly increasing up to `ω` and the bid `β(ω)` costs what revenue equivalence
prescribes. -/
theorem symmetricEq_of_below [Nontrivial ι] {A : Format ι} (hp : PaysAtMostBid A)
    (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ} (h : IsIncreasingEq A D β)
    (hβ : StrictMonoOn β (closedSupport D.ω))
    (htop : ∀ i, ∀ w : ℝ, D.ω = w → A.interimPayment (fun _ => D.law) (fun _ => β) i (β w) =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) w) : A.IsSymmetricEq D β := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have hbelow := (isSymmetricEqBelow_iff hA hm).1 h.isEq
  rw [Format.isSymmetricEq_iff hA hm]
  intro i x hx b
  rcases hx.2.lt_or_eq with hlt | heq
  · exact hbelow i x ⟨hx.1, hlt⟩ b
  have hz := zero_mem_half D.ω_pos
  have hx0 : 0 < x := by have := D.ω_pos; rw [← heq] at this; exact_mod_cast this
  have hr : A.reserve ≤ β x := (h.sold 0 hz).trans
    (hβ.monotoneOn (halfSupport_subset_closed _ hz) hx hx.1)
  simp only [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _)]
  rw [winChance_symmetric hβ i hx hr, htop i x heq.symm]
  have hc : Continuous fun y => D.F y ^ (Fintype.card ι - 1) := D.F_continuous.pow _
  have hcU : Continuous fun y => D.F y ^ (Fintype.card ι - 1) * y -
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) y :=
    (hc.mul continuous_id).sub ((continuous_id.mul hc).sub (intervalIntegral.continuous_primitive
      (fun a b => hc.intervalIntegrable a b) 0))
  have hcL : Continuous fun y => winChance A.reserve (fun _ : ι => D.law) (fun _ => β) i b * y -
      A.interimPayment (fun _ => D.law) (fun _ => β) i b := by fun_prop
  refine le_of_tendsto_of_tendsto (b := 𝓝[<] x) (hcL.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (hcU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hx0] with y hy
  have hy' : y ∈ halfSupport D.ω := ⟨hy.1.le, by rw [← heq]; exact EReal.coe_lt_coe_iff.2 hy.2⟩
  have h1 := hbelow i y hy' b
  simp only [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _)] at h1
  rw [half_winChance h.strictMono i hy' (h.sold y hy'), increasingEq_payment hA h i hy',
    hp.payment_zero hA h i, zero_add] at h1
  exact h1

/-! ### The auction -/

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- **The all-pay auction** (Krishna, p. 29): the highest bidder gets the object and every bidder
pays his bid, whether he wins or not. A negative bid stands for staying out and costs nothing. -/
def allPay : Format ι where
  reserve := 0
  payWin b i := max (b i) 0
  payLose b i := max (b i) 0

omit [DecidableEq ι] in
theorem allPay_payment (b : ι → ℝ) (i : ι) : (allPay ι).payment b i = max (b i) 0 := by
  simp only [Format.payment, allPay]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem allPay_isMeasurable : (allPay ι).IsMeasurable :=
  ⟨fun i => (measurable_pi_apply i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

omit [DecidableEq ι] in
theorem allPay_paysAtMostBid : PaysAtMostBid (allPay ι) :=
  ⟨fun _ _ _ => ⟨le_max_right _ _, le_rfl⟩, fun _ _ => ⟨le_max_right _ _, le_rfl⟩⟩

/-- **p. 30** (Krishna): in an all-pay auction the expected payment of a bidder equals his bid,
whatever the others do. -/
theorem claim_3_c (D : ValueDist) (β : ℝ → ℝ) (i : ι) {b : ℝ} (hb : 0 ≤ b) :
    (allPay ι).interimPayment (fun _ => D.law) (fun _ => β) i b = b := by
  have := D.isProbabilityMeasure_law
  simp only [Format.interimPayment, allPay_payment, Function.update_self, max_eq_left hb,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **p. 30** (Krishna): the strategy `β^AP(x) = ∫₀ˣ y g(y) dy`, where `g` is the density of the
highest of `N - 1` values. It is written as `x G(x) - ∫₀ˣ G(y) dy`; see `allPayBid_eq`. -/
noncomputable def allPayBid (D : ValueDist) (N : ℕ) (x : ℝ) : ℝ :=
  envPay (fun y => D.F y ^ (N - 1)) x

/-- **p. 30** (Krishna): `β^AP(x) = ∫₀ˣ y g(y) dy = G(x) β^I(x)`. -/
theorem allPayBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    allPayBid D N x = ∫ y in (0 : ℝ)..x, y * highestPDF D (N - 1) y ∧
      allPayBid D N x = D.F x ^ (N - 1) * firstPriceBid D N x :=
  ⟨envPay_F_pow D (by omega) hx, envPay_eq_bid D hN hx⟩

theorem allPayBid_zero (D : ValueDist) (N : ℕ) : allPayBid D N 0 = 0 := envPay_zero _

theorem allPayBid_nonneg (D : ValueDist) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ allPayBid D N x :=
  (envPay_F_pow_mem D _ hx).1

theorem allPayBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (allPayBid D N) (closedSupport D.ω) := by
  have hP : StrictMonoOn (fun y => D.F y ^ (N - 1)) (closedSupport D.ω) := fun a ha _ hb hab =>
    pow_lt_pow_left₀ (D.F_strictMonoOn ha hb hab) (D.F_nonneg a) (by omega)
  intro x hx y hy hxy
  exact envPay_strictMono hP (fun t ht => ⟨ht.1, (EReal.coe_le_coe_iff.2 ht.2).trans hy.2⟩) hx.1 hxy

theorem allPayBid_continuous (D : ValueDist) (N : ℕ) : Continuous (allPayBid D N) := by
  have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  exact (continuous_id.mul hc).sub (intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 0)

/-- **p. 30** (Krishna), the derivation from revenue equivalence: a strictly increasing symmetric
equilibrium of the all-pay auction with nonnegative bids must be `β^AP(x) = ∫₀ˣ y g(y) dy`. The
condition `m(0) = 0` holds automatically, since a bidder with value `0` can bid `0`. -/
theorem allPay_necessary [Nonempty ι] {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (allPay ι) D β) :
    Set.EqOn β (allPayBid D (Fintype.card ι)) (halfSupport D.ω) := by
  intro x hx
  have i : ι := Classical.arbitrary ι
  have h1 := increasingEq_payment allPay_isMeasurable h i hx
  rw [allPay_paysAtMostBid.payment_zero allPay_isMeasurable h i, zero_add,
    claim_3_c D β i (h.sold x hx)] at h1
  exact h1

/-- `β^AP` is an increasing equilibrium in the sense of Proposition 3.1. -/
theorem allPay_isIncreasingEq [Nontrivial ι] (D : ValueDist) :
    IsIncreasingEq (allPay ι) D (allPayBid D (Fintype.card ι)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine allPay_paysAtMostBid.eq_of_payment allPay_isMeasurable rfl
    ((allPayBid_strictMonoOn D hN).mono (halfSupport_subset_closed _))
    (allPayBid_zero D _).ge (allPayBid_continuous D _).continuousOn
    (fun i z hz => claim_3_c D _ i (allPayBid_nonneg D _ hz.1)) fun i b hb habove z hz => ?_
  rw [claim_3_c D _ i hb]
  rcases hz.1.eq_or_lt with h | h
  · rw [← h, envPay_zero]; exact hb
  · exact (habove z (open_of_half hz h)).le

/-- **p. 30** (Krishna): `β^AP(x) = ∫₀ˣ y g(y) dy` is a symmetric equilibrium of the all-pay
auction. For every value `x ∈ [0, ω]` the bid `β^AP(x)` maximizes the expected payoff over all bids.
-/
theorem allPay_isSymmetricEq [Nontrivial ι] (D : ValueDist) :
    (allPay ι).IsSymmetricEq D (allPayBid D (Fintype.card ι)) := by
  refine symmetricEq_of_below allPay_paysAtMostBid allPay_isMeasurable (allPay_isIncreasingEq D)
    (allPayBid_strictMonoOn D Fintype.one_lt_card) fun i w hw => ?_
  have hw0 : 0 ≤ w := by have := D.ω_pos.le; rw [hw] at this; exact_mod_cast this
  exact claim_3_c D _ i (allPayBid_nonneg D _ hw0)

/-- The all-pay auction has exactly one strictly increasing symmetric equilibrium with nonnegative
bids, up to the bid of a bidder with value `ω`. -/
theorem allPay_unique [Nontrivial ι] (D : ValueDist) (β : ℝ → ℝ) :
    IsIncreasingEq (allPay ι) D β ↔
      Set.EqOn β (allPayBid D (Fintype.card ι)) (halfSupport D.ω) :=
  ⟨allPay_necessary, fun h => (allPay_isIncreasingEq D).congr allPay_isMeasurable h.symm⟩

/-- **p. 30** (Krishna): with value `x`, the bid `β^AP(z)` yields `G(z) (x - z) + ∫₀ᶻ G(y) dy`,
which is what the bid `β^I(z)` yields in a first-price auction if the others follow `β^I`. -/
theorem allPay_payoff_eq_firstPrice [Nontrivial ι] (D : ValueDist) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (allPay ι).interimPayoff (fun _ => D.law) (fun _ => allPayBid D (Fintype.card ι)) i x
          (allPayBid D (Fintype.card ι) z) =
        D.F z ^ (Fintype.card ι - 1) * (x - z) +
          ∫ y in (0 : ℝ)..z, D.F y ^ (Fintype.card ι - 1) ∧
      (allPay ι).interimPayoff (fun _ => D.law) (fun _ => allPayBid D (Fintype.card ι)) i x
          (allPayBid D (Fintype.card ι) z) =
        (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) z) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 : (allPay ι).interimPayoff (fun _ => D.law) (fun _ => allPayBid D (Fintype.card ι)) i x
      (allPayBid D (Fintype.card ι) z) = D.F z ^ (Fintype.card ι - 1) * (x - z) +
        ∫ y in (0 : ℝ)..z, D.F y ^ (Fintype.card ι - 1) := by
    rw [claim_3_b (allPay_isIncreasingEq D) i x hz, claim_3_c D _ i (allPayBid_nonneg D _ hz.1),
      allPayBid, envPay]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, firstPrice_interimPayoff_symmetric (firstPriceBid_strictMonoOn D hN) i x
    (halfSupport_subset_closed _ hz) (firstPriceBid_nonneg D hN z),
    firstPrice_profit_eq D hN x hz.1]

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-highest value of the rivals when the highest is below `x`

Krishna, *Auction Theory*, p. 31. Let `Y₁ ≥ Y₂` be the two highest of the `N - 1` values of the
rivals, `N ≥ 3`.

* `rivalSecond_law_below`: on the event `Y₁ < x`, `Y₂` has the density
  `(N-1) (F(x) - F(y)) f₁^{(N-2)}(y)` for `y < x`. Dividing by `Prob[Y₁ < x] = F(x)^{N-1}` gives the
  conditional density of the book (`claim_3_d`).
* `rivalSecond_integral`: `E[ψ(Y₂); Y₁ < x]` as an integral against that density.
* `orderStat_comp_of_strictMonoOn`: an increasing function maps order statistics to order
  statistics.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {κ : Type*} [Fintype κ]

/-- An increasing function maps the `k`-th highest value to the `k`-th highest value. -/
theorem orderStat_comp_of_strictMonoOn {β : ℝ → ℝ} {S : Set ℝ} (hβ : MonotoneOn β S) {x : κ → ℝ}
    (hx : ∀ j, x j ∈ S) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card κ) :
    orderStat k (fun j => β (x j)) = β (orderStat k x) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderStat_eq_of_antitone e he ⟨m, by omega⟩,
    orderStat_eq_of_antitone (x := fun j => β (x j)) e
      (fun i j hij => hβ (hx _) (hx _) (he hij)) ⟨m, by omega⟩]

/-- An order statistic of independent draws is one of the draws, so it avoids null sets. -/
theorem orderStat_quasiMeasurePreserving (D : ValueDist) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card κ) :
    Measure.QuasiMeasurePreserving (orderStat k) (Measure.pi fun _ : κ => D.law) D.law := by
  classical
  have := D.isProbabilityMeasure_law
  refine ⟨measurable_orderStat k, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_orderStat k) hs]
  refine measure_mono_null (t := ⋃ j, (fun x : κ → ℝ => x j) ⁻¹' s) (fun x hx => ?_)
    (measure_iUnion_null fun j => ?_)
  · obtain ⟨j, hj⟩ := exists_orderStat_eq hk hkn x
    exact Set.mem_iUnion.2 ⟨j, by rw [Set.mem_preimage, ← hj]; exact hx⟩
  · rw [(measurePreserving_eval (fun _ : κ => D.law) j).measure_preimage hs.nullMeasurableSet, h0]

/-- The density of `Y₂` on the event `Y₁ < c`, where `Y₁ ≥ Y₂` are the two highest of `n` draws:
`n (F(c) - F(z)) f₁^{(n-1)}(z)`, which is negative for `z > c`, where it has to be read as `0`. -/
noncomputable def secondBelowPDF (D : ValueDist) (n : ℕ) (c z : ℝ) : ℝ :=
  n * (D.F c - D.F z) * highestPDF D (n - 1) z

theorem measurable_secondBelowPDF (D : ValueDist) (n : ℕ) (c : ℝ) :
    Measurable (secondBelowPDF D n c) :=
  (measurable_const.mul (measurable_const.sub D.F_continuous.measurable)).mul
    (measurable_highestPDF D _)

theorem secondBelowPDF_nonneg (D : ValueDist) (n : ℕ) {c z : ℝ} (h : z ≤ c) :
    0 ≤ secondBelowPDF D n c z :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (D.F_mono h)))
    (highestPDF_nonneg D _ z)

theorem secondBelowPDF_nonpos (D : ValueDist) (n : ℕ) {c z : ℝ} (h : c ≤ z) :
    secondBelowPDF D n c z ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.2 (D.F_mono h))) (highestPDF_nonneg D _ z)

/-- **p. 31** (Krishna): on the event `Y₁ < c`, the second-highest of `n ≥ 2` draws has the density
`n (F(c) - F(z)) f₁^{(n-1)}(z)`, `z < c`. -/
theorem rivalSecond_law_below (D : ValueDist) {n : ℕ} (hn : Fintype.card κ = n) (h2 : 2 ≤ n)
    (c : ℝ) :
    ((Measure.pi fun _ : κ => D.law).restrict {x | orderStat 1 x < c}).map (orderStat 2) =
      volume.withDensity fun z => ENNReal.ofReal (secondBelowPDF D n c z) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  refine Measure.ext fun s hs => ?_
  have hm1 := measurable_orderStat (ι := κ) 1
  have hm2 := measurable_orderStat (ι := κ) 2
  have hsc : MeasurableSet {x : κ → ℝ | orderStat 1 x < c} := hm1 measurableSet_Iio
  set g : ℝ × ℝ → ENNReal := (Set.Iio c ×ˢ s).indicator fun _ => 1 with hgdef
  have hg : Measurable g := measurable_const.indicator (measurableSet_Iio.prod hs)
  have hL := claim_C_c D (n := n - 1) (by omega)
  rw [Measure.map_apply hm2 hs, Measure.restrict_apply (hm2 hs), withDensity_apply _ hs]
  have h1 : (Measure.pi fun _ : κ => D.law) (orderStat 2 ⁻¹' s ∩ {x | orderStat 1 x < c}) =
      ∫⁻ x, g (orderStat 1 x, orderStat 2 x) ∂(Measure.pi fun _ : κ => D.law) := by
    rw [← lintegral_indicator_one ((hm2 hs).inter hsc)]
    refine lintegral_congr fun x => ?_
    by_cases h : orderStat 2 x ∈ s ∧ orderStat 1 x < c
    · rw [Set.indicator_of_mem (show x ∈ orderStat 2 ⁻¹' s ∩ {x | orderStat 1 x < c} from h),
        hgdef, Set.indicator_of_mem (show (orderStat 1 x, orderStat 2 x) ∈ Set.Iio c ×ˢ s from
          ⟨h.2, h.1⟩)]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ orderStat 2 ⁻¹' s ∩ {x | orderStat 1 x < c} from h),
        hgdef, Set.indicator_of_notMem (show (orderStat 1 x, orderStat 2 x) ∉ Set.Iio c ×ˢ s from
          fun h' => h ⟨h'.2, h'.1⟩)]
  rw [h1, lintegral_orderStat_one_two D.law hn h2 hg]
  -- exchange the order of integration
  set L := orderStatLaw D.law (n - 1) 1 with hLdef
  have hLp : IsProbabilityMeasure L := isProbabilityMeasure_orderStatLaw D.law (n - 1) 1
  have hk : Measurable fun p : ℝ × ℝ => ({p : ℝ × ℝ | p.2 < p.1}.indicator g) p :=
    hg.indicator (measurableSet_lt measurable_snd measurable_fst)
  have h3 : ∫⁻ y, ∫⁻ z in Set.Iio y, g (y, z) ∂L ∂D.law =
      ∫⁻ z, ∫⁻ y, ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z) ∂D.law ∂L := by
    rw [← lintegral_lintegral_swap (hk.aemeasurable)]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun z => ?_
    by_cases h : z < y
    · rw [Set.indicator_of_mem (show z ∈ Set.Iio y from h),
        Set.indicator_of_mem (show (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1} from h)]
    · rw [Set.indicator_of_notMem (show z ∉ Set.Iio y from h),
        Set.indicator_of_notMem (show (y, z) ∉ {p : ℝ × ℝ | p.2 < p.1} from h)]
  have h4 : ∀ z, ∫⁻ y, ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z) ∂D.law =
      s.indicator (fun z => ENNReal.ofReal (D.F c - D.F z)) z := by
    intro z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      have : (fun y => ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z)) =
          (Set.Ioo z c).indicator fun _ => 1 := by
        funext y
        by_cases hy : y ∈ Set.Ioo z c
        · rw [Set.indicator_of_mem hy,
            Set.indicator_of_mem (show (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1} from hy.1), hgdef,
            Set.indicator_of_mem (show (y, z) ∈ Set.Iio c ×ˢ s from ⟨hy.2, hz⟩)]
        · rw [Set.indicator_of_notMem hy]
          by_cases h1 : z < y
          · rw [Set.indicator_of_mem (show (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1} from h1), hgdef,
              Set.indicator_of_notMem (show (y, z) ∉ Set.Iio c ×ˢ s from fun h => hy ⟨h1, h.1⟩)]
          · rw [Set.indicator_of_notMem (show (y, z) ∉ {p : ℝ × ℝ | p.2 < p.1} from h1)]
      rw [this, lintegral_indicator_const measurableSet_Ioo, one_mul]
      rcases le_total c z with h | h
      · rw [Set.Ioo_eq_empty (not_lt.2 h), measure_empty,
          ENNReal.ofReal_of_nonpos (sub_nonpos.2 (D.F_mono h))]
      · rw [measure_congr Ioo_ae_eq_Ioc, ← ofReal_measureReal, D.law_real_Ioc h]
    · rw [Set.indicator_of_notMem hz]
      have : (fun y => ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z)) = fun _ => 0 := by
        funext y
        have hy : g (y, z) = 0 := Set.indicator_of_notMem (fun h => hz h.2) _
        by_cases h1 : (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1}
        · rw [Set.indicator_of_mem h1, hy]
        · rw [Set.indicator_of_notMem h1]
      rw [this, lintegral_zero]
  have hF : Measurable fun z => ENNReal.ofReal (D.F c - D.F z) :=
    (measurable_const.sub D.F_continuous.measurable).ennreal_ofReal
  rw [h3, lintegral_congr h4, lintegral_indicator hs, hL,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_highestPDF D _).ennreal_ofReal hF hs,
    ← lintegral_const_mul _ ((measurable_highestPDF D _).ennreal_ofReal.mul hF)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, secondBelowPDF, ENNReal.ofReal_mul' (highestPDF_nonneg D _ z),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

/-- `E[ψ(Y₂); Y₁ < c] = ∫₀ᶜ ψ(z) n (F(c) - F(z)) f₁^{(n-1)}(z) dz` for `c ≥ 0`. -/
theorem rivalSecond_integral (D : ValueDist) {n : ℕ} (hn : Fintype.card κ = n) (h2 : 2 ≤ n)
    {ψ : ℝ → ℝ} (hψ : AEMeasurable ψ D.law) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in {x : κ → ℝ | orderStat 1 x < c}, ψ (orderStat 2 x) ∂(Measure.pi fun _ => D.law) =
      ∫ z in (0 : ℝ)..c, ψ z * secondBelowPDF D n c z := by
  have hlaw := rivalSecond_law_below D hn h2 c
  have hzero : ∀ z, z ≤ 0 → highestPDF D (n - 1) z = 0 ∨ z = 0 := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact Or.inl (by rw [highestPDF, D.f_zero z (Or.inl h), mul_zero])
    · exact Or.inr h
  have hac : (volume.withDensity fun z => ENNReal.ofReal (secondBelowPDF D n c z)) ≪ D.law := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs
      (measurable_secondBelowPDF D n c).ennreal_ofReal]
    rw [ValueDist.law, withDensity_apply _ hs, setLIntegral_eq_zero_iff hs
      (orderStat_measurable_f D).ennreal_ofReal] at h0
    filter_upwards [h0] with z hz hzs
    have := hz hzs
    have hf : D.f z = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 this) (D.f_nonneg z)
    rw [secondBelowPDF, highestPDF, hf, mul_zero, mul_zero, ENNReal.ofReal_zero]
  have hψ' : AEStronglyMeasurable ψ
      (((Measure.pi fun _ : κ => D.law).restrict {x | orderStat 1 x < c}).map (orderStat 2)) := by
    rw [hlaw]; exact (hψ.mono_ac hac).aestronglyMeasurable
  rw [← integral_map (measurable_orderStat 2).aemeasurable hψ', hlaw,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_secondBelowPDF D n c).ennreal_ofReal (by simp),
    intervalIntegral.integral_of_le hc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with z hz0
  by_cases hz : z ∈ Set.Ioc 0 c
  · rw [Set.indicator_of_mem hz, ENNReal.toReal_ofReal (secondBelowPDF_nonneg D n hz.2),
      smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hz]
    have : ENNReal.ofReal (secondBelowPDF D n c z) = 0 := by
      rcases le_or_gt z 0 with h | h
      · rcases hzero z h with h' | h'
        · rw [secondBelowPDF, h', mul_zero, ENNReal.ofReal_zero]
        · exact absurd h' hz0
      · exact ENNReal.ofReal_of_nonpos (secondBelowPDF_nonpos D n
          (not_le.1 fun h' => hz ⟨h, h'⟩).le)
    rw [this, ENNReal.toReal_zero, zero_smul]

/-- **p. 31** (Krishna): the density of `Y₂` conditional on the event `Y₁ < x`,

`f₂^{(N-1)}(y | Y₁ < x) = (1 / F₁^{(N-1)}(x)) (N-1) (F(x) - F(y)) f₁^{(N-2)}(y)`,

where `Y₁` and `Y₂` are the two highest of `N - 1 ≥ 2` independent draws. The conditional law is
the prior conditioned on the event; the density is `0` for `y > x`. -/
theorem claim_3_d (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx : 0 < x) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (N - 1) => D.law)
        {y | orderStat 1 y < x}).map (orderStat 2) =
      volume.withDensity fun y => ENNReal.ofReal (1 / D.F x ^ (N - 1) *
        (((N - 1 : ℕ) : ℝ) * (D.F x - D.F y) * highestPDF D (N - 2) y)) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hne : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  have hF := D.F_pos hx
  have hP : (Measure.pi fun _ : Fin (N - 1) => D.law) {y | orderStat 1 y < x} =
      ENNReal.ofReal (D.F x ^ (N - 1)) := by
    have h1 := orderStatLaw_one_Iio D.law (m := N - 1) (by omega) x
    rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio, D.law_Iic,
      ← ENNReal.ofReal_pow (D.F_nonneg x)] at h1
    exact h1
  rw [ProbabilityTheory.cond, Measure.map_smul,
    rivalSecond_law_below D (Fintype.card_fin (N - 1)) (by omega) x, hP,
    ← withDensity_smul _ (measurable_secondBelowPDF D _ x).ennreal_ofReal]
  swap
  · exact (measurable_orderStat 2).aemeasurable
  congr 1
  funext y
  have h2 : N - 1 - 1 = N - 2 := by omega
  rw [Pi.smul_apply, smul_eq_mul, secondBelowPDF, h2,
    ENNReal.ofReal_mul (one_div_pos.2 (pow_pos hF _)).le, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos hF _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The values of the rivals of bidder `i` are independent draws from `D`. -/
theorem map_rivals (D : ValueDist) (i : ι) :
    (Measure.pi fun _ : ι => D.law).map (fun y => fun j : {j // j ≠ i} => y j) =
      Measure.pi fun _ : {j // j ≠ i} => D.law := by
  have := D.isProbabilityMeasure_law
  have h1 := (measurePreserving_own_others (fun _ : ι => D.law) i).map_eq
  have h2 : Measurable fun y : ι → ℝ => (y i, fun j : {j // j ≠ i} => y j) :=
    (measurePreserving_own_others (fun _ : ι => D.law) i).measurable
  have := congrArg (Measure.map Prod.snd) h1
  rwa [Measure.map_map measurable_snd h2, Measure.map_snd_prod, measure_univ, one_smul] at this

/-- The second-highest rival value, or bid: the second-highest among the bidders other than `i`. -/
noncomputable def secondRival (b : ι → ℝ) (i : ι) : ℝ :=
  orderStat 2 fun j : {j // j ≠ i} => b j

/-- The second-highest rival bid does not depend on one's own bid. -/
theorem secondRival_update (b : ι → ℝ) (i : ι) (a : ℝ) :
    secondRival (Function.update b i a) i = secondRival b i := by
  unfold secondRival
  congr 1
  funext j
  exact Function.update_of_ne j.2 a b

theorem measurable_secondRival (i : ι) : Measurable fun b : ι → ℝ => secondRival b i :=
  (measurable_orderStat 2).comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

/-- With at least three bidders, the second-highest rival bid is at most the highest. -/
theorem secondRival_le (h3 : 3 ≤ Fintype.card ι) (b : ι → ℝ) (i : ι) :
    secondRival b i ≤ highestRival b i :=
  orderStat_anti le_rfl (by norm_num) (by simp; omega) _

/-- `E[ψ(Y₂); Y₁ < c]` for the rivals of bidder `i`. -/
theorem secondRival_integral (D : ValueDist) (h3 : 3 ≤ Fintype.card ι) (i : ι) {ψ : ℝ → ℝ}
    (hψ : AEMeasurable ψ D.law) {c : ℝ} (hc : 0 ≤ c) :
    ∫ y, (Set.Iio c).indicator (fun _ => ψ (secondRival y i)) (highestRival y i)
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ z in (0 : ℝ)..c, ψ z * secondBelowPDF D (Fintype.card ι - 1) c z := by
  have := D.isProbabilityMeasure_law
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hs : MeasurableSet {x : {j // j ≠ i} → ℝ | orderStat 1 x < c} :=
    measurable_orderStat 1 measurableSet_Iio
  have hm : AEStronglyMeasurable ({x : {j // j ≠ i} → ℝ | orderStat 1 x < c}.indicator
      fun x => ψ (orderStat 2 x)) (Measure.pi fun _ => D.law) :=
    ((hψ.comp_quasiMeasurePreserving (orderStat_quasiMeasurePreserving D (by norm_num)
      (by omega))).indicator hs).aestronglyMeasurable
  have hr : Measurable fun y : ι → ℝ => fun j : {j // j ≠ i} => y j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← rivalSecond_integral D hcard (by omega) hψ hc, ← integral_indicator hs, ← map_rivals D i,
    integral_map hr.aemeasurable (by rw [map_rivals D i]; exact hm)]
  rfl

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Third-price auctions: rules, dominance and expected payments

Krishna, *Auction Theory*, §3.2.1 (pp. 30-32). There are at least three bidders. The highest bidder
gets the object and pays the third-highest bid.

* `thirdPrice`: the auction. For the winner the third-highest bid is the second-highest bid of his
  rivals (`orderStat_three_eq`).
* `claim_3_e`: bidding below one's value is dominated, by bidding one's value.
* `claim_3_f`: bidding above one's value is not dominated, if the value is positive;
  `claim_3_f_zero` shows that the value must be positive.
* `equation_3_4`: the expected payment in terms of the density of `Y₂` given `Y₁ < x`;
  `equation_3_3`: its value in an increasing equilibrium.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rules -/

omit [DecidableEq ι] in
variable (ι) in
/-- **The third-price auction** (Krishna, p. 30) with reserve price `r`: the highest bidder gets the
object and pays the third-highest bid, or `r` if that is larger. -/
noncomputable def thirdPrice (r : ℝ) : Format ι where
  reserve := r
  payWin b _ := max r (orderStat 3 b)
  payLose _ _ := 0

/-- For a highest bidder the third-highest bid is the second-highest bid of the others. -/
theorem orderStat_three_eq (h3 : 3 ≤ Fintype.card ι) {b : ι → ℝ} {i : ι} (h : ∀ j, b j ≤ b i) :
    orderStat 3 b = secondRival b i := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  refine eq_of_forall_ge_iff fun y => ?_
  rw [secondRival, orderStat_le_iff (by norm_num) h3, orderStat_le_iff (by norm_num) (by omega)]
  have h1 : (Finset.univ.filter fun j : {j // j ≠ i} => y < b j).card =
      ((Finset.univ.filter fun j => y < b j).erase i).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext j
    simp [and_comm]
  rw [h1]
  by_cases hy : y < b i
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hy⟩)]
    have hi : i ∈ Finset.univ.filter fun j => y < b j :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hy⟩
    have := Finset.card_pos.2 ⟨i, hi⟩
    omega
  · have h0 : (Finset.univ.filter fun j => y < b j) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ hj => hy (hj.trans_le (h j))
    rw [h0]
    simp

theorem thirdPrice_payoff (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (thirdPrice ι r).payoff b i v = winProb r b i * (v - max r (secondRival b i)) := by
  by_cases hi : i ∈ winners r b
  · simp only [Format.payoff, thirdPrice, orderStat_three_eq h3 (mem_winners.1 hi).2]
    ring
  · simp [Format.payoff, thirdPrice, winProb_of_notMem hi]

theorem thirdPrice_payment (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι) :
    (thirdPrice ι r).payment b i = winProb r b i * max r (secondRival b i) := by
  by_cases hi : i ∈ winners r b
  · simp only [Format.payment, thirdPrice, orderStat_three_eq h3 (mem_winners.1 hi).2]
    ring
  · simp [Format.payment, thirdPrice, winProb_of_notMem hi]

omit [DecidableEq ι] in
theorem thirdPrice_isMeasurable (r : ℝ) : (thirdPrice ι r).IsMeasurable :=
  ⟨fun _ => measurable_const.max (measurable_orderStat 3), fun _ => measurable_const⟩

omit [DecidableEq ι] in
/-- The winner of a third-price auction pays at most his bid. -/
theorem thirdPrice_paysAtMostBid (h3 : 3 ≤ Fintype.card ι) : PaysAtMostBid (thirdPrice ι 0) := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨fun b i hi => ⟨le_max_left _ _, max_le (le_max_right _ _) ?_⟩,
    fun _ _ => ⟨le_rfl, le_max_right _ _⟩⟩
  rw [orderStat_three_eq h3 (mem_winners.1 hi).2]
  exact ((secondRival_le h3 b i).trans (highestRival_le_of_mem_winners hi)).trans (le_max_left _ _)

/-- The payoff from the bid `z` against the bids `b` of the others: it depends only on the two
highest rival bids. -/
theorem thirdPrice_payoff_update (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (thirdPrice ι r).payoff (Function.update b i z) i v =
      winProb r (Function.update b i z) i * (v - max r (secondRival b i)) := by
  rw [thirdPrice_payoff h3, secondRival_update]

/-- A bid above the reserve price and all rival bids wins for sure; a bid below a rival bid or the
reserve price loses. -/
theorem winProb_update_of_lt [Nontrivial ι] {r : ℝ} {b : ι → ℝ} {i : ι} {z : ℝ} (hr : r ≤ z)
    (h : highestRival b i < z) : winProb r (Function.update b i z) i = 1 :=
  winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
    rw [Function.update_self, Function.update_of_ne hj]
    exact (highestRival_lt_iff b i z).1 h j hj

theorem winProb_update_of_gt [Nontrivial ι] {r : ℝ} {b : ι → ℝ} {i : ι} {z : ℝ}
    (h : z < highestRival b i) : winProb r (Function.update b i z) i = 0 := by
  obtain ⟨j, hj, hb⟩ := exists_highestRival_eq b i
  exact winProb_of_lt (j := j) (by
    rw [Function.update_self, Function.update_of_ne hj, ← hb]; exact h)

/-! ### Dominance -/

/-- Against any bids of the others, bidding the value `v` is at least as good as bidding less. -/
theorem thirdPrice_payoff_le_of_le (h3 : 3 ≤ Fintype.card ι) (r : ℝ) (b : ι → ℝ) (i : ι)
    {v z : ℝ} (hz : z ≤ v) : (thirdPrice ι r).payoff (Function.update b i z) i v ≤
      (thirdPrice ι r).payoff (Function.update b i v) i v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rcases hz.eq_or_lt with rfl | hlt
  · exact le_rfl
  rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3]
  have hle := secondRival_le h3 b i
  by_cases hw : i ∈ winners r (Function.update b i z)
  · have h1 := reserve_le_of_mem_winners hw
    have h2 := highestRival_le_of_mem_winners hw
    rw [Function.update_self] at h1 h2
    rw [highestRival_update] at h2
    rw [winProb_update_of_lt (h1.trans hz) (h2.trans_lt hlt), one_mul]
    exact mul_le_of_le_one_left (sub_nonneg.2 (max_le (h1.trans hz) ((hle.trans h2).trans hz)))
      (winProb_le_one _ _ _)
  · rw [winProb_of_notMem hw, zero_mul]
    by_cases hv : i ∈ winners r (Function.update b i v)
    · have h1 := reserve_le_of_mem_winners hv
      have h2 := highestRival_le_of_mem_winners hv
      rw [Function.update_self] at h1 h2
      rw [highestRival_update] at h2
      exact mul_nonneg (winProb_nonneg _ _ _) (sub_nonneg.2 (max_le h1 (hle.trans h2)))
    · rw [winProb_of_notMem hv, zero_mul]

/-- The bids of the rivals of `i` when one of them, `j`, bids `p` and the others bid `q ≤ p`: the
highest rival bid is `p`, and the second-highest is `q`. -/
theorem two_bids (h3 : 3 ≤ Fintype.card ι) {i j : ι} (hj : j ≠ i) {p q : ℝ} (hqp : q ≤ p) :
    highestRival (fun k => if k = j then p else q) i = p ∧
      secondRival (fun k => if k = j then p else q) i = q := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hmax : ∀ k : {k // k ≠ i}, (if (k : ι) = j then p else q) ≤
      if ((⟨j, hj⟩ : {k // k ≠ i}) : ι) = j then p else q := fun k => by
    simp only [↓reduceIte]; split_ifs <;> [exact le_rfl; exact hqp]
  constructor
  · rw [highestRival, orderStat_one_eq_of_forall_le (i := (⟨j, hj⟩ : {k // k ≠ i})) hmax]
    simp
  · rw [secondRival, orderStat_two_eq_of_forall_le (i := (⟨j, hj⟩ : {k // k ≠ i})) hmax (by omega)]
    have hne : Nonempty {k : {k // k ≠ i} // k ≠ ⟨j, hj⟩} :=
      Fintype.card_pos_iff.1 (by simp only [Fintype.card_subtype_compl, Fintype.card_unique]; omega)
    have : (fun k : {k : {k // k ≠ i} // k ≠ ⟨j, hj⟩} => if ((k : {k // k ≠ i}) : ι) = j then p
        else q) = fun _ => q := by
      funext k
      have : ((k : {k // k ≠ i}) : ι) ≠ j := fun h => k.2 (Subtype.ext h)
      simp only [this, ↓reduceIte]
    rw [this, orderStat_one_eq_of_forall_le (i := hne.some) fun _ => le_rfl]

/-- **p. 32** (Krishna): in a third-price auction it is dominated to bid below one's value. A
strategy that bids below the value at some positive value `x₀` is dominated, in the sense of
Appendix F, by the strategy that corrects such bids to the value. The values can have any joint
distribution. -/
theorem claim_3_e (h3 : 3 ≤ Fintype.card ι) (S : SignalStructure fun _ : ι => ℝ) (i : ι)
    {α : ℝ → ℝ} {x₀ : ℝ} (hx : 0 < x₀) (hα : α x₀ < x₀) :
    ((thirdPrice ι 0).game S).Dominates i (fun x => max (α x) x) α := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨fun x a => ?_, ?_⟩
  · simp only [Format.game]
    rcases le_total (α (x i)) (x i) with h | h
    · rw [max_eq_right h]
      exact thirdPrice_payoff_le_of_le h3 0 a i h
    · rw [max_eq_left h]
  · obtain ⟨j, hj⟩ := exists_ne i
    set p := max ((α x₀ + x₀) / 2) (x₀ / 2) with hp
    have hp0 : 0 < p := (half_pos hx).trans_le (le_max_right _ _)
    have hpx : p < x₀ := max_lt (by linarith) (by linarith)
    have hαp : α x₀ < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨h1, h2⟩ := two_bids h3 hj hp0.le
    refine ⟨fun _ => x₀, fun k => if k = j then p else 0, ?_⟩
    simp only [Format.game]
    rw [max_eq_right hα.le, thirdPrice_payoff_update h3, thirdPrice_payoff_update h3, h2,
      winProb_update_of_gt (by rwa [h1]), winProb_update_of_lt hx.le (by rwa [h1])]
    simpa using hx

/-- **p. 32** (Krishna): in a third-price auction it is not dominated to bid above one's value. A
strategy that bids the value or more at every positive value, and the value itself at values
`x ≤ 0`, is undominated in the sense of Appendix F. -/
theorem claim_3_f (h3 : 3 ≤ Fintype.card ι) (S : SignalStructure fun _ : ι => ℝ) (i : ι)
    {α : ℝ → ℝ} (hpos : ∀ x, 0 < x → x ≤ α x) (hneg : ∀ x, x ≤ 0 → α x = x) :
    ((thirdPrice ι 0).game S).IsUndominated i α := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rintro ⟨α', hle, x, a, hlt⟩
  simp only [Format.game] at hle hlt
  have hne : α' (x i) ≠ α (x i) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨j, hj⟩ := exists_ne i
  rcases le_or_gt (x i) 0 with h0 | h0
  · -- at a value `x ≤ 0` the strategy yields `0`, and nothing yields more
    rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3] at hlt
    have h1 : winProb 0 (Function.update a i (α' (x i))) i * (x i - max 0 (secondRival a i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _)
        (by linarith [le_max_left 0 (secondRival a i)])
    have h2 : winProb 0 (Function.update a i (α (x i))) i *
        (x i - max 0 (secondRival a i)) = 0 := by
      rw [hneg _ h0]
      rcases h0.lt_or_eq with h | h
      · rw [winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
      · by_cases hw : i ∈ winners 0 (Function.update a i (x i))
        · have h4 := highestRival_le_of_mem_winners hw
          rw [Function.update_self, highestRival_update, h] at h4
          rw [max_eq_left ((secondRival_le h3 a i).trans h4), h, sub_zero, mul_zero]
        · rw [winProb_of_notMem hw, zero_mul]
    linarith
  have hαx := hpos _ h0
  rcases lt_or_gt_of_ne hne with h | h
  · -- a lower bid loses against rival bids just below `α x` and `0`
    set p := max ((α' (x i) + α (x i)) / 2) (α (x i) / 2) with hp
    have hp0 : 0 < p := (half_pos (h0.trans_le hαx)).trans_le (le_max_right _ _)
    have hpx : p < α (x i) := max_lt (by linarith) (by linarith)
    have hαp : α' (x i) < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    obtain ⟨h1, h2⟩ := two_bids h3 hj hp0.le
    have h4 := hle x fun k => if k = j then p else 0
    rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3, h2,
      winProb_update_of_gt (z := α' (x i)) (by rwa [h1]),
      winProb_update_of_lt (z := α (x i)) (h0.le.trans hαx) (by rwa [h1])] at h4
    simp only [max_self, sub_zero, one_mul, zero_mul] at h4
    linarith
  · -- a higher bid wins at a price above the value against rival bids just above `α x`
    obtain ⟨h1, h2⟩ := two_bids h3 hj (le_refl ((α (x i) + α' (x i)) / 2))
    have h4 := hle x fun k => if k = j then (α (x i) + α' (x i)) / 2
      else (α (x i) + α' (x i)) / 2
    rw [thirdPrice_payoff_update h3, thirdPrice_payoff_update h3, h2,
      winProb_update_of_gt (z := α (x i)) (by rw [h1]; linarith),
      winProb_update_of_lt (z := α' (x i)) (by linarith) (by rw [h1]; linarith),
      max_eq_right (by linarith)] at h4
    linarith

/-- For a bidder with value `0` it *is* dominated to bid a positive amount: bidding `0` is never
worse, and better if the rivals' bids are between `0` and his bid. So the claim on p. 32 needs a
positive value. -/
theorem claim_3_f_zero (h3 : 3 ≤ Fintype.card ι) (i : ι) {z : ℝ} (hz : 0 < z) :
    (∀ b : ι → ℝ, (thirdPrice ι 0).payoff (Function.update b i z) i 0 ≤
        (thirdPrice ι 0).payoff (Function.update b i 0) i 0) ∧
      ∃ b : ι → ℝ, (thirdPrice ι 0).payoff (Function.update b i z) i 0 <
        (thirdPrice ι 0).payoff (Function.update b i 0) i 0 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have h0 : ∀ b : ι → ℝ, (thirdPrice ι 0).payoff (Function.update b i 0) i 0 = 0 := fun b => by
    rw [thirdPrice_payoff_update h3]
    by_cases hw : i ∈ winners 0 (Function.update b i 0)
    · have h4 := highestRival_le_of_mem_winners hw
      rw [Function.update_self, highestRival_update] at h4
      rw [max_eq_left ((secondRival_le h3 b i).trans h4), sub_zero, mul_zero]
    · rw [winProb_of_notMem hw, zero_mul]
  constructor
  · intro b
    rw [h0, thirdPrice_payoff_update h3]
    exact mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _)
      (by linarith [le_max_left 0 (secondRival b i)])
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨h1, h2⟩ := two_bids h3 hj (le_refl (z / 2))
    refine ⟨fun k => if k = j then z / 2 else z / 2, ?_⟩
    rw [h0, thirdPrice_payoff_update h3, h2, winProb_update_of_lt hz.le (by rw [h1]; linarith),
      max_eq_right (by linarith)]
    linarith

/-! ### Expected payments -/

/-- The bids of the rivals of `i` in terms of their values: if they follow an increasing strategy,
the two highest bids are the bids at the two highest values. -/
theorem rival_bids (h3 : 3 ≤ Fintype.card ι) {ω : EReal} {β : ℝ → ℝ}
    (hβ : MonotoneOn β (halfSupport ω)) (i : ι) {y : ι → ℝ} (hy : ∀ j, y j ∈ openSupport ω) :
    highestRival (fun j => β (y j)) i = β (highestRival y i) ∧
      secondRival (fun j => β (y j)) i = β (secondRival y i) := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  exact ⟨orderStat_comp_of_strictMonoOn (x := fun j : {j // j ≠ i} => y j) hβ
      (fun j => openSupport_subset_half _ (hy j)) le_rfl (by omega),
    orderStat_comp_of_strictMonoOn (x := fun j : {j // j ≠ i} => y j) hβ
      (fun j => openSupport_subset_half _ (hy j)) (by norm_num) (by omega)⟩

/-- The two highest rival values are in the interior of the support. -/
theorem rival_values_mem (h3 : 3 ≤ Fintype.card ι) {ω : EReal} (i : ι) {y : ι → ℝ}
    (hy : ∀ j, y j ∈ openSupport ω) :
    highestRival y i ∈ openSupport ω ∧ secondRival y i ∈ openSupport ω := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  constructor
  · obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl (by omega) fun j : {j // j ≠ i} => y j
    exact (show highestRival y i = _ from hj) ▸ hy j
  · obtain ⟨j, hj⟩ := exists_orderStat_eq (k := 2) (by norm_num) (by omega)
      fun j : {j // j ≠ i} => y j
    exact (show secondRival y i = _ from hj) ▸ hy j

omit [DecidableEq ι] in
/-- Almost surely all values are in the interior of the support. -/
theorem ae_values_mem (D : ValueDist) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) D.ae_mem_openSupport

/-- The expected payment in a third-price auction if the others follow the increasing strategy `β`
with nonnegative bids, and the bid `b` beats exactly the rivals with values below `z`:
`E[β(Y₂); Y₁ < z]`. -/
theorem thirdPrice_interimPayment (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {b z : ℝ} (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hbz : ∀ y ∈ openSupport D.ω, β y < b ↔ y < z) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i b =
      ∫ y in (0 : ℝ)..z, β y * secondBelowPDF D (Fintype.card ι - 1) z y := by
  have := D.isProbabilityMeasure_law
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [← secondRival_integral D h3 i (half_aemeasurable hβ.monotoneOn) hz]
  refine integral_congr_ae ?_
  filter_upwards [ae_values_mem D, winProb_ae_eq_indicator (β := fun _ => β)
    (μ := fun _ : ι => D.law) (i := i) hb fun _ _ => half_law_eq_zero hβ b] with y hy hw
  obtain ⟨h1, h2⟩ := rival_bids h3 hβ.monotoneOn i hy
  obtain ⟨h4, h5⟩ := rival_values_mem h3 i hy
  rw [thirdPrice_payment h3, hw, secondRival_update, h2, max_eq_right (h0.trans
    (hβ.monotoneOn (zero_mem_half D.ω_pos) (openSupport_subset_half _ h5) h5.1.le))]
  by_cases h : highestRival y i < z
  · rw [Set.indicator_of_mem (show highestRival y i ∈ Set.Iio z from h),
      Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < b} from fun j hj =>
        (hbz _ (hy j)).2 ((highestRival_lt_iff y i z).1 h j hj)), one_mul]
  · rw [Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio z from h),
      Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < b} from fun h' =>
        h ((highestRival_lt_iff y i z).2 fun j hj => (hbz _ (hy j)).1 (h' j hj))), zero_mul]

/-- **(3.4)** (Krishna, p. 31). If all follow an increasing strategy `β` with nonnegative bids in a
third-price auction with `N ≥ 3` bidders, the expected payment of a bidder with value `x` is

`m^III(x) = ∫₀ˣ β(y) (N-1) (F(x) - F(y)) f₁^{(N-2)}(y) dy`. -/
theorem equation_3_4 (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      ∫ y in (0 : ℝ)..x, β y * (((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F x - D.F y) *
        highestPDF D (Fintype.card ι - 2) y) :=
  thirdPrice_interimPayment h3 hβ h0 i
    (h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hx hx.1)) hx.1
    fun _ hy => hβ.lt_iff_lt (openSupport_subset_half _ hy) hx

/-- **(3.4)**, first line (Krishna, p. 31): `m^III(x) = F₁^{(N-1)}(x) E[β(Y₂) | Y₁ < x]`, where
`Y₁ ≥ Y₂` are the two highest of the `N - 1` other values. -/
theorem equation_3_4_cond (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) (hx0 : 0 < x) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      D.F x ^ (Fintype.card ι - 1) *
        ∫ y, β (orderStat 2 y) ∂(ProbabilityTheory.cond
          (Measure.pi fun _ : Fin (Fintype.card ι - 1) => D.law) {y | orderStat 1 y < x}) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hP : (Measure.pi fun _ : Fin (Fintype.card ι - 1) => D.law) {y | orderStat 1 y < x} =
      ENNReal.ofReal (D.F x ^ (Fintype.card ι - 1)) := by
    have h1 := orderStatLaw_one_Iio D.law (m := Fintype.card ι - 1) (by omega) x
    rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio, D.law_Iic,
      ← ENNReal.ofReal_pow (D.F_nonneg x)] at h1
    exact h1
  have hF : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  rw [equation_3_4 h3 hβ h0 i hx, ProbabilityTheory.cond, integral_smul_measure, hP,
    rivalSecond_integral D (Fintype.card_fin _) (by omega) (half_aemeasurable hβ.monotoneOn) hx.1,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hF.le, smul_eq_mul, mul_inv_cancel_left₀ hF.ne']
  rfl

/-- **(3.3)** (Krishna, p. 30): by revenue equivalence, `m^III(x) = ∫₀ˣ y g(y) dy` in an increasing
equilibrium of the third-price auction. The condition `m(0) = 0` holds automatically. -/
theorem equation_3_3 (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (thirdPrice ι 0) D β) (i : ι) {x : ℝ} (hx : x ∈ halfSupport D.ω) :
    (thirdPrice ι 0).interimPayment (fun _ => D.law) (fun _ => β) i (β x) =
      ∫ y in (0 : ℝ)..x, y * highestPDF D (Fintype.card ι - 1) y := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact (equation_3_2 (thirdPrice_isMeasurable 0) h i
    ((thirdPrice_paysAtMostBid h3).payment_zero (thirdPrice_isMeasurable 0) h i) hx).1

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium of third-price auctions

Krishna, *Auction Theory*, §3.2.1 (pp. 31-32), `N ≥ 3` bidders.

* `thirdPriceBid`: the strategy (3.5), `β^III(x) = x + F(x) / ((N-2) f(x))`.
* `logConcave_iff`: `ln F` is concave on `(0, ω)` iff `F/f` is nondecreasing there.
* `proposition_3_2`: if `F` is log-concave, `β^III` is a symmetric equilibrium: the bid is optimal
  against every bid at every value `x ∈ [0, ω)`. `proposition_3_2_closed` adds the value `ω` when
  `ω` is finite and the density is continuous and positive there.
* `thirdPrice_necessary`, `proposition_3_2_unique`, `proposition_3_2_iff`: the derivation of (3.5),
  without differentiating `β`: a strictly increasing equilibrium with nonnegative bids exists iff
  `x + F(x) / ((N-2) f(x))` is strictly increasing on `(0, ω)`, and then it is unique.
* `claim_3_ranking`: `β^I(x) < β^II(x) = x < β^III(x)` for `x ∈ (0, ω)`.
* `example_thirdPrice_uniform`, `example_thirdPrice_exponential`: two instances.

All expected payments exist, also when `ω = ∞` or when the density vanishes at `ω` and the bids are
unbounded, because the winner never pays more than his bid.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Log-concavity -/

/-- Krishna, p. 32: `F` is log-concave, that is, `ln F` is concave on the interior of the
support. -/
def LogConcaveCDF (D : ValueDist) : Prop :=
  ConcaveOn ℝ (openSupport D.ω) fun x => Real.log (D.F x)

/-- **p. 32** (Krishna): `ln F` is concave iff the ratio `F/f` is (weakly) increasing. The density
need not be differentiable. -/
theorem logConcave_iff (D : ValueDist) :
    LogConcaveCDF D ↔ MonotoneOn (fun x => D.F x / D.f x) (openSupport D.ω) := by
  have hd : ∀ x ∈ openSupport D.ω, HasDerivAt (fun x => Real.log (D.F x)) (D.f x / D.F x) x :=
    fun x hx => (D.hasDerivAt_F hx).log (D.F_pos hx.1).ne'
  have hiff : MonotoneOn (fun x => D.F x / D.f x) (openSupport D.ω) ↔
      AntitoneOn (deriv fun x => Real.log (D.F x)) (openSupport D.ω) := by
    refine forall₂_congr fun x hx => forall₂_congr fun y hy => forall_congr' fun _ => ?_
    rw [(hd x hx).deriv, (hd y hy).deriv,
      div_le_div_iff₀ (D.f_pos_of_mem hx) (D.f_pos_of_mem hy),
      div_le_div_iff₀ (D.F_pos hy.1) (D.F_pos hx.1), mul_comm (D.F x), mul_comm (D.F y)]
  rw [hiff]
  constructor
  · exact fun h => h.antitoneOn_deriv fun x hx => (hd x hx).differentiableAt
  · intro h
    refine AntitoneOn.concaveOn_of_deriv (openSupport_convex _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (h.mono interior_subset)

/-! ### The strategy (3.5) -/

/-- **(3.5)** (Krishna, p. 32): `β^III(x) = x + F(x) / ((N-2) f(x))`. -/
noncomputable def thirdPriceBid (D : ValueDist) (N : ℕ) (x : ℝ) : ℝ :=
  x + D.F x / (((N - 2 : ℕ) : ℝ) * D.f x)

theorem thirdPriceBid_zero (D : ValueDist) (N : ℕ) : thirdPriceBid D N 0 = 0 := by
  simp [thirdPriceBid, D.F_zero]

/-- **p. 32** (Krishna): "the equilibrium bid exceeds the value", at every value in `(0, ω)`. -/
theorem thirdPriceBid_gt (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    x < thirdPriceBid D N x := by
  have : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  exact lt_add_of_pos_right x (div_pos (D.F_pos hx.1) (mul_pos this (D.f_pos_of_mem hx)))

/-- `β^III = x + F₁^{(N-2)} / f₁^{(N-2)}`, the form of (3.5) on p. 31. -/
theorem thirdPriceBid_eq (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    thirdPriceBid D N x = x + D.F x ^ (N - 2) / highestPDF D (N - 2) x := by
  have hF := D.F_pos hx.1
  have hf := D.f_pos_of_mem hx
  have h2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  have h3 : D.F x ^ (N - 2) = D.F x ^ (N - 2 - 1) * D.F x := by
    rw [← pow_succ]; congr 1; omega
  rw [thirdPriceBid, highestPDF, h3]
  field_simp

theorem thirdPriceBid_continuousOn (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) :
    ContinuousOn (thirdPriceBid D N) (openSupport D.ω) := by
  have : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  exact continuousOn_id.add (D.F_continuous.continuousOn.div
    (continuousOn_const.mul D.f_continuousOn) fun x hx => (mul_pos this (D.f_pos_of_mem hx)).ne')

/-- If `β^III` is strictly increasing on `(0, ω)`, it is on `[0, ω)`. -/
theorem thirdPriceBid_strictMono_half (D : ValueDist) {N : ℕ} (hN : 3 ≤ N)
    (h : StrictMonoOn (thirdPriceBid D N) (openSupport D.ω)) :
    StrictMonoOn (thirdPriceBid D N) (halfSupport D.ω) := by
  intro x hx y hy hxy
  have hy' := open_of_half hy (hx.1.trans_lt hxy)
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, thirdPriceBid_zero]
    exact hy'.1.trans (thirdPriceBid_gt D hN hy')
  · exact h (open_of_half hx h0) hy' hxy

/-- **p. 32** (Krishna): if `F` is log-concave, `β^III` is increasing. It is strictly increasing
even if `F/f` is only nondecreasing, because of the term `x`. -/
theorem thirdPriceBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) (h : LogConcaveCDF D) :
    StrictMonoOn (thirdPriceBid D N) (halfSupport D.ω) := by
  refine thirdPriceBid_strictMono_half D hN fun x hx y hy hxy => ?_
  have h2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  have h1 := div_le_div_of_nonneg_right ((logConcave_iff D).1 h hx hy hxy.le) h2.le
  simp only [div_div] at h1
  simp only [thirdPriceBid, mul_comm ((N - 2 : ℕ) : ℝ)]
  exact add_lt_add_of_lt_of_le hxy h1

/-! ### The expected payment -/

/-- The integration behind Proposition 3.2: for `z ≥ 0` with `z ≤ ω`,

`∫₀ᶻ β^III(y) (N-1) (F(z) - F(y)) f₁^{(N-2)}(y) dy = ∫₀ᶻ y g(y) dy`. -/
theorem thirdPriceBid_integral (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    ∫ y in (0 : ℝ)..z, thirdPriceBid D N y * secondBelowPDF D (N - 1) z y =
      envPay (fun y => D.F y ^ (N - 1)) z := by
  have hc : ∀ m : ℕ, Continuous fun y => D.F y ^ m := fun m => D.F_continuous.pow _
  have hN1 : N - 1 - 1 = N - 2 := by omega
  have hopen : ∀ y ∈ Set.Ioo 0 z, y ∈ openSupport D.ω := fun y hy =>
    ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans_le hz.2⟩
  set Φ : ℝ → ℝ := fun y => ((N - 1 : ℕ) : ℝ) * (D.F z - D.F y) * (y * D.F y ^ (N - 2)) +
    envPay (fun y => D.F y ^ (N - 1)) y with hΦ
  have hΦc : Continuous Φ :=
    ((continuous_const.mul (continuous_const.sub D.F_continuous)).mul
      (continuous_id.mul (hc _))).add ((continuous_id.mul (hc _)).sub
        (intervalIntegral.continuous_primitive (fun a b => (hc _).intervalIntegrable a b) 0))
  have hder : ∀ y ∈ Set.Ioo 0 z,
      HasDerivAt Φ (thirdPriceBid D N y * secondBelowPDF D (N - 1) z y) y := by
    intro y hy
    have hy' := hopen y hy
    have hh : 0 < highestPDF D (N - 2) y :=
      mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < N - 2)) (pow_pos (D.F_pos hy.1) _))
        (D.f_pos_of_mem hy')
    have h1 := ((D.hasDerivAt_F hy').const_sub (D.F z)).const_mul ((N - 1 : ℕ) : ℝ)
    have h2 := (hasDerivAt_id y).mul (hasDerivAt_F_pow D (N - 2) hy')
    have h3 := ((hasDerivAt_id y).mul (hasDerivAt_F_pow D (N - 1) hy')).sub
      ((hc (N - 1)).integral_hasStrictDerivAt 0 y).hasDerivAt
    refine ((h1.mul h2).add h3).congr_deriv ?_
    have h4 : highestPDF D (N - 1) y = ((N - 1 : ℕ) : ℝ) * D.F y ^ (N - 2) * D.f y := by
      rw [highestPDF, hN1]
    rw [thirdPriceBid_eq D hN hy', secondBelowPDF, hN1, h4]
    simp only [id_eq, Pi.mul_apply]
    field_simp
    ring
  have hnn : ∀ y ∈ Set.Ioo 0 z, 0 ≤ thirdPriceBid D N y * secondBelowPDF D (N - 1) z y :=
    fun y hy => mul_nonneg (hy.1.trans (thirdPriceBid_gt D hN (hopen y hy))).le
      (secondBelowPDF_nonneg D _ hy.2.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hΦc.continuousOn hder
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hΦc.continuousOn hder hnn))]
  simp [hΦ, envPay_zero]

/-! ### Proposition 3.2 -/

/-- **Proposition 3.2** with the exact condition: if `x + F(x) / ((N-2) f(x))` is strictly
increasing on `(0, ω)`, it is an increasing symmetric equilibrium of the third-price auction. -/
theorem proposition_3_2_of_strictMono (h3 : 3 ≤ Fintype.card ι) (D : ValueDist)
    (h : StrictMonoOn (thirdPriceBid D (Fintype.card ι)) (openSupport D.ω)) :
    IsIncreasingEq (thirdPrice ι 0) D (thirdPriceBid D (Fintype.card ι)) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have := D.isProbabilityMeasure_law
  have hβ := thirdPriceBid_strictMono_half D h3 h
  have h0 : 0 ≤ thirdPriceBid D (Fintype.card ι) 0 := (thirdPriceBid_zero D _).ge
  have hp := thirdPrice_paysAtMostBid h3
  have hA := thirdPrice_isMeasurable (ι := ι) 0
  have hpay : ∀ i : ι, ∀ z ∈ halfSupport D.ω, (thirdPrice ι 0).interimPayment (fun _ => D.law)
      (fun _ => thirdPriceBid D (Fintype.card ι)) i (thirdPriceBid D (Fintype.card ι) z) =
        envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := fun i z hz => by
    rw [thirdPrice_interimPayment h3 hβ h0 i
      (h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hz hz.1)) hz.1
      fun _ hy => hβ.lt_iff_lt (openSupport_subset_half _ hy) hz,
      thirdPriceBid_integral D h3 (halfSupport_subset_closed _ hz)]
  refine hp.eq_of_payment hA rfl hβ h0 (thirdPriceBid_continuousOn D h3) hpay
    fun i b hb habove z hz => ?_
  -- a bid above all others pays the same price more often
  have hm := half_aemeasurable hβ.monotoneOn
  rw [← hpay i z hz]
  refine integral_mono_ae (hp.integrable hA hm i _) (hp.integrable hA hm i _) ?_
  filter_upwards [ae_values_mem D] with y hy
  have h1 : highestRival (fun j => thirdPriceBid D (Fintype.card ι) (y j)) i < b :=
    (highestRival_lt_iff _ i b).2 fun j _ => habove _ (hy j)
  rw [thirdPrice_payment h3, thirdPrice_payment h3, secondRival_update, secondRival_update,
    winProb_update_of_lt hb h1, one_mul]
  exact mul_le_of_le_one_left (le_max_left _ _) (winProb_le_one _ _ _)

/-- **Proposition 3.2** (Krishna, p. 32). Suppose that there are at least three bidders and `F` is
log-concave. Then

`β^III(x) = x + F(x) / ((N-2) f(x))`

is a symmetric equilibrium of the third-price auction: if the others follow it, the bid `β^III(x)`
maximizes the expected payoff over all bids, for every value `x ∈ [0, ω)`. It is strictly
increasing. The upper end `ω` may be infinite, the density may vanish there, and the mean of `F`
need not be finite. For the value `ω` itself see `proposition_3_2_closed`. -/
theorem proposition_3_2 (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) (h : LogConcaveCDF D) :
    IsSymmetricEqBelow (thirdPrice ι 0) D (thirdPriceBid D (Fintype.card ι)) ∧
      IsIncreasingEq (thirdPrice ι 0) D (thirdPriceBid D (Fintype.card ι)) := by
  have h1 := proposition_3_2_of_strictMono h3 D
    ((thirdPriceBid_strictMonoOn D h3 h).mono (openSupport_subset_half _))
  exact ⟨h1.isEq, h1⟩

/-- **Proposition 3.2** at all values in `[0, ω]`. If `ω` is finite, the value of the density at `ω`
matters for the bid `β^III(ω)`, and formula (3.5) requires `f(ω) > 0`. If the density is continuous
and positive at `ω` (from the left), the bid `β^III(ω)` is optimal too. For `ω = ∞` the extra
condition is empty. -/
theorem proposition_3_2_closed (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) (h : LogConcaveCDF D)
    (hf : ∀ w : ℝ, D.ω = w → 0 < D.f w ∧ ContinuousWithinAt D.f (Set.Iio w) w) :
    (thirdPrice ι 0).IsSymmetricEq D (thirdPriceBid D (Fintype.card ι)) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hhalf := thirdPriceBid_strictMonoOn D h3 h
  have h2 : (0 : ℝ) < ((Fintype.card ι - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 2)
  have hz := zero_mem_half D.ω_pos
  have hβ : StrictMonoOn (thirdPriceBid D (Fintype.card ι)) (closedSupport D.ω) := by
    intro x hx y hy hxy
    rcases hy.2.lt_or_eq with hlt | heq
    · exact hhalf ⟨hx.1, (EReal.coe_lt_coe_iff.2 hxy).trans hlt⟩ ⟨hy.1, hlt⟩ hxy
    obtain ⟨hf0, hfc⟩ := hf y heq.symm
    have hy0 : 0 < y := hx.1.trans_lt hxy
    have hlim : Tendsto (thirdPriceBid D (Fintype.card ι)) (𝓝[<] y)
        (𝓝 (thirdPriceBid D (Fintype.card ι) y)) :=
      (continuousWithinAt_id.add (D.F_continuous.continuousWithinAt.div
        (continuousWithinAt_const.mul hfc) (mul_pos h2 hf0).ne'))
    have hm : (x + y) / 2 ∈ halfSupport D.ω :=
      ⟨by linarith [hx.1], by rw [← heq]; exact EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hx' : x ∈ halfSupport D.ω := ⟨hx.1, by rw [← heq]; exact EReal.coe_lt_coe_iff.2 hxy⟩
    refine (hhalf hx' hm (by linarith)).trans_le (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (x + y) / 2 < y by linarith)] with t ht
    exact (hhalf hm ⟨hm.1.trans ht.1.le, by rw [← heq]; exact EReal.coe_lt_coe_iff.2 ht.2⟩
      ht.1).le
  refine symmetricEq_of_below (thirdPrice_paysAtMostBid h3) (thirdPrice_isMeasurable 0)
    (proposition_3_2 h3 D h).2 hβ fun i w hw => ?_
  have hw0 : 0 ≤ w := by have := D.ω_pos.le; rw [hw] at this; exact_mod_cast this
  have hwc : w ∈ closedSupport D.ω := ⟨hw0, hw.ge⟩
  rw [thirdPrice_interimPayment h3 hhalf (thirdPriceBid_zero D _).ge i
    ((thirdPriceBid_zero D _).ge.trans (hβ.monotoneOn (halfSupport_subset_closed _ hz) hwc hw0)) hw0
    fun _ hy => hβ.lt_iff_lt (openSupport_subset_closedSupport _ hy) hwc,
    thirdPriceBid_integral D h3 hwc]

/-! ### The derivation: necessity and uniqueness -/

/-- A nondecreasing function on `[0, ω)` has points of continuity in every interval. -/
theorem exists_continuousAt {ω : EReal} {β : ℝ → ℝ} (hβ : MonotoneOn β (halfSupport ω)) {a b : ℝ}
    (hab : a < b) (hsub : Set.Ioo a b ⊆ openSupport ω) : ∃ t ∈ Set.Ioo a b, ContinuousAt β t := by
  have hc := (hβ.mono (openSupport_subset_half ω)).countable_not_continuousWithinAt
  by_contra hn
  push Not at hn
  have h1 : Set.Ioo a b ⊆ {x ∈ openSupport ω | ¬ ContinuousWithinAt β (openSupport ω) x} :=
    fun t ht => ⟨hsub ht, fun h => hn t ht
      (h.continuousAt ((isOpen_openSupport ω).mem_nhds (hsub ht)))⟩
  exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab)) (hc.mono h1)

/-- **p. 31** (Krishna), the first differentiation: in an increasing equilibrium of the third-price
auction with nonnegative bids, `∫₀ˣ β(y) f₁^{(N-2)}(y) dy = x F₁^{(N-2)}(x)`. The proof uses the
points at which the monotone function `β` is continuous. -/
theorem thirdPrice_first_derivative (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (thirdPrice ι 0) D β) {x : ℝ} (hx : x ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => β y * highestPDF D (Fintype.card ι - 2) y) volume 0 x ∧
      ∫ y in (0 : ℝ)..x, β y * highestPDF D (Fintype.card ι - 2) y =
        x * D.F x ^ (Fintype.card ι - 2) := by
  have hne : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have i : ι := Classical.arbitrary ι
  set N := Fintype.card ι with hN
  set q : ℝ → ℝ := fun y => β y * highestPDF D (N - 2) y with hq
  have hz := zero_mem_half D.ω_pos
  have h0 : 0 ≤ β 0 := h.sold 0 hz
  have hN1 : N - 1 - 1 = N - 2 := by omega
  have hNpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hsub : ∀ z ∈ halfSupport D.ω, Set.Icc 0 z ⊆ halfSupport D.ω := fun z hz y hy =>
    half_of_le hz hy.1 hy.2
  have hhint : ∀ a b, IntervalIntegrable (highestPDF D (N - 2)) volume a b := fun a b =>
    (highestPDF_integrable D (by omega : 1 ≤ N - 2)).1.intervalIntegrable
  have hqi : ∀ z ∈ halfSupport D.ω, IntervalIntegrable q volume 0 z := by
    intro z hz'
    have hmono := h.strictMono.monotoneOn.mono (hsub z hz')
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.1]
    refine Integrable.bdd_mul (c := β z)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.1).1 (hhint 0 z)) ?_ ?_
    · exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hmono.mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have h1 : y ∈ halfSupport D.ω := hsub z hz' ⟨hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (h.sold y h1)]
      exact h.strictMono.monotoneOn h1 hz' hy.2
  have hFqi : ∀ z ∈ halfSupport D.ω, IntervalIntegrable (fun y => D.F y * q y) volume 0 z :=
    fun z hz' => (hqi z hz').continuousOn_mul D.F_continuous.continuousOn
  -- the payment equation
  have hE : ∀ z ∈ halfSupport D.ω, ((N - 1 : ℕ) : ℝ) * (D.F z * (∫ y in (0 : ℝ)..z, q y) -
      ∫ y in (0 : ℝ)..z, D.F y * q y) = envPay (fun y => D.F y ^ (N - 1)) z := by
    intro z hz'
    have h1 := increasingEq_payment (thirdPrice_isMeasurable 0) h i hz'
    rw [(thirdPrice_paysAtMostBid h3).payment_zero (thirdPrice_isMeasurable 0) h i, zero_add,
      thirdPrice_interimPayment h3 h.strictMono h0 i (h.sold z hz') hz'.1
        fun _ hy => h.strictMono.lt_iff_lt (openSupport_subset_half _ hy) hz'] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hqi z hz').const_mul _) (hFqi z hz'), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hq, secondBelowPDF, ← hN, hN1]
    ring
  have hqm : AEStronglyMeasurable q (volume.restrict (openSupport D.ω)) :=
    (aemeasurable_restrict_of_monotoneOn (measurableSet_openSupport D.ω)
      (h.strictMono.monotoneOn.mono (openSupport_subset_half _))).aestronglyMeasurable.mul
      (measurable_highestPDF D _).aestronglyMeasurable
  -- at a point of continuity the derivative gives the claim
  have hcont : ∀ t ∈ openSupport D.ω, ContinuousAt β t →
      ∫ y in (0 : ℝ)..t, q y = t * D.F t ^ (N - 2) := by
    intro t ht hβt
    have ht' := openSupport_subset_half _ ht
    have hnhds := (isOpen_openSupport D.ω).mem_nhds ht
    have hhc : ContinuousAt (highestPDF D (N - 2)) t :=
      ((highestDist D (N - 2) (by omega)).f_continuousOn).continuousAt hnhds
    have hqc : ContinuousAt q t := hβt.mul hhc
    have hB : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, q y) (q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hqi t ht') ⟨_, hnhds, hqm⟩ hqc
    have hC : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, D.F y * q y) (D.F t * q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hFqi t ht')
        ⟨_, hnhds, D.F_continuous.aestronglyMeasurable.mul hqm⟩
        (D.F_continuous.continuousAt.mul hqc)
    have hL := (((D.hasDerivAt_F ht).mul hB).sub hC).const_mul ((N - 1 : ℕ) : ℝ)
    have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
    have hR : HasDerivAt (envPay fun y => D.F y ^ (N - 1)) (t * highestPDF D (N - 1) t) t :=
      (((hasDerivAt_id t).mul (hasDerivAt_F_pow D (N - 1) ht)).sub
        (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv (by simp only [id_eq]; ring)
    have heq := hL.unique (hR.congr_of_eventuallyEq (by
      filter_upwards [hnhds] with z hz'
      exact hE z (openSupport_subset_half _ hz')))
    have hf := D.f_pos_of_mem ht
    rw [highestPDF, hN1] at heq
    have h5 : ((N - 1 : ℕ) : ℝ) * D.f t * (∫ y in (0 : ℝ)..t, q y) =
        ((N - 1 : ℕ) : ℝ) * D.f t * (t * D.F t ^ (N - 2)) := by linarith
    exact mul_left_cancel₀ (mul_pos hNpos hf).ne' h5
  refine ⟨hqi x hx, ?_⟩
  rcases hx.1.eq_or_lt with h0' | h0'
  · rw [← h0', intervalIntegral.integral_same, zero_mul]
  have hx' := open_of_half hx h0'
  obtain ⟨c, hxc, hcω⟩ := exists_real_between hx.2
  have hc' : c ∈ halfSupport D.ω := ⟨h0'.le.trans hxc.le, hcω⟩
  have hBc : ContinuousAt (fun z => ∫ y in (0 : ℝ)..z, q y) x := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (f := q) (a := 0) (b := c)
      (μ := volume) (by
        rw [Set.uIcc_of_le hc'.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc'.1).1 (hqi c hc'))
    rw [Set.uIcc_of_le hc'.1] at h1
    exact h1.continuousAt (Icc_mem_nhds h0' hxc)
  have hRc : ContinuousAt (fun z => z * D.F z ^ (N - 2)) x :=
    (continuous_id.mul (D.F_continuous.pow _)).continuousAt
  by_contra hne'
  obtain ⟨a, b, hab, hsubab⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem (hBc.ne_iff_eventually_ne hRc |>.1 hne') ((isOpen_openSupport D.ω).mem_nhds hx'))
  obtain ⟨t, ht, htc⟩ := exists_continuousAt h.strictMono.monotoneOn (hab.1.trans hab.2)
    fun t ht => (hsubab ht).2
  exact (hsubab ht).1 (hcont t (hsubab ht).2 htc)

/-- **p. 31** (Krishna), the derivation of (3.5) from revenue equivalence: a strictly increasing
symmetric equilibrium of the third-price auction with nonnegative bids equals `β^III` at every
`x ∈ [0, ω)`. Neither the differentiability nor the continuity of `β` is assumed, and `F` need not
be log-concave. -/
theorem thirdPrice_necessary (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (thirdPrice ι 0) D β) :
    Set.EqOn β (thirdPriceBid D (Fintype.card ι)) (halfSupport D.ω) := by
  set N := Fintype.card ι with hN
  have hz := zero_mem_half D.ω_pos
  have h0 : 0 ≤ β 0 := h.sold 0 hz
  have hmono := h.strictMono.monotoneOn
  have hhpos : ∀ t ∈ openSupport D.ω, 0 < highestPDF D (N - 2) t := fun t ht =>
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < N - 2)) (pow_pos (D.F_pos ht.1) _))
      (D.f_pos_of_mem ht)
  -- the second differentiation, at points of continuity
  have hcont : ∀ t ∈ openSupport D.ω, ContinuousAt β t → β t = thirdPriceBid D N t := by
    intro t ht hβt
    have hnhds := (isOpen_openSupport D.ω).mem_nhds ht
    have hhc : ContinuousAt (highestPDF D (N - 2)) t :=
      ((highestDist D (N - 2) (by omega)).f_continuousOn).continuousAt hnhds
    have hqm : AEStronglyMeasurable (fun y => β y * highestPDF D (N - 2) y)
        (volume.restrict (openSupport D.ω)) :=
      (aemeasurable_restrict_of_monotoneOn (measurableSet_openSupport D.ω)
        (hmono.mono (openSupport_subset_half _))).aestronglyMeasurable.mul
        (measurable_highestPDF D _).aestronglyMeasurable
    have hB := intervalIntegral.integral_hasDerivAt_right
      (thirdPrice_first_derivative h3 h (openSupport_subset_half _ ht)).1 ⟨_, hnhds, hqm⟩
      (hβt.mul hhc)
    have hR := (hasDerivAt_id t).mul (hasDerivAt_F_pow D (N - 2) ht)
    have heq := hB.unique (hR.congr_of_eventuallyEq (by
      filter_upwards [hnhds] with z hz'
      exact (thirdPrice_first_derivative h3 h (openSupport_subset_half _ hz')).2))
    rw [thirdPriceBid_eq D h3 ht]
    have hp := hhpos t ht
    simp only [id_eq, one_mul] at heq
    field_simp
    linarith
  have hφ := thirdPriceBid_continuousOn D h3
  intro x hx
  rcases hx.1.eq_or_lt with h0' | h0'
  · -- at the value `0`
    rw [← h0', thirdPriceBid_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) h0
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    have hpos : 0 < min ε c := lt_min hε hc.1
    have hm : min ε c ∈ openSupport D.ω :=
      ⟨hpos, (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans_lt hc.2⟩
    obtain ⟨hi, heq⟩ := thirdPrice_first_derivative h3 h (openSupport_subset_half _ hm)
    have h1 : ∫ y in (0 : ℝ)..(min ε c), β 0 * highestPDF D (N - 2) y ≤
        ∫ y in (0 : ℝ)..(min ε c), β y * highestPDF D (N - 2) y := by
      refine intervalIntegral.integral_mono_on hpos.le
        ((highestPDF_integrable D (by omega : 1 ≤ N - 2)).1.intervalIntegrable.const_mul _) hi
        fun y hy => mul_le_mul_of_nonneg_right ?_ (highestPDF_nonneg D _ y)
      exact hmono hz (half_of_le (openSupport_subset_half _ hm) hy.1 hy.2) hy.1
    have h2 : ∫ y in (0 : ℝ)..(min ε c), highestPDF D (N - 2) y = D.F (min ε c) ^ (N - 2) := by
      have := (highestDist D (N - 2) (by omega)).F_eq_integral (min ε c)
      rw [highestDist_F] at this
      exact this.symm
    rw [intervalIntegral.integral_const_mul, h2, heq] at h1
    have := le_of_mul_le_mul_right h1 (pow_pos (D.F_pos hpos) _)
    linarith [min_le_left ε c]
  have hx' := open_of_half hx h0'
  have hφx := hφ.continuousAt ((isOpen_openSupport D.ω).mem_nhds hx')
  rcases lt_trichotomy (β x) (thirdPriceBid D N x) with hlt | heq | hlt
  · obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (inter_mem (hφx.eventually (lt_mem_nhds hlt)) ((isOpen_openSupport D.ω).mem_nhds hx'))
    have hsub' : Set.Ioo a x ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hab.2.le
    obtain ⟨t, ht, htc⟩ := exists_continuousAt hmono hab.1 fun t ht => (hsub (hsub' ht)).2
    have h1 := hsub (hsub' ht)
    have h2 := hmono (openSupport_subset_half _ h1.2) hx ht.2.le
    rw [hcont t h1.2 htc] at h2
    exact absurd h1.1 (not_lt.2 h2)
  · exact heq
  · obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (inter_mem (hφx.eventually (gt_mem_nhds hlt)) ((isOpen_openSupport D.ω).mem_nhds hx'))
    have hsub' : Set.Ioo x b ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_left hab.1.le
    obtain ⟨t, ht, htc⟩ := exists_continuousAt hmono hab.2 fun t ht => (hsub (hsub' ht)).2
    have h1 := hsub (hsub' ht)
    have h2 := hmono hx (openSupport_subset_half _ h1.2) ht.1.le
    rw [hcont t h1.2 htc] at h2
    exact absurd h1.1 (not_lt.2 h2)

/-- **Proposition 3.2**, uniqueness: if `F` is log-concave, the strictly increasing symmetric
equilibria of the third-price auction with nonnegative bids are exactly the strategies that equal
`β^III` on `[0, ω)`. -/
theorem proposition_3_2_unique (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) (hD : LogConcaveCDF D)
    (β : ℝ → ℝ) : IsIncreasingEq (thirdPrice ι 0) D β ↔
      Set.EqOn β (thirdPriceBid D (Fintype.card ι)) (halfSupport D.ω) :=
  ⟨thirdPrice_necessary h3, fun h =>
    (proposition_3_2 h3 D hD).2.congr (thirdPrice_isMeasurable 0) h.symm⟩

/-- **p. 32** (Krishna): "this derivation is valid only if `β^III` is increasing". The exact
condition for the existence of a strictly increasing symmetric equilibrium with nonnegative bids is
that `x + F(x) / ((N-2) f(x))` is strictly increasing on `(0, ω)`. Log-concavity of `F` is
sufficient for all `N`, but it is not what the argument needs. -/
theorem proposition_3_2_iff (h3 : 3 ≤ Fintype.card ι) (D : ValueDist) :
    (∃ β, IsIncreasingEq (thirdPrice ι 0) D β) ↔
      StrictMonoOn (thirdPriceBid D (Fintype.card ι)) (openSupport D.ω) :=
  ⟨fun ⟨_, h⟩ => (h.strictMono.congr (thirdPrice_necessary h3 h)).mono (openSupport_subset_half _),
    fun h => ⟨_, proposition_3_2_of_strictMono h3 D h⟩⟩

/-! ### Comparison and examples -/

/-- **p. 32** (Krishna): `β^I(x) < β^II(x) = x < β^III(x)`, for every `x ∈ (0, ω)`. The strategies
are equilibria of the first-, second- and third-price auctions if `F` is log-concave; the
inequalities do not need this. At `x = 0` all three bids are `0`. -/
theorem claim_3_ranking (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) :
    (∀ x ∈ openSupport D.ω, firstPriceBid D N x < x ∧ x < thirdPriceBid D N x) ∧
      firstPriceBid D N 0 = 0 ∧ thirdPriceBid D N 0 = 0 :=
  ⟨fun _ hx => ⟨(firstPriceBid_mem_Ioo D (by omega) hx.1).2, thirdPriceBid_gt D hN hx⟩,
    firstPriceBid_of_nonpos D (by omega) le_rfl, thirdPriceBid_zero D N⟩

/-- `β^III` is undominated: the equilibrium of the third-price auction does not use dominated
bids. -/
theorem thirdPriceBid_undominated (h3 : 3 ≤ Fintype.card ι) (D : ValueDist)
    (S : SignalStructure fun _ : ι => ℝ) (i : ι) :
    ((thirdPrice ι 0).game S).IsUndominated i (thirdPriceBid D (Fintype.card ι)) :=
  claim_3_f h3 S i
    (fun x hx => le_add_of_nonneg_right (div_nonneg (D.F_nonneg x)
      (mul_nonneg (Nat.cast_nonneg _) (D.f_nonneg x))))
    fun x hx => by rw [thirdPriceBid, D.F_eq_zero hx, zero_div, add_zero]

/-- Uniform values: `F` is log-concave and `β^III(x) = (N-1)/(N-2) x` for `x ∈ [0, 1)`. -/
theorem example_thirdPrice_uniform (h3 : 3 ≤ Fintype.card ι) :
    LogConcaveCDF (uniformDist 1 one_pos) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, thirdPriceBid (uniformDist 1 one_pos) (Fintype.card ι) x =
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι - 2) * x) ∧
      IsSymmetricEqBelow (thirdPrice ι 0) (uniformDist 1 one_pos) fun x =>
        ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι - 2) * x := by
  have hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (uniformDist 1 one_pos).F x = x := fun x hx => by
    rw [uniformDist_F one_pos ⟨hx.1.le, hx.2.le⟩, div_one]
  have hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (uniformDist 1 one_pos).f x = 1 := fun x hx => by
    rw [uniformDist_f one_pos hx, div_one]
  have hlog : LogConcaveCDF (uniformDist 1 one_pos) := by
    rw [logConcave_iff, uniformDist_ω, openSupport_coe]
    intro x hx y hy hxy
    simp only [hF x hx, hF y hy, hf x hx, hf y hy, div_one]
    exact hxy
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h3
    linarith
  have hc : ((Fintype.card ι - 2 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hbid : ∀ x ∈ Set.Ico (0 : ℝ) 1, thirdPriceBid (uniformDist 1 one_pos) (Fintype.card ι) x =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι - 2) * x := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, thirdPriceBid_zero, mul_zero]
    · rw [thirdPriceBid, hF x ⟨h, hx.2⟩, hf x ⟨h, hx.2⟩, hc]
      field_simp
      ring
  refine ⟨hlog, hbid, ?_⟩
  refine ((proposition_3_2 h3 _ hlog).2.congr (thirdPrice_isMeasurable 0) fun x hx => ?_).isEq
  rw [uniformDist_ω, halfSupport_coe] at hx
  exact hbid x hx

/-- Exponential values: `F` is log-concave and `β^III(x) = x + (exp(a x) - 1) / ((N-2) a)` for
`x ≥ 0`, an equilibrium with unbounded bids at all values. -/
theorem example_thirdPrice_exponential (h3 : 3 ≤ Fintype.card ι) {a : ℝ} (ha : 0 < a) :
    LogConcaveCDF (expDist a ha) ∧
      (thirdPrice ι 0).IsSymmetricEq (expDist a ha) fun x =>
        x + (Real.exp (a * x) - 1) / (((Fintype.card ι - 2 : ℕ) : ℝ) * a) := by
  have hr : ∀ x : ℝ, 0 < x → (expDist a ha).F x / (expDist a ha).f x =
      (Real.exp (a * x) - 1) / a := fun x hx => by
    rw [expDist_F ha hx.le, expDist_f ha hx, Real.exp_neg]
    have := Real.exp_pos (a * x)
    field_simp
  have hlog : LogConcaveCDF (expDist a ha) := by
    rw [logConcave_iff, expDist_ω, openSupport_top]
    intro x hx y hy hxy
    simp only [hr x hx, hr y hy]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy ha.le)) 1) ha.le
  refine ⟨hlog, ?_⟩
  rw [← symmetricEqBelow_iff_of_top (expDist_ω a ha)]
  refine ((proposition_3_2 h3 _ hlog).2.congr (thirdPrice_isMeasurable 0) fun x hx => ?_).isEq
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, thirdPriceBid_zero]; simp
  · rw [thirdPriceBid, mul_comm _ ((expDist a ha).f x), ← div_div, hr x h, div_div,
      mul_comm a ((Fintype.card ι - 2 : ℕ) : ℝ)]

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Third-price auctions without log-concavity

Krishna, *Auction Theory*, p. 32. Proposition 3.2 assumes that `F` is log-concave. For the
distribution `F(x) = (x + x¹⁰) / 2` on `[0, 1]`, which is not log-concave:

* with three bidders the third-price auction has no strictly increasing symmetric equilibrium with
  nonnegative bids, so some condition on `F` is needed;
* with four or more bidders `β^III` is such an equilibrium, so log-concavity is not necessary.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F(x) = (x + x¹⁰) / 2` on `[0, 1]`. -/
noncomputable def tenthPowerDist : ValueDist :=
  ofUnitCDF (fun x => (x + x ^ 10) / 2) (fun x => (1 + 10 * x ^ 9) / 2) (by fun_prop)
    (fun x => ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 10)).div_const 2 |>.congr_deriv
      (by simp))
    (by fun_prop) (fun x hx => by have := pow_pos hx.1 9; positivity) (by norm_num) (by norm_num)

theorem tenthPowerDist_ratio {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    tenthPowerDist.F x / tenthPowerDist.f x = (x + x ^ 10) / (1 + 10 * x ^ 9) := by
  have h1 : tenthPowerDist.F x = (x + x ^ 10) / 2 := ofUnitCDF_F (Set.Ioo_subset_Icc_self hx)
  have h2 : tenthPowerDist.f x = (1 + 10 * x ^ 9) / 2 := ofUnitCDF_f hx
  rw [h1, h2, div_div_div_cancel_right₀ two_ne_zero]

theorem tenthPowerDist_openSupport : openSupport tenthPowerDist.ω = Set.Ioo 0 1 := by
  rw [show tenthPowerDist.ω = ((1 : ℝ) : EReal) from rfl, openSupport_coe]

/-- `2 x + F(x)/f(x)` is strictly increasing. -/
theorem tenthPowerDist_mono :
    StrictMonoOn (fun x : ℝ => 2 * x + (x + x ^ 10) / (1 + 10 * x ^ 9)) (Set.Ioo 0 1) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => 2 * x + (x + x ^ 10) / (1 + 10 * x ^ 9))
      (2 + ((1 + 10 * x ^ 9) * (1 + 10 * x ^ 9) - (x + x ^ 10) * (90 * x ^ 8)) /
        (1 + 10 * x ^ 9) ^ 2) x := by
    intro x hx
    have h9 := pow_pos hx.1 9
    have h1 : HasDerivAt (fun x : ℝ => x + x ^ 10) (1 + 10 * x ^ 9) x :=
      ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 10)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ => 1 + 10 * x ^ 9) (90 * x ^ 8) x :=
      ((((hasDerivAt_id x).pow 9).const_mul 10).const_add 1).congr_deriv (by simp; ring)
    exact (((hasDerivAt_id x).const_mul 2).add (h1.div h2 (by positivity))).congr_deriv (by simp)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  have h9 := pow_pos hx.1 9
  have h3 : 0 < (1 + 10 * x ^ 9) ^ 2 := by positivity
  rw [(hd x hx).deriv, add_div' _ _ _ h3.ne']
  have h4 : (x + x ^ 10) * (90 * x ^ 8) = 90 * x ^ 9 * (1 + x ^ 9) := by ring
  rw [h4]
  refine div_pos ?_ h3
  nlinarith [sq_nonneg (x ^ 9 - 1 / 14)]

/-- **p. 32** (Krishna), the role of log-concavity in Proposition 3.2. The distribution
`F(x) = (x + x¹⁰) / 2` is not log-concave. With three bidders there is no strictly increasing
symmetric equilibrium of the third-price auction with nonnegative bids. With at least four bidders
`β^III` is one. -/
theorem proposition_3_2_logConcave_role :
    ¬ LogConcaveCDF tenthPowerDist ∧
      (Fintype.card ι = 3 → ¬ ∃ β, IsIncreasingEq (thirdPrice ι 0) tenthPowerDist β) ∧
      (4 ≤ Fintype.card ι → IsIncreasingEq (thirdPrice ι 0) tenthPowerDist
        (thirdPriceBid tenthPowerDist (Fintype.card ι))) := by
  have h7 : (7 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h8 : (8 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h78 : (7 / 10 : ℝ) < 8 / 10 := by norm_num
  have hb : ∀ N x, x ∈ Set.Ioo (0 : ℝ) 1 → thirdPriceBid tenthPowerDist N x =
      x + (x + x ^ 10) / (1 + 10 * x ^ 9) / ((N - 2 : ℕ) : ℝ) := fun N x hx => by
    rw [thirdPriceBid, mul_comm, ← div_div, tenthPowerDist_ratio hx]
  refine ⟨fun h => ?_, fun h3 h => ?_, fun h4 => ?_⟩
  · rw [logConcave_iff, tenthPowerDist_openSupport] at h
    have h1 := h h7 h8 h78.le
    simp only [tenthPowerDist_ratio h7, tenthPowerDist_ratio h8] at h1
    norm_num at h1
  · rw [proposition_3_2_iff h3.ge, tenthPowerDist_openSupport] at h
    have h1 := h h7 h8 h78
    rw [hb _ _ h7, hb _ _ h8, h3] at h1
    norm_num at h1
  · refine proposition_3_2_of_strictMono (by omega) _ ?_
    rw [tenthPowerDist_openSupport]
    intro x hx y hy hxy
    have h1 := tenthPowerDist_mono hx hy hxy
    have hN : (2 : ℝ) ≤ ((Fintype.card ι - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι - 2)
    have hN0 : (0 : ℝ) < ((Fintype.card ι - 2 : ℕ) : ℝ) := by linarith
    simp only at h1
    have h2 := mul_nonneg (sub_nonneg.2 hN) (sub_pos.2 hxy).le
    rw [hb _ _ hx, hb _ _ hy, ← sub_pos]
    have h5 : y + (y + y ^ 10) / (1 + 10 * y ^ 9) / ((Fintype.card ι - 2 : ℕ) : ℝ) -
        (x + (x + x ^ 10) / (1 + 10 * x ^ 9) / ((Fintype.card ι - 2 : ℕ) : ℝ)) =
        (((Fintype.card ι - 2 : ℕ) : ℝ) * (y - x) + ((y + y ^ 10) / (1 + 10 * y ^ 9) -
          (x + x ^ 10) / (1 + 10 * x ^ 9))) / ((Fintype.card ι - 2 : ℕ) : ℝ) := by
      field_simp
      ring
    rw [h5]
    exact div_pos (by linarith) hN0

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why bidders overbid in a third-price auction

Krishna, *Auction Theory*, p. 32. A bidder with value `x` considers a bid `b > x` against rivals who
follow an increasing strategy `β`. He gains, compared with the bid `x`, if `β(Y₂) < x < β(Y₁) < b`,
and loses if `x < β(Y₂)` and `β(Y₁) < b`.

* `claim_3_g_identity`: the difference of the two expected payoffs is `overbidGain - overbidLoss`.
* `overbidGain_eq`, `overbidLoss_eq`: the two terms as integrals.
* `claim_3_g`: a small overbid is profitable, for every increasing `β` that is continuous where it
  equals `x`.
* `overbidGain_order`, `overbidLoss_order`: with `ε = b - x`, the gain is of order `ε` exactly, and
  the loss is `O(ε³)`.
* `claim_3_g_printed_false`: the book says that the gain is of order `ε²`. In the uniform example
  with three bidders the gain is `ε x² / 4` and the loss is `ε³ / 12`. The conclusion of the
  argument is not affected.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Asymptotics Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected gain from the bid `b` instead of `x`, for a bidder with value `x`: on the event
`β(Y₂) < x < β(Y₁) < b` he wins and earns `x - β(Y₂)`. -/
noncomputable def overbidGain (D : ValueDist) (β : ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, {y : ι → ℝ | secondRival (fun j => β (y j)) i < x ∧ x < highestRival (fun j => β (y j)) i ∧
    highestRival (fun j => β (y j)) i < b}.indicator
      (fun y => x - secondRival (fun j => β (y j)) i) y ∂(Measure.pi fun _ : ι => D.law)

/-- The expected loss from the bid `b` instead of `x`, for a bidder with value `x`: on the event
`x < β(Y₂) ≤ β(Y₁) < b` he wins and loses `β(Y₂) - x`. -/
noncomputable def overbidLoss (D : ValueDist) (β : ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, {y : ι → ℝ | x < secondRival (fun j => β (y j)) i ∧
    highestRival (fun j => β (y j)) i < b}.indicator
      (fun y => secondRival (fun j => β (y j)) i - x) y ∂(Measure.pi fun _ : ι => D.law)

/-! ### Integrability -/

theorem rivalSecond_integrable (D : ValueDist) (h3 : 3 ≤ Fintype.card ι) (i : ι) {ψ : ℝ → ℝ}
    (hψ : AEMeasurable ψ D.law) {C : ℝ} (hC : ∀ t ∈ openSupport D.ω, |ψ t| ≤ C) (c : ℝ) :
    Integrable (fun y : ι → ℝ => (Set.Iio c).indicator (fun _ => ψ (secondRival y i))
      (highestRival y i)) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hr : MeasurePreserving (fun y : ι → ℝ => fun j : {j // j ≠ i} => y j)
      (Measure.pi fun _ => D.law) (Measure.pi fun _ => D.law) :=
    ⟨measurable_pi_iff.2 fun j => measurable_pi_apply j.1, map_rivals D i⟩
  have hm : AEMeasurable (fun y : ι → ℝ => ψ (secondRival y i)) (Measure.pi fun _ => D.law) :=
    hψ.comp_quasiMeasurePreserving ((orderStat_quasiMeasurePreserving D (by norm_num)
      (by omega)).comp hr.quasiMeasurePreserving)
  have hs : MeasurableSet {y : ι → ℝ | highestRival y i < c} :=
    measurable_highestRival i measurableSet_Iio
  refine Integrable.of_bound (hm.indicator hs).aestronglyMeasurable C ?_
  filter_upwards [ae_values_mem D] with y hy
  have h1 := hC _ (rival_values_mem h3 i hy).2
  by_cases h : highestRival y i < c
  · rw [Set.indicator_of_mem (show highestRival y i ∈ Set.Iio c from h)]
    exact h1
  · rw [Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio c from h), norm_zero]
    exact (abs_nonneg _).trans h1

theorem bid_mul_highestPDF_integrable (D : ValueDist) {β : ℝ → ℝ}
    (hβ : MonotoneOn β (halfSupport D.ω)) {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => β y * highestPDF D m y) volume 0 z := by
  have hsub : ∀ y ∈ Set.Ioc 0 z, y ∈ halfSupport D.ω := fun y hy => half_of_le hz hy.1.le hy.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1]
  refine Integrable.bdd_mul (c := |β 0| + |β z|)
    (highestPDF_integrable D hm).1.integrableOn
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (hβ.mono hsub)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have h1 := hβ (zero_mem_half D.ω_pos) (hsub y hy) hy.1.le
  have h2 := hβ (hsub y hy) hz hy.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (β 0), le_abs_self (β z), abs_nonneg (β 0),
    abs_nonneg (β z)]

theorem profit_mul_integrable (D : ValueDist) {β : ℝ → ℝ} (hβ : MonotoneOn β (halfSupport D.ω))
    {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : z ∈ halfSupport D.ω) (x c : ℝ) :
    IntervalIntegrable (fun y => (x - β y) * secondBelowPDF D n c y) volume 0 z := by
  have hc : Continuous fun y => (n : ℝ) * (D.F c - D.F y) :=
    continuous_const.mul (continuous_const.sub D.F_continuous)
  have h1 := (((highestPDF_integrable D (by omega : 1 ≤ n - 1)).1.intervalIntegrable
    (a := 0) (b := z)).const_mul x).sub
    (bid_mul_highestPDF_integrable D hβ (m := n - 1) (by omega) hz)
  refine (h1.continuousOn_mul hc.continuousOn).congr (fun y _ => ?_)
  simp only [secondBelowPDF]
  ring

/-- `∫₀ᶻ n (F(z) - F(y)) f₁^{(n-1)}(y) dy = F(z)ⁿ`: the total mass of the density of `Y₂` on the
event `Y₁ < z`. -/
theorem secondBelowPDF_total (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y in (0 : ℝ)..z, secondBelowPDF D n z y = D.F z ^ n := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h := rivalSecond_integral D (κ := Fin n) (Fintype.card_fin n) hn
    (ψ := fun _ => 1) aemeasurable_const hz
  simp only [one_mul] at h
  rw [← h, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have h1 := orderStatLaw_one_Iio D.law (m := n) (by omega) z
  rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio, D.law_Iic,
    ← ENNReal.ofReal_pow (D.F_nonneg z)] at h1
  rw [show {x : Fin n → ℝ | orderStat 1 x < z} = orderStat 1 ⁻¹' Set.Iio z from rfl, h1,
    ENNReal.toReal_ofReal (pow_nonneg (D.F_nonneg z) _)]

/-! ### The gain and the loss -/

/-- The expected payoff from the bid `β(z)`: `∫₀ᶻ (x - β(y)) (N-1) (F(z) - F(y)) f₁^{(N-2)}(y) dy`.
-/
theorem thirdPrice_interimPayoff (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
      ∫ y in (0 : ℝ)..z, (x - β y) * secondBelowPDF D (Fintype.card ι - 1) z y := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable hβ.monotoneOn
  have hz0 : 0 ≤ β z := h0.trans (hβ.monotoneOn (zero_mem_half D.ω_pos) hz hz.1)
  have hi := profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz
  rw [Format.interimPayoff_eq (fun _ => hm) ((thirdPrice_paysAtMostBid h3).integrable
    (thirdPrice_isMeasurable 0) hm i _), half_winChance (r := (thirdPrice ι 0).reserve) hβ i hz hz0,
    thirdPrice_interimPayment h3 hβ h0 i hz0 hz.1
      fun _ hy => hβ.lt_iff_lt (openSupport_subset_half _ hy) hz,
    ← secondBelowPDF_total D (by omega) hz.1, ← intervalIntegral.integral_mul_const]
  have h1 := hi 0 z
  have h2 := (hi 1 z).sub h1
  rw [← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun y _ => by ring
  · exact ((h2.mul_const x)).congr fun y _ => by ring
  · exact h1.neg.congr fun y _ => by rw [Pi.neg_apply]; ring

/-- The gain from the bid `b = β(z₁)` instead of `x = β(z₀)` is
`(N-1) (F(z₁) - F(z₀)) ∫₀^{z₀} (x - β(y)) f₁^{(N-2)}(y) dy`. -/
theorem overbidGain_eq (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    overbidGain D β i (β z₀) (β z₁) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F z₁ - D.F z₀) *
        ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hne : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hN1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  set ψ : ℝ → ℝ := (Set.Iio z₀).indicator fun t => β z₀ - β t with hψ
  have hψm : AEMeasurable ψ D.law :=
    (aemeasurable_const.sub (half_aemeasurable hβ.monotoneOn)).indicator measurableSet_Iio
  have hz := zero_mem_half D.ω_pos
  have hψb : ∀ t ∈ openSupport D.ω, |ψ t| ≤ β z₀ - β 0 := by
    intro t ht
    have ht' := openSupport_subset_half _ ht
    have h1 := hβ.monotoneOn hz ht' ht'.1
    by_cases h : t < z₀
    · have h2 := hβ ht' hz₀ h
      rw [hψ, Set.indicator_of_mem (show t ∈ Set.Iio z₀ from h), abs_of_nonneg (by linarith)]
      linarith
    · rw [hψ, Set.indicator_of_notMem (show t ∉ Set.Iio z₀ from h), abs_zero, sub_nonneg]
      exact hβ.monotoneOn hz hz₀ hz₀.1
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ≠ z₀ :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) (Measure.ae_ne D.law z₀)
  have h1 : overbidGain D β i (β z₀) (β z₁) =
      ∫ y : ι → ℝ, ((Set.Iio z₁).indicator (fun _ => ψ (secondRival y i)) (highestRival y i) -
        (Set.Iio z₀).indicator (fun _ => ψ (secondRival y i)) (highestRival y i))
          ∂(Measure.pi fun _ => D.law) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_values_mem D, hae] with y hy hyne
    obtain ⟨e1, e2⟩ := rival_bids h3 hβ.monotoneOn i hy
    obtain ⟨m1, m2⟩ := rival_values_mem h3 i hy
    have m1' := openSupport_subset_half _ m1
    have m2' := openSupport_subset_half _ m2
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
    have hne1 : highestRival y i ≠ z₀ := hj ▸ hyne j
    have hle := secondRival_le h3 y i
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, hψ, e1, e2,
      hβ.lt_iff_lt m2' hz₀, hβ.lt_iff_lt hz₀ m1', hβ.lt_iff_lt m1' hz₁]
    by_cases a : secondRival y i < z₀
    · rcases lt_or_gt_of_ne hne1 with b | b
      · simp [a, b, b.not_gt, b.trans_le h01]
      · simp [a, b, b.not_gt]
    · have b : ¬ highestRival y i < z₀ := fun h => a (hle.trans_lt h)
      simp [a, b]
  have hsplit : ∀ c, ∀ z ∈ Set.Icc z₀ z₁, ∫ t in (0 : ℝ)..z,
      ψ t * secondBelowPDF D (Fintype.card ι - 1) c t =
        ∫ t in (0 : ℝ)..z₀, (β z₀ - β t) * secondBelowPDF D (Fintype.card ι - 1) c t := by
    intro c z hz'
    have g1 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) c t)
        (fun t => (β z₀ - β t) * secondBelowPDF D (Fintype.card ι - 1) c t) (Set.uIcc 0 z₀) := by
      intro t ht
      rw [Set.uIcc_of_le hz₀.1] at ht
      rcases ht.2.eq_or_lt with h | h
      · simp [hψ, h]
      · simp [hψ, h]
    have g2 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) c t)
        (fun _ => 0) (Set.uIcc z₀ z) := by
      intro t ht
      rw [Set.uIcc_of_le hz'.1] at ht
      simp [hψ, ht.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := z₀)
      ((profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ c).congr fun t ht =>
        (g1 (Set.uIoc_subset_uIcc ht)).symm)
      (intervalIntegrable_const.congr fun t ht => (g2 (Set.uIoc_subset_uIcc ht)).symm),
      intervalIntegral.integral_congr g1, intervalIntegral.integral_congr g2]
    simp
  rw [h1, integral_sub (rivalSecond_integrable D h3 i hψm hψb _)
    (rivalSecond_integrable D h3 i hψm hψb _), secondRival_integral D h3 i hψm hz₁.1,
    secondRival_integral D h3 i hψm hz₀.1, hsplit _ _ ⟨h01, le_rfl⟩, hsplit _ _ ⟨le_rfl, h01⟩,
    ← intervalIntegral.integral_sub
      (profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ _)
      (profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [secondBelowPDF, hN1]
  ring

/-- The loss from the bid `b = β(z₁)` instead of `x = β(z₀)` is
`∫_{z₀}^{z₁} (β(y) - x) (N-1) (F(z₁) - F(y)) f₁^{(N-2)}(y) dy`. -/
theorem overbidLoss_eq (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    overbidLoss D β i (β z₀) (β z₁) =
      ∫ y in z₀..z₁, (β y - β z₀) * secondBelowPDF D (Fintype.card ι - 1) z₁ y := by
  have := D.isProbabilityMeasure_law
  set ψ : ℝ → ℝ := (Set.Ioi z₀).indicator fun t => β t - β z₀ with hψ
  have hψm : AEMeasurable ψ D.law :=
    ((half_aemeasurable hβ.monotoneOn).sub aemeasurable_const).indicator measurableSet_Ioi
  have h1 : overbidLoss D β i (β z₀) (β z₁) =
      ∫ y : ι → ℝ, (Set.Iio z₁).indicator (fun _ => ψ (secondRival y i)) (highestRival y i)
          ∂(Measure.pi fun _ => D.law) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_values_mem D] with y hy
    obtain ⟨e1, e2⟩ := rival_bids h3 hβ.monotoneOn i hy
    obtain ⟨m1, m2⟩ := rival_values_mem h3 i hy
    have m1' := openSupport_subset_half _ m1
    have m2' := openSupport_subset_half _ m2
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ioi, hψ, e1, e2,
      hβ.lt_iff_lt hz₀ m2', hβ.lt_iff_lt m1' hz₁]
    by_cases a : z₀ < secondRival y i <;> by_cases b : highestRival y i < z₁ <;> simp [a, b]
  have g1 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) z₁ t)
      (fun _ => 0) (Set.uIcc 0 z₀) := by
    intro t ht
    rw [Set.uIcc_of_le hz₀.1] at ht
    simp [hψ, ht.2]
  have g2 : Set.EqOn (fun t => ψ t * secondBelowPDF D (Fintype.card ι - 1) z₁ t)
      (fun t => (β t - β z₀) * secondBelowPDF D (Fintype.card ι - 1) z₁ t) (Set.uIcc z₀ z₁) := by
    intro t ht
    rw [Set.uIcc_of_le h01] at ht
    rcases ht.1.eq_or_lt with h | h
    · simp [hψ, ← h]
    · simp [hψ, h]
  have hi : IntervalIntegrable (fun t => (β t - β z₀) *
      secondBelowPDF D (Fintype.card ι - 1) z₁ t) volume z₀ z₁ := by
    refine ((profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz₁
      (β z₀) z₁).neg.mono_set ?_).congr fun t _ => by simp only [Pi.neg_apply]; ring
    rw [Set.uIcc_of_le h01, Set.uIcc_of_le hz₁.1]
    exact Set.Icc_subset_Icc_left hz₀.1
  rw [h1, secondRival_integral D h3 i hψm hz₁.1,
    ← intervalIntegral.integral_add_adjacent_intervals (b := z₀)
      (intervalIntegrable_const.congr fun t ht => (g1 (Set.uIoc_subset_uIcc ht)).symm)
      (hi.congr fun t ht => (g2 (Set.uIoc_subset_uIcc ht)).symm),
    intervalIntegral.integral_congr g1, intervalIntegral.integral_congr g2]
  simp

/-- **p. 32** (Krishna): for a bidder with value `x = β(z₀)`, the bid `b = β(z₁) > x` differs from
the bid `x` by the gain on `β(Y₂) < x < β(Y₁) < b` minus the loss on `x < β(Y₂) ≤ β(Y₁) < b`. -/
theorem claim_3_g_identity (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z₁) -
        (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z₀) =
      overbidGain D β i (β z₀) (β z₁) - overbidLoss D β i (β z₀) (β z₁) := by
  have hN1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  have hi := profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz₁
    (β z₀) z₁
  have hi0 : ∀ c, IntervalIntegrable (fun y => (β z₀ - β y) *
      secondBelowPDF D (Fintype.card ι - 1) c y) volume 0 z₀ := fun c =>
    profit_mul_integrable D hβ.monotoneOn (by omega) hz₀ _ c
  have hi1 := hi.mono_set (c := z₀) (d := z₁) (by
    rw [Set.uIcc_of_le h01, Set.uIcc_of_le hz₁.1]
    exact Set.Icc_subset_Icc_left hz₀.1)
  rw [thirdPrice_interimPayoff h3 hβ h0 i _ hz₁, thirdPrice_interimPayoff h3 hβ h0 i _ hz₀,
    overbidGain_eq h3 hβ i hz₀ hz₁ h01, overbidLoss_eq h3 hβ i hz₀ hz₁ h01,
    ← intervalIntegral.integral_add_adjacent_intervals (hi0 z₁) hi1]
  have e1 : ∫ y in z₀..z₁, (β y - β z₀) * secondBelowPDF D (Fintype.card ι - 1) z₁ y =
      -∫ y in z₀..z₁, (β z₀ - β y) * secondBelowPDF D (Fintype.card ι - 1) z₁ y := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have e2 : (∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * secondBelowPDF D (Fintype.card ι - 1) z₁ y) -
      ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * secondBelowPDF D (Fintype.card ι - 1) z₀ y =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F z₁ - D.F z₀) *
        ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y := by
    rw [← intervalIntegral.integral_sub (hi0 _) (hi0 _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [secondBelowPDF, hN1]
    ring
  linarith

/-- The constant in the gain is positive. -/
theorem overbid_const_pos (D : ValueDist) {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    {m : ℕ} (hm : 1 ≤ m) {z₀ : ℝ} (hz₀ : z₀ ∈ openSupport D.ω) :
    0 < ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D m y := by
  have hz := openSupport_subset_half _ hz₀
  have hi : IntervalIntegrable (fun y => (β z₀ - β y) * highestPDF D m y) volume 0 z₀ :=
    (((highestPDF_integrable D hm).1.intervalIntegrable.const_mul (β z₀)).sub
      (bid_mul_highestPDF_integrable D hβ.monotoneOn hm hz)).congr fun y _ => by ring
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun y hy => ?_) hz₀.1
  have hy' : y ∈ openSupport D.ω := ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hz₀.2⟩
  exact mul_pos (sub_pos.2 (hβ (openSupport_subset_half _ hy') hz hy.2))
    (mul_pos (mul_pos (by exact_mod_cast hm) (pow_pos (D.F_pos hy.1) _)) (D.f_pos_of_mem hy'))

/-- The loss is at most `(N-1) (b - x) (F(z₁) - F(z₀)) (F(z₁)^{N-2} - F(z₀)^{N-2})`. -/
theorem overbidLoss_le (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ z₁ : ℝ}
    (hz₀ : z₀ ∈ halfSupport D.ω) (hz₁ : z₁ ∈ halfSupport D.ω) (h01 : z₀ ≤ z₁) :
    0 ≤ overbidLoss D β i (β z₀) (β z₁) ∧
      overbidLoss D β i (β z₀) (β z₁) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (β z₁ - β z₀) *
        (D.F z₁ - D.F z₀) * (D.F z₁ ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2)) := by
  have hN1 : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
  have hmem : ∀ y ∈ Set.Icc z₀ z₁, y ∈ halfSupport D.ω := fun y hy =>
    half_of_le hz₁ (hz₀.1.trans hy.1) hy.2
  have hh : ∀ a b, IntervalIntegrable (highestPDF D (Fintype.card ι - 2)) volume a b :=
    fun a b => (highestPDF_integrable D (by omega)).1.intervalIntegrable
  rw [overbidLoss_eq h3 hβ i hz₀ hz₁ h01]
  constructor
  · refine intervalIntegral.integral_nonneg h01 fun y hy => mul_nonneg
      (sub_nonneg.2 (hβ.monotoneOn hz₀ (hmem y hy) hy.1)) (secondBelowPDF_nonneg D _ hy.2)
  · have hint : ∫ y in z₀..z₁, highestPDF D (Fintype.card ι - 2) y =
        D.F z₁ ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2) := by
      have e : ∀ z, ∫ y in (0 : ℝ)..z, highestPDF D (Fintype.card ι - 2) y =
          D.F z ^ (Fintype.card ι - 2) := fun z => by
        have := (highestDist D (Fintype.card ι - 2) (by omega)).F_eq_integral z
        rw [highestDist_F] at this
        exact this.symm
      rw [← e z₁, ← e z₀, intervalIntegral.integral_interval_sub_left (hh _ _) (hh _ _)]
    rw [← hint, ← intervalIntegral.integral_const_mul]
    have hi : IntervalIntegrable (fun t => (β t - β z₀) *
        secondBelowPDF D (Fintype.card ι - 1) z₁ t) volume z₀ z₁ := by
      refine ((profit_mul_integrable D hβ.monotoneOn (n := Fintype.card ι - 1) (by omega) hz₁
        (β z₀) z₁).neg.mono_set ?_).congr fun t _ => by simp only [Pi.neg_apply]; ring
      rw [Set.uIcc_of_le h01, Set.uIcc_of_le hz₁.1]
      exact Set.Icc_subset_Icc_left hz₀.1
    refine intervalIntegral.integral_mono_on h01 hi ((hh _ _).const_mul _) fun y hy => ?_
    have h1 : 0 ≤ β y - β z₀ := sub_nonneg.2 (hβ.monotoneOn hz₀ (hmem y hy) hy.1)
    have h2 : β y - β z₀ ≤ β z₁ - β z₀ := by
      linarith [hβ.monotoneOn (hmem y hy) hz₁ hy.2]
    have h3' : 0 ≤ D.F z₁ - D.F y := sub_nonneg.2 (D.F_mono hy.2)
    have h4 : D.F z₁ - D.F y ≤ D.F z₁ - D.F z₀ := by linarith [D.F_mono hy.1]
    have h5 : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * highestPDF D (Fintype.card ι - 2) y :=
      mul_nonneg (Nat.cast_nonneg _) (highestPDF_nonneg D _ y)
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul h2 h4 h3' (h1.trans h2)) h5
    simp only [secondBelowPDF, hN1]
    linarith

/-- **p. 32** (Krishna): "it is optimal to bid higher than one's value in a third-price auction". If
the rivals follow a strictly increasing strategy `β` with nonnegative bids, and `β` is continuous at
the point `z₀` where it equals `x`, every bid slightly above the value `x` is strictly better than
the bid `x`. -/
theorem claim_3_g (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z₀ : ℝ}
    (hz₀ : z₀ ∈ openSupport D.ω) (hc : ContinuousAt β z₀) :
    ∀ᶠ z in 𝓝[>] z₀, β z₀ < β z ∧
      (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z₀) <
        (thirdPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i (β z₀) (β z) := by
  have hz := openSupport_subset_half _ hz₀
  have hC := overbid_const_pos D hβ (m := Fintype.card ι - 2) (by omega) hz₀
  set C := ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y with hCdef
  have hlim : ∀ᶠ z in 𝓝[>] z₀, β z < β z₀ + C :=
    (hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
  filter_upwards [hlim, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_openSupport D.ω).mem_nhds hz₀)] with z h1 h2 h3'
  have hz1 := openSupport_subset_half _ h3'
  have h2' : z₀ < z := h2
  have hF : 0 < D.F z - D.F z₀ := sub_pos.2 (D.F_strictMonoOn (halfSupport_subset_closed _ hz)
    (halfSupport_subset_closed _ hz1) h2')
  have hN : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  have hb := hβ hz hz1 h2'
  refine ⟨hb, ?_⟩
  have e := claim_3_g_identity h3 hβ h0 i hz hz1 h2'.le
  have hl := (overbidLoss_le h3 hβ i hz hz1 h2'.le).2
  rw [overbidGain_eq h3 hβ i hz hz1 h2'.le, ← hCdef] at e
  have hle : D.F z ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2) ≤ 1 := by
    have a1 := pow_le_one₀ (n := Fintype.card ι - 2) (D.F_nonneg z) (D.F_le_one z)
    have a2 := pow_nonneg (D.F_nonneg z₀) (Fintype.card ι - 2)
    linarith
  have hp : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (β z - β z₀) * (D.F z - D.F z₀) :=
    mul_nonneg (mul_nonneg hN.le (sub_pos.2 hb).le) hF.le
  have h5 := mul_le_mul_of_nonneg_left hle hp
  have h6 : 0 < ((Fintype.card ι - 1 : ℕ) : ℝ) * (D.F z - D.F z₀) * (C - (β z - β z₀)) :=
    mul_pos (mul_pos hN hF) (by linarith)
  linarith

/-- **p. 32** (Krishna), corrected: the gain is of order `ε = b - x` exactly. If `β` has a positive
derivative `d` at `z₀`, where `β(z₀) = x`, the ratio of the gain to `b - x` has a positive limit as
`b = β(z)` decreases to `x`. -/
theorem overbidGain_order (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ : ℝ} (hz₀ : z₀ ∈ openSupport D.ω) {d : ℝ}
    (hd : HasDerivAt β d z₀) (hd0 : 0 < d) :
    ∃ L, 0 < L ∧ Tendsto (fun z => overbidGain D β i (β z₀) (β z) / (β z - β z₀)) (𝓝[>] z₀)
      (𝓝 L) := by
  have hz := openSupport_subset_half _ hz₀
  have hC := overbid_const_pos D hβ (m := Fintype.card ι - 2) (by omega) hz₀
  set C := ∫ y in (0 : ℝ)..z₀, (β z₀ - β y) * highestPDF D (Fintype.card ι - 2) y with hCdef
  have hN : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  refine ⟨((Fintype.card ι - 1 : ℕ) : ℝ) * C * (D.f z₀ / d),
    mul_pos (mul_pos hN hC) (div_pos (D.f_pos_of_mem hz₀) hd0), ?_⟩
  have hs : 𝓝[>] z₀ ≤ 𝓝[≠] z₀ := nhdsWithin_mono _ fun z (hz : z₀ < z) => hz.ne'
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (D.hasDerivAt_F hz₀)).mono_left hs
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left hs
  refine ((h1.div h2 hd0.ne').const_mul (((Fintype.card ι - 1 : ℕ) : ℝ) * C)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_openSupport D.ω).mem_nhds hz₀)] with z h4 h5
  have h4' : 0 < z - z₀ := sub_pos.2 h4
  have hz1 := openSupport_subset_half _ h5
  have h6 : 0 < β z - β z₀ := sub_pos.2 (hβ hz hz1 h4)
  rw [overbidGain_eq h3 hβ i hz hz1 (le_of_lt h4), ← hCdef, Pi.div_apply, slope_def_field,
    slope_def_field]
  field_simp

/-- **p. 32** (Krishna): the loss is of order `ε³`, where `ε = b - x`. -/
theorem overbidLoss_order (h3 : 3 ≤ Fintype.card ι) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z₀ : ℝ} (hz₀ : z₀ ∈ openSupport D.ω) {d : ℝ}
    (hd : HasDerivAt β d z₀) (hd0 : 0 < d) :
    (fun z => overbidLoss D β i (β z₀) (β z)) =O[𝓝[>] z₀] fun z => (β z - β z₀) ^ 3 := by
  have hz := openSupport_subset_half _ hz₀
  have hN : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - 1)
  have hinv : (fun z => z - z₀) =O[𝓝[>] z₀] fun z => β z - β z₀ :=
    ((HasDerivAtFilter.isTheta_sub hd hd0.ne').isBigO_symm.comp_tendsto
      (tendsto_id.prodMk (tendsto_const_pure (b := z₀)))).mono nhdsWithin_le_nhds
  have h1 : (fun z => D.F z - D.F z₀) =O[𝓝[>] z₀] fun z => β z - β z₀ :=
    ((D.hasDerivAt_F hz₀).isBigO_sub.mono nhdsWithin_le_nhds).trans hinv
  have h2 : (fun z => D.F z ^ (Fintype.card ι - 2) - D.F z₀ ^ (Fintype.card ι - 2)) =O[𝓝[>] z₀]
      fun z => β z - β z₀ :=
    ((hasDerivAt_F_pow D (Fintype.card ι - 2) hz₀).isBigO_sub.mono nhdsWithin_le_nhds).trans hinv
  have h4 := ((((isBigO_refl (fun z => β z - β z₀) (𝓝[>] z₀)).const_mul_left
    ((Fintype.card ι - 1 : ℕ) : ℝ)).mul h1).mul h2)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (h4.congr_right fun z => by ring)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_openSupport D.ω).mem_nhds hz₀)] with z h5 h6
  obtain ⟨a, b⟩ := overbidLoss_le h3 hβ i hz (openSupport_subset_half _ h6) (le_of_lt h5)
  rw [one_mul, Real.norm_of_nonneg a]
  exact b.trans (Real.le_norm_self _)

/-- **p. 32** (Krishna), the uniform example with three bidders, `β(y) = 2 y`: with value `x` and
bid `b`, the gain is `(b - x) x² / 4` and the loss is `(b - x)³ / 12`. -/
theorem overbid_uniform (h3 : Fintype.card ι = 3) (i : ι) {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hb : b < 2) :
    overbidGain (uniformDist 1 one_pos) (fun y => 2 * y) i x b = (b - x) * x ^ 2 / 4 ∧
      overbidLoss (uniformDist 1 one_pos) (fun y => 2 * y) i x b = (b - x) ^ 3 / 12 := by
  have hβ : StrictMonoOn (fun y : ℝ => 2 * y) (halfSupport (uniformDist 1 one_pos).ω) :=
    fun a _ b _ hab => by simp only; linarith
  have hm : ∀ z : ℝ, 0 ≤ z → z < 1 → z ∈ halfSupport (uniformDist 1 one_pos).ω := fun z h1 h2 => by
    rw [uniformDist_ω, halfSupport_coe]; exact ⟨h1, h2⟩
  have hF : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (uniformDist 1 one_pos).F z = z := fun z h1 h2 => by
    rw [uniformDist_F one_pos ⟨h1, h2⟩, div_one]
  have hh : ∀ z ∈ Set.Ioo (0 : ℝ) 1, highestPDF (uniformDist 1 one_pos) 1 z = 1 := fun z hz => by
    rw [highestPDF, uniformDist_f one_pos hz]; norm_num
  have hz0 := hm (x / 2) (by linarith) (by linarith)
  have hz1 := hm (b / 2) (by linarith) (by linarith)
  have e1 := overbidGain_eq (by omega) hβ i hz0 hz1 (by linarith)
  have e2 := overbidLoss_eq (by omega) hβ i hz0 hz1 (by linarith)
  simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ), h3, Nat.add_one_sub_one,
    show 3 - 2 = 1 from rfl] at e1 e2
  constructor
  · rw [e1, hF _ (by linarith) (by linarith), hF _ (by linarith) (by linarith)]
    have : ∫ y in (0 : ℝ)..(x / 2), (x - 2 * y) * highestPDF (uniformDist 1 one_pos) 1 y =
        ∫ y in (0 : ℝ)..(x / 2), (x - 2 * y) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => ?_
      simp only [hh y ⟨hy.1, by linarith [hy.2]⟩, mul_one]
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (x / 2) :=
      fun f hf => hf.intervalIntegrable _ _
    rw [this, intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    push_cast
    ring
  · rw [e2]
    have : ∫ y in (x / 2)..(b / 2), (2 * y - x) * secondBelowPDF (uniformDist 1 one_pos) 2 (b / 2) y
        = ∫ y in (x / 2)..(b / 2), (2 * (b + x) * y - 4 * y ^ 2 - x * b) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => ?_
      have h1 : 0 < y := by linarith [hy.1]
      have h2 : y < 1 := by linarith [hy.2]
      simp only [secondBelowPDF, hF (b / 2) (by linarith) (by linarith), hF y h1.le h2.le,
        hh y ⟨h1, h2⟩]
      push_cast
      ring
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (x / 2) (b / 2) :=
      fun f hf => hf.intervalIntegrable _ _
    rw [this, intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    push_cast
    ring

/-- **p. 32** (Krishna), as printed: "when `b - x ≡ ε` is small, the gain in the first case is of
order `ε²`". This is false: in the equilibrium for three bidders with uniform values, the gain is
`ε x² / 4`, which is not bounded by any multiple of `ε²`. The gain is larger than the book says, so
its conclusion holds all the more. -/
theorem claim_3_g_printed_false (h3 : Fintype.card ι = 3) (i : ι) {x : ℝ} (hx : 0 < x)
    (hx2 : x < 2) : ¬ (fun b => overbidGain (uniformDist 1 one_pos) (fun y => 2 * y) i x b)
      =O[𝓝[>] x] fun b => (b - x) ^ 2 := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  have hlim : Tendsto (fun b : ℝ => C * (b - x)) (𝓝[>] x) (𝓝 0) := by
    have : Tendsto (fun b : ℝ => C * (b - x)) (𝓝 x) (𝓝 (C * (x - x))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).tendsto x
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < x ^ 2 / 4 by positivity))
  have hx' : ∀ᶠ b in 𝓝[>] x, x < b := self_mem_nhdsWithin
  have hb2 : ∀ᶠ b in 𝓝[>] x, b < 2 := nhdsWithin_le_nhds (gt_mem_nhds hx2)
  obtain ⟨b, h1, h2, h4, h5⟩ := (hC.and (hev.and (hx'.and hb2))).exists
  have h4' : 0 < b - x := sub_pos.2 h4
  rw [(overbid_uniform h3 i hx.le (le_of_lt h4) h5).1, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h1
  have := mul_lt_mul_of_pos_right h2 h4'
  linarith

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue equivalence with an uncertain number of bidders

Krishna, *Auction Theory*, §3.2.2 (pp. 32-33). The potential bidders are the elements of `ι`. A
random set `A` of them takes part. It is independent of the values. A participant knows his value
and that he takes part, not who else does.

* `Participation`: the distribution of the set of participants; `Participation.condE`: expectations
  given that bidder `i` takes part; `Participation.belief`: the probability that he then faces `n`
  others.
* `HasBeliefs`: every participant has the same beliefs `p₀, p₁, …`. `hasBeliefs_of_symmetric`: this
  follows if the distribution of `A` is symmetric. `independentEntry`: each bidder takes part with
  probability `q`; the beliefs are binomial.
* The rules of an auction with a variable set of bidders are a family of formats, one for each set.
  `entryPayoff` is the expected payoff of a participant, `entryRevenue` the expected revenue.
  `entryPayoff_eq` writes the payoff on the space of the values of all potential bidders, and
  `entryPayoff_of_certain` compares with a fixed set of bidders.
* `claim_3_h`: revenue equivalence, for the payments of a participant; `claim_3_h_revenue`: for the
  seller's revenue.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### The set of participants -/

/-- The distribution of the random set of actual bidders (Krishna, pp. 32-33). Every potential
bidder takes part with positive probability; a bidder who never does can be left out. -/
structure Participation (ι : Type*) [Fintype ι] [DecidableEq ι] where
  prob : Finset ι → ℝ
  nonneg : ∀ A, 0 ≤ prob A
  sum_one : ∑ A, prob A = 1
  pos : ∀ i, 0 < ∑ A with i ∈ A, prob A

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Participation

variable (P : Participation ι)

/-- The probability that bidder `i` takes part. -/
noncomputable def inProb (i : ι) : ℝ := ∑ A with i ∈ A, P.prob A

/-- The expectation of `φ` over the set of participants, given that bidder `i` takes part. -/
noncomputable def condE (i : ι) (φ : ∀ A : Finset ι, i ∈ A → ℝ) : ℝ :=
  (∑ A, if h : i ∈ A then P.prob A * φ A h else 0) / P.inProb i

/-- Krishna, p. 33: the probability `p_n` that a participant `i` assigns to facing `n` others. -/
noncomputable def belief (i : ι) (n : ℕ) : ℝ :=
  (∑ A with i ∈ A ∧ A.card = n + 1, P.prob A) / P.inProb i

variable {P}

variable (P) in
theorem inProb_pos (i : ι) : 0 < P.inProb i := P.pos i

theorem condE_mono {i : ι} {φ ψ : ∀ A : Finset ι, i ∈ A → ℝ} (h : ∀ A hA, φ A hA ≤ ψ A hA) :
    P.condE i φ ≤ P.condE i ψ := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ => ?_) (P.inProb_pos i).le
  split_ifs with hA
  · exact mul_le_mul_of_nonneg_left (h A hA) (P.nonneg A)
  · exact le_rfl

theorem condE_nonneg {i : ι} {φ : ∀ A : Finset ι, i ∈ A → ℝ} (h : ∀ A hA, 0 ≤ φ A hA) :
    0 ≤ P.condE i φ := by
  refine div_nonneg (Finset.sum_nonneg fun A _ => ?_) (P.inProb_pos i).le
  split_ifs with hA
  · exact mul_nonneg (P.nonneg A) (h A hA)
  · exact le_rfl

theorem condE_congr {i : ι} {φ ψ : ∀ A : Finset ι, i ∈ A → ℝ} (h : ∀ A hA, φ A hA = ψ A hA) :
    P.condE i φ = P.condE i ψ :=
  le_antisymm (condE_mono fun A hA => (h A hA).le) (condE_mono fun A hA => (h A hA).ge)

theorem condE_mul_sub {i : ι} (φ ψ : ∀ A : Finset ι, i ∈ A → ℝ) (x : ℝ) :
    P.condE i (fun A h => φ A h * x - ψ A h) = P.condE i φ * x - P.condE i ψ := by
  unfold condE
  rw [div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

theorem condE_mul_const {i : ι} (φ : ∀ A : Finset ι, i ∈ A → ℝ) (x : ℝ) :
    P.condE i (fun A h => φ A h * x) = P.condE i φ * x := by
  have h := condE_mul_sub (P := P) φ (fun _ _ => 0) x
  simpa [condE] using h

/-- The expectation of a function of the number of rivals. -/
theorem condE_card (i : ι) (g : ℕ → ℝ) : P.condE i (fun A _ => g (A.card - 1)) =
    ∑ n ∈ Finset.range (Fintype.card ι), P.belief i n * g n := by
  have h1 : ∀ n, P.belief i n * g n =
      (∑ A with i ∈ A ∧ A.card = n + 1, P.prob A * g (A.card - 1)) / P.inProb i := fun n => by
    rw [belief, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_filter.1 hA).2.2, Nat.add_sub_cancel]
  simp only [h1, condE, dite_eq_ite]
  rw [← Finset.sum_div, ← Finset.sum_filter]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun A : Finset ι => i ∈ A)
    (t := Finset.range (Fintype.card ι)) (g := fun A => A.card - 1) fun A hA => ?_]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun A _ => and_congr_right fun hA => ?_)
      fun _ _ => rfl
    have := Finset.card_pos.2 ⟨i, hA⟩
    omega
  · have h2 := Finset.card_pos.2 ⟨i, (Finset.mem_filter.1 hA).2⟩
    have h3 := Finset.card_le_univ A
    exact Finset.mem_range.2 (by omega)

theorem condE_one (i : ι) : P.condE i (fun _ _ => 1) = 1 := by
  simp only [condE, mul_one, dite_eq_ite]
  rw [← Finset.sum_filter]
  exact div_self (P.pos i).ne'

theorem belief_nonneg (i : ι) (n : ℕ) : 0 ≤ P.belief i n :=
  div_nonneg (Finset.sum_nonneg fun A _ => P.nonneg A) (P.inProb_pos i).le

/-- The beliefs are a probability distribution over `0, …, N - 1` rivals. -/
theorem sum_belief (i : ι) : ∑ n ∈ Finset.range (Fintype.card ι), P.belief i n = 1 := by
  have h := condE_card (P := P) i fun _ => 1
  simp only [mul_one] at h
  rw [← h, condE_one]

variable (P) in
/-- Krishna, p. 33: "every actual bidder holds the same beliefs about how many other bidders he
faces". The beliefs are `p`. -/
def HasBeliefs (p : ℕ → ℝ) : Prop := ∀ i n, P.belief i n = p n

/-- Krishna, p. 33: the condition holds if the process is symmetric, that is, the distribution of
the set of participants does not change when the bidders are permuted. -/
theorem hasBeliefs_of_symmetric (hP : ∀ (σ : Equiv.Perm ι) A, P.prob (A.map σ.toEmbedding) =
    P.prob A) (i₀ : ι) : P.HasBeliefs (P.belief i₀) := by
  have key : ∀ (q : ℕ → Prop) [DecidablePred q] (i j : ι),
      ∑ A with i ∈ A ∧ q A.card, P.prob A = ∑ A with j ∈ A ∧ q A.card, P.prob A := by
    intro q _ i j
    have hs : ∀ A : Finset ι, (A.map (Equiv.swap i j).toEmbedding).map
        (Equiv.swap i j).toEmbedding = A := fun A => by
      ext k
      simp [Finset.mem_map_equiv]
    refine Finset.sum_nbij' (fun A => A.map (Equiv.swap i j).toEmbedding)
      (fun A => A.map (Equiv.swap i j).toEmbedding) (fun A hA => ?_) (fun A hA => ?_)
      (fun A _ => hs A) (fun A _ => hs A) fun A _ => (hP _ A).symm
    · simpa [Finset.mem_map_equiv] using hA
    · simpa [Finset.mem_map_equiv] using hA
  intro i n
  have h1 : P.inProb i = P.inProb i₀ := by simpa [inProb] using key (fun _ => True) i i₀
  rw [belief, belief, h1, key (fun k => k = n + 1) i i₀]

end Participation

/-! ### Independent entry -/

/-- The bidders who take part when each does so with probability `q`, independently: an instance. -/
noncomputable def independentEntry (ι : Type*) [Fintype ι] [DecidableEq ι] {q : ℝ} (h0 : 0 < q)
    (h1 : q ≤ 1) : Participation ι where
  prob A := q ^ A.card * (1 - q) ^ (Fintype.card ι - A.card)
  nonneg A := mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (sub_nonneg.2 h1) _)
  sum_one := by
    have h := Finset.sum_pow_mul_eq_add_pow q (1 - q) (Finset.univ : Finset ι)
    rwa [add_sub_cancel, one_pow, Finset.powerset_univ, Finset.card_univ] at h
  pos i := by
    refine Finset.sum_pos' (fun A _ => mul_nonneg (pow_nonneg h0.le _)
      (pow_nonneg (sub_nonneg.2 h1) _)) ⟨Finset.univ, by simp, ?_⟩
    rw [Finset.card_univ, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos h0 _

/-- The binomial probabilities `C(N-1, n) qⁿ (1-q)^{N-1-n}`. -/
noncomputable def binomialBelief (N : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  (N - 1).choose n * q ^ n * (1 - q) ^ (N - 1 - n)

/-- With independent entry a participant faces `n` others with the binomial probability
`C(N-1, n) qⁿ (1-q)^{N-1-n}`. -/
theorem independentEntry_beliefs {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    (independentEntry ι h0 h1).HasBeliefs (binomialBelief (Fintype.card ι) q) := by
  have hcount : ∀ (i : ι) n, (Finset.univ.filter fun A : Finset ι => i ∈ A ∧ A.card = n + 1).card =
      (Fintype.card ι - 1).choose n := fun i n => by
    have hc : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    rw [← hc, ← Finset.card_powersetCard]
    refine Finset.card_nbij' (fun A => A.erase i) (fun A => insert i A) (fun A hA => ?_)
      (fun A hA => ?_) (fun A hA => ?_) fun A hA => ?_
    · have hA' := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2
      refine Finset.mem_coe.2 (Finset.mem_powersetCard.2
        ⟨Finset.erase_subset_erase i (Finset.subset_univ A), ?_⟩)
      rw [Finset.card_erase_of_mem hA'.1, hA'.2, Nat.add_sub_cancel]
    · obtain ⟨h2, h3⟩ := Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)
      have hi : i ∉ A := fun h => (Finset.mem_erase.1 (h2 h)).1 rfl
      refine Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, Finset.mem_insert_self i A, ?_⟩)
      rw [Finset.card_insert_of_notMem hi, h3]
    · exact Finset.insert_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2.1
    · obtain ⟨h2, -⟩ := Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)
      exact Finset.erase_insert fun h => (Finset.mem_erase.1 (h2 h)).1 rfl
  have hsum : ∀ (i : ι) n, (∑ A with i ∈ A ∧ A.card = n + 1, (independentEntry ι h0 h1).prob A) =
      q * ((Fintype.card ι - 1).choose n * q ^ n * (1 - q) ^ (Fintype.card ι - 1 - n)) := by
    intro i n
    rw [Finset.sum_congr rfl (g := fun _ => q ^ (n + 1) * (1 - q) ^ (Fintype.card ι - (n + 1)))
      fun A hA => by
        simp only [independentEntry, (Finset.mem_filter.1 hA).2.2], Finset.sum_const, hcount,
      nsmul_eq_mul, show Fintype.card ι - (n + 1) = Fintype.card ι - 1 - n by omega]
    ring
  intro i n
  have hin : (independentEntry ι h0 h1).inProb i = q := by
    have h2 := Participation.sum_belief (P := independentEntry ι h0 h1) i
    have hpos := (independentEntry ι h0 h1).inProb_pos i
    simp only [Participation.belief, hsum] at h2
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne', ← Finset.mul_sum] at h2
    have hN : Fintype.card ι - 1 + 1 = Fintype.card ι := by
      have := Fintype.card_pos_iff.2 ⟨i⟩
      omega
    have h3 := add_pow q (1 - q) (Fintype.card ι - 1)
    rw [hN, add_sub_cancel, one_pow] at h3
    have h4 : ∑ n ∈ Finset.range (Fintype.card ι), ((Fintype.card ι - 1).choose n : ℝ) * q ^ n *
        (1 - q) ^ (Fintype.card ι - 1 - n) = 1 := by
      refine Eq.trans ?_ h3.symm
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4, mul_one] at h2
    exact h2.symm
  rw [Participation.belief, hsum, hin, mul_div_cancel_left₀ _ h0.ne', binomialBelief]

/-! ### Auctions with a variable set of bidders -/

variable (P : Participation ι) (M : ∀ A : Finset ι, Format {j // j ∈ A})

/-- The probability that a participant `i` who bids `b` wins, if the others follow `β`. -/
noncomputable def entryWin (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  P.condE i fun A h => winChance (ι := {j // j ∈ A}) (M A).reserve (fun _ => D.law)
    (fun _ => β) ⟨i, h⟩ b

/-- The expected payment of a participant `i` who bids `b`, if the others follow `β`. -/
noncomputable def entryPayment (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  P.condE i fun A h => (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ b

/-- The expected payoff of a participant `i` with value `x` who bids `b`, if the others follow
`β`. The bid cannot depend on the set of participants, which he does not know. -/
noncomputable def entryPayoff (D : ValueDist) (β : ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  P.condE i fun A h => (M A).interimPayoff (fun _ => D.law) (fun _ => β) ⟨i, h⟩ x b

/-- The expected revenue of the seller if all participants follow `β`. -/
noncomputable def entryRevenue (D : ValueDist) (β : ℝ → ℝ) : ℝ :=
  ∑ A, P.prob A * (M A).expRevenue (fun _ => D.law) fun _ => β

variable {P M}

omit [DecidableEq ι] in
/-- Independent draws for all potential bidders give independent draws for the participants. -/
theorem measurePreserving_participants (D : ValueDist) (A : Finset ι) :
    MeasurePreserving (fun y : ι → ℝ => fun j : {j // j ∈ A} => y j)
      (Measure.pi fun _ => D.law) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  classical
  have h := measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => D.law) fun j => j ∈ A)
  convert h
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem payoff_measurable [Fintype ι] {A : Format ι} (hA : A.IsMeasurable) (i : ι) (x : ℝ) :
    Measurable fun b => A.payoff b i x := by
  simp only [Format.payoff_eq]
  exact ((measurable_winProb _ i).mul_const x).sub (hA.payment i)

/-- The payoff of a participant as an expectation over the set `A` and over the values of *all*
potential bidders. The two are independent, and the expectation is conditional on `i ∈ A`:

`E[payoff | i ∈ A] = ∑_{A ∋ i} Prob[A] E[payoff in the auction with bidders A] / Prob[i ∈ A]`. -/
theorem entryPayoff_eq (hM : ∀ A, (M A).IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (i : ι) (x b : ℝ) :
    entryPayoff P M D β i x b = (∑ A, if h : i ∈ A then P.prob A *
      ∫ y : ι → ℝ, (M A).payoff (Function.update (fun j : {j // j ∈ A} => β (y j)) ⟨i, h⟩ b)
        ⟨i, h⟩ x ∂(Measure.pi fun _ => D.law) else 0) / P.inProb i := by
  have := D.isProbabilityMeasure_law
  refine Participation.condE_congr (P := P) (φ := fun A h =>
    (M A).interimPayoff (fun _ => D.law) (fun _ => β) ⟨i, h⟩ x b) (ψ := fun A h =>
    ∫ y : ι → ℝ, (M A).payoff (Function.update (fun j : {j // j ∈ A} => β (y j)) ⟨i, h⟩ b)
        ⟨i, h⟩ x ∂(Measure.pi fun _ => D.law)) fun A h => ?_
  have hp := measurePreserving_participants D A
  have hm : AEStronglyMeasurable (fun y : {j // j ∈ A} → ℝ =>
      (M A).payoff (Function.update (fun j => β (y j)) ⟨i, h⟩ b) ⟨i, h⟩ x)
      ((Measure.pi fun _ : ι => D.law).map fun y => fun j : {j // j ∈ A} => y j) := by
    rw [hp.map_eq]
    have h1 := aemeasurable_bids (ι := {j // j ∈ A}) (μ := fun _ => D.law) (β := fun _ => β)
      (fun _ => hβ) ⟨i, h⟩ b
    have h2 := payoff_measurable (hM A) ⟨i, h⟩ x
    exact (h2.comp_aemeasurable h1).aestronglyMeasurable
  rw [Format.interimPayoff, ← hp.map_eq, integral_map hp.measurable.aemeasurable hm]

/-- If the set of participants is `A₀` for sure, a participant's payoff is that in the auction with
the set of bidders `A₀`, as in Chapter 2. -/
theorem entryPayoff_of_certain {A₀ : Finset ι} (h1 : P.prob A₀ = 1) (D : ValueDist) (β : ℝ → ℝ)
    {i : ι} (hi : i ∈ A₀) (x b : ℝ) : entryPayoff P M D β i x b =
      (M A₀).interimPayoff (fun _ => D.law) (fun _ => β) ⟨i, hi⟩ x b := by
  have h0 : ∀ A, A ≠ A₀ → P.prob A = 0 := by
    have h2 := P.sum_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A₀), h1, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun A _ => P.nonneg A] at h2
    exact fun A hA => h2 A (Finset.mem_erase.2 ⟨hA, Finset.mem_univ A⟩)
  have h3 : P.inProb i = 1 := by
    rw [Participation.inProb, Finset.sum_eq_single_of_mem A₀ (by simpa using hi) fun A _ hA =>
      h0 A hA, h1]
  rw [entryPayoff, Participation.condE, h3, div_one, Finset.sum_eq_single_of_mem A₀
    (Finset.mem_univ _) fun A _ hA => by simp [h0 A hA], dite_eq_left hi, h1, one_mul]

/-! ### Increasing equilibria -/

variable (P M) in
/-- Symmetric equilibrium with a random set of bidders: for every participant and every value
`x ∈ [0, ω)`, the bid `β(x)` is optimal against all bids if the other participants follow `β`. -/
def IsEntryEq (D : ValueDist) (β : ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ halfSupport D.ω, ∀ b, entryPayoff P M D β i x b ≤ entryPayoff P M D β i x (β x)

variable (P M) in
/-- A strictly increasing symmetric equilibrium in which the object is always sold and expected
payments exist, whatever the set of participants. -/
structure IsIncreasingEntryEq (D : ValueDist) (β : ℝ → ℝ) : Prop where
  isEq : IsEntryEq P M D β
  strictMono : StrictMonoOn β (halfSupport D.ω)
  sold : ∀ A, ∀ x ∈ halfSupport D.ω, (M A).reserve ≤ β x
  integrable : ∀ A, ∀ i : {j // j ∈ A}, ∀ x ∈ halfSupport D.ω,
    Integrable (fun y : {j // j ∈ A} → ℝ =>
      (M A).payment (Function.update (fun j => β (y j)) i (β x)) i) (Measure.pi fun _ => D.law)

/-- **p. 33** (Krishna): `G(z) = ∑_{n=0}^{N-1} p_n F(z)ⁿ`, the probability that the bid `β(z)` wins.
-/
noncomputable def mixG (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, p n * D.F z ^ n

theorem entryWin_eq {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) {z : ℝ} (hz : z ∈ halfSupport D.ω)
    (hs : ∀ A, (M A).reserve ≤ β z) (i : ι) :
    entryWin P M D β i (β z) = mixG D (Fintype.card ι) p z := by
  rw [entryWin, Participation.condE_congr (ψ := fun A _ => D.F z ^ (A.card - 1)) fun A h => by
    rw [half_winChance hβ _ hz (hs A), Fintype.card_coe],
    Participation.condE_card i fun n => D.F z ^ n]
  exact Finset.sum_congr rfl fun n _ => by rw [hp i n]

/-- Expected payoff is value times winning probability less expected payment. -/
theorem entryPayoff_eq_sub {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (i : ι)
    {b : ℝ} (hint : ∀ A, ∀ h : i ∈ A, Integrable (fun y : {j // j ∈ A} → ℝ =>
      (M A).payment (Function.update (fun j => β (y j)) ⟨i, h⟩ b) ⟨i, h⟩)
        (Measure.pi fun _ => D.law)) (x : ℝ) :
    entryPayoff P M D β i x b = entryWin P M D β i b * x - entryPayment P M D β i b := by
  have := D.isProbabilityMeasure_law
  rw [entryPayoff, entryWin, entryPayment, ← Participation.condE_mul_sub]
  exact Participation.condE_congr fun A h =>
    Format.interimPayoff_eq (fun _ => hβ) (hint A h) x

/-- **p. 33** (Krishna): the expected payoff `G(z) x - m(z)` from the bid `β(z)`. -/
theorem claim_3_h_payoff {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEntryEq P M D β) (i : ι) (x : ℝ) {z : ℝ} (hz : z ∈ halfSupport D.ω) :
    entryPayoff P M D β i x (β z) =
      mixG D (Fintype.card ι) p z * x - entryPayment P M D β i (β z) := by
  rw [entryPayoff_eq_sub (half_aemeasurable h.strictMono.monotoneOn) i
    (fun A hA => h.integrable A ⟨i, hA⟩ z hz),
    entryWin_eq hp h.strictMono hz fun A => h.sold A z hz]

theorem mixG_continuous (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) : Continuous (mixG D N p) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (D.F_continuous.pow _)

/-- `x G(x) - ∫₀ˣ G = ∑ p_n (x F(x)ⁿ - ∫₀ˣ Fⁿ)`. -/
theorem envPay_mixG (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) (x : ℝ) : envPay (mixG D N p) x =
    ∑ n ∈ Finset.range N, p n * envPay (fun y => D.F y ^ n) x := by
  have h1 : ∫ y in (0 : ℝ)..x, mixG D N p y =
      ∑ n ∈ Finset.range N, p n * ∫ y in (0 : ℝ)..x, D.F y ^ n := by
    unfold mixG
    have hc : ∀ n ∈ Finset.range N, IntervalIntegrable (fun y => p n * D.F y ^ n) volume 0 x :=
      fun n _ => (continuous_const.mul (D.F_continuous.pow n)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hc]
    exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  rw [envPay, h1, mixG, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [envPay]; ring

/-- `E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]` for `n = 0` rivals is `0` by definition: the highest of no values is `0`.
-/
theorem firstPriceBid_one (D : ValueDist) (x : ℝ) : firstPriceBid D 1 x = 0 := by
  have := D.isProbabilityMeasure_law
  have h1 : orderStatLaw D.law (1 - 1) 1 = Measure.dirac 0 := by
    have h2 : (orderStat 1 : (Fin (1 - 1) → ℝ) → ℝ) = fun _ => 0 := by
      funext y
      simp [orderStat]
    rw [orderStatLaw, h2, Measure.map_const, measure_univ, one_smul]
  rw [firstPriceBid, h1]
  have h3 : ∀ᵐ y ∂(ProbabilityTheory.cond (Measure.dirac (0 : ℝ)) (Set.Iio x)), y = 0 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      ((ae_dirac_iff (measurableSet_singleton 0)).2 rfl)
  rw [integral_congr_ae h3, integral_zero]

/-- `x F(x)ⁿ - ∫₀ˣ Fⁿ = F(x)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]` for every number `n` of rivals. -/
theorem envPay_eq_bid' (D : ValueDist) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    envPay (fun y => D.F y ^ n) x = D.F x ^ n * firstPriceBid D (n + 1) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [envPay, firstPriceBid_one]
  · exact envPay_eq_bid D (N := n + 1) (by omega) hx

/-- **p. 33** (Krishna), the revenue equivalence principle with an uncertain number of bidders. In
every strictly increasing symmetric equilibrium in which a participant with value `0` expects to pay
`0`, a participant with value `x ∈ [0, ω)` expects to pay

`m(x) = x G(x) - ∫₀ˣ G(y) dy = ∑ p_n F(x)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]`,

whatever the rules of the auction. The term `n = 0`, where there is no rival, is `0`. -/
theorem claim_3_h {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEntryEq P M D β) (i : ι) (h0 : entryPayment P M D β i (β 0) = 0) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    entryPayment P M D β i (β x) = envPay (mixG D (Fintype.card ι) p) x ∧
      entryPayment P M D β i (β x) = ∑ n ∈ Finset.range (Fintype.card ι),
        p n * (D.F x ^ n * firstPriceBid D (n + 1) x) := by
  have h1 := envelope_payment (P := mixG D (Fintype.card ι) p)
    (m := fun z => entryPayment P M D β i (β z)) (ω := D.ω) (fun x hx z hz => by
      have h2 := h.isEq i x hx (β z)
      rwa [claim_3_h_payoff hp h i x hz, claim_3_h_payoff hp h i x hx] at h2) hx
  rw [h0, zero_add] at h1
  refine ⟨h1, h1.trans ?_⟩
  rw [envPay_mixG]
  exact Finset.sum_congr rfl fun n _ => by rw [envPay_eq_bid' D n hx.1]

/-! ### The seller's revenue -/

/-- The expected revenue is the sum over the potential bidders of the probability of taking part
times the ex ante expected payment. -/
theorem entryRevenue_eq (hM : ∀ A, (M A).IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (hint : ∀ A, ∀ i : {j // j ∈ A}, Integrable
      (fun y : {j // j ∈ A} → ℝ => (M A).payment (fun j => β (y j)) i)
        (Measure.pi fun _ => D.law)) :
    entryRevenue P M D β =
      ∑ i, P.inProb i * ∫ x, entryPayment P M D β i (β x) ∂D.law := by
  have := D.isProbabilityMeasure_law
  have hi : ∀ (i : ι) A (h : i ∈ A), Integrable (fun x =>
      (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ (β x)) D.law := fun i A h =>
    (Format.integral_payment_eq (hM A) (β := fun _ => β) (fun _ => hβ) ⟨i, h⟩
      (hint A ⟨i, h⟩)).1
  have h1 : ∀ i, P.inProb i * ∫ x, entryPayment P M D β i (β x) ∂D.law =
      ∑ A, if h : i ∈ A then P.prob A *
        ∫ x, (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ (β x) ∂D.law else 0 := by
    intro i
    simp only [entryPayment, Participation.condE]
    rw [integral_div, mul_div_cancel₀ _ (P.inProb_pos i).ne', integral_finsetSum]
    · refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with h
      · exact integral_const_mul _ _
      · exact integral_zero _ _
    · intro A _
      split_ifs with h
      · exact (hi i A h).const_mul _
      · exact integrable_zero _ _ _
  simp only [h1]
  rw [Finset.sum_comm, entryRevenue]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Format.expRevenue_eq_sum (hM A) (β := fun _ => β) (fun _ => hβ) (hint A), Finset.mul_sum]
  set φ : ι → ℝ := fun i => if h : i ∈ A then P.prob A *
    ∫ x, (M A).interimPayment (fun _ => D.law) (fun _ => β) ⟨i, h⟩ (β x) ∂D.law else 0 with hφ
  have h2 : ∑ i ∈ A, φ i = ∑ i, φ i :=
    Finset.sum_subset (Finset.subset_univ A) fun i _ hi' => dite_eq_right hi'
  have h3 : ∀ i : {j // j ∈ A}, P.prob A * ∫ x, (M A).interimPayment (fun _ => D.law)
      (fun _ => β) i (β x) ∂D.law = φ i := fun i => by
    simp only [hφ, i.2, ↓reduceDIte]
  simp only [h3]
  exact (Finset.sum_coe_sort A φ).trans h2

/-- **p. 33** (Krishna), the revenue equivalence principle for the seller: with an uncertain number
of bidders, two auctions with strictly increasing symmetric equilibria, in which a participant with
value `0` expects to pay `0`, yield the same expected revenue. -/
theorem claim_3_h_revenue {M' : ∀ A : Finset ι, Format {j // j ∈ A}} {p : ℕ → ℝ}
    (hp : P.HasBeliefs p) {D : ValueDist} {β β' : ℝ → ℝ} (hM : ∀ A, (M A).IsMeasurable)
    (hM' : ∀ A, (M' A).IsMeasurable) (h : IsIncreasingEntryEq P M D β)
    (h' : IsIncreasingEntryEq P M' D β') (h0 : ∀ i, entryPayment P M D β i (β 0) = 0)
    (h0' : ∀ i, entryPayment P M' D β' i (β' 0) = 0)
    (hint : ∀ A, ∀ i : {j // j ∈ A}, Integrable
      (fun y : {j // j ∈ A} → ℝ => (M A).payment (fun j => β (y j)) i)
        (Measure.pi fun _ => D.law))
    (hint' : ∀ A, ∀ i : {j // j ∈ A}, Integrable
      (fun y : {j // j ∈ A} → ℝ => (M' A).payment (fun j => β' (y j)) i)
        (Measure.pi fun _ => D.law)) : entryRevenue P M D β = entryRevenue P M' D β' := by
  rw [entryRevenue_eq hM (half_aemeasurable h.strictMono.monotoneOn) hint,
    entryRevenue_eq hM' (half_aemeasurable h'.strictMono.monotoneOn) hint']
  refine Finset.sum_congr rfl fun i _ => congrArg _ (integral_congr_ae ?_)
  filter_upwards [D.ae_mem_openSupport] with x hx
  have hx' := openSupport_subset_half _ hx
  rw [(claim_3_h hp h i (h0 i) hx').1, (claim_3_h hp h' i (h0' i) hx').1]

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# First- and second-price auctions with an uncertain number of bidders

Krishna, *Auction Theory*, §3.2.2 (pp. 33-34).

* `claim_3_i_dominant`: in a second-price auction it is still dominant to bid one's value;
  `claim_3_i_payment`: the expected payment `m^II`.
* `entryFirstBid`: the strategy in the first-price auction, and `claim_3_j_average`: it is a
  weighted average of the strategies `β⁽ⁿ⁾` for a known number of bidders.
* `claim_3_j`: it is an equilibrium against all bids, and the only strictly increasing one, if a
  participant does not know for sure that he is alone (`p₀ < 1`).
* `claim_3_j_alone`: if `p₀ = 1`, the first-price auction has no strictly increasing equilibrium.
* `claim_3_i_j_revenue`: the two auctions yield the same expected revenue.
* `independentEntry_equilibria`: an instance.

A participant without rivals pays the reserve price `0` in a second-price auction.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Verification of an equilibrium -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mixG_monotone (D : ValueDist) (N : ℕ) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) :
    Monotone (mixG D N p) := fun _ _ hab =>
  Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (F_pow_mono D n hab) (hp n)

theorem mixG_nonneg (D : ValueDist) (N : ℕ) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (x : ℝ) :
    0 ≤ mixG D N p x :=
  Finset.sum_nonneg fun n _ => mul_nonneg (hp n) (pow_nonneg (D.F_nonneg x) _)

theorem mixG_tendsto (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (h1 : ∑ n ∈ Finset.range N, p n = 1) :
    Tendsto (mixG D N p) (upperEnd D.ω) (𝓝 1) := by
  rw [← h1]
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa using (D.F_tendsto_upperEnd.pow n).const_mul (p n)

/-- If it is possible to have rivals, some `p_n` with `n ≥ 1` is positive. -/
theorem exists_belief_pos {N : ℕ} {p : ℕ → ℝ} (h1 : ∑ n ∈ Finset.range N, p n = 1) (h0 : p 0 < 1) :
    ∃ n ∈ Finset.range N, n ≠ 0 ∧ 0 < p n := by
  by_contra h
  push Not at h
  have h2 : ∑ n ∈ Finset.range N, p n ≤ ∑ n ∈ Finset.range N, if n = 0 then p 0 else 0 :=
    Finset.sum_le_sum fun n hn => by
      split_ifs with hn0
      · rw [hn0]
      · exact h n hn hn0
  rw [h1, Finset.sum_ite_eq'] at h2
  split_ifs at h2 <;> linarith

theorem mixG_strictMonoOn (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) (h0 : p 0 < 1) :
    StrictMonoOn (mixG D N p) (halfSupport D.ω) := by
  obtain ⟨n, hn, hn0, hpn⟩ := exists_belief_pos h1 h0
  exact fun x hx y hy hxy => Finset.sum_lt_sum
    (fun k _ => mul_le_mul_of_nonneg_left (F_pow_mono D k hxy.le) (hp k))
    ⟨n, hn, mul_lt_mul_of_pos_left (F_pow_strictMonoOn D hn0 hx hy hxy) hpn⟩

theorem mixG_pos (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) {x : ℝ} (hx : 0 < x) : 0 < mixG D N p x := by
  have h2 : ∃ n ∈ Finset.range N, 0 < p n := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    linarith
  obtain ⟨n, hn, hpn⟩ := h2
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp k) (pow_nonneg (D.F_nonneg x) _))
    ⟨n, hn, mul_pos hpn (pow_pos (D.F_pos hx) _)⟩

variable {P : Participation ι} {M : ∀ A : Finset ι, Format {j // j ∈ A}}

theorem beliefs_nonneg {p : ℕ → ℝ} (hp : P.HasBeliefs p) [Nonempty ι] (n : ℕ) : 0 ≤ p n := by
  rw [← hp (Classical.arbitrary ι) n]
  exact Participation.belief_nonneg _ _

theorem beliefs_sum {p : ℕ → ℝ} (hp : P.HasBeliefs p) [Nonempty ι] :
    ∑ n ∈ Finset.range (Fintype.card ι), p n = 1 := by
  rw [← Participation.sum_belief (P := P) (Classical.arbitrary ι)]
  exact Finset.sum_congr rfl fun n _ => (hp _ n).symm

/-- If nobody pays more than his bid and nobody is paid, a participant with value `0` pays nothing
in equilibrium. -/
theorem entryPayment_zero (hP : ∀ A, PaysAtMostBid (M A)) (hM : ∀ A, (M A).IsMeasurable)
    {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (h : IsEntryEq P M D β) (i : ι) :
    entryPayment P M D β i (β 0) = 0 := by
  have h1 := h i 0 (zero_mem_half D.ω_pos) 0
  rw [entryPayoff_eq_sub hβ i (fun A hA => (hP A).integrable (hM A) hβ ⟨i, hA⟩ _),
    entryPayoff_eq_sub hβ i (fun A hA => (hP A).integrable (hM A) hβ ⟨i, hA⟩ _), mul_zero,
    mul_zero] at h1
  have h2 : entryPayment P M D β i 0 = 0 := by
    rw [entryPayment, Participation.condE_congr (ψ := fun _ _ => 0) fun A hA =>
      (hP A).interim_nonpos_bid D β ⟨i, hA⟩ le_rfl]
    simp [Participation.condE]
  have h3 : 0 ≤ entryPayment P M D β i (β 0) :=
    Participation.condE_nonneg fun A hA => (hP A).interim_nonneg D β ⟨i, hA⟩ (β 0)
  linarith

/-- **Verification of an equilibrium** with a random set of bidders, as in
`PaysAtMostBid.eq_of_payment`. -/
theorem entryEq_of_payment [Nonempty ι] (hP : ∀ A, PaysAtMostBid (M A))
    (hM : ∀ A, (M A).IsMeasurable) (hr : ∀ A, (M A).reserve = 0) {p : ℕ → ℝ}
    (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    (h0 : 0 ≤ β 0) (hc : ContinuousOn β (openSupport D.ω))
    (hpay : ∀ i, ∀ z ∈ halfSupport D.ω,
      entryPayment P M D β i (β z) = envPay (mixG D (Fintype.card ι) p) z)
    (hhigh : ∀ i b, 0 ≤ b → (∀ y ∈ openSupport D.ω, β y < b) → ∀ z ∈ halfSupport D.ω,
      envPay (mixG D (Fintype.card ι) p) z ≤ entryPayment P M D β i b) :
    IsIncreasingEntryEq P M D β := by
  have hm := half_aemeasurable hβ.monotoneOn
  have hz := zero_mem_half D.ω_pos
  have hs : ∀ A, ∀ x ∈ halfSupport D.ω, (M A).reserve ≤ β x := fun A x hx => by
    rw [hr A]; exact h0.trans (hβ.monotoneOn hz hx hx.1)
  refine ⟨fun i x hx b => ?_, hβ, hs, fun A i x _ => (hP A).integrable (hM A) hm i _⟩
  rw [entryPayoff_eq_sub hm i (fun A hA => (hP A).integrable (hM A) hm ⟨i, hA⟩ _),
    entryPayoff_eq_sub hm i (fun A hA => (hP A).integrable (hM A) hm ⟨i, hA⟩ _)]
  refine optimal_of_envPay (P := mixG D (Fintype.card ι) p) (W := entryWin P M D β i)
    (M := entryPayment P M D β i) (r := 0) D.ω_pos
    ((mixG_monotone D _ (beliefs_nonneg hp)).monotoneOn _) (mixG_tendsto D (beliefs_sum hp)) hc
    (fun z hz => entryWin_eq hp hβ hz (fun A => hs A z hz) i) (hpay i) (fun b => ?_)
    (fun b hb => ⟨?_, ?_⟩) (fun b hb h => hhigh i b hb h) hx b
  · rw [← Participation.condE_one (P := P) i]
    exact Participation.condE_mono fun A hA => winChance_le_one' _ D β _ b
  · -- a low bid wins only if there is no rival
    have h1 : mixG D (Fintype.card ι) p 0 = P.condE i fun A _ => D.F 0 ^ (A.card - 1) := by
      rw [Participation.condE_card i fun n => D.F 0 ^ n]
      exact Finset.sum_congr rfl fun n _ => by rw [hp i n]
    rw [h1]
    refine Participation.condE_mono fun A hA => ?_
    rcases hb with hb | hb
    · rw [winChance_of_lt_reserve _ _ _ (by rwa [hr A])]
      exact pow_nonneg (D.F_nonneg 0) _
    · rcases Nat.lt_or_ge 1 A.card with h2 | h2
      · have : Nontrivial {j // j ∈ A} := by
          rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; exact h2
        have h3 := winChance_low (ι := {j // j ∈ A}) (r := (M A).reserve) ⟨i, hA⟩ hb
        exact h3.le.trans (pow_nonneg (D.F_nonneg 0) _)
      · rw [show A.card - 1 = 0 by omega, pow_zero]
        exact winChance_le_one' _ D β _ b
  · exact Participation.condE_nonneg fun A hA => (hP A).interim_nonneg D β ⟨i, hA⟩ b

omit [Fintype ι] [DecidableEq ι] in
/-- Payments are integrable ex ante if nobody pays more than his bid, the bids are between `0` and
the value, and values have a finite mean. -/
theorem entry_integrable_exAnte (hP : ∀ A, PaysAtMostBid (M A)) (hM : ∀ A, (M A).IsMeasurable)
    {D : ValueDist} (hD : Integrable (fun x => x) D.law) {β : ℝ → ℝ} (hβ : AEMeasurable β D.law)
    (hle : ∀ x ∈ openSupport D.ω, β x ≤ x) (A : Finset ι) (i : {j // j ∈ A}) :
    Integrable (fun y : {j // j ∈ A} → ℝ => (M A).payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law) := by
  classical
  have := D.isProbabilityMeasure_law
  refine integrable_exAnte (hM A) hβ i (fun b => ((hP A).payment b i).1) hD
    (Eventually.of_forall fun x => (hP A).integrable (hM A) hβ i _) ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  have h1 : (M A).interimPayment (fun _ => D.law) (fun _ => β) i (β x) ≤
      ∫ _, x ∂(Measure.pi fun _ : {j // j ∈ A} => D.law) := by
    refine integral_mono ((hP A).integrable (hM A) hβ i _) (integrable_const _) fun y => ?_
    have h2 := ((hP A).payment (Function.update (fun j => β (y j)) i (β x)) i).2
    rw [Function.update_self] at h2
    exact h2.trans (max_le (hle x hx) hx.1.le)
  simpa using h1

/-! ### The second-price auction -/

omit [DecidableEq ι] in
/-- Without rivals the highest competing bid is `0`. -/
theorem highestRival_of_subsingleton [DecidableEq ι] [Subsingleton ι] (b : ι → ℝ) (i : ι) :
    highestRival b i = 0 := by
  have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
  simp [highestRival, orderStat]

theorem secondPrice_paysAtMostBid' : PaysAtMostBid (secondPrice ι 0) := by
  rcases subsingleton_or_nontrivial ι with h | h
  · refine ⟨fun b i _ => ?_, fun _ _ => ⟨le_rfl, le_max_right _ _⟩⟩
    simp only [secondPrice, highestRival_of_subsingleton, max_self]
    exact ⟨le_rfl, le_max_right _ _⟩
  · exact secondPrice_paysAtMostBid

/-- Bidding one's value is at least as good as any other bid, for every set of rivals, also the
empty one. -/
theorem secondPrice_payoff_le_self' (b : ι → ℝ) (i : ι) {v : ℝ} (hv : 0 ≤ v) (z : ℝ) :
    (secondPrice ι 0).payoff (Function.update b i z) i v ≤
      (secondPrice ι 0).payoff (Function.update b i v) i v := by
  rcases subsingleton_or_nontrivial ι with h | h
  · rw [secondPrice_payoff, secondPrice_payoff, highestRival_of_subsingleton,
      highestRival_of_subsingleton, max_self, sub_zero,
      winProb_of_forall_lt (b := Function.update b i v) (by rwa [Function.update_self])
        fun j hj => absurd (Subsingleton.elim j i) hj]
    exact mul_le_mul_of_nonneg_right (winProb_le_one _ _ _) hv
  · exact secondPrice_payoff_le_self 0 b i v z

/-- The expected payment `F(z)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < z]` in a second-price auction with `n` rivals,
also for `n = 0`. -/
theorem secondPrice_payment_card (D : ValueDist) (i : ι) {z : ℝ} (hz : z ∈ halfSupport D.ω) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ x => x) i z =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := by
  rcases subsingleton_or_nontrivial ι with h | h
  · have h1 : Fintype.card ι - 1 = 0 := by have := Fintype.card_le_one_iff_subsingleton.2 h; omega
    have h2 : ∀ b, (secondPrice ι 0).payment b i = 0 := fun b => by
      rw [secondPrice_payment, highestRival_of_subsingleton, max_self, mul_zero]
    simp [Format.interimPayment, h1, h2, envPay]
  · have h1 := increasingEq_payment (secondPrice_isMeasurable 0)
      (secondPrice_isIncreasingEq (ι := ι) D) i hz
    rwa [secondPrice_paysAtMostBid.payment_zero (secondPrice_isMeasurable 0)
      (secondPrice_isIncreasingEq (ι := ι) D) i, zero_add] at h1

variable (ι) in
/-- The second-price auction with reserve price `0` for a variable set of bidders. -/
noncomputable def entrySecond (A : Finset ι) : Format {j // j ∈ A} := secondPrice {j // j ∈ A} 0

variable (ι) in
/-- The first-price auction with reserve price `0` for a variable set of bidders. -/
noncomputable def entryFirst (A : Finset ι) : Format {j // j ∈ A} := firstPrice {j // j ∈ A} 0

omit [Fintype ι] in
/-- **p. 33** (Krishna): in a second-price auction "it is still a dominant strategy" for a
participant to bid his value, although he does not know the number of his rivals. For every set `A`
of participants and all bids of the others, no bid `z` does better than the value `v ≥ 0`. If there
is at least one rival, every other bid `z ≥ 0` does strictly worse against some bids. -/
theorem claim_3_i_dominant (A : Finset ι) (i : {j // j ∈ A}) {v : ℝ} (hv : 0 ≤ v) :
    (∀ (b : {j // j ∈ A} → ℝ) (z : ℝ), (entrySecond ι A).payoff (Function.update b i z) i v ≤
        (entrySecond ι A).payoff (Function.update b i v) i v) ∧
      (2 ≤ A.card → ∀ z, 0 ≤ z → z ≠ v → ∃ b : {j // j ∈ A} → ℝ,
        (entrySecond ι A).payoff (Function.update b i z) i v <
          (entrySecond ι A).payoff (Function.update b i v) i v) := by
  refine ⟨fun b z => secondPrice_payoff_le_self' b i hv z, fun h2 z hz hne => ?_⟩
  have : Nontrivial {j // j ∈ A} := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; omega
  exact ⟨_, secondPrice_payoff_lt_self hv hz hne i⟩

/-- **p. 33** (Krishna): the expected payment of a participant with value `x` in the second-price
auction, `m^II(x) = ∑ p_n F(x)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]`. The term `n = 0` is `0`. -/
theorem claim_3_i_payment {p : ℕ → ℝ} (hp : P.HasBeliefs p) (D : ValueDist) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    entryPayment P (entrySecond ι) D (fun x => x) i x =
        ∑ n ∈ Finset.range (Fintype.card ι), p n * (D.F x ^ n * firstPriceBid D (n + 1) x) ∧
      entryPayment P (entrySecond ι) D (fun x => x) i x =
        envPay (mixG D (Fintype.card ι) p) x := by
  have h1 : entryPayment P (entrySecond ι) D (fun x => x) i x =
      ∑ n ∈ Finset.range (Fintype.card ι), p n * envPay (fun y => D.F y ^ n) x := by
    rw [entryPayment, Participation.condE_congr
      (ψ := fun A _ => envPay (fun y => D.F y ^ (A.card - 1)) x) fun A hA => by
        rw [entrySecond, secondPrice_payment_card D _ hx, Fintype.card_coe],
      Participation.condE_card i fun n => envPay (fun y => D.F y ^ n) x]
    exact Finset.sum_congr rfl fun n _ => by rw [hp i n]
  refine ⟨h1.trans (Finset.sum_congr rfl fun n _ => by rw [envPay_eq_bid' D n hx.1]), ?_⟩
  rw [h1, envPay_mixG]

/-- Bidding one's value is an increasing equilibrium of the second-price auction with a random set
of bidders. -/
theorem claim_3_i_isEq (P : Participation ι) (D : ValueDist) :
    IsIncreasingEntryEq P (entrySecond ι) D fun x => x := by
  have := D.isProbabilityMeasure_law
  have hm : AEMeasurable (fun x : ℝ => x) D.law := aemeasurable_id'
  have hint : ∀ (A : Finset ι) (i : {j // j ∈ A}) b, Integrable (fun y : {j // j ∈ A} → ℝ =>
      (entrySecond ι A).payoff (Function.update (fun j => y j) i b) i 0)
      (Measure.pi fun _ => D.law) ∧ Integrable (fun y : {j // j ∈ A} → ℝ =>
      (entrySecond ι A).payment (Function.update (fun j => y j) i b) i)
      (Measure.pi fun _ => D.law) := fun A i b => by
    have h1 := secondPrice_paysAtMostBid'.integrable (secondPrice_isMeasurable 0) hm i b
    refine ⟨?_, h1⟩
    simp only [Format.payoff_eq, mul_zero, zero_sub]
    exact h1.neg
  refine ⟨fun i x hx b => Participation.condE_mono fun A hA => ?_, fun _ _ _ _ h => h,
    fun A x hx => hx.1, fun A i x _ => (hint A i x).2⟩
  have hpay : ∀ b, Integrable (fun y : {j // j ∈ A} → ℝ => (entrySecond ι A).payoff
      (Function.update (fun j => y j) ⟨i, hA⟩ b) ⟨i, hA⟩ x) (Measure.pi fun _ => D.law) := by
    intro b
    have hu := aemeasurable_bids (ι := {j // j ∈ A}) (μ := fun _ => D.law)
      (β := fun _ x => x) (fun _ => hm) ⟨i, hA⟩ b
    have hw := (measurable_winProb (entrySecond ι A).reserve ⟨i, hA⟩).comp_aemeasurable hu
    have h2 : Integrable (fun y : {j // j ∈ A} → ℝ => winProb (entrySecond ι A).reserve
        (Function.update (fun j => y j) ⟨i, hA⟩ b) ⟨i, hA⟩) (Measure.pi fun _ => D.law) :=
      Integrable.of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (winProb_nonneg _ _ _)]
        exact winProb_le_one _ _ _)
    simp only [Format.payoff_eq]
    exact (h2.mul_const x).sub (hint A ⟨i, hA⟩ b).2
  exact integral_mono (hpay b) (hpay x) fun y => secondPrice_payoff_le_self' _ _ hx.1 b

/-! ### The first-price auction -/

/-- **p. 34** (Krishna), the strategy in a first-price auction with an uncertain number of bidders:
`β(x) = x - ∫₀ˣ G(y) dy / G(x)` with `G = ∑ p_n Fⁿ`. For the formula of the book see
`claim_3_j_average`. -/
noncomputable def entryFirstBid (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  envPay (mixG D N p) x / mixG D N p x

/-- **p. 34** (Krishna): "the equilibrium bid is a weighted average of the equilibrium bids in
auctions when the number of bidders is known to all": `β(x) = ∑ (p_n F(x)ⁿ / G(x)) β⁽ⁿ⁾(x)`. The
weights are nonnegative and add to one. `β⁽ⁿ⁾` is the strategy for `n + 1` bidders. -/
theorem claim_3_j_average (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) {x : ℝ} (hx : 0 < x) :
    entryFirstBid D N p x = ∑ n ∈ Finset.range N,
        p n * D.F x ^ n / mixG D N p x * firstPriceBid D (n + 1) x ∧
      (∀ n, 0 ≤ p n * D.F x ^ n / mixG D N p x) ∧
      ∑ n ∈ Finset.range N, p n * D.F x ^ n / mixG D N p x = 1 := by
  refine ⟨?_, fun n => div_nonneg (mul_nonneg (hp n) (pow_nonneg (D.F_nonneg x) _))
    (mixG_nonneg D N hp x), ?_⟩
  · rw [entryFirstBid, envPay_mixG, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [envPay_eq_bid' D n hx.le]
    ring
  · rw [← Finset.sum_div]
    exact div_self (mixG_pos D hp h1 hx).ne'

theorem entryFirstBid_zero (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) : entryFirstBid D N p 0 = 0 := by
  rw [entryFirstBid, envPay_zero, zero_div]

theorem mixG_mul_entryFirstBid (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) {x : ℝ} (hx : 0 ≤ x) :
    mixG D N p x * entryFirstBid D N p x = envPay (mixG D N p) x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, entryFirstBid_zero, envPay_zero, mul_zero]
  · exact mul_div_cancel₀ _ (mixG_pos D hp h1 h).ne'

/-- The bid is between `0` and the value. -/
theorem entryFirstBid_mem (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {x : ℝ}
    (hx : 0 ≤ x) : entryFirstBid D N p x ∈ Set.Icc 0 x := by
  have hG := mixG_nonneg D N hp
  refine ⟨div_nonneg (envPay_nonneg ((mixG_monotone D N hp).monotoneOn Set.univ)
    (Set.subset_univ _) hx) (hG x), div_le_of_le_mul₀ (hG x) hx ?_⟩
  have : 0 ≤ ∫ t in (0 : ℝ)..x, mixG D N p t :=
    intervalIntegral.integral_nonneg hx fun t _ => hG t
  unfold envPay
  linarith

/-- The strategy is strictly increasing if `p₀ < 1`. The weights depend on `x`, so this does not
follow from the monotonicity of the `β⁽ⁿ⁾` alone. -/
theorem entryFirstBid_strictMonoOn (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) (h0 : p 0 < 1) :
    StrictMonoOn (entryFirstBid D N p) (halfSupport D.ω) := by
  have hG := mixG_strictMonoOn D hp h1 h0
  have hc := mixG_continuous D N p
  intro x hx y hy hxy
  have hy0 := hx.1.trans_lt hxy
  have hsub : Set.Icc 0 y ⊆ halfSupport D.ω := fun t ht => half_of_le hy ht.1 ht.2
  have hGy := mixG_pos D hp h1 hy0
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, entryFirstBid_zero]
    refine div_pos ?_ hGy
    rw [← envPay_zero (mixG D N p)]
    exact envPay_strictMono hG hsub le_rfl hy0
  · have h2 := (envPay_increment hG.monotoneOn hsub hx.1 hxy.le).1
    have h3 : entryFirstBid D N p x < x := by
      have hGx := mixG_pos D hp h1 h
      rw [entryFirstBid, div_lt_iff₀ hGx, envPay]
      have : 0 < ∫ t in (0 : ℝ)..x, mixG D N p t :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
          (fun t ht => mixG_pos D hp h1 ht.1) h
      linarith
    have h4 := mul_pos (sub_pos.2 h3) (sub_pos.2 (hG hx hy hxy))
    have h5 := mixG_mul_entryFirstBid D hp h1 hx.1
    have h6 : entryFirstBid D N p y = envPay (mixG D N p) y / mixG D N p y := rfl
    rw [h6, lt_div_iff₀ hGy]
    linarith

theorem entryFirstBid_continuousOn (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) :
    ContinuousOn (entryFirstBid D N p) (openSupport D.ω) := by
  have hc := mixG_continuous D N p
  have hc' : Continuous (envPay (mixG D N p)) := (continuous_id.mul hc).sub
    (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0)
  exact hc'.continuousOn.div hc.continuousOn fun x hx => (mixG_pos D hp h1 hx.1).ne'

/-- **p. 33** (Krishna): `m^I = G β`: the expected payment in the first-price auction is the bid
times the probability of winning. -/
theorem entryFirst_payment (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) :
    entryPayment P (entryFirst ι) D β i b = entryWin P (entryFirst ι) D β i b * b := by
  rw [entryWin, ← Participation.condE_mul_const]
  refine Participation.condE_congr fun A hA => ?_
  simp only [Format.interimPayment, entryFirst, firstPrice_payment, Function.update_self]
  exact integral_mul_const _ _

omit [Fintype ι] [DecidableEq ι] in
theorem entryFirst_isMeasurable (A : Finset ι) : (entryFirst ι A).IsMeasurable :=
  firstPrice_isMeasurable 0

omit [Fintype ι] [DecidableEq ι] in
theorem entryFirst_paysAtMostBid (A : Finset ι) : PaysAtMostBid (entryFirst ι A) :=
  firstPrice_paysAtMostBid

/-- **p. 34** (Krishna), the equilibrium: if a participant does not know for sure that he is alone,
`β(x) = ∑ (p_n F(x)ⁿ / G(x)) β⁽ⁿ⁾(x)` is a strictly increasing symmetric equilibrium of the
first-price auction with an uncertain number of bidders. For every `x ∈ [0, ω)` the bid `β(x)` is
optimal against all bids. -/
theorem claim_3_j_isEq [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 < 1)
    (D : ValueDist) :
    IsIncreasingEntryEq P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) := by
  have := D.isProbabilityMeasure_law
  have hnn := beliefs_nonneg hp
  have h1 := beliefs_sum hp
  have hβ := entryFirstBid_strictMonoOn D hnn h1 h0
  have hz0 := (entryFirstBid_zero D (Fintype.card ι) p).ge
  have hz := zero_mem_half D.ω_pos
  refine entryEq_of_payment entryFirst_paysAtMostBid entryFirst_isMeasurable (fun _ => rfl) hp hβ
    hz0 (entryFirstBid_continuousOn D hnn h1) (fun i z hz' => ?_) fun i b hb habove z hz' => ?_
  · rw [entryFirst_payment, entryWin_eq hp hβ hz' (fun _ => hz0.trans
      (hβ.monotoneOn hz hz' hz'.1)), mixG_mul_entryFirstBid D hnn h1 hz'.1]
  · -- a bid above all others wins for sure
    have hW : entryWin P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) i b = 1 := by
      rw [← Participation.condE_one (P := P) i]
      refine Participation.condE_congr fun A hA => ?_
      have h2 : D.law.real {y | entryFirstBid D (Fintype.card ι) p y < b} = 1 := by
        rw [← probReal_univ (μ := D.law)]
        refine measureReal_congr ?_
        filter_upwards [D.ae_mem_openSupport] with y hy
        exact propext ⟨fun _ => trivial, fun _ => habove y hy⟩
      have h3 := half_winChance' (ι := {j // j ∈ A}) (r := 0) hβ ⟨i, hA⟩ hb
      rw [h2, one_pow] at h3
      exact h3
    rw [entryFirst_payment, hW, one_mul, ← mixG_mul_entryFirstBid D hnn h1 hz'.1]
    have h3 : entryFirstBid D (Fintype.card ι) p z ≤ b := by
      rcases hz'.1.eq_or_lt with h | h
      · rw [← h, entryFirstBid_zero]; exact hb
      · exact (habove z (open_of_half hz' h)).le
    have h4 : mixG D (Fintype.card ι) p z ≤ 1 := by
      rw [← h1]
      exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (hnn n)
        (pow_le_one₀ (D.F_nonneg z) (D.F_le_one z))
    exact (mul_le_of_le_one_left (entryFirstBid_mem D hnn hz'.1).1 h4).trans h3

/-- **p. 34** (Krishna), the derivation from revenue equivalence: `m^I = m^II` determines `β`. -/
theorem claim_3_j_necessary [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist}
    {β : ℝ → ℝ} (h : IsIncreasingEntryEq P (entryFirst ι) D β) :
    Set.EqOn β (entryFirstBid D (Fintype.card ι) p) (halfSupport D.ω) := by
  have i : ι := Classical.arbitrary ι
  have hnn := beliefs_nonneg hp
  have h1 := beliefs_sum hp
  have hz := zero_mem_half D.ω_pos
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have h0 := entryPayment_zero entryFirst_paysAtMostBid entryFirst_isMeasurable hm h.isEq i
  have key : ∀ x ∈ openSupport D.ω, β x = entryFirstBid D (Fintype.card ι) p x := by
    intro x hx
    have hx' := openSupport_subset_half _ hx
    have h2 := (claim_3_h hp h i h0 hx').1
    rw [entryFirst_payment, entryWin_eq hp h.strictMono hx' fun A => h.sold A x hx'] at h2
    rw [entryFirstBid, eq_div_iff (mixG_pos D hnn h1 hx.1).ne', mul_comm, h2]
  intro x hx
  rcases hx.1.eq_or_lt with hx0 | hx0
  · rw [← hx0, entryFirstBid_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (h.sold ∅ 0 hz)
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    have hpos : 0 < min ε c := lt_min hε hc.1
    have hm' : min ε c ∈ openSupport D.ω :=
      ⟨hpos, (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans_lt hc.2⟩
    have h3 := h.strictMono hz (openSupport_subset_half _ hm') hpos
    rw [key _ hm'] at h3
    linarith [(entryFirstBid_mem D (N := Fintype.card ι) hnn hpos.le).2, min_le_left ε c]
  · exact key x (open_of_half hx hx0)

/-- **p. 34** (Krishna): if `p₀ < 1`, the first-price auction with an uncertain number of bidders
has exactly one strictly increasing symmetric equilibrium with nonnegative bids, on `[0, ω)`: the
weighted average of the `β⁽ⁿ⁾`. -/
theorem claim_3_j [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 < 1) (D : ValueDist)
    (β : ℝ → ℝ) : IsIncreasingEntryEq P (entryFirst ι) D β ↔
      Set.EqOn β (entryFirstBid D (Fintype.card ι) p) (halfSupport D.ω) := by
  refine ⟨claim_3_j_necessary hp, fun heq => ?_⟩
  have hh := claim_3_j_isEq hp h0 D
  have := D.isProbabilityMeasure_law
  have hs : StrictMonoOn β (halfSupport D.ω) := hh.strictMono.congr heq.symm
  have hae : ∀ᵐ t ∂D.law, β t = entryFirstBid D (Fintype.card ι) p t :=
    D.ae_mem_openSupport.mono fun x hx => heq (openSupport_subset_half _ hx)
  have hpay : ∀ (i : ι) x b, entryPayoff P (entryFirst ι) D β i x b =
      entryPayoff P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) i x b := by
    intro i x b
    refine Participation.condE_congr fun A hA => integral_congr_ae ?_
    have hall : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∈ A} => D.law), ∀ j,
        β (y j) = entryFirstBid D (Fintype.card ι) p (y j) :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
    exact hall.mono fun y hy => by simp only [hy]
  refine ⟨fun i x hx b => ?_, hs, fun A x hx => (hh.sold A x hx).trans_eq (heq hx).symm,
    fun A i x _ => (entryFirst_paysAtMostBid A).integrable (entryFirst_isMeasurable A)
      (half_aemeasurable hs.monotoneOn) i _⟩
  rw [hpay, hpay, heq hx]
  exact hh.isEq i x hx b

/-- If a participant is alone for sure (`p₀ = 1`), the formula gives the bid `0`, and the
first-price auction has no strictly increasing symmetric equilibrium. So `p₀ < 1` is needed. -/
theorem claim_3_j_alone [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 = 1)
    (D : ValueDist) : (∀ x ∈ halfSupport D.ω, entryFirstBid D (Fintype.card ι) p x = 0) ∧
      ¬ ∃ β, IsIncreasingEntryEq P (entryFirst ι) D β := by
  have hnn := beliefs_nonneg hp
  have h1 := beliefs_sum hp
  have hN : 0 ∈ Finset.range (Fintype.card ι) := Finset.mem_range.2 Fintype.card_pos
  have h2 : ∀ n ∈ Finset.range (Fintype.card ι), n ≠ 0 → p n = 0 := by
    rw [← Finset.add_sum_erase _ _ hN, h0, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun n _ => hnn n] at h1
    exact fun n hn hn0 => h1 n (Finset.mem_erase.2 ⟨hn0, hn⟩)
  have h3 : ∀ x, entryFirstBid D (Fintype.card ι) p x = 0 := fun x => by
    rw [entryFirstBid, envPay_mixG, Finset.sum_eq_single_of_mem 0 hN fun n hn hn0 => by
      rw [h2 n hn hn0, zero_mul]]
    simp [envPay]
  refine ⟨fun x _ => h3 x, fun ⟨β, h⟩ => ?_⟩
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hz := zero_mem_half D.ω_pos
  have hc' := openSupport_subset_half _ hc
  have h4 := h.strictMono hz hc' hc.1
  rw [claim_3_j_necessary hp h hz, claim_3_j_necessary hp h hc', h3, h3] at h4
  exact lt_irrefl _ h4

/-! ### Revenue, and an instance -/

/-- **pp. 33-34** (Krishna): with an uncertain number of bidders, the first-price and the
second-price auction yield the same expected revenue. -/
theorem claim_3_i_j_revenue [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 < 1)
    {D : ValueDist} (hD : Integrable (fun x => x) D.law) :
    entryRevenue P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) =
      entryRevenue P (entrySecond ι) D fun x => x := by
  have h := claim_3_j_isEq hp h0 D
  have h' := claim_3_i_isEq P D
  have hP' : ∀ A : Finset ι, PaysAtMostBid (entrySecond ι A) := fun A => secondPrice_paysAtMostBid'
  have hM' : ∀ A : Finset ι, (entrySecond ι A).IsMeasurable := fun A => secondPrice_isMeasurable 0
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have hm' := half_aemeasurable h'.strictMono.monotoneOn
  have z := entryPayment_zero entryFirst_paysAtMostBid entryFirst_isMeasurable hm h.isEq
  have z' := entryPayment_zero hP' hM' hm' h'.isEq
  have e := entry_integrable_exAnte (M := entryFirst ι) entryFirst_paysAtMostBid
    entryFirst_isMeasurable hD hm
    fun x hx => (entryFirstBid_mem D (beliefs_nonneg hp) hx.1.le).2
  have e' := entry_integrable_exAnte hP' hM' hD hm' fun x _ => le_rfl
  exact claim_3_h_revenue hp entryFirst_isMeasurable hM' h h' z z' e e'

/-- An instance: at least two potential bidders who take part independently with probability
`q ∈ (0, 1]`. -/
theorem independentEntry_equilibria [Nontrivial ι] {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1)
    (D : ValueDist) : IsIncreasingEntryEq (independentEntry ι h0 h1) (entryFirst ι) D
        (entryFirstBid D (Fintype.card ι) (binomialBelief (Fintype.card ι) q)) ∧
      IsIncreasingEntryEq (independentEntry ι h0 h1) (entrySecond ι) D fun x => x := by
  have h2 := Fintype.one_lt_card (α := ι)
  have h3 : binomialBelief (Fintype.card ι) q 0 < 1 := by
    rw [binomialBelief, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  exact ⟨claim_3_j_isEq (independentEntry_beliefs h0 h1) h3 D, claim_3_i_isEq _ D⟩

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The war of attrition

Krishna, *Auction Theory*, Problem 3.1 (p. 34). Two bidders; the bidder with the higher bid wins and
both pay the losing bid.

* `warOfAttrition`: the auction, with `warOfAttrition_payment`.
* `attritionBid`: `β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy = ∫₀ˣ y λ(y) dy`, with the hazard rate `λ`.
* `problem_3_1_a`: revenue equivalence gives this strategy, and only this one; it is an equilibrium
  against all bids, at every value below `ω`.
* `attritionBid_unbounded`, `problem_3_1_top`: the bids are unbounded, so if `ω` is finite, a bidder
  with value `ω` has no optimal bid.
* `problem_3_1_b`: for uniform values `β(x) = -x - ln(1 - x)` and the seller's revenue is `1/3`.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rules -/

variable (ι) in
/-- **The war of attrition** (Krishna, Problem 3.1): the highest bidder gets the object and pays the
highest competing bid; a loser pays his own bid. With two bidders both pay the losing bid. A
negative bid stands for staying out and costs nothing. -/
noncomputable def warOfAttrition : Format ι where
  reserve := 0
  payWin b i := max (highestRival b i) 0
  payLose b i := max (b i) 0

theorem warOfAttrition_isMeasurable : (warOfAttrition ι).IsMeasurable :=
  ⟨fun i => (measurable_highestRival i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

theorem warOfAttrition_paysAtMostBid [Nontrivial ι] : PaysAtMostBid (warOfAttrition ι) :=
  ⟨fun _ _ hi => ⟨le_max_right _ _, max_le_max (highestRival_le_of_mem_winners hi) le_rfl⟩,
    fun _ _ => ⟨le_max_right _ _, le_rfl⟩⟩

/-- A bidder pays the smaller one of his bid and the highest competing bid, whether he wins or
not. -/
theorem warOfAttrition_payment [Nontrivial ι] (b : ι → ℝ) (i : ι) :
    (warOfAttrition ι).payment b i = min (max (highestRival b i) 0) (max (b i) 0) := by
  simp only [Format.payment, warOfAttrition]
  rcases lt_trichotomy (highestRival b i) (b i) with h | h | h
  · rw [min_eq_left (max_le_max h.le le_rfl)]
    rcases lt_or_ge (b i) 0 with h0 | h0
    · rw [winProb_of_lt_reserve h0, max_eq_right h0.le, max_eq_right (h.trans h0).le]
      ring
    · rw [winProb_of_forall_lt h0 ((highestRival_lt_iff b i _).1 h)]
      ring
  · rw [h, min_self]
    ring
  · obtain ⟨j, hj, hb⟩ := exists_highestRival_eq b i
    rw [min_eq_right (max_le_max h.le le_rfl), winProb_of_lt (j := j) (by rwa [← hb])]
    ring

/-- With two bidders, both pay the losing bid. -/
theorem warOfAttrition_two (h2 : Fintype.card ι = 2) {i j : ι} (hij : j ≠ i) (b : ι → ℝ) :
    (warOfAttrition ι).payment b i = min (max (b j) 0) (max (b i) 0) ∧
      (warOfAttrition ι).payment b j = (warOfAttrition ι).payment b i := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have key : ∀ k l : ι, l ≠ k → highestRival b k = b l := by
    intro k l hkl
    refine orderStat_one_eq_of_forall_le (i := (⟨l, hkl⟩ : {j // j ≠ k})) (fun m => ?_)
    have hs : Subsingleton {j // j ≠ k} := Fintype.card_le_one_iff_subsingleton.1 (by simp; omega)
    rw [Subsingleton.elim m ⟨l, hkl⟩]
  rw [warOfAttrition_payment, warOfAttrition_payment, key i j hij, key j i hij.symm]
  exact ⟨rfl, min_comm _ _⟩

/-- The expected payment at the bid `β(z)` if the other bidder follows `β`:
`(1 - F(z)) β(z) + ∫₀ᶻ β(y) f(y) dy`. -/
theorem warOfAttrition_interimPayment (h2 : Fintype.card ι = 2) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => β y * D.f y) volume 0 z ∧
      (warOfAttrition ι).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        (1 - D.F z) * β z + ∫ y in (0 : ℝ)..z, β y * D.f y := by
  have := D.isProbabilityMeasure_law
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have hz0 := zero_mem_half D.ω_pos
  have hnn : ∀ t ∈ halfSupport D.ω, 0 ≤ β t := fun t ht => h0.trans (hβ.monotoneOn hz0 ht ht.1)
  have hsub : ∀ y ∈ Set.Ioc 0 z, y ∈ halfSupport D.ω := fun y hy => half_of_le hz hy.1.le hy.2
  have hi : IntervalIntegrable (fun y => β y * D.f y) volume 0 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1]
    refine Integrable.bdd_mul (c := β z) D.f_int.integrableOn
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hβ.monotoneOn.mono hsub)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (hnn y (hsub y hy))]
    exact hβ.monotoneOn (hsub y hy) hz hy.2
  refine ⟨hi, ?_⟩
  have hm := half_aemeasurable hβ.monotoneOn
  have h1 : (warOfAttrition ι).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      ∫ y : ι → ℝ, min (max (β (y j)) 0) (max (β z) 0) ∂(Measure.pi fun _ => D.law) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(warOfAttrition_two h2 hj _).1, Function.update_self, Function.update_of_ne hj]
  have hmp := measurePreserving_eval (fun _ : ι => D.law) j
  have h3 : ∫ y : ι → ℝ, min (max (β (y j)) 0) (max (β z) 0) ∂(Measure.pi fun _ => D.law) =
      ∫ t, min (max (β t) 0) (max (β z) 0) ∂D.law := by
    have h4 : AEStronglyMeasurable (fun t => min (max (β t) 0) (max (β z) 0))
        ((Measure.pi fun _ : ι => D.law).map fun y => y j) := by
      rw [hmp.map_eq]
      exact ((hm.max aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable h4, hmp.map_eq]
  have h5 : ∫ t, min (max (β t) 0) (max (β z) 0) ∂D.law =
      ∫ t, (β z - (Set.Ioc 0 z).indicator (fun t => β z - β t) t) ∂D.law := by
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    have ht' := openSupport_subset_half _ ht
    rw [max_eq_left (hnn t ht'), max_eq_left (hnn z hz)]
    by_cases h : t ≤ z
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 z from ⟨ht.1, h⟩),
        min_eq_left (hβ.monotoneOn ht' hz h)]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 z from fun h' => h h'.2),
        min_eq_right (hβ.monotoneOn hz ht' (not_le.1 h).le), sub_zero]
  have hbd : Integrable ((Set.Ioc 0 z).indicator fun t => β z - β t) D.law := by
    refine Integrable.of_bound ((aemeasurable_const.sub hm).indicator
      measurableSet_Ioc).aestronglyMeasurable (β z) (Eventually.of_forall fun t => ?_)
    by_cases h : t ∈ Set.Ioc 0 z
    · have a1 := hβ.monotoneOn (hsub t h) hz h.2
      have a2 := hnn t (hsub t h)
      rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact hnn z hz
  have h6 : ∫ y in (0 : ℝ)..z, (β z - β y) * D.f y =
      β z * D.F z - ∫ y in (0 : ℝ)..z, β y * D.f y := by
    rw [D.F_eq_integral z, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (D.f_int.intervalIntegrable.const_mul _) hi]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [h1, h3, h5, integral_sub (integrable_const _) hbd, integral_const, probReal_univ, one_smul,
    integral_indicator measurableSet_Ioc, D.setIntegral_law _ measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hz.1, h6]
  ring

/-! ### The strategy -/

/-- **Problem 3.1** (Krishna, p. 34), the bid in the war of attrition:
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy`. -/
noncomputable def attritionBid (D : ValueDist) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, y * D.hazardRate y

theorem attrition_integrable (D : ValueDist) {x : ℝ} (hx : x ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => y * D.hazardRate y) volume 0 x :=
  (D.integral_hazardRate hx.1 hx.2).1.continuousOn_mul continuousOn_id

theorem attritionBid_zero (D : ValueDist) : attritionBid D 0 = 0 := by simp [attritionBid]

theorem attritionBid_sub (D : ValueDist) {x y : ℝ} (hx : x ∈ halfSupport D.ω)
    (hy : y ∈ halfSupport D.ω) :
    attritionBid D y - attritionBid D x = ∫ t in x..y, t * D.hazardRate t :=
  intervalIntegral.integral_interval_sub_left (attrition_integrable D hy)
    (attrition_integrable D hx)

theorem attritionBid_strictMonoOn (D : ValueDist) :
    StrictMonoOn (attritionBid D) (halfSupport D.ω) := by
  intro x hx y hy hxy
  rw [← sub_pos, attritionBid_sub D hx hy]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((attrition_integrable D hx).symm.trans (attrition_integrable D hy)) (fun t ht => ?_) hxy
  have h0 := hx.1.trans_lt ht.1
  exact mul_pos h0 (D.hazardRate_pos ⟨h0, (EReal.coe_lt_coe_iff.2 ht.2).trans hy.2⟩)

theorem hasDerivAt_attritionBid (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (attritionBid D) (x * D.hazardRate x) x := by
  have hc : ContinuousOn (fun y => y * D.hazardRate y) (openSupport D.ω) :=
    continuousOn_id.mul D.hazardRate_continuousOn
  have hn := (isOpen_openSupport D.ω).mem_nhds hx
  exact intervalIntegral.integral_hasDerivAt_right
    (attrition_integrable D (openSupport_subset_half _ hx))
    ⟨_, hn, hc.aestronglyMeasurable (measurableSet_openSupport _)⟩ (hc.continuousAt hn)

/-- The bids in the war of attrition are unbounded, whatever the distribution of values. -/
theorem attritionBid_unbounded (D : ValueDist) (b : ℝ) :
    ∃ y ∈ openSupport D.ω, b ≤ attritionBid D y := by
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hc' := openSupport_subset_half _ hc
  have := upperEnd_neBot D.ω_pos
  have h1 := D.equation_A_4.eventually_ge_atTop
    (b / c + ∫ t in (0 : ℝ)..c, D.hazardRate t)
  obtain ⟨y, hy, hcy⟩ := (h1.and (eventually_upperEnd hc.2)).exists
  have h0y : 0 ≤ y := hc.1.le.trans hcy.1.le
  have hy' : y ∈ halfSupport D.ω := ⟨h0y, hcy.2⟩
  refine ⟨y, ⟨hc.1.trans hcy.1, hcy.2⟩, ?_⟩
  have i1 := (D.integral_hazardRate h0y hcy.2).1
  have i2 := (D.integral_hazardRate hc'.1 hc'.2).1
  have h2 : ∫ t in c..y, c * D.hazardRate t ≤ ∫ t in c..y, t * D.hazardRate t :=
    intervalIntegral.integral_mono_on hcy.1.le ((i2.symm.trans i1).const_mul _)
      ((attrition_integrable D hc').symm.trans (attrition_integrable D hy')) fun t ht =>
        mul_le_mul_of_nonneg_right ht.1 (D.hazardRate_nonneg t)
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left i1 i2, ← attritionBid_sub D hc' hy'] at h2
  have h4 := (attritionBid_strictMonoOn D).monotoneOn (zero_mem_half D.ω_pos) hc' hc'.1
  rw [attritionBid_zero] at h4
  have h5 := mul_le_mul_of_nonneg_left (sub_le_sub_right hy (∫ t in (0 : ℝ)..c, D.hazardRate t))
    hc.1.le
  rw [add_sub_cancel_right, mul_div_cancel₀ _ hc.1.ne'] at h5
  linarith

/-! ### Problem 3.1 a -/

/-- The expected payment in the war of attrition if both follow `attritionBid` is the one that
revenue equivalence requires, `∫₀ᶻ y f(y) dy`. -/
theorem attritionBid_payment (h2 : Fintype.card ι = 2) (D : ValueDist) (i : ι) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (warOfAttrition ι).interimPayment (fun _ => D.law) (fun _ => attritionBid D) i
      (attritionBid D z) = envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := by
  have hβ := attritionBid_strictMonoOn D
  obtain ⟨hi, hpay⟩ := warOfAttrition_interimPayment h2 hβ (attritionBid_zero D).ge i hz
  have hopen : ∀ y ∈ Set.Ioo 0 z, y ∈ openSupport D.ω := fun y hy =>
    ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hz.2⟩
  have hc1 : ContinuousOn (attritionBid D) (Set.Icc 0 z) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun y => y * D.hazardRate y) (a := 0) (b := z) (μ := volume) (by
        rw [Set.uIcc_of_le hz.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).1 (attrition_integrable D hz))
    rwa [Set.uIcc_of_le hz.1] at h
  have hc2 : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, attritionBid D y * D.f y)
      (Set.Icc 0 z) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun y => attritionBid D y * D.f y) (a := 0) (b := z) (μ := volume) (by
        rw [Set.uIcc_of_le hz.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).1 hi)
    rwa [Set.uIcc_of_le hz.1] at h
  have hd : ∀ y ∈ Set.Ioo 0 z, HasDerivAt (fun x => (1 - D.F x) * attritionBid D x +
      ∫ y in (0 : ℝ)..x, attritionBid D y * D.f y) (y * D.f y) y := by
    intro y hy
    have hy' := hopen y hy
    have hn := (isOpen_openSupport D.ω).mem_nhds hy'
    have hβc : ContinuousOn (attritionBid D) (openSupport D.ω) := fun t ht =>
      (hasDerivAt_attritionBid D ht).continuousAt.continuousWithinAt
    have hcf : ContinuousOn (fun y => attritionBid D y * D.f y) (openSupport D.ω) :=
      hβc.mul D.f_continuousOn
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (warOfAttrition_interimPayment h2 hβ (attritionBid_zero D).ge i
        (openSupport_subset_half _ hy')).1
      ⟨_, hn, hcf.aestronglyMeasurable (measurableSet_openSupport _)⟩ (hcf.continuousAt hn)
    refine ((((D.hasDerivAt_F hy').const_sub 1).mul (hasDerivAt_attritionBid D hy')).add
      h1).congr_deriv ?_
    have := (D.one_sub_F_pos hy'.2).ne'
    rw [hazardRate]
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => y * D.f y) volume 0 z :=
    D.f_int.intervalIntegrable.continuousOn_mul continuousOn_id
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    (((continuous_const.sub D.F_continuous).continuousOn.mul hc1).add hc2) hd hint
  have h4 := envPay_F_pow D (le_refl 1) hz.1
  have h5 : ∀ y, highestPDF D 1 y = D.f y := fun y => by simp [highestPDF]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at h3
  simp only [h5, h3, attritionBid_zero, intervalIntegral.integral_same, mul_zero, add_zero,
    sub_zero] at h4
  rw [hpay, h2, h4]

/-- **Problem 3.1 a** (Krishna, p. 34), the equilibrium: in the war of attrition with two bidders,
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy` is a strictly increasing symmetric equilibrium. For every value
`x ∈ [0, ω)`, the bid `β(x)` is optimal against all bids. -/
theorem problem_3_1_a_isEq (h2 : Fintype.card ι = 2) (D : ValueDist) :
    IsIncreasingEq (warOfAttrition ι) D (attritionBid D) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine warOfAttrition_paysAtMostBid.eq_of_payment warOfAttrition_isMeasurable rfl
    (attritionBid_strictMonoOn D) (attritionBid_zero D).ge
    (fun x hx => (hasDerivAt_attritionBid D hx).continuousAt.continuousWithinAt)
    (fun i z hz => attritionBid_payment h2 D i hz) fun i b _ habove _ _ => ?_
  obtain ⟨y, hy, hle⟩ := attritionBid_unbounded D b
  exact absurd (habove y hy) (not_lt.2 hle)

/-- **Problem 3.1 a** (Krishna, p. 34), the derivation from revenue equivalence: a strictly
increasing symmetric equilibrium of the war of attrition with nonnegative bids must be
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy` for `x ∈ [0, ω)`. Differentiability is not assumed. -/
theorem problem_3_1_a_necessary (h2 : Fintype.card ι = 2) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (warOfAttrition ι) D β) :
    Set.EqOn β (attritionBid D) (halfSupport D.ω) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have i : ι := Classical.arbitrary ι
  have h0 : 0 ≤ β 0 := h.sold 0 (zero_mem_half D.ω_pos)
  have hβ' := attritionBid_strictMonoOn D
  set δ : ℝ → ℝ := fun y => β y - attritionBid D y with hδ
  have hδi : ∀ x ∈ halfSupport D.ω, IntervalIntegrable (fun y => δ y * D.f y) volume 0 x :=
    fun x hx => ((warOfAttrition_interimPayment h2 h.strictMono h0 i hx).1.sub
      (warOfAttrition_interimPayment h2 hβ' (attritionBid_zero D).ge i hx).1).congr
        fun y _ => by simp only [hδ]; ring
  -- the difference `δ` of two solutions satisfies `(1 - F) δ + ∫ δ f = 0`
  have hE : ∀ x ∈ halfSupport D.ω, (1 - D.F x) * δ x + ∫ y in (0 : ℝ)..x, δ y * D.f y = 0 := by
    intro x hx
    obtain ⟨i1, p1⟩ := warOfAttrition_interimPayment h2 h.strictMono h0 i hx
    obtain ⟨i2, p2⟩ := warOfAttrition_interimPayment h2 hβ' (attritionBid_zero D).ge i hx
    have e1 := increasingEq_payment warOfAttrition_isMeasurable h i hx
    rw [warOfAttrition_paysAtMostBid.payment_zero warOfAttrition_isMeasurable h i, zero_add,
      ← attritionBid_payment h2 D i hx, p1, p2] at e1
    have e2 : ∫ y in (0 : ℝ)..x, δ y * D.f y = (∫ y in (0 : ℝ)..x, β y * D.f y) -
        ∫ y in (0 : ℝ)..x, attritionBid D y * D.f y := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun y _ => by simp only [hδ]; ring
    rw [e2]
    simp only [hδ]
    linarith
  set W : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, δ y * D.f y with hW
  intro x hx
  have hpos : ∀ y ∈ halfSupport D.ω, 0 < 1 - D.F y := fun y hy => D.one_sub_F_pos hy.2
  have hWc : ∀ z ∈ halfSupport D.ω, ContinuousOn W (Set.Icc 0 z) := by
    intro z hz
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun y => δ y * D.f y) (a := 0) (b := z) (μ := volume) (by
        rw [Set.uIcc_of_le hz.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).1 (hδi z hz))
    rwa [Set.uIcc_of_le hz.1] at h
  have hδeq : ∀ y ∈ halfSupport D.ω, δ y = -W y / (1 - D.F y) := fun y hy => by
    have := hE y hy
    rw [eq_div_iff (hpos y hy).ne']
    linarith
  have hδc : ContinuousOn δ (openSupport D.ω) := by
    intro y hy
    obtain ⟨c, hyc, hcω⟩ := exists_real_between hy.2
    have hcm : c ∈ halfSupport D.ω := ⟨hy.1.le.trans hyc.le, hcω⟩
    have h1 : ContinuousAt W y := (hWc c hcm).continuousAt (Icc_mem_nhds hy.1 hyc)
    have h2 : ContinuousAt (fun y => -W y / (1 - D.F y)) y :=
      h1.neg.div (continuous_const.sub D.F_continuous).continuousAt
        (hpos y (openSupport_subset_half _ hy)).ne'
    refine (h2.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hy] with t ht
    exact hδeq t (openSupport_subset_half _ ht)
  have hsub : ∀ y ∈ Set.Icc 0 x, y ∈ halfSupport D.ω := fun y hy => half_of_le hx hy.1 hy.2
  have hd : ∀ y ∈ Set.Ioo 0 x, HasDerivAt (fun y => W y / (1 - D.F y)) 0 y := by
    intro y hy
    have hy' : y ∈ openSupport D.ω := ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hx.2⟩
    have hy'' := openSupport_subset_half _ hy'
    have hn := (isOpen_openSupport D.ω).mem_nhds hy'
    have hcf := hδc.mul D.f_continuousOn
    have h1 : HasDerivAt W (δ y * D.f y) y := intervalIntegral.integral_hasDerivAt_right
      (hδi y hy'') ⟨_, hn, hcf.aestronglyMeasurable (measurableSet_openSupport _)⟩
      (hcf.continuousAt hn)
    refine (h1.div ((D.hasDerivAt_F hy').const_sub 1) (hpos y hy'').ne').congr_deriv ?_
    rw [hδeq y hy'']
    have := (hpos y hy'').ne'
    field_simp
    ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((hWc x hx).div (continuous_const.sub D.F_continuous).continuousOn
      fun y hy => (hpos y (hsub y hy)).ne') hd intervalIntegrable_const
  have h4 : W 0 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_zero, Pi.div_apply, Pi.div_apply, h4, zero_div, sub_zero] at h3
  simp only [Pi.sub_apply] at h3
  have h5 := hδeq x hx
  rw [neg_div, ← h3, neg_zero] at h5
  exact sub_eq_zero.1 h5

/-- **Problem 3.1 a** (Krishna, p. 34): the war of attrition with two bidders has exactly one
strictly increasing symmetric equilibrium with nonnegative bids,
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy` for `x ∈ [0, ω)`. -/
theorem problem_3_1_a (h2 : Fintype.card ι = 2) (D : ValueDist) (β : ℝ → ℝ) :
    IsIncreasingEq (warOfAttrition ι) D β ↔ Set.EqOn β (attritionBid D) (halfSupport D.ω) :=
  ⟨problem_3_1_a_necessary h2, fun h =>
    (problem_3_1_a_isEq h2 D).congr warOfAttrition_isMeasurable h.symm⟩

/-- If `ω` is finite, a bidder with value `ω` has no optimal bid in this equilibrium: a higher bid
is always better. The equilibrium is an equilibrium at all other values, which have probability one.
-/
theorem problem_3_1_top (h2 : Fintype.card ι = 2) (D : ValueDist) {w : ℝ} (hw : D.ω = w) (i : ι)
    (b : ℝ) : ∃ b', (warOfAttrition ι).interimPayoff (fun _ => D.law)
        (fun _ => attritionBid D) i w b <
      (warOfAttrition ι).interimPayoff (fun _ => D.law) (fun _ => attritionBid D) i w b' := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact warOfAttrition_paysAtMostBid.no_optimal_at_top warOfAttrition_isMeasurable rfl hw
    (attritionBid_strictMonoOn D) (attritionBid_zero D).ge
    (fun x hx => (hasDerivAt_attritionBid D hx).continuousAt.continuousWithinAt)
    (fun i z hz => attritionBid_payment h2 D i hz) (attritionBid_unbounded D) i b

/-! ### Problem 3.1 b -/

/-- For uniform values on `[0, 1]`, `β(x) = -x - ln(1 - x)`. -/
theorem attritionBid_uniform {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    attritionBid (uniformDist 1 one_pos) x = -x - Real.log (1 - x) := by
  have hx' : x ∈ halfSupport (uniformDist 1 one_pos).ω := by rwa [uniformDist_ω, halfSupport_coe]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := x)
    (f := fun t => -t - Real.log (1 - t))
    (f' := fun t => t * (uniformDist 1 one_pos).hazardRate t) hx.1
    (continuousOn_neg.sub ((continuous_const.sub continuous_id').continuousOn.log
      fun t ht => (show 0 < 1 - t by linarith [ht.2, hx.2]).ne'))
    (fun t ht => by
      have h1 : 0 < 1 - t := by linarith [ht.2, hx.2]
      refine ((hasDerivAt_id t).neg.sub (((hasDerivAt_id t).const_sub 1).log h1.ne')).congr_deriv ?_
      rw [hazardRate, uniformDist_f one_pos ⟨ht.1, ht.2.trans hx.2⟩,
        uniformDist_F one_pos ⟨ht.1.le, (ht.2.trans hx.2).le⟩]
      simp only [id_eq, div_one]
      field_simp
      ring)
    (attrition_integrable _ hx')
  rw [attritionBid, h1]
  simp

/-- **Problem 3.1 b** (Krishna, p. 34): with two bidders and uniform values on `[0, 1]`, the
symmetric equilibrium of the war of attrition is `β(x) = -x - ln(1 - x)`, a bidder with value `x`
expects to pay `x² / 2`, and the expected revenue of the seller is `1/3`. -/
theorem problem_3_1_b (h2 : Fintype.card ι = 2) :
    IsIncreasingEq (warOfAttrition ι) (uniformDist 1 one_pos) (fun x => -x - Real.log (1 - x)) ∧
      (∀ i : ι, ∀ x ∈ Set.Ico (0 : ℝ) 1, (warOfAttrition ι).interimPayment
        (fun _ => (uniformDist 1 one_pos).law) (fun _ x => -x - Real.log (1 - x)) i
          (-x - Real.log (1 - x)) = x ^ 2 / 2) ∧
      (warOfAttrition ι).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ x => -x - Real.log (1 - x)) = 1 / 3 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have h : IsIncreasingEq (warOfAttrition ι) (uniformDist 1 one_pos)
      fun x => -x - Real.log (1 - x) := by
    refine (problem_3_1_a_isEq h2 _).congr warOfAttrition_isMeasurable fun x hx => ?_
    rw [uniformDist_ω, halfSupport_coe] at hx
    exact attritionBid_uniform hx
  have hD : Integrable (fun x => x) (uniformDist 1 one_pos).law :=
    integrable_id_of_finite _ (by rw [uniformDist_ω]; exact EReal.coe_lt_top 1)
  have hp := warOfAttrition_paysAtMostBid (ι := ι)
  have hm := warOfAttrition_isMeasurable (ι := ι)
  have h0 := hp.payment_zero hm h
  have hi := hp.integrable_exAnte hm h hD
  have e0 := example_3_1 hm h h0 hi
  have e1 := e0.1
  have e3 := e0.2.2
  have e2 : ∀ x : ℝ, ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * x ^ Fintype.card ι =
      x ^ 2 / 2 := fun x => by rw [h2]; push_cast; ring
  have e4 : ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) = 1 / 3 := by rw [h2]; norm_num
  rw [e4] at e3
  refine ⟨h, fun i x hx => ?_, e3⟩
  have e5 := e1 i x hx
  rw [e2] at e5
  exact e5

end Krishna.RevenueEquivalence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

set_option linter.style.longLine false
#print axioms Krishna.RevenueEquivalence.halfSupport
#print axioms Krishna.RevenueEquivalence.halfSupport_top
#print axioms Krishna.RevenueEquivalence.halfSupport_coe
#print axioms Krishna.RevenueEquivalence.halfSupport_subset_closed
#print axioms Krishna.RevenueEquivalence.openSupport_subset_half
#print axioms Krishna.RevenueEquivalence.halfSupport_eq_closed
#print axioms Krishna.RevenueEquivalence.zero_mem_half
#print axioms Krishna.RevenueEquivalence.half_of_le
#print axioms Krishna.RevenueEquivalence.open_of_half
#print axioms Krishna.RevenueEquivalence.envelope_monotoneOn
#print axioms Krishna.RevenueEquivalence.envelope_formula
#print axioms Krishna.RevenueEquivalence.envPay
#print axioms Krishna.RevenueEquivalence.envPay_zero
#print axioms Krishna.RevenueEquivalence.envelope_payment
#print axioms Krishna.RevenueEquivalence.envelope_winning_mono
#print axioms Krishna.RevenueEquivalence.envPay_increment
#print axioms Krishna.RevenueEquivalence.envelope_optimal
#print axioms Krishna.RevenueEquivalence.envPay_mono
#print axioms Krishna.RevenueEquivalence.envPay_nonneg
#print axioms Krishna.RevenueEquivalence.envPay_strictMono
#print axioms Krishna.RevenueEquivalence.envPay_eq_integral
#print axioms Krishna.RevenueEquivalence.IsStandardRule
#print axioms Krishna.RevenueEquivalence.claim_3_a
#print axioms Krishna.RevenueEquivalence.lotteryProb
#print axioms Krishna.RevenueEquivalence.lotteryProb_sum
#print axioms Krishna.RevenueEquivalence.claim_3_lottery
#print axioms Krishna.RevenueEquivalence.half_aemeasurable
#print axioms Krishna.RevenueEquivalence.half_law_eq_zero
#print axioms Krishna.RevenueEquivalence.half_law_lt
#print axioms Krishna.RevenueEquivalence.half_winChance'
#print axioms Krishna.RevenueEquivalence.half_winChance
#print axioms Krishna.RevenueEquivalence.winChance_nonneg'
#print axioms Krishna.RevenueEquivalence.winChance_le_one'
#print axioms Krishna.RevenueEquivalence.winChance_low
#print axioms Krishna.RevenueEquivalence.bid_cover
#print axioms Krishna.RevenueEquivalence.optimal_of_envPay
#print axioms Krishna.RevenueEquivalence.no_optimal_at_top
#print axioms Krishna.RevenueEquivalence.IsSymmetricEqBelow
#print axioms Krishna.RevenueEquivalence.isSymmetricEqBelow_iff
#print axioms Krishna.RevenueEquivalence.symmetricEq_below
#print axioms Krishna.RevenueEquivalence.symmetricEqBelow_iff_of_top
#print axioms Krishna.RevenueEquivalence.symmetricEqBelow_exAnte
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.mk
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.win
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.lose
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.payment
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.integrable
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.interim_nonneg
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.interim_nonpos_bid
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq.mk
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq.isEq
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq.strictMono
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq.sold
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq.integrable
#print axioms Krishna.RevenueEquivalence.IsIncreasingEq.congr
#print axioms Krishna.RevenueEquivalence.claim_3_b
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.isIncreasingEq
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.payment_zero
#print axioms Krishna.RevenueEquivalence.F_pow_mono
#print axioms Krishna.RevenueEquivalence.F_pow_strictMonoOn
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.eq_of_payment
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.no_optimal_at_top
#print axioms Krishna.RevenueEquivalence.envPay_F_pow
#print axioms Krishna.RevenueEquivalence.envPay_eq_bid
#print axioms Krishna.RevenueEquivalence.increasingEq_condition
#print axioms Krishna.RevenueEquivalence.increasingEq_payment
#print axioms Krishna.RevenueEquivalence.equation_3_2
#print axioms Krishna.RevenueEquivalence.equation_3_1
#print axioms Krishna.RevenueEquivalence.envPay_F_pow_mem
#print axioms Krishna.RevenueEquivalence.integrable_exAnte
#print axioms Krishna.RevenueEquivalence.proposition_3_1_revenue
#print axioms Krishna.RevenueEquivalence.proposition_3_1
#print axioms Krishna.RevenueEquivalence.PaysAtMostBid.integrable_exAnte
#print axioms Krishna.RevenueEquivalence.proposition_3_1_finite_mean
#print axioms Krishna.RevenueEquivalence.firstPrice_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.secondPrice_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.firstPrice_isIncreasingEq
#print axioms Krishna.RevenueEquivalence.secondPrice_isIncreasingEq
#print axioms Krishna.RevenueEquivalence.claim_3_first_second
#print axioms Krishna.RevenueEquivalence.envPay_uniform
#print axioms Krishna.RevenueEquivalence.integral_envPay_uniform
#print axioms Krishna.RevenueEquivalence.example_3_1
#print axioms Krishna.RevenueEquivalence.example_3_1_secondPrice
#print axioms Krishna.RevenueEquivalence.proposition_3_1_reserve_false
#print axioms Krishna.RevenueEquivalence.entryFeeFormat
#print axioms Krishna.RevenueEquivalence.proposition_3_1_weakly_false
#print axioms Krishna.RevenueEquivalence.symmetricEq_of_below
#print axioms Krishna.RevenueEquivalence.allPay
#print axioms Krishna.RevenueEquivalence.allPay_payment
#print axioms Krishna.RevenueEquivalence.allPay_isMeasurable
#print axioms Krishna.RevenueEquivalence.allPay_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.claim_3_c
#print axioms Krishna.RevenueEquivalence.allPayBid
#print axioms Krishna.RevenueEquivalence.allPayBid_eq
#print axioms Krishna.RevenueEquivalence.allPayBid_zero
#print axioms Krishna.RevenueEquivalence.allPayBid_nonneg
#print axioms Krishna.RevenueEquivalence.allPayBid_strictMonoOn
#print axioms Krishna.RevenueEquivalence.allPayBid_continuous
#print axioms Krishna.RevenueEquivalence.allPay_necessary
#print axioms Krishna.RevenueEquivalence.allPay_isIncreasingEq
#print axioms Krishna.RevenueEquivalence.allPay_isSymmetricEq
#print axioms Krishna.RevenueEquivalence.allPay_unique
#print axioms Krishna.RevenueEquivalence.allPay_payoff_eq_firstPrice
#print axioms Krishna.RevenueEquivalence.orderStat_comp_of_strictMonoOn
#print axioms Krishna.RevenueEquivalence.orderStat_quasiMeasurePreserving
#print axioms Krishna.RevenueEquivalence.secondBelowPDF
#print axioms Krishna.RevenueEquivalence.measurable_secondBelowPDF
#print axioms Krishna.RevenueEquivalence.secondBelowPDF_nonneg
#print axioms Krishna.RevenueEquivalence.secondBelowPDF_nonpos
#print axioms Krishna.RevenueEquivalence.rivalSecond_law_below
#print axioms Krishna.RevenueEquivalence.rivalSecond_integral
#print axioms Krishna.RevenueEquivalence.claim_3_d
#print axioms Krishna.RevenueEquivalence.map_rivals
#print axioms Krishna.RevenueEquivalence.secondRival
#print axioms Krishna.RevenueEquivalence.secondRival_update
#print axioms Krishna.RevenueEquivalence.measurable_secondRival
#print axioms Krishna.RevenueEquivalence.secondRival_le
#print axioms Krishna.RevenueEquivalence.secondRival_integral
#print axioms Krishna.RevenueEquivalence.thirdPrice
#print axioms Krishna.RevenueEquivalence.orderStat_three_eq
#print axioms Krishna.RevenueEquivalence.thirdPrice_payoff
#print axioms Krishna.RevenueEquivalence.thirdPrice_payment
#print axioms Krishna.RevenueEquivalence.thirdPrice_isMeasurable
#print axioms Krishna.RevenueEquivalence.thirdPrice_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.thirdPrice_payoff_update
#print axioms Krishna.RevenueEquivalence.winProb_update_of_lt
#print axioms Krishna.RevenueEquivalence.winProb_update_of_gt
#print axioms Krishna.RevenueEquivalence.thirdPrice_payoff_le_of_le
#print axioms Krishna.RevenueEquivalence.two_bids
#print axioms Krishna.RevenueEquivalence.claim_3_e
#print axioms Krishna.RevenueEquivalence.claim_3_f
#print axioms Krishna.RevenueEquivalence.claim_3_f_zero
#print axioms Krishna.RevenueEquivalence.rival_bids
#print axioms Krishna.RevenueEquivalence.rival_values_mem
#print axioms Krishna.RevenueEquivalence.ae_values_mem
#print axioms Krishna.RevenueEquivalence.thirdPrice_interimPayment
#print axioms Krishna.RevenueEquivalence.equation_3_4
#print axioms Krishna.RevenueEquivalence.equation_3_4_cond
#print axioms Krishna.RevenueEquivalence.equation_3_3
#print axioms Krishna.RevenueEquivalence.LogConcaveCDF
#print axioms Krishna.RevenueEquivalence.logConcave_iff
#print axioms Krishna.RevenueEquivalence.thirdPriceBid
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_zero
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_gt
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_eq
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_continuousOn
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_strictMono_half
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_strictMonoOn
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_integral
#print axioms Krishna.RevenueEquivalence.proposition_3_2_of_strictMono
#print axioms Krishna.RevenueEquivalence.proposition_3_2
#print axioms Krishna.RevenueEquivalence.proposition_3_2_closed
#print axioms Krishna.RevenueEquivalence.exists_continuousAt
#print axioms Krishna.RevenueEquivalence.thirdPrice_first_derivative
#print axioms Krishna.RevenueEquivalence.thirdPrice_necessary
#print axioms Krishna.RevenueEquivalence.proposition_3_2_unique
#print axioms Krishna.RevenueEquivalence.proposition_3_2_iff
#print axioms Krishna.RevenueEquivalence.claim_3_ranking
#print axioms Krishna.RevenueEquivalence.thirdPriceBid_undominated
#print axioms Krishna.RevenueEquivalence.example_thirdPrice_uniform
#print axioms Krishna.RevenueEquivalence.example_thirdPrice_exponential
#print axioms Krishna.RevenueEquivalence.tenthPowerDist
#print axioms Krishna.RevenueEquivalence.tenthPowerDist_ratio
#print axioms Krishna.RevenueEquivalence.tenthPowerDist_openSupport
#print axioms Krishna.RevenueEquivalence.tenthPowerDist_mono
#print axioms Krishna.RevenueEquivalence.proposition_3_2_logConcave_role
#print axioms Krishna.RevenueEquivalence.overbidGain
#print axioms Krishna.RevenueEquivalence.overbidLoss
#print axioms Krishna.RevenueEquivalence.rivalSecond_integrable
#print axioms Krishna.RevenueEquivalence.bid_mul_highestPDF_integrable
#print axioms Krishna.RevenueEquivalence.profit_mul_integrable
#print axioms Krishna.RevenueEquivalence.secondBelowPDF_total
#print axioms Krishna.RevenueEquivalence.thirdPrice_interimPayoff
#print axioms Krishna.RevenueEquivalence.overbidGain_eq
#print axioms Krishna.RevenueEquivalence.overbidLoss_eq
#print axioms Krishna.RevenueEquivalence.claim_3_g_identity
#print axioms Krishna.RevenueEquivalence.overbid_const_pos
#print axioms Krishna.RevenueEquivalence.overbidLoss_le
#print axioms Krishna.RevenueEquivalence.claim_3_g
#print axioms Krishna.RevenueEquivalence.overbidGain_order
#print axioms Krishna.RevenueEquivalence.overbidLoss_order
#print axioms Krishna.RevenueEquivalence.overbid_uniform
#print axioms Krishna.RevenueEquivalence.claim_3_g_printed_false
#print axioms Krishna.RevenueEquivalence.Participation
#print axioms Krishna.RevenueEquivalence.Participation.mk
#print axioms Krishna.RevenueEquivalence.Participation.prob
#print axioms Krishna.RevenueEquivalence.Participation.nonneg
#print axioms Krishna.RevenueEquivalence.Participation.sum_one
#print axioms Krishna.RevenueEquivalence.Participation.pos
#print axioms Krishna.RevenueEquivalence.Participation.inProb
#print axioms Krishna.RevenueEquivalence.Participation.condE
#print axioms Krishna.RevenueEquivalence.Participation.belief
#print axioms Krishna.RevenueEquivalence.Participation.inProb_pos
#print axioms Krishna.RevenueEquivalence.Participation.condE_mono
#print axioms Krishna.RevenueEquivalence.Participation.condE_nonneg
#print axioms Krishna.RevenueEquivalence.Participation.condE_congr
#print axioms Krishna.RevenueEquivalence.Participation.condE_mul_sub
#print axioms Krishna.RevenueEquivalence.Participation.condE_mul_const
#print axioms Krishna.RevenueEquivalence.Participation.condE_card
#print axioms Krishna.RevenueEquivalence.Participation.condE_one
#print axioms Krishna.RevenueEquivalence.Participation.belief_nonneg
#print axioms Krishna.RevenueEquivalence.Participation.sum_belief
#print axioms Krishna.RevenueEquivalence.Participation.HasBeliefs
#print axioms Krishna.RevenueEquivalence.Participation.hasBeliefs_of_symmetric
#print axioms Krishna.RevenueEquivalence.independentEntry
#print axioms Krishna.RevenueEquivalence.binomialBelief
#print axioms Krishna.RevenueEquivalence.independentEntry_beliefs
#print axioms Krishna.RevenueEquivalence.entryWin
#print axioms Krishna.RevenueEquivalence.entryPayment
#print axioms Krishna.RevenueEquivalence.entryPayoff
#print axioms Krishna.RevenueEquivalence.entryRevenue
#print axioms Krishna.RevenueEquivalence.measurePreserving_participants
#print axioms Krishna.RevenueEquivalence.payoff_measurable
#print axioms Krishna.RevenueEquivalence.entryPayoff_eq
#print axioms Krishna.RevenueEquivalence.entryPayoff_of_certain
#print axioms Krishna.RevenueEquivalence.IsEntryEq
#print axioms Krishna.RevenueEquivalence.IsIncreasingEntryEq
#print axioms Krishna.RevenueEquivalence.IsIncreasingEntryEq.mk
#print axioms Krishna.RevenueEquivalence.IsIncreasingEntryEq.isEq
#print axioms Krishna.RevenueEquivalence.IsIncreasingEntryEq.strictMono
#print axioms Krishna.RevenueEquivalence.IsIncreasingEntryEq.sold
#print axioms Krishna.RevenueEquivalence.IsIncreasingEntryEq.integrable
#print axioms Krishna.RevenueEquivalence.mixG
#print axioms Krishna.RevenueEquivalence.entryWin_eq
#print axioms Krishna.RevenueEquivalence.entryPayoff_eq_sub
#print axioms Krishna.RevenueEquivalence.claim_3_h_payoff
#print axioms Krishna.RevenueEquivalence.mixG_continuous
#print axioms Krishna.RevenueEquivalence.envPay_mixG
#print axioms Krishna.RevenueEquivalence.firstPriceBid_one
#print axioms Krishna.RevenueEquivalence.envPay_eq_bid'
#print axioms Krishna.RevenueEquivalence.claim_3_h
#print axioms Krishna.RevenueEquivalence.entryRevenue_eq
#print axioms Krishna.RevenueEquivalence.claim_3_h_revenue
#print axioms Krishna.RevenueEquivalence.mixG_monotone
#print axioms Krishna.RevenueEquivalence.mixG_nonneg
#print axioms Krishna.RevenueEquivalence.mixG_tendsto
#print axioms Krishna.RevenueEquivalence.exists_belief_pos
#print axioms Krishna.RevenueEquivalence.mixG_strictMonoOn
#print axioms Krishna.RevenueEquivalence.mixG_pos
#print axioms Krishna.RevenueEquivalence.beliefs_nonneg
#print axioms Krishna.RevenueEquivalence.beliefs_sum
#print axioms Krishna.RevenueEquivalence.entryPayment_zero
#print axioms Krishna.RevenueEquivalence.entryEq_of_payment
#print axioms Krishna.RevenueEquivalence.entry_integrable_exAnte
#print axioms Krishna.RevenueEquivalence.highestRival_of_subsingleton
#print axioms Krishna.RevenueEquivalence.secondPrice_paysAtMostBid'
#print axioms Krishna.RevenueEquivalence.secondPrice_payoff_le_self'
#print axioms Krishna.RevenueEquivalence.secondPrice_payment_card
#print axioms Krishna.RevenueEquivalence.entrySecond
#print axioms Krishna.RevenueEquivalence.entryFirst
#print axioms Krishna.RevenueEquivalence.claim_3_i_dominant
#print axioms Krishna.RevenueEquivalence.claim_3_i_payment
#print axioms Krishna.RevenueEquivalence.claim_3_i_isEq
#print axioms Krishna.RevenueEquivalence.entryFirstBid
#print axioms Krishna.RevenueEquivalence.claim_3_j_average
#print axioms Krishna.RevenueEquivalence.entryFirstBid_zero
#print axioms Krishna.RevenueEquivalence.mixG_mul_entryFirstBid
#print axioms Krishna.RevenueEquivalence.entryFirstBid_mem
#print axioms Krishna.RevenueEquivalence.entryFirstBid_strictMonoOn
#print axioms Krishna.RevenueEquivalence.entryFirstBid_continuousOn
#print axioms Krishna.RevenueEquivalence.entryFirst_payment
#print axioms Krishna.RevenueEquivalence.entryFirst_isMeasurable
#print axioms Krishna.RevenueEquivalence.entryFirst_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.claim_3_j_isEq
#print axioms Krishna.RevenueEquivalence.claim_3_j_necessary
#print axioms Krishna.RevenueEquivalence.claim_3_j
#print axioms Krishna.RevenueEquivalence.claim_3_j_alone
#print axioms Krishna.RevenueEquivalence.claim_3_i_j_revenue
#print axioms Krishna.RevenueEquivalence.independentEntry_equilibria
#print axioms Krishna.RevenueEquivalence.warOfAttrition
#print axioms Krishna.RevenueEquivalence.warOfAttrition_isMeasurable
#print axioms Krishna.RevenueEquivalence.warOfAttrition_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.warOfAttrition_payment
#print axioms Krishna.RevenueEquivalence.warOfAttrition_two
#print axioms Krishna.RevenueEquivalence.warOfAttrition_interimPayment
#print axioms Krishna.RevenueEquivalence.attritionBid
#print axioms Krishna.RevenueEquivalence.attrition_integrable
#print axioms Krishna.RevenueEquivalence.attritionBid_zero
#print axioms Krishna.RevenueEquivalence.attritionBid_sub
#print axioms Krishna.RevenueEquivalence.attritionBid_strictMonoOn
#print axioms Krishna.RevenueEquivalence.hasDerivAt_attritionBid
#print axioms Krishna.RevenueEquivalence.attritionBid_unbounded
#print axioms Krishna.RevenueEquivalence.attritionBid_payment
#print axioms Krishna.RevenueEquivalence.problem_3_1_a_isEq
#print axioms Krishna.RevenueEquivalence.problem_3_1_a_necessary
#print axioms Krishna.RevenueEquivalence.problem_3_1_a
#print axioms Krishna.RevenueEquivalence.problem_3_1_top
#print axioms Krishna.RevenueEquivalence.attritionBid_uniform
#print axioms Krishna.RevenueEquivalence.problem_3_1_b
#print axioms Krishna.RevenueEquivalence.losersPay
#print axioms Krishna.RevenueEquivalence.losersPay_isMeasurable
#print axioms Krishna.RevenueEquivalence.losersPay_paysAtMostBid
#print axioms Krishna.RevenueEquivalence.losersPay_interimPayment
#print axioms Krishna.RevenueEquivalence.losersPayBid
#print axioms Krishna.RevenueEquivalence.losersPayBid_eq
#print axioms Krishna.RevenueEquivalence.losersPayBid_zero
#print axioms Krishna.RevenueEquivalence.one_sub_F_pow_pos
#print axioms Krishna.RevenueEquivalence.losersPayBid_strictMonoOn
#print axioms Krishna.RevenueEquivalence.losersPayBid_continuousOn
#print axioms Krishna.RevenueEquivalence.losersPayBid_unbounded
#print axioms Krishna.RevenueEquivalence.losersPay_payment_eq
#print axioms Krishna.RevenueEquivalence.losersPayBid_payment
#print axioms Krishna.RevenueEquivalence.problem_3_2_a_isEq
#print axioms Krishna.RevenueEquivalence.problem_3_2_a
#print axioms Krishna.RevenueEquivalence.problem_3_2_top
#print axioms Krishna.RevenueEquivalence.integral_exp_F_pow
#print axioms Krishna.RevenueEquivalence.losersPayBid_exponential
#print axioms Krishna.RevenueEquivalence.problem_3_2_b
