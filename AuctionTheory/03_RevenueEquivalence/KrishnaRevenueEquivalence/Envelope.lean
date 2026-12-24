/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions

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
