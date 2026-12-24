/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.FirstPrice
import KrishnaRevenueEquivalence.RevenueEquivalence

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
