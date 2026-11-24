import TIOMonopoly.Pricing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import TIOMonopoly.PricingExercises
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MWGMechanismDesign.OptimalContract
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfect price discrimination

Tirole, §3.1, pp. 135-137, and Exercise 3.1 (pp. 136, 163).

Demand is described by an inverse demand `P` and gross consumer utility
`G(q) = ∫₀^q P` (`TIO.Monopoly.grossUtility`, imported). With `n` identical consumers each has
the individual demand `D(p)/n`, i.e. the inverse demand `x ↦ P(nx)` (`indivGross`).

* `claim_3_1_a`: with unit demands and valuation `v`, the price `p = v` extracts all surplus.
* `claim_3_1_b` to `claim_3_1_f`: the two-part tariff `T(q) = pᶜq + Sᶜ/n`: the premium may go
  up to `Sᶜ/n`; the profit is `Sᶜ + pᶜqᶜ − C(qᶜ)`, the maximal social surplus; it is the
  maximal profit under any tariff; it is at least the linear monopoly profit (strictly so for a
  strictly decreasing demand).
* `claim_3_1_g`, `claim_3_1_h`: known heterogeneous demands, personalised fees; unit demands,
  personalised prices.
* `claim_3_1_i`, `footnote_3_4`: unknown valuations and unit demands: no menu (deterministic,
  or random with risk-neutral parties) beats the best single posted price, which is the
  monopoly price for the aggregate (step) demand.
* `exercise_3_1_i`, `exercise_3_1_ii`: the gross-surplus tariff; the competitive fringe.

Departures (docs/corrections.md): Exercise 3.1 (i) prints `T(q) = ∫₀^q P(x)dx/n`, which is the
consumer's gross surplus only for `n = 1`; the gross surplus is `∫₀^{nq} P(x)dx/n`
(`exercise_3_1_i_printed_counterexample`). Footnote 4 and `claim_3_1_i` are proved for finitely
many consumers with distinct valuations. Exercise 3.1 (ii) follows the hint (one consumer,
constant marginal cost).
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### Preliminaries on integrals of inverse demand -/

/-- An integral of a function bounded above by `k` on `[a, b]` is at most `k (b − a)`. -/
theorem pd_integral_le_const {P : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hP : IntervalIntegrable P volume a b) (h : ∀ x ∈ Set.Icc a b, P x ≤ k) :
    ∫ x in a..b, P x ≤ k * (b - a) := by
  have := intervalIntegral.integral_mono_on hab hP intervalIntegrable_const h
  simpa [intervalIntegral.integral_const, mul_comm] using this

/-- An integral of a function bounded below by `k` on `[a, b]` is at least `k (b − a)`. -/
theorem pd_const_le_integral {P : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hP : IntervalIntegrable P volume a b) (h : ∀ x ∈ Set.Icc a b, k ≤ P x) :
    k * (b - a) ≤ ∫ x in a..b, P x := by
  have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hP h
  simpa [intervalIntegral.integral_const, mul_comm] using this

/-- **Supporting line of gross utility.** If the inverse demand is at least `k` on `[0, a]` and
at most `k` beyond `a`, then `G(Q) − G(a) ≤ k (Q − a)` for every `Q ≥ 0`. -/
theorem pd_gross_sub_le {P : ℝ → ℝ} {a k : ℝ} (hPi : ∀ x y, IntervalIntegrable P volume x y)
    (hlo : ∀ x ∈ Set.Icc 0 a, k ≤ P x) (hhi : ∀ x, a ≤ x → P x ≤ k) {Q : ℝ} (hQ : 0 ≤ Q) :
    Monopoly.grossUtility P Q - Monopoly.grossUtility P a ≤ k * (Q - a) := by
  unfold Monopoly.grossUtility
  rw [intervalIntegral.integral_interval_sub_left (hPi 0 Q) (hPi 0 a)]
  rcases le_total a Q with h | h
  · exact pd_integral_le_const h (hPi a Q) (fun x hx => hhi x hx.1)
  · rw [intervalIntegral.integral_symm]
    have := pd_const_le_integral h (hPi Q a) (fun x hx => hlo x ⟨hQ.trans hx.1, hx.2⟩)
    linarith

/-- Gross utility of zero consumption is zero. -/
theorem pd_gross_zero (P : ℝ → ℝ) : Monopoly.grossUtility P 0 = 0 := by
  simp [Monopoly.grossUtility]

/-- The net consumer surplus at the price `p` and quantity `x`, `∫₀^x [P(q) − p] dq`
(Tirole, p. 136: `Sᶜ = ∫₀^{qᶜ} [P(q) − pᶜ] dq`). -/
noncomputable def netSurplusAt (P : ℝ → ℝ) (p x : ℝ) : ℝ := ∫ q in (0 : ℝ)..x, (P q - p)

/-- `∫₀^x [P − p] = G(x) − p x`. -/
theorem netSurplusAt_eq {P : ℝ → ℝ} (hPi : ∀ x y, IntervalIntegrable P volume x y) (p x : ℝ) :
    netSurplusAt P p x = Monopoly.grossUtility P x - p * x := by
  unfold netSurplusAt Monopoly.grossUtility
  rw [intervalIntegral.integral_sub (hPi 0 x) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp [mul_comm]

/-! ### Tariffs, consumer choice, profit and surplus -/

/-- The two-part tariff (Tirole, p. 136): `T(q) = pq + A` if `q > 0`, `T(0) = 0`. -/
noncomputable def twoPartTariff (A p q : ℝ) : ℝ := if 0 < q then p * q + A else 0

/-- `x ≥ 0` is a best response of a consumer with gross utility `u` to the tariff `T`. -/
def IsBestResponse (u T : ℝ → ℝ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ y, 0 ≤ y → u y - T y ≤ u x - T x

/-- The monopolist's profit when consumer `i` faces the tariff `T i` and buys `x i`:
`∑ᵢ Tᵢ(xᵢ) − C(∑ᵢ xᵢ)`. -/
noncomputable def tariffProfit {ι : Type*} [Fintype ι] (T : ι → ℝ → ℝ) (C : ℝ → ℝ)
    (x : ι → ℝ) : ℝ := ∑ i, T i (x i) - C (∑ i, x i)

/-- Social surplus of the allocation `x`: `∑ᵢ uᵢ(xᵢ) − C(∑ᵢ xᵢ)`. -/
noncomputable def socialSurplus {ι : Type*} [Fintype ι] (u : ι → ℝ → ℝ) (C : ℝ → ℝ)
    (x : ι → ℝ) : ℝ := ∑ i, u i (x i) - C (∑ i, x i)

/-- The two-part tariff with marginal price `p` and fee `G(x) − px` charges `G(x)` at `x`. -/
theorem twoPartTariff_at {P : ℝ → ℝ} {p x : ℝ} (hx : 0 ≤ x) :
    twoPartTariff (Monopoly.grossUtility P x - p * x) p x = Monopoly.grossUtility P x := by
  unfold twoPartTariff
  split_ifs with h
  · ring
  · have : x = 0 := le_antisymm (not_lt.1 h) hx
    rw [this, pd_gross_zero]

/-- With marginal price `p` and fee `A`, a consumer whose inverse demand is at least `p` on
`[0, x]` and at most `p` beyond gets at most `G(x) − px − A` from any positive purchase. -/
theorem pd_twoPart_net_le {P : ℝ → ℝ} {p x A : ℝ} (hPi : ∀ a b, IntervalIntegrable P volume a b)
    (hlo : ∀ y ∈ Set.Icc 0 x, p ≤ P y) (hhi : ∀ y, x ≤ y → P y ≤ p) {y : ℝ} (hy : 0 < y) :
    Monopoly.grossUtility P y - twoPartTariff A p y ≤
      Monopoly.grossUtility P x - p * x - A := by
  have h := pd_gross_sub_le hPi hlo hhi hy.le
  unfold twoPartTariff
  simp only [hy, ↓reduceIte]
  nlinarith

/-- A consumer buys his competitive quantity under the two-part tariff with marginal price `p`
and the full fee `G(x) − px`, and is left with zero net surplus. -/
theorem pd_twoPart_bestResponse {P : ℝ → ℝ} {p x : ℝ}
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hx : 0 ≤ x)
    (hlo : ∀ y ∈ Set.Icc 0 x, p ≤ P y) (hhi : ∀ y, x ≤ y → P y ≤ p) :
    IsBestResponse (Monopoly.grossUtility P)
        (twoPartTariff (Monopoly.grossUtility P x - p * x) p) x ∧
      Monopoly.grossUtility P x -
        twoPartTariff (Monopoly.grossUtility P x - p * x) p x = 0 := by
  have h0 : Monopoly.grossUtility P x -
      twoPartTariff (Monopoly.grossUtility P x - p * x) p x = 0 := by
    rw [twoPartTariff_at hx]; ring
  refine ⟨⟨hx, fun y hy => ?_⟩, h0⟩
  rw [h0]
  rcases hy.lt_or_eq with hy | hy
  · have := pd_twoPart_net_le (A := Monopoly.grossUtility P x - p * x) hPi hlo hhi hy
    linarith
  · subst hy
    simp [twoPartTariff, pd_gross_zero]

/-! ### Unit demand (§3.1, p. 135) -/

/-- **Claim** (Tirole, §3.1, p. 135). `n` identical consumers with unit demand and valuation
`v`; unit cost `c`. Each consumer buys at the price `p` iff `p ≤ v`. Charging `p = v` leaves each
consumer zero surplus, yields the profit `n (v − c)`, which is the whole social surplus, and no
price at which consumers buy yields more. -/
theorem claim_3_1_a (n : ℕ) (v c : ℝ) :
    v - v = 0 ∧ (n : ℝ) * (v - c) = n * (v - v) + n * (v - c) ∧
      ∀ p, p ≤ v → (n : ℝ) * (p - c) ≤ n * (v - c) := by
  refine ⟨sub_self v, by ring, fun p hp => ?_⟩
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ### Known heterogeneous demands (§3.1, p. 136) -/

/-- **Claim** (Tirole, §3.1, p. 136). Consumers `i` with known inverse demands `Pᵢ` (gross
utility `Gᵢ(x) = ∫₀^x Pᵢ`). Let `xᵢᶜ` be consumer `i`'s demand at the marginal cost `pᶜ`
(`Pᵢ ≥ pᶜ` on `[0, xᵢᶜ]`, `Pᵢ ≤ pᶜ` beyond), and let `pᶜ` be marginal cost at `qᶜ = ∑ xᵢᶜ`
in the sense `C(Q) − C(qᶜ) ≥ pᶜ (Q − qᶜ)`. The optimal scheme charges the marginal price `pᶜ`
and the personalised fee `Sᵢᶜ = ∫₀^{xᵢᶜ}[Pᵢ − pᶜ]`: (1) each consumer buys `xᵢᶜ` and is left
with zero surplus; (2) the profit equals the maximal social surplus; (3) no tariffs and no
individually rational choices yield more profit. -/
theorem claim_3_1_g {ι : Type*} [Fintype ι] {P : ι → ℝ → ℝ} {C : ℝ → ℝ} {pc : ℝ}
    {xc : ι → ℝ} (hPi : ∀ i a b, IntervalIntegrable (P i) volume a b) (hxc : ∀ i, 0 ≤ xc i)
    (hlo : ∀ i, ∀ y ∈ Set.Icc 0 (xc i), pc ≤ P i y) (hhi : ∀ i y, xc i ≤ y → P i y ≤ pc)
    (hC : ∀ Q, 0 ≤ Q → pc * (Q - ∑ i, xc i) ≤ C Q - C (∑ i, xc i)) :
    (∀ i, IsBestResponse (Monopoly.grossUtility (P i))
        (twoPartTariff (netSurplusAt (P i) pc (xc i)) pc) (xc i) ∧
      Monopoly.grossUtility (P i) (xc i) -
        twoPartTariff (netSurplusAt (P i) pc (xc i)) pc (xc i) = 0) ∧
    tariffProfit (fun i => twoPartTariff (netSurplusAt (P i) pc (xc i)) pc) C xc =
      socialSurplus (fun i => Monopoly.grossUtility (P i)) C xc ∧
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      socialSurplus (fun i => Monopoly.grossUtility (P i)) C x ≤
        socialSurplus (fun i => Monopoly.grossUtility (P i)) C xc) ∧
    (∀ (T : ι → ℝ → ℝ) (x : ι → ℝ), (∀ i, 0 ≤ x i) →
      (∀ i, 0 ≤ Monopoly.grossUtility (P i) (x i) - T i (x i)) →
      tariffProfit T C x ≤
        tariffProfit (fun i => twoPartTariff (netSurplusAt (P i) pc (xc i)) pc) C xc) := by
  have hfee : ∀ i, netSurplusAt (P i) pc (xc i) =
      Monopoly.grossUtility (P i) (xc i) - pc * xc i := fun i => netSurplusAt_eq (hPi i) _ _
  have hbr := fun i => pd_twoPart_bestResponse (hPi i) (hxc i) (hlo i) (hhi i)
  have hprof : tariffProfit (fun i => twoPartTariff (netSurplusAt (P i) pc (xc i)) pc) C xc =
      socialSurplus (fun i => Monopoly.grossUtility (P i)) C xc := by
    unfold tariffProfit socialSurplus
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only
    rw [hfee i, twoPartTariff_at (hxc i)]
  have hmax : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      socialSurplus (fun i => Monopoly.grossUtility (P i)) C x ≤
        socialSurplus (fun i => Monopoly.grossUtility (P i)) C xc := by
    intro x hx
    unfold socialSurplus
    have h1 : ∀ i, Monopoly.grossUtility (P i) (x i) - Monopoly.grossUtility (P i) (xc i) ≤
        pc * (x i - xc i) := fun i => pd_gross_sub_le (hPi i) (hlo i) (hhi i) (hx i)
    have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h2
    have h3 := hC (∑ i, x i) (Finset.sum_nonneg (fun i _ => hx i))
    linarith
  refine ⟨fun i => ⟨by rw [hfee i]; exact (hbr i).1, by rw [hfee i]; exact (hbr i).2⟩,
    hprof, hmax, ?_⟩
  intro T x hx hIR
  rw [hprof]
  refine le_trans ?_ (hmax x hx)
  unfold tariffProfit socialSurplus
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hIR i)
  rw [Finset.sum_sub_distrib] at this
  simp only [Finset.sum_const_zero] at this
  linarith

/-- **Claim** (Tirole, §3.1, p. 136). With unit demands (consumer `i` values one unit at `vᵢ`),
the two-part tariff with marginal price `pᶜ` and personalised fee `vᵢ − pᶜ` (the net surplus
from one unit at `pᶜ`) is a personalised price: consumer `i` pays exactly his willingness to
pay `vᵢ` for his unit, and keeps zero surplus. A consumer with `vᵢ < pᶜ` has zero net surplus at
`pᶜ` (fee `0`) and would lose `pᶜ − vᵢ` by buying. -/
theorem claim_3_1_h (v pc : ℝ) :
    twoPartTariff (v - pc) pc 1 = v ∧ v - twoPartTariff (v - pc) pc 1 = 0 ∧
      (v < pc → max (v - pc) 0 = 0 ∧ v - twoPartTariff (max (v - pc) 0) pc 1 < 0) := by
  have h1 : twoPartTariff (v - pc) pc 1 = v := by
    unfold twoPartTariff; simp only [one_pos, ↓reduceIte]; ring
  refine ⟨h1, by rw [h1]; ring, fun h => ?_⟩
  have hm : max (v - pc) 0 = 0 := max_eq_right (by linarith)
  refine ⟨hm, ?_⟩
  rw [hm]
  unfold twoPartTariff
  simp only [one_pos, ↓reduceIte]
  linarith

/-! ### Identical consumers and the two-part tariff (§3.1, p. 136) -/

/-- The gross utility of one of `n` identical consumers, each with demand `D(p)/n`, i.e. with
inverse demand `x ↦ P(nx)`: `u(x) = ∫₀^x P(ny) dy` (Tirole, p. 135). -/
noncomputable def indivGross (P : ℝ → ℝ) (n x : ℝ) : ℝ :=
  Monopoly.grossUtility (fun y => P (n * y)) x

/-- `n u(x) = G(nx)`: the individual gross utility is the aggregate one, rescaled. -/
theorem indivGross_eq {P : ℝ → ℝ} {n : ℝ} (hn : 0 < n) (x : ℝ) :
    indivGross P n x = Monopoly.grossUtility P (n * x) / n := by
  unfold indivGross Monopoly.grossUtility
  rw [intervalIntegral.integral_comp_mul_left (fun y => P y) hn.ne', smul_eq_mul, mul_zero]
  field_simp

/-- The competitive outcome (Tirole, p. 136, figure 3.1): `qᶜ ≥ 0`; inverse demand is at least
`pᶜ` up to `qᶜ` and at most `pᶜ` beyond (`pᶜ = P(qᶜ)` for a downward-sloping demand); and
`pᶜ` is marginal cost at `qᶜ` for a convex cost: `C(Q) − C(qᶜ) ≥ pᶜ (Q − qᶜ)`. -/
def IsCompetitiveOutcome (P C : ℝ → ℝ) (pc qc : ℝ) : Prop :=
  0 ≤ qc ∧ (∀ x ∈ Set.Icc 0 qc, pc ≤ P x) ∧ (∀ x, qc ≤ x → P x ≤ pc) ∧
    ∀ Q, 0 ≤ Q → pc * (Q - qc) ≤ C Q - C qc

/-- A concrete competitive outcome: `P(q) = 2 − q`, `C(q) = q`, `pᶜ = 1`, `qᶜ = 1`. -/
theorem isCompetitiveOutcome_example :
    IsCompetitiveOutcome (fun q => 2 - q) (fun q => q) 1 1 := by
  refine ⟨zero_le_one, fun x hx => ?_, fun x hx => ?_, fun Q _ => ?_⟩
  · simp only; linarith [hx.2]
  · simp only; linarith
  · simp

/-- Individual demands of `n` identical consumers satisfy the hypotheses of `claim_3_1_g`
with `xᵢᶜ = qᶜ/n`. -/
theorem pd_identical_signs {P : ℝ → ℝ} {pc qc n : ℝ} (hn : 0 < n)
    (hlo : ∀ x ∈ Set.Icc 0 qc, pc ≤ P x) (hhi : ∀ x, qc ≤ x → P x ≤ pc) :
    (∀ y ∈ Set.Icc 0 (qc / n), pc ≤ P (n * y)) ∧ (∀ y, qc / n ≤ y → P (n * y) ≤ pc) := by
  refine ⟨fun y hy => hlo _ ⟨by nlinarith [hy.1], ?_⟩, fun y hy => hhi _ ?_⟩
  · have := hy.2; rw [le_div_iff₀ hn] at this; linarith
  · rw [div_le_iff₀ hn] at hy; linarith

/-- Integrability of the individual inverse demand. -/
theorem pd_identical_integrable {P : ℝ → ℝ} (hPi : ∀ a b, IntervalIntegrable P volume a b)
    {n : ℝ} (hn : 0 < n) (a b : ℝ) : IntervalIntegrable (fun y => P (n * y)) volume a b := by
  have h := (hPi (n * a) (n * b)).comp_mul_left (c := n)
  rwa [mul_div_cancel_left₀ _ hn.ne', mul_div_cancel_left₀ _ hn.ne'] at h

/-- The per-consumer net surplus at `pᶜ` is `Sᶜ/n`. -/
theorem pd_indiv_fee {P : ℝ → ℝ} (hPi : ∀ a b, IntervalIntegrable P volume a b) {n : ℝ}
    (hn : 0 < n) (pc qc : ℝ) :
    indivGross P n (qc / n) - pc * (qc / n) = netSurplusAt P pc qc / n := by
  rw [indivGross_eq hn, netSurplusAt_eq hPi, mul_div_cancel₀ _ hn.ne']
  ring

/-- **Claim** (Tirole, §3.1, p. 136). `n` identical consumers with individual demand `D(p)/n`.
Under the two-part tariff with marginal price `pᶜ` and premium `A`, the competitive quantity
`qᶜ/n` remains a best response as long as `A ≤ Sᶜ/n`; for `A > Sᶜ/n` every positive purchase
leaves the consumer strictly worse off than buying nothing. -/
theorem claim_3_1_b {P C : ℝ → ℝ} {pc qc : ℝ} {n : ℕ} (hn : 0 < n)
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcomp : IsCompetitiveOutcome P C pc qc)
    (hqc : 0 < qc) (A : ℝ) :
    (A ≤ netSurplusAt P pc qc / n →
      IsBestResponse (indivGross P n) (twoPartTariff A pc) (qc / n)) ∧
    (netSurplusAt P pc qc / n < A →
      ∀ y, 0 < y → indivGross P n y - twoPartTariff A pc y < 0) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hlo, hhi⟩ := pd_identical_signs hn' hcomp.2.1 hcomp.2.2.1
  have hint := pd_identical_integrable hPi hn'
  have hfee := pd_indiv_fee hPi hn' pc qc
  have hbound : ∀ y, 0 < y → indivGross P n y - twoPartTariff A pc y ≤
      netSurplusAt P pc qc / n - A := by
    intro y hy
    have := pd_twoPart_net_le (A := A) hint hlo hhi hy
    unfold indivGross at hfee ⊢
    linarith
  refine ⟨fun hA => ⟨div_nonneg hqc.le hn'.le, fun y hy => ?_⟩, fun hA y hy => ?_⟩
  · have hx : twoPartTariff A pc (qc / n) = pc * (qc / n) + A := by
      unfold twoPartTariff; simp only [(div_pos hqc hn'), ↓reduceIte]
    rw [hx]
    rcases hy.lt_or_eq with hy | hy
    · have := hbound y hy; linarith
    · subst hy
      simp only [twoPartTariff, lt_self_iff_false, ↓reduceIte, sub_zero]
      unfold indivGross
      rw [pd_gross_zero]
      unfold indivGross at hfee
      linarith
  · have := hbound y hy; linarith

/-- **Claim** (Tirole, §3.1, p. 136). Under the two-part tariff `T(q) = pᶜq + Sᶜ/n` (`q > 0`),
`T(0) = 0`, with each of the `n` consumers buying `qᶜ/n`, the monopolist's profit is
`Π = Sᶜ + pᶜqᶜ − C(qᶜ)`. -/
theorem claim_3_1_c {P C : ℝ → ℝ} {pc qc : ℝ} {n : ℕ} (hn : 0 < n) (hqc : 0 < qc) :
    tariffProfit (fun _ : Fin n => twoPartTariff (netSurplusAt P pc qc / n) pc) C
        (fun _ => qc / n) = netSurplusAt P pc qc + pc * qc - C qc := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold tariffProfit twoPartTariff
  simp only [(div_pos hqc hn'), ↓reduceIte]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn'.ne']
  field_simp
  ring

/-- **Claim** (Tirole, §3.1, pp. 136). The profit `Sᶜ + pᶜqᶜ − C(qᶜ)` of the two-part tariff
is the social surplus at `qᶜ`, and `qᶜ` maximises social surplus over all outputs `Q ≥ 0`;
each consumer is left with zero net surplus. -/
theorem claim_3_1_d {P C : ℝ → ℝ} {pc qc : ℝ} {n : ℕ} (hn : 0 < n)
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcomp : IsCompetitiveOutcome P C pc qc)
    (hqc : 0 < qc) :
    netSurplusAt P pc qc + pc * qc - C qc = Monopoly.totalSurplus P C qc ∧
      (∀ Q, 0 ≤ Q → Monopoly.totalSurplus P C Q ≤ Monopoly.totalSurplus P C qc) ∧
      indivGross P n (qc / n) - twoPartTariff (netSurplusAt P pc qc / n) pc (qc / n) = 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨by rw [netSurplusAt_eq hPi]; unfold Monopoly.totalSurplus; ring, fun Q hQ => ?_, ?_⟩
  · have h1 := pd_gross_sub_le hPi hcomp.2.1 hcomp.2.2.1 hQ
    have h2 := hcomp.2.2.2 Q hQ
    unfold Monopoly.totalSurplus
    linarith
  · have hfee := pd_indiv_fee hPi hn' pc qc
    unfold twoPartTariff
    simp only [(div_pos hqc hn'), ↓reduceIte]
    linarith

/-- **Claim** (Tirole, §3.1, p. 136). The two-part tariff affords the monopolist his maximum
profit: for any tariffs `Tᵢ` and any purchases `xᵢ ≥ 0` that the consumers prefer to buying
nothing (`u(xᵢ) − Tᵢ(xᵢ) ≥ 0`, which holds at a best response whenever `T(0) = 0`), the profit
is at most `Sᶜ + pᶜqᶜ − C(qᶜ)`. -/
theorem claim_3_1_e {P C : ℝ → ℝ} {pc qc : ℝ} {n : ℕ} (hn : 0 < n)
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcomp : IsCompetitiveOutcome P C pc qc)
    (T : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hIR : ∀ i, 0 ≤ indivGross P n (x i) - T i (x i)) :
    tariffProfit T C x ≤ netSurplusAt P pc qc + pc * qc - C qc := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hlo, hhi⟩ := pd_identical_signs hn' hcomp.2.1 hcomp.2.2.1
  have hint := pd_identical_integrable hPi hn'
  have hsum : ∑ _i : Fin n, qc / n = qc := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hC : ∀ Q, 0 ≤ Q → pc * (Q - ∑ _i : Fin n, qc / n) ≤ C Q - C (∑ _i : Fin n, qc / n) := by
    rw [hsum]; exact hcomp.2.2.2
  obtain ⟨-, hprof, -, hbest⟩ := claim_3_1_g (P := fun _ : Fin n => fun y => P (n * y))
    (xc := fun _ => qc / n) (fun _ => hint) (fun _ => div_nonneg hcomp.1 hn'.le)
    (fun _ => hlo) (fun _ => hhi) hC
  have h := hbest T x hx hIR
  rw [hprof] at h
  refine h.trans (le_of_eq ?_)
  unfold socialSurplus
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfee := pd_indiv_fee hPi hn' pc qc
  unfold indivGross at hfee
  field_simp at hfee ⊢
  linarith

/-- **Claim** (Tirole, §3.1, p. 136). The two-part tariff yields at least the profit
`pᵐqᵐ − C(qᵐ)` of linear pricing at any output `qᵐ ≥ 0` (`pᵐ = P(qᵐ)`), when demand is
downward sloping on `[0, qᵐ]`; strictly more if demand is strictly decreasing there and
`qᵐ > 0`. -/
theorem claim_3_1_f {P C : ℝ → ℝ} {pc qc qm : ℝ}
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcomp : IsCompetitiveOutcome P C pc qc)
    (hqm : 0 ≤ qm) (hanti : AntitoneOn P (Set.Icc 0 qm)) :
    MWG.MarketPower.monopolyProfit P C qm ≤ netSurplusAt P pc qc + pc * qc - C qc ∧
      (StrictAntiOn P (Set.Icc 0 qm) → 0 < qm →
        MWG.MarketPower.monopolyProfit P C qm < netSurplusAt P pc qc + pc * qc - C qc) := by
  have hd : ∀ Q, 0 ≤ Q → Monopoly.totalSurplus P C Q ≤ Monopoly.totalSurplus P C qc := by
    intro Q hQ
    have h1 := pd_gross_sub_le hPi hcomp.2.1 hcomp.2.2.1 hQ
    have h2 := hcomp.2.2.2 Q hQ
    unfold Monopoly.totalSurplus
    linarith
  have heq : netSurplusAt P pc qc + pc * qc - C qc = Monopoly.totalSurplus P C qc := by
    rw [netSurplusAt_eq hPi]; unfold Monopoly.totalSurplus; ring
  have hsplit : Monopoly.totalSurplus P C qm - MWG.MarketPower.monopolyProfit P C qm =
      ∫ x in (0 : ℝ)..qm, (P x - P qm) := by
    unfold Monopoly.totalSurplus MWG.MarketPower.monopolyProfit Monopoly.grossUtility
    rw [intervalIntegral.integral_sub (hPi 0 qm) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [heq]
  refine ⟨?_, fun hs hpos => ?_⟩
  · have : 0 ≤ ∫ x in (0 : ℝ)..qm, (P x - P qm) := by
      apply intervalIntegral.integral_nonneg hqm
      intro x hx
      have := hanti ⟨hx.1, hx.2⟩ ⟨hqm, le_rfl⟩ hx.2
      linarith
    linarith [hd qm hqm]
  · have : 0 < ∫ x in (0 : ℝ)..qm, (P x - P qm) := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hPi 0 qm).sub intervalIntegrable_const) _ hpos
      intro x hx
      have := hs ⟨hx.1.le, hx.2.le⟩ ⟨hqm, le_rfl⟩ hx.2
      linarith
    linarith [hd qm hqm]

/-! ### Unknown valuations with unit demands (§3.1, p. 137, footnote 4) -/

/-- The aggregate demand formed by adding the unit demands of consumers `0, …, N − 1` with
valuations `vᵢ`: the number of consumers with `p ≤ vᵢ` (Tirole, p. 137). -/
noncomputable def unitAggDemand (N : ℕ) (v : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, if p ≤ v i then 1 else 0

/-- The profit from posting the single price `p` at unit cost `c` to unit-demand consumers. -/
noncomputable def postedPriceProfit (N : ℕ) (v : ℕ → ℝ) (c p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, if p ≤ v i then p - c else 0

/-- The profit at a single price is the linear monopoly profit `(p − c) D(p)` for the
aggregate demand formed by adding the unit demands. -/
theorem postedPriceProfit_eq (N : ℕ) (v : ℕ → ℝ) (c p : ℝ) :
    postedPriceProfit N v c p = (p - c) * unitAggDemand N v p := by
  unfold postedPriceProfit unitAggDemand
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

/-- The outcome of a menu offered to unit-demand consumers `0, …, N − 1` with valuations `vᵢ`:
consumer `i` obtains the good with probability `xᵢ ∈ [0, 1]` and pays `tᵢ` (risk-neutral
utility `vᵢxᵢ − tᵢ`); he prefers his own item to every other consumer's item (the menu is
anonymous, the monopolist does not know who is who) and to not buying. A deterministic menu has
`xᵢ ∈ {0, 1}`. -/
def IsMenuOutcome (N : ℕ) (v x t : ℕ → ℝ) : Prop :=
  (∀ i < N, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i < N, 0 ≤ v i * x i - t i) ∧
    ∀ i < N, ∀ j < N, v i * x j - t j ≤ v i * x i - t i

/-- A posted price `p` (consumer `i` buys iff `p ≤ vᵢ`) gives a menu outcome. -/
theorem isMenuOutcome_posted (N : ℕ) (v : ℕ → ℝ) (p : ℝ) :
    IsMenuOutcome N v (fun i => if p ≤ v i then 1 else 0)
      (fun i => p * if p ≤ v i then 1 else 0) := by
  refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ j _ => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs with h
    · linarith
    · simp
  · by_cases hi : p ≤ v i <;> by_cases hj : p ≤ v j <;>
      simp only [hi, hj, ↓reduceIte, mul_one, mul_zero, sub_self, le_refl] <;> linarith

/-- **Footnote 4** (Tirole, p. 137). Random mechanisms do not help a risk-neutral monopolist
facing risk-neutral unit-demand consumers whose valuations he knows only in distribution:
for consumers `0, …, N − 1` with distinct valuations listed in increasing order and unit cost
`c`, every menu outcome of lotteries yields a profit `∑ᵢ (tᵢ − c xᵢ)` no larger than that of
some single posted price. -/
theorem footnote_3_4 {N : ℕ} {v x t : ℕ → ℝ} (c : ℝ)
    (hv : ∀ i j, i < j → j < N → v i < v j) (hM : IsMenuOutcome N v x t) :
    ∃ p, ∑ i ∈ Finset.range N, (t i - c * x i) ≤ postedPriceProfit N v c p := by
  obtain ⟨hx, hIR, hIC⟩ := hM
  set d : ℕ → ℝ := fun j => x j - (if j = 0 then 0 else x (j - 1)) with hd
  -- Step A: each consumer's profit contribution is bounded by a sum of increments
  have hA : ∀ i, i < N → t i - c * x i ≤ ∑ j ∈ Finset.range (i + 1), (v j - c) * d j := by
    intro i
    induction i with
    | zero =>
      intro h0
      have := hIR 0 h0
      simp only [zero_add, Finset.sum_range_one, hd, ↓reduceIte, sub_zero]
      linarith
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hIC (k + 1) hk k (by omega)
      rw [Finset.sum_range_succ]
      have : d (k + 1) = x (k + 1) - x k := by simp [hd]
      rw [this]
      nlinarith
  -- Step B: increments are nonnegative
  have hB : ∀ j, j < N → 0 ≤ d j := by
    intro j hj
    rcases j with _ | k
    · simp only [hd, ↓reduceIte, sub_zero]; exact (hx 0 hj).1
    · have h1 := hIC (k + 1) hj k (by omega)
      have h2 := hIC k (by omega) (k + 1) hj
      have hvk := hv k (k + 1) (by omega) hj
      have : d (k + 1) = x (k + 1) - x k := by simp [hd]
      rw [this]
      by_contra hneg
      have hneg' : x (k + 1) - x k < 0 := lt_of_not_ge hneg
      nlinarith
  -- Step C: the best posted price among `c` and the valuations
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (insert c ((Finset.range N).image v))
    (postedPriceProfit N v c) (Finset.insert_nonempty _ _)
  have hp0 : 0 ≤ postedPriceProfit N v c p := by
    have := hp c (Finset.mem_insert_self _ _)
    have h0 : postedPriceProfit N v c c = 0 := by simp [postedPriceProfit]
    linarith
  refine ⟨p, ?_⟩
  set w : ℕ → ℝ := fun j => ∑ i ∈ Finset.range N, if j ≤ i then 1 else 0 with hw
  -- Step D: each layer earns at most the best posted price
  have hD : ∀ j, j < N → (v j - c) * w j ≤ postedPriceProfit N v c p := by
    intro j hj
    have hpj := hp (v j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v
      (Finset.mem_range.2 hj)))
    rcases le_or_gt c (v j) with hc | hc
    · refine le_trans ?_ hpj
      simp only [hw, Finset.mul_sum, postedPriceProfit]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      by_cases hji : j ≤ i
      · have : v j ≤ v i := by
          rcases hji.lt_or_eq with h | h
          · exact (hv j i h hi').le
          · rw [h]
        simp [hji, this]
      · simp only [hji, ↓reduceIte, mul_zero]
        split_ifs <;> linarith
    · have : 0 ≤ w j := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
      nlinarith
  -- Step E: summing up
  have hE : ∀ i, i < N → ∑ j ∈ Finset.range (i + 1), (v j - c) * d j =
      ∑ j ∈ Finset.range N, if j ≤ i then (v j - c) * d j else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have htel : ∀ k, ∑ j ∈ Finset.range (k + 1), d j = x k := by
    intro k
    induction k with
    | zero => simp [hd]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [hd]
  calc ∑ i ∈ Finset.range N, (t i - c * x i)
      ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (if j ≤ i then (v j - c) * d j else 0) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [← hE i (Finset.mem_range.1 hi)]
        exact hA i (Finset.mem_range.1 hi)
    _ = ∑ j ∈ Finset.range N, d j * ((v j - c) * w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> ring
    _ ≤ ∑ j ∈ Finset.range N, d j * postedPriceProfit N v c p := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact mul_le_mul_of_nonneg_left (hD j (Finset.mem_range.1 hj))
          (hB j (Finset.mem_range.1 hj))
    _ ≤ postedPriceProfit N v c p := by
        rw [← Finset.sum_mul]
        rcases N with _ | M
        · simpa using hp0
        · rw [htel M]
          have := (hx M (by omega)).2
          nlinarith

/-- **Claim** (Tirole, §3.1, p. 137). Unit demands, valuations known only in distribution:
no deterministic menu does better than a single price (discrimination does not occur), and the
optimal single price is the monopoly price for the aggregate demand formed by adding the unit
demands: if `pᵐ` maximises `(p − c) D(p)`, every deterministic menu outcome earns at most
`(pᵐ − c) D(pᵐ)`. Distinct valuations, listed in increasing order. -/
theorem claim_3_1_i {N : ℕ} {v x t : ℕ → ℝ} (c pm : ℝ)
    (hv : ∀ i j, i < j → j < N → v i < v j) (hM : IsMenuOutcome N v x t)
    (hdet : ∀ i < N, x i = 0 ∨ x i = 1)
    (hpm : ∀ p, (p - c) * unitAggDemand N v p ≤ (pm - c) * unitAggDemand N v pm) :
    (∃ p, ∑ i ∈ Finset.range N, (t i - c * x i) ≤ postedPriceProfit N v c p) ∧
      ∑ i ∈ Finset.range N, (t i - c * x i) ≤ (pm - c) * unitAggDemand N v pm := by
  have _hdet := hdet
  obtain ⟨p, hp⟩ := footnote_3_4 c hv hM
  refine ⟨⟨p, hp⟩, hp.trans ?_⟩
  rw [postedPriceProfit_eq]
  exact hpm p

/-! ### Exercise 3.1 -/

/-- The tariff of Exercise 3.1 (i) perturbed as in the Answers and Hints (p. 163): the gross
surplus, minus `ε` at the competitive quantity `x`. -/
noncomputable def epsGrossTariff (u : ℝ → ℝ) (x ε y : ℝ) : ℝ := if y = x then u y - ε else u y

/-- **Exercise 3.1 (i)** (Tirole, pp. 136, 163). Charging each of the `n` identical consumers
his gross surplus `T(q) = u(q) = ∫₀^q P(nx) dx = (1/n)∫₀^{nq} P(x) dx` also realises the optimal
profit: every purchase leaves the consumer with zero net surplus, so the competitive quantity
`qᶜ/n` is a best response, and the profit is `Sᶜ + pᶜqᶜ − C(qᶜ)`, the maximum of `claim_3_1_e`.
Subtracting `ε > 0` at `qᶜ/n` makes `qᶜ/n` the unique best response, at the profit
`Sᶜ + pᶜqᶜ − C(qᶜ) − nε`. -/
theorem exercise_3_1_i {P C : ℝ → ℝ} {pc qc : ℝ} {n : ℕ} (hn : 0 < n)
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hqc : 0 ≤ qc) :
    (∀ y, 0 ≤ y → IsBestResponse (indivGross P n) (indivGross P n) y) ∧
    tariffProfit (fun _ : Fin n => indivGross P n) C (fun _ => qc / n) =
      netSurplusAt P pc qc + pc * qc - C qc ∧
    ∀ ε, 0 < ε →
      IsBestResponse (indivGross P n) (epsGrossTariff (indivGross P n) (qc / n) ε) (qc / n) ∧
      (∀ y, IsBestResponse (indivGross P n) (epsGrossTariff (indivGross P n) (qc / n) ε) y →
        y = qc / n) ∧
      tariffProfit (fun _ : Fin n => epsGrossTariff (indivGross P n) (qc / n) ε) C
        (fun _ => qc / n) = netSurplusAt P pc qc + pc * qc - C qc - n * ε := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ∑ _i : Fin n, qc / n = qc := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hG : (n : ℝ) * indivGross P n (qc / n) = netSurplusAt P pc qc + pc * qc := by
    rw [indivGross_eq hn', netSurplusAt_eq hPi, mul_div_cancel₀ _ hn'.ne']
    field_simp
    ring
  have hnet : ∀ ε y, indivGross P n y - epsGrossTariff (indivGross P n) (qc / n) ε y =
      if y = qc / n then ε else 0 := by
    intro ε y
    unfold epsGrossTariff
    split_ifs <;> ring
  refine ⟨fun y hy => ⟨hy, fun z _ => le_of_eq (by ring)⟩, ?_, fun ε hε => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · unfold tariffProfit
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hG]
  · exact div_nonneg hqc hn'.le
  · intro y _
    rw [hnet, hnet]
    simp only [↓reduceIte]
    split_ifs <;> linarith
  · intro y hy
    have h := hy.2 (qc / n) (div_nonneg hqc hn'.le)
    rw [hnet, hnet] at h
    simp only [↓reduceIte] at h
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    linarith
  · unfold tariffProfit epsGrossTariff
    rw [hsum]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_sub, hG]
    ring

/-- **Exercise 3.1 (i), the tariff as printed** (correction). The printed tariff
`T(q) = ∫₀^q P(x) dx / n` is not the consumer's gross surplus when `n > 1`: with `n = 2` and
`P ≡ 1`, the gross surplus of `q = 1` is `1` while the printed tariff charges `1/2`; under the
printed tariff the consumer's net surplus `q/2` is unbounded and he has no best response. -/
theorem exercise_3_1_i_printed_counterexample :
    indivGross (fun _ => 1) 2 1 = 1 ∧ Monopoly.grossUtility (fun _ => 1) 1 / 2 = 1 / 2 ∧
      ¬ ∃ x, IsBestResponse (indivGross (fun _ => 1) 2)
        (fun q => Monopoly.grossUtility (fun _ => 1) q / 2) x := by
  have hg : ∀ q, Monopoly.grossUtility (fun _ : ℝ => (1 : ℝ)) q = q := by
    intro q; simp [Monopoly.grossUtility]
  have hi : ∀ q, indivGross (fun _ : ℝ => (1 : ℝ)) 2 q = q := by
    intro q; simp [indivGross, Monopoly.grossUtility]
  refine ⟨hi 1, by rw [hg], ?_⟩
  rintro ⟨x, hx, hbest⟩
  have := hbest (x + 1) (by linarith)
  simp only [hi, hg] at this
  linarith

/-- The residual inverse demand facing a monopolist with a competitive fringe at `p₀`
(Tirole, p. 163): `P̃(q) = p₀` for `q ≤ D(p₀)` and `P(q)` beyond. -/
noncomputable def residualInvDemand (P : ℝ → ℝ) (p0 D0 q : ℝ) : ℝ := if q ≤ D0 then p0 else P q

/-- The consumer's payoff when he buys `q_m` from the monopolist under the tariff `T` and `q_f`
from the competitive fringe at the price `p₀`: `G(q_m + q_f) − T(q_m) − p₀ q_f`. -/
noncomputable def fringePayoff (P T : ℝ → ℝ) (p0 qm qf : ℝ) : ℝ :=
  Monopoly.grossUtility P (qm + qf) - T qm - p0 * qf

/-- Gross utility of the residual inverse demand on `[0, D(p₀)]`: `G̃(q) = p₀ q`. -/
theorem pd_residual_low {P : ℝ → ℝ} {p0 D0 q : ℝ} (hq : 0 ≤ q) (hqD : q ≤ D0) :
    IntervalIntegrable (residualInvDemand P p0 D0) volume 0 q ∧
      Monopoly.grossUtility (residualInvDemand P p0 D0) q = p0 * q := by
  have heq : Set.EqOn (residualInvDemand P p0 D0) (fun _ => p0) (Set.uIcc 0 q) := by
    intro y hy
    rw [Set.uIcc_of_le hq] at hy
    simp [residualInvDemand, hy.2.trans hqD]
  refine ⟨(intervalIntegrable_congr (heq.mono Set.uIoc_subset_uIcc)).2
    intervalIntegrable_const, ?_⟩
  unfold Monopoly.grossUtility
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
  simp [mul_comm]

/-- Gross utility of the residual inverse demand beyond `D(p₀)`:
`G̃(q) = p₀ D(p₀) + G(q) − G(D(p₀))`. -/
theorem pd_residual_high {P : ℝ → ℝ} {p0 D0 q : ℝ}
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hD0 : 0 ≤ D0) (hq : D0 ≤ q) :
    IntervalIntegrable (residualInvDemand P p0 D0) volume 0 q ∧
      Monopoly.grossUtility (residualInvDemand P p0 D0) q =
        p0 * D0 + (Monopoly.grossUtility P q - Monopoly.grossUtility P D0) := by
  obtain ⟨hi1, hg1⟩ := pd_residual_low (P := P) (p0 := p0) hD0 le_rfl
  have heq : Set.EqOn (residualInvDemand P p0 D0) P (Set.uIoc D0 q) := by
    intro y hy
    rw [Set.uIoc_of_le hq] at hy
    simp [residualInvDemand, not_le.2 hy.1]
  have hi2 : IntervalIntegrable (residualInvDemand P p0 D0) volume D0 q :=
    (intervalIntegrable_congr heq).2 (hPi D0 q)
  have hint2 : ∫ x in D0..q, residualInvDemand P p0 D0 x = ∫ x in D0..q, P x :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun y hy => heq hy))
  refine ⟨hi1.trans hi2, ?_⟩
  unfold Monopoly.grossUtility at hg1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hg1, hint2,
    intervalIntegral.integral_interval_sub_left (hPi 0 q) (hPi 0 D0)]

/-- **Exercise 3.1 (ii)**, the optimal two-part tariff (Tirole, pp. 136, 163). One consumer
with inverse demand `P` (gross utility `G`), constant marginal cost `c = pᶜ`, and a competitive
fringe at `p₀ > c`; `D₀ = D(p₀)` and `qᶜ = D(c)`. The consumer may buy from both. With marginal
price `c` and fee `A = ∫₀^{qᶜ} [P̃ − c]`: (1) `A` is the social surplus `G(qᶜ) − cqᶜ` minus the
surplus `S₀ = ∫₀^{D₀}[P − p₀]` the consumer can get from the fringe; (2) the consumer's best
payoff is `S₀`, attained by buying `qᶜ` from the monopolist; (3) the monopolist then earns `A`;
(4) no tariff with `T(0) = 0` and best response of the consumer earns more than `A`. -/
theorem exercise_3_1_ii {P : ℝ → ℝ} {c p0 D0 qc : ℝ}
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcp : c < p0) (hD0 : 0 ≤ D0)
    (hqc : 0 < qc) (hlo0 : ∀ x ∈ Set.Icc 0 D0, p0 ≤ P x) (hhi0 : ∀ x, D0 ≤ x → P x ≤ p0)
    (hloc : ∀ x ∈ Set.Icc 0 qc, c ≤ P x) (hhic : ∀ x, qc ≤ x → P x ≤ c) :
    netSurplusAt (residualInvDemand P p0 D0) c qc =
        Monopoly.grossUtility P qc - c * qc - netSurplusAt P p0 D0 ∧
    (∀ qm qf, 0 ≤ qm → 0 ≤ qf →
      fringePayoff P (twoPartTariff (netSurplusAt (residualInvDemand P p0 D0) c qc) c) p0 qm qf
        ≤ netSurplusAt P p0 D0) ∧
    fringePayoff P (twoPartTariff (netSurplusAt (residualInvDemand P p0 D0) c qc) c) p0 qc 0 =
        netSurplusAt P p0 D0 ∧
    twoPartTariff (netSurplusAt (residualInvDemand P p0 D0) c qc) c qc - c * qc =
        netSurplusAt (residualInvDemand P p0 D0) c qc ∧
    (∀ (T : ℝ → ℝ) (qm qf : ℝ), T 0 = 0 → 0 ≤ qm → 0 ≤ qf →
      (∀ qm' qf', 0 ≤ qm' → 0 ≤ qf' → fringePayoff P T p0 qm' qf' ≤ fringePayoff P T p0 qm qf) →
      T qm - c * qm ≤ netSurplusAt (residualInvDemand P p0 D0) c qc) := by
  have hDq : D0 ≤ qc := by
    by_contra h
    have h1 := hlo0 D0 ⟨hD0, le_rfl⟩
    have h2 := hhic D0 (not_le.1 h).le
    linarith
  obtain ⟨hint, hG⟩ := pd_residual_high (p0 := p0) hPi hD0 hDq
  have hS0 := netSurplusAt_eq hPi p0 D0
  have hA : netSurplusAt (residualInvDemand P p0 D0) c qc =
      Monopoly.grossUtility P qc - c * qc - netSurplusAt P p0 D0 := by
    unfold netSurplusAt
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    unfold Monopoly.grossUtility at hG hS0
    unfold netSurplusAt at hS0
    rw [hG, hS0]
    simp only [sub_zero, smul_eq_mul]
    unfold Monopoly.grossUtility
    ring
  have hsupc : ∀ Q, 0 ≤ Q →
      Monopoly.grossUtility P Q - Monopoly.grossUtility P qc ≤ c * (Q - qc) :=
    fun Q hQ => pd_gross_sub_le hPi hloc hhic hQ
  have hsup0 : ∀ Q, 0 ≤ Q →
      Monopoly.grossUtility P Q - Monopoly.grossUtility P D0 ≤ p0 * (Q - D0) :=
    fun Q hQ => pd_gross_sub_le hPi hlo0 hhi0 hQ
  have hT : twoPartTariff (netSurplusAt (residualInvDemand P p0 D0) c qc) c qc =
      c * qc + netSurplusAt (residualInvDemand P p0 D0) c qc := by
    unfold twoPartTariff; simp only [hqc, ↓reduceIte]
  refine ⟨hA, fun qm qf hqm hqf => ?_, ?_, by rw [hT]; ring, ?_⟩
  · unfold fringePayoff
    rcases hqm.lt_or_eq with hqm | hqm
    · unfold twoPartTariff
      simp only [hqm, ↓reduceIte]
      have := hsupc (qm + qf) (by linarith)
      nlinarith
    · subst hqm
      simp only [twoPartTariff, lt_self_iff_false, ↓reduceIte, zero_add, sub_zero]
      have := hsup0 qf hqf
      linarith
  · unfold fringePayoff
    rw [hT, add_zero, hA]
    ring
  · intro T qm qf hT0 hqm hqf hbest
    have h := hbest 0 D0 le_rfl hD0
    unfold fringePayoff at h
    rw [hT0, zero_add] at h
    have := hsupc (qm + qf) (by linarith)
    rw [hA]
    nlinarith

/-- **Exercise 3.1 (ii)**, the redefined gross surplus (Tirole, pp. 136, 163). In the setting of
`exercise_3_1_ii`, the fully nonlinear tariff `T(q) = ∫₀^q P̃`, the gross surplus computed with
the residual inverse demand, also appropriates the consumer surplus: the consumer's best payoff
is the fringe surplus `S₀`, attained by buying `qᶜ` from the monopolist, who then earns
`A = ∫₀^{qᶜ} [P̃ − c]`, the optimal profit. -/
theorem exercise_3_1_ii_gross {P : ℝ → ℝ} {c p0 D0 qc : ℝ}
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcp : c < p0) (hD0 : 0 ≤ D0)
    (hqc : 0 < qc) (hlo0 : ∀ x ∈ Set.Icc 0 D0, p0 ≤ P x) (hhi0 : ∀ x, D0 ≤ x → P x ≤ p0)
    (hloc : ∀ x ∈ Set.Icc 0 qc, c ≤ P x) (hhic : ∀ x, qc ≤ x → P x ≤ c) :
    (∀ qm qf, 0 ≤ qm → 0 ≤ qf →
      fringePayoff P (Monopoly.grossUtility (residualInvDemand P p0 D0)) p0 qm qf ≤
        netSurplusAt P p0 D0) ∧
    fringePayoff P (Monopoly.grossUtility (residualInvDemand P p0 D0)) p0 qc 0 =
        netSurplusAt P p0 D0 ∧
    Monopoly.grossUtility (residualInvDemand P p0 D0) qc - c * qc =
        netSurplusAt (residualInvDemand P p0 D0) c qc := by
  have hDq : D0 ≤ qc := by
    by_contra h
    have h1 := hlo0 D0 ⟨hD0, le_rfl⟩
    have h2 := hhic D0 (not_le.1 h).le
    linarith
  have hS0 := netSurplusAt_eq hPi p0 D0
  obtain ⟨hA, -⟩ := exercise_3_1_ii hPi hcp hD0 hqc hlo0 hhi0 hloc hhic
  obtain ⟨-, hGq⟩ := pd_residual_high (p0 := p0) hPi hD0 hDq
  refine ⟨fun qm qf hqm hqf => ?_, ?_, ?_⟩
  · unfold fringePayoff
    rcases le_total qm D0 with h | h
    · rw [(pd_residual_low (P := P) (p0 := p0) hqm h).2]
      have := pd_gross_sub_le hPi hlo0 hhi0 (Q := qm + qf) (by linarith)
      rw [hS0]
      nlinarith
    · rw [(pd_residual_high (p0 := p0) hPi hD0 h).2]
      have hle : Monopoly.grossUtility P (qm + qf) - Monopoly.grossUtility P qm ≤ p0 * qf := by
        unfold Monopoly.grossUtility
        rw [intervalIntegral.integral_interval_sub_left (hPi 0 _) (hPi 0 _)]
        have := pd_integral_le_const (k := p0) (show qm ≤ qm + qf by linarith) (hPi _ _)
          (fun x hx => hhi0 x (h.trans hx.1))
        linarith
      rw [hS0]
      linarith
  · unfold fringePayoff
    rw [add_zero, hGq, hS0]
    ring
  · rw [hA, hGq, hS0]
    ring

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Multimarket (third-degree) price discrimination

Tirole, §3.2.1-§3.2.2, pp. 137-140.

A monopolist sells one good in markets `i` with demands `Dᵢ`, at prices `pᵢ`; his profit is
`∑ pᵢDᵢ(pᵢ) − C(∑ Dᵢ(pᵢ))` (`multimarketProfit`). The net consumer surplus in market `i` is
`Sᵢ(p) = ∫_p^{Mᵢ} Dᵢ` (`consSurplus`, `Mᵢ` a choke price; only differences of `Sᵢ` matter).

* `claim_3_2_1_a`, `claim_3_2_1_b`: the inverse elasticity rule in each market (from the
  imported single-market rule `TIO.Monopoly.eq_1_1`); higher price where demand is less elastic.
* `claim_3_2_2_a`, `claim_3_2_2_b`: the monopolist gains from discrimination; consumers in the
  least elastic market lose and those in the most elastic market gain.
* `claim_3_2_2_c`, `claim_3_2_2_d`, `figure_3_2`: `S' = −D`, `S` convex, `S` above its tangents.
* `eq_3_1`, `eq_3_2`, `claim_3_2_2_e`: the welfare bounds; no output increase, no welfare gain.
* `footnote_3_6_foc`, `footnote_3_6`: the uniform price-cost margin and the in-footnote exercise
  (margin a weighted average of inverse elasticities, between their min and max).
* `claim_3_2_2_1_a` to `claim_3_2_2_1_d`, `footnote_3_8`: linear demands; Robinson (output
  unchanged); Schmalensee (welfare lower, exactly by `½∑bᵢ(pᵢ − p̄)²`).
* `claim_3_2_2_2_a`, `claim_3_2_2_2_b`: uniform pricing "robs Peter to pay Paul"; the caveat
  (a market closed under uniform pricing: discrimination is a Pareto improvement).
* `footnote_3_9`: with full rent dissipation, perfect discrimination is detrimental.

Departures (docs/corrections.md): "consumers in low-elasticity markets lose" is proved for
the markets of extreme elasticity when the uniform margin is the weighted average of footnote 6;
"discrimination reduces welfare if it does not increase output" needs `p̄ ≥ c` and is weak;
the caveat's welfare gain is weak (strict when the second market's margin is positive).
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### The model and the inverse elasticity rule (§3.2.1) -/

/-- The multimarket monopolist's profit (Tirole, p. 137): `∑ᵢ pᵢDᵢ(pᵢ) − C(∑ᵢ Dᵢ(pᵢ))`. -/
noncomputable def multimarketProfit {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (C : ℝ → ℝ)
    (p : ι → ℝ) : ℝ := ∑ i, p i * D i (p i) - C (∑ i, D i (p i))

/-- `p` maximises the multimarket profit over positive price vectors. -/
def IsDiscriminatoryOptimum {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (C : ℝ → ℝ)
    (p : ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ q : ι → ℝ, (∀ i, 0 < q i) → multimarketProfit D C q ≤ multimarketProfit D C p

/-- A concrete discriminatory optimum: one market, `D(p) = 2 − p`, `C = 0`, `p = 1`. -/
theorem isDiscriminatoryOptimum_example :
    IsDiscriminatoryOptimum (fun (_ : Fin 1) p => 2 - p) (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun q _ => ?_⟩
  simp only [multimarketProfit, Finset.univ_unique, Finset.sum_singleton, sub_zero]
  nlinarith [sq_nonneg (q default - 1)]

/-- Holding the other prices fixed, the multimarket profit as a function of `pᵢ` is a
single-market profit `p Dᵢ(p) − C̃(Dᵢ(p))` with `C̃(x) = C(x + ∑_{j≠i} Dⱼ) − ∑_{j≠i} pⱼDⱼ`. -/
theorem multimarketProfit_update {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → ℝ → ℝ)
    (C : ℝ → ℝ) (p : ι → ℝ) (i : ι) (y : ℝ) :
    multimarketProfit D C (Function.update p i y) =
      Monopoly.priceProfit (D i) (fun x => C (x + ∑ j ∈ Finset.univ.erase i, D j (p j)) -
        ∑ j ∈ Finset.univ.erase i, p j * D j (p j)) y := by
  unfold multimarketProfit Monopoly.priceProfit
  have hs : ∀ g : ι → ℝ → ℝ, ∑ j, g j (Function.update p i y j) =
      g i y + ∑ j ∈ Finset.univ.erase i, g j (p j) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs (fun j x => x * D j x), hs (fun j x => D j x)]
  ring

/-- **Claim** (Tirole, §3.2.1, p. 137), the inverse elasticity rule in each market. At a
discriminatory optimum, with `Dᵢ'(pᵢ) < 0`, `Dᵢ(pᵢ) > 0` and marginal cost `C'` at the total
output `q = ∑ Dⱼ(pⱼ)`: `(pᵢ − C'(q))/pᵢ = 1/εᵢ` with `εᵢ = −Dᵢ'(pᵢ)pᵢ/Dᵢ(pᵢ)`. This is the
single-market rule (1.1) (`TIO.Monopoly.eq_1_1`, imported) applied market by market. -/
theorem claim_3_2_1_a {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {C : ℝ → ℝ} {p : ι → ℝ}
    {D' : ι → ℝ} {C' : ℝ} (hopt : IsDiscriminatoryOptimum D C p)
    (hD : ∀ i, HasDerivAt (D i) (D' i) (p i)) (hC : HasDerivAt C C' (∑ j, D j (p j)))
    (hD' : ∀ i, D' i < 0) (hpos : ∀ i, 0 < D i (p i)) (i : ι) :
    (p i - C') / p i = 1 / Monopoly.elasticity (D' i) (D i (p i)) (p i) := by
  classical
  set rest := ∑ j ∈ Finset.univ.erase i, D j (p j)
  have hsum : ∑ j, D j (p j) = D i (p i) + rest := (Finset.add_sum_erase _ _
    (Finset.mem_univ i)).symm
  have hm : Monopoly.IsMonopolyPrice (D i) (fun x => C (x + rest) -
      ∑ j ∈ Finset.univ.erase i, p j * D j (p j)) (p i) := by
    refine ⟨hopt.1 i, fun y hy => ?_⟩
    rw [← multimarketProfit_update, ← multimarketProfit_update, Function.update_eq_self]
    refine hopt.2 _ (fun j => ?_)
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne hj]; exact hopt.1 j
  have hC' : HasDerivAt (fun x => C (x + rest) - ∑ j ∈ Finset.univ.erase i, p j * D j (p j))
      C' (D i (p i)) := by
    rw [hsum] at hC
    exact (hC.comp_add_const _ _).sub_const _
  exact Monopoly.eq_1_1 hm (hD i) hC' (hD' i) (hpos i)

/-- Two prices obeying the inverse elasticity rule with the same marginal cost `k > 0`: the
price is higher in the market with the lower (positive) elasticity. -/
theorem td_price_lt_of_elasticity_lt {pi pj k ei ej : ℝ} (hpi : 0 < pi) (hpj : 0 < pj)
    (hk : 0 < k) (hei : 0 < ei) (hlt : ei < ej) (hri : (pi - k) / pi = 1 / ei)
    (hrj : (pj - k) / pj = 1 / ej) : pj < pi := by
  have h1 : 1 / ej < 1 / ei := one_div_lt_one_div_of_lt hei hlt
  rw [← hri, ← hrj, sub_div, sub_div, div_self hpi.ne', div_self hpj.ne'] at h1
  have h2 : k / pi < k / pj := by linarith
  exact (div_lt_div_iff_of_pos_left hk hpi hpj).1 h2

/-- **Claim** (Tirole, §3.2.1, p. 137). Optimal pricing implies that the monopolist charges more
in markets with lower elasticity of demand: at a discriminatory optimum with positive marginal
cost, `0 < εᵢ < εⱼ` implies `pⱼ < pᵢ`. -/
theorem claim_3_2_1_b {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {C : ℝ → ℝ} {p : ι → ℝ}
    {D' : ι → ℝ} {C' : ℝ} (hopt : IsDiscriminatoryOptimum D C p)
    (hD : ∀ i, HasDerivAt (D i) (D' i) (p i)) (hC : HasDerivAt C C' (∑ j, D j (p j)))
    (hD' : ∀ i, D' i < 0) (hpos : ∀ i, 0 < D i (p i)) (hC'pos : 0 < C') (i j : ι)
    (hei : 0 < Monopoly.elasticity (D' i) (D i (p i)) (p i))
    (hlt : Monopoly.elasticity (D' i) (D i (p i)) (p i) <
      Monopoly.elasticity (D' j) (D j (p j)) (p j)) :
    p j < p i :=
  td_price_lt_of_elasticity_lt (hopt.1 i) (hopt.1 j) hC'pos hei hlt
    (claim_3_2_1_a hopt hD hC hD' hpos i) (claim_3_2_1_a hopt hD hC hD' hpos j)

/-! ### Welfare aspects (§3.2.2) -/

/-- **Claim** (Tirole, §3.2.2, p. 137). The monopolist is better off under price
discrimination, because at worst he can charge the uniform price in each market. -/
theorem claim_3_2_2_a {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {C : ℝ → ℝ} {p : ι → ℝ}
    (hopt : IsDiscriminatoryOptimum D C p) {pbar : ℝ} (hpbar : 0 < pbar) :
    multimarketProfit D C (fun _ => pbar) ≤ multimarketProfit D C p :=
  hopt.2 _ (fun _ => hpbar)

/-- The net consumer surplus at the price `p` for the demand `D` with choke price `M`:
`S(p) = ∫_p^M D` (Tirole, p. 138). -/
noncomputable def consSurplus (D : ℝ → ℝ) (M p : ℝ) : ℝ := ∫ x in p..M, D x

/-- `S(p) − S(q) = ∫_p^q D`. -/
theorem consSurplus_sub {D : ℝ → ℝ} (hI : ∀ a b, IntervalIntegrable D volume a b) (M p q : ℝ) :
    consSurplus D M p - consSurplus D M q = ∫ x in p..q, D x := by
  unfold consSurplus
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI p q) (hI q M)]
  ring

/-- The surplus is nonincreasing in the price where demand is nonnegative. -/
theorem consSurplus_antitone {D : ℝ → ℝ} (hI : ∀ a b, IntervalIntegrable D volume a b)
    {M p q : ℝ} (hpq : p ≤ q) (hD : ∀ x ∈ Set.Icc p q, 0 ≤ D x) :
    consSurplus D M q ≤ consSurplus D M p := by
  have h := consSurplus_sub hI M p q
  have := intervalIntegral.integral_nonneg (μ := volume) hpq hD
  linarith

/-- **Claim** (Tirole, §3.2.2, p. 138). The derivative of the net surplus with respect to the
price is minus the demand: `S'(p) = −D(p)` (for continuous demand). -/
theorem claim_3_2_2_c {D : ℝ → ℝ} (hD : Continuous D) (M p : ℝ) :
    HasDerivAt (consSurplus D M) (-D p) p :=
  intervalIntegral.integral_hasDerivAt_left (hD.intervalIntegrable p M)
    (hD.stronglyMeasurableAtFilter _ _) hD.continuousAt

/-- **Claim** (Tirole, §3.2.2, p. 138). The net surplus function is convex in the price when
demand is (continuous and) downward sloping. -/
theorem claim_3_2_2_d {D : ℝ → ℝ} (hD : Continuous D) (hanti : Antitone D) (M : ℝ) :
    ConvexOn ℝ Set.univ (consSurplus D M) := by
  have hd : ∀ p, HasDerivAt (consSurplus D M) (-D p) p := claim_3_2_2_c hD M
  refine Monotone.convexOn_univ_of_deriv (fun p => (hd p).differentiableAt) ?_
  intro a b hab
  rw [(hd a).deriv, (hd b).deriv]
  exact neg_le_neg (hanti hab)

/-- **Figure 3.2** (Tirole, p. 138). A convex surplus function lies above its tangents:
`S(p) − S(p₀) ≥ S'(p₀)(p − p₀) = −D(p₀)(p − p₀)`, for demand nonincreasing between `p₀`
and `p`. -/
theorem figure_3_2 {D : ℝ → ℝ} (hI : ∀ a b, IntervalIntegrable D volume a b) {M p p0 : ℝ}
    (hanti : AntitoneOn D (Set.uIcc p p0)) :
    -D p0 * (p - p0) ≤ consSurplus D M p - consSurplus D M p0 := by
  rw [consSurplus_sub hI]
  rcases le_total p p0 with h | h
  · have := pd_const_le_integral (k := D p0) h (hI p p0) (fun x hx =>
      hanti (Set.mem_uIcc.2 (Or.inl hx)) (Set.mem_uIcc.2 (Or.inl ⟨h, le_rfl⟩)) hx.2)
    linarith
  · rw [intervalIntegral.integral_symm]
    have := pd_integral_le_const (k := D p0) h (hI p0 p) (fun x hx =>
      hanti (Set.mem_uIcc.2 (Or.inr ⟨le_rfl, h⟩)) (Set.mem_uIcc.2 (Or.inr hx)) hx.1)
    linarith

/-- Total welfare under constant returns `C(q) = cq` at the prices `p`: consumer surplus plus
profit, `∑ᵢ Sᵢ(pᵢ) + ∑ᵢ (pᵢ − c)Dᵢ(pᵢ)` (Tirole, p. 138). -/
noncomputable def welfareCRS {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (M : ι → ℝ) (c : ℝ)
    (p : ι → ℝ) : ℝ := ∑ i, consSurplus (D i) (M i) (p i) + ∑ i, (p i - c) * D i (p i)

/-- Under constant returns the multimarket profit is `∑ᵢ (pᵢ − c)Dᵢ(pᵢ)`. -/
theorem multimarketProfit_crs {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (c : ℝ) (p : ι → ℝ) :
    multimarketProfit D (fun q => c * q) p = ∑ i, (p i - c) * D i (p i) := by
  unfold multimarketProfit
  change ∑ i, p i * D i (p i) - c * ∑ i, D i (p i) = _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- **Equation (3.1)** (Tirole, p. 138). The welfare change from discrimination at prices `pᵢ`
to the uniform price `p̄` is bounded below: `ΔW ≥ ∑ᵢ (pᵢ − c)Δqᵢ`, `Δqᵢ = Dᵢ(pᵢ) − Dᵢ(p̄)`. -/
theorem eq_3_1 {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {M : ι → ℝ} {c pbar : ℝ} {p : ι → ℝ}
    (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hanti : ∀ i, AntitoneOn (D i) (Set.uIcc (p i) pbar)) :
    ∑ i, (p i - c) * (D i (p i) - D i pbar) ≤
      welfareCRS D M c p - welfareCRS D M c (fun _ => pbar) := by
  unfold welfareCRS
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    figure_3_2 (M := M i) (hI i) (hanti i))
  rw [Finset.sum_sub_distrib] at h
  have e1 : ∑ i, (p i - c) * (D i (p i) - D i pbar) = ∑ i, -D i pbar * (p i - pbar) +
      (∑ i, (p i - c) * D i (p i) - ∑ i, (pbar - c) * D i pbar) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

/-- **Equation (3.2)** (Tirole, p. 138). The welfare change is bounded above:
`ΔW ≤ (p̄ − c) ∑ᵢ Δqᵢ`. -/
theorem eq_3_2 {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {M : ι → ℝ} {c pbar : ℝ} {p : ι → ℝ}
    (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hanti : ∀ i, AntitoneOn (D i) (Set.uIcc (p i) pbar)) :
    welfareCRS D M c p - welfareCRS D M c (fun _ => pbar) ≤
      (pbar - c) * ∑ i, (D i (p i) - D i pbar) := by
  unfold welfareCRS
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    figure_3_2 (M := M i) (hI i) (Set.uIcc_comm (p i) pbar ▸ hanti i))
  rw [Finset.sum_sub_distrib] at h
  have e1 : (pbar - c) * ∑ i, (D i (p i) - D i pbar) = ∑ i, -(-D i (p i) * (pbar - p i)) +
      (∑ i, (p i - c) * D i (p i) - ∑ i, (pbar - c) * D i pbar) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_neg_distrib] at e1
  linarith

/-- **Claim** (Tirole, §3.2.2, p. 138). Price discrimination reduces welfare (weakly) if it does
not increase total output, when the uniform price is at least marginal cost. -/
theorem claim_3_2_2_e {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {M : ι → ℝ} {c pbar : ℝ}
    {p : ι → ℝ} (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hanti : ∀ i, AntitoneOn (D i) (Set.uIcc (p i) pbar)) (hc : c ≤ pbar)
    (hout : ∑ i, (D i (p i) - D i pbar) ≤ 0) :
    welfareCRS D M c p ≤ welfareCRS D M c (fun _ => pbar) := by
  have h := eq_3_2 (M := M) (c := c) hI hanti
  have : (pbar - c) * ∑ i, (D i (p i) - D i pbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hout
  linarith

/-! ### Footnote 6: the uniform price-cost margin -/

/-- **Footnote 6** (Tirole, p. 138). Under a uniform price and constant marginal cost `c`, the
monopolist maximises `(p̄ − c) ∑ᵢ Dᵢ(p̄)`; at an optimum `p̄ > 0` with `∑ Dᵢ'(p̄) < 0` and
`Dᵢ(p̄) > 0`, the price-cost margin is
`(p̄ − c)/p̄ = −(∑ Dᵢ)/(p̄ ∑ Dᵢ') = (∑ Dᵢ)/(∑ Dᵢεᵢ)`. -/
theorem footnote_3_6_foc {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {D' : ι → ℝ} {c pbar : ℝ}
    (hpbar : 0 < pbar)
    (hopt : ∀ p, 0 < p → (p - c) * ∑ i, D i p ≤ (pbar - c) * ∑ i, D i pbar)
    (hD : ∀ i, HasDerivAt (D i) (D' i) pbar) (hD' : ∑ i, D' i < 0)
    (hpos : ∀ i, 0 < D i pbar) :
    (pbar - c) / pbar = -(∑ i, D i pbar) / (pbar * ∑ i, D' i) ∧
      (pbar - c) / pbar =
        (∑ i, D i pbar) / ∑ i, D i pbar * Monopoly.elasticity (D' i) (D i pbar) pbar := by
  have hsumD : HasDerivAt (fun p => ∑ i, D i p) (∑ i, D' i) pbar :=
    HasDerivAt.fun_sum (fun i _ => hD i)
  have hder : HasDerivAt (fun p => (p - c) * ∑ i, D i p)
      (1 * ∑ i, D i pbar + (pbar - c) * ∑ i, D' i) pbar :=
    ((hasDerivAt_id pbar).sub_const c).mul hsumD
  have hmax : IsLocalMax (fun p => (p - c) * ∑ i, D i p) pbar :=
    Filter.eventually_of_mem (Ioi_mem_nhds hpbar) (fun p hp => hopt p hp)
  have h0 := hmax.hasDerivAt_eq_zero hder
  have hel : ∑ i, D i pbar * Monopoly.elasticity (D' i) (D i pbar) pbar =
      -(pbar * ∑ i, D' i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold Monopoly.elasticity
    field_simp [(hpos i).ne']
  have hne : pbar * ∑ i, D' i ≠ 0 := mul_ne_zero hpbar.ne' hD'.ne
  have h1 : (pbar - c) / pbar = -(∑ i, D i pbar) / (pbar * ∑ i, D' i) := by
    rw [div_eq_div_iff hpbar.ne' hne]
    linear_combination pbar * h0
  refine ⟨h1, ?_⟩
  rw [hel, h1, div_neg, neg_div]

/-- **Footnote 6, exercise** (Tirole, p. 138). With quantities `Dᵢ > 0` and elasticities
`εᵢ > 0`, the margin `m = (∑ Dᵢ)/(∑ Dᵢεᵢ)` is the weighted average of the inverse elasticities
`1/εᵢ` with weights `wᵢ = Dᵢεᵢ/∑ⱼ Dⱼεⱼ` (nonnegative, summing to one); hence
`min (1/εᵢ) ≤ m ≤ max (1/εᵢ)`. -/
theorem footnote_3_6 {ι : Type*} [Fintype ι] [Nonempty ι] {q ε : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hε : ∀ i, 0 < ε i) :
    (∑ i, q i) / (∑ i, q i * ε i) =
        ∑ i, (q i * ε i / ∑ j, q j * ε j) * (1 / ε i) ∧
      (∀ i, 0 ≤ q i * ε i / ∑ j, q j * ε j) ∧ ∑ i, q i * ε i / ∑ j, q j * ε j = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i) ≤
        (∑ i, q i) / (∑ i, q i * ε i) ∧
      (∑ i, q i) / (∑ i, q i * ε i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i) := by
  set S := ∑ j, q j * ε j with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => mul_pos (hq i) (hε i)) Finset.univ_nonempty
  have hw : ∀ i, 0 ≤ q i * ε i / S := fun i => div_nonneg (mul_pos (hq i) (hε i)).le hSpos.le
  have hw1 : ∑ i, q i * ε i / S = 1 := by rw [← Finset.sum_div, div_self hSpos.ne']
  have havg : (∑ i, q i) / S = ∑ i, (q i * ε i / S) * (1 / ε i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp [(hε i).ne']
  refine ⟨havg, hw, hw1, ?_, ?_⟩
  · rw [havg]
    calc Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i)
        = ∑ i, (q i * ε i / S) * Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, (q i * ε i / S) * (1 / ε i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ i)) (hw i))
  · rw [havg]
    calc ∑ i, (q i * ε i / S) * (1 / ε i)
        ≤ ∑ i, (q i * ε i / S) * Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun i => 1 / ε i) (Finset.mem_univ i)) (hw i))
      _ = Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i) := by
          rw [← Finset.sum_mul, hw1, one_mul]

/-- With positive marginal cost, a higher price-cost margin means a higher price. -/
theorem td_price_le_of_margin_le {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (h : (q - c) / q ≤ (p - c) / p) : q ≤ p := by
  rw [sub_div, sub_div, div_self hp.ne', div_self hq.ne'] at h
  have : c / p ≤ c / q := by linarith
  exact (div_le_div_iff_of_pos_left hc hp hq).1 this

/-- **Claim** (Tirole, §3.2.2, pp. 137-138). Consumers in low-elasticity markets are adversely
affected by discrimination and would prefer a uniform price; consumers in high-elasticity
markets prefer discrimination. Constant marginal cost `c > 0`; discriminatory prices obey the
inverse elasticity rule `(pᵢ − c)/pᵢ = 1/εᵢ`; the uniform margin lies between the smallest and
largest inverse elasticity (footnote 6: `footnote_3_6`); demands are nonnegative. Then (1) in
any market with `1/εᵢ` at least the uniform margin the price rises and surplus falls; (2) in
any market with `1/εᵢ` at most the uniform margin the price falls and surplus rises; (3) the
lowest-elasticity market is of the first kind and the highest-elasticity market of the
second. -/
theorem claim_3_2_2_b {ι : Type*} [Fintype ι] [Nonempty ι] {D : ι → ℝ → ℝ} {M : ι → ℝ}
    {c pbar : ℝ} {p ε : ι → ℝ} (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hDnn : ∀ i x, 0 ≤ D i x) (hc : 0 < c) (hp : ∀ i, 0 < p i) (hpbar : 0 < pbar)
    (hrule : ∀ i, (p i - c) / p i = 1 / ε i)
    (hlow : Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i) ≤ (pbar - c) / pbar)
    (hhigh : (pbar - c) / pbar ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i)) :
    (∀ i, (pbar - c) / pbar ≤ 1 / ε i →
      pbar ≤ p i ∧ consSurplus (D i) (M i) (p i) ≤ consSurplus (D i) (M i) pbar) ∧
    (∀ i, 1 / ε i ≤ (pbar - c) / pbar →
      p i ≤ pbar ∧ consSurplus (D i) (M i) pbar ≤ consSurplus (D i) (M i) (p i)) ∧
    (∃ i₀, (∀ j, 1 / ε j ≤ 1 / ε i₀) ∧ pbar ≤ p i₀ ∧
      consSurplus (D i₀) (M i₀) (p i₀) ≤ consSurplus (D i₀) (M i₀) pbar) ∧
    (∃ i₁, (∀ j, 1 / ε i₁ ≤ 1 / ε j) ∧ p i₁ ≤ pbar ∧
      consSurplus (D i₁) (M i₁) pbar ≤ consSurplus (D i₁) (M i₁) (p i₁)) := by
  have h1 : ∀ i, (pbar - c) / pbar ≤ 1 / ε i →
      pbar ≤ p i ∧ consSurplus (D i) (M i) (p i) ≤ consSurplus (D i) (M i) pbar := by
    intro i h
    have hle := td_price_le_of_margin_le (hp i) hpbar hc (by rw [hrule i]; exact h)
    exact ⟨hle, consSurplus_antitone (hI i) hle (fun x _ => hDnn i x)⟩
  have h2 : ∀ i, 1 / ε i ≤ (pbar - c) / pbar →
      p i ≤ pbar ∧ consSurplus (D i) (M i) pbar ≤ consSurplus (D i) (M i) (p i) := by
    intro i h
    have hle := td_price_le_of_margin_le hpbar (hp i) hc (by rw [hrule i]; exact h)
    exact ⟨hle, consSurplus_antitone (hI i) hle (fun x _ => hDnn i x)⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => 1 / ε i)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => 1 / ε i)
  refine ⟨h1, h2, ⟨i₀, fun j => ?_, h1 i₀ (hi₀ ▸ hhigh)⟩, ⟨i₁, fun j => ?_, h2 i₁ (hi₁ ▸ hlow)⟩⟩
  · rw [← hi₀]; exact Finset.le_sup' (fun i => 1 / ε i) (Finset.mem_univ j)
  · rw [← hi₁]; exact Finset.inf'_le (fun i => 1 / ε i) (Finset.mem_univ j)

/-! ### Linear demand curves (§3.2.2.1) -/

/-- **Claim** (Tirole, §3.2.2.1, p. 139). For the linear demand `q = a − bp` with `b > 0` and
`a > cb`, the price `p = (a + cb)/2b` maximises `(p − c)(a − bp)` over all prices; the output is
`(a − cb)/2 > 0` (the market is served) and `p > c`. -/
theorem claim_3_2_2_1_a {a b c : ℝ} (hb : 0 < b) (hab : c * b < a) :
    (∀ p, (p - c) * (a - b * p) ≤
      ((a + c * b) / (2 * b) - c) * (a - b * ((a + c * b) / (2 * b)))) ∧
    a - b * ((a + c * b) / (2 * b)) = (a - c * b) / 2 ∧ 0 < (a - c * b) / 2 ∧
    c < (a + c * b) / (2 * b) := by
  refine ⟨fun p => ?_, by field_simp; ring, by linarith, ?_⟩
  · have key : ((a + c * b) / (2 * b) - c) * (a - b * ((a + c * b) / (2 * b))) -
        (p - c) * (a - b * p) = b * (p - (a + c * b) / (2 * b)) ^ 2 := by
      field_simp; ring
    nlinarith [mul_nonneg hb.le (sq_nonneg (p - (a + c * b) / (2 * b)))]
  · rw [lt_div_iff₀ (by linarith)]
    linarith

/-- **Claim** (Tirole, §3.2.2.1, p. 139). With all markets served, the uniform price maximising
`(p̄ − c)[∑aᵢ − (∑bᵢ)p̄]` is `p̄ = [∑aᵢ + c∑bᵢ]/2∑bᵢ`, and total output is
`∑ q̄ᵢ = [∑aᵢ − c∑bᵢ]/2`. -/
theorem claim_3_2_2_1_b {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, c * b i < a i) :
    (∀ p, (p - c) * (∑ i, a i - (∑ i, b i) * p) ≤
      ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) - c) *
        (∑ i, a i - (∑ i, b i) * ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)))) ∧
    ∑ i, (a i - b i * ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i))) =
      (∑ i, a i - c * ∑ i, b i) / 2 := by
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hAB : c * ∑ i, b i < ∑ i, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hab i)
  obtain ⟨h1, h2, -⟩ := claim_3_2_2_1_a hB hAB
  refine ⟨h1, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h2]

/-- **Footnote 8** (Tirole, p. 139). All markets are served at the uniform price `p̄` (the
truncated demands `max(aᵢ − bᵢp̄, 0)` coincide with the linear ones) iff `aᵢ − bᵢp̄ ≥ 0` for
all `i`. -/
theorem footnote_3_8 {ι : Type*} (a b : ι → ℝ) (pbar : ℝ) :
    (∀ i, max (a i - b i * pbar) 0 = a i - b i * pbar) ↔ ∀ i, 0 ≤ a i - b i * pbar :=
  forall_congr' (fun _ => max_eq_left_iff)

/-- **Claim** (Robinson 1933; Tirole, §3.2.2.1, p. 139). With linear demands and all markets
served, total output is the same under discrimination and under uniform pricing:
`∑ qᵢ = ∑ q̄ᵢ`, i.e. `∑ Δqᵢ = 0`. -/
theorem claim_3_2_2_1_c {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, c * b i < a i) :
    ∑ i, (a i - b i * ((a i + c * b i) / (2 * b i))) =
      ∑ i, (a i - b i * ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i))) := by
  rw [(claim_3_2_2_1_b hb hab).2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => (claim_3_2_2_1_a (hb i) (hab i)).2.1)

/-- The surplus difference for a linear demand: `∫_p^q (a − bx) dx = a(q − p) − b(q² − p²)/2`. -/
theorem consSurplus_linear_sub (a b M p q : ℝ) :
    consSurplus (fun x => a - b * x) M p - consSurplus (fun x => a - b * x) M q =
      a * (q - p) - b * (q ^ 2 - p ^ 2) / 2 := by
  have hc : Continuous (fun x : ℝ => a - b * x) := by fun_prop
  rw [consSurplus_sub (fun x y => hc.intervalIntegrable x y)]
  have hd : ∀ x ∈ Set.uIcc p q, HasDerivAt (fun x : ℝ => a * x - b * x ^ 2 / 2) (a - b * x) x := by
    intro x _
    have h1 := (hasDerivAt_id x).const_mul a
    have h2 := ((hasDerivAt_pow 2 x).const_mul b).div_const 2
    convert h1.sub h2 using 1
    · funext y; simp only [Pi.sub_apply, id]
    · rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable p q)]
  ring

/-- With linear demands `Dᵢ(p) = aᵢ − bᵢp`, the welfare change from the uniform price `p̄` to any
prices `pᵢ` is `ΔW = −½∑bᵢ(pᵢ − p̄)² − (p̄ − c)∑bᵢ(pᵢ − p̄)`. -/
theorem td_linear_welfare_change {ι : Type*} [Fintype ι] (a b M p : ι → ℝ) (c pbar : ℝ) :
    welfareCRS (fun i x => a i - b i * x) M c p -
        welfareCRS (fun i x => a i - b i * x) M c (fun _ => pbar) =
      -(1 / 2) * ∑ i, b i * (p i - pbar) ^ 2 - (pbar - c) * ∑ i, b i * (p i - pbar) := by
  unfold welfareCRS
  have h : ∀ i, consSurplus (fun x => a i - b i * x) (M i) (p i) -
      consSurplus (fun x => a i - b i * x) (M i) pbar =
        a i * (pbar - p i) - b i * (pbar ^ 2 - p i ^ 2) / 2 :=
    fun i => consSurplus_linear_sub (a i) (b i) (M i) (p i) pbar
  have e : ∀ i, consSurplus (fun x => a i - b i * x) (M i) (p i) =
      consSurplus (fun x => a i - b i * x) (M i) pbar +
        (a i * (pbar - p i) - b i * (pbar ^ 2 - p i ^ 2) / 2) := fun i => by linarith [h i]
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ i, (-(1 / 2) * (b i * (p i - pbar) ^ 2) - (pbar - c) * (b i * (p i - pbar))) =
      ∑ i, (a i * (pbar - p i) - b i * (pbar ^ 2 - p i ^ 2) / 2) +
        ∑ i, (p i - c) * (a i - b i * p i) - ∑ i, (pbar - c) * (a i - b i * pbar) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum]
  ring

/-- **Claim** (Schmalensee 1981; Tirole, §3.2.2.1, p. 139). With linear demands and all markets
served, welfare is lower under price discrimination: by (3.2) and Robinson's result,
`ΔW ≤ 0`; in fact `ΔW = −½∑bᵢ(pᵢ − p̄)²`, which is negative unless all discriminatory prices
coincide with `p̄`. (The identity holds for the linear formulas without the service condition
`aᵢ > cbᵢ`, which only guarantees that they are the true, nonnegative demands.) -/
theorem claim_3_2_2_1_d {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (M : ι → ℝ) :
    welfareCRS (fun i x => a i - b i * x) M c (fun i => (a i + c * b i) / (2 * b i)) -
        welfareCRS (fun i x => a i - b i * x) M c
          (fun _ => (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) =
      -(1 / 2) * ∑ i, b i * ((a i + c * b i) / (2 * b i) -
        (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) ^ 2 ∧
    welfareCRS (fun i x => a i - b i * x) M c (fun i => (a i + c * b i) / (2 * b i)) ≤
        welfareCRS (fun i x => a i - b i * x) M c
          (fun _ => (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) ∧
    ((∃ i, (a i + c * b i) / (2 * b i) ≠ (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) →
      welfareCRS (fun i x => a i - b i * x) M c (fun i => (a i + c * b i) / (2 * b i)) <
        welfareCRS (fun i x => a i - b i * x) M c
          (fun _ => (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i))) := by
  set pbar := (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) with hpbar
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hzero : ∑ i, b i * ((a i + c * b i) / (2 * b i) - pbar) = 0 := by
    have h1 : ∀ i, b i * ((a i + c * b i) / (2 * b i) - pbar) =
        (a i + c * b i) / 2 - b i * pbar := fun i => by field_simp [(hb i).ne']
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hpbar]
    field_simp
    ring
  have hW := td_linear_welfare_change a b M (fun i => (a i + c * b i) / (2 * b i)) c pbar
  rw [hzero, mul_zero, sub_zero] at hW
  have hnn : 0 ≤ ∑ i, b i * ((a i + c * b i) / (2 * b i) - pbar) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  refine ⟨hW, by linarith, fun ⟨j, hj⟩ => ?_⟩
  have hpos : 0 < ∑ i, b i * ((a i + c * b i) / (2 * b i) - pbar) ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hb j) (sq_pos_of_ne_zero (sub_ne_zero.2 hj))⟩
  linarith

/-! ### The caveat (§3.2.2.2) -/

/-- **Claim** (Tirole, §3.2.2.2, p. 139). When forced to charge a uniform price the monopolist
"robs Peter to pay Paul". With linear demands (all markets served) the uniform price is the
`bᵢ`-weighted average of the discriminatory prices, `p̄ = ∑bᵢpᵢ/∑bᵢ`, so it is above the lowest
and below the highest discriminatory price; and the discriminatory price is higher exactly where
the elasticity `εᵢ = bᵢpᵢ/qᵢ = (aᵢ + cbᵢ)/(aᵢ − cbᵢ)` at the discriminatory optimum is lower
(`c > 0`). -/
theorem claim_3_2_2_2_a {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, c * b i < a i) (hc : 0 < c) :
    (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) =
        (∑ i, b i * ((a i + c * b i) / (2 * b i))) / ∑ i, b i ∧
    (∃ i, (a i + c * b i) / (2 * b i) ≤ (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) ∧
    (∃ j, (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) ≤ (a j + c * b j) / (2 * b j)) ∧
    (∀ i, Monopoly.elasticity (-b i) (a i - b i * ((a i + c * b i) / (2 * b i)))
        ((a i + c * b i) / (2 * b i)) = (a i + c * b i) / (a i - c * b i)) ∧
    (∀ i j, (a i + c * b i) / (2 * b i) ≤ (a j + c * b j) / (2 * b j) →
        (a j + c * b j) / (a j - c * b j) ≤ (a i + c * b i) / (a i - c * b i)) := by
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  set pr : ι → ℝ := fun i => (a i + c * b i) / (2 * b i) with hpr
  have hbp : ∀ i, b i * pr i = (a i + c * b i) / 2 := fun i => by
    simp only [hpr]; field_simp [(hb i).ne']
  have havg : (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) = (∑ i, b i * pr i) / ∑ i, b i := by
    simp only [hbp]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp
  -- the weighted average lies between the extreme prices
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty pr
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty pr
  have hlo : pr i₀ * ∑ i, b i ≤ ∑ i, b i * pr i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hi₀ ▸ Finset.inf'_le pr (Finset.mem_univ i)) (hb i).le
  have hhi : ∑ i, b i * pr i ≤ pr j₀ * ∑ i, b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mul_comm (pr j₀)]
    exact mul_le_mul_of_nonneg_left (hj₀ ▸ Finset.le_sup' pr (Finset.mem_univ i)) (hb i).le
  refine ⟨havg, ⟨i₀, ?_⟩, ⟨j₀, ?_⟩, fun i => ?_, fun i j hij => ?_⟩
  · rw [havg, le_div_iff₀ hB]; exact hlo
  · rw [havg, div_le_iff₀ hB]; exact hhi
  · have hq := (claim_3_2_2_1_a (hb i) (hab i)).2.1
    rw [hq]
    unfold Monopoly.elasticity
    have h2 : (0 : ℝ) < a i - c * b i := by linarith [hab i]
    field_simp [(hb i).ne', h2.ne']
  · have hi := hab i
    have hj := hab j
    have hbi := hb i
    have hbj := hb j
    have hr : a i * b j ≤ a j * b i := by
      have : (a i + c * b i) / (2 * b i) ≤ (a j + c * b j) / (2 * b j) := hij
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
      nlinarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- **Claim** (Tirole, §3.2.2.2, p. 139), the caveat. Two markets, constant marginal cost
`c > 0`, nonnegative demands, the second nonincreasing. Suppose that under the optimal uniform
price `p̄` the first market is served (`D₁(p̄) > 0`) and the second is not (`D₂(p̄) = 0`), and
let `p₂` be a monopoly price for the second market at which it is served (`D₂(p₂) > 0`). Then:
(1) `p̄` is a monopoly price for the first market (`p̄ = p₁ᵐ`); (2) the discriminatory prices
`(p̄, p₂)` are optimal and the monopolist makes at least as much profit as under uniform
pricing; (3) welfare is at least as high under discrimination, by at least `(p₂ − c)D₂(p₂) ≥ 0`
(from (3.1)); (4) consumers in market 1 are unaffected and consumers in market 2 are better
off — strictly if `D₂ > 0` on `(p₂, p̄)`: a Pareto improvement. -/
theorem claim_3_2_2_2_b {D₁ D₂ : ℝ → ℝ} {M₁ M₂ c pbar p₂ : ℝ}
    (hI₂ : ∀ x y, IntervalIntegrable D₂ volume x y) (hc : 0 < c)
    (hD₁ : ∀ x, 0 ≤ D₁ x) (hD₂ : ∀ x, 0 ≤ D₂ x) (hanti₂ : AntitoneOn D₂ (Set.Ioi 0))
    (hpbar : 0 < pbar)
    (hunif : ∀ p, 0 < p → (p - c) * (D₁ p + D₂ p) ≤ (pbar - c) * (D₁ pbar + D₂ pbar))
    (hserved : 0 < D₁ pbar) (hclosed : D₂ pbar = 0)
    (hp₂ : 0 < p₂) (hmono₂ : ∀ p, 0 < p → (p - c) * D₂ p ≤ (p₂ - c) * D₂ p₂)
    (hserved₂ : 0 < D₂ p₂) :
    (∀ p, 0 < p → (p - c) * D₁ p ≤ (pbar - c) * D₁ pbar) ∧
    (∀ q₁ q₂, 0 < q₁ → 0 < q₂ → (q₁ - c) * D₁ q₁ + (q₂ - c) * D₂ q₂ ≤
      (pbar - c) * D₁ pbar + (p₂ - c) * D₂ p₂) ∧
    (pbar - c) * (D₁ pbar + D₂ pbar) ≤ (pbar - c) * D₁ pbar + (p₂ - c) * D₂ p₂ ∧
    (0 ≤ (p₂ - c) * D₂ p₂ ∧
      (pbar - c) * D₁ pbar + (p₂ - c) * D₂ p₂ +
          (consSurplus D₁ M₁ pbar + consSurplus D₂ M₂ p₂) -
        ((pbar - c) * (D₁ pbar + D₂ pbar) +
          (consSurplus D₁ M₁ pbar + consSurplus D₂ M₂ pbar)) ≥ (p₂ - c) * D₂ p₂) ∧
    (p₂ < pbar ∧ consSurplus D₂ M₂ pbar ≤ consSurplus D₂ M₂ p₂ ∧
      ((∀ x ∈ Set.Ioo p₂ pbar, 0 < D₂ x) →
        consSurplus D₂ M₂ pbar < consSurplus D₂ M₂ p₂)) := by
  have hpc : c ≤ pbar := by
    have h := hunif c hc
    rw [sub_self, zero_mul] at h
    by_contra hlt
    have : (pbar - c) * D₁ pbar < 0 := mul_neg_of_neg_of_pos (by linarith) hserved
    rw [hclosed, add_zero] at h
    linarith
  have hp₂c : c ≤ p₂ := by
    have h := hmono₂ c hc
    rw [sub_self, zero_mul] at h
    by_contra hlt
    have : (p₂ - c) * D₂ p₂ < 0 := mul_neg_of_neg_of_pos (by linarith) hserved₂
    linarith
  have h1 : ∀ p, 0 < p → (p - c) * D₁ p ≤ (pbar - c) * D₁ pbar := by
    intro p hp
    have h := hunif p hp
    rw [hclosed, add_zero] at h
    rcases le_total c p with hcp | hcp
    · have : (p - c) * D₁ p ≤ (p - c) * (D₁ p + D₂ p) :=
        mul_le_mul_of_nonneg_left (by linarith [hD₂ p]) (by linarith)
      linarith
    · have : (p - c) * D₁ p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD₁ p)
      have : 0 ≤ (pbar - c) * D₁ pbar := mul_nonneg (by linarith) (hD₁ pbar)
      linarith
  have hprof2 : 0 ≤ (p₂ - c) * D₂ p₂ := mul_nonneg (by linarith) (hD₂ p₂)
  have hp₂lt : p₂ < pbar := by
    by_contra hle
    have := hanti₂ (Set.mem_Ioi.2 hpbar) (Set.mem_Ioi.2 hp₂) (not_lt.1 hle)
    linarith
  have hS₂ := consSurplus_sub hI₂ M₂ p₂ pbar
  have hS₂nn : 0 ≤ ∫ x in p₂..pbar, D₂ x :=
    intervalIntegral.integral_nonneg (μ := volume) hp₂lt.le (fun x _ => hD₂ x)
  refine ⟨h1, fun q₁ q₂ hq₁ hq₂ => ?_, ?_, ⟨hprof2, ?_⟩, ⟨hp₂lt, by linarith, fun hpos => ?_⟩⟩
  · linarith [h1 q₁ hq₁, hmono₂ q₂ hq₂]
  · rw [hclosed, add_zero]; linarith
  · rw [hclosed]; linarith
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on (hI₂ p₂ pbar) hpos hp₂lt
    linarith

/-- **Footnote 9** (Posner 1976; Tirole, p. 139). If the monopoly rent is completely dissipated,
welfare is consumer surplus. Under perfect discrimination (the two-part tariff of §3.1) each
consumer is left with zero net surplus, whereas under linear pricing at any output `qᵐ ≥ 0`
with downward-sloping demand consumer surplus `∫₀^{qᵐ}P − P(qᵐ)qᵐ` is nonnegative: perfect
discrimination is then (weakly) detrimental. -/
theorem footnote_3_9 {P C : ℝ → ℝ} {pc qc qm : ℝ} {n : ℕ} (hn : 0 < n)
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcomp : IsCompetitiveOutcome P C pc qc)
    (hqc : 0 < qc) (hqm : 0 ≤ qm) (hanti : AntitoneOn P (Set.Icc 0 qm)) :
    indivGross P n (qc / n) - twoPartTariff (netSurplusAt P pc qc / n) pc (qc / n) = 0 ∧
      0 ≤ Monopoly.consumerSurplus P qm := by
  refine ⟨(claim_3_1_d hn hPi hcomp hqc).2.2, ?_⟩
  have h := pd_const_le_integral (k := P qm) hqm (hPi 0 qm) (fun x hx =>
    hanti ⟨hx.1, hx.2⟩ ⟨hqm, le_rfl⟩ hx.2)
  unfold Monopoly.consumerSurplus Monopoly.grossUtility
  linarith

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Spatial discrimination and vertical controls

Tirole, §3.2.3-§3.2.4, pp. 140-142, with the Answers and Hints to Exercise 3.2, p. 163.

**Spatial discrimination (§3.2.3.1).** A monopolist at a plant sells to customers at distance
`x`; transport costs `tx` per unit, production costs `c` per unit, all customers have demand
`D(p)` at the delivered price `p`. At `x` he maximises `(p − tx − c)D(p)`, a monopoly problem
with marginal cost `c + tx` (`claim_3_2_3_1_a`; the transport cost is an excise tax).
* `claim_3_2_3_1_b`: exponential demand `Ke^{-λp}`: the unique optimal delivered price is
  `c + tx + 1/λ`, `dp = t dx`, and the f.o.b. price is the same for every customer.
* `claim_3_2_3_1_c`: linear demand `max(0, a − bp)`: the unique optimal delivered price is
  `(a/b + c + tx)/2`, `dp = t dx/2` (freight absorption), the f.o.b. price falls with `x`.
* `claim_3_2_3_1_d`: constant elasticity `Kp^{-ε}`: the unique optimal delivered price is
  `(c + tx)/(1 − 1/ε)`, `dp = t dx/(1 − 1/ε) > t dx`, the f.o.b. price rises with `x`.
* `claim_3_2_3_1_e`: arbitrage with the monopolist's transport technology: the exponential and
  linear schedules are arbitrage-proof, the constant-elasticity schedule is not.

**Exercise 3.2** (linear demand `a − b(p + tx)` at the f.o.b. price `p`, customers uniform on
`[0, 1]`): `exercise_3_2_i` (discriminatory f.o.b. prices, 50 percent freight absorption),
`exercise_3_2_ii` (uniform f.o.b. price `a/2b + c/2 − t/4` when the whole market is served),
`exercise_3_2_ii_cross` (cross-subsidisation from distant to local customers; the uniform price
is the average discriminatory price), `exercise_3_2_iii`, `exercise_3_2_iii_served`,
`exercise_3_2_iii_hint` (discrimination serves the larger market).

**Vertical controls (§3.2.3.2).** Two (or any number of) competitive downstream industries with
one-for-one technology and constant-elasticity demands: the optimal input prices are exactly
`pᵢ* = c/(1 − 1/εᵢ)` (`claim_3_2_3_2_a`), so `ε₂ > ε₁` gives `p₂* < p₁*` (`claim_3_2_3_2_b`).

Departures (docs/corrections.md): prices are restricted to be positive (as in Ch. 1's
`IsMonopolyPrice`); linear demands are truncated at zero; Exercise 3.2 (ii) maximises over the
uniform prices that serve the whole market; (iii) is proved for every optimal uniform price.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### Spatial discrimination (§3.2.3.1) -/

/-- The monopolist's profit from customers at distance `x` at the delivered price `p`:
`(p − tx − c) D(p)` (Tirole, §3.2.3.1, p. 140). -/
def spatialProfit (D : ℝ → ℝ) (c t x p : ℝ) : ℝ := (p - t * x - c) * D p

/-- `p` is an optimal delivered price at distance `x`: it maximises `spatialProfit` over
positive prices (Tirole, §3.2.3.1, p. 140). -/
def IsSpatialPrice (D : ℝ → ℝ) (c t x p : ℝ) : Prop :=
  0 < p ∧ ∀ q, 0 < q → spatialProfit D c t x q ≤ spatialProfit D c t x p

/-- **Claim** (Tirole, §3.2.3.1, p. 140). The transportation cost is analogous to an excise
tax: the spatial profit is Ch. 1's monopoly profit with marginal cost `c + tx`, and an
optimal delivered price is a monopoly price (`TIO.Monopoly.IsMonopolyPrice`) for it. -/
theorem claim_3_2_3_1_a (D : ℝ → ℝ) (c t x p : ℝ) :
    spatialProfit D c t x p = Monopoly.priceProfit D (fun q => (c + t * x) * q) p ∧
      (IsSpatialPrice D c t x p ↔ Monopoly.IsMonopolyPrice D (fun q => (c + t * x) * q) p) := by
  have h : ∀ q, spatialProfit D c t x q = Monopoly.priceProfit D (fun q => (c + t * x) * q) q :=
    fun q => by unfold spatialProfit Monopoly.priceProfit; ring
  refine ⟨h p, ?_⟩
  unfold IsSpatialPrice Monopoly.IsMonopolyPrice
  simp only [h]

/-- **Claim** (Tirole, §3.2.3.1, p. 140), exponential demand `D(p) = Ke^{-λp}` (`K, λ > 0`).
The unique optimal delivered price at distance `x ≥ 0` is `p(x) = c + tx + 1/λ`; hence
`dp = t dx` and the f.o.b. price `p(x) − tx = c + 1/λ` is the same for all customers (no
price discrimination). -/
theorem claim_3_2_3_1_b {K lam c t x : ℝ} (hK : 0 < K) (hlam : 0 < lam) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (∀ p, IsSpatialPrice (fun q => K * Real.exp (-(lam * q))) c t x p ↔
      p = c + t * x + 1 / lam) ∧
      HasDerivAt (fun y => c + t * y + 1 / lam) t x ∧
      ∀ y, (c + t * y + 1 / lam) - t * y = c + 1 / lam := by
  set m := c + t * x with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  set ps := c + t * x + 1 / lam with hps
  have hps0 : 0 < ps := by rw [hps]; positivity
  -- strict optimality of `ps`
  have key : ∀ q, q ≠ ps → spatialProfit (fun q => K * Real.exp (-(lam * q))) c t x q <
      spatialProfit (fun q => K * Real.exp (-(lam * q))) c t x ps := by
    intro q hq
    unfold spatialProfit
    have hu : lam * (q - m) - 1 ≠ 0 := by
      intro h0
      apply hq
      rw [hps]
      field_simp at h0 ⊢
      linarith
    have h := Real.add_one_lt_exp hu
    have he : Real.exp (lam * (q - m) - 1) * Real.exp (-(lam * q)) =
        Real.exp (-(lam * ps)) := by
      rw [← Real.exp_add, hps]
      congr 1
      field_simp
      ring
    have hE : 0 < Real.exp (-(lam * q)) := Real.exp_pos _
    have h2 := mul_lt_mul_of_pos_right h hE
    rw [he] at h2
    have h3 := mul_lt_mul_of_pos_left h2 (div_pos hK hlam)
    have e1 : (q - t * x - c) * (K * Real.exp (-(lam * q))) =
        K / lam * ((lam * (q - m) - 1 + 1) * Real.exp (-(lam * q))) := by
      rw [hm]; field_simp; ring
    have e2 : (ps - t * x - c) * (K * Real.exp (-(lam * ps))) =
        K / lam * Real.exp (-(lam * ps)) := by
      rw [hps]; field_simp; ring
    rw [e1, e2]
    exact h3
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_, fun y => by ring⟩
  · by_contra hne
    exact absurd (hp.2 ps hps0) (not_le.2 (key p hne))
  · rw [hp]
    refine ⟨hps0, fun q _ => ?_⟩
    rcases eq_or_ne q ps with h | h
    · rw [h]
    · exact (key q h).le
  · simpa using ((hasDerivAt_id x).const_mul t).const_add c |>.add_const (1 / lam)

/-- The linear-demand profit `(P − m)·max(0, a − bP)` is maximised exactly at
`P* = (a/b + m)/2` when `a − bm > 0`, where the demand and the profit are positive. -/
theorem sv_linear_max {a b m : ℝ} (hb : 0 < b) (hv : 0 < a - b * m) :
    0 < a - b * ((a / b + m) / 2) ∧ 0 < ((a / b + m) / 2 - m) * (a - b * ((a / b + m) / 2)) ∧
      ∀ P, P ≠ (a / b + m) / 2 →
        (P - m) * max 0 (a - b * P) < ((a / b + m) / 2 - m) * (a - b * ((a / b + m) / 2)) := by
  set ps := (a / b + m) / 2 with hps
  have ha : a = b * (2 * ps - m) := by rw [hps]; field_simp; ring
  have hd : 0 < ps - m := by
    have : 0 < b * (ps - m) := by nlinarith
    exact pos_of_mul_pos_right this hb.le
  have hdem : 0 < a - b * ps := by rw [ha]; nlinarith
  have hopt : (ps - m) * (a - b * ps) = b * (ps - m) ^ 2 := by rw [ha]; ring
  refine ⟨hdem, by rw [hopt]; positivity, fun P hP => ?_⟩
  rw [hopt]
  rcases le_total (a - b * P) 0 with h | h
  · rw [max_eq_left h, mul_zero]; positivity
  · rw [max_eq_right h, ha]
    have : 0 < (P - ps) ^ 2 := by
      have : P - ps ≠ 0 := sub_ne_zero.2 hP
      positivity
    nlinarith

/-- **Claim** (Tirole, §3.2.3.1, p. 140), linear demand `D(p) = max(0, a − bp)` (`a, b > 0`),
at a distance `x ≥ 0` where the customers are worth serving (`a − b(c + tx) > 0`). The unique
optimal delivered price is `p(x) = (a/b + c + tx)/2`; hence `dp = t dx/2` (the consumer does not
pay the full transportation cost: freight absorption), and the f.o.b. price `p(x) − tx` is
strictly decreasing in `x` when `t > 0` (discrimination against the nearest customers). -/
theorem claim_3_2_3_1_c {a b c t x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hv : 0 < a - b * (c + t * x)) :
    (∀ p, IsSpatialPrice (fun q => max 0 (a - b * q)) c t x p ↔
      p = (a / b + c + t * x) / 2) ∧
      HasDerivAt (fun y => (a / b + c + t * y) / 2) (t / 2) x ∧
      (0 < t → StrictAnti (fun y => (a / b + c + t * y) / 2 - t * y)) := by
  obtain ⟨_, _, hlt⟩ := sv_linear_max hb hv
  have hps : (a / b + (c + t * x)) / 2 = (a / b + c + t * x) / 2 := by ring
  rw [hps] at hlt
  set ps := (a / b + c + t * x) / 2 with hpsd
  have hps0 : 0 < ps := by rw [hpsd]; have := div_pos ha hb; positivity
  have key : ∀ q, q ≠ ps → spatialProfit (fun q => max 0 (a - b * q)) c t x q <
      spatialProfit (fun q => max 0 (a - b * q)) c t x ps := by
    intro q hq
    have h := hlt q hq
    have hpos : 0 < a - b * ps := by
      obtain ⟨h1, _, _⟩ := sv_linear_max hb hv
      rw [hps] at h1
      exact h1
    unfold spatialProfit
    simp only
    rw [max_eq_right hpos.le]
    have e1 : q - t * x - c = q - (c + t * x) := by ring
    have e2 : ps - t * x - c = ps - (c + t * x) := by ring
    rw [e1, e2]
    exact h
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_, fun htp => ?_⟩
  · by_contra hne
    exact absurd (hp.2 ps hps0) (not_le.2 (key p hne))
  · rw [hp]
    refine ⟨hps0, fun q _ => ?_⟩
    rcases eq_or_ne q ps with h | h
    · rw [h]
    · exact (key q h).le
  · have := (((hasDerivAt_id x).const_mul t).const_add (a / b + c)).div_const 2
    simpa [add_assoc] using this
  · intro y z hyz
    simp only
    nlinarith

/-- **Claim** (Tirole, §3.2.3.1, p. 140), constant-elasticity demand `D(p) = Kp^{-ε}`
(`K > 0`, `ε > 1`), unit cost `c > 0`. The unique optimal delivered price at distance `x ≥ 0`
is `p(x) = (c + tx)/(1 − 1/ε)`; hence `dp = t dx/(1 − 1/ε)`, which exceeds `t dx` when
`t > 0`, and the f.o.b. price `p(x) − tx` is strictly increasing in `x` (discrimination against
the farthest customers). The existence part is Ch. 1's `TIO.Monopoly.cePm_isMonopolyPrice`, the
uniqueness the constant-Lerner-index rule `TIO.Monopoly.claim_1_1_1_1_b` (both imported). -/
theorem claim_3_2_3_1_d {K ε c t x : ℝ} (hK : 0 < K) (hε : 1 < ε) (hc : 0 < c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) :
    (∀ p, IsSpatialPrice (fun q => K * q ^ (-ε)) c t x p ↔ p = (c + t * x) / (1 - 1 / ε)) ∧
      HasDerivAt (fun y => (c + t * y) / (1 - 1 / ε)) (t / (1 - 1 / ε)) x ∧
      (0 < t → t < t / (1 - 1 / ε) ∧
        StrictMono (fun y => (c + t * y) / (1 - 1 / ε) - t * y)) := by
  have hε0 : 0 < ε := by linarith
  have h1ε : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := (div_lt_one hε0).2 hε
    linarith
  have h1ε' : 1 - 1 / ε < 1 := by
    have : 0 < 1 / ε := by positivity
    linarith
  set m := c + t * x with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  have hcePm : Monopoly.cePm ε m = m / (1 - 1 / ε) := by
    unfold Monopoly.cePm; field_simp
  obtain ⟨hpm, hmax⟩ := Monopoly.cePm_isMonopolyPrice hε hm0
  rw [hcePm] at hpm hmax
  have hsp : ∀ q, spatialProfit (fun q => K * q ^ (-ε)) c t x q = K * ((q - m) * q ^ (-ε)) :=
    fun q => by unfold spatialProfit; rw [hm]; ring
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_, fun htp => ⟨?_, ?_⟩⟩
  · have hmon := ((claim_3_2_3_1_a _ c t x p).2).1 hp
    have hC : HasDerivAt (fun q => (c + t * x) * q) (c + t * x) (K * p ^ (-ε)) := by
      simpa using (hasDerivAt_id (K * p ^ (-ε))).const_mul (c + t * x)
    have h := Monopoly.claim_1_1_1_1_b hK hε0 hmon hC
    have hp0 := hp.1
    rw [← hm] at h
    field_simp at h
    rw [eq_div_iff h1ε.ne']
    field_simp
    linarith
  · rw [hp]
    refine ⟨hpm, fun q hq => ?_⟩
    rw [hsp, hsp]
    exact mul_le_mul_of_nonneg_left (hmax q hq) hK.le
  · simpa using (((hasDerivAt_id x).const_mul t).const_add c).div_const (1 - 1 / ε)
  · rw [lt_div_iff₀ h1ε]
    nlinarith
  · intro y z hyz
    simp only
    have h2 : t * (z - y) < t * (z - y) / (1 - 1 / ε) := by
      rw [lt_div_iff₀ h1ε]
      have : 0 < t * (z - y) := mul_pos htp (by linarith)
      nlinarith
    have e : (c + t * z) / (1 - 1 / ε) - (c + t * y) / (1 - 1 / ε) =
        t * (z - y) / (1 - 1 / ε) := by field_simp; ring
    linarith

/-- A delivered-price schedule `P` on `x ≥ 0` is immune to arbitrage when the arbitrageurs can
use the monopolist's transport technology (cost `t` per unit and unit distance): no customer can
buy at `x` and ship to `y` more cheaply than the delivered price at `y`. -/
def IsArbitrageProof (P : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → P y ≤ P x + t * |y - x|

/-- **Claim** (Tirole, §3.2.3.1, p. 140). If the transport technology used by the monopolist is
commonly available, arbitrage invalidates the constant-elasticity schedule (customers near the
factory buy and resell farther away), while freight absorption (linear demand) is immune to
arbitrage, and so is the uniform f.o.b. schedule of exponential demand. The schedules are the
optimal ones of `claim_3_2_3_1_b`, `claim_3_2_3_1_c`, `claim_3_2_3_1_d`. -/
theorem claim_3_2_3_1_e {a b c t lam ε : ℝ} (ht : 0 ≤ t) (hε : 1 < ε) :
    IsArbitrageProof (fun x => c + t * x + 1 / lam) t ∧
      IsArbitrageProof (fun x => (a / b + c + t * x) / 2) t ∧
      (0 < t → 0 < c → ¬ IsArbitrageProof (fun x => (c + t * x) / (1 - 1 / ε)) t) := by
  refine ⟨fun x y _ _ => ?_, fun x y _ _ => ?_, fun htp hc hA => ?_⟩
  · have := le_abs_self (y - x)
    have := mul_le_mul_of_nonneg_left this ht
    simp only
    linarith
  · have h1 := le_abs_self (y - x)
    have h2 := abs_nonneg (y - x)
    have := mul_le_mul_of_nonneg_left h1 ht
    have := mul_nonneg ht h2
    simp only
    linarith
  · have hε0 : 0 < ε := by linarith
    have h1ε : 0 < 1 - 1 / ε := by
      have : 1 / ε < 1 := (div_lt_one hε0).2 hε
      linarith
    have h1ε' : 1 - 1 / ε < 1 := by
      have : 0 < 1 / ε := by positivity
      linarith
    have h := hA 0 1 le_rfl zero_le_one
    simp only [mul_zero, add_zero, sub_zero, abs_one, mul_one] at h
    rw [add_div] at h
    have : t < t / (1 - 1 / ε) := by rw [lt_div_iff₀ h1ε]; nlinarith
    linarith

/-! ### Exercise 3.2 -/

/-- The profit from the customers at `x` at the f.o.b. price `p` when the customer pays the
transport (linear demand `max(0, a − b(p + tx))`) (Tirole, Exercise 3.2, p. 141; Answers,
p. 163). -/
def fobProfit (a b c t x p : ℝ) : ℝ := (p - c) * max 0 (a - b * (p + t * x))

/-- The profit from a uniform f.o.b. price `p̄`, customers uniform on `[0, 1]`:
`∫₀¹ (p̄ − c) max(0, a − b(p̄ + tx)) dx` (Tirole, Answers, p. 163). -/
noncomputable def uniformFobProfit (a b c t p : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, fobProfit a b c t x p

/-- **Exercise 3.2 (i)** (Tirole, p. 141; Answers, p. 163). With discrimination, at each
`x` where the customers are worth serving (`a − b(c + tx) > 0`), the unique optimal f.o.b.
price is `p(x) = a/2b + c/2 − tx/2`; the delivered price is `a/2b + c/2 + tx/2`, which rises by
`t dx/2` (50 percent freight absorption). -/
theorem exercise_3_2_i {a b c t x : ℝ} (hb : 0 < b) (hv : 0 < a - b * (c + t * x)) :
    (∀ p, p ≠ a / (2 * b) + c / 2 - t * x / 2 →
      fobProfit a b c t x p < fobProfit a b c t x (a / (2 * b) + c / 2 - t * x / 2)) ∧
      (a / (2 * b) + c / 2 - t * x / 2) + t * x = a / (2 * b) + c / 2 + t * x / 2 ∧
      HasDerivAt (fun y => a / (2 * b) + c / 2 + t * y / 2) (t / 2) x := by
  have hv' : 0 < (a - b * t * x) - b * c := by linarith
  obtain ⟨hdem, _, hlt⟩ := sv_linear_max hb hv'
  have hps : ((a - b * t * x) / b + c) / 2 = a / (2 * b) + c / 2 - t * x / 2 := by
    field_simp; ring
  rw [hps] at hdem hlt
  refine ⟨fun p hp => ?_, by ring, ?_⟩
  · have h := hlt p hp
    unfold fobProfit
    have e : ∀ q, a - b * (q + t * x) = a - b * t * x - b * q := fun q => by ring
    rw [e, e, max_eq_right hdem.le]
    exact h
  · have := ((hasDerivAt_id x).const_mul t).div_const 2 |>.const_add (a / (2 * b) + c / 2)
    simpa using this

/-- When the whole market is served at `p̄` (`a − b(p̄ + t) ≥ 0`, `t ≥ 0`), the uniform f.o.b.
profit is `(p̄ − c)(a − bp̄ − bt/2)` (Tirole, Answers, p. 163). -/
theorem uniformFobProfit_eq {a b c t p : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hw : 0 ≤ a - b * (p + t)) :
    uniformFobProfit a b c t p = (p - c) * (a - b * p - b * t / 2) := by
  unfold uniformFobProfit fobProfit
  have hcongr : Set.EqOn (fun x => (p - c) * max 0 (a - b * (p + t * x)))
      (fun x => (p - c) * (a - b * p) - ((p - c) * b * t) * x) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1 : t * x ≤ t := by nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ a - b * (p + t * x) := by nlinarith
    simp only
    rw [max_eq_right h2]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  · simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- **Exercise 3.2 (ii)** (Tirole, p. 141; Answers, p. 163). With competitive transport at
unit cost `t ≥ 0`, among the uniform f.o.b. prices that serve the whole market the optimal one
is `p̄ = a/2b + c/2 − t/4` (provided it serves the whole market itself); the delivered price is
`p̄ + tx = a/2b + c/2 + tx − t/4`. -/
theorem exercise_3_2_ii {a b c t : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hw : 0 ≤ a - b * ((a / (2 * b) + c / 2 - t / 4) + t)) :
    ∀ p, 0 ≤ a - b * (p + t) →
      uniformFobProfit a b c t p ≤ uniformFobProfit a b c t (a / (2 * b) + c / 2 - t / 4) := by
  intro p hp
  rw [uniformFobProfit_eq ht hb hp, uniformFobProfit_eq ht hb hw]
  have ha : a = b * (2 * (a / (2 * b))) := by field_simp
  set A := a / (2 * b)
  rw [ha]
  nlinarith [sq_nonneg (p - (A + c / 2 - t / 4)), hb]

/-- **Exercise 3.2 (ii)**, cross-subsidisation (Tirole, p. 141; Answers, p. 163). The uniform
delivered price minus the discriminatory one is `t(x − 1/2)/2`: under discrimination the
delivered price is higher for `x < 1/2` and lower for `x > 1/2`, so uniform pricing involves a
cross-subsidisation from distant customers to local ones. The uniform f.o.b. price is the
average over `[0, 1]` of the discriminatory f.o.b. prices. -/
theorem exercise_3_2_ii_cross (a b c t x : ℝ) :
    ((a / (2 * b) + c / 2 - t / 4) + t * x) - ((a / (2 * b) + c / 2 - t * x / 2) + t * x) =
      t * (x - 1 / 2) / 2 ∧
      (0 < t → (x < 1 / 2 → (a / (2 * b) + c / 2 - t / 4) + t * x <
          (a / (2 * b) + c / 2 - t * x / 2) + t * x) ∧
        (1 / 2 < x → (a / (2 * b) + c / 2 - t * x / 2) + t * x <
          (a / (2 * b) + c / 2 - t / 4) + t * x)) ∧
      ∫ y in (0 : ℝ)..1, (a / (2 * b) + c / 2 - t * y / 2) = a / (2 * b) + c / 2 - t / 4 := by
  refine ⟨by ring, fun htp => ⟨fun hx => by nlinarith, fun hx => by nlinarith⟩, ?_⟩
  have e : (fun y : ℝ => a / (2 * b) + c / 2 - t * y / 2) =
      fun y => (a / (2 * b) + c / 2) - (t / 2) * y := by
    funext y; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- **Exercise 3.2 (iii)**, who is served under discrimination (Tirole, p. 141). At the optimal
discriminatory f.o.b. price the customers at `x` buy a positive quantity if
`a − b(c + tx) > 0`; if `a − b(c + tx) ≤ 0`, every profit-maximising f.o.b. price sells
nothing there. -/
theorem exercise_3_2_iii_served {a b c t x : ℝ} (hb : 0 < b) :
    (0 < a - b * (c + t * x) →
      0 < a - b * ((a / (2 * b) + c / 2 - t * x / 2) + t * x)) ∧
      (a - b * (c + t * x) ≤ 0 → ∀ p, (∀ q, fobProfit a b c t x q ≤ fobProfit a b c t x p) →
        max 0 (a - b * (p + t * x)) = 0) := by
  refine ⟨fun hv => ?_, fun hv p hp => ?_⟩
  · have e : a - b * ((a / (2 * b) + c / 2 - t * x / 2) + t * x) =
        (a - b * (c + t * x)) / 2 := by field_simp; ring
    rw [e]; linarith
  · have h0 := hp c
    unfold fobProfit at h0
    rw [sub_self, zero_mul] at h0
    rcases le_or_gt (a - b * (p + t * x)) 0 with h | h
    · exact max_eq_left h
    · exfalso
      rw [max_eq_right h.le] at h0
      have hpc : p < c := by nlinarith
      nlinarith

/-- The integrand of the uniform f.o.b. profit is continuous in the location. -/
theorem fobProfit_continuous (a b c t p : ℝ) : Continuous (fun x => fobProfit a b c t x p) := by
  unfold fobProfit
  fun_prop

/-- **Exercise 3.2 (iii)** (Tirole, p. 141; Answers, p. 163), precise version. Let `b, t > 0`
and let the nearest customers be worth serving (`a − bc > 0`). Every optimal uniform f.o.b.
price `p̄` (maximising `uniformFobProfit` over all prices) exceeds `c`; hence every customer
served under uniform pricing is served under discrimination (`exercise_3_2_iii_served`), and if
uniform pricing leaves some customer in `[0, 1]` unserved, some customer in `[0, 1]` is served
under discrimination but not under uniform pricing. Discrimination serves the larger market. -/
theorem exercise_3_2_iii {a b c t p : ℝ} (hb : 0 < b) (ht : 0 < t) (hv : 0 < a - b * c)
    (hopt : ∀ q, uniformFobProfit a b c t q ≤ uniformFobProfit a b c t p) :
    c < p ∧ (∀ x, 0 < a - b * (p + t * x) → 0 < a - b * (c + t * x)) ∧
      ((∃ x ∈ Set.Icc (0 : ℝ) 1, a - b * (p + t * x) ≤ 0) →
        ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < a - b * (c + t * x) ∧ a - b * (p + t * x) ≤ 0) := by
  have hcp : c < p := by
    by_contra hle'
    have hle := not_lt.1 hle'
    have hU : uniformFobProfit a b c t p ≤ 0 := by
      unfold uniformFobProfit
      have h := intervalIntegral.integral_mono_on zero_le_one
        ((fobProfit_continuous a b c t p).intervalIntegrable 0 1)
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) (fun x _ => by
          unfold fobProfit
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left _ _))
      simpa using h
    set δ := (a - b * c) / (2 * b) with hδ
    have hδ0 : 0 < δ := div_pos hv (by positivity)
    have hbδ : b * δ = (a - b * c) / 2 := by rw [hδ]; field_simp
    set s := min 1 ((a - b * c) / (4 * b * t)) with hs
    have hs0 : 0 < s := lt_min one_pos (div_pos hv (by positivity))
    have hs1 : s ≤ 1 := min_le_left _ _
    have hst : b * t * s ≤ (a - b * c) / 4 := by
      have h1 : s ≤ (a - b * c) / (4 * b * t) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hb ht).le
      have e : b * t * ((a - b * c) / (4 * b * t)) = (a - b * c) / 4 := by field_simp
      linarith
    have hint := fun u v =>
      (fobProfit_continuous a b c t (c + δ)).intervalIntegrable (μ := volume) u v
    have hpos : 0 < uniformFobProfit a b c t (c + δ) := by
      unfold uniformFobProfit
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s 1)]
      have h2 : 0 ≤ ∫ x in s..1, fobProfit a b c t x (c + δ) := by
        refine intervalIntegral.integral_nonneg hs1 (fun x _ => ?_)
        unfold fobProfit
        exact mul_nonneg (by linarith) (le_max_left _ _)
      have h1 : ∫ _ in (0 : ℝ)..s, δ * ((a - b * c) / 4) ≤
          ∫ x in (0 : ℝ)..s, fobProfit a b c t x (c + δ) := by
        refine intervalIntegral.integral_mono_on hs0.le intervalIntegrable_const (hint 0 s)
          (fun x hx => ?_)
        unfold fobProfit
        have hx1 : b * t * x ≤ b * t * s := mul_le_mul_of_nonneg_left hx.2 (by positivity)
        have hy : (a - b * c) / 4 ≤ a - b * (c + δ + t * x) := by nlinarith
        have := le_trans hy (le_max_right 0 _)
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left this hδ0.le
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have : 0 < s * (δ * ((a - b * c) / 4)) := by positivity
      linarith
    linarith [hopt (c + δ)]
  refine ⟨hcp, fun x hx => by nlinarith, fun ⟨x0, hx0, hy0⟩ => ?_⟩
  rcases le_or_gt (a - b * p) 0 with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hv, by simpa using h⟩
  · refine ⟨(a - b * p) / (b * t), ⟨by positivity, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hx0.2 (mul_pos hb ht).le]
    · have e : a - b * (c + t * ((a - b * p) / (b * t))) = b * (p - c) := by
        field_simp; ring
      rw [e]; nlinarith
    · have e : a - b * (p + t * ((a - b * p) / (b * t))) = 0 := by
        field_simp; ring
      rw [e]

/-- **Exercise 3.2 (iii)**, the Answers' remark (Tirole, p. 163): the delivered price for the
customer at `x = 1` is higher by `t/4` under the uniform f.o.b. price of (ii) than under
discrimination, so his demand is lower by `bt/4`. -/
theorem exercise_3_2_iii_hint (a b c t : ℝ) :
    ((a / (2 * b) + c / 2 - t / 4) + t * 1) - ((a / (2 * b) + c / 2 - t * 1 / 2) + t * 1) =
      t / 4 ∧
      (a - b * ((a / (2 * b) + c / 2 - t * 1 / 2) + t * 1)) -
        (a - b * ((a / (2 * b) + c / 2 - t / 4) + t * 1)) = b * t / 4 := by
  constructor <;> ring

/-! ### Vertical controls as an instrument of discrimination (§3.2.3.2) -/

/-- **Claim** (Tirole, §3.2.3.2, p. 141). Competitive downstream industries `i` with one-for-one
technology price their final goods at the input price, so the monopolist in effect sells to the
final consumers, with demands `Kᵢp^{-εᵢ}` (`Kᵢ > 0`, `εᵢ > 1`), at unit cost `c > 0`. The
input prices `pᵢ` are optimal (`IsDiscriminatoryOptimum`) if and only if
`pᵢ = c/(1 − 1/εᵢ)` for every `i`. Optimality uses Ch. 1's `TIO.Monopoly.cePm_isMonopolyPrice`,
uniqueness the inverse elasticity rule `claim_3_2_1_a`. -/
theorem claim_3_2_3_2_a {ι : Type*} [Fintype ι] {K ε : ι → ℝ} {c : ℝ} (hK : ∀ i, 0 < K i)
    (hε : ∀ i, 1 < ε i) (hc : 0 < c) (p : ι → ℝ) :
    IsDiscriminatoryOptimum (fun i q => K i * q ^ (-ε i)) (fun q => c * q) p ↔
      ∀ i, p i = c / (1 - 1 / ε i) := by
  have h1ε : ∀ i, 0 < 1 - 1 / ε i := fun i => by
    have : 1 / ε i < 1 := (div_lt_one (by linarith [hε i])).2 (hε i)
    linarith
  have hce : ∀ i, Monopoly.cePm (ε i) c = c / (1 - 1 / ε i) := fun i => by
    have : ε i - 1 ≠ 0 := by linarith [hε i]
    have : ε i ≠ 0 := by linarith [hε i]
    unfold Monopoly.cePm; field_simp
  constructor
  · intro hopt i
    have hp := hopt.1
    have hD : ∀ j, HasDerivAt ((fun i q => K i * q ^ (-ε i)) j)
        (K j * (-ε j * p j ^ (-ε j - 1))) (p j) :=
      fun j => Monopoly.hasDerivAt_constElast (hp j)
    have hC : HasDerivAt (fun q => c * q) c (∑ j, K j * p j ^ (-ε j)) := by
      simpa using (hasDerivAt_id (∑ j, K j * p j ^ (-ε j))).const_mul c
    have hD' : ∀ j, K j * (-ε j * p j ^ (-ε j - 1)) < 0 := fun j => by
      have := Real.rpow_pos_of_pos (hp j) (-ε j - 1)
      have := mul_pos (hK j) (mul_pos (by linarith [hε j] : (0 : ℝ) < ε j) this)
      linarith
    have hpos : ∀ j, 0 < K j * p j ^ (-ε j) := fun j =>
      mul_pos (hK j) (Real.rpow_pos_of_pos (hp j) _)
    have h := claim_3_2_1_a hopt hD hC hD' hpos i
    rw [Monopoly.elasticity_constElast (hK i) (hp i)] at h
    have hpi := hp i
    have hεi : ε i ≠ 0 := by linarith [hε i]
    rw [eq_div_iff (h1ε i).ne']
    field_simp at h ⊢
    linarith
  · intro hp
    have hpos : ∀ i, 0 < p i := fun i => by rw [hp i]; exact div_pos hc (h1ε i)
    refine ⟨hpos, fun q hq => ?_⟩
    rw [multimarketProfit_crs, multimarketProfit_crs]
    refine Finset.sum_le_sum (fun i _ => ?_)
    obtain ⟨_, hmax⟩ := Monopoly.cePm_isMonopolyPrice (hε i) hc
    rw [hce i] at hmax
    have h := mul_le_mul_of_nonneg_left (hmax (q i) (hq i)) (hK i).le
    rw [hp i]
    linarith

/-- **Claim** (Tirole, §3.2.3.2, p. 141). With two downstream industries and `ε₂ > ε₁ > 1`, the
optimal input prices satisfy `p₂* = c/(1 − 1/ε₂) < p₁* = c/(1 − 1/ε₁)` (industries indexed
`0, 1` for `1, 2`). -/
theorem claim_3_2_3_2_b {K ε : Fin 2 → ℝ} {c : ℝ} {p : Fin 2 → ℝ} (hK : ∀ i, 0 < K i)
    (hε : ∀ i, 1 < ε i) (hc : 0 < c) (h12 : ε 0 < ε 1)
    (hopt : IsDiscriminatoryOptimum (fun i q => K i * q ^ (-ε i)) (fun q => c * q) p) :
    p 1 = c / (1 - 1 / ε 1) ∧ p 0 = c / (1 - 1 / ε 0) ∧ p 1 < p 0 := by
  have h := (claim_3_2_3_2_a hK hε hc p).1 hopt
  refine ⟨h 1, h 0, ?_⟩
  rw [h 0, h 1]
  have h1ε : 0 < 1 - 1 / ε 0 := by
    have : 1 / ε 0 < 1 := (div_lt_one (by linarith [hε 0])).2 (hε 0)
    linarith
  have hinv : 1 / ε 1 < 1 / ε 0 := one_div_lt_one_div_of_lt (by linarith [hε 0]) h12
  exact div_lt_div_of_pos_left hc h1ε (by linarith)

/-- A concrete instance of §3.2.3.2: `K = 1`, `ε₁ = 2`, `ε₂ = 3`, `c = 1`; the prices
`p₁* = 2`, `p₂* = 3/2` are optimal. -/
theorem claim_3_2_3_2_example :
    IsDiscriminatoryOptimum (fun i q => (1 : ℝ) * q ^ (-(![2, 3] : Fin 2 → ℝ) i))
      (fun q => 1 * q) ![2, 3 / 2] := by
  refine (claim_3_2_3_2_a (K := fun _ => 1) (fun _ => one_pos) (fun i => ?_) one_pos _).2
    (fun i => ?_)
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-type model of second-degree price discrimination

Tirole, §3.3.1, pp. 143-144 (the model used in §3.3.1.1-§3.3.1.5, §3.3.2 and §3.5.1.1).

A consumer of taste `θ` buying `q` units for the total payment `T` gets `U = θV(q) − T`, and `0`
if he does not buy (`V(0) = 0`, `V' > 0`, `V'' < 0`). Facing the marginal price `p` he buys a
quantity `q` maximising `θV(q) − pq` over `q ≥ 0` (`IsTypeDemand`); his net surplus is
`S(p) = θV(D(p)) − pD(p)` (`typeSurplus`, for a demand function `D`). A proportion `lam` of
consumers has taste `θ₁`, the rest `θ₂`; aggregate demand is `lam D₁ + (1 − lam) D₂`
(`twoTypeDemand`) and aggregate welfare `twoTypeWelfare`.

The worked example: `V(q) = (1 − (1 − q)²)/2` (`quadV`), `Dᵢ(p) = 1 − p/θᵢ` (`quadDemand`,
truncated at zero in `quadDemandCut`), `Sᵢ(p) = (θᵢ − p)²/2θᵢ` (`quadSurplus`), harmonic mean
`1/θ = lam/θ₁ + (1 − lam)/θ₂` (`harmonicMean`), `D(p) = 1 − p/θ`.

* `claim_3_3_1_a`, `claim_3_3_1_b`: the income interpretation (`θ = 1/U'(I)`, increasing in `I`).
* `footnote_3_17`: `θV(q)` satisfies the extension's conditions `∂V/∂θ > 0`, `∂²V/∂q∂θ > 0`.
* `claim_3_3_1_c`: the fixed premium affects only the decision whether to buy.
* `claim_3_3_1_d` to `claim_3_3_1_g`, `figure_3_4`: demands, surpluses (`Sᵢ(θᵢ) = 0`, surplus as
  the area under demand), harmonic-mean aggregate demand.
* Revealed-preference lemmas used later: `tt_demand_anti`, `tt_surplus_ge`, `tt_surplus_le`,
  `tt_demand_not_max_of_ne` (an interior demand at `p` is not a demand at `p' ≠ p`).

The model only uses `V(0) = 0` and the maximisation; `V' > 0` holds for the example only on
`[0, 1)` (`quadV_deriv`), which contains every quantity bought at a positive price.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### The general two-type model -/

/-- The net surplus `θV(q) − pq` of a type-`θ` consumer buying `q` at the marginal price `p`
(Tirole, p. 144). -/
def typeNetSurplus (V : ℝ → ℝ) (θ p q : ℝ) : ℝ := θ * V q - p * q

/-- `q` is a demand of type `θ` at the marginal price `p` (Tirole, p. 144): `q ≥ 0` maximises
`θV(q) − pq` over `q ≥ 0`. -/
def IsTypeDemand (V : ℝ → ℝ) (θ p q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ y, 0 ≤ y → typeNetSurplus V θ p y ≤ typeNetSurplus V θ p q

/-- The net surplus `S(p) = θV(D(p)) − pD(p)` for the demand function `D` (Tirole, p. 144). -/
def typeSurplus (V : ℝ → ℝ) (θ : ℝ) (D : ℝ → ℝ) (p : ℝ) : ℝ := typeNetSurplus V θ p (D p)

/-- Aggregate demand `D(p) = lam D₁(p) + (1 − lam) D₂(p)` (Tirole, p. 144). -/
def twoTypeDemand (lam : ℝ) (D₁ D₂ : ℝ → ℝ) (p : ℝ) : ℝ := lam * D₁ p + (1 - lam) * D₂ p

/-- Aggregate welfare when the types buy `q₁`, `q₂` at unit cost `c` (Tirole, p. 146, fn. 19):
`lam(θ₁V(q₁) − cq₁) + (1 − lam)(θ₂V(q₂) − cq₂)`. -/
def twoTypeWelfare (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) : ℝ :=
  lam * (θ₁ * V q₁ - c * q₁) + (1 - lam) * (θ₂ * V q₂ - c * q₂)

/-- A demand leaves a nonnegative surplus when `V(0) = 0`. -/
theorem tt_surplus_nonneg {V : ℝ → ℝ} {θ p q : ℝ} (hV0 : V 0 = 0) (h : IsTypeDemand V θ p q) :
    0 ≤ typeNetSurplus V θ p q := by
  have := h.2 0 le_rfl
  simp only [typeNetSurplus, hV0, mul_zero, sub_zero] at this
  exact this

/-- Revealed preference: the surplus at `p'` is at least that of the old bundle `q`,
`S(p') ≥ θV(q) − pq + (p − p')q`. -/
theorem tt_surplus_ge {V : ℝ → ℝ} {θ p p' q q' : ℝ} (h' : IsTypeDemand V θ p' q') (hq : 0 ≤ q) :
    typeNetSurplus V θ p q + (p - p') * q ≤ typeNetSurplus V θ p' q' := by
  have := h'.2 q hq
  unfold typeNetSurplus at *
  linarith

/-- Revealed preference: `S(p') ≤ S(p) + (p − p')q'` where `q'` is the demand at `p'`. -/
theorem tt_surplus_le {V : ℝ → ℝ} {θ p p' q q' : ℝ} (h : IsTypeDemand V θ p q)
    (h' : IsTypeDemand V θ p' q') :
    typeNetSurplus V θ p' q' ≤ typeNetSurplus V θ p q + (p - p') * q' := by
  have := h.2 q' h'.1
  unfold typeNetSurplus at *
  linarith

/-- Revealed preference: demand is nonincreasing in the marginal price. -/
theorem tt_demand_anti {V : ℝ → ℝ} {θ p p' q q' : ℝ} (h : IsTypeDemand V θ p q)
    (h' : IsTypeDemand V θ p' q') (hpp : p < p') : q' ≤ q := by
  have h1 := h.2 q' h'.1
  have h2 := h'.2 q h.1
  unfold typeNetSurplus at h1 h2
  nlinarith

/-- A positive demand `q` at `p`, with `V` differentiable at `q`, is not a demand at any other
price `p' ≠ p` (first-order condition `θV'(q) = p`). -/
theorem tt_demand_not_max_of_ne {V : ℝ → ℝ} {θ p p' q : ℝ} (hV : DifferentiableAt ℝ V q)
    (hq : 0 < q) (h : IsTypeDemand V θ p q) (hne : p' ≠ p) : ¬ IsTypeDemand V θ p' q := by
  intro h'
  have hfoc : ∀ r, IsTypeDemand V θ r q → θ * deriv V q - r = 0 := by
    intro r hr
    have hmax : IsLocalMax (fun y => θ * V y - r * y) q := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact hr.2 y (le_of_lt hy)
    have hd : HasDerivAt (fun y => θ * V y - r * y) (θ * deriv V q - r * 1) q :=
      (hV.hasDerivAt.const_mul θ).sub ((hasDerivAt_id q).const_mul r)
    have := hmax.hasDerivAt_eq_zero hd
    linarith
  have := hfoc p h
  have := hfoc p' h'
  exact hne (by linarith)

/-! ### Preferences and income (p. 143-144) -/

/-- **Claim** (Tirole, §3.3.1, pp. 143-144), the income interpretation. With the approximate
utility `U(I) − TU'(I) + V(q)` and `U'(I) > 0`, the consumer ranks bundles `(q, T)` exactly as
`θV(q) − T` with `θ = 1/U'(I)` (the first-order approximation itself is verbal). -/
theorem claim_3_3_1_a {V : ℝ → ℝ} {UI u1 : ℝ} (hu : 0 < u1) (q T q' T' : ℝ) :
    UI - T * u1 + V q ≤ UI - T' * u1 + V q' ↔ (1 / u1) * V q - T ≤ (1 / u1) * V q' - T' := by
  have e : ∀ x S, UI - S * u1 + V x = u1 * ((1 / u1) * V x - S) + UI := by
    intro x S; field_simp; ring
  rw [e q T, e q' T', add_le_add_iff_right, mul_le_mul_iff_of_pos_left hu]

/-- **Claim** (Tirole, §3.3.1, p. 144). With decreasing marginal utility of income
(`U'` positive and strictly decreasing), the taste parameter `θ = 1/U'(I)` is strictly
increasing in income: apparent taste differences from income differences. -/
theorem claim_3_3_1_b {U' : ℝ → ℝ} (hpos : ∀ I, 0 < U' I) (hdec : StrictAnti U') :
    StrictMono (fun I => 1 / U' I) := by
  intro I J hIJ
  exact one_div_lt_one_div_of_lt (hpos J) (hdec hIJ)

/-- **Footnote 17** (Tirole, p. 144). The preferences `θV(q) − T` are the special case
`V(q, θ) = θV(q)` of the extension to `V(q, θ) − T`, and they satisfy its conditions: for
`q > 0`, `∂V/∂θ = V(q) > 0`, and the cross partial `∂²V/∂q∂θ = V'(q) > 0` (when `V' > 0`).
That the analysis extends is verbal. -/
theorem footnote_3_17 {V : ℝ → ℝ} {v q θ : ℝ} (hV0 : V 0 = 0) (hmono : StrictMono V)
    (hq : 0 < q) (hv : HasDerivAt V v q) (hvpos : 0 < v) :
    HasDerivAt (fun t => t * V q) (V q) θ ∧ 0 < V q ∧
      HasDerivAt (fun y => θ * V y) (θ * v) q ∧ HasDerivAt (fun t => t * v) v θ ∧ 0 < v := by
  refine ⟨by simpa using (hasDerivAt_id θ).mul_const (V q), ?_, hv.const_mul θ,
    by simpa using (hasDerivAt_id θ).mul_const v, hvpos⟩
  rw [← hV0]; exact hmono hq

/-- **Claim** (Tirole, §3.3.1, p. 144). "The fixed premium affects only the decision whether to
buy". Let `q > 0` be the demand at `p` and `V(0) = 0`. Under the two-part tariff `A + pq`:
(i) if `A ≤ S(p)`, `q` is a best response; (ii) if `A > S(p)`, not buying is; (iii) every
positive best response is a demand at `p`, whatever `A`. -/
theorem claim_3_3_1_c {V : ℝ → ℝ} {θ p q A : ℝ} (hV0 : V 0 = 0) (hq : 0 < q)
    (h : IsTypeDemand V θ p q) :
    (A ≤ typeNetSurplus V θ p q → IsBestResponse (fun y => θ * V y) (twoPartTariff A p) q) ∧
      (typeNetSurplus V θ p q < A →
        IsBestResponse (fun y => θ * V y) (twoPartTariff A p) 0) ∧
      (∀ x, 0 < x → IsBestResponse (fun y => θ * V y) (twoPartTariff A p) x →
        IsTypeDemand V θ p x) := by
  have hS0 := tt_surplus_nonneg hV0 h
  have hpos : ∀ y, 0 < y → θ * V y - twoPartTariff A p y = typeNetSurplus V θ p y - A := by
    intro y hy; simp only [twoPartTariff, hy, ↓reduceIte, typeNetSurplus]; ring
  have hzero : θ * V 0 - twoPartTariff A p 0 = 0 := by
    simp [twoPartTariff, hV0]
  refine ⟨fun hA => ⟨hq.le, fun y hy => ?_⟩, fun hA => ⟨le_rfl, fun y hy => ?_⟩,
    fun x hx hbr => ⟨hx.le, fun y hy => ?_⟩⟩
  · rw [hpos q hq]
    rcases hy.lt_or_eq with hy | hy
    · rw [hpos y hy]; linarith [h.2 y hy.le]
    · rw [← hy, hzero]; linarith
  · rw [hzero]
    rcases hy.lt_or_eq with hy | hy
    · rw [hpos y hy]; linarith [h.2 y hy.le]
    · rw [← hy, hzero]
  · have hxq := hbr.2 q hq.le
    rw [hpos q hq, hpos x hx] at hxq
    rcases hy.lt_or_eq with hy | hy
    · have := hbr.2 y hy.le
      rw [hpos y hy, hpos x hx] at this
      linarith
    · have := h.2 y (le_of_eq hy)
      linarith

/-! ### The quadratic example -/

/-- The example's utility `V(q) = (1 − (1 − q)²)/2` (Tirole, p. 144). -/
noncomputable def quadV (q : ℝ) : ℝ := (1 - (1 - q) ^ 2) / 2

/-- The example's demand `Dᵢ(p) = 1 − p/θᵢ` (Tirole, p. 144). -/
noncomputable def quadDemand (θ p : ℝ) : ℝ := 1 - p / θ

/-- The example's demand truncated at zero, `max(0, 1 − p/θ)`: the demand at every price. -/
noncomputable def quadDemandCut (θ p : ℝ) : ℝ := max 0 (1 - p / θ)

/-- The example's net surplus `Sᵢ(p) = (θᵢ − p)²/2θᵢ` (Tirole, p. 144). -/
noncomputable def quadSurplus (θ p : ℝ) : ℝ := (θ - p) ^ 2 / (2 * θ)

/-- The harmonic mean `θ` of the tastes, `1/θ = lam/θ₁ + (1 − lam)/θ₂` (Tirole, p. 144). -/
noncomputable def harmonicMean (lam θ₁ θ₂ : ℝ) : ℝ := (lam / θ₁ + (1 - lam) / θ₂)⁻¹

theorem quadV_zero : quadV 0 = 0 := by norm_num [quadV]

/-- `V'(q) = 1 − q` ("linear in quantity", p. 144), positive on `q < 1`, and `V'' = −1 < 0`. -/
theorem quadV_deriv (q : ℝ) :
    HasDerivAt quadV (1 - q) q ∧ HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
  refine ⟨?_, by simpa using (hasDerivAt_id q).const_sub 1⟩
  have hfun : quadV = fun x => x - x ^ 2 / 2 := by funext x; unfold quadV; ring
  rw [hfun]
  have h := (hasDerivAt_id' q).sub ((hasDerivAt_pow 2 q).div_const 2)
  convert h using 1
  simp

theorem quadV_differentiable : Differentiable ℝ quadV := fun q => (quadV_deriv q).1.differentiableAt

theorem quadV_pos {q : ℝ} (h0 : 0 < q) (h2 : q < 2) : 0 < quadV q := by
  unfold quadV; nlinarith

/-- The example's net surplus identity: `θV(q) − pq` relative to the optimum. -/
theorem quad_netSurplus_eq {θ : ℝ} (hθ : 0 < θ) (p y : ℝ) :
    typeNetSurplus quadV θ p y = quadSurplus θ p - θ / 2 * (y - quadDemand θ p) ^ 2 := by
  unfold typeNetSurplus quadV quadSurplus quadDemand
  field_simp
  ring

/-- **Claim** (Tirole, §3.3.1, p. 144). In the example the demand of type `θ` at the marginal
price `p ≤ θ` is `D(p) = 1 − p/θ` (from `θV'(q) = θ(1 − q) = p`). -/
theorem claim_3_3_1_d {θ p : ℝ} (hθ : 0 < θ) (hp : p ≤ θ) :
    IsTypeDemand quadV θ p (quadDemand θ p) ∧ θ * (1 - quadDemand θ p) = p := by
  refine ⟨⟨?_, fun y _ => ?_⟩, ?_⟩
  · unfold quadDemand; rw [sub_nonneg, div_le_one hθ]; exact hp
  · rw [quad_netSurplus_eq hθ, quad_netSurplus_eq hθ]
    nlinarith [sq_nonneg (y - quadDemand θ p)]
  · unfold quadDemand; field_simp; ring

/-- At prices `p ≥ θ` the type does not buy. -/
theorem quad_isTypeDemand_zero {θ p : ℝ} (hθ : 0 < θ) (hp : θ ≤ p) : IsTypeDemand quadV θ p 0 := by
  refine ⟨le_rfl, fun y hy => ?_⟩
  unfold typeNetSurplus quadV
  nlinarith [sq_nonneg y]

/-- The truncated demand `max(0, 1 − p/θ)` is a demand at every price. -/
theorem quadDemandCut_isTypeDemand {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    IsTypeDemand quadV θ p (quadDemandCut θ p) := by
  rcases le_or_gt p θ with hp | hp
  · have h1 : quadDemandCut θ p = quadDemand θ p :=
      max_eq_right (claim_3_3_1_d hθ hp).1.1
    rw [h1]; exact (claim_3_3_1_d hθ hp).1
  · have h1 : quadDemandCut θ p = 0 := by
      unfold quadDemandCut; apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ hθ]; linarith
    rw [h1]; exact quad_isTypeDemand_zero hθ hp.le

theorem quadDemandCut_continuous (θ : ℝ) : Continuous (quadDemandCut θ) := by
  unfold quadDemandCut; fun_prop

/-- **Claim** (Tirole, §3.3.1, p. 144). In the example `Sᵢ(p) = θᵢV(Dᵢ(p)) − pDᵢ(p)` equals
`(θᵢ − p)²/2θᵢ`. -/
theorem claim_3_3_1_e {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    typeSurplus quadV θ (quadDemand θ) p = quadSurplus θ p := by
  unfold typeSurplus
  rw [quad_netSurplus_eq hθ]; ring

/-- **Claim** (Tirole, §3.3.1, p. 144). `Sᵢ(θᵢ) = 0` (the rest of the parenthesis is cropped
in the source copy). -/
theorem claim_3_3_1_f (θ : ℝ) : quadSurplus θ θ = 0 := by simp [quadSurplus]

/-- **Figure 3.4** (Tirole, p. 144). The net surplus `Sᵢ(p)` is the area under the demand curve
`Dᵢ` between `p` and the choke price `θᵢ`: `Sᵢ(p) = ∫_p^{θᵢ} Dᵢ` (`consSurplus`, §3.2.2). -/
theorem figure_3_4 {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    consSurplus (quadDemand θ) θ p = quadSurplus θ p := by
  unfold consSurplus
  have hF : ∀ x ∈ Set.uIcc p θ, HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * θ))
      (quadDemand θ x) x := by
    intro x _
    have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const (2 * θ))
    convert h using 1
    unfold quadDemand; field_simp; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · unfold quadSurplus; field_simp; ring
  · apply Continuous.intervalIntegrable
    unfold quadDemand; fun_prop

/-- **Claim** (Tirole, §3.3.1, p. 144). With the harmonic mean `θ`, the aggregate demand is
`D(p) = lam D₁(p) + (1 − lam) D₂(p) = 1 − p/θ`. -/
theorem claim_3_3_1_g (lam θ₁ θ₂ p : ℝ) :
    twoTypeDemand lam (quadDemand θ₁) (quadDemand θ₂) p =
      quadDemand (harmonicMean lam θ₁ θ₂) p := by
  unfold twoTypeDemand quadDemand harmonicMean
  rw [div_inv_eq_mul]; ring

/-- For `0 < lam < 1` and `0 < θ₁ < θ₂`, the harmonic mean lies strictly between `θ₁` and `θ₂`. -/
theorem harmonicMean_mem {lam θ₁ θ₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) : θ₁ < harmonicMean lam θ₁ θ₂ ∧ harmonicMean lam θ₁ θ₂ < θ₂ := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hinv : 1 / θ₂ < 1 / θ₁ := one_div_lt_one_div_of_lt h1 h12
  have hx1 : lam / θ₁ + (1 - lam) / θ₂ < 1 / θ₁ := by
    have : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₁ - (1 - lam) * (1 / θ₁ - 1 / θ₂) := by ring
    rw [this]; nlinarith
  have hx2 : 1 / θ₂ < lam / θ₁ + (1 - lam) / θ₂ := by
    have : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₂ + lam * (1 / θ₁ - 1 / θ₂) := by ring
    rw [this]; nlinarith
  have hpos : 0 < 1 / θ₂ := by positivity
  unfold harmonicMean
  constructor
  · have := inv_strictAnti₀ (hpos.trans hx2) hx1
    simpa using this
  · have := inv_strictAnti₀ hpos hx2
    simpa using this

/-- The harmonic mean is positive for `0 ≤ lam ≤ 1` and positive tastes. -/
theorem harmonicMean_pos {lam θ₁ θ₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) : 0 < harmonicMean lam θ₁ θ₂ := by
  unfold harmonicMean
  rcases hl0.lt_or_eq with hl | hl
  · have : 0 < lam / θ₁ + (1 - lam) / θ₂ := by
      have := div_pos hl h1
      have : 0 ≤ (1 - lam) / θ₂ := div_nonneg (by linarith) h2.le
      linarith
    positivity
  · subst hl; simp only [zero_div, sub_zero, one_div, zero_add, inv_inv]; positivity

/-- Bounds on the harmonic mean for `0 ≤ lam ≤ 1` and `0 < θ₁ < θ₂`: `θ₁ ≤ θ ≤ θ₂`, with
`θ < θ₂` when `lam > 0` and `θ₁ < θ` when `lam < 1`. -/
theorem harmonicMean_bounds {lam θ₁ θ₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) :
    (θ₁ ≤ harmonicMean lam θ₁ θ₂ ∧ harmonicMean lam θ₁ θ₂ ≤ θ₂) ∧
      (0 < lam → harmonicMean lam θ₁ θ₂ < θ₂) ∧ (lam < 1 → θ₁ < harmonicMean lam θ₁ θ₂) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hinv : 1 / θ₂ < 1 / θ₁ := one_div_lt_one_div_of_lt h1 h12
  have e1 : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₁ - (1 - lam) * (1 / θ₁ - 1 / θ₂) := by ring
  have e2 : lam / θ₁ + (1 - lam) / θ₂ = 1 / θ₂ + lam * (1 / θ₁ - 1 / θ₂) := by ring
  have hpos : 0 < 1 / θ₂ := by positivity
  have hx1 : lam / θ₁ + (1 - lam) / θ₂ ≤ 1 / θ₁ := by rw [e1]; nlinarith
  have hx2 : 1 / θ₂ ≤ lam / θ₁ + (1 - lam) / θ₂ := by rw [e2]; nlinarith
  have hxpos : 0 < lam / θ₁ + (1 - lam) / θ₂ := lt_of_lt_of_le hpos hx2
  unfold harmonicMean
  refine ⟨⟨?_, ?_⟩, fun hl => ?_, fun hl => ?_⟩
  · simpa using inv_anti₀ hxpos hx1
  · simpa using inv_anti₀ hpos hx2
  · have hx : 1 / θ₂ < lam / θ₁ + (1 - lam) / θ₂ := by rw [e2]; nlinarith
    simpa using inv_strictAnti₀ hpos hx
  · have hx : lam / θ₁ + (1 - lam) / θ₂ < 1 / θ₁ := by rw [e1]; nlinarith
    simpa using inv_strictAnti₀ hxpos hx

/-- The harmonic mean in closed form, `θ = θ₁θ₂/(lam θ₂ + (1 − lam)θ₁)`. -/
theorem harmonicMean_eq {lam θ₁ θ₂ : ℝ} (h1 : θ₁ ≠ 0) (h2 : θ₂ ≠ 0) :
    harmonicMean lam θ₁ θ₂ = θ₁ * θ₂ / (lam * θ₂ + (1 - lam) * θ₁) := by
  unfold harmonicMean
  rw [div_add_div _ _ h1 h2, inv_div]
  ring_nf

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two-part tariffs with two types of consumers

Tirole, §3.3.1.1-§3.3.1.4, pp. 145-146, with Exercises 3.3 and 3.4 and their Answers and Hints
(pp. 163-164). The model is `TIOPriceDiscrimination.TwoTypeModel`; prices and profits:

* `linearProfit`: `(p − c)D(p)`; `twoPartProfit`: `S₁(p) + (p − c)D(p)` (the fee `A = S₁(p)`);
  `perfectDiscProfit`: `lam S₁(c) + (1 − lam)S₂(c)`.
* Example: `quadLinearProfit` (truncated demands), `linearPrice` `p₂ = (c + θ)/2`,
  `linearMonopolyProfit` `Π₂`, `highOnlyProfit` `Π₂'`, `twoPartPrice` `p₃ = c/(2 − θ/θ₁)`,
  `serveBothThreshold` `lam*`.

Proved:
* §3.3.1.1: `claim_3_3_1_1_a` to `claim_3_3_1_1_f`, `footnote_3_18` (premiums `Sᵢ(c)`, `Π₁`,
  welfare optimality, the high type mimics the low type and not conversely).
* §3.3.1.2: `claim_3_3_1_2_a` to `claim_3_3_1_2_c`; `exercise_3_3_i` to `exercise_3_3_iv`
  (the optimal linear price serves both classes iff `lam > lam*`, an explicit threshold).
* §3.3.1.3: `claim_3_3_1_3_a` to `claim_3_3_1_3_d` (`p₃` maximises `S₁(p) + (p − c)D(p)`).
* §3.3.1.4: `claim_3_3_1_4_a` to `claim_3_3_1_4_g`, `footnote_3_19` (`Π₁ ≥ Π₃ ≥ Π₂`,
  `c < p₃ < p₂`, the envelope `δA = −D₁δp`, the first-order arguments at `pᵐ` and at `c`,
  welfare higher under the two-part tariff); example cases `tpt_quadSurplus_deriv`,
  `tpt_example_deriv_at_monopoly`, `tpt_example_deriv_at_cost`.
* Exercise 3.4 in the general two-type model (`exercise_3_4`) and in the example
  (`exercise_3_4_example`, `exercise_3_4_example_high`); the Answers' "type `θ₁` sticks to `T`"
  needs `p̃` close to `p` (`exercise_3_4_answer_counterexample`).

Departures (docs/corrections.md): the Answers' "`Π₂ − Π₂'` grows with `lam`" and "`< 0` at
`lam = 0`" are false (`exercise_3_3_lambda_zero`, `exercise_3_3_not_monotone`); `c > 0` is
needed for `c < p₃`; the comparisons assume the linear monopoly price serves both classes.
-/

namespace TIO.PriceDiscrimination

/-! ### Profits -/

/-- Linear-pricing profit `(p − c)D(p)` (Tirole, p. 145). -/
def linearProfit (lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c p : ℝ) : ℝ := (p - c) * twoTypeDemand lam D₁ D₂ p

/-- Two-part-tariff profit with the fee `A = S₁(p)`: `S₁(p) + (p − c)D(p)` (Tirole, p. 145). -/
def twoPartProfit (V : ℝ → ℝ) (θ₁ lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c p : ℝ) : ℝ :=
  typeSurplus V θ₁ D₁ p + (p - c) * twoTypeDemand lam D₁ D₂ p

/-- Perfect-discrimination profit `lam S₁(c) + (1 − lam) S₂(c)` (Tirole, p. 145). -/
def perfectDiscProfit (V : ℝ → ℝ) (θ₁ θ₂ lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c : ℝ) : ℝ :=
  lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c

/-- The example's linear-pricing profit with the demands truncated at zero. -/
noncomputable def quadLinearProfit (lam θ₁ θ₂ c p : ℝ) : ℝ :=
  linearProfit lam (quadDemandCut θ₁) (quadDemandCut θ₂) c p

/-- The monopoly price `p₂ = (c + θ)/2` (Tirole, p. 145). -/
noncomputable def linearPrice (lam θ₁ θ₂ c : ℝ) : ℝ := (c + harmonicMean lam θ₁ θ₂) / 2

/-- The monopoly profit `Π₂ = (θ − c)²/4θ` (Tirole, p. 145). -/
noncomputable def linearMonopolyProfit (lam θ₁ θ₂ c : ℝ) : ℝ :=
  (harmonicMean lam θ₁ θ₂ - c) ^ 2 / (4 * harmonicMean lam θ₁ θ₂)

/-- The profit `Π₂' = (1 − lam)(θ₂ − c)²/4θ₂` from serving only type `θ₂` (Tirole, p. 163). -/
noncomputable def highOnlyProfit (lam θ₂ c : ℝ) : ℝ := (1 - lam) * (θ₂ - c) ^ 2 / (4 * θ₂)

/-- The two-part tariff's marginal price `p₃ = c/(2 − θ/θ₁)` (Tirole, p. 145). -/
noncomputable def twoPartPrice (lam θ₁ θ₂ c : ℝ) : ℝ := c / (2 - harmonicMean lam θ₁ θ₂ / θ₁)

/-- The threshold `lam*` above which linear pricing serves both classes (Exercise 3.3). -/
noncomputable def serveBothThreshold (θ₁ θ₂ c : ℝ) : ℝ :=
  θ₁ * ((θ₂ - θ₁) ^ 2 - (θ₁ - c) ^ 2) / ((θ₂ - θ₁) * (θ₁ * (θ₂ - θ₁) + (θ₁ - c) ^ 2))

/-! ### §3.3.1.1 Perfect discrimination -/

/-- **Claim** (Tirole, §3.3.1.1, p. 145). Under perfect discrimination type `θ` faces the
two-part tariff with marginal price `c` and fee `A = S(c) = (θ − c)²/2θ`: he buys `D(c)` and is
left with zero net utility. -/
theorem claim_3_3_1_1_a {θ c : ℝ} (hθ : 0 < θ) (hc : c < θ) :
    IsBestResponse (fun y => θ * quadV y) (twoPartTariff (quadSurplus θ c) c) (quadDemand θ c) ∧
      θ * quadV (quadDemand θ c) - twoPartTariff (quadSurplus θ c) c (quadDemand θ c) = 0 ∧
      quadSurplus θ c = (θ - c) ^ 2 / (2 * θ) := by
  have hd := claim_3_3_1_d hθ hc.le
  have hq : 0 < quadDemand θ c := by
    unfold quadDemand; rw [sub_pos, div_lt_one hθ]; exact hc
  have hS : typeNetSurplus quadV θ c (quadDemand θ c) = quadSurplus θ c := claim_3_3_1_e hθ c
  refine ⟨(claim_3_3_1_c quadV_zero hq hd.1).1 hS.ge, ?_, rfl⟩
  simp only [twoPartTariff, hq, ↓reduceIte]
  rw [← hS, typeNetSurplus]; ring

/-- **Claim** (Tirole, §3.3.1.1, p. 145). "The fixed premium is naturally higher for the
high-demand consumer": `S₁(c) < S₂(c)` (for `0 ≤ c < θ₁ < θ₂`). -/
theorem claim_3_3_1_1_b {θ₁ θ₂ c : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂) :
    quadSurplus θ₁ c < quadSurplus θ₂ c := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  unfold quadSurplus
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < θ₁ * θ₂ - c ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 h12) this]

/-- **Claim** (Tirole, §3.3.1.1, p. 145). The perfect-discrimination profit: the monopolist
earns the fee on each type, `Π₁ = lam(θ₁ − c)²/2θ₁ + (1 − lam)(θ₂ − c)²/2θ₂`. -/
theorem claim_3_3_1_1_c {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (h2 : 0 < θ₂) (hc1 : c < θ₁)
    (hc2 : c < θ₂) :
    lam * (twoPartTariff (quadSurplus θ₁ c) c (quadDemand θ₁ c) - c * quadDemand θ₁ c) +
        (1 - lam) * (twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) -
          c * quadDemand θ₂ c) =
      perfectDiscProfit quadV θ₁ θ₂ lam (quadDemand θ₁) (quadDemand θ₂) c ∧
      perfectDiscProfit quadV θ₁ θ₂ lam (quadDemand θ₁) (quadDemand θ₂) c =
        lam * (θ₁ - c) ^ 2 / (2 * θ₁) + (1 - lam) * (θ₂ - c) ^ 2 / (2 * θ₂) := by
  have hq : ∀ θ, 0 < θ → c < θ → 0 < quadDemand θ c := by
    intro θ hθ hc; unfold quadDemand; rw [sub_pos, div_lt_one hθ]; exact hc
  unfold perfectDiscProfit
  rw [claim_3_3_1_e h1, claim_3_3_1_e h2]
  simp only [twoPartTariff, hq θ₁ h1 hc1, hq θ₂ h2 hc2, ↓reduceIte]
  constructor
  · ring
  · unfold quadSurplus; ring

/-- **Claim** (Tirole, §3.3.1.1, p. 145; cf. §3.1). Perfect discrimination is welfare optimal:
the allocation `(D₁(c), D₂(c))` maximises aggregate welfare over all quantities, and that
maximal welfare is the perfect-discrimination profit (general two-type model). -/
theorem claim_3_3_1_1_d {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} {D₁ D₂ : ℝ → ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hD₁ : IsTypeDemand V θ₁ c (D₁ c)) (hD₂ : IsTypeDemand V θ₂ c (D₂ c)) :
    (∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ →
      twoTypeWelfare V θ₁ θ₂ lam c y₁ y₂ ≤ twoTypeWelfare V θ₁ θ₂ lam c (D₁ c) (D₂ c)) ∧
      twoTypeWelfare V θ₁ θ₂ lam c (D₁ c) (D₂ c) = perfectDiscProfit V θ₁ θ₂ lam D₁ D₂ c := by
  refine ⟨fun y₁ y₂ hy₁ hy₂ => ?_, rfl⟩
  have a := mul_le_mul_of_nonneg_left (hD₁.2 y₁ hy₁) hl0
  have b := mul_le_mul_of_nonneg_left (hD₂.2 y₂ hy₂) (sub_nonneg.2 hl1)
  unfold twoTypeWelfare
  unfold typeNetSurplus at a b
  linarith

/-- **Footnote 18** (Tirole, p. 145). A type-`θ₂` consumer who takes the type-`θ₁` bundle
(`q₁ > 0` units for `A₁ + cq₁`, `A₁ = θ₁V(q₁) − cq₁`) gets `(θ₂ − θ₁)V(q₁)`, which is
positive when `θ₂ > θ₁` and `V(q₁) > 0` (general model). -/
theorem footnote_3_18 {V : ℝ → ℝ} {θ₁ θ₂ c q₁ : ℝ} (hq : 0 < q₁) :
    θ₂ * V q₁ - twoPartTariff (typeNetSurplus V θ₁ c q₁) c q₁ = (θ₂ - θ₁) * V q₁ ∧
      (θ₁ < θ₂ → 0 < V q₁ → 0 < (θ₂ - θ₁) * V q₁) := by
  refine ⟨?_, fun h hV => mul_pos (sub_pos.2 h) hV⟩
  simp only [twoPartTariff, hq, ↓reduceIte, typeNetSurplus]; ring

/-- **Claim** (Tirole, §3.3.1.1, p. 145). If types were not observed, the perfect-discrimination
allocation could not be implemented: the high-demand consumer, whose surplus is fully
extracted, strictly prefers the low-demand bundle (`0 ≤ c < θ₁ < θ₂`). -/
theorem claim_3_3_1_1_e {θ₁ θ₂ c : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂) :
    θ₂ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) <
      θ₂ * quadV (quadDemand θ₁ c) - twoPartTariff (quadSurplus θ₁ c) c (quadDemand θ₁ c) := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hq : 0 < quadDemand θ₁ c := by
    unfold quadDemand; rw [sub_pos, div_lt_one h1]; exact hc1
  have hq1 : quadDemand θ₁ c ≤ 1 := by
    unfold quadDemand; have : 0 ≤ c / θ₁ := div_nonneg hc h1.le; linarith
  rw [(claim_3_3_1_1_a h2 (hc1.trans h12)).2.1, ← claim_3_3_1_e h1 c]
  unfold typeSurplus
  rw [(footnote_3_18 hq).1]
  exact (footnote_3_18 (c := c) hq).2 h12 (quadV_pos hq (by linarith))

/-- **Claim** (Tirole, §3.3.1.1, p. 145). "The low-demand consumers would not": taking the
high-demand bundle gives a type-`θ₁` consumer `−(θ₂ − θ₁)V(D₂(c)) < 0`. -/
theorem claim_3_3_1_1_f {θ₁ θ₂ c : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂) :
    θ₁ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) =
        -((θ₂ - θ₁) * quadV (quadDemand θ₂ c)) ∧
      θ₁ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) <
        0 := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hq : 0 < quadDemand θ₂ c := by
    unfold quadDemand; rw [sub_pos, div_lt_one h2]; linarith
  have hq1 : quadDemand θ₂ c ≤ 1 := by
    unfold quadDemand; have : 0 ≤ c / θ₂ := div_nonneg hc h2.le; linarith
  have e : θ₁ * quadV (quadDemand θ₂ c) - twoPartTariff (quadSurplus θ₂ c) c (quadDemand θ₂ c) =
      -((θ₂ - θ₁) * quadV (quadDemand θ₂ c)) := by
    rw [← claim_3_3_1_e h2 c]
    simp only [twoPartTariff, hq, ↓reduceIte, typeSurplus, typeNetSurplus]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have := mul_pos (sub_pos.2 h12) (quadV_pos hq (by linarith))
  linarith

/-! ### §3.3.1.2 Monopoly price -/

/-- The linear profit with demand `1 − p/θ` in completed-square form. -/
theorem tpt_linear_eq {θ : ℝ} (hθ : 0 < θ) (c p : ℝ) :
    (p - c) * quadDemand θ p = (θ - c) ^ 2 / (4 * θ) - (p - (c + θ) / 2) ^ 2 / θ := by
  unfold quadDemand; field_simp; ring

/-- **Claim** (Tirole, §3.3.1.2, p. 145). With aggregate demand `D(p) = 1 − p/θ`
(`claim_3_3_1_g`), the monopoly price `p₂ = (c + θ)/2` maximises `(p − c)D(p)` over all `p`,
and the monopoly profit is `Π₂ = (θ − c)²/4θ`. -/
theorem claim_3_3_1_2_a {lam θ₁ θ₂ c : ℝ} (hθ : 0 < harmonicMean lam θ₁ θ₂) :
    (∀ p, linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c p ≤
      linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c)) ∧
      linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c) =
        linearMonopolyProfit lam θ₁ θ₂ c := by
  have e : ∀ p, linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c p =
      linearMonopolyProfit lam θ₁ θ₂ c - (p - linearPrice lam θ₁ θ₂ c) ^ 2 /
        harmonicMean lam θ₁ θ₂ := by
    intro p; unfold linearProfit; rw [claim_3_3_1_g, tpt_linear_eq hθ]; rfl
  refine ⟨fun p => ?_, ?_⟩
  · rw [e, e]
    have : 0 ≤ (p - linearPrice lam θ₁ θ₂ c) ^ 2 / harmonicMean lam θ₁ θ₂ := by positivity
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    linarith
  · rw [e]; simp

/-- **Claim** (Tirole, §3.3.1.2, p. 145; Answers p. 163). Serving only type `θ₂` at the price
`(c + θ₂)/2` is optimal among such strategies and yields `Π₂' = (1 − lam)(θ₂ − c)²/4θ₂`. -/
theorem claim_3_3_1_2_b {lam θ₂ c : ℝ} (hl1 : lam ≤ 1) (h2 : 0 < θ₂) :
    (∀ p, (1 - lam) * ((p - c) * quadDemand θ₂ p) ≤ highOnlyProfit lam θ₂ c) ∧
      (1 - lam) * (((c + θ₂) / 2 - c) * quadDemand θ₂ ((c + θ₂) / 2)) =
        highOnlyProfit lam θ₂ c := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [tpt_linear_eq h2]
    have : 0 ≤ (p - (c + θ₂) / 2) ^ 2 / θ₂ := by positivity
    have h := mul_le_mul_of_nonneg_left (show (θ₂ - c) ^ 2 / (4 * θ₂) -
      (p - (c + θ₂) / 2) ^ 2 / θ₂ ≤ (θ₂ - c) ^ 2 / (4 * θ₂) by linarith) (sub_nonneg.2 hl1)
    unfold highOnlyProfit
    calc _ ≤ (1 - lam) * ((θ₂ - c) ^ 2 / (4 * θ₂)) := h
      _ = _ := by ring
  · rw [tpt_linear_eq h2]; unfold highOnlyProfit; simp; ring

/-- The true linear profit when both types buy (`p ≤ θ₁ < θ₂`). -/
theorem tpt_lp_low {lam θ₁ θ₂ c p : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hp : p ≤ θ₁) :
    quadLinearProfit lam θ₁ θ₂ c p = (p - c) * quadDemand (harmonicMean lam θ₁ θ₂) p := by
  have h2 : 0 < θ₂ := h1.trans h12
  have e1 : quadDemandCut θ₁ p = quadDemand θ₁ p := max_eq_right (claim_3_3_1_d h1 hp).1.1
  have e2 : quadDemandCut θ₂ p = quadDemand θ₂ p :=
    max_eq_right (claim_3_3_1_d h2 (hp.trans h12.le)).1.1
  unfold quadLinearProfit linearProfit
  rw [← claim_3_3_1_g]
  unfold twoTypeDemand
  rw [e1, e2]

/-- The true linear profit when only type `θ₂` buys (`θ₁ ≤ p ≤ θ₂`). -/
theorem tpt_lp_mid {lam θ₁ θ₂ c p : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hp1 : θ₁ ≤ p)
    (hp2 : p ≤ θ₂) :
    quadLinearProfit lam θ₁ θ₂ c p = (1 - lam) * ((p - c) * quadDemand θ₂ p) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have e1 : quadDemandCut θ₁ p = 0 := by
    unfold quadDemandCut; apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ h1]; linarith
  have e2 : quadDemandCut θ₂ p = quadDemand θ₂ p := max_eq_right (claim_3_3_1_d h2 hp2).1.1
  unfold quadLinearProfit linearProfit twoTypeDemand
  rw [e1, e2]; ring

/-- The true linear profit is zero when nobody buys (`p ≥ θ₂`). -/
theorem tpt_lp_high {lam θ₁ θ₂ c p : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hp : θ₂ ≤ p) :
    quadLinearProfit lam θ₁ θ₂ c p = 0 := by
  have h2 : 0 < θ₂ := h1.trans h12
  have e : ∀ θ, 0 < θ → θ ≤ p → quadDemandCut θ p = 0 := by
    intro θ hθ hθp
    unfold quadDemandCut; apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ hθ]; linarith
  unfold quadLinearProfit linearProfit twoTypeDemand
  rw [e θ₁ h1 (h12.le.trans hp), e θ₂ h2 hp]; ring

/-- Above `θ₁` (and `c`), the both-served formula is below the high-only profit function. -/
theorem tpt_low_le_mid {lam θ₁ θ₂ c p : ℝ} (hl0 : 0 ≤ lam) (h1 : 0 < θ₁) (hp1 : θ₁ ≤ p)
    (hcp : c ≤ p) :
    (p - c) * quadDemand (harmonicMean lam θ₁ θ₂) p ≤ (1 - lam) * ((p - c) * quadDemand θ₂ p) := by
  rw [← claim_3_3_1_g]
  unfold twoTypeDemand
  have : quadDemand θ₁ p ≤ 0 := by
    unfold quadDemand; rw [sub_nonpos, le_div_iff₀ h1]; linarith
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 hcp) hl0) this
  nlinarith

/-- The true linear profit never exceeds `max(Π₂, Π₂')`. -/
theorem tpt_lp_le_max {lam θ₁ θ₂ c : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (p : ℝ) :
    quadLinearProfit lam θ₁ θ₂ c p ≤
      max (linearMonopolyProfit lam θ₁ θ₂ c) (highOnlyProfit lam θ₂ c) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hθ := harmonicMean_pos hl0 hl1 h1 h2
  rcases le_or_gt p θ₁ with hp | hp
  · rw [tpt_lp_low h1 h12 hp]
    have := (claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ).1 p
    rw [(claim_3_3_1_2_a hθ).2] at this
    unfold linearProfit at this
    rw [claim_3_3_1_g] at this
    exact this.trans (le_max_left _ _)
  rcases le_or_gt p θ₂ with hp2 | hp2
  · rw [tpt_lp_mid h1 h12 hp.le hp2]
    exact ((claim_3_3_1_2_b hl1 h2).1 p).trans (le_max_right _ _)
  · rw [tpt_lp_high h1 h12 hp2.le]
    have : 0 ≤ highOnlyProfit lam θ₂ c := by
      unfold highOnlyProfit; have := sub_nonneg.2 hl1; positivity
    exact this.trans (le_max_right _ _)

/-- The profit gap `Π₂ − Π₂'` in factored form. -/
theorem tpt_gap_eq {lam θ₁ θ₂ c : ℝ} (hl0 : 0 ≤ lam) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) :
    linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
      lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) *
        (lam - serveBothThreshold θ₁ θ₂ c) / (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hd : 0 < lam * θ₂ + (1 - lam) * θ₁ := by nlinarith
  have hd' : 0 < θ₁ + lam * (θ₂ - θ₁) := by nlinarith
  have hΔ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have hk : 0 < θ₁ * (θ₂ - θ₁) + (θ₁ - c) ^ 2 := by positivity
  unfold linearMonopolyProfit highOnlyProfit serveBothThreshold
  rw [harmonicMean_eq h1.ne' h2.ne',
    show lam * θ₂ + (1 - lam) * θ₁ = θ₁ + lam * (θ₂ - θ₁) by ring]
  field_simp [hd'.ne']
  ring

/-- **Exercise 3.3** (i) (Tirole, p. 145; Answers p. 163). The gap between serving both classes
and serving only type `θ₂` is `Π₂ − Π₂' = lam[(θ₁ − c)² − (θ₂ − θ₁)(θ − θ₁)]/4θ₁`, which has
the sign of `lam − lam*` for `lam > 0`. -/
theorem exercise_3_3_i {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) :
    linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
        lam * ((θ₁ - c) ^ 2 - (θ₂ - θ₁) * (harmonicMean lam θ₁ θ₂ - θ₁)) / (4 * θ₁) ∧
      (highOnlyProfit lam θ₂ c < linearMonopolyProfit lam θ₁ θ₂ c ↔
        serveBothThreshold θ₁ θ₂ c < lam) ∧
      (linearMonopolyProfit lam θ₁ θ₂ c < highOnlyProfit lam θ₂ c ↔
        lam < serveBothThreshold θ₁ θ₂ c) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hd' : 0 < θ₁ + lam * (θ₂ - θ₁) := by nlinarith
  have hΔ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have hk : 0 < (θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁) := by positivity
  have hpos : 0 < lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) /
      (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) := by positivity
  have hg := tpt_gap_eq hl0.le h1 h12 hc1
  have hg' : linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
      lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) /
        (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) * (lam - serveBothThreshold θ₁ θ₂ c) := by
    rw [hg]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hd : 0 < lam * θ₂ + (1 - lam) * θ₁ := by nlinarith
    unfold linearMonopolyProfit highOnlyProfit
    rw [harmonicMean_eq h1.ne' h2.ne',
      show lam * θ₂ + (1 - lam) * θ₁ = θ₁ + lam * (θ₂ - θ₁) by ring]
    field_simp [hd'.ne']
    ring
  · rw [← sub_pos, hg']
    constructor
    · intro h; by_contra hn; rw [not_lt] at hn
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.2 hn); linarith
    · intro h; exact mul_pos hpos (sub_pos.2 h)
  · rw [← sub_neg, show linearMonopolyProfit lam θ₁ θ₂ c - highOnlyProfit lam θ₂ c =
      lam * (θ₂ - θ₁) * ((θ₁ - c) ^ 2 + θ₁ * (θ₂ - θ₁)) /
        (4 * θ₁ * (θ₁ + lam * (θ₂ - θ₁))) * (lam - serveBothThreshold θ₁ θ₂ c) from hg']
    constructor
    · intro h; by_contra hn; rw [not_lt] at hn
      have := mul_nonneg hpos.le (sub_nonneg.2 hn); linarith
    · intro h; exact mul_neg_of_pos_of_neg hpos (sub_neg.2 h)

/-- **Exercise 3.3** (iv) (Tirole, p. 163). The threshold satisfies `lam* < 1` ("large enough"
values of `lam` exist), and `lam* > 0` iff `(c + θ₂)/2 > θ₁` (the Answers' alternative: if
`θ₁ > (c + θ₂)/2`, linear pricing serves both classes for every `lam > 0`). -/
theorem exercise_3_3_iv {θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hc1 : c < θ₁) :
    serveBothThreshold θ₁ θ₂ c < 1 ∧
      (0 < serveBothThreshold θ₁ θ₂ c ↔ θ₁ < (c + θ₂) / 2) := by
  have hΔ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have he : 0 < (θ₁ - c) ^ 2 := by have := sub_pos.2 hc1; positivity
  have hden : 0 < (θ₂ - θ₁) * (θ₁ * (θ₂ - θ₁) + (θ₁ - c) ^ 2) := by positivity
  unfold serveBothThreshold
  refine ⟨?_, ?_⟩
  · rw [div_lt_one hden]; nlinarith
  · rw [div_pos_iff_of_pos_right hden]
    constructor
    · intro h
      have hX : 0 < (θ₂ - θ₁) ^ 2 - (θ₁ - c) ^ 2 := pos_of_mul_pos_right h h1.le
      by_contra hn; rw [not_lt] at hn
      have hc' : 0 < θ₁ - c := sub_pos.2 hc1
      nlinarith
    · intro h
      have : θ₁ - c < θ₂ - θ₁ := by linarith
      have : (θ₁ - c) ^ 2 < (θ₂ - θ₁) ^ 2 := by nlinarith [sub_pos.2 hc1]
      have : 0 < (θ₂ - θ₁) ^ 2 - (θ₁ - c) ^ 2 := by linarith
      positivity

/-- **Exercise 3.3** (ii) (Tirole, p. 145; Answers p. 163). For `lam* < lam ≤ 1` linear pricing
serves both classes: `p₂ < θ₁`, `p₂` is an optimal linear price (truncated demands, all real
prices) with profit `Π₂`, and every optimal linear price `p` has `p < θ₁` (type `θ₁` buys). -/
theorem exercise_3_3_ii {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) (hlam : serveBothThreshold θ₁ θ₂ c < lam) :
    linearPrice lam θ₁ θ₂ c < θ₁ ∧
      quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c) =
        linearMonopolyProfit lam θ₁ θ₂ c ∧
      (∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤
        quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c)) ∧
      (∀ p, (∀ p', quadLinearProfit lam θ₁ θ₂ c p' ≤ quadLinearProfit lam θ₁ θ₂ c p) →
        p < θ₁ ∧ 0 < quadDemandCut θ₁ p) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hb := harmonicMean_bounds hl0.le hl1 h1 h12
  have hθ := harmonicMean_pos hl0.le hl1 h1 h2
  have hgap := ((exercise_3_3_i hl0 h1 h12 hc1).2.1).2 hlam
  have hA := claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ
  have hv : (linearPrice lam θ₁ θ₂ c - c) *
      quadDemand (harmonicMean lam θ₁ θ₂) (linearPrice lam θ₁ θ₂ c) =
        linearMonopolyProfit lam θ₁ θ₂ c := by
    have := hA.2; unfold linearProfit at this; rwa [claim_3_3_1_g] at this
  have hp2 : linearPrice lam θ₁ θ₂ c < θ₁ := by
    by_contra hn; rw [not_lt] at hn
    have hcp : c ≤ linearPrice lam θ₁ θ₂ c := by unfold linearPrice; linarith [hb.1.1]
    have := tpt_low_le_mid (θ₂ := θ₂) hl0.le h1 hn hcp
    have := (claim_3_3_1_2_b (c := c) hl1 h2).1 (linearPrice lam θ₁ θ₂ c)
    linarith
  have hval : quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c) =
      linearMonopolyProfit lam θ₁ θ₂ c := by
    rw [tpt_lp_low h1 h12 hp2.le, hv]
  have hmax : ∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤ linearMonopolyProfit lam θ₁ θ₂ c :=
    fun p => (tpt_lp_le_max hl0.le hl1 h1 h12 p).trans (max_le le_rfl hgap.le)
  refine ⟨hp2, hval, fun p => by rw [hval]; exact hmax p, fun p hp => ?_⟩
  have hge := hp (linearPrice lam θ₁ θ₂ c); rw [hval] at hge
  have hpθ : p < θ₁ := by
    by_contra hn; rw [not_lt] at hn
    have : quadLinearProfit lam θ₁ θ₂ c p ≤ highOnlyProfit lam θ₂ c := by
      rcases le_or_gt p θ₂ with hp2' | hp2'
      · rw [tpt_lp_mid h1 h12 hn hp2']; exact (claim_3_3_1_2_b hl1 h2).1 p
      · rw [tpt_lp_high h1 h12 hp2'.le]; unfold highOnlyProfit
        have := sub_nonneg.2 hl1; positivity
    linarith
  refine ⟨hpθ, ?_⟩
  unfold quadDemandCut
  exact lt_max_of_lt_right (by rw [sub_pos, div_lt_one h1]; exact hpθ)

/-- **Exercise 3.3** (iii) (Tirole, p. 145; Answers p. 163). For `0 < lam < lam*` linear pricing
serves only type `θ₂`: `θ₁ < (c + θ₂)/2`, the price `(c + θ₂)/2` is optimal with profit `Π₂'`,
and at every optimal linear price type `θ₁` does not buy. -/
theorem exercise_3_3_iii {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) (hlam : lam < serveBothThreshold θ₁ θ₂ c) :
    θ₁ < (c + θ₂) / 2 ∧
      quadLinearProfit lam θ₁ θ₂ c ((c + θ₂) / 2) = highOnlyProfit lam θ₂ c ∧
      (∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤ quadLinearProfit lam θ₁ θ₂ c ((c + θ₂) / 2)) ∧
      (∀ p, (∀ p', quadLinearProfit lam θ₁ θ₂ c p' ≤ quadLinearProfit lam θ₁ θ₂ c p) →
        θ₁ ≤ p ∧ quadDemandCut θ₁ p = 0) := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hθ := harmonicMean_pos hl0.le hl1 h1 h2
  have hgap := ((exercise_3_3_i hl0 h1 h12 hc1).2.2).2 hlam
  have hm : θ₁ < (c + θ₂) / 2 := (exercise_3_3_iv h1 h12 hc1).2.1 (hl0.trans hlam)
  have hm2 : (c + θ₂) / 2 ≤ θ₂ := by linarith
  have hval : quadLinearProfit lam θ₁ θ₂ c ((c + θ₂) / 2) = highOnlyProfit lam θ₂ c := by
    rw [tpt_lp_mid h1 h12 hm.le hm2]; exact (claim_3_3_1_2_b hl1 h2).2
  have hmax : ∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤ highOnlyProfit lam θ₂ c := fun p =>
    (tpt_lp_le_max hl0.le hl1 h1 h12 p).trans (max_le hgap.le le_rfl)
  refine ⟨hm, hval, fun p => by rw [hval]; exact hmax p, fun p hp => ?_⟩
  have hge := hp ((c + θ₂) / 2); rw [hval] at hge
  have hpθ : θ₁ ≤ p := by
    by_contra hn; rw [not_le] at hn
    have h := claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ
    have := h.1 p; rw [h.2] at this; unfold linearProfit at this; rw [claim_3_3_1_g] at this
    rw [tpt_lp_low h1 h12 hn.le] at hge
    linarith
  refine ⟨hpθ, ?_⟩
  unfold quadDemandCut; apply max_eq_left; rw [sub_nonpos, le_div_iff₀ h1]; linarith

/-- **Claim** (Tirole, §3.3.1.2, p. 145), the caveat's first assumption. If
`(c + θ₂)/2 ≤ θ₁`, then for every `lam ∈ (0, 1]` the monopoly price `p₂` serves both classes and
is an optimal linear price (truncated demands). -/
theorem claim_3_3_1_2_c {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc1 : c < θ₁) (hcav : (c + θ₂) / 2 ≤ θ₁) :
    linearPrice lam θ₁ θ₂ c < θ₁ ∧
      ∀ p, quadLinearProfit lam θ₁ θ₂ c p ≤
        quadLinearProfit lam θ₁ θ₂ c (linearPrice lam θ₁ θ₂ c) := by
  have hlam : serveBothThreshold θ₁ θ₂ c < lam := by
    have : ¬ 0 < serveBothThreshold θ₁ θ₂ c := fun h =>
      absurd ((exercise_3_3_iv h1 h12 hc1).2.1 h) (not_lt.2 hcav)
    linarith [not_lt.1 this]
  have h := exercise_3_3_ii hl0 hl1 h1 h12 hc1 hlam
  exact ⟨h.1, h.2.2.1⟩

/-- **Exercise 3.3**, correction (Tirole, Answers p. 163). At `lam = 0`, `Π₂ − Π₂' = 0`, not
`< 0` as printed: with `θ = θ₂` both formulas give `(θ₂ − c)²/4θ₂`. -/
theorem exercise_3_3_lambda_zero (θ₁ θ₂ c : ℝ) :
    linearMonopolyProfit 0 θ₁ θ₂ c - highOnlyProfit 0 θ₂ c = 0 := by
  have : harmonicMean 0 θ₁ θ₂ = θ₂ := by
    simp only [harmonicMean, zero_div, sub_zero, one_div, zero_add, inv_inv]
  unfold linearMonopolyProfit highOnlyProfit; rw [this]; ring

/-- **Exercise 3.3**, counterexample (Tirole, Answers p. 163). "`Π₂ − Π₂'` grows with `lam`" is
false: for `θ₁ = 1`, `θ₂ = 4`, `c = 1/2` the gap is `0` at `lam = 0` and `−31/160` at
`lam = 1/2`. -/
theorem exercise_3_3_not_monotone :
    linearMonopolyProfit 0 1 4 (1 / 2) - highOnlyProfit 0 4 (1 / 2) = 0 ∧
      linearMonopolyProfit (1 / 2) 1 4 (1 / 2) - highOnlyProfit (1 / 2) 4 (1 / 2) =
        -31 / 160 := by
  refine ⟨exercise_3_3_lambda_zero 1 4 (1 / 2), ?_⟩
  norm_num [linearMonopolyProfit, highOnlyProfit, harmonicMean]

/-! ### §3.3.1.3 Two-part tariff -/

/-- **Claim** (Tirole, §3.3.1.3, p. 145). The largest fixed premium consistent with type `θ`
buying is `S(p)`: under the tariff `A + pq` (with a positive demand `q` at `p`, `V(0) = 0`) the
consumer has a positive best response iff `A ≤ S(p)`. -/
theorem claim_3_3_1_3_a {V : ℝ → ℝ} {θ p q A : ℝ} (hV0 : V 0 = 0) (hq : 0 < q)
    (h : IsTypeDemand V θ p q) :
    (∃ x, 0 < x ∧ IsBestResponse (fun y => θ * V y) (twoPartTariff A p) x) ↔
      A ≤ typeNetSurplus V θ p q := by
  constructor
  · rintro ⟨x, hx, hbr⟩
    have h0 := hbr.2 0 le_rfl
    have hxle := h.2 x hx.le
    simp only [twoPartTariff, hx, ↓reduceIte, lt_self_iff_false, hV0] at h0
    unfold typeNetSurplus at hxle ⊢
    linarith
  · intro hA; exact ⟨q, hq, (claim_3_3_1_c hV0 hq h).1 hA⟩

/-- **Claim** (Tirole, §3.3.1.3, p. 145). With `A = S₁(p)` (`0 ≤ p < θ₁ < θ₂`),
`S₂(p) > S₁(p) = A`, so both types buy: `Dᵢ(p)` is a best response of type `θᵢ`. -/
theorem claim_3_3_1_3_b {θ₁ θ₂ p : ℝ} (hp : 0 ≤ p) (hp1 : p < θ₁) (h12 : θ₁ < θ₂) :
    quadSurplus θ₁ p < quadSurplus θ₂ p ∧
      IsBestResponse (fun y => θ₁ * quadV y) (twoPartTariff (quadSurplus θ₁ p) p)
        (quadDemand θ₁ p) ∧
      IsBestResponse (fun y => θ₂ * quadV y) (twoPartTariff (quadSurplus θ₁ p) p)
        (quadDemand θ₂ p) := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hp hp1
  have h2 : 0 < θ₂ := h1.trans h12
  have hlt := claim_3_3_1_1_b hp hp1 h12
  have hq : ∀ θ, 0 < θ → p < θ → 0 < quadDemand θ p := by
    intro θ hθ hpθ; unfold quadDemand; rw [sub_pos, div_lt_one hθ]; exact hpθ
  refine ⟨hlt, ?_, ?_⟩
  · exact (claim_3_3_1_c quadV_zero (hq θ₁ h1 hp1) (claim_3_3_1_d h1 hp1.le).1).1
      (claim_3_3_1_e h1 p).ge
  · exact (claim_3_3_1_c quadV_zero (hq θ₂ h2 (hp1.trans h12))
      (claim_3_3_1_d h2 (hp1.trans h12).le).1).1 (by
        have := claim_3_3_1_e h2 p; unfold typeSurplus at this; rw [this]; exact hlt.le)

/-- **Claim** (Tirole, §3.3.1.3, p. 145). When both types buy `Dᵢ(p)` under the tariff
`A + pq` with `A ≤ S₁(p)`, the profit `lam(A + (p − c)D₁) + (1 − lam)(A + (p − c)D₂)` is at most
`S₁(p) + (p − c)D(p)`, with equality at `A = S₁(p)` (general model). -/
theorem claim_3_3_1_3_c {V : ℝ → ℝ} {θ₁ lam c p A : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hA : A ≤ typeSurplus V θ₁ D₁ p) :
    lam * (A + (p - c) * D₁ p) + (1 - lam) * (A + (p - c) * D₂ p) ≤
        twoPartProfit V θ₁ lam D₁ D₂ c p ∧
      lam * (typeSurplus V θ₁ D₁ p + (p - c) * D₁ p) +
          (1 - lam) * (typeSurplus V θ₁ D₁ p + (p - c) * D₂ p) =
        twoPartProfit V θ₁ lam D₁ D₂ c p := by
  have e : ∀ B, lam * (B + (p - c) * D₁ p) + (1 - lam) * (B + (p - c) * D₂ p) =
      B + (p - c) * twoTypeDemand lam D₁ D₂ p := by
    intro B; unfold twoTypeDemand; ring
  rw [e, e]
  exact ⟨by unfold twoPartProfit; linarith, rfl⟩

/-- The example's two-part objective `S₁(p) + (p − c)(1 − p/θ)`. -/
theorem tpt_twoPart_quad_eq {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (p : ℝ) :
    twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c p =
      quadSurplus θ₁ p + (p - c) * quadDemand (harmonicMean lam θ₁ θ₂) p := by
  unfold twoPartProfit; rw [claim_3_3_1_e h1, claim_3_3_1_g]

/-- The completed square behind `p₃`: if `P(2θ₁ − θ) = cθ₁`, the objective
`S₁(p) + (p − c)(1 − p/θ)` falls short of its value at `P` by `(2θ₁ − θ)(p − P)²/2θ₁θ`. -/
theorem tpt_twoPart_square {θ₁ θ c p P : ℝ} (h1 : 0 < θ₁) (hθ : 0 < θ)
    (hP : P * (2 * θ₁ - θ) = c * θ₁) :
    quadSurplus θ₁ P + (P - c) * quadDemand θ P - (quadSurplus θ₁ p + (p - c) * quadDemand θ p) =
      (2 * θ₁ - θ) / (2 * θ₁ * θ) * (p - P) ^ 2 := by
  unfold quadSurplus quadDemand
  field_simp
  linear_combination (2 * (p - P)) * hP

/-- `p = c/(2 − θ/θ₁)` maximises `S₁(p) + (p − c)(1 − p/θ)` when `0 < θ < 2θ₁`. -/
theorem tpt_quad_twoPart_max {θ₁ θ c : ℝ} (h1 : 0 < θ₁) (hθ : 0 < θ) (h2θ : θ < 2 * θ₁)
    (p : ℝ) :
    quadSurplus θ₁ p + (p - c) * quadDemand θ p ≤
      quadSurplus θ₁ (c / (2 - θ / θ₁)) +
        (c / (2 - θ / θ₁) - c) * quadDemand θ (c / (2 - θ / θ₁)) := by
  have hk : 0 < 2 * θ₁ - θ := by linarith
  have hP : c / (2 - θ / θ₁) * (2 * θ₁ - θ) = c * θ₁ := by
    rw [show 2 - θ / θ₁ = (2 * θ₁ - θ) / θ₁ by field_simp, div_div_eq_mul_div,
      div_mul_cancel₀ _ hk.ne']
  have key := tpt_twoPart_square (p := p) h1 hθ hP
  have : 0 ≤ (2 * θ₁ - θ) / (2 * θ₁ * θ) * (p - c / (2 - θ / θ₁)) ^ 2 := by positivity
  linarith

/-- **Claim** (Tirole, §3.3.1.3, p. 145). In the example, when `θ < 2θ₁`, the two-part tariff's
marginal price `p₃ = c/(2 − θ/θ₁)` maximises `S₁(p) + (p − c)D(p)` over all `p`. -/
theorem claim_3_3_1_3_d {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁) (hθ : 0 < harmonicMean lam θ₁ θ₂)
    (h2θ : harmonicMean lam θ₁ θ₂ < 2 * θ₁) (p : ℝ) :
    twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c p ≤
      twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c (twoPartPrice lam θ₁ θ₂ c) := by
  rw [tpt_twoPart_quad_eq h1, tpt_twoPart_quad_eq h1]
  exact tpt_quad_twoPart_max h1 hθ h2θ p

/-! ### §3.3.1.4 Comparison -/

/-- **Claim** (Tirole, §3.3.1.4, p. 145), `Π₁ ≥ Π₃ ≥ Π₂` pointwise in the general model. At any
marginal price `p` with `S₁(p) ≤ S₂(p)`: replacing the linear tariff by the two-part tariff with
fee `S₁(p)` raises profit by `S₁(p) ≥ 0`, and perfect discrimination earns at least as much. -/
theorem claim_3_3_1_4_a {V : ℝ → ℝ} {θ₁ θ₂ lam c p : ℝ} {D₁ D₂ : ℝ → ℝ} (hV0 : V 0 = 0)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hc₁ : IsTypeDemand V θ₁ c (D₁ c))
    (hc₂ : IsTypeDemand V θ₂ c (D₂ c)) (hp₁ : IsTypeDemand V θ₁ p (D₁ p))
    (hp₂ : IsTypeDemand V θ₂ p (D₂ p)) (hS : typeSurplus V θ₁ D₁ p ≤ typeSurplus V θ₂ D₂ p) :
    linearProfit lam D₁ D₂ c p ≤ twoPartProfit V θ₁ lam D₁ D₂ c p ∧
      twoPartProfit V θ₁ lam D₁ D₂ c p ≤ perfectDiscProfit V θ₁ θ₂ lam D₁ D₂ c := by
  have hS0 : 0 ≤ typeSurplus V θ₁ D₁ p := tt_surplus_nonneg hV0 hp₁
  refine ⟨by unfold linearProfit twoPartProfit; linarith, ?_⟩
  have a := hc₁.2 (D₁ p) hp₁.1
  have b := hc₂.2 (D₂ p) hp₂.1
  have e : twoPartProfit V θ₁ lam D₁ D₂ c p =
      lam * (typeSurplus V θ₁ D₁ p + (p - c) * D₁ p) +
        (1 - lam) * (typeSurplus V θ₁ D₁ p + (p - c) * D₂ p) := by
    unfold twoPartProfit twoTypeDemand; ring
  have a' : typeSurplus V θ₁ D₁ p + (p - c) * D₁ p ≤ typeSurplus V θ₁ D₁ c := by
    unfold typeSurplus typeNetSurplus at *; linarith
  have b' : typeSurplus V θ₁ D₁ p + (p - c) * D₂ p ≤ typeSurplus V θ₂ D₂ c := by
    unfold typeSurplus typeNetSurplus at *; linarith
  rw [e]; unfold perfectDiscProfit
  nlinarith [mul_le_mul_of_nonneg_left a' hl0, mul_le_mul_of_nonneg_left b' (sub_nonneg.2 hl1)]

/-- **Claim** (Tirole, §3.3.1.4, p. 146). In the example (`0 < c < θ₁ < θ₂`, `0 < lam < 1`,
and the linear monopoly price serving both classes, `c + θ < 2θ₁`):
`p₁ = c < p₃ < p₂ = pᵐ`, with `p₂ < θ₁` and `p₂` maximising `(p − c)D(p)`. -/
theorem claim_3_3_1_4_c {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    c < twoPartPrice lam θ₁ θ₂ c ∧ twoPartPrice lam θ₁ θ₂ c < linearPrice lam θ₁ θ₂ c ∧
      linearPrice lam θ₁ θ₂ c < θ₁ ∧
      ∀ p, linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c p ≤
        linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c) := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have hb := harmonicMean_mem hl0 hl1 h1 h12
  set th := harmonicMean lam θ₁ θ₂ with hth
  have hθ : 0 < th := h1.trans hb.1
  have hk0 : 0 < 2 - th / θ₁ := by
    rw [sub_pos, div_lt_iff₀ h1]; linarith
  have hk1 : 2 - th / θ₁ < 1 := by
    have : 1 < th / θ₁ := by rw [one_lt_div h1]; exact hb.1
    linarith
  refine ⟨?_, ?_, ?_, (claim_3_3_1_2_a hθ).1⟩
  · unfold twoPartPrice; rw [← hth, lt_div_iff₀ hk0]; nlinarith
  · unfold twoPartPrice linearPrice; rw [← hth, div_lt_iff₀ hk0]
    have e : (c + th) / 2 * (2 - th / θ₁) - c = th * (2 * θ₁ - th - c) / (2 * θ₁) := by
      field_simp; ring
    have : 0 < th * (2 * θ₁ - th - c) / (2 * θ₁) := by
      have : 0 < 2 * θ₁ - th - c := by linarith
      positivity
    linarith
  · unfold linearPrice; rw [← hth]; linarith

/-- **Claim** (Tirole, §3.3.1.4, p. 145), `Π₁ ≥ Π₃ ≥ Π₂` in the example (hypotheses of
`claim_3_3_1_4_c`), with `Π₃ > Π₂`: the profit `Π₃` at `p₃` lies strictly above
`Π₂ = (θ − c)²/4θ` and below `Π₁ = lam(θ₁ − c)²/2θ₁ + (1 − lam)(θ₂ − c)²/2θ₂`. -/
theorem claim_3_3_1_4_b {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    linearMonopolyProfit lam θ₁ θ₂ c <
        twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c (twoPartPrice lam θ₁ θ₂ c) ∧
      twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c (twoPartPrice lam θ₁ θ₂ c) ≤
        lam * (θ₁ - c) ^ 2 / (2 * θ₁) + (1 - lam) * (θ₂ - c) ^ 2 / (2 * θ₂) := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hb := harmonicMean_mem hl0 hl1 h1 h12
  have hθ : 0 < harmonicMean lam θ₁ θ₂ := h1.trans hb.1
  have hpr := claim_3_3_1_4_c hc hc1 h12 hl0 hl1 hboth
  have h2θ : harmonicMean lam θ₁ θ₂ < 2 * θ₁ := by linarith
  constructor
  · have h3 := claim_3_3_1_3_d (θ₂ := θ₂) (c := c) h1 hθ h2θ (linearPrice lam θ₁ θ₂ c)
    have hv := (claim_3_3_1_2_a (lam := lam) (θ₁ := θ₁) (θ₂ := θ₂) (c := c) hθ).2
    have e : twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c
        (linearPrice lam θ₁ θ₂ c) = quadSurplus θ₁ (linearPrice lam θ₁ θ₂ c) +
          linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c (linearPrice lam θ₁ θ₂ c) := by
      unfold twoPartProfit linearProfit; rw [claim_3_3_1_e h1]
    have hS : 0 < quadSurplus θ₁ (linearPrice lam θ₁ θ₂ c) := by
      unfold quadSurplus; have := sub_pos.2 hpr.2.2.1; positivity
    rw [e, hv] at h3
    linarith
  · set p₃ := twoPartPrice lam θ₁ θ₂ c
    have hp0 : 0 ≤ p₃ := (hc.trans hpr.1).le
    have hp1 : p₃ < θ₁ := hpr.2.1.trans hpr.2.2.1
    have hS := (claim_3_3_1_3_b hp0 hp1 h12).1
    have h := claim_3_3_1_4_a (V := quadV) (θ₁ := θ₁) (θ₂ := θ₂) (lam := lam) (c := c)
      (p := p₃) (D₁ := quadDemand θ₁) (D₂ := quadDemand θ₂) quadV_zero hl0.le hl1.le
      (claim_3_3_1_d h1 hc1.le).1 (claim_3_3_1_d h2 (hc1.trans h12).le).1
      (claim_3_3_1_d h1 hp1.le).1 (claim_3_3_1_d h2 (hp1.trans h12).le).1
      (by rw [claim_3_3_1_e h1, claim_3_3_1_e h2]; exact hS.le)
    rw [← (claim_3_3_1_1_c h1 h2 hc1 (hc1.trans h12)).2]
    exact h.2

/-- **Claim** (Tirole, §3.3.1.4, p. 146), the envelope argument `δA = δS₁(p) = −D₁(p)δp`: if
`D` is differentiable at `p`, `V` at `D(p)`, and the first-order condition `θV'(D(p)) = p`
holds, then `S'(p) = −D(p)` (general model). -/
theorem claim_3_3_1_4_d {V D : ℝ → ℝ} {θ p v d : ℝ} (hV : HasDerivAt V v (D p))
    (hD : HasDerivAt D d p) (hfoc : θ * v = p) :
    HasDerivAt (typeSurplus V θ D) (-D p) p := by
  have h := ((hV.comp p hD).const_mul θ).sub ((hasDerivAt_id' p).mul hD)
  have e : typeSurplus V θ D = fun x => θ * (V ∘ D) x - x * D x := rfl
  rw [e]
  convert h using 1
  linear_combination (-d) * hfoc

/-- The example's demand derivative `D'(p) = −1/θ`. -/
theorem tpt_quadDemand_deriv (θ p : ℝ) : HasDerivAt (quadDemand θ) (-(1 / θ)) p := by
  have h := ((hasDerivAt_id' p).div_const θ).const_sub 1
  exact h

/-- The envelope result in the example: `Sᵢ'(p) = −Dᵢ(p)` (a special case of `claim_3_3_1_4_d`). -/
theorem tpt_quadSurplus_deriv {θ : ℝ} (hθ : 0 < θ) (p : ℝ) :
    HasDerivAt (typeSurplus quadV θ (quadDemand θ)) (-quadDemand θ p) p := by
  refine claim_3_3_1_4_d (quadV_deriv (quadDemand θ p)).1 (tpt_quadDemand_deriv θ p) ?_
  unfold quadDemand; field_simp; ring

/-- **Claim** (Tirole, §3.3.1.4, p. 146). Starting from the monopoly price `pᵐ`
(`(p − c)D(p)` stationary there), a price change has a second-order effect on the variable
profit but the fee moves by `−D₁(pᵐ)δp`: the two-part profit has derivative `−D₁(pᵐ)` at `pᵐ`
(general model; `< 0` when type `θ₁` buys). -/
theorem claim_3_3_1_4_e {V : ℝ → ℝ} {θ₁ lam c pm : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hL : HasDerivAt (linearProfit lam D₁ D₂ c) 0 pm)
    (hS : HasDerivAt (typeSurplus V θ₁ D₁) (-D₁ pm) pm) :
    HasDerivAt (twoPartProfit V θ₁ lam D₁ D₂ c) (-D₁ pm) pm := by
  have e : twoPartProfit V θ₁ lam D₁ D₂ c =
      fun p => typeSurplus V θ₁ D₁ p + linearProfit lam D₁ D₂ c p := rfl
  rw [e]; convert hS.add hL using 1; ring

/-- The example's case of `claim_3_3_1_4_e`: at `p₂ = (c + θ)/2` the linear profit is
stationary and the two-part profit has derivative `−D₁(p₂) < 0` (when `p₂ < θ₁`). -/
theorem tpt_example_deriv_at_monopoly {lam θ₁ θ₂ c : ℝ} (h1 : 0 < θ₁)
    (hθ : 0 < harmonicMean lam θ₁ θ₂) (hp2 : linearPrice lam θ₁ θ₂ c < θ₁) :
    HasDerivAt (linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c) 0
        (linearPrice lam θ₁ θ₂ c) ∧
      HasDerivAt (twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c)
        (-quadDemand θ₁ (linearPrice lam θ₁ θ₂ c)) (linearPrice lam θ₁ θ₂ c) ∧
      -quadDemand θ₁ (linearPrice lam θ₁ θ₂ c) < 0 := by
  set th := harmonicMean lam θ₁ θ₂ with hth
  have hL : HasDerivAt (linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c) 0
      (linearPrice lam θ₁ θ₂ c) := by
    have e : linearProfit lam (quadDemand θ₁) (quadDemand θ₂) c =
        fun p => (p - c) * quadDemand th p := by
      funext p; unfold linearProfit; rw [claim_3_3_1_g]
    rw [e]
    have h := ((hasDerivAt_id' (linearPrice lam θ₁ θ₂ c)).sub_const c).mul
      (tpt_quadDemand_deriv th (linearPrice lam θ₁ θ₂ c))
    convert h using 1
    unfold linearPrice quadDemand; rw [← hth]; field_simp; ring
  refine ⟨hL, claim_3_3_1_4_e hL (tpt_quadSurplus_deriv h1 _), ?_⟩
  have : 0 < quadDemand θ₁ (linearPrice lam θ₁ θ₂ c) := by
    unfold quadDemand; rw [sub_pos, div_lt_one h1]; exact hp2
  linarith

/-- **Claim** (Tirole, §3.3.1.4, p. 146). Starting from the competitive price `c`: raising the
price and lowering the fee to keep type `θ₁` indifferent leaves the profit from type `θ₁`
unchanged to first order (derivative `0`), raises that from type `θ₂` at rate `D₂(c) − D₁(c)`,
so the total two-part profit has derivative `(1 − lam)[D₂(c) − D₁(c)]` at `c` (general model). -/
theorem claim_3_3_1_4_f {V : ℝ → ℝ} {θ₁ lam c d₁ d₂ : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hD₁ : HasDerivAt D₁ d₁ c) (hD₂ : HasDerivAt D₂ d₂ c)
    (hS : HasDerivAt (typeSurplus V θ₁ D₁) (-D₁ c) c) :
    HasDerivAt (fun p => typeSurplus V θ₁ D₁ p + (p - c) * D₁ p) 0 c ∧
      HasDerivAt (fun p => typeSurplus V θ₁ D₁ p + (p - c) * D₂ p) (D₂ c - D₁ c) c ∧
      HasDerivAt (twoPartProfit V θ₁ lam D₁ D₂ c) ((1 - lam) * (D₂ c - D₁ c)) c := by
  have m : ∀ (D : ℝ → ℝ) (d : ℝ), HasDerivAt D d c →
      HasDerivAt (fun p => (p - c) * D p) (D c) c := by
    intro D d hD
    have := ((hasDerivAt_id' c).sub_const c).mul hD
    convert this using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · convert hS.add (m D₁ d₁ hD₁) using 1; ring
  · have := hS.add (m D₂ d₂ hD₂)
    convert this using 1; ring
  · have hT : HasDerivAt (twoTypeDemand lam D₁ D₂) (lam * d₁ + (1 - lam) * d₂) c :=
      (hD₁.const_mul lam).add (hD₂.const_mul (1 - lam))
    have := hS.add (m _ _ hT)
    have e : twoPartProfit V θ₁ lam D₁ D₂ c =
        fun p => typeSurplus V θ₁ D₁ p + (p - c) * twoTypeDemand lam D₁ D₂ p := rfl
    rw [e]; convert this using 1; unfold twoTypeDemand; ring

/-- The example's case of `claim_3_3_1_4_f`: at `c` the two-part profit has derivative
`(1 − lam)[D₂(c) − D₁(c)] > 0` (`0 < c`, `0 < θ₁ < θ₂`, `lam < 1`). -/
theorem tpt_example_deriv_at_cost {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (h1 : 0 < θ₁) (h12 : θ₁ < θ₂)
    (hl1 : lam < 1) :
    HasDerivAt (twoPartProfit quadV θ₁ lam (quadDemand θ₁) (quadDemand θ₂) c)
        ((1 - lam) * (quadDemand θ₂ c - quadDemand θ₁ c)) c ∧
      0 < (1 - lam) * (quadDemand θ₂ c - quadDemand θ₁ c) := by
  refine ⟨(claim_3_3_1_4_f (tpt_quadDemand_deriv θ₁ c) (tpt_quadDemand_deriv θ₂ c)
    (tpt_quadSurplus_deriv h1 c)).2.2, ?_⟩
  have : c / θ₂ < c / θ₁ := div_lt_div_of_pos_left hc h1 h12
  have : 0 < quadDemand θ₂ c - quadDemand θ₁ c := by unfold quadDemand; linarith
  exact mul_pos (sub_pos.2 hl1) this

/-- **Footnote 19** (Tirole, p. 146). Aggregate welfare
`lam S₁ᵍ(p) + (1 − lam)S₂ᵍ(p) − c[lam D₁(p) + (1 − lam)D₂(p)]` is nonincreasing in the marginal
price on `p ≥ c` (general model, by revealed preference). -/
theorem footnote_3_19 {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} {D₁ D₂ : ℝ → ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hD₁ : ∀ r, c ≤ r → IsTypeDemand V θ₁ r (D₁ r))
    (hD₂ : ∀ r, c ≤ r → IsTypeDemand V θ₂ r (D₂ r)) :
    AntitoneOn (fun p => twoTypeWelfare V θ₁ θ₂ lam c (D₁ p) (D₂ p)) (Set.Ici c) := by
  intro p hp p' hp' hpp
  have key : ∀ (θ : ℝ) (D : ℝ → ℝ), (∀ r, c ≤ r → IsTypeDemand V θ r (D r)) →
      θ * V (D p') - c * D p' ≤ θ * V (D p) - c * D p := by
    intro θ D hD
    rcases hpp.lt_or_eq with h | h
    · have hq := tt_demand_anti (hD p hp) (hD p' hp') h
      have := (hD p hp).2 (D p') (hD p' hp').1
      unfold typeNetSurplus at this
      have hp0 : 0 ≤ p - c := sub_nonneg.2 hp
      nlinarith [mul_nonneg hp0 (sub_nonneg.2 hq)]
    · rw [h]
  unfold twoTypeWelfare
  nlinarith [mul_le_mul_of_nonneg_left (key θ₁ D₁ hD₁) hl0,
    mul_le_mul_of_nonneg_left (key θ₂ D₂ hD₂) (sub_nonneg.2 hl1)]

/-- The example's per-type welfare `θV(D(p)) − cD(p) = ((θ − c)² − (p − c)²)/2θ`. -/
theorem tpt_quad_welfare_eq {θ : ℝ} (hθ : 0 < θ) (c p : ℝ) :
    θ * quadV (quadDemand θ p) - c * quadDemand θ p = ((θ - c) ^ 2 - (p - c) ^ 2) / (2 * θ) := by
  unfold quadV quadDemand; field_simp; ring

/-- **Claim** (Tirole, §3.3.1.4, p. 146). Welfare is strictly higher under the optimal two-part
tariff than under linear pricing (example, hypotheses of `claim_3_3_1_4_c`): the marginal price
is lower, `c < p₃ < p₂`, which reduces the distortion. -/
theorem claim_3_3_1_4_g {lam θ₁ θ₂ c : ℝ} (hc : 0 < c) (hc1 : c < θ₁) (h12 : θ₁ < θ₂)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    twoTypeWelfare quadV θ₁ θ₂ lam c (quadDemand θ₁ (linearPrice lam θ₁ θ₂ c))
        (quadDemand θ₂ (linearPrice lam θ₁ θ₂ c)) <
      twoTypeWelfare quadV θ₁ θ₂ lam c (quadDemand θ₁ (twoPartPrice lam θ₁ θ₂ c))
        (quadDemand θ₂ (twoPartPrice lam θ₁ θ₂ c)) := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hpr := claim_3_3_1_4_c hc hc1 h12 hl0 hl1 hboth
  set p₂ := linearPrice lam θ₁ θ₂ c
  set p₃ := twoPartPrice lam θ₁ θ₂ c
  have hsq : (p₃ - c) ^ 2 < (p₂ - c) ^ 2 := by
    have a := sub_pos.2 hpr.1
    have b := sub_pos.2 hpr.2.1
    nlinarith
  unfold twoTypeWelfare
  rw [tpt_quad_welfare_eq h1, tpt_quad_welfare_eq h1, tpt_quad_welfare_eq h2,
    tpt_quad_welfare_eq h2]
  have a : (θ₁ - c) ^ 2 - (p₂ - c) ^ 2 < (θ₁ - c) ^ 2 - (p₃ - c) ^ 2 := by linarith
  have b : (θ₂ - c) ^ 2 - (p₂ - c) ^ 2 < (θ₂ - c) ^ 2 - (p₃ - c) ^ 2 := by linarith
  have a' := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right a (by positivity : (0 : ℝ) < 2 * θ₁))
    hl0
  have b' := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right b.le (by positivity : (0 : ℝ) ≤ 2 * θ₂)) (sub_nonneg.2 hl1.le)
  linarith

/-! ### Exercise 3.4 -/

/-- **Exercise 3.4** (Tirole, p. 146; Answers pp. 163-164), in the general two-type model.
Let the linear tariff `T(q) = pq` with `p > c` be given, with type `θ₂` buying more than type
`θ₁` (`D₁(p) < D₂(p)`), `D₁` continuous at `p`, `V` differentiable at `D₂(p)` and `lam < 1`.
There is a two-part tariff `T̃(q) = Ã + p̃q` with `c < p̃ < p` and `pD₂(p) = Ã + p̃D₂(p)` such
that, when consumers may choose between `T` and `T̃`: type `θ₁` strictly prefers to keep `T`
(so is as well off as before), type `θ₂` strictly prefers `T̃` (so is strictly better off) and
buys more, and the monopolist's profit strictly rises. -/
theorem exercise_3_4 {V : ℝ → ℝ} {θ₁ θ₂ lam c p : ℝ} {D₁ D₂ : ℝ → ℝ} (hcp : c < p)
    (hl1 : lam < 1)
    (hD₁ : ∀ r, c < r → r ≤ p → IsTypeDemand V θ₁ r (D₁ r))
    (hD₂ : ∀ r, c < r → r ≤ p → IsTypeDemand V θ₂ r (D₂ r))
    (hcont : ContinuousAt D₁ p) (hsc : D₁ p < D₂ p) (hV : DifferentiableAt ℝ V (D₂ p)) :
    ∃ A' p', c < p' ∧ p' < p ∧ A' + p' * D₂ p = p * D₂ p ∧
      typeSurplus V θ₁ D₁ p' - A' < typeSurplus V θ₁ D₁ p ∧
      typeSurplus V θ₂ D₂ p < typeSurplus V θ₂ D₂ p' - A' ∧
      D₂ p < D₂ p' ∧
      linearProfit lam D₁ D₂ c p <
        lam * ((p - c) * D₁ p) + (1 - lam) * (A' + (p' - c) * D₂ p') := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (Filter.Tendsto.eventually hcont (gt_mem_nhds hsc))
  set p' := max (p - ε / 2) ((c + p) / 2) with hp'
  have hp'c : c < p' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hp'p : p' < p := max_lt (by linarith) (by linarith)
  have hdist : dist p' p < ε := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    have := le_max_left (p - ε / 2) ((c + p) / 2)
    linarith
  have hq1 : D₁ p' < D₂ p := hball hdist
  set q := D₂ p with hqdef
  have h1p := hD₁ p hcp le_rfl
  have h1p' := hD₁ p' hp'c hp'p.le
  have h2p := hD₂ p hcp le_rfl
  have h2p' := hD₂ p' hp'c hp'p.le
  have hq0 : 0 < q := lt_of_le_of_lt h1p.1 hsc
  refine ⟨(p - p') * q, p', hp'c, hp'p, by ring, ?_, ?_⟩
  · have := tt_surplus_le h1p h1p'
    have : (p - p') * D₁ p' < (p - p') * q := mul_lt_mul_of_pos_left hq1 (sub_pos.2 hp'p)
    unfold typeSurplus
    linarith
  have hnot := tt_demand_not_max_of_ne hV hq0 h2p (ne_of_lt hp'p)
  have hge := tt_surplus_ge (p := p) h2p' hq0.le
  have e : typeNetSurplus V θ₂ p' q = typeNetSurplus V θ₂ p q + (p - p') * q := by
    unfold typeNetSurplus; ring
  have hstrict : typeNetSurplus V θ₂ p q + (p - p') * q < typeNetSurplus V θ₂ p' (D₂ p') := by
    rcases hge.lt_or_eq with h | h
    · exact h
    · exfalso; apply hnot; refine ⟨hq0.le, fun y hy => ?_⟩
      have := h2p'.2 y hy
      linarith
  have hmono : q ≤ D₂ p' := tt_demand_anti h2p' h2p hp'p
  have hD2 : q < D₂ p' := by
    rcases hmono.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hstrict; linarith
  refine ⟨by unfold typeSurplus; linarith, hD2, ?_⟩
  unfold linearProfit twoTypeDemand
  have := mul_pos (mul_pos (sub_pos.2 hl1) (sub_pos.2 hp'c)) (sub_pos.2 hD2)
  nlinarith

/-- **Exercise 3.4** in the example (Tirole, p. 146), for every linear price `c < p < θ₂`
(`0 ≤ c`, `0 < θ₁ < θ₂`, `lam < 1`; truncated demands, so type `θ₁` may not buy at `p`):
a special case of `exercise_3_4`. -/
theorem exercise_3_4_example {θ₁ θ₂ lam c p : ℝ} (hc : 0 ≤ c) (hcp : c < p) (hp2 : p < θ₂)
    (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hl1 : lam < 1) :
    ∃ A' p', c < p' ∧ p' < p ∧ A' + p' * quadDemandCut θ₂ p = p * quadDemandCut θ₂ p ∧
      typeSurplus quadV θ₁ (quadDemandCut θ₁) p' - A' <
        typeSurplus quadV θ₁ (quadDemandCut θ₁) p ∧
      typeSurplus quadV θ₂ (quadDemandCut θ₂) p <
        typeSurplus quadV θ₂ (quadDemandCut θ₂) p' - A' ∧
      quadDemandCut θ₂ p < quadDemandCut θ₂ p' ∧
      quadLinearProfit lam θ₁ θ₂ c p <
        lam * ((p - c) * quadDemandCut θ₁ p) +
          (1 - lam) * (A' + (p' - c) * quadDemandCut θ₂ p') := by
  have h2 : 0 < θ₂ := h1.trans h12
  have hp0 : 0 < p := lt_of_le_of_lt hc hcp
  have hsc : quadDemandCut θ₁ p < quadDemandCut θ₂ p := by
    have hpos : 0 < 1 - p / θ₂ := by rw [sub_pos, div_lt_one h2]; exact hp2
    have hlt : 1 - p / θ₁ < 1 - p / θ₂ := by
      have := div_lt_div_of_pos_left hp0 h1 h12; linarith
    unfold quadDemandCut
    exact lt_of_lt_of_le (max_lt hpos hlt) (le_max_right _ _)
  exact exercise_3_4 hcp hl1 (fun r _ _ => quadDemandCut_isTypeDemand h1 r)
    (fun r _ _ => quadDemandCut_isTypeDemand h2 r) (quadDemandCut_continuous θ₁).continuousAt
    hsc (quadV_differentiable _)

/-- **Exercise 3.4** in the example for linear prices `p ≥ θ₂` (nobody buys; outside the
Answers' construction): offering in addition the two-part tariff with `Ã = 0` and
`p̃ = (c + θ₂)/2` leaves both types weakly better off (type `θ₂` strictly) and strictly raises
the monopolist's profit from `0` (`0 ≤ c < θ₁ < θ₂`, `0 ≤ lam < 1`). -/
theorem exercise_3_4_example_high {θ₁ θ₂ lam c p : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁)
    (h12 : θ₁ < θ₂) (hp : θ₂ ≤ p) (hl0 : 0 ≤ lam) (hl1 : lam < 1) :
    ∃ A' p', c < p' ∧ p' < p ∧
      typeSurplus quadV θ₁ (quadDemandCut θ₁) p = 0 ∧
      typeSurplus quadV θ₂ (quadDemandCut θ₂) p = 0 ∧
      0 ≤ typeSurplus quadV θ₁ (quadDemandCut θ₁) p' - A' ∧
      0 < typeSurplus quadV θ₂ (quadDemandCut θ₂) p' - A' ∧
      quadLinearProfit lam θ₁ θ₂ c p = 0 ∧
      0 < lam * (A' + (p' - c) * quadDemandCut θ₁ p') +
        (1 - lam) * (A' + (p' - c) * quadDemandCut θ₂ p') := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hm : (c + θ₂) / 2 < θ₂ := by linarith
  have hcut0 : ∀ θ, 0 < θ → θ ≤ p → quadDemandCut θ p = 0 := by
    intro θ hθ hθp
    unfold quadDemandCut; apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ hθ]; linarith
  have hS0 : ∀ θ, 0 < θ → θ ≤ p → typeSurplus quadV θ (quadDemandCut θ) p = 0 := by
    intro θ hθ hθp
    unfold typeSurplus typeNetSurplus; rw [hcut0 θ hθ hθp, quadV_zero]; ring
  have hq2 : quadDemandCut θ₂ ((c + θ₂) / 2) = quadDemand θ₂ ((c + θ₂) / 2) :=
    max_eq_right (claim_3_3_1_d h2 hm.le).1.1
  have hq2pos : 0 < quadDemand θ₂ ((c + θ₂) / 2) := by
    unfold quadDemand; rw [sub_pos, div_lt_one h2]; exact hm
  refine ⟨0, (c + θ₂) / 2, by linarith, by linarith, hS0 θ₁ h1 (h12.le.trans hp),
    hS0 θ₂ h2 hp, ?_, ?_, tpt_lp_high h1 h12 hp, ?_⟩
  · rw [sub_zero]; exact tt_surplus_nonneg quadV_zero (quadDemandCut_isTypeDemand h1 _)
  · rw [sub_zero]
    have e : typeSurplus quadV θ₂ (quadDemandCut θ₂) ((c + θ₂) / 2) =
        quadSurplus θ₂ ((c + θ₂) / 2) := by
      unfold typeSurplus; rw [hq2]; exact claim_3_3_1_e h2 _
    rw [e]; unfold quadSurplus
    have : 0 < θ₂ - (c + θ₂) / 2 := by linarith
    positivity
  · have a : 0 ≤ lam * (0 + ((c + θ₂) / 2 - c) * quadDemandCut θ₁ ((c + θ₂) / 2)) := by
      have : 0 ≤ quadDemandCut θ₁ ((c + θ₂) / 2) := le_max_left _ _
      have : 0 ≤ (c + θ₂) / 2 - c := by linarith
      positivity
    have b : 0 < (1 - lam) * (0 + ((c + θ₂) / 2 - c) * quadDemandCut θ₂ ((c + θ₂) / 2)) := by
      rw [hq2]
      have : 0 < (c + θ₂) / 2 - c := by linarith
      have := sub_pos.2 hl1
      positivity
    linarith

/-- **Exercise 3.4**, counterexample to the Answers (Tirole, p. 164). "Type-`θ₁` consumers stick
to their old consumption pattern" fails for some `c < p̃ < p` with `Ã = (p − p̃)D₂(p)`: for
`θ₁ = 1`, `θ₂ = 11/10`, `c = 0`, `p = 9/10`, `p̃ = 1/10`, type `θ₁` strictly prefers `T̃`
(`S₁(p̃) − Ã > S₁(p)`). `p̃` must be close enough to `p` (as in `exercise_3_4`). -/
theorem exercise_3_4_answer_counterexample :
    quadSurplus 1 (9 / 10) <
      quadSurplus 1 (1 / 10) - (9 / 10 - 1 / 10) * quadDemand (11 / 10) (9 / 10) := by
  norm_num [quadSurplus, quadDemand]

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Tie-in sales as a metering device

Tirole, §3.3.1.5, pp. 146-148, with Exercises 3.5 and 3.6 and the Answers and Hints to
Exercise 3.5 (p. 164). A consumer buys one unit of a basic good (made by a monopolist at cost
`c₀` per customer) and `q` units of a complementary good (competitive, marginal cost `c`).

* Tie-in (`tieInPayoff`, `tieInProfit`): the monopolist sells the basic good at `A` and the
  complement at `p`; this is the two-part tariff of §3.3.1.3 less `c₀` (`claim_3_3_1_5_a`), so
  `c₀` is irrelevant when both types are served (`claim_3_3_1_5_b`).
* No tie-in (`noTiePayoff`, `noTieProfit`, `noTieWelfare`): the consumer buys the complement at
  `c`, so his willingness to pay for the basic good is `S(c)` (`claim_3_3_1_5_c`); the monopolist
  charges `S₁(c)` or `S₂(c)` (`claim_3_3_1_5_d`, `footnote_3_24`).
* `claim_3_3_1_5_e`: every optimal tie-in marginal price exceeds `c`, and the basic good's
  price `S₁(p)` is below `S₁(c)`; example case `claim_3_3_1_5_e_example`.
* Welfare: `claim_3_3_1_5_f` (no tie-in serving both is first best; a tie-in serving both
  lowers welfare), `claim_3_3_1_5_f_example` (strictly), `footnote_3_26`; the caveat
  `claim_3_3_1_5_g` (whenever both types are served without a tie-in, serving both is also
  optimal under a tie-in).
* Exercise 3.5: `exercise_3_5_i`, `exercise_3_5_ii`, `exercise_3_5_ii_tiebreak`,
  `exercise_3_5_answer_price`.

Departures (docs/corrections.md): at the numbers of Exercise 3.5(ii) `S₁(c) = (1 − lam)S₂(c)`
exactly, so the monopolist is indifferent without tie-ins; prohibiting tie-ins lowers welfare
only if he then serves the high type alone (`exercise_3_5_ii`), and raises it if he serves both
(`exercise_3_5_ii_tiebreak`). The Answers' optimal price `p = 7/8` is wrong: it is `7/6`
(`exercise_3_5_answer_price`). The curiosum about `c₀` is cropped in the source copy (OPEN).
-/

namespace TIO.PriceDiscrimination

/-! ### The tie-in model -/

/-- Payoff of a type-`θ` consumer who buys the basic good at `A` and `q` units of the tied
complement at `p` (Tirole, §3.3.1.5, p. 147): `θV(q) − A − pq` (not buying gives `0`). -/
def tieInPayoff (V : ℝ → ℝ) (θ A p q : ℝ) : ℝ := θ * V q - A - p * q

/-- The manufacturer's tie-in profit when both types buy, the type-`θᵢ` consumers buying
`Dᵢ(p)` (Tirole, p. 147): `lam(A − c₀ + (p − c)D₁(p)) + (1 − lam)(A − c₀ + (p − c)D₂(p))`. -/
def tieInProfit (lam : ℝ) (D₁ D₂ : ℝ → ℝ) (c₀ c A p : ℝ) : ℝ :=
  lam * (A - c₀ + (p - c) * D₁ p) + (1 - lam) * (A - c₀ + (p - c) * D₂ p)

/-- Payoff of a type-`θ` consumer who, without a tie-in, buys the basic good at `P` and `q`
units of the complement on the competitive market at `c` (Tirole, p. 147). -/
def noTiePayoff (V : ℝ → ℝ) (θ P c q : ℝ) : ℝ := θ * V q - P - c * q

open Classical in
/-- The manufacturer's profit without a tie-in at the basic-good price `P` (Tirole, p. 147):
type `θᵢ` buys iff `P ≤ Sᵢ(c)` (the arguments `S₁c`, `S₂c`), each sale earning `P − c₀`. -/
noncomputable def noTieProfit (lam S₁c S₂c c₀ P : ℝ) : ℝ :=
  lam * (if P ≤ S₁c then P - c₀ else 0) + (1 - lam) * (if P ≤ S₂c then P - c₀ else 0)

open Classical in
/-- Aggregate social surplus without a tie-in at the basic-good price `P` (Tirole, p. 147,
fn. 26): each type that buys generates `Sᵢ(c) − c₀`. -/
noncomputable def noTieWelfare (lam S₁c S₂c c₀ P : ℝ) : ℝ :=
  lam * (if P ≤ S₁c then S₁c - c₀ else 0) + (1 - lam) * (if P ≤ S₂c then S₂c - c₀ else 0)

/-- **Claim** (Tirole, §3.3.1.5, p. 147), the tie-in is the two-part tariff of §3.3.1.3. Let
`q` be a demand of type `θ` at `p`. (i) Buying is worth `typeNetSurplus − A`; (ii) the consumer
buys (some bundle gives at least `0`) iff `A ≤ S(p)`; (iii) with both types buying `Dᵢ(p)`, a
fee `A ≤ S₁(p)` earns at most `S₁(p) + (p − c)D(p) − c₀`, with equality at `A = S₁(p)`. -/
theorem claim_3_3_1_5_a {V : ℝ → ℝ} {θ θ₁ lam c₀ c A p q : ℝ} {D₁ D₂ : ℝ → ℝ}
    (h : IsTypeDemand V θ p q) :
    (∀ y, tieInPayoff V θ A p y = typeNetSurplus V θ p y - A) ∧
      ((∃ x, 0 ≤ x ∧ 0 ≤ tieInPayoff V θ A p x) ↔ A ≤ typeNetSurplus V θ p q) ∧
      (A ≤ typeSurplus V θ₁ D₁ p →
        tieInProfit lam D₁ D₂ c₀ c A p ≤ twoPartProfit V θ₁ lam D₁ D₂ c p - c₀) ∧
      tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ p) p =
        twoPartProfit V θ₁ lam D₁ D₂ c p - c₀ := by
  have e : ∀ y, tieInPayoff V θ A p y = typeNetSurplus V θ p y - A := by
    intro y; unfold tieInPayoff typeNetSurplus; ring
  have eP : ∀ B, tieInProfit lam D₁ D₂ c₀ c B p =
      B + (p - c) * twoTypeDemand lam D₁ D₂ p - c₀ := by
    intro B; unfold tieInProfit twoTypeDemand; ring
  refine ⟨e, ⟨?_, fun hA => ⟨q, h.1, ?_⟩⟩, fun hA => ?_, ?_⟩
  · rintro ⟨x, hx, h0⟩
    rw [e] at h0
    linarith [h.2 x hx]
  · rw [e]; linarith
  · rw [eP]; unfold twoPartProfit; linarith
  · rw [eP]; rfl

/-- **Claim** (Tirole, §3.3.1.5, p. 147). When both types are served "the magnitude of `c₀` is
irrelevant": a marginal price maximises the tie-in profit `S₁(p) + (p − c)D(p) − c₀` on any set
iff it maximises the two-part profit `S₁(p) + (p − c)D(p)`. -/
theorem claim_3_3_1_5_b {V : ℝ → ℝ} {θ₁ lam c₀ c p : ℝ} {D₁ D₂ : ℝ → ℝ} (s : Set ℝ) :
    IsMaxOn (fun r => tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ r) r) s p ↔
      IsMaxOn (twoPartProfit V θ₁ lam D₁ D₂ c) s p := by
  have e : ∀ r, tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ r) r =
      twoPartProfit V θ₁ lam D₁ D₂ c r - c₀ := by
    intro r; unfold tieInProfit twoPartProfit twoTypeDemand; ring
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, e, sub_le_sub_iff_right]

/-- **Claim** (Tirole, §3.3.1.5, p. 147). Without a tie-in, a type-`θ` consumer buys the
complement on the competitive market at `c`; with `q` a demand at `c`, buying the basic good at
`P` is worth at most `S(c) − P` (attained at `q`), so he buys iff `P ≤ S(c)`: his willingness to
pay for the basic good is `S(c) = max {θV(q) − cq}`. -/
theorem claim_3_3_1_5_c {V : ℝ → ℝ} {θ P c q : ℝ} (h : IsTypeDemand V θ c q) :
    (∀ y, 0 ≤ y → noTiePayoff V θ P c y ≤ typeNetSurplus V θ c q - P) ∧
      noTiePayoff V θ P c q = typeNetSurplus V θ c q - P ∧
      ((∃ x, 0 ≤ x ∧ 0 ≤ noTiePayoff V θ P c x) ↔ P ≤ typeNetSurplus V θ c q) := by
  have e : ∀ y, noTiePayoff V θ P c y = typeNetSurplus V θ c y - P := by
    intro y; unfold noTiePayoff typeNetSurplus; ring
  refine ⟨fun y hy => by rw [e]; linarith [h.2 y hy], e q, ⟨?_, fun hP => ⟨q, h.1, ?_⟩⟩⟩
  · rintro ⟨x, hx, h0⟩
    rw [e] at h0
    linarith [h.2 x hx]
  · rw [e]; linarith

/-- The no-tie-in profit at `P = S₁(c)` (both types buy) and at `P = S₂(c)` (only type `θ₂`
buys, when `S₁(c) < S₂(c)`). -/
theorem tiein_noTieProfit_values {lam S₁c S₂c c₀ : ℝ} (h12 : S₁c < S₂c) :
    noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ ∧
      noTieProfit lam S₁c S₂c c₀ S₂c = (1 - lam) * (S₂c - c₀) := by
  have h' : ¬ S₂c ≤ S₁c := not_le.2 h12
  unfold noTieProfit
  simp only [le_refl, ↓reduceIte, h12.le, h']
  constructor <;> ring

/-- **Claim** (Tirole, §3.3.1.5, p. 147). Without a tie-in, "he charges a price equal to the
lower willingness to pay `S₁(c)`" (or `S₂(c)` to the high types only, fn. 24): for
`lam ≤ 1` and `S₁(c) < S₂(c)` every basic-good price earns at most the best of
`S₁(c) − c₀` (charge `S₁(c)`, both buy), `(1 − lam)(S₂(c) − c₀)` (charge `S₂(c)`) and `0`. -/
theorem claim_3_3_1_5_d {lam S₁c S₂c c₀ : ℝ} (hl1 : lam ≤ 1) (h12 : S₁c < S₂c)
    (P : ℝ) :
    noTieProfit lam S₁c S₂c c₀ P ≤
        max (max (noTieProfit lam S₁c S₂c c₀ S₁c) (noTieProfit lam S₁c S₂c c₀ S₂c)) 0 ∧
      noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ ∧
      noTieProfit lam S₁c S₂c c₀ S₂c = (1 - lam) * (S₂c - c₀) := by
  obtain ⟨v1, v2⟩ := tiein_noTieProfit_values (lam := lam) (c₀ := c₀) h12
  refine ⟨?_, v1, v2⟩
  rw [v1, v2]
  have hl1' : 0 ≤ 1 - lam := sub_nonneg.2 hl1
  rcases le_or_gt P S₁c with h1 | h1
  · have : noTieProfit lam S₁c S₂c c₀ P = P - c₀ := by
      unfold noTieProfit; simp only [h1, h1.trans h12.le, ↓reduceIte]; ring
    rw [this]
    exact le_max_of_le_left (le_max_of_le_left (by linarith))
  · rcases le_or_gt P S₂c with h2 | h2
    · have : noTieProfit lam S₁c S₂c c₀ P = (1 - lam) * (P - c₀) := by
        unfold noTieProfit; simp only [not_le.2 h1, h2, ↓reduceIte]; ring
      rw [this]
      exact le_max_of_le_left (le_max_of_le_right
        (mul_le_mul_of_nonneg_left (by linarith) hl1'))
    · have : noTieProfit lam S₁c S₂c c₀ P = 0 := by
        unfold noTieProfit; simp only [not_le.2 h1, not_le.2 h2, ↓reduceIte]; ring
      rw [this]; exact le_max_right _ _

/-- **Footnote 24** (Tirole, p. 147). "When `lam` is small, the manufacturer w[ants to serve only
the high types]. He then charges `S₂(c)`": if `c₀ < S₁(c) < S₂(c)` and
`lam < (S₂(c) − S₁(c))/(S₂(c) − c₀)`, the price `S₂(c)` is optimal without a tie-in, it
earns a positive profit, and strictly more than serving both at `S₁(c)`. The rest of the
footnote is cropped in the source copy. -/
theorem footnote_3_24 {lam S₁c S₂c c₀ : ℝ} (h0 : c₀ < S₁c) (h12 : S₁c < S₂c)
    (hsmall : lam < (S₂c - S₁c) / (S₂c - c₀)) :
    (∀ P, noTieProfit lam S₁c S₂c c₀ P ≤ noTieProfit lam S₁c S₂c c₀ S₂c) ∧
      noTieProfit lam S₁c S₂c c₀ S₁c < noTieProfit lam S₁c S₂c c₀ S₂c ∧
      0 < noTieProfit lam S₁c S₂c c₀ S₂c := by
  have hd : 0 < S₂c - c₀ := by linarith
  have hlt : lam * (S₂c - c₀) < S₂c - S₁c := by rwa [lt_div_iff₀ hd] at hsmall
  have hl1 : lam < 1 := by
    have : (S₂c - S₁c) / (S₂c - c₀) < 1 := by rw [div_lt_one hd]; linarith
    linarith
  obtain ⟨v1, v2⟩ := tiein_noTieProfit_values (lam := lam) (c₀ := c₀) h12
  have hlt2 : S₁c - c₀ < (1 - lam) * (S₂c - c₀) := by linarith
  have hpos : 0 < (1 - lam) * (S₂c - c₀) := mul_pos (by linarith) hd
  refine ⟨fun P => ?_, by rw [v1, v2]; exact hlt2, by rw [v2]; exact hpos⟩
  have hb := (claim_3_3_1_5_d (c₀ := c₀) hl1.le h12 P).1
  rw [v1, v2] at hb
  rw [v2]
  have : max (max (S₁c - c₀) ((1 - lam) * (S₂c - c₀))) 0 = (1 - lam) * (S₂c - c₀) := by
    rw [max_eq_right hlt2.le, max_eq_left hpos.le]
  linarith

/-- **Claim** (Tirole, §3.3.1.5, p. 147), "the price of the complementary good exceeds `c` under
a tie-in sale" (general model, both types served). Take `0 < c`, `lam < 1`, demands at all
prices in `[0, c]` with `D₁ ≤ D₂` there and `D₁(c) < D₂(c)`, `D₁`, `D₂` differentiable at `c`
and the envelope `S₁'(c) = −D₁(c)`. Then every marginal price `p ≥ 0` maximising the tie-in
profit `S₁(p) + (p − c)D(p) − c₀` over `p ≥ 0` satisfies `p > c`; if moreover `D₁(p) > 0` is a
demand at `p`, the basic good's price `S₁(p)` is below `S₁(c)`. -/
theorem claim_3_3_1_5_e {V : ℝ → ℝ} {θ₁ lam c₀ c d₁ d₂ p : ℝ} {D₁ D₂ : ℝ → ℝ} (hc : 0 < c)
    (hl1 : lam < 1) (hdem : ∀ r, 0 ≤ r → r ≤ c → IsTypeDemand V θ₁ r (D₁ r))
    (hmono : ∀ r, 0 ≤ r → r ≤ c → D₁ r ≤ D₂ r) (hgap : D₁ c < D₂ c)
    (hD₁ : HasDerivAt D₁ d₁ c) (hD₂ : HasDerivAt D₂ d₂ c)
    (hS : HasDerivAt (typeSurplus V θ₁ D₁) (-D₁ c) c)
    (hmax : IsMaxOn (fun r => tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ r) r)
      (Set.Ici 0) p) (hp0 : 0 ≤ p) :
    c < p ∧ (IsTypeDemand V θ₁ p (D₁ p) → 0 < D₁ p →
      typeSurplus V θ₁ D₁ p < typeSurplus V θ₁ D₁ c) := by
  rw [claim_3_3_1_5_b] at hmax
  have hc' : c < p := by
    by_contra hpc
    rw [not_lt] at hpc
    have hle : twoPartProfit V θ₁ lam D₁ D₂ c p ≤ twoPartProfit V θ₁ lam D₁ D₂ c c := by
      have hs := tt_surplus_le (hdem c hc.le le_rfl) (hdem p hp0 hpc)
      have hm := hmono p hp0 hpc
      unfold twoPartProfit twoTypeDemand typeSurplus
      have hcp : 0 ≤ c - p := sub_nonneg.2 hpc
      nlinarith [mul_nonneg (mul_nonneg hcp (sub_nonneg.2 hl1.le)) (sub_nonneg.2 hm)]
    have hmc : IsMaxOn (twoPartProfit V θ₁ lam D₁ D₂ c) (Set.Ici 0) c := by
      intro r hr
      exact (hmax hr).trans hle
    have hloc : IsLocalMax (twoPartProfit V θ₁ lam D₁ D₂ c) c :=
      hmc.isLocalMax (Ici_mem_nhds hc)
    have hd := (claim_3_3_1_4_f (lam := lam) hD₁ hD₂ hS).2.2
    have := hloc.hasDerivAt_eq_zero hd
    have : 0 < (1 - lam) * (D₂ c - D₁ c) := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨hc', fun hp hpos => ?_⟩
  have hs := tt_surplus_le (hdem c hc.le le_rfl) hp
  unfold typeSurplus
  nlinarith [mul_pos (sub_pos.2 hc') hpos]

/-- **Claim** (Tirole, §3.3.1.5, p. 147), example case of `claim_3_3_1_5_e`: with
`0 < c < θ₁ < θ₂`, `0 < lam < 1` and `c + θ < 2θ₁`, the optimal tie-in marginal price `p₃`
exceeds `c` and the basic good sells at `S₁(p₃) < S₁(c)`. -/
theorem claim_3_3_1_5_e_example {lam θ₁ θ₂ c c₀ : ℝ} (hc : 0 < c) (hc1 : c < θ₁)
    (h12 : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hboth : c + harmonicMean lam θ₁ θ₂ < 2 * θ₁) :
    IsMaxOn (fun r => tieInProfit lam (quadDemand θ₁) (quadDemand θ₂) c₀ c
      (typeSurplus quadV θ₁ (quadDemand θ₁) r) r) (Set.Ici 0) (twoPartPrice lam θ₁ θ₂ c) ∧
      c < twoPartPrice lam θ₁ θ₂ c ∧
      quadSurplus θ₁ (twoPartPrice lam θ₁ θ₂ c) < quadSurplus θ₁ c := by
  have h1 : 0 < θ₁ := hc.trans hc1
  have hb := harmonicMean_mem hl0 hl1 h1 h12
  have hθ : 0 < harmonicMean lam θ₁ θ₂ := h1.trans hb.1
  have h2θ : harmonicMean lam θ₁ θ₂ < 2 * θ₁ := by linarith
  have hmax : IsMaxOn (fun r => tieInProfit lam (quadDemand θ₁) (quadDemand θ₂) c₀ c
      (typeSurplus quadV θ₁ (quadDemand θ₁) r) r) (Set.Ici 0) (twoPartPrice lam θ₁ θ₂ c) := by
    rw [claim_3_3_1_5_b]
    intro r _
    exact claim_3_3_1_3_d h1 hθ h2θ r
  have hpr := claim_3_3_1_4_c hc hc1 h12 hl0 hl1 hboth
  have hp1 : twoPartPrice lam θ₁ θ₂ c < θ₁ := hpr.2.1.trans hpr.2.2.1
  have hgap : quadDemand θ₁ c < quadDemand θ₂ c := by
    have : c / θ₂ < c / θ₁ := div_lt_div_of_pos_left hc h1 h12
    unfold quadDemand; linarith
  have he := claim_3_3_1_5_e (V := quadV) (θ₁ := θ₁) (lam := lam) (c₀ := c₀) hc hl1
    (fun r _ hr => (claim_3_3_1_d h1 (hr.trans hc1.le)).1)
    (fun r hr _ => by
      have : r / θ₂ ≤ r / θ₁ := div_le_div_of_nonneg_left hr h1 h12.le
      unfold quadDemand; linarith)
    hgap (tpt_quadDemand_deriv θ₁ c) (tpt_quadDemand_deriv θ₂ c) (tpt_quadSurplus_deriv h1 c)
    hmax (hc.trans hpr.1).le
  refine ⟨hmax, he.1, ?_⟩
  have := he.2 (claim_3_3_1_d h1 hp1.le).1 (by
    unfold quadDemand; rw [sub_pos, div_lt_one h1]; exact hp1)
  rwa [claim_3_3_1_e h1, claim_3_3_1_e h1] at this

/-- **Claim** (Tirole, §3.3.1.5, p. 147), "the tie-in sale reduces welfare if the manufacturer
serves both types" (general model, `S₁(c) ≤ S₂(c)`, demands at every `r ≥ c`). Without a tie-in
(price `S₁(c)`, both buy) social surplus is `lam S₁(c) + (1 − lam)S₂(c) − c₀`, the first best:
no allocation of the complement does better. Under a tie-in with marginal price `p ≥ c` and
both types buying, social surplus is `lam S₁(p) + (1 − lam)S₂(p) + (p − c)D(p) − c₀`, which is
no larger. -/
theorem claim_3_3_1_5_f {V : ℝ → ℝ} {θ₁ θ₂ lam c c₀ p : ℝ} {D₁ D₂ : ℝ → ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hD₁ : ∀ r, c ≤ r → IsTypeDemand V θ₁ r (D₁ r))
    (hD₂ : ∀ r, c ≤ r → IsTypeDemand V θ₂ r (D₂ r)) (hp : c ≤ p)
    (hS12 : typeSurplus V θ₁ D₁ c ≤ typeSurplus V θ₂ D₂ c) :
    noTieWelfare lam (typeSurplus V θ₁ D₁ c) (typeSurplus V θ₂ D₂ c) c₀
        (typeSurplus V θ₁ D₁ c) =
      lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀ ∧
      (∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → twoTypeWelfare V θ₁ θ₂ lam c y₁ y₂ - c₀ ≤
        lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀) ∧
      twoTypeWelfare V θ₁ θ₂ lam c (D₁ p) (D₂ p) - c₀ =
        lam * typeSurplus V θ₁ D₁ p + (1 - lam) * typeSurplus V θ₂ D₂ p +
          (p - c) * twoTypeDemand lam D₁ D₂ p - c₀ ∧
      twoTypeWelfare V θ₁ θ₂ lam c (D₁ p) (D₂ p) - c₀ ≤
        noTieWelfare lam (typeSurplus V θ₁ D₁ c) (typeSurplus V θ₂ D₂ c) c₀
          (typeSurplus V θ₁ D₁ c) := by
  have hW : noTieWelfare lam (typeSurplus V θ₁ D₁ c) (typeSurplus V θ₂ D₂ c) c₀
      (typeSurplus V θ₁ D₁ c) =
      lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀ := by
    unfold noTieWelfare; simp only [le_refl, hS12, ↓reduceIte]; ring
  have hfb : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → twoTypeWelfare V θ₁ θ₂ lam c y₁ y₂ - c₀ ≤
      lam * typeSurplus V θ₁ D₁ c + (1 - lam) * typeSurplus V θ₂ D₂ c - c₀ := by
    intro y₁ y₂ hy₁ hy₂
    have h := claim_3_3_1_1_d hl0 hl1 (hD₁ c le_rfl) (hD₂ c le_rfl)
    have := h.1 y₁ y₂ hy₁ hy₂
    rw [h.2] at this
    unfold perfectDiscProfit at this
    linarith
  refine ⟨hW, hfb, ?_, ?_⟩
  · unfold twoTypeWelfare typeSurplus typeNetSurplus twoTypeDemand; ring
  · rw [hW]; exact hfb _ _ (hD₁ p hp).1 (hD₂ p hp).1

/-- **Claim** (Tirole, §3.3.1.5, p. 147), example case of `claim_3_3_1_5_f` with strict
inequality: for `0 ≤ c < θ₁ < θ₂`, `0 < lam < 1` and a tie-in marginal price `p ≠ c`, the
social surplus `lam(θ₁V(D₁(p)) − cD₁(p)) + (1 − lam)(θ₂V(D₂(p)) − cD₂(p)) − c₀` is strictly
below the no-tie-in surplus `lam S₁(c) + (1 − lam)S₂(c) − c₀`. -/
theorem claim_3_3_1_5_f_example {lam θ₁ θ₂ c c₀ p : ℝ} (hc : 0 ≤ c) (hc1 : c < θ₁)
    (h12 : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1) (hp : p ≠ c) :
    twoTypeWelfare quadV θ₁ θ₂ lam c (quadDemand θ₁ p) (quadDemand θ₂ p) - c₀ <
      noTieWelfare lam (quadSurplus θ₁ c) (quadSurplus θ₂ c) c₀ (quadSurplus θ₁ c) := by
  have h1 : 0 < θ₁ := lt_of_le_of_lt hc hc1
  have h2 : 0 < θ₂ := h1.trans h12
  have hS := claim_3_3_1_1_b hc hc1 h12
  have hW : noTieWelfare lam (quadSurplus θ₁ c) (quadSurplus θ₂ c) c₀ (quadSurplus θ₁ c) =
      lam * quadSurplus θ₁ c + (1 - lam) * quadSurplus θ₂ c - c₀ := by
    unfold noTieWelfare; simp only [le_refl, hS.le, ↓reduceIte]; ring
  rw [hW]
  unfold twoTypeWelfare
  rw [tpt_quad_welfare_eq h1, tpt_quad_welfare_eq h2]
  unfold quadSurplus
  have hpc : 0 < (p - c) ^ 2 := by
    have : p - c ≠ 0 := sub_ne_zero.2 hp
    positivity
  have a : 0 < lam * ((p - c) ^ 2 / (2 * θ₁)) := by positivity
  have b : 0 < (1 - lam) * ((p - c) ^ 2 / (2 * θ₂)) := mul_pos (by linarith) (by positivity)
  have e : lam * (((θ₁ - c) ^ 2 - (p - c) ^ 2) / (2 * θ₁)) +
      (1 - lam) * (((θ₂ - c) ^ 2 - (p - c) ^ 2) / (2 * θ₂)) =
      lam * ((θ₁ - c) ^ 2 / (2 * θ₁)) + (1 - lam) * ((θ₂ - c) ^ 2 / (2 * θ₂)) -
        (lam * ((p - c) ^ 2 / (2 * θ₁)) + (1 - lam) * ((p - c) ^ 2 / (2 * θ₂))) := by ring
  rw [e]
  have e2 : lam * ((θ₁ - c) ^ 2 / (2 * θ₁)) = lam * (θ₁ - c) ^ 2 / (2 * θ₁) := by ring
  have e3 : (1 - lam) * ((θ₂ - c) ^ 2 / (2 * θ₂)) = (1 - lam) * (θ₂ - c) ^ 2 / (2 * θ₂) := by
    ring
  linarith

/-- **Footnote 26** (Tirole, p. 147). Without a tie-in, serving both types at `S₁(c)`: the
manufacturer's profit `S₁(c) − c₀`, the type-`θ₁` net surplus `0` and the type-`θ₂` net
surplus `S₂(c) − S₁(c)` add up to `S₁(c) − c₀ + (1 − lam)[S₂(c) − S₁(c)] =
lam S₁(c) + (1 − lam)S₂(c) − c₀`, the social surplus (when `S₁(c) ≤ S₂(c)`). -/
theorem footnote_3_26 {lam S₁c S₂c c₀ : ℝ} (h12 : S₁c ≤ S₂c) :
    noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ ∧
      noTieProfit lam S₁c S₂c c₀ S₁c + lam * (S₁c - S₁c) + (1 - lam) * (S₂c - S₁c) =
        noTieWelfare lam S₁c S₂c c₀ S₁c ∧
      S₁c - c₀ + (1 - lam) * (S₂c - S₁c) = lam * S₁c + (1 - lam) * S₂c - c₀ := by
  have hP : noTieProfit lam S₁c S₂c c₀ S₁c = S₁c - c₀ := by
    unfold noTieProfit; simp only [le_refl, h12, ↓reduceIte]; ring
  refine ⟨hP, ?_, by ring⟩
  rw [hP]; unfold noTieWelfare; simp only [le_refl, h12, ↓reduceIte]; ring

/-- Under a tie-in, serving only type `θ₂` (fee `A ≤ S₂(p)`, `q_p` a demand at `p`, `q_c` at
`c`) earns at most `(1 − lam)(S₂(c) − c₀)`, attained at `p = c`, `A = S₂(c)`. -/
theorem tiein_highOnly_le {V : ℝ → ℝ} {θ lam c c₀ p A qc qp : ℝ} (hl1 : lam ≤ 1)
    (hc : IsTypeDemand V θ c qc) (hp : IsTypeDemand V θ p qp)
    (hA : A ≤ typeNetSurplus V θ p qp) :
    (1 - lam) * (A - c₀ + (p - c) * qp) ≤ (1 - lam) * (typeNetSurplus V θ c qc - c₀) := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hl1)
  have := hc.2 qp hp.1
  unfold typeNetSurplus at *
  linarith

/-- **Claim** (Tirole, §3.3.1.5, p. 148), the caveat made precise: "the prohibition of a
tie-in sale makes it more likely that the manufacturer serves only the high-demand consumers".
If serving both without a tie-in is optimal, `(1 − lam)(S₂(c) − c₀) ≤ S₁(c) − c₀`, then under a
tie-in serving both (already at the marginal price `c`, earning `S₁(c) − c₀`) beats every
tie-in serving type `θ₂` alone (general model). The converse fails (Exercise 3.5(ii)). -/
theorem claim_3_3_1_5_g {V : ℝ → ℝ} {θ₁ θ₂ lam c c₀ p A qp : ℝ} {D₁ D₂ : ℝ → ℝ}
    (hl1 : lam ≤ 1) (hc : IsTypeDemand V θ₂ c (D₂ c)) (hp : IsTypeDemand V θ₂ p qp)
    (hA : A ≤ typeNetSurplus V θ₂ p qp)
    (hboth : (1 - lam) * (typeSurplus V θ₂ D₂ c - c₀) ≤ typeSurplus V θ₁ D₁ c - c₀) :
    tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ c) c = typeSurplus V θ₁ D₁ c - c₀ ∧
      (1 - lam) * (A - c₀ + (p - c) * qp) ≤
        tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ c) c := by
  have e : tieInProfit lam D₁ D₂ c₀ c (typeSurplus V θ₁ D₁ c) c = typeSurplus V θ₁ D₁ c - c₀ := by
    unfold tieInProfit; ring
  refine ⟨e, ?_⟩
  rw [e]
  have := tiein_highOnly_le (c₀ := c₀) hl1 hc hp hA
  change _ ≤ (1 - lam) * (typeSurplus V θ₂ D₂ c - c₀) at this
  linarith

/-! ### Exercise 3.5 -/

/-- Exercise 3.5 with `c₀ = 0` (for `lam < 1`, `0 < S₁(c) < S₂(c)`): the profit-maximising
basic-good prices without a tie-in are exactly `S₁(c)` when `(1 − lam)S₂(c) ≤ S₁(c)` and
`S₂(c)` when `S₁(c) ≤ (1 − lam)S₂(c)`. -/
theorem tiein_noTie_isMaxOn_iff {lam S₁c S₂c P : ℝ} (hl1 : lam < 1) (h0 : 0 < S₁c)
    (h12 : S₁c < S₂c) :
    IsMaxOn (noTieProfit lam S₁c S₂c 0) Set.univ P ↔
      (P = S₁c ∧ (1 - lam) * S₂c ≤ S₁c) ∨ (P = S₂c ∧ S₁c ≤ (1 - lam) * S₂c) := by
  obtain ⟨v1, v2⟩ := tiein_noTieProfit_values (lam := lam) (c₀ := 0) h12
  rw [sub_zero] at v1 v2
  have hl1' : 0 < 1 - lam := sub_pos.2 hl1
  constructor
  · intro hmax
    have m1 : noTieProfit lam S₁c S₂c 0 S₁c ≤ noTieProfit lam S₁c S₂c 0 P := hmax (Set.mem_univ _)
    have m2 : noTieProfit lam S₁c S₂c 0 S₂c ≤ noTieProfit lam S₁c S₂c 0 P := hmax (Set.mem_univ _)
    rw [v1] at m1; rw [v2] at m2
    rcases le_or_gt P S₁c with h1 | h1
    · have : noTieProfit lam S₁c S₂c 0 P = P := by
        unfold noTieProfit; simp only [h1, h1.trans h12.le, ↓reduceIte]; ring
      rw [this] at m1 m2
      left; exact ⟨le_antisymm h1 m1, by linarith⟩
    · rcases le_or_gt P S₂c with h2 | h2
      · have : noTieProfit lam S₁c S₂c 0 P = (1 - lam) * P := by
          unfold noTieProfit; simp only [not_le.2 h1, h2, ↓reduceIte]; ring
        rw [this] at m1 m2
        have hP : P = S₂c := le_antisymm h2 (le_of_mul_le_mul_left m2 hl1')
        right
        refine ⟨hP, ?_⟩
        rw [← hP]; exact m1
      · have : noTieProfit lam S₁c S₂c 0 P = 0 := by
          unfold noTieProfit; simp only [not_le.2 h1, not_le.2 h2, ↓reduceIte]; ring
        rw [this] at m1; linarith
  · intro h y _
    have hb := (claim_3_3_1_5_d (lam := lam) (c₀ := 0) hl1.le h12 y).1
    rw [v1, v2] at hb
    rcases h with ⟨hP, h⟩ | ⟨hP, h⟩
    · rw [hP, v1]; rwa [max_eq_left h, max_eq_left h0.le] at hb
    · have hpos : 0 ≤ (1 - lam) * S₂c := mul_nonneg hl1'.le (h0.trans h12).le
      rw [hP, v2]; rwa [max_eq_right h, max_eq_left hpos] at hb

/-- **Exercise 3.5(i)** (Tirole, p. 148; Answers p. 164), `c₀ = 0`, `lam < 1`,
`0 < S₁(c) < S₂(c)`. When tie-ins are prohibited the monopolist either sells to both types
(profit `S₁(c)`) or to the high types only (profit `(1 − lam)S₂(c)`). At any optimal price `P`
the social surplus is `(1 − lam)S₂(c)` if `(1 − lam)S₂(c) > S₁(c)`, and
`lam S₁(c) + (1 − lam)S₂(c)` if `(1 − lam)S₂(c) < S₁(c)`. In the tie `(1 − lam)S₂(c) = S₁(c)`
both prices are optimal: the surplus is `(1 − lam)S₂(c)` exactly when the monopolist serves only
the high types (the printed "`≥`" presumes that tie-break). -/
theorem exercise_3_5_i {lam S₁c S₂c P : ℝ} (hl1 : lam < 1) (h0 : 0 < S₁c) (h12 : S₁c < S₂c)
    (hmax : IsMaxOn (noTieProfit lam S₁c S₂c 0) Set.univ P) :
    (S₁c < (1 - lam) * S₂c → noTieWelfare lam S₁c S₂c 0 P = (1 - lam) * S₂c) ∧
      ((1 - lam) * S₂c < S₁c →
        noTieWelfare lam S₁c S₂c 0 P = lam * S₁c + (1 - lam) * S₂c) ∧
      (S₁c = (1 - lam) * S₂c →
        (P = S₂c ∧ noTieWelfare lam S₁c S₂c 0 P = (1 - lam) * S₂c) ∨
          (P = S₁c ∧ noTieWelfare lam S₁c S₂c 0 P = lam * S₁c + (1 - lam) * S₂c)) := by
  have w1 : noTieWelfare lam S₁c S₂c 0 S₁c = lam * S₁c + (1 - lam) * S₂c := by
    unfold noTieWelfare; simp only [le_refl, h12.le, ↓reduceIte]; ring
  have w2 : noTieWelfare lam S₁c S₂c 0 S₂c = (1 - lam) * S₂c := by
    unfold noTieWelfare; simp only [le_refl, not_le.2 h12, ↓reduceIte]; ring
  have hc := (tiein_noTie_isMaxOn_iff hl1 h0 h12).1 hmax
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hc with ⟨_, h'⟩ | ⟨rfl, _⟩
    · linarith
    · exact w2
  · rcases hc with ⟨rfl, _⟩ | ⟨_, h'⟩
    · exact w1
    · linarith
  · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨rfl, w1⟩
    · exact Or.inl ⟨rfl, w2⟩

/-- The harmonic mean at the numbers of Exercise 3.5(ii): `θ = 16/7`. -/
theorem tiein_ex35_harmonicMean : harmonicMean (5 / 8) 2 3 = 16 / 7 := by
  norm_num [harmonicMean]

/-- The two-part objective at the numbers of Exercise 3.5(ii):
`S₁(p) + (p − 1)(1 − 7p/16)`. -/
theorem tiein_ex35_twoPart (p : ℝ) :
    twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 p =
      quadSurplus 2 p + (p - 1) * quadDemand (16 / 7) p := by
  rw [tpt_twoPart_quad_eq (by norm_num), tiein_ex35_harmonicMean]

/-- The tie-in social surplus at the numbers of Exercise 3.5(ii) and `p = 7/6`. -/
theorem tiein_ex35_tieInWelfare :
    twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) =
      461 / 1152 := by
  norm_num [twoTypeWelfare, quadV, quadDemand]

/-- **Exercise 3.5(ii)** (Tirole, p. 148; Answers p. 164), `c₀ = 0`, `c = 1`, `θ₁ = 2`,
`θ₂ = 3`, `lam = 5/8`, `Dᵢ(p) = 1 − p/θᵢ`. Without tie-ins: `S₁(c) = 1/4`, `S₂(c) = 2/3`, and
`S₁(c) = (1 − lam)S₂(c)` holds with equality, so both `P = 1/4` and `P = 2/3` are optimal;
serving the high types only (`P = 2/3`) gives social surplus `1/4`. With tie-ins: the optimal
marginal price is `p₃ = 7/6`, serving both earns `49/192`, more than the at most `1/4` from
serving type `θ₂` alone (any fee `A ≤ S₂(p)`), and social surplus is `461/1152 > 1/4`. So
prohibiting tie-ins decreases welfare when the indifferent monopolist serves the high types
only (the Answers' tie-break); see `exercise_3_5_ii_tiebreak` for the other one. -/
theorem exercise_3_5_ii :
    quadSurplus 2 1 = 1 / 4 ∧ quadSurplus 3 1 = 2 / 3 ∧
      quadSurplus 2 1 = (1 - 5 / 8) * quadSurplus 3 1 ∧
      (∀ P, IsMaxOn (noTieProfit (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0) Set.univ P ↔
        P = 1 / 4 ∨ P = 2 / 3) ∧
      noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (2 / 3) = 1 / 4 ∧
      twoPartPrice (5 / 8) 2 3 1 = 7 / 6 ∧
      (∀ p, twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 p ≤
        twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6)) ∧
      twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6) = 49 / 192 ∧
      (∀ p A, A ≤ typeNetSurplus quadV 3 p (quadDemandCut 3 p) →
        (1 - 5 / 8) * (A - 0 + (p - 1) * quadDemandCut 3 p) ≤ 1 / 4) ∧
      (1 / 4 : ℝ) < 49 / 192 ∧
      twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) =
        461 / 1152 ∧
      noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (2 / 3) <
        twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) := by
  have s1 : quadSurplus 2 1 = 1 / 4 := by norm_num [quadSurplus]
  have s2 : quadSurplus 3 1 = 2 / 3 := by norm_num [quadSurplus]
  have w : noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (2 / 3) = 1 / 4 := by
    rw [s1, s2]; norm_num [noTieWelfare]
  have hp3 : twoPartPrice (5 / 8) 2 3 1 = 7 / 6 := by
    unfold twoPartPrice; rw [tiein_ex35_harmonicMean]; norm_num
  have hprof : twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6) =
      49 / 192 := by
    rw [tiein_ex35_twoPart]; norm_num [quadSurplus, quadDemand]
  refine ⟨s1, s2, by rw [s1, s2]; norm_num, fun P => ?_, w, hp3, fun p => ?_, hprof,
    fun p A hA => ?_, by norm_num, tiein_ex35_tieInWelfare, by
      rw [w, tiein_ex35_tieInWelfare]; norm_num⟩
  · rw [tiein_noTie_isMaxOn_iff (by norm_num) (by rw [s1]; norm_num)
      (by rw [s1, s2]; norm_num), s1, s2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨h, by norm_num⟩
      · exact Or.inr ⟨h, by norm_num⟩
  · rw [← hp3]
    exact claim_3_3_1_3_d (by norm_num) (by rw [tiein_ex35_harmonicMean]; norm_num)
      (by rw [tiein_ex35_harmonicMean]; norm_num) p
  · have h3 : (0 : ℝ) < 3 := by norm_num
    have hb := tiein_highOnly_le (lam := 5 / 8) (c := 1) (c₀ := 0) (by norm_num)
      (quadDemandCut_isTypeDemand h3 1) (quadDemandCut_isTypeDemand h3 p) hA
    have hc : quadDemandCut 3 1 = quadDemand 3 1 :=
      max_eq_right (claim_3_3_1_d h3 (by norm_num)).1.1
    have hS : typeNetSurplus quadV 3 1 (quadDemandCut 3 1) = 2 / 3 := by
      rw [hc]; have := claim_3_3_1_e h3 1; unfold typeSurplus at this; rw [this, s2]
    rw [hS] at hb
    linarith

/-- **Exercise 3.5(ii)**, the other tie-break (Tirole, p. 148; correction). At the exercise's
numbers the monopolist is indifferent without tie-ins; if he then serves both types
(`P = S₁(c) = 1/4`, also optimal by `exercise_3_5_ii`) the social surplus is the first best
`lam S₁(c) + (1 − lam)S₂(c) = 13/32`, which exceeds the tie-in surplus `461/1152`: prohibiting
tie-ins then increases welfare. -/
theorem exercise_3_5_ii_tiebreak :
    IsMaxOn (noTieProfit (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0) Set.univ (1 / 4) ∧
      noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (1 / 4) = 13 / 32 ∧
      twoTypeWelfare quadV 2 3 (5 / 8) 1 (quadDemand 2 (7 / 6)) (quadDemand 3 (7 / 6)) <
        noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (1 / 4) := by
  have s1 : quadSurplus 2 1 = 1 / 4 := by norm_num [quadSurplus]
  have s2 : quadSurplus 3 1 = 2 / 3 := by norm_num [quadSurplus]
  have w : noTieWelfare (5 / 8) (quadSurplus 2 1) (quadSurplus 3 1) 0 (1 / 4) = 13 / 32 := by
    rw [s1, s2]; norm_num [noTieWelfare]
  refine ⟨(exercise_3_5_ii.2.2.2.1 (1 / 4)).2 (Or.inl rfl), w, ?_⟩
  rw [w, tiein_ex35_tieInWelfare]; norm_num

/-- **Exercise 3.5(ii)**, the Answers' price (Tirole, p. 164; correction). The Answers call the
optimal two-part price "`p = 7/8`"; it is `p₃ = c/(2 − θ/θ₁) = 7/6`. The printed value is below
`c = 1` and earns strictly less, `245/1024 < 49/192`. -/
theorem exercise_3_5_answer_price :
    twoPartPrice (5 / 8) 2 3 1 = 7 / 6 ∧ twoPartPrice (5 / 8) 2 3 1 ≠ 7 / 8 ∧ (7 / 8 : ℝ) < 1 ∧
      twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 8) = 245 / 1024 ∧
      twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 8) <
        twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 6) := by
  have hp3 := exercise_3_5_ii.2.2.2.2.2.1
  have h78 : twoPartProfit quadV 2 (5 / 8) (quadDemand 2) (quadDemand 3) 1 (7 / 8) =
      245 / 1024 := by
    rw [tiein_ex35_twoPart]; norm_num [quadSurplus, quadDemand]
  refine ⟨hp3, by rw [hp3]; norm_num, by norm_num, h78, ?_⟩
  rw [h78, exercise_3_5_ii.2.2.2.2.2.2.2.1]; norm_num

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fully nonlinear tariffs with two types

Tirole, §3.3.2 (pp. 148-149), §3.3.2.1 (p. 149) and the Supplementary Section §3.5.1, §3.5.1.1
(pp. 153-154). The consumer model is `TIOPriceDiscrimination.TwoTypeModel`.

A monopolist offers two bundles `(q₁, T₁)`, `(q₂, T₂)`; type `θ` gets `θV(q) − T` (`ntUtil`),
the profit is `Πᵐ = lam(T₁ − cq₁) + (1 − lam)(T₂ − cq₂)` (`ntProfit`). A menu is feasible
(`NTFeasible`) if quantities are nonnegative and both individual rationality constraints (3.3)
and both incentive compatibility constraints (3.4) hold; `IsNTOptimal` is profit maximisation over
feasible menus. The reduced problem is `ntReduced`; `IsNTReducedSolution` its solutions. The low
type's distorted taste is `θ₁' = θ₁ − ((1 − lam)/lam)(θ₂ − θ₁)` (`ntVirtualTaste`) and (3.5)'s
right-hand side is `ntLowPrice`.

Proved:
* The two-type optimum. `claim_3_5_1_1_b`: at every optimal menu `T₁ = θ₁V(q₁)` and
  `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)`; `claim_3_5_1_1_c`: the rent `(θ₂ − θ₁)V(q₁)`;
  `claim_3_5_1_1_d`: a solution of the reduced problem gives an optimal menu (so the omitted
  constraints hold, `claim_3_5_1_1_g`); `claim_3_5_1_1_e`: conversely every optimal menu solves
  the reduced problem; `eq_3_3`, `eq_3_4`, `eq_3_5`, `eq_3_5_foc`, `eq_3_6`, `eq_3_6_foc`;
  `claim_3_5_1_1_f`: `q₂` socially optimal, `θ₁V'(q₁) > c`, `q₁ < D₁(c)`, `q₁ < q₂`;
  `claim_3_5_1_1_a`: serving both types forces `lam > (θ₂ − θ₁)/θ₂`.
* §3.3.2: `footnote_3_28` (sorting), `claim_3_3_2_a` (no personal-arbitrage constraint binds
  under a two-part tariff), `claim_3_3_2_b` and `footnote_3_29` (the bundle `C₂` improves on the
  two-part tariff), `claim_3_3_2_c` (tangency: `q₂ = D₂(c)`), Conclusions 1-3
  (`claim_3_3_2_d`, `claim_3_3_2_e`, `claim_3_3_2_f`, the last with uniqueness of `D₂(c)` through
  MWG's `oc_argmax_unique`), `footnote_3_31`.
* §3.3.2.1: linear pricing is a special nonlinear tariff, so the monopolist is weakly worse off
  (`claim_3_3_2_1_a`, `claim_3_3_2_1_b`).
* Upward-binding individual rationality (p. 154): `claim_3_5_1_1_h`, `footnote_3_46`, and
  `claim_3_5_1_1_i` (with a superior substitute, the lowest type's constraint no longer suffices).
* The quadratic example in closed form (`nt_quad_optimum`, `claim_3_5_1_1_a_example`,
  `nt_quad_instance`).

Departures (docs/corrections.md): the printed `θ₂V(q₁) − T₁ > 0` holds only weakly in general
(`eq_3_3`, `eq_3_3_counterexample`); "`θ₁V'(q₁) > c`" and "`q₂ > q₁`" need `c > 0`, `lam < 1` and
`q₁ > 0`; the optimum is characterised through the reduced problem's solution (whose existence is
a hypothesis), with `V(q₁) ≥ 0` in place of `V' > 0`.
-/

namespace TIO.PriceDiscrimination

/-! ### The model (§3.5.1, p. 153) -/

/-- Type `θ`'s net utility `θV(q) − T` from the bundle `(q, T)` (Tirole, §3.5.1, p. 153). -/
def ntUtil (V : ℝ → ℝ) (θ q T : ℝ) : ℝ := θ * V q - T

/-- The monopolist's profit `Πᵐ = lam(T₁ − cq₁) + (1 − lam)(T₂ − cq₂)` (Tirole, p. 153). -/
def ntProfit (lam c q₁ T₁ q₂ T₂ : ℝ) : ℝ := lam * (T₁ - c * q₁) + (1 - lam) * (T₂ - c * q₂)

/-- A feasible menu (Tirole, p. 153): `qᵢ ≥ 0`, the individual rationality constraints
`θᵢV(qᵢ) − Tᵢ ≥ 0` ((3.3) for `θ₁`) and the incentive compatibility constraints ((3.4) for `θ₂`,
and the one for `θ₁`). -/
def NTFeasible (V : ℝ → ℝ) (θ₁ θ₂ q₁ T₁ q₂ T₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ ntUtil V θ₁ q₁ T₁ ∧ 0 ≤ ntUtil V θ₂ q₂ T₂ ∧
    ntUtil V θ₂ q₁ T₁ ≤ ntUtil V θ₂ q₂ T₂ ∧ ntUtil V θ₁ q₂ T₂ ≤ ntUtil V θ₁ q₁ T₁

/-- An optimal nonlinear tariff (Tirole, pp. 149, 153): a feasible menu maximising `Πᵐ` over
all feasible menus. -/
def IsNTOptimal (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ) : Prop :=
  NTFeasible V θ₁ θ₂ q₁ T₁ q₂ T₂ ∧ ∀ x₁ S₁ x₂ S₂, NTFeasible V θ₁ θ₂ x₁ S₁ x₂ S₂ →
    ntProfit lam c x₁ S₁ x₂ S₂ ≤ ntProfit lam c q₁ T₁ q₂ T₂

/-- The high type's tariff `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` (Tirole, p. 153). -/
def ntHighTariff (V : ℝ → ℝ) (θ₁ θ₂ q₁ q₂ : ℝ) : ℝ := θ₂ * V q₂ - (θ₂ - θ₁) * V q₁

/-- The reduced objective `lam[θ₁V(q₁) − cq₁] + (1 − lam)[θ₂V(q₂) − cq₂ − (θ₂ − θ₁)V(q₁)]`
(Tirole, p. 154). -/
def ntReduced (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) : ℝ :=
  lam * (θ₁ * V q₁ - c * q₁) + (1 - lam) * (θ₂ * V q₂ - c * q₂ - (θ₂ - θ₁) * V q₁)

/-- `(q₁, q₂)` solves the reduced (unconstrained) problem over `q₁, q₂ ≥ 0` (Tirole, p. 154). -/
def IsNTReducedSolution (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ ∀ x y, 0 ≤ x → 0 ≤ y →
    ntReduced V θ₁ θ₂ lam c x y ≤ ntReduced V θ₁ θ₂ lam c q₁ q₂

/-- The low type's distorted ("virtual") taste `θ₁ − ((1 − lam)/lam)(θ₂ − θ₁)`. -/
noncomputable def ntVirtualTaste (lam θ₁ θ₂ : ℝ) : ℝ := θ₁ - (1 - lam) / lam * (θ₂ - θ₁)

/-- The right-hand side of (3.5), `c/(1 − ((1 − lam)/lam)(θ₂ − θ₁)/θ₁)` (Tirole, p. 154). -/
noncomputable def ntLowPrice (lam θ₁ θ₂ c : ℝ) : ℝ := c / (1 - (1 - lam) / lam * (θ₂ - θ₁) / θ₁)

/-- The tariff of the bundle `C₂ = (q, T)` on type `θ₂`'s indifference curve through
`B₁ = (q₁, T₁)` (Tirole, p. 148, Figure 3.6). -/
def ntC2Tariff (V : ℝ → ℝ) (θ₂ q₁ T₁ q : ℝ) : ℝ := θ₂ * V q - θ₂ * V q₁ + T₁

/-! ### General lemmas -/

/-- Bridge to MWG Ch 23: `q` is a demand iff it maximises the net surplus over `q ≥ 0` in the
sense of MWG's `OCArgmax`. -/
theorem nt_isTypeDemand_iff_ocArgmax {V : ℝ → ℝ} {θ p q : ℝ} :
    IsTypeDemand V θ p q ↔ MWG.MechanismDesign.OCArgmax (typeNetSurplus V θ p) q := Iff.rfl

/-- Adding the two incentive constraints: `(θ₂ − θ₁)(V(q₂) − V(q₁)) ≥ 0`. -/
theorem nt_ic_sum {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ q₂ T₂ : ℝ}
    (h2 : ntUtil V θ₂ q₁ T₁ ≤ ntUtil V θ₂ q₂ T₂) (h1 : ntUtil V θ₁ q₂ T₂ ≤ ntUtil V θ₁ q₁ T₁) :
    0 ≤ (θ₂ - θ₁) * (V q₂ - V q₁) := by
  unfold ntUtil at h1 h2
  nlinarith

/-- Rescaling tastes and prices by `κ > 0` leaves demands unchanged. -/
theorem nt_isTypeDemand_smul {V : ℝ → ℝ} {θ p q κ : ℝ} (hκ : 0 < κ) :
    IsTypeDemand V θ p q ↔ IsTypeDemand V (κ * θ) (κ * p) q := by
  have e : ∀ y, typeNetSurplus V (κ * θ) (κ * p) y = κ * typeNetSurplus V θ p y := by
    intro y; unfold typeNetSurplus; ring
  unfold IsTypeDemand
  simp only [e, mul_le_mul_iff_of_pos_left hκ]

/-- A demand of type `θ` at `p` is a demand of type `θ'` at `(θ'/θ)p`. -/
theorem nt_demand_rescale {V : ℝ → ℝ} {θ θ' p q : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ')
    (h : IsTypeDemand V θ p q) : IsTypeDemand V θ' (θ' / θ * p) q := by
  have h1 := (nt_isTypeDemand_smul (κ := θ' / θ) (div_pos hθ' hθ)).1 h
  have e : θ' / θ * θ = θ' := by field_simp
  rwa [e] at h1

/-- A bundle that is not a demand is strictly worse than a demand. -/
theorem nt_lt_of_not_demand {V : ℝ → ℝ} {θ p q q' : ℝ} (h : IsTypeDemand V θ p q) (hq' : 0 ≤ q')
    (hn : ¬ IsTypeDemand V θ p q') : typeNetSurplus V θ p q' < typeNetSurplus V θ p q :=
  lt_of_not_ge fun hge => hn ⟨hq', fun y hy => (h.2 y hy).trans hge⟩

/-- First-order condition: a positive demand `q` at `p` has `θV'(q) = p`. -/
theorem nt_demand_foc {V : ℝ → ℝ} {θ p q v : ℝ} (hv : HasDerivAt V v q) (hq : 0 < q)
    (h : IsTypeDemand V θ p q) : θ * v = p := by
  have hmax : IsLocalMax (fun y => θ * V y - p * y) q := by
    filter_upwards [Ioi_mem_nhds hq] with y hy
    exact h.2 y (le_of_lt hy)
  have hd : HasDerivAt (fun y => θ * V y - p * y) (θ * v - p * 1) q :=
    (hv.const_mul θ).sub ((hasDerivAt_id q).const_mul p)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- A positive demand of type `θ` at `p ≠ 0` (with `V` differentiable there) is not a demand of
another type `θ' ≠ θ` at the same price. -/
theorem nt_not_demand_of_taste_ne {V : ℝ → ℝ} {θ θ' p q : ℝ} (hV : DifferentiableAt ℝ V q)
    (hq : 0 < q) (hθ : 0 < θ) (hθ' : 0 < θ') (hne : θ ≠ θ') (hp : p ≠ 0)
    (h : IsTypeDemand V θ p q) : ¬ IsTypeDemand V θ' p q := by
  intro h'
  refine tt_demand_not_max_of_ne hV hq h ?_ (nt_demand_rescale hθ' hθ h')
  intro heq
  have h1 : θ / θ' = 1 := mul_right_cancel₀ hp (heq.trans (one_mul p).symm)
  rw [div_eq_one_iff_eq hθ'.ne'] at h1
  exact hne h1

/-- The low type's reduced objective is `lam` times the net surplus of the virtual taste. -/
theorem nt_lowObjective_eq {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} (hl : lam ≠ 0) (q : ℝ) :
    lam * (θ₁ * V q - c * q) - (1 - lam) * ((θ₂ - θ₁) * V q) =
      lam * typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c q := by
  have h : lam * ((1 - lam) / lam) = 1 - lam := by field_simp
  unfold typeNetSurplus ntVirtualTaste
  linear_combination (θ₂ - θ₁) * V q * h

/-- The reduced objective splits as `lam S(θ₁', q₁) + (1 − lam) S(θ₂, q₂)` (net surpluses at
the price `c`). -/
theorem nt_reduced_eq {V : ℝ → ℝ} {θ₁ θ₂ lam c : ℝ} (hl : lam ≠ 0) (x y : ℝ) :
    ntReduced V θ₁ θ₂ lam c x y = lam * typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c x +
      (1 - lam) * typeNetSurplus V θ₂ c y := by
  rw [← nt_lowObjective_eq hl]
  unfold ntReduced typeNetSurplus
  ring

/-- A pair of demands (virtual taste at `c`, high taste at `c`) solves the reduced problem. -/
theorem nt_reducedSolution_of {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam ≤ 1) (h1 : IsTypeDemand V (ntVirtualTaste lam θ₁ θ₂) c q₁)
    (h2 : IsTypeDemand V θ₂ c q₂) : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂ := by
  refine ⟨h1.1, h2.1, fun x y hx hy => ?_⟩
  rw [nt_reduced_eq hl0.ne', nt_reduced_eq hl0.ne']
  have a := mul_le_mul_of_nonneg_left (h1.2 x hx) hl0.le
  have b := mul_le_mul_of_nonneg_left (h2.2 y hy) (sub_nonneg.2 hl1)
  linarith

/-- At a solution of the reduced problem `(θ₂ − θ₁)(V(q₂) − V(q₁)) ≥ 0`. -/
theorem nt_reduced_V_le {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) : 0 ≤ (θ₂ - θ₁) * (V q₂ - V q₁) := by
  obtain ⟨hq₁, hq₂, hmax⟩ := h
  have a := hmax q₂ q₂ hq₂ hq₂
  have b := hmax q₁ q₁ hq₁ hq₁
  unfold ntReduced at a b
  have hd : θ₂ * V q₁ - c * q₁ ≤ θ₂ * V q₂ - c * q₂ := by
    have h' : (1 - lam) * (θ₂ * V q₁ - c * q₁) ≤ (1 - lam) * (θ₂ * V q₂ - c * q₂) := by linarith
    exact le_of_mul_le_mul_left h' (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hd hl0]

/-! ### §3.5.1.1 The two-type case (pp. 153-154) -/

/-- **(3.3)** (Tirole, §3.5.1.1, p. 153). If the low type's individual rationality constraint
`θ₁V(q₁) − T₁ ≥ 0` holds, the high type is willing to buy `(q₁, T₁)`: `θ₂V(q₁) − T₁ ≥ 0`
(for `θ₁ ≤ θ₂`, `V(q₁) ≥ 0`), strictly when `θ₁ < θ₂` and `V(q₁) > 0`. The printed strict
inequality fails in general (`eq_3_3_counterexample`). -/
theorem eq_3_3 {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ : ℝ} (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : 0 ≤ ntUtil V θ₁ q₁ T₁) :
    0 ≤ ntUtil V θ₂ q₁ T₁ ∧ (θ₁ < θ₂ → 0 < V q₁ → 0 < ntUtil V θ₂ q₁ T₁) := by
  unfold ntUtil at *
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h12) hV1],
    fun h' hv => by nlinarith [mul_pos (sub_pos.2 h') hv]⟩

/-- **(3.3)**, correction (Tirole, p. 153). The printed "`θ₂V(q₁) − T₁ > 0`" can fail although
(3.3) holds: in the example (`V = quadV`, `θ₁ = 1`, `θ₂ = 2`) the null bundle `q₁ = T₁ = 0`. -/
theorem eq_3_3_counterexample :
    0 ≤ ntUtil quadV 1 0 0 ∧ ¬ 0 < ntUtil quadV 2 0 0 := by
  simp [ntUtil, quadV_zero]

/-- **(3.4)** (Tirole, §3.5.1.1, p. 153). In every feasible menu (3.3) bounds `T₁ ≤ θ₁V(q₁)`
and (3.4) then bounds `T₂ ≤ θ₂V(q₂) − θ₂V(q₁) + T₁ ≤ θ₂V(q₂) − (θ₂ − θ₁)V(q₁)`. -/
theorem eq_3_4 {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ q₂ T₂ : ℝ} (h : NTFeasible V θ₁ θ₂ q₁ T₁ q₂ T₂) :
    T₁ ≤ θ₁ * V q₁ ∧ T₂ ≤ θ₂ * V q₂ - θ₂ * V q₁ + T₁ ∧
      T₂ ≤ ntHighTariff V θ₁ θ₂ q₁ q₂ := by
  obtain ⟨-, -, h1, -, h2, -⟩ := h
  unfold ntUtil at h1 h2
  unfold ntHighTariff
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The profit of a feasible menu is at most the reduced objective. -/
theorem nt_profit_le_reduced {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (h : NTFeasible V θ₁ θ₂ q₁ T₁ q₂ T₂) :
    ntProfit lam c q₁ T₁ q₂ T₂ ≤ ntReduced V θ₁ θ₂ lam c q₁ q₂ := by
  obtain ⟨h1, -, h2⟩ := eq_3_4 h
  unfold ntProfit ntReduced
  unfold ntHighTariff at h2
  have a := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 (c * q₁)) hl0
  have b := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (c * q₂)) (sub_nonneg.2 hl1)
  linarith

/-- The menu `(q₁, θ₁V(q₁))`, `(q₂, θ₂V(q₂) − (θ₂ − θ₁)V(q₁))` earns the reduced objective. -/
theorem nt_candidate_profit (V : ℝ → ℝ) (θ₁ θ₂ lam c q₁ q₂ : ℝ) :
    ntProfit lam c q₁ (θ₁ * V q₁) q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) =
      ntReduced V θ₁ θ₂ lam c q₁ q₂ := by
  unfold ntProfit ntHighTariff ntReduced
  ring

/-- The menu with binding (3.3) and (3.4) is feasible when `V(q₁) ≥ 0` and
`(θ₂ − θ₁)(V(q₂) − V(q₁)) ≥ 0`. -/
theorem nt_candidate_feasible {V : ℝ → ℝ} {θ₁ θ₂ q₁ q₂ : ℝ} (h12 : θ₁ ≤ θ₂) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hV1 : 0 ≤ V q₁) (hV12 : 0 ≤ (θ₂ - θ₁) * (V q₂ - V q₁)) :
    NTFeasible V θ₁ θ₂ q₁ (θ₁ * V q₁) q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) := by
  unfold NTFeasible ntUtil ntHighTariff
  have := mul_nonneg (sub_nonneg.2 h12) hV1
  refine ⟨hq₁, hq₂, by linarith, by linarith, by linarith, by linarith⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 153), "the monopolist serves both types (which will occur if
`lam` is sufficiently large)". Necessary condition in the general model: if `c > 0`, `V(0) = 0`
and the reduced problem is solved with `q₁ > 0`, `V(q₁) ≥ 0`, then the virtual taste is
positive, equivalently `lam > (θ₂ − θ₁)/θ₂`. (Sufficiency in the example:
`claim_3_5_1_1_a_example`.) -/
theorem claim_3_5_1_1_a {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc : 0 < c) (hV0 : V 0 = 0) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂)
    (hq₁ : 0 < q₁) (hV1 : 0 ≤ V q₁) :
    0 < ntVirtualTaste lam θ₁ θ₂ ∧ (θ₂ - θ₁) / θ₂ < lam := by
  have a := h.2.2 0 q₂ le_rfl h.2.1
  rw [nt_reduced_eq hl0.ne', nt_reduced_eq hl0.ne'] at a
  have hs : typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c 0 ≤
      typeNetSurplus V (ntVirtualTaste lam θ₁ θ₂) c q₁ := by
    have := le_of_add_le_add_right a
    exact le_of_mul_le_mul_left this hl0
  unfold typeNetSurplus at hs
  rw [hV0] at hs
  have hpos : 0 < ntVirtualTaste lam θ₁ θ₂ := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hV1, mul_pos hc hq₁]
  refine ⟨hpos, ?_⟩
  have h2 : 0 < θ₂ := h1.trans h12
  unfold ntVirtualTaste at hpos
  have e : lam * ((1 - lam) / lam * (θ₂ - θ₁)) = (1 - lam) * (θ₂ - θ₁) := by field_simp
  rw [div_lt_iff₀ h2]
  nlinarith [mul_pos hl0 hpos]

/-- **Claim** (Tirole, §3.5.1.1, p. 153). Because the monopolist benefits from high prices,
at every optimal menu (3.3) binds, `T₁ = θ₁V(q₁)`, and then (3.4) binds,
`T₂ = θ₂V(q₂) − θ₂V(q₁) + T₁ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` (for `0 < lam < 1`, `θ₁ ≤ θ₂` and
`V(q₁) ≥ 0`). -/
theorem claim_3_5_1_1_b {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    T₁ = θ₁ * V q₁ ∧ T₂ = ntHighTariff V θ₁ θ₂ q₁ q₂ := by
  obtain ⟨hf, hopt⟩ := h
  have hic := nt_ic_sum hf.2.2.2.2.1 hf.2.2.2.2.2
  have hc := hopt _ _ _ _ (nt_candidate_feasible h12 hf.1 hf.2.1 hV1 hic)
  obtain ⟨b1, -, b2⟩ := eq_3_4 hf
  unfold ntProfit at hc
  have p1 : 0 ≤ lam * (θ₁ * V q₁ - T₁) := mul_nonneg hl0.le (by linarith)
  have p2 : 0 ≤ (1 - lam) * (ntHighTariff V θ₁ θ₂ q₁ q₂ - T₂) :=
    mul_nonneg (by linarith) (by linarith)
  have z1 : lam * (θ₁ * V q₁ - T₁) = 0 := by linarith
  have z2 : (1 - lam) * (ntHighTariff V θ₁ θ₂ q₁ q₂ - T₂) = 0 := by linarith
  rcases mul_eq_zero.1 z1 with h | h
  · exact absurd h hl0.ne'
  rcases mul_eq_zero.1 z2 with h' | h'
  · exact absurd h' (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 153), the economic content of the binding constraints: at an
optimal menu `T₁` appropriates the low type's surplus, and the high type keeps the rent
`θ₂V(q₁) − T₁ = (θ₂ − θ₁)V(q₁)`, which is also his surplus from his own bundle. -/
theorem claim_3_5_1_1_c {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₁ q₁ T₁ = 0 ∧ ntUtil V θ₂ q₁ T₁ = (θ₂ - θ₁) * V q₁ ∧
      ntUtil V θ₂ q₂ T₂ = (θ₂ - θ₁) * V q₁ := by
  obtain ⟨e1, e2⟩ := claim_3_5_1_1_b hl0 hl1 h12 hV1 h
  unfold ntUtil
  rw [e1, e2]
  unfold ntHighTariff
  refine ⟨by ring, by ring, by ring⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 154), the reduced problem. If `(q₁, q₂)` solves
`max λ[θ₁V(q₁) − cq₁] + (1 − λ)[θ₂V(q₂) − cq₂ − (θ₂ − θ₁)V(q₁)]` over `q₁, q₂ ≥ 0`
(`0 ≤ lam < 1`, `θ₁ ≤ θ₂`, `V(q₁) ≥ 0`), then the menu `(q₁, θ₁V(q₁))`,
`(q₂, θ₂V(q₂) − (θ₂ − θ₁)V(q₁))` is an optimal nonlinear tariff: it satisfies all four
constraints (including the ignored incentive constraint of `θ₁`) and no feasible menu earns
more. -/
theorem claim_3_5_1_1_d {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (h12 : θ₁ ≤ θ₂) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) (hV1 : 0 ≤ V q₁) :
    IsNTOptimal V θ₁ θ₂ lam c q₁ (θ₁ * V q₁) q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) := by
  refine ⟨nt_candidate_feasible h12 h.1 h.2.1 hV1 (nt_reduced_V_le hl0 hl1 h),
    fun x₁ S₁ x₂ S₂ hf => ?_⟩
  rw [nt_candidate_profit]
  exact (nt_profit_le_reduced hl0 hl1.le hf).trans (h.2.2 x₁ x₂ hf.1 hf.2.1)

/-- **Claim** (Tirole, §3.5.1.1, p. 154), converse: when the reduced problem has a solution
`(r₁, r₂)` with `V(r₁) ≥ 0`, the quantities of every optimal menu (with `V(q₁) ≥ 0`) solve the
reduced problem. -/
theorem claim_3_5_1_1_e {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ r₁ r₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) (hr : IsNTReducedSolution V θ₁ θ₂ lam c r₁ r₂)
    (hVr : 0 ≤ V r₁) : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂ := by
  obtain ⟨e1, e2⟩ := claim_3_5_1_1_b hl0 hl1 h12 hV1 h
  refine ⟨h.1.1, h.1.2.1, fun x y hx hy => ?_⟩
  have hp : ntProfit lam c q₁ T₁ q₂ T₂ = ntReduced V θ₁ θ₂ lam c q₁ q₂ := by
    rw [e1, e2, nt_candidate_profit]
  have hcand := h.2 _ _ _ _ (claim_3_5_1_1_d hl0.le hl1 h12 hr hVr).1
  rw [nt_candidate_profit] at hcand
  linarith [hr.2.2 x y hx hy]

/-- **(3.5)** (Tirole, §3.5.1.1, p. 154), without derivatives. At a solution of the reduced
problem (`lam > 0`, `θ₁ > 0`, positive virtual taste `θ₁'`), `q₁` maximises
`θ₁'V(q) − cq`, i.e. it is the demand of type `θ₁` at the marginal price
`c/(1 − ((1 − lam)/lam)(θ₂ − θ₁)/θ₁)`. -/
theorem eq_3_5 {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (hv : 0 < ntVirtualTaste lam θ₁ θ₂) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) :
    IsTypeDemand V (ntVirtualTaste lam θ₁ θ₂) c q₁ ∧
      IsTypeDemand V θ₁ (ntLowPrice lam θ₁ θ₂ c) q₁ := by
  have hd : IsTypeDemand V (ntVirtualTaste lam θ₁ θ₂) c q₁ := by
    refine ⟨h.1, fun x hx => ?_⟩
    have a := h.2.2 x q₂ hx h.2.1
    rw [nt_reduced_eq hl0.ne', nt_reduced_eq hl0.ne'] at a
    exact le_of_mul_le_mul_left (le_of_add_le_add_right a) hl0
  refine ⟨hd, ?_⟩
  have e : ntLowPrice lam θ₁ θ₂ c = θ₁ / ntVirtualTaste lam θ₁ θ₂ * c := by
    have hD : 1 - (1 - lam) / lam * (θ₂ - θ₁) / θ₁ = ntVirtualTaste lam θ₁ θ₂ / θ₁ := by
      unfold ntVirtualTaste
      field_simp
    rw [ntLowPrice, hD]
    field_simp
  rw [e]
  exact nt_demand_rescale hv h1 hd

/-- **(3.5)** (Tirole, §3.5.1.1, p. 154), first-order form:
`θ₁V'(q₁) = c/(1 − ((1 − lam)/lam)(θ₂ − θ₁)/θ₁)` at an interior solution `q₁ > 0`. -/
theorem eq_3_5_foc {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ v : ℝ} (hl0 : 0 < lam) (h1 : 0 < θ₁)
    (hvt : 0 < ntVirtualTaste lam θ₁ θ₂) (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂)
    (hq₁ : 0 < q₁) (hv : HasDerivAt V v q₁) : θ₁ * v = ntLowPrice lam θ₁ θ₂ c :=
  nt_demand_foc hv hq₁ (eq_3_5 hl0 h1 hvt h).2

/-- **(3.6)** (Tirole, §3.5.1.1, p. 154). At a solution of the reduced problem (`lam < 1`),
`q₂` maximises `θ₂V(q) − cq`: it is the demand `D₂(c)`, the socially optimal quantity. -/
theorem eq_3_6 {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl1 : lam < 1)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) : IsTypeDemand V θ₂ c q₂ := by
  refine ⟨h.2.1, fun y hy => ?_⟩
  have a := h.2.2 q₁ y h.1 hy
  unfold ntReduced at a
  have h' : (1 - lam) * (θ₂ * V y - c * y) ≤ (1 - lam) * (θ₂ * V q₂ - c * q₂) := by linarith
  unfold typeNetSurplus
  exact le_of_mul_le_mul_left h' (by linarith)

/-- **(3.6)** (Tirole, §3.5.1.1, p. 154), first-order form: `θ₂V'(q₂) = c` at `q₂ > 0`. -/
theorem eq_3_6_foc {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ v : ℝ} (hl1 : lam < 1)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) (hq₂ : 0 < q₂) (hv : HasDerivAt V v q₂) :
    θ₂ * v = c :=
  nt_demand_foc hv hq₂ (eq_3_6 hl1 h)

/-- **Claim** (Tirole, §3.5.1.1, p. 154), "this proves conclusion 3". At a solution of the
reduced problem with `0 < lam < 1`, `0 < θ₁ < θ₂`, `c > 0`, `V(0) = 0`, `q₁ > 0`, `V(q₁) ≥ 0`
and `V` differentiable at `q₁`: `q₂` is socially optimal (a demand of `θ₂` at `c`); `q₁` is
below every socially optimal quantity of `θ₁`; `q₁ < q₂`; and `θ₁V'(q₁) > c`. -/
theorem claim_3_5_1_1_f {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hc : 0 < c) (hV0 : V 0 = 0)
    (h : IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂) (hq₁ : 0 < q₁) (hV1 : 0 ≤ V q₁)
    (hdiff : DifferentiableAt ℝ V q₁) :
    IsTypeDemand V θ₂ c q₂ ∧ (∀ d₁, IsTypeDemand V θ₁ c d₁ → q₁ < d₁) ∧ q₁ < q₂ ∧
      ∀ v, HasDerivAt V v q₁ → c < θ₁ * v := by
  have hvt := (claim_3_5_1_1_a hl0 h1 h12 hc hV0 h hq₁ hV1).1
  have hlt : ntVirtualTaste lam θ₁ θ₂ < θ₁ := by
    unfold ntVirtualTaste
    have : 0 < (1 - lam) / lam * (θ₂ - θ₁) :=
      mul_pos (div_pos (by linarith) hl0) (by linarith)
    linarith
  obtain ⟨hd', hdP⟩ := eq_3_5 hl0 h1 hvt h
  have hP : c < ntLowPrice lam θ₁ θ₂ c := by
    have e : ntLowPrice lam θ₁ θ₂ c = θ₁ / ntVirtualTaste lam θ₁ θ₂ * c := by
      have hD : 1 - (1 - lam) / lam * (θ₂ - θ₁) / θ₁ = ntVirtualTaste lam θ₁ θ₂ / θ₁ := by
        unfold ntVirtualTaste
        field_simp
      rw [ntLowPrice, hD]
      field_simp
    rw [e]
    exact lt_mul_of_one_lt_left hc ((one_lt_div hvt).2 hlt)
  have h2 := eq_3_6 hl1 h
  refine ⟨h2, fun d₁ hd₁ => ?_, ?_, fun v hv => ?_⟩
  · refine lt_of_le_of_ne (tt_demand_anti hd₁ hdP hP) fun heq => ?_
    rw [← heq] at hd₁
    exact tt_demand_not_max_of_ne hdiff hq₁ hdP hP.ne hd₁
  · have hθ2 : 0 < θ₂ := h1.trans h12
    have hq := nt_demand_rescale hvt hθ2 hd'
    have hcp : c < θ₂ / ntVirtualTaste lam θ₁ θ₂ * c :=
      lt_mul_of_one_lt_left hc ((one_lt_div hvt).2 (hlt.trans h12))
    refine lt_of_le_of_ne (tt_demand_anti h2 hq hcp) fun heq => ?_
    rw [← heq] at h2
    exact tt_demand_not_max_of_ne hdiff hq₁ hq hcp.ne h2
  · rw [nt_demand_foc hv hq₁ hdP]
    exact hP

/-- **Claim** (Tirole, §3.5.1.1, p. 154), the ignored incentive constraint of the low type.
With `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` and `T₁ = θ₁V(q₁)`, `0 ≥ θ₁V(q₂) − T₂` is equivalent to
`0 ≥ −(θ₂ − θ₁)[V(q₂) − V(q₁)]`, and it holds at every solution of the reduced problem. -/
theorem claim_3_5_1_1_g {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ q₂ : ℝ} :
    (ntUtil V θ₁ q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) ≤ 0 ↔
      -((θ₂ - θ₁) * (V q₂ - V q₁)) ≤ 0) ∧
    (0 ≤ lam → lam < 1 → IsNTReducedSolution V θ₁ θ₂ lam c q₁ q₂ →
      ntUtil V θ₁ q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) ≤ ntUtil V θ₁ q₁ (θ₁ * V q₁)) := by
  have e : ntUtil V θ₁ q₂ (ntHighTariff V θ₁ θ₂ q₁ q₂) = -((θ₂ - θ₁) * (V q₂ - V q₁)) := by
    unfold ntUtil ntHighTariff; ring
  refine ⟨by rw [e], fun hl0 hl1 h => ?_⟩
  rw [e]
  have := nt_reduced_V_le hl0 hl1 h
  unfold ntUtil
  linarith

/-! ### Upward-binding individual rationality (p. 154) -/

/-- The value `Ũ(θ) = max_{q̃ ≥ 0} [kθV(q̃) − c̃q̃]` of a substitute with utility `kθV(q̃)` sold
competitively at `c̃` (Tirole, p. 154, fn. 46): `u` is attained at a maximiser `q̃`. -/
def IsSubstituteValue (V : ℝ → ℝ) (k ct θ u : ℝ) : Prop :=
  ∃ qt, IsTypeDemand V (k * θ) ct qt ∧ u = typeNetSurplus V (k * θ) ct qt

/-- **Claim** (Tirole, §3.5.1.1, p. 154), the superior substitute. With `k > 0` the substitute
is the good itself at the marginal price `c̃/k`, which is `≥ c` when `c̃ ≥ kc`; and its value
rises with the taste faster than the low type's: `Ũ(θ₂) − Ũ(θ₁) ≥ k(θ₂ − θ₁)V(q̃₁) ≥ 0`
(for `θ₁ ≤ θ₂`, `k ≥ 0`, `V(q̃₁) ≥ 0`), which is why the constraint may bind upward. -/
theorem claim_3_5_1_1_h {V : ℝ → ℝ} {k c ct θ θ₁ θ₂ q qt₁ u₁ u₂ : ℝ} :
    (0 < k → (IsTypeDemand V (k * θ) ct q ↔ IsTypeDemand V θ (ct / k) q)) ∧
    (0 < k → k * c ≤ ct → c ≤ ct / k) ∧
    (0 ≤ k → θ₁ ≤ θ₂ → 0 ≤ V qt₁ → IsTypeDemand V (k * θ₁) ct qt₁ →
      u₁ = typeNetSurplus V (k * θ₁) ct qt₁ → IsSubstituteValue V k ct θ₂ u₂ →
      k * (θ₂ - θ₁) * V qt₁ ≤ u₂ - u₁ ∧ 0 ≤ u₂ - u₁) := by
  refine ⟨fun hk => ?_, fun hk hc => (le_div_iff₀ hk).2 (by linarith), ?_⟩
  · have e : ct = k * (ct / k) := by field_simp
    conv_lhs => rw [e]
    exact (nt_isTypeDemand_smul hk).symm
  · rintro hk h12 hV hd₁ rfl ⟨qt₂, hd₂, rfl⟩
    have a := hd₂.2 qt₁ hd₁.1
    unfold typeNetSurplus at a ⊢
    have b := mul_nonneg (mul_nonneg hk (sub_nonneg.2 h12)) hV
    constructor <;> nlinarith

/-- **Footnote 46** (Tirole, p. 154). With the substitute, the high type's constraint is
`θ₂V(q₂) − T₂ ≥ Ũ(θ₂) = max_{q̃}[kθ₂V(q̃) − c̃q̃]`: when the maximum is attained this is
equivalent to `θ₂V(q₂) − T₂ ≥ kθ₂V(q̃) − c̃q̃` for every `q̃ ≥ 0`. -/
theorem footnote_3_46 {V : ℝ → ℝ} {k ct θ₂ q₂ T₂ u : ℝ} (hu : IsSubstituteValue V k ct θ₂ u) :
    u ≤ ntUtil V θ₂ q₂ T₂ ↔ ∀ qt, 0 ≤ qt → k * θ₂ * V qt - ct * qt ≤ ntUtil V θ₂ q₂ T₂ := by
  obtain ⟨qt, hd, rfl⟩ := hu
  exact ⟨fun h y hy => (hd.2 y hy).trans h, fun h => h qt hd.1⟩

/-- **Claim** (Tirole, §3.5.1.1, p. 154), "the individual rationality constraint ... may be
upward binding". With the substitute, the low type's constraint and incentive compatibility no
longer imply the high type's: `V = quadV`, `θ₁ = 1`, `θ₂ = 2`, `k = 1`, `c = 1/4`, `c̃ = 1/2`
(so `Ũ(1) = 1/8`, `Ũ(2) = 9/16`), and the single bundle `(1/2, 1/4)` offered to both types. -/
theorem claim_3_5_1_1_i :
    IsSubstituteValue quadV 1 (1 / 2) 1 (1 / 8) ∧ IsSubstituteValue quadV 1 (1 / 2) 2 (9 / 16) ∧
      (1 : ℝ) * (1 / 4) ≤ 1 / 2 ∧
      ntUtil quadV 2 (1 / 2) (1 / 4) ≤ ntUtil quadV 2 (1 / 2) (1 / 4) ∧
      1 / 8 ≤ ntUtil quadV 1 (1 / 2) (1 / 4) ∧ ntUtil quadV 2 (1 / 2) (1 / 4) < 9 / 16 := by
  refine ⟨⟨quadDemand 1 (1 / 2), ?_, ?_⟩, ⟨quadDemand 2 (1 / 2), ?_, ?_⟩, by norm_num, le_rfl,
    ?_, ?_⟩
  · rw [one_mul]; exact (claim_3_3_1_d (by norm_num) (by norm_num)).1
  · norm_num [typeNetSurplus, quadV, quadDemand]
  · rw [one_mul]; exact (claim_3_3_1_d (by norm_num) (by norm_num)).1
  · norm_num [typeNetSurplus, quadV, quadDemand]
  · norm_num [ntUtil, quadV]
  · norm_num [ntUtil, quadV]

/-! ### §3.3.2 Fully nonlinear tariffs (pp. 148-149) -/

/-- **Footnote 28** (Tirole, p. 148), the sorting condition. Type `θ`'s indifference curve
`T = θV(q) − u` in the `(q, T)` plane has slope `θV'(q)`, so where curves cross the type-`θ₂`
curve is steeper (`V'(q) > 0`, `θ₁ < θ₂`). -/
theorem footnote_3_28 {V : ℝ → ℝ} {θ₁ θ₂ u₁ u₂ q v : ℝ} (hv : HasDerivAt V v q) (hvpos : 0 < v)
    (h12 : θ₁ < θ₂) :
    HasDerivAt (fun x => θ₁ * V x - u₁) (θ₁ * v) q ∧
      HasDerivAt (fun x => θ₂ * V x - u₂) (θ₂ * v) q ∧ θ₁ * v < θ₂ * v :=
  ⟨(hv.const_mul θ₁).sub_const u₁, (hv.const_mul θ₂).sub_const u₂,
    mul_lt_mul_of_pos_right h12 hvpos⟩

/-- **Footnote 28** (Tirole, p. 148), single crossing: indifference curves of different types
meet at two quantities only if `V` takes the same value there (never, for `V` injective). -/
theorem footnote_3_28_single_crossing {V : ℝ → ℝ} {θ₁ θ₂ u₁ u₂ x y : ℝ} (h12 : θ₁ ≠ θ₂)
    (hx : θ₁ * V x - u₁ = θ₂ * V x - u₂) (hy : θ₁ * V y - u₁ = θ₂ * V y - u₂) : V x = V y := by
  have h : (θ₂ - θ₁) * (V x - V y) = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h).symm h12
  · linarith

/-- **Claim** (Tirole, §3.3.2, p. 148). Under a two-part tariff `A + pq` (`p > 0`) none of the
personal-arbitrage constraints binds: with positive demands `qᵢ = Dᵢ(p)` (`V` differentiable
there, `0 < θ₁ < θ₂`), type `θ₂` strictly prefers `B₂` to `B₁` and type `θ₁` strictly prefers
`B₁` to `B₂`. -/
theorem claim_3_3_2_a {V : ℝ → ℝ} {θ₁ θ₂ p A q₁ q₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ < θ₂)
    (hp : 0 < p) (hd₁ : IsTypeDemand V θ₁ p q₁) (hd₂ : IsTypeDemand V θ₂ p q₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hV₁ : DifferentiableAt ℝ V q₁) (hV₂ : DifferentiableAt ℝ V q₂) :
    ntUtil V θ₂ q₁ (A + p * q₁) < ntUtil V θ₂ q₂ (A + p * q₂) ∧
      ntUtil V θ₁ q₂ (A + p * q₂) < ntUtil V θ₁ q₁ (A + p * q₁) := by
  have e : ∀ θ q, ntUtil V θ q (A + p * q) = typeNetSurplus V θ p q - A := by
    intro θ q; unfold ntUtil typeNetSurplus; ring
  simp only [e]
  have a := nt_lt_of_not_demand hd₂ hq₁.le
    (nt_not_demand_of_taste_ne hV₁ hq₁ h1 (h1.trans h12) h12.ne hp.ne' hd₁)
  have b := nt_lt_of_not_demand hd₁ hq₂.le
    (nt_not_demand_of_taste_ne hV₂ hq₂ (h1.trans h12) h1 h12.ne' hp.ne' hd₂)
  constructor <;> linarith

/-- **Footnote 29** (Tirole, p. 148). Type `θ₁` does not want to choose `C₂ = (q, T)` on type
`θ₂`'s indifference curve through `B₁ = (q₁, T₁)`, provided `V(q) ≥ V(q₁)` and `θ₁ ≤ θ₂`. -/
theorem footnote_3_29 {V : ℝ → ℝ} {θ₁ θ₂ q₁ T₁ q : ℝ} (h12 : θ₁ ≤ θ₂) (hV : V q₁ ≤ V q) :
    ntUtil V θ₁ q (ntC2Tariff V θ₂ q₁ T₁ q) ≤ ntUtil V θ₁ q₁ T₁ := by
  unfold ntUtil ntC2Tariff
  nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hV)]

/-- **Claim** (Tirole, §3.3.2, p. 148), "the two-part tariff is not optimal". Take a two-part
tariff `A + pq` with `c < p` (`0 ≤ c`; the optimal one has `c < p₃`, `claim_3_3_1_4_c`) that
both types accept (`A ≤ S₁(p)`), with demands `qᵢ = Dᵢ(p)`, `q₂ > 0`, `V` nondecreasing on
`q ≥ 0`, differentiable at `q₂`, `V(q₁) ≥ 0`. Its menu `B₁, B₂` is feasible; replacing `B₂` by
`C₂ = (D₂(c), T)` on type `θ₂`'s indifference curve through `B₁` keeps the menu feasible and
strictly raises the profit when `lam < 1`. -/
theorem claim_3_3_2_b {V : ℝ → ℝ} {θ₁ θ₂ lam c p A q₁ q₂ q₂' : ℝ} (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hl1 : lam < 1) (hc : 0 ≤ c) (hcp : c < p)
    (hVm : MonotoneOn V (Set.Ici 0)) (hV1 : 0 ≤ V q₁) (hd₁ : IsTypeDemand V θ₁ p q₁)
    (hd₂ : IsTypeDemand V θ₂ p q₂) (hd₂' : IsTypeDemand V θ₂ c q₂')
    (hA : A ≤ typeNetSurplus V θ₁ p q₁) (hq₂ : 0 < q₂) (hV₂ : DifferentiableAt ℝ V q₂) :
    NTFeasible V θ₁ θ₂ q₁ (A + p * q₁) q₂ (A + p * q₂) ∧
      NTFeasible V θ₁ θ₂ q₁ (A + p * q₁) q₂' (ntC2Tariff V θ₂ q₁ (A + p * q₁) q₂') ∧
      ntProfit lam c q₁ (A + p * q₁) q₂ (A + p * q₂) <
        ntProfit lam c q₁ (A + p * q₁) q₂' (ntC2Tariff V θ₂ q₁ (A + p * q₁) q₂') := by
  have hp : 0 < p := lt_of_le_of_lt hc hcp
  have e : ∀ θ q, ntUtil V θ q (A + p * q) = typeNetSurplus V θ p q - A := by
    intro θ q; unfold ntUtil typeNetSurplus; ring
  have hθV : 0 ≤ (θ₂ - θ₁) * V q₁ := mul_nonneg (by linarith) hV1
  have hs12 : typeNetSurplus V θ₁ p q₁ ≤ typeNetSurplus V θ₂ p q₁ := by
    unfold typeNetSurplus; linarith
  have hic2 := hd₂.2 q₁ hd₁.1
  have hic1 := hd₁.2 q₂ hd₂.1
  -- q₁ ≤ q₂', hence V(q₁) ≤ V(q₂')
  have hθ2 : 0 < θ₂ := h1.trans h12
  have hq1' := nt_demand_rescale h1 hθ2 hd₁
  have hcp' : c < θ₂ / θ₁ * p :=
    hcp.trans (lt_mul_of_one_lt_left hp ((one_lt_div h1).2 h12))
  have hqq : q₁ ≤ q₂' := tt_demand_anti hd₂' hq1' hcp'
  have hVq : V q₁ ≤ V q₂' := hVm (Set.mem_Ici.2 hd₁.1) (Set.mem_Ici.2 hd₂'.1) hqq
  refine ⟨⟨hd₁.1, hd₂.1, ?_, ?_, ?_, ?_⟩, ⟨hd₁.1, hd₂'.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e]; linarith
  · rw [e]; linarith
  · rw [e, e]; linarith
  · rw [e, e]; linarith
  · rw [e]; linarith
  · unfold ntUtil ntC2Tariff; unfold typeNetSurplus at hA hs12; linarith
  · unfold ntUtil ntC2Tariff; linarith
  · exact footnote_3_29 h12.le hVq
  · have hn := tt_demand_not_max_of_ne hV₂ hq₂ hd₂ hcp.ne
    have hlt := nt_lt_of_not_demand hd₂' hd₂.1 hn
    unfold ntProfit ntC2Tariff
    unfold typeNetSurplus at hlt hic2
    have : 0 < (1 - lam) * ((θ₂ * V q₂' - c * q₂') - (θ₂ * V q₂ - c * q₂) +
        ((θ₂ * V q₂ - p * q₂) - (θ₂ * V q₁ - p * q₁))) :=
      mul_pos (by linarith) (by linarith)
    linarith

/-- **Claim** (Tirole, §3.3.2, pp. 148-149), the construction of `C₂`. On type `θ₂`'s
indifference curve `T = θ₂V(q) − u`, the monopolist's profit `T − cq` is maximised exactly at
the socially optimal quantities, the demands of `θ₂` at `c`: `q₂ = D₂(c)`. -/
theorem claim_3_3_2_c {V : ℝ → ℝ} {θ₂ c u q : ℝ} :
    (0 ≤ q ∧ ∀ y, 0 ≤ y → (θ₂ * V y - u) - c * y ≤ (θ₂ * V q - u) - c * q) ↔
      IsTypeDemand V θ₂ c q := by
  unfold IsTypeDemand typeNetSurplus
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, fun y hy => by linarith [h y hy]⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, fun y hy => by linarith [h y hy]⟩

/-- **Claim** (Tirole, §3.3.2, p. 149), tangency at `C₂`: at an interior `q > 0` the slope
`θ₂V'(q)` of the type-`θ₂` indifference curve equals the slope `c` of the monopolist's. -/
theorem claim_3_3_2_c_foc {V : ℝ → ℝ} {θ₂ c q v : ℝ} (hv : HasDerivAt V v q) (hq : 0 < q)
    (h : IsTypeDemand V θ₂ c q) : θ₂ * v = c :=
  nt_demand_foc hv hq h

/-- **Conclusion 1** (Tirole, §3.3.2, p. 149; proved in §3.5.1.1). At an optimal nonlinear
tariff the low-demand consumers derive no net surplus, the high-demand consumers derive
`(θ₂ − θ₁)V(q₁)`, which is positive when `θ₁ < θ₂` and `V(q₁) > 0`. -/
theorem claim_3_3_2_d {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ < θ₂) (hV1 : 0 < V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₁ q₁ T₁ = 0 ∧ 0 < ntUtil V θ₂ q₂ T₂ := by
  obtain ⟨a, -, b⟩ := claim_3_5_1_1_c hl0 hl1 h12.le hV1.le h
  exact ⟨a, by rw [b]; exact mul_pos (sub_pos.2 h12) hV1⟩

/-- **Conclusion 2** (Tirole, §3.3.2, p. 149; proved in §3.5.1.1). At an optimal nonlinear
tariff the binding personal-arbitrage constraint is the high type's: he is indifferent between
the two bundles, while the low type's constraint has slack `(θ₂ − θ₁)(V(q₂) − V(q₁))`, positive
when `θ₁ < θ₂` and `V(q₁) < V(q₂)`. -/
theorem claim_3_3_2_e {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₂ q₂ T₂ = ntUtil V θ₂ q₁ T₁ ∧
      ntUtil V θ₁ q₁ T₁ - ntUtil V θ₁ q₂ T₂ = (θ₂ - θ₁) * (V q₂ - V q₁) ∧
      (θ₁ < θ₂ → V q₁ < V q₂ → ntUtil V θ₁ q₂ T₂ < ntUtil V θ₁ q₁ T₁) := by
  obtain ⟨e1, e2⟩ := claim_3_5_1_1_b hl0 hl1 h12 hV1 h
  have key : ntUtil V θ₁ q₁ T₁ - ntUtil V θ₁ q₂ T₂ = (θ₂ - θ₁) * (V q₂ - V q₁) := by
    unfold ntUtil; rw [e1, e2]; unfold ntHighTariff; ring
  refine ⟨by unfold ntUtil; rw [e1, e2]; unfold ntHighTariff; ring, key, fun h' hv => ?_⟩
  have := mul_pos (sub_pos.2 h') (sub_pos.2 hv)
  linarith

/-- **Conclusion 3** (Tirole, §3.3.2, p. 149; proved in §3.5.1.1, p. 154). At an optimal
nonlinear tariff (with `0 < lam < 1`, `0 < θ₁ < θ₂`, `c > 0`, `V(0) = 0`, `q₁ > 0`,
`V(q₁) ≥ 0`, `V` differentiable at `q₁`, and a solution `(r₁, r₂)` of the reduced problem with
`V(r₁) ≥ 0`), the high-demand consumers purchase the socially optimal quantity `q₂ = D₂(c)`
(equal to `D₂(c)` when `V` is strictly concave, by MWG's `oc_argmax_unique`), the low-demand
consumers a suboptimal `q₁ < D₁(c)`. -/
theorem claim_3_3_2_f {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ r₁ r₂ : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (hc : 0 < c) (hV0 : V 0 = 0)
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) (hq₁ : 0 < q₁) (hV1 : 0 ≤ V q₁)
    (hdiff : DifferentiableAt ℝ V q₁) (hr : IsNTReducedSolution V θ₁ θ₂ lam c r₁ r₂)
    (hVr : 0 ≤ V r₁) :
    IsTypeDemand V θ₂ c q₂ ∧ (∀ d₁, IsTypeDemand V θ₁ c d₁ → q₁ < d₁) ∧
      (StrictConcaveOn ℝ (Set.Ici 0) V → ∀ d₂, IsTypeDemand V θ₂ c d₂ → q₂ = d₂) := by
  have hred := claim_3_5_1_1_e hl0 hl1 h12.le hV1 h hr hVr
  obtain ⟨a, b, -, -⟩ := claim_3_5_1_1_f hl0 hl1 h1 h12 hc hV0 hred hq₁ hV1 hdiff
  refine ⟨a, b, fun hcv d₂ hd₂ => ?_⟩
  have hsc : StrictConcaveOn ℝ (Set.Ici 0) (typeNetSurplus V θ₂ c) := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have := hcv.2 hx hy hxy hs ht hst
    simp only [smul_eq_mul, typeNetSurplus] at this ⊢
    nlinarith [mul_lt_mul_of_pos_left this (h1.trans h12)]
  exact MWG.MechanismDesign.oc_argmax_unique hsc a hd₂

/-- **Footnote 31** (Tirole, p. 149). Lowering `q₁` while compensating type `θ₁` through
`T₁(q) = θ₁V(q) − u` (`δT₁ = θ₁V'(q₁)δq₁`) leaves type `θ₁` indifferent, while type `θ₂`'s
utility from that bundle, `θ₂V(q) − T₁(q)`, has derivative `(θ₂ − θ₁)V'(q₁)` and strictly falls
when `q` falls (`V` strictly increasing on `q ≥ 0`, `θ₁ < θ₂`). -/
theorem footnote_3_31 {V : ℝ → ℝ} {θ₁ θ₂ u q₁ v : ℝ} (hv : HasDerivAt V v q₁) :
    HasDerivAt (fun q => θ₁ * V q - u) (θ₁ * v) q₁ ∧
      (∀ q, θ₁ * V q - (θ₁ * V q - u) = u) ∧
      HasDerivAt (fun q => θ₂ * V q - (θ₁ * V q - u)) ((θ₂ - θ₁) * v) q₁ ∧
      (θ₁ < θ₂ → StrictMonoOn V (Set.Ici 0) → ∀ q, 0 ≤ q → q < q₁ →
        θ₂ * V q - (θ₁ * V q - u) < θ₂ * V q₁ - (θ₁ * V q₁ - u)) := by
  refine ⟨(hv.const_mul θ₁).sub_const u, fun q => by ring, ?_, fun h12 hm q hq hlt => ?_⟩
  · have := (hv.const_mul θ₂).sub ((hv.const_mul θ₁).sub_const u)
    convert this using 1
    ring
  · have hV := hm (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hq.trans hlt.le)) hlt
    nlinarith [mul_lt_mul_of_pos_left hV (sub_pos.2 h12)]

/-! ### §3.3.2.1 Welfare (p. 149) -/

/-- **Claim** (Tirole, §3.3.2.1, p. 149). Linear pricing is a special nonlinear tariff: at the
marginal price `p` the menu `(Dᵢ(p), pDᵢ(p))` is feasible (`V(0) = 0`) and earns the linear
profit `(p − c)D(p)`. -/
theorem claim_3_3_2_1_a {V D₁ D₂ : ℝ → ℝ} {θ₁ θ₂ lam c p : ℝ} (hV0 : V 0 = 0)
    (hd₁ : IsTypeDemand V θ₁ p (D₁ p)) (hd₂ : IsTypeDemand V θ₂ p (D₂ p)) :
    NTFeasible V θ₁ θ₂ (D₁ p) (p * D₁ p) (D₂ p) (p * D₂ p) ∧
      ntProfit lam c (D₁ p) (p * D₁ p) (D₂ p) (p * D₂ p) = linearProfit lam D₁ D₂ c p := by
  have e : ∀ θ q, ntUtil V θ q (p * q) = typeNetSurplus V θ p q := by
    intro θ q; unfold ntUtil typeNetSurplus; ring
  refine ⟨⟨hd₁.1, hd₂.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e]; exact tt_surplus_nonneg hV0 hd₁
  · rw [e]; exact tt_surplus_nonneg hV0 hd₂
  · rw [e, e]; exact hd₂.2 _ hd₁.1
  · rw [e, e]; exact hd₁.2 _ hd₂.1
  · unfold ntProfit linearProfit twoTypeDemand; ring

/-- **Claim** (Tirole, §3.3.2.1, p. 149), "the monopolist is made worse off" by forced linear
pricing: the profit at every linear price is at most the optimal nonlinear profit
(`max` over linear `≤ max` over nonlinear tariffs). -/
theorem claim_3_3_2_1_b {V D₁ D₂ : ℝ → ℝ} {θ₁ θ₂ lam c p q₁ T₁ q₂ T₂ : ℝ} (hV0 : V 0 = 0)
    (hd₁ : IsTypeDemand V θ₁ p (D₁ p)) (hd₂ : IsTypeDemand V θ₂ p (D₂ p))
    (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    linearProfit lam D₁ D₂ c p ≤ ntProfit lam c q₁ T₁ q₂ T₂ := by
  obtain ⟨hf, he⟩ := claim_3_3_2_1_a (lam := lam) (c := c) hV0 hd₁ hd₂
  rw [← he]
  exact h.2 _ _ _ _ hf

/-! ### The quadratic example -/

/-- **Claim** (Tirole, §3.5.1.1, p. 153), sufficiency in the example: with `0 < c < θ₂` the
virtual taste exceeds `c` (so the reduced solution serves the low type, `q₁ = 1 − c/θ₁' > 0`)
iff `lam > (θ₂ − θ₁)/(θ₂ − c)`, i.e. `lam` is sufficiently large. -/
theorem claim_3_5_1_1_a_example {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hc2 : c < θ₂) :
    c < ntVirtualTaste lam θ₁ θ₂ ↔ (θ₂ - θ₁) / (θ₂ - c) < lam := by
  have e : ntVirtualTaste lam θ₁ θ₂ - c = (lam * (θ₂ - c) - (θ₂ - θ₁)) / lam := by
    unfold ntVirtualTaste; field_simp; ring
  rw [div_lt_iff₀ (sub_pos.2 hc2), ← sub_pos, e, div_pos_iff_of_pos_right hl0, sub_pos]

/-- The example's optimal nonlinear tariff (Tirole, §3.5.1.1, pp. 153-154, with `V = quadV`):
for `0 < lam < 1`, `0 < θ₁ < θ₂`, `0 < c < θ₁'` (`θ₁'` the virtual taste), the menu
`q₁ = 1 − c/θ₁'`, `T₁ = θ₁(1 − (c/θ₁')²)/2`, `q₂ = 1 − c/θ₂`,
`T₂ = θ₂(1 − (c/θ₂)²)/2 − (θ₂ − θ₁)(1 − (c/θ₁')²)/2` is optimal, and
`q₁ < D₁(c) = 1 − c/θ₁ < q₂ = D₂(c)`. -/
theorem nt_quad_optimum {lam θ₁ θ₂ c : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (h1 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (hc : 0 < c) (hcv : c < ntVirtualTaste lam θ₁ θ₂) :
    IsNTOptimal quadV θ₁ θ₂ lam c (quadDemand (ntVirtualTaste lam θ₁ θ₂) c)
        (θ₁ * (1 - (c / ntVirtualTaste lam θ₁ θ₂) ^ 2) / 2) (quadDemand θ₂ c)
        (θ₂ * (1 - (c / θ₂) ^ 2) / 2 - (θ₂ - θ₁) * (1 - (c / ntVirtualTaste lam θ₁ θ₂) ^ 2) / 2) ∧
      quadDemand (ntVirtualTaste lam θ₁ θ₂) c < quadDemand θ₁ c ∧
      quadDemand θ₁ c < quadDemand θ₂ c := by
  set t := ntVirtualTaste lam θ₁ θ₂ with ht
  have htpos : 0 < t := hc.trans hcv
  have hlt : t < θ₁ := by
    rw [ht]; unfold ntVirtualTaste
    have : 0 < (1 - lam) / lam * (θ₂ - θ₁) :=
      mul_pos (div_pos (by linarith) hl0) (by linarith)
    linarith
  have h2 : 0 < θ₂ := h1.trans h12
  have hred : IsNTReducedSolution quadV θ₁ θ₂ lam c (quadDemand t c) (quadDemand θ₂ c) :=
    nt_reducedSolution_of hl0 hl1.le (claim_3_3_1_d htpos hcv.le).1
      (claim_3_3_1_d h2 (by linarith)).1
  have hV1 : 0 ≤ quadV (quadDemand t c) := by
    have h0 : 0 ≤ quadDemand t c := (claim_3_3_1_d htpos hcv.le).1.1
    have h1' : quadDemand t c ≤ 1 := by
      unfold quadDemand; have := div_pos hc htpos; linarith
    unfold quadV; nlinarith
  have hopt := claim_3_5_1_1_d hl0.le hl1 h12.le hred hV1
  have e1 : θ₁ * quadV (quadDemand t c) = θ₁ * (1 - (c / t) ^ 2) / 2 := by
    unfold quadV quadDemand; ring
  have e2 : ntHighTariff quadV θ₁ θ₂ (quadDemand t c) (quadDemand θ₂ c) =
      θ₂ * (1 - (c / θ₂) ^ 2) / 2 - (θ₂ - θ₁) * (1 - (c / t) ^ 2) / 2 := by
    unfold ntHighTariff quadV quadDemand; ring
  rw [e1, e2] at hopt
  refine ⟨hopt, ?_, ?_⟩
  · unfold quadDemand
    have := div_lt_div_of_pos_left hc htpos hlt
    linarith
  · unfold quadDemand
    have := div_lt_div_of_pos_left hc h1 h12
    linarith

/-- A concrete instance (Tirole, §3.5.1.1, with `V = quadV`): `lam = 3/4`, `θ₁ = 2`, `θ₂ = 3`,
`c = 1` (virtual taste `5/3`). The optimal menu is `(2/5, 16/25)`, `(2/3, 76/75)`, and
`q₁ = 2/5 < D₁(1) = 1/2 < q₂ = D₂(1) = 2/3`. -/
theorem nt_quad_instance :
    IsNTOptimal quadV 2 3 (3 / 4) 1 (2 / 5) (16 / 25) (2 / 3) (76 / 75) ∧
      (2 / 5 : ℝ) < quadDemand 2 1 ∧ quadDemand 2 1 < 2 / 3 := by
  have ht : ntVirtualTaste (3 / 4) 2 3 = 5 / 3 := by unfold ntVirtualTaste; norm_num
  have h := nt_quad_optimum (lam := 3 / 4) (θ₁ := 2) (θ₂ := 3) (c := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ht]; norm_num)
  rw [ht] at h
  norm_num [quadDemand] at h ⊢
  exact h

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Quality discrimination

Tirole, §3.3.3 (pp. 149-150), §3.3.3.1 (pp. 150-151), §3.3.3.2 (pp. 151-152) and §3.4
(p. 152).

Consumers with unit demands get `U = θs − p` from quality `s` at price `p` (`qdUtil`); a unit of
quality `s` costs `c(s)`, increasing and convex. A `QualityCost` bundles `c` with its inverse
`V = c⁻¹` on `[0, ∞)` (with `c(0) = 0`); `qdSquareCost` (`c(s) = s²`, `V = √`) is an instance.
Two-type quality menus: `QDFeasible`, `qdProfit`, `IsQDOptimal`, reduced problem `qdReduced`.

Proved:
* `claim_3_3_3_a`: `V = c⁻¹` is increasing and concave.
* `claim_3_3_3_b`, `claim_3_3_3_c`, `qd_isQDOptimal_iff`: with `q = c(s)` the quality model is the
  quantity model of `TIOPriceDiscrimination.NonlinearTwoType` with `V = c⁻¹` and unit cost `1`
  (utilities, feasibility, profits, welfare and optimal menus correspond).
* `claim_3_3_3_d` (Conclusion 3'): the high type buys the socially optimal quality, the low type
  a strictly lower than socially optimal quality; `footnote_3_33`: `c'(sᵢ) = θᵢ`;
  `qd_square_instance`.
* p. 152: in the quantity and quality models individual rationality of the lowest type and
  incentive compatibility imply individual rationality of every type (`claim_3_3_3_2_a`,
  `claim_3_3_3_2_b`); in the Chiang-Spatt waiting-time model of footnote 36 (`csUtil`,
  `footnote_3_36`) they do not (`claim_3_3_3_2_c`).

Departures (docs/corrections.md): the relabelling assumes `c(0) = 0` and `c` maps `[0, ∞)` onto
`[0, ∞)` (so `V` is defined on all costs); "it is not clear that the high-demand consumer derives
more net surplus" is made precise by a counterexample.
-/

namespace TIO.PriceDiscrimination

/-! ### The quality model (§3.3.3, p. 150) -/

/-- A quality cost function `c` (Tirole, §3.3.3, p. 150), increasing and convex on `s ≥ 0` with
`c(0) = 0`, together with its inverse `V = c⁻¹` on `[0, ∞)`. -/
structure QualityCost where
  /-- The unit cost `c(s)` of quality `s`. -/
  cost : ℝ → ℝ
  /-- The inverse `V(q) = c⁻¹(q)`: the quality obtained for cost `q`. -/
  inv : ℝ → ℝ
  cost_zero : cost 0 = 0
  cost_strictMonoOn : StrictMonoOn cost (Set.Ici 0)
  cost_convexOn : ConvexOn ℝ (Set.Ici 0) cost
  inv_nonneg : ∀ q, 0 ≤ q → 0 ≤ inv q
  inv_cost : ∀ s, 0 ≤ s → inv (cost s) = s
  cost_inv : ∀ q, 0 ≤ q → cost (inv q) = q

/-- The instance `c(s) = s²`, `V(q) = √q`. -/
noncomputable def qdSquareCost : QualityCost where
  cost s := s ^ 2
  inv := Real.sqrt
  cost_zero := by norm_num
  cost_strictMonoOn := fun a ha b _ hab => by
    simp only [Set.mem_Ici] at ha
    nlinarith
  cost_convexOn := convexOn_pow 2
  inv_nonneg q _ := Real.sqrt_nonneg q
  inv_cost s hs := Real.sqrt_sq hs
  cost_inv q hq := Real.sq_sqrt hq

/-- Utility `U = θs − p` of a consumer buying quality `s` at price `p` (Tirole, p. 150). -/
def qdUtil (θ s p : ℝ) : ℝ := θ * s - p

/-- Profit `lam(p₁ − c(s₁)) + (1 − lam)(p₂ − c(s₂))` from a two-type quality menu. -/
def qdProfit (C : QualityCost) (lam s₁ p₁ s₂ p₂ : ℝ) : ℝ :=
  lam * (p₁ - C.cost s₁) + (1 - lam) * (p₂ - C.cost s₂)

/-- A feasible two-type quality menu: `sᵢ ≥ 0`, individual rationality and incentive
compatibility for both types. -/
def QDFeasible (θ₁ θ₂ s₁ p₁ s₂ p₂ : ℝ) : Prop :=
  0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ qdUtil θ₁ s₁ p₁ ∧ 0 ≤ qdUtil θ₂ s₂ p₂ ∧
    qdUtil θ₂ s₁ p₁ ≤ qdUtil θ₂ s₂ p₂ ∧ qdUtil θ₁ s₂ p₂ ≤ qdUtil θ₁ s₁ p₁

/-- An optimal two-type quality menu. -/
def IsQDOptimal (C : QualityCost) (θ₁ θ₂ lam s₁ p₁ s₂ p₂ : ℝ) : Prop :=
  QDFeasible θ₁ θ₂ s₁ p₁ s₂ p₂ ∧ ∀ x₁ S₁ x₂ S₂, QDFeasible θ₁ θ₂ x₁ S₁ x₂ S₂ →
    qdProfit C lam x₁ S₁ x₂ S₂ ≤ qdProfit C lam s₁ p₁ s₂ p₂

/-- The reduced objective in quality terms,
`lam[θ₁s₁ − c(s₁)] + (1 − lam)[θ₂s₂ − c(s₂) − (θ₂ − θ₁)s₁]`. -/
def qdReduced (C : QualityCost) (θ₁ θ₂ lam s₁ s₂ : ℝ) : ℝ :=
  lam * (θ₁ * s₁ - C.cost s₁) + (1 - lam) * (θ₂ * s₂ - C.cost s₂ - (θ₂ - θ₁) * s₁)

/-- `(s₁, s₂)` solves the reduced quality problem over `s₁, s₂ ≥ 0`. -/
def IsQDReducedSolution (C : QualityCost) (θ₁ θ₂ lam s₁ s₂ : ℝ) : Prop :=
  0 ≤ s₁ ∧ 0 ≤ s₂ ∧ ∀ x y, 0 ≤ x → 0 ≤ y → qdReduced C θ₁ θ₂ lam x y ≤ qdReduced C θ₁ θ₂ lam s₁ s₂

theorem qd_cost_nonneg (C : QualityCost) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ C.cost s := by
  rw [← C.cost_zero]
  exact C.cost_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs

theorem qd_cost_pos (C : QualityCost) {s : ℝ} (hs : 0 < s) : 0 < C.cost s := by
  rw [← C.cost_zero]
  exact C.cost_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs

/-- **Claim** (Tirole, §3.3.3, p. 150). `c` increasing and convex implies that its inverse
`V = c⁻¹` is increasing and concave (and `V(0) = 0`). -/
theorem claim_3_3_3_a (C : QualityCost) :
    C.inv 0 = 0 ∧ StrictMonoOn C.inv (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) C.inv := by
  have hmono : StrictMonoOn C.inv (Set.Ici 0) := by
    intro a ha b hb hab
    by_contra hn
    rw [not_lt] at hn
    have := (C.cost_strictMonoOn.le_iff_le (Set.mem_Ici.2 (C.inv_nonneg b hb))
      (Set.mem_Ici.2 (C.inv_nonneg a ha))).2 hn
    rw [C.cost_inv b hb, C.cost_inv a ha] at this
    linarith
  refine ⟨by simpa [C.cost_zero] using C.inv_cost 0 le_rfl, hmono,
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩⟩
  simp only [smul_eq_mul, Set.mem_Ici] at hx hy ⊢
  have hs : 0 ≤ a * C.inv x + b * C.inv y :=
    add_nonneg (mul_nonneg ha (C.inv_nonneg x hx)) (mul_nonneg hb (C.inv_nonneg y hy))
  have hconv := C.cost_convexOn.2 (Set.mem_Ici.2 (C.inv_nonneg x hx))
    (Set.mem_Ici.2 (C.inv_nonneg y hy)) ha hb hab
  simp only [smul_eq_mul, C.cost_inv x hx, C.cost_inv y hy] at hconv
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have := hmono.monotoneOn (Set.mem_Ici.2 (qd_cost_nonneg C hs)) (Set.mem_Ici.2 hxy) hconv
  rwa [C.inv_cost _ hs] at this

/-- **Claim** (Tirole, §3.3.3, p. 150), the relabelling `q = c(s)`. For a price schedule `p(s)`
and `p̃(q) = p(V(q))`: `θs − p(s) = θV(q) − p̃(q)` at `q = c(s)`, the cost of quality `V(q)` is
`q` (linear in `q`, coefficient `1`), and the social surplus `θs − c(s)` is the net surplus
`θV(q) − 1·q`. -/
theorem claim_3_3_3_b (C : QualityCost) (P : ℝ → ℝ) {θ s : ℝ} (hs : 0 ≤ s) :
    qdUtil θ s (P s) = θ * C.inv (C.cost s) - (fun q => P (C.inv q)) (C.cost s) ∧
      (∀ q, 0 ≤ q → C.cost (C.inv q) = 1 * q) ∧
      θ * s - C.cost s = typeNetSurplus C.inv θ 1 (C.cost s) := by
  refine ⟨?_, fun q hq => by rw [one_mul, C.cost_inv q hq], ?_⟩
  · simp only [qdUtil, C.inv_cost s hs]
  · simp only [typeNetSurplus, C.inv_cost s hs, one_mul]

/-- **Claim** (Tirole, §3.3.3, p. 150), "at a formal level the two models are identical".
Quality menus with `sᵢ ≥ 0` correspond to quantity menus with `qᵢ = c(sᵢ)` for `V = c⁻¹` and
unit cost `1`: feasibility and profits agree, and every quantity menu with `qᵢ ≥ 0` arises from
the quality menu `sᵢ = V(qᵢ)`. -/
theorem claim_3_3_3_c (C : QualityCost) {θ₁ θ₂ lam s₁ p₁ s₂ p₂ q₁ q₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    (QDFeasible θ₁ θ₂ s₁ p₁ s₂ p₂ ↔
      NTFeasible C.inv θ₁ θ₂ (C.cost s₁) p₁ (C.cost s₂) p₂) ∧
    qdProfit C lam s₁ p₁ s₂ p₂ = ntProfit lam 1 (C.cost s₁) p₁ (C.cost s₂) p₂ ∧
    q₁ = C.cost (C.inv q₁) ∧ q₂ = C.cost (C.inv q₂) ∧ 0 ≤ C.inv q₁ ∧ 0 ≤ C.inv q₂ := by
  refine ⟨?_, by unfold qdProfit ntProfit; ring, (C.cost_inv q₁ hq₁).symm,
    (C.cost_inv q₂ hq₂).symm, C.inv_nonneg q₁ hq₁, C.inv_nonneg q₂ hq₂⟩
  unfold QDFeasible NTFeasible ntUtil qdUtil
  rw [C.inv_cost s₁ hs₁, C.inv_cost s₂ hs₂]
  exact ⟨fun h => ⟨qd_cost_nonneg C hs₁, qd_cost_nonneg C hs₂, h.2.2⟩,
    fun h => ⟨hs₁, hs₂, h.2.2⟩⟩

/-- Optimal menus correspond: a quality menu (`sᵢ ≥ 0`) is optimal iff the quantity menu
`qᵢ = c(sᵢ)` is optimal in the quantity model with `V = c⁻¹` and unit cost `1`. -/
theorem qd_isQDOptimal_iff (C : QualityCost) {θ₁ θ₂ lam s₁ p₁ s₂ p₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) :
    IsQDOptimal C θ₁ θ₂ lam s₁ p₁ s₂ p₂ ↔
      IsNTOptimal C.inv θ₁ θ₂ lam 1 (C.cost s₁) p₁ (C.cost s₂) p₂ := by
  have hc := fun {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    claim_3_3_3_c C (θ₁ := θ₁) (θ₂ := θ₂) (lam := lam) (p₁ := c) (p₂ := d) ha hb le_rfl le_rfl
  rw [IsQDOptimal, IsNTOptimal, (hc hs₁ hs₂).1, (hc hs₁ hs₂).2.1]
  refine and_congr_right fun _ => ⟨fun h x₁ S₁ x₂ S₂ hf => ?_, fun h x₁ S₁ x₂ S₂ hf => ?_⟩
  · have e₁ := C.cost_inv x₁ hf.1
    have e₂ := C.cost_inv x₂ hf.2.1
    have hi₁ := C.inv_nonneg x₁ hf.1
    have hi₂ := C.inv_nonneg x₂ hf.2.1
    rw [← e₁, ← e₂] at hf ⊢
    rw [← (hc (c := S₁) (d := S₂) hi₁ hi₂).2.1]
    exact h _ _ _ _ ((hc hi₁ hi₂).1.2 hf)
  · rw [(hc (c := S₁) (d := S₂) hf.1 hf.2.1).2.1]
    exact h _ _ _ _ ((hc hf.1 hf.2.1).1.1 hf)

/-- The reduced problems correspond: `ntReduced` at `qᵢ = c(sᵢ)` (with `V = c⁻¹`, unit cost
`1`) is `qdReduced`, so a solution of the quality reduced problem gives one of the quantity
reduced problem. -/
theorem qd_reducedSolution (C : QualityCost) {θ₁ θ₂ lam s₁ s₂ : ℝ}
    (h : IsQDReducedSolution C θ₁ θ₂ lam s₁ s₂) :
    IsNTReducedSolution C.inv θ₁ θ₂ lam 1 (C.cost s₁) (C.cost s₂) := by
  have e : ∀ x y, 0 ≤ x → 0 ≤ y →
      ntReduced C.inv θ₁ θ₂ lam 1 (C.cost x) (C.cost y) = qdReduced C θ₁ θ₂ lam x y := by
    intro x y hx hy
    unfold ntReduced qdReduced
    rw [C.inv_cost x hx, C.inv_cost y hy]
    ring
  refine ⟨qd_cost_nonneg C h.1, qd_cost_nonneg C h.2.1, fun x y hx hy => ?_⟩
  rw [← C.cost_inv x hx, ← C.cost_inv y hy, e _ _ (C.inv_nonneg x hx) (C.inv_nonneg y hy),
    e _ _ h.1 h.2.1]
  exact h.2.2 _ _ (C.inv_nonneg x hx) (C.inv_nonneg y hy)

/-- The socially optimal qualities of type `θ` (maximisers of `θs − c(s)` over `s ≥ 0`) are the
quantity-model demands at the price `1`, relabelled. -/
theorem qd_social_iff (C : QualityCost) {θ s : ℝ} (hs : 0 ≤ s) :
    (∀ x, 0 ≤ x → θ * x - C.cost x ≤ θ * s - C.cost s) ↔ IsTypeDemand C.inv θ 1 (C.cost s) := by
  constructor
  · intro h
    refine ⟨qd_cost_nonneg C hs, fun y hy => ?_⟩
    have := h (C.inv y) (C.inv_nonneg y hy)
    unfold typeNetSurplus
    rw [C.cost_inv y hy] at this
    rw [C.inv_cost s hs]
    linarith
  · intro h x hx
    have := h.2 (C.cost x) (qd_cost_nonneg C hx)
    unfold typeNetSurplus at this
    rw [C.inv_cost x hx, C.inv_cost s hs] at this
    linarith

/-- **Conclusion 3'** (Tirole, §3.3.3, p. 150). Let `(s₁, s₂)` solve the reduced quality problem
(`0 < lam < 1`, `0 < θ₁ < θ₂`). Then (i) the menu `(s₁, θ₁s₁)`, `(s₂, θ₂s₂ − (θ₂ − θ₁)s₁)` is an
optimal quality menu; (ii) the high-valuation consumers buy the socially optimal quality;
(iii) if `s₁ > 0` and `V = c⁻¹` is differentiable at `c(s₁)`, the low-valuation consumers buy a
quality strictly below every socially optimal quality for them. -/
theorem claim_3_3_3_d (C : QualityCost) {θ₁ θ₂ lam s₁ s₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h1 : 0 < θ₁) (h12 : θ₁ < θ₂) (h : IsQDReducedSolution C θ₁ θ₂ lam s₁ s₂) :
    IsQDOptimal C θ₁ θ₂ lam s₁ (θ₁ * s₁) s₂ (θ₂ * s₂ - (θ₂ - θ₁) * s₁) ∧
      (∀ s, 0 ≤ s → θ₂ * s - C.cost s ≤ θ₂ * s₂ - C.cost s₂) ∧
      (0 < s₁ → DifferentiableAt ℝ C.inv (C.cost s₁) → ∀ so, 0 ≤ so →
        (∀ s, 0 ≤ s → θ₁ * s - C.cost s ≤ θ₁ * so - C.cost so) → s₁ < so) := by
  have hred := qd_reducedSolution C h
  have hV1 : 0 ≤ C.inv (C.cost s₁) := by rw [C.inv_cost s₁ h.1]; exact h.1
  have hopt := claim_3_5_1_1_d hl0.le hl1 h12.le hred hV1
  have e1 : θ₁ * C.inv (C.cost s₁) = θ₁ * s₁ := by rw [C.inv_cost s₁ h.1]
  have e2 : ntHighTariff C.inv θ₁ θ₂ (C.cost s₁) (C.cost s₂) = θ₂ * s₂ - (θ₂ - θ₁) * s₁ := by
    unfold ntHighTariff; rw [C.inv_cost s₁ h.1, C.inv_cost s₂ h.2.1]
  rw [e1, e2] at hopt
  refine ⟨(qd_isQDOptimal_iff C h.1 h.2.1).2 hopt, (qd_social_iff C h.2.1).2 (eq_3_6 hl1 hred),
    fun hs₁ hdiff so hso hsoc => ?_⟩
  have hV0 : C.inv 0 = 0 := (claim_3_3_3_a C).1
  obtain ⟨-, hlt, -, -⟩ := claim_3_5_1_1_f hl0 hl1 h1 h12 one_pos hV0 hred (qd_cost_pos C hs₁)
    hV1 hdiff
  have := hlt _ ((qd_social_iff C hso).1 hsoc)
  exact (C.cost_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 hso)).1 this

/-- **Footnote 33** (Tirole, p. 150). An interior socially optimal quality `sᵢ > 0` (maximising
`θᵢs − c(s)` over `s ≥ 0`) satisfies `c'(sᵢ) = θᵢ`. -/
theorem footnote_3_33 {c : ℝ → ℝ} {θ s d : ℝ} (hd : HasDerivAt c d s) (hs : 0 < s)
    (h : ∀ x, 0 ≤ x → θ * x - c x ≤ θ * s - c s) : d = θ := by
  have hmax : IsLocalMax (fun x => θ * x - c x) s := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact h x (le_of_lt hx)
  have hD : HasDerivAt (fun x => θ * x - c x) (θ * 1 - d) s :=
    ((hasDerivAt_id s).const_mul θ).sub hd
  have := hmax.hasDerivAt_eq_zero hD
  linarith

/-- A concrete instance of Conclusion 3' with `c(s) = s²`, `lam = 3/4`, `θ₁ = 2`, `θ₂ = 3`: the
optimal qualities are `s₁ = 5/6` (below the socially optimal `1`) and `s₂ = 3/2` (socially
optimal), at prices `5/3` and `11/3`. -/
theorem qd_square_instance :
    IsQDOptimal qdSquareCost 2 3 (3 / 4) (5 / 6) (5 / 3) (3 / 2) (11 / 3) ∧
      (∀ s, 0 ≤ s → 3 * s - qdSquareCost.cost s ≤ 3 * (3 / 2) - qdSquareCost.cost (3 / 2)) ∧
      (5 / 6 : ℝ) < 1 := by
  have hred : IsQDReducedSolution qdSquareCost 2 3 (3 / 4) (5 / 6) (3 / 2) := by
    refine ⟨by norm_num, by norm_num, fun x y _ _ => ?_⟩
    simp only [qdReduced, qdSquareCost]
    nlinarith [sq_nonneg (x - 5 / 6), sq_nonneg (y - 3 / 2)]
  obtain ⟨hopt, hsoc, hlow⟩ := claim_3_3_3_d qdSquareCost (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hred
  refine ⟨?_, hsoc, ?_⟩
  · convert hopt using 2 <;> norm_num
  · refine hlow (by norm_num) ?_ 1 (by norm_num) fun s _ => ?_
    · exact (Real.hasDerivAt_sqrt (by simp [qdSquareCost])).differentiableAt
    · simp only [qdSquareCost]
      nlinarith [sq_nonneg (s - 1)]

/-! ### Individual rationality (p. 152) -/

/-- **Claim** (Tirole, §3.3.3.2, p. 152), quantity model. With any set of types, incentive
compatibility and individual rationality of the lowest-demand type `i₀` imply individual
rationality of every type (higher types get more net surplus from `i₀`'s bundle, given
`V(q_{i₀}) ≥ 0`). -/
theorem claim_3_3_3_2_a {ι : Type*} {V : ℝ → ℝ} {θ q T : ι → ℝ} {i₀ : ι}
    (hlow : ∀ i, θ i₀ ≤ θ i) (hV : 0 ≤ V (q i₀))
    (hIC : ∀ i, ntUtil V (θ i) (q i₀) (T i₀) ≤ ntUtil V (θ i) (q i) (T i))
    (hIR : 0 ≤ ntUtil V (θ i₀) (q i₀) (T i₀)) (i : ι) : 0 ≤ ntUtil V (θ i) (q i) (T i) := by
  have h := hIC i
  unfold ntUtil at *
  nlinarith [mul_nonneg (sub_nonneg.2 (hlow i)) hV]

/-- **Claim** (Tirole, §3.3.3.2, p. 152), quality model: the same with `U = θs − p` and
qualities `s ≥ 0`. -/
theorem claim_3_3_3_2_b {ι : Type*} {θ s p : ι → ℝ} {i₀ : ι} (hlow : ∀ i, θ i₀ ≤ θ i)
    (hs : 0 ≤ s i₀) (hIC : ∀ i, qdUtil (θ i) (s i₀) (p i₀) ≤ qdUtil (θ i) (s i) (p i))
    (hIR : 0 ≤ qdUtil (θ i₀) (s i₀) (p i₀)) (i : ι) : 0 ≤ qdUtil (θ i) (s i) (p i) := by
  have h := hIC i
  unfold qdUtil at *
  nlinarith [mul_nonneg (sub_nonneg.2 (hlow i)) hs]

/-- The Chiang-Spatt utility `v(θ) − θt − p` of a consumer with unit demand, valuation `v(θ)`,
waiting time `t` and price `p` (Tirole, p. 151, fn. 36). -/
def csUtil (v : ℝ → ℝ) (θ t p : ℝ) : ℝ := v θ - θ * t - p

/-- **Footnote 36** (Tirole, p. 151), the Chiang-Spatt model `v(θ) − θt − p` (`v' > 0`): the
consumers with the highest willingness to pay are those with the highest distaste for waiting.
Precisely, type `θ₂ > θ₁` values a reduction of the waiting time more,
`[U(θ₂, t, p) − U(θ₂, t', p')] − [U(θ₁, t, p) − U(θ₁, t', p')] = (θ₂ − θ₁)(t' − t)`, and gets
more net surplus than `θ₁` from a bundle `(t, p)` iff `(θ₂ − θ₁)t ≤ v(θ₂) − v(θ₁)`. -/
theorem footnote_3_36 (v : ℝ → ℝ) (θ₁ θ₂ t p t' p' : ℝ) :
    (csUtil v θ₂ t p - csUtil v θ₂ t' p') - (csUtil v θ₁ t p - csUtil v θ₁ t' p') =
        (θ₂ - θ₁) * (t' - t) ∧
      (csUtil v θ₁ t p ≤ csUtil v θ₂ t p ↔ (θ₂ - θ₁) * t ≤ v θ₂ - v θ₁) := by
  unfold csUtil
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Claim** (Tirole, §3.3.3.2, p. 152), "it is not clear that the high-demand consumer
derives more net surplus": in the waiting-time model individual rationality of the lowest type
does not imply that of higher types. With `v(θ) = 3 + θ` (`v' = 1 > 0`), `θ₁ = 1`, `θ₂ = 2` and
the single bundle `t = 2`, `p = 2` (incentive compatibility is trivial), type `θ₁` gets `0`
and type `θ₂` gets `−1`. -/
theorem claim_3_3_3_2_c :
    StrictMono (fun θ : ℝ => 3 + θ) ∧ (∀ θ : ℝ, HasDerivAt (fun x : ℝ => 3 + x) 1 θ) ∧
      0 ≤ csUtil (fun θ => 3 + θ) 1 2 2 ∧ csUtil (fun θ => 3 + θ) 2 2 2 < 0 := by
  refine ⟨fun a b h => by simpa using h, fun θ => by simpa using (hasDerivAt_id θ).const_add 3,
    by norm_num [csUtil], by norm_num [csUtil]⟩

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonlinear tariffs with a continuum of types

Tirole, Supplementary Section §3.5.1.2, pp. 154-157 (up to "More General Demand Functions").

The taste `θ` has density `f > 0` and distribution function `F` on `[θ̲, θ̄]`; this is MWG's
`TypeDensity` (MWG Ch 23). A menu is a quantity schedule `q(θ) ≥ 0` and a payment schedule
`T(θ) = T(q(θ))`; type `θ` reporting `θ̂` gets `θV(q(θ̂)) − T(θ̂)` (`ntUtil`), its own bundle
gives `U(θ)` (`ncU`). Individual rationality (3.7) is `NCIR`, incentive compatibility (3.9) is
`NCIC`, profit `Πᵐ = ∫ (T(q(θ)) − cq(θ)) f(θ) dθ` is `ncProfit`, and `NCFeasible` adds the
integrability needed for `Πᵐ`. The integrand of the integrated-by-parts profit,
`[θV(q) − cq]f(θ) − V(q)[1 − F(θ)]`, is `ncVirtualSurplus`; the payment defined by (3.13) with
`U(θ̲) = 0` is `ncTariff`.

The model is MWG's Example 23.F.1 with effort `e = q`, `g = V`, transfer `t = −T` and principal
payoff `v(q) = −cq` (`eq_3_9`, `nc_U_eq_ocU`, `nc_profit_eq_ocPayoff`, `nc_feasible_ocFeasible`);
MWG's results are imported, not re-proved.

* (3.8) suffices for (3.7) (`eq_3_8`); fn 48: `q` nondecreasing and a.e. differentiable,
  `T` nondecreasing in `q` (`footnote_3_48`, `footnote_3_48_tariff`); (3.10), (3.11).
* Necessity: IC iff `V(q(·))` nondecreasing and `U(θ) = U(θ̲) + ∫_{θ̲}^{θ} V(q(u)) du`
  (`eq_3_13_iff`); (3.13) (`eq_3_13`); `U(θ̲) = 0` at an optimum (`nc_U_lo_eq_zero`); `U` is
  convex (`nc_U_convexOn`); the envelope formula (3.12) at every differentiability point of `U`
  (`eq_3_12`) and almost everywhere (`eq_3_12_ae`); fn 50 (`footnote_3_50`).
* p. 156: `Πᵐ` rewritten (`claim_3_5_1_2_b`) and integrated by parts (`claim_3_5_1_2_c`,
  `footnote_3_51`); the sufficiency theorem (`claim_3_5_1_2_d`): a nondecreasing `V(q(·))` that
  maximises the virtual surplus pointwise, with `T` from (3.13), is IC, IR and optimal among all
  feasible menus; conversely every optimal menu maximises it almost everywhere
  (`claim_3_5_1_2_d_necessity`); (3.14) (`eq_3_14`); marginal willingness to pay above cost
  except at `θ̄` (`claim_3_5_1_2_e`); underprovision (`claim_3_5_1_2_f`); (3.15) (`eq_3_15`);
  an increasing hazard rate gives an increasing `θ − (1 − F)/f` (`claim_3_5_1_2_g`), holds for
  nondecreasing densities and the uniform (`claim_3_5_1_2_h`, `claim_3_5_1_2_h_uniform`) and
  makes `q` nondecreasing (`claim_3_5_1_2_i`); fn 52 (`footnote_3_52`, `footnote_3_52_cross`).
* Instance: `θ` uniform on `[2, 3]`, `V = quadV`, `0 ≤ c ≤ 1`: `q(θ) = 1 − c/(2θ − 3)`,
  `T(θ) = θV(q(θ)) − (θ − 2)/2 − (c²/4)(1/(2θ − 3) − 1)` is feasible and optimal
  (`nc_quad_uniform_instance`).

Departures: integrability of the schedules is assumed explicitly; (3.10) needs `q'(θ) ≠ 0`;
(3.12) is proved where `U` is differentiable (a.e.), not "everywhere"; fn 52's local second-order
condition is replaced by the global argument it leads to; fn 53 is verbal.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory MWG.MechanismDesign

/-! ### The model (pp. 154-155) -/

/-- **Model** (Tirole, §3.5.1.2, p. 155). The utility of type `θ` from his own bundle,
`U(θ) = θV(q(θ)) − T(q(θ))`; `T θ` is the payment `T(q(θ))` of type `θ`. -/
def ncU (V q T : ℝ → ℝ) (θ : ℝ) : ℝ := ntUtil V θ (q θ) (T θ)

/-- **(3.7)** (Tirole, p. 154). Individual rationality: `θV(q(θ)) − T(q(θ)) ≥ 0` for all
`θ ∈ [θ̲, θ̄]`. -/
def NCIR (V q T : ℝ → ℝ) (lo hi : ℝ) : Prop := ∀ θ ∈ Set.Icc lo hi, 0 ≤ ncU V q T θ

/-- **(3.9)** (Tirole, p. 155). Incentive compatibility:
`θV(q(θ)) − T(q(θ)) ≥ θV(q(θ̂)) − T(q(θ̂))` for all `θ, θ̂ ∈ [θ̲, θ̄]`. -/
def NCIC (V q T : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, ∀ θh ∈ Set.Icc lo hi, ntUtil V θ (q θh) (T θh) ≤ ncU V q T θ

/-- **Model** (Tirole, p. 154). The monopolist's profit `Πᵐ = ∫ (T(q(θ)) − cq(θ)) f(θ) dθ`,
as an expectation over the type distribution. -/
noncomputable def ncProfit (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) : ℝ :=
  ∫ θ, (T θ - c * q θ) ∂D.measure

/-- **Model** (Tirole, pp. 154-155). A feasible menu: `q ≥ 0`, (3.9), (3.7), and the
integrability that makes `Πᵐ` (and its integration by parts) meaningful. -/
def NCFeasible (D : TypeDensity) (V q T : ℝ → ℝ) : Prop :=
  (∀ θ, 0 ≤ q θ) ∧ NCIC V q T D.lo D.hi ∧ NCIR V q T D.lo D.hi ∧ Integrable q D.measure ∧
    Integrable T D.measure ∧ Integrable (fun θ => θ * V (q θ)) D.measure ∧
    Integrable (fun θ => V (q θ) * ((1 - D.cdf θ) / D.dens θ)) D.measure

/-- **Model** (Tirole, p. 156). The integrand `[θV(q) − cq]f(θ) − V(q)[1 − F(θ)]` of the
integrated-by-parts profit (the "virtual surplus" at quantity `x`). -/
noncomputable def ncVirtualSurplus (D : TypeDensity) (c : ℝ) (V : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  (θ * V x - c * x) * D.dens θ - V x * (1 - D.cdf θ)

/-- **(3.13)** (Tirole, p. 155). The payment that leaves type `θ` the utility
`U(θ) = ∫_{θ̲}^{θ} V(q(u)) du`: `T(q(θ)) = θV(q(θ)) − ∫_{θ̲}^{θ} V(q(u)) du`. -/
noncomputable def ncTariff (V q : ℝ → ℝ) (lo θ : ℝ) : ℝ := θ * V (q θ) - ∫ u in lo..θ, V (q u)

/-! ### Bridges to MWG Example 23.F.1 -/

/-- **(3.9)** (Tirole, p. 155) is MWG's incentive compatibility `LinearIC` (Proposition 23.D.2)
with `v̄ = V ∘ q` and `t̄ = −T`. -/
theorem eq_3_9 {V q T : ℝ → ℝ} {lo hi : ℝ} :
    NCIC V q T lo hi ↔ LinearIC (fun θ => V (q θ)) (fun θ => -T θ) lo hi := by
  unfold NCIC LinearIC ncU ntUtil
  simp only [← sub_eq_add_neg]

/-- `U(θ)` is MWG's `ocU` with `g = V`, `e = q`, `t = −T`. -/
theorem nc_U_eq_ocU (V q T : ℝ → ℝ) (θ : ℝ) : ncU V q T θ = ocU V q (fun θ => -T θ) θ := by
  unfold ncU ntUtil ocU; ring

/-- `Πᵐ` is MWG's principal payoff with `v(q) = −cq` and `t = −T`. -/
theorem nc_profit_eq_ocPayoff (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) :
    ncProfit D c q T = ocPayoff D (fun x => -c * x) q (fun θ => -T θ) := by
  unfold ncProfit ocPayoff
  congr 1; funext θ; ring

/-- A feasible menu is a feasible contract of MWG Example 23.F.1 (`ū = 0`). -/
theorem nc_feasible_ocFeasible {D : TypeDensity} {V q T : ℝ → ℝ} (c : ℝ)
    (h : NCFeasible D V q T) : OCFeasible D (fun x => -c * x) V 0 q (fun θ => -T θ) := by
  obtain ⟨hq, hIC, hIR, hqi, hT, hθV, hr⟩ := h
  refine ⟨hq, eq_3_9.1 hIC, fun θ hθ => ?_, hqi.const_mul (-c), hT.neg, hθV, hr⟩
  rw [← nc_U_eq_ocU]; exact hIR θ hθ

/-- On `[θ̲, θ̄]` the virtual surplus is `f(θ)(−cx + V(x)J(θ))`, `J` MWG's virtual value
`θ − (1 − F(θ))/f(θ)`. -/
theorem nc_virtualSurplus_eq (D : TypeDensity) (c : ℝ) (V : ℝ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) (x : ℝ) :
    ncVirtualSurplus D c V θ x = D.dens θ * (-c * x + V x * D.virtualValue θ) := by
  have := (D.dens_pos θ hθ).ne'
  unfold ncVirtualSurplus TypeDensity.virtualValue
  field_simp
  ring

/-- Maximising the virtual surplus over `x ≥ 0` is MWG's relaxed problem `max v(x) + g(x)J(θ)`. -/
theorem nc_argmax_iff (D : TypeDensity) (c : ℝ) (V : ℝ → ℝ) {θ x : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) :
    OCArgmax (ncVirtualSurplus D c V θ) x ↔
      OCArgmax (fun y => -c * y + V y * D.virtualValue θ) x := by
  have hd := D.dens_pos θ hθ
  unfold OCArgmax
  simp only [nc_virtualSurplus_eq D c V hθ, mul_le_mul_iff_of_pos_left hd]

/-! ### Constraints, footnote 48, (3.10)-(3.13) -/

/-- **Claim** (Tirole, p. 154). The profit as a weighted integral,
`Πᵐ = ∫_{θ̲}^{θ̄} [T(q(θ)) − cq(θ)] f(θ) dθ`. -/
theorem claim_3_5_1_2_a (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) :
    ncProfit D c q T = ∫ θ in D.lo..D.hi, (T θ - c * q θ) * D.dens θ :=
  D.integral_eq _

/-- **(3.8)** (Tirole, p. 155). It suffices that the lowest type is willing to buy: given (3.9)
and `V(q(θ̲)) ≥ 0`, type `θ` can take type `θ̲`'s bundle and obtain
`θV(q(θ̲)) − T(q(θ̲)) ≥ (θ − θ̲)V(q(θ̲)) ≥ 0`, so (3.7) holds for all `θ`. -/
theorem eq_3_8 {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi) (hlo : lo ≤ hi)
    (hV : 0 ≤ V (q lo)) (h38 : 0 ≤ ncU V q T lo) : NCIR V q T lo hi := by
  intro θ hθ
  have h1 := hIC θ hθ lo ⟨le_rfl, hlo⟩
  have h2 := mul_nonneg (sub_nonneg.2 hθ.1) hV
  unfold ncU ntUtil at *
  nlinarith

/-- **Footnote 48** (Tirole, p. 155). From (3.9), `q` is nondecreasing in `θ` (for `V` strictly
increasing on `q ≥ 0`), hence differentiable almost everywhere. -/
theorem footnote_3_48 {V q T : ℝ → ℝ} {lo hi : ℝ} (hV : StrictMonoOn V (Set.Ici 0))
    (hq : ∀ θ, 0 ≤ q θ) (hIC : NCIC V q T lo hi) :
    MonotoneOn q (Set.Icc lo hi) ∧ ∀ᵐ θ, θ ∈ Set.Ioo lo hi → DifferentiableAt ℝ q θ := by
  have hm : MonotoneOn q (Set.Icc lo hi) :=
    (oc_monotone_comp_iff hV hq).1 (eq_23_F_3.1 (eq_3_9.1 hIC)).1
  refine ⟨hm, ?_⟩
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  exact (hθ (Set.Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)

/-- **Footnote 48** (Tirole, p. 155), "`T` must obviously be nondecreasing in `q`": under (3.9),
with `θ̲ ≥ 0` and `V` nondecreasing on `q ≥ 0`, a type buying more pays at least as much. -/
theorem nc_tariff_le_of_quantity_le {V q T : ℝ → ℝ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hV : MonotoneOn V (Set.Ici 0)) (hq : ∀ θ, 0 ≤ q θ) (hIC : NCIC V q T lo hi)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Set.Icc lo hi) (h2 : θ₂ ∈ Set.Icc lo hi) (hq12 : q θ₁ ≤ q θ₂) :
    T θ₁ ≤ T θ₂ := by
  have h := hIC θ₁ h1 θ₂ h2
  have hVle := hV (Set.mem_Ici.2 (hq θ₁)) (Set.mem_Ici.2 (hq θ₂)) hq12
  have := mul_le_mul_of_nonneg_left hVle (hlo.trans h1.1)
  unfold ncU ntUtil at h
  linarith

/-- **Footnote 48** (Tirole, p. 155), for the payment: under (3.9), with `θ̲ ≥ 0` and `V`
strictly increasing on `q ≥ 0`, the payment `T(q(θ))` is nondecreasing in `θ`, hence
differentiable almost everywhere. -/
theorem footnote_3_48_tariff {V q T : ℝ → ℝ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hV : StrictMonoOn V (Set.Ici 0)) (hq : ∀ θ, 0 ≤ q θ) (hIC : NCIC V q T lo hi) :
    MonotoneOn T (Set.Icc lo hi) ∧ ∀ᵐ θ, θ ∈ Set.Ioo lo hi → DifferentiableAt ℝ T θ := by
  have hqm := (footnote_3_48 hV hq hIC).1
  have hm : MonotoneOn T (Set.Icc lo hi) := fun a ha b hb hab =>
    nc_tariff_le_of_quantity_le hlo hV.monotoneOn hq hIC ha hb (hqm ha hb hab)
  refine ⟨hm, ?_⟩
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  exact (hθ (Set.Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)

/-- **(3.10)** (Tirole, p. 155). With a tariff function `T(·)` of the quantity, if the
schedule `q(·)` and `T(·)` are differentiable (at `θ` and `q(θ)`) and `q'(θ) ≠ 0`, the
incentive constraint at an interior `θ` gives `θV'(q(θ)) − T'(q(θ)) = 0`. -/
theorem eq_3_10 {V q Tf : ℝ → ℝ} {lo hi θ q' v τ : ℝ}
    (hIC : NCIC V q (fun x => Tf (q x)) lo hi) (hθ : θ ∈ Set.Ioo lo hi)
    (hq : HasDerivAt q q' θ) (hq' : q' ≠ 0) (hV : HasDerivAt V v (q θ))
    (hT : HasDerivAt Tf τ (q θ)) : θ * v - τ = 0 := by
  have hmax : IsLocalMax (fun x => θ * V (q x) - Tf (q x)) θ := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with x hx
    exact hIC θ (Set.Ioo_subset_Icc_self hθ) x hx
  have hd : HasDerivAt (fun x => θ * V (q x) - Tf (q x)) ((θ * v - τ) * q') θ := by
    exact (((hV.comp θ hq).const_mul θ).sub (hT.comp θ hq)).congr_deriv (by ring)
  rcases mul_eq_zero.1 (hmax.hasDerivAt_eq_zero hd) with h | h
  · exact h
  · exact absurd h hq'

/-- **(3.11)** (Tirole, p. 155). With `α` the inverse of the quantity function
(`α(q(θ)) = θ`), (3.10) reads `T'(q) = α(q)V'(q)` at `q = q(θ)`. -/
theorem eq_3_11 {V q Tf α : ℝ → ℝ} {lo hi θ q' v τ : ℝ}
    (hIC : NCIC V q (fun x => Tf (q x)) lo hi) (hθ : θ ∈ Set.Ioo lo hi)
    (hq : HasDerivAt q q' θ) (hq' : q' ≠ 0) (hV : HasDerivAt V v (q θ))
    (hT : HasDerivAt Tf τ (q θ)) (hα : α (q θ) = θ) : τ = α (q θ) * v := by
  have := eq_3_10 hIC hθ hq hq' hV hT
  rw [hα]; linarith

/-- **Claim** (Tirole, p. 155), `U(θ) = max_{θ̂} [θV(q(θ̂)) − T(q(θ̂))]`: as a maximum of affine
functions of `θ`, `U` is convex on `[θ̲, θ̄]` under (3.9). -/
theorem nc_U_convexOn {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi) :
    ConvexOn ℝ (Set.Icc lo hi) (ncU V q T) := by
  refine ⟨convex_Icc lo hi, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Set.Icc lo hi := convex_Icc lo hi hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hIC x hx _ hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hIC y hy _ hz) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold ncU ntUtil at h1 h2 ⊢
  have e : (a * x + b * y) * V (q (a * x + b * y)) - T (a * x + b * y) =
      a * (x * V (q (a * x + b * y)) - T (a * x + b * y)) +
        b * (y * V (q (a * x + b * y)) - T (a * x + b * y)) := by
    rw [← sub_eq_zero]; linear_combination (T (a * x + b * y)) * hab
  rw [e]
  linarith

/-- **(3.12)** (Tirole, p. 155), the envelope theorem: under (3.9), at every interior `θ` where
`U` is differentiable, `U'(θ) = V(q(θ))`. -/
theorem eq_3_12 {V q T : ℝ → ℝ} {lo hi θ d : ℝ} (hIC : NCIC V q T lo hi)
    (hθ : θ ∈ Set.Ioo lo hi) (hU : HasDerivAt (ncU V q T) d θ) : d = V (q θ) := by
  have hmin : IsLocalMin (fun x => ncU V q T x - x * V (q θ)) θ := by
    filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with x hx
    have := hIC x hx θ (Set.Ioo_subset_Icc_self hθ)
    simp only [ncU, ntUtil] at this ⊢
    linarith
  have hd : HasDerivAt (fun x => ncU V q T x - x * V (q θ)) (d - 1 * V (q θ)) θ :=
    hU.sub ((hasDerivAt_id' θ).mul_const _)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

/-- **(3.12)** (Tirole, p. 155), almost everywhere: under (3.9) and `V(q(θ)) ≥ 0`, `U` is
nondecreasing, hence differentiable almost everywhere, and `U'(θ) = V(q(θ))` for almost every
interior `θ`. -/
theorem eq_3_12_ae {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi)
    (hV : ∀ θ ∈ Set.Icc lo hi, 0 ≤ V (q θ)) :
    ∀ᵐ θ, θ ∈ Set.Ioo lo hi → HasDerivAt (ncU V q T) (V (q θ)) θ := by
  have hm : MonotoneOn (ncU V q T) (Set.Icc lo hi) := by
    intro x hx y hy hxy
    have h1 := hIC y hy x hx
    have h2 := mul_nonneg (sub_nonneg.2 hxy) (hV x hx)
    unfold ncU ntUtil at *
    nlinarith
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with θ hθ hmem
  have hd := (hθ (Set.Ioo_subset_Icc_self hmem)).differentiableAt (Icc_mem_nhds hmem.1 hmem.2)
  have := eq_3_12 hIC hmem hd.hasDerivAt
  rw [← this]
  exact hd.hasDerivAt

/-- **(3.12)-(3.13)** (Tirole, p. 155), necessity and sufficiency (MWG (23.F.3)): the menu
satisfies (3.9) iff `V(q(·))` is nondecreasing and `U(θ) = U(θ̲) + ∫_{θ̲}^{θ} V(q(u)) du`. -/
theorem eq_3_13_iff {V q T : ℝ → ℝ} {lo hi : ℝ} :
    NCIC V q T lo hi ↔ MonotoneOn (fun θ => V (q θ)) (Set.Icc lo hi) ∧
      ∀ θ ∈ Set.Icc lo hi, ncU V q T θ = ncU V q T lo + ∫ u in lo..θ, V (q u) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := eq_23_F_3.1 (eq_3_9.1 h)
    exact ⟨h1, fun θ hθ => by simpa only [nc_U_eq_ocU] using h2 θ hθ⟩
  · rintro ⟨h1, h2⟩
    refine eq_3_9.2 (eq_23_F_3.2 ⟨h1, fun θ hθ => ?_⟩)
    simpa only [nc_U_eq_ocU] using h2 θ hθ

/-- **(3.13)** (Tirole, p. 155). Under (3.9) and `U(θ̲) = 0`,
`U(θ) = ∫_{θ̲}^{θ} V(q(u)) du`. -/
theorem eq_3_13 {V q T : ℝ → ℝ} {lo hi : ℝ} (hIC : NCIC V q T lo hi)
    (h0 : ncU V q T lo = 0) : ∀ θ ∈ Set.Icc lo hi, ncU V q T θ = ∫ u in lo..θ, V (q u) := by
  intro θ hθ
  rw [(eq_3_13_iff.1 hIC).2 θ hθ, h0, zero_add]

/-- **Claim** (Tirole, p. 155), "use is made of the individual rationality constraint
(`U(θ̲) = 0`)": a profit-maximising feasible menu leaves the lowest type no surplus (otherwise
raise every payment by `U(θ̲)`), given `V ≥ 0` on `q ≥ 0`. -/
theorem nc_U_lo_eq_zero (D : TypeDensity) {c : ℝ} {V q T : ℝ → ℝ}
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (hf : NCFeasible D V q T)
    (hopt : ∀ q' T', NCFeasible D V q' T' → ncProfit D c q' T' ≤ ncProfit D c q T) :
    ncU V q T D.lo = 0 := by
  have := D.isProbabilityMeasure
  obtain ⟨hq, hIC, hIR, hqi, hT, hθV, hr⟩ := hf
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  by_contra hne
  have hpos : 0 < ncU V q T D.lo := lt_of_le_of_ne (hIR _ hlo) (Ne.symm hne)
  set δ := ncU V q T D.lo with hδ
  have hfeas : NCFeasible D V q (fun θ => T θ + δ) := by
    refine ⟨hq, fun θ hθ θh hθh => ?_, fun θ hθ => ?_, hqi, hT.add (integrable_const _), hθV,
      hr⟩
    · have := hIC θ hθ θh hθh
      unfold ncU ntUtil at this ⊢
      linarith
    · have h1 := hIC θ hθ D.lo hlo
      have h2 := mul_nonneg (sub_nonneg.2 hθ.1) (hV0 _ (hq D.lo))
      simp only [ncU, ntUtil, hδ] at h1 h2 ⊢
      nlinarith
  have h := hopt q _ hfeas
  unfold ncProfit at h
  have e : ∫ θ, (T θ + δ - c * q θ) ∂D.measure = ∫ θ, (T θ - c * q θ) ∂D.measure + δ := by
    have e1 : ∫ θ, ((T θ - c * q θ) + δ) ∂D.measure =
        ∫ θ, (T θ - c * q θ) ∂D.measure + ∫ _θ, δ ∂D.measure :=
      integral_add (hT.sub (hqi.const_mul c)) (integrable_const δ)
    rw [integral_const, probReal_univ, one_smul] at e1
    rw [← e1]
    congr 1; funext θ; ring
  rw [e] at h
  linarith

/-- **Footnote 50** (Tirole, p. 155). The two-type analogue of (3.13): at an optimal two-type
menu, `U(θ₁) = 0` and `U(θ₂) = U(θ₁) + (θ₂ − θ₁)V(q(θ₁))` (`claim_3_5_1_1_c`). -/
theorem footnote_3_50 {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (h12 : θ₁ ≤ θ₂) (hV1 : 0 ≤ V q₁) (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ntUtil V θ₁ q₁ T₁ = 0 ∧
      ntUtil V θ₂ q₂ T₂ = ntUtil V θ₁ q₁ T₁ + (θ₂ - θ₁) * V q₁ := by
  obtain ⟨e1, -, e3⟩ := claim_3_5_1_1_c hl0 hl1 h12 hV1 h
  exact ⟨e1, by rw [e1, e3, zero_add]⟩

/-! ### The optimal schedule (p. 156) -/

/-- **Claim** (Tirole, p. 156). For an incentive-compatible menu with `U(θ̲) = 0`,
`T(q(θ)) = θV(q(θ)) − U(θ)` and
`Πᵐ = ∫_{θ̲}^{θ̄} (θV(q(θ)) − ∫_{θ̲}^{θ} V(q(u)) du − cq(θ)) f(θ) dθ`. -/
theorem claim_3_5_1_2_b (D : TypeDensity) (c : ℝ) {V q T : ℝ → ℝ}
    (hIC : NCIC V q T D.lo D.hi) (h0 : ncU V q T D.lo = 0) :
    ncProfit D c q T = ∫ θ in D.lo..D.hi,
      (θ * V (q θ) - (∫ u in D.lo..θ, V (q u)) - c * q θ) * D.dens θ := by
  rw [claim_3_5_1_2_a]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le D.lo_lt_hi.le] at hθ
  have := eq_3_13 hIC h0 θ hθ
  unfold ncU ntUtil at this
  rw [show T θ = θ * V (q θ) - ∫ u in D.lo..θ, V (q u) by linarith]

/-- **Claim** (Tirole, p. 156), integrating by parts: for a feasible menu with `U(θ̲) = 0`,
`Πᵐ = ∫_{θ̲}^{θ̄} {[θV(q(θ)) − cq(θ)] f(θ) − V(q(θ))[1 − F(θ)]} dθ` (via MWG (23.F.4), whose
Fubini argument needs no differentiability). -/
theorem claim_3_5_1_2_c (D : TypeDensity) (c : ℝ) {V q T : ℝ → ℝ} (h : NCFeasible D V q T)
    (h0 : ncU V q T D.lo = 0) :
    ncProfit D c q T = ∫ θ in D.lo..D.hi, ncVirtualSurplus D c V θ (q θ) := by
  obtain ⟨-, hIC, -, hqi, hT, hθV, hr⟩ := h
  rw [nc_profit_eq_ocPayoff, eq_23_F_4 (v := fun x => -c * x) D (eq_3_9.1 hIC)
    (hqi.const_mul (-c)) hT.neg hθV hr, ← nc_U_eq_ocU, h0, sub_zero, D.integral_eq]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le D.lo_lt_hi.le] at hθ
  rw [nc_virtualSurplus_eq D c V hθ]
  ring

/-- **Footnote 51** (Tirole, p. 156). In the integration by parts `−[1 − F(θ)]` is taken as the
integral of `f(θ)dθ`: `−[1 − F(θ)] − (−[1 − F(θ̲)]) = ∫_{θ̲}^{θ} f`, and the boundary term
vanishes at `θ̄`: `−[1 − F(θ̄)] = 0`. -/
theorem footnote_3_51 (D : TypeDensity) (θ : ℝ) :
    -(1 - D.cdf θ) - -(1 - D.cdf D.lo) = ∫ s in D.lo..θ, D.dens s ∧ -(1 - D.cdf D.hi) = 0 := by
  have h0 : D.cdf D.lo = 0 := intervalIntegral.integral_same
  have h1 : D.cdf D.hi = 1 := D.integral_dens
  refine ⟨?_, by rw [h1]; ring⟩
  rw [h0]
  change _ = D.cdf θ
  ring

/-- **Claim** (Tirole, p. 156), the main sufficiency theorem. Let `q ≥ 0` maximise the virtual
surplus `[θV(q) − cq]f(θ) − V(q)[1 − F(θ)]` pointwise for every `θ`, with `V(q(·))`
nondecreasing and `V(q(θ)) ≥ 0`, and define `T` by (3.13) (`U(θ̲) = 0`). Then (given the
integrability of `q`, `T`, `θV(q)` and `V(q)(1 − F)/f`) the menu is incentive compatible,
individually rational, leaves `U(θ̲) = 0`, and maximises `Πᵐ` among all feasible menus. -/
theorem claim_3_5_1_2_d (D : TypeDensity) (c : ℝ) {V q : ℝ → ℝ} (hq : ∀ θ, 0 ≤ q θ)
    (hmono : MonotoneOn (fun θ => V (q θ)) (Set.Icc D.lo D.hi))
    (hV : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ V (q θ))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c V θ) (q θ))
    (hqi : Integrable q D.measure) (hTi : Integrable (ncTariff V q D.lo) D.measure)
    (hθV : Integrable (fun θ => θ * V (q θ)) D.measure)
    (hr : Integrable (fun θ => V (q θ) * ((1 - D.cdf θ) / D.dens θ)) D.measure) :
    NCFeasible D V q (ncTariff V q D.lo) ∧ ncU V q (ncTariff V q D.lo) D.lo = 0 ∧
      ∀ q' T', NCFeasible D V q' T' →
        ncProfit D c q' T' ≤ ncProfit D c q (ncTariff V q D.lo) := by
  have hU : ∀ θ, ncU V q (ncTariff V q D.lo) θ = ∫ u in D.lo..θ, V (q u) := by
    intro θ; unfold ncU ntUtil ncTariff; ring
  have hIC : NCIC V q (ncTariff V q D.lo) D.lo D.hi := by
    refine eq_3_13_iff.2 ⟨hmono, fun θ _ => ?_⟩
    rw [hU, hU, intervalIntegral.integral_same, zero_add]
  have hIR : NCIR V q (ncTariff V q D.lo) D.lo D.hi := by
    intro θ hθ
    rw [hU]
    exact intervalIntegral.integral_nonneg hθ.1 fun u hu => hV u ⟨hu.1, hu.2.trans hθ.2⟩
  have hfeas : NCFeasible D V q (ncTariff V q D.lo) := ⟨hq, hIC, hIR, hqi, hTi, hθV, hr⟩
  have h0 : ncU V q (ncTariff V q D.lo) D.lo = 0 := by rw [hU, intervalIntegral.integral_same]
  refine ⟨hfeas, h0, fun q' T' h' => ?_⟩
  rw [nc_profit_eq_ocPayoff, nc_profit_eq_ocPayoff]
  exact example_23_F_1 D (nc_feasible_ocFeasible c hfeas) (by rw [← nc_U_eq_ocU]; exact h0)
    (fun θ hθ => (nc_argmax_iff D c V hθ).1 (hmax θ hθ)) (nc_feasible_ocFeasible c h')

/-- **Claim** (Tirole, p. 156), "the maximization of `Πᵐ` ... requires that the term under the
integral be maximized with respect to `q(θ)` for all `θ`", in its precise (almost everywhere)
form: when a schedule `q*` as in `claim_3_5_1_2_d` exists and `V ≥ 0` on `q ≥ 0`, every optimal
feasible menu maximises the virtual surplus at almost every type. -/
theorem claim_3_5_1_2_d_necessity (D : TypeDensity) (c : ℝ) {V qs q T : ℝ → ℝ}
    (hV0 : ∀ x, 0 ≤ x → 0 ≤ V x) (hqs : ∀ θ, 0 ≤ qs θ)
    (hmono : MonotoneOn (fun θ => V (qs θ)) (Set.Icc D.lo D.hi))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c V θ) (qs θ))
    (hqi : Integrable qs D.measure) (hTi : Integrable (ncTariff V qs D.lo) D.measure)
    (hθV : Integrable (fun θ => θ * V (qs θ)) D.measure)
    (hr : Integrable (fun θ => V (qs θ) * ((1 - D.cdf θ) / D.dens θ)) D.measure)
    (hf : NCFeasible D V q T)
    (hopt : ∀ q' T', NCFeasible D V q' T' → ncProfit D c q' T' ≤ ncProfit D c q T) :
    ∀ᵐ θ ∂D.measure, OCArgmax (ncVirtualSurplus D c V θ) (q θ) := by
  obtain ⟨hfs, h0s, hopts⟩ := claim_3_5_1_2_d D c hqs hmono (fun θ _ => hV0 _ (hqs θ)) hmax hqi
    hTi hθV hr
  have h0 := nc_U_lo_eq_zero D hV0 hf hopt
  have heq := le_antisymm (hopts q T hf) (hopt _ _ hfs)
  obtain ⟨hq, hIC, -, hqi', hT', hθV', hr'⟩ := hf
  obtain ⟨-, hICs, -, -, -, -, -⟩ := hfs
  have hae : ∀ᵐ θ ∂D.measure, θ ∈ Set.Icc D.lo D.hi := mem_ae_iff.2 D.measure_compl_Icc
  rw [nc_profit_eq_ocPayoff, nc_profit_eq_ocPayoff,
    eq_23_F_4 (v := fun x => -c * x) D (eq_3_9.1 hIC) (hqi'.const_mul (-c)) hT'.neg hθV' hr',
    eq_23_F_4 (v := fun x => -c * x) D (eq_3_9.1 hICs) (hqi.const_mul (-c)) hTi.neg hθV hr,
    ← nc_U_eq_ocU, ← nc_U_eq_ocU, h0, h0s, sub_zero, sub_zero] at heq
  have hle : (fun θ => -c * q θ + V (q θ) * D.virtualValue θ) ≤ᵐ[D.measure]
      fun θ => -c * qs θ + V (qs θ) * D.virtualValue θ := by
    filter_upwards [hae] with θ hθ
    exact ((nc_argmax_iff D c V hθ).1 (hmax θ hθ)).2 (q θ) (hq θ)
  have he := (integral_eq_iff_of_ae_le
    (oc_integrable_vJ (v := fun x => -c * x) D (hqi'.const_mul (-c)) hθV' hr')
    (oc_integrable_vJ (v := fun x => -c * x) D (hqi.const_mul (-c)) hθV hr) hle).1 heq
  filter_upwards [he, hae] with θ he hθ
  refine (nc_argmax_iff D c V hθ).2 ⟨hq θ, fun y hy => ?_⟩
  have := ((nc_argmax_iff D c V hθ).1 (hmax θ hθ)).2 y hy
  simp only at he this ⊢
  linarith

/-- **(3.14)** (Tirole, p. 156). If `x > 0` maximises the virtual surplus at `θ` and `V` has
derivative `V'(x)` there, then `θV'(x) = c + ((1 − F(θ))/f(θ))V'(x)`. -/
theorem eq_3_14 (D : TypeDensity) {c : ℝ} {V : ℝ → ℝ} {θ x v : ℝ}
    (hθ : θ ∈ Set.Icc D.lo D.hi) (hx : 0 < x) (hv : HasDerivAt V v x)
    (hmax : OCArgmax (ncVirtualSurplus D c V θ) x) :
    θ * v = c + (1 - D.cdf θ) / D.dens θ * v := by
  have hd := D.dens_pos θ hθ
  unfold OCArgmax ncVirtualSurplus at hmax
  have hloc : IsLocalMax (fun y => (θ * V y - c * y) * D.dens θ - V y * (1 - D.cdf θ)) x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hmax.2 y (le_of_lt hy)
  have hder : HasDerivAt (fun y => (θ * V y - c * y) * D.dens θ - V y * (1 - D.cdf θ))
      ((θ * v - c * 1) * D.dens θ - v * (1 - D.cdf θ)) x :=
    (((hv.const_mul θ).sub ((hasDerivAt_id' x).const_mul c)).mul_const (D.dens θ)).sub
      (hv.mul_const (1 - D.cdf θ))
  have h0 := hloc.hasDerivAt_eq_zero hder
  have h1 : (1 - D.cdf θ) / D.dens θ * v = θ * v - c := by
    rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
    linear_combination (-1 : ℝ) * h0
  linarith

/-- **Claim** (Tirole, p. 156). Under (3.14) with `V'(q(θ)) > 0`, the marginal willingness to pay
exceeds marginal cost, `θV'(q(θ)) > c`, except for the highest type, where `θ̄V'(q(θ̄)) = c`. -/
theorem claim_3_5_1_2_e (D : TypeDensity) {c θ v : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (hv : 0 < v) (h : θ * v = c + (1 - D.cdf θ) / D.dens θ * v) :
    (θ < D.hi → c < θ * v) ∧ (θ = D.hi → θ * v = c) := by
  refine ⟨fun hlt => ?_, fun he => ?_⟩
  · have := mul_pos (div_pos (oc_one_sub_cdf_pos D hθ hlt) (D.dens_pos θ hθ)) hv
    linarith
  · have h1 : D.cdf D.hi = 1 := D.integral_dens
    rw [he, h1] at h
    rw [he]
    norm_num at h
    exact h

/-- **Claim** (Tirole, p. 156), "the monopolist induces consumers to purchase a suboptimal
quantity": with `V` strictly increasing on `q ≥ 0`, for `θ < θ̄` a maximiser `x` of the virtual
surplus is at most the socially optimal quantity `y` (the type's demand at price `c`), strictly
when `x > 0` and `V'(x) > 0`. -/
theorem claim_3_5_1_2_f (D : TypeDensity) {c : ℝ} {V : ℝ → ℝ}
    (hV : StrictMonoOn V (Set.Ici 0)) {θ x y : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (hlt : θ < D.hi) (hx : OCArgmax (ncVirtualSurplus D c V θ) x)
    (hy : IsTypeDemand V θ c y) :
    x ≤ y ∧ ∀ v, 0 < x → HasDerivAt V v x → 0 < v → x < y := by
  have e : (fun e => -c * e + V e * θ) = typeNetSurplus V θ c := by
    funext e; unfold typeNetSurplus; ring
  have hy' : OCArgmax (fun e => -c * e + V e * θ) y := by rw [e]; exact hy
  have hle := example_23_F_1_le_firstBest (v := fun e => -c * e) D hV hθ hlt
    ((nc_argmax_iff D c V hθ).1 hx) hy'
  refine ⟨hle, fun v hx0 hv hvpos => lt_of_le_of_ne hle fun hxy => ?_⟩
  have h1 := eq_3_14 D hθ hx0 hv hx
  subst hxy
  have h2 := nt_demand_foc hv hx0 hy
  have := mul_pos (div_pos (oc_one_sub_cdf_pos D hθ hlt) (D.dens_pos θ hθ)) hvpos
  linarith

/-- **(3.15)** (Tirole, p. 156). With the marginal price `p = T'(q(θ)) = θV'(q(θ))` (consumer
optimisation, (3.10)), (3.14) becomes `(p − c)/p = (1 − F(θ))/(θf(θ))` (for `θ > 0`,
`V'(q(θ)) > 0`). -/
theorem eq_3_15 (D : TypeDensity) {c θ v p : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) (hθ0 : 0 < θ)
    (hv : 0 < v) (hp : p = θ * v) (h : θ * v = c + (1 - D.cdf θ) / D.dens θ * v) :
    (p - c) / p = (1 - D.cdf θ) / (θ * D.dens θ) := by
  have hd := (D.dens_pos θ hθ).ne'
  subst hp
  rw [show θ * v - c = (1 - D.cdf θ) / D.dens θ * v by linarith]
  field_simp

/-- **Claim** (Tirole, p. 156). If the hazard rate `f/(1 − F)` is nondecreasing on `[θ̲, θ̄)`,
then `(1 − F)/f` is nonincreasing on `[θ̲, θ̄]` and `θ − (1 − F(θ))/f(θ)` is strictly
increasing. -/
theorem claim_3_5_1_2_g (D : TypeDensity)
    (hhaz : MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi)) :
    AntitoneOn (fun θ => (1 - D.cdf θ) / D.dens θ) (Set.Icc D.lo D.hi) ∧
      StrictMonoOn D.virtualValue (Set.Icc D.lo D.hi) := by
  have hanti : AntitoneOn (fun θ => (1 - D.cdf θ) / D.dens θ) (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    simp only
    rcases eq_or_lt_of_le hb.2 with hbe | hblt
    · have h1 : D.cdf D.hi = 1 := D.integral_dens
      rw [hbe, h1, sub_self, zero_div]
      exact div_nonneg (oc_one_sub_cdf_nonneg D ha) (D.dens_pos a ha).le
    · have halt : a < D.hi := lt_of_le_of_lt hab hblt
      have h := hhaz ⟨ha.1, halt⟩ ⟨hb.1, hblt⟩ hab
      simp only at h
      rw [← inv_div (D.dens b), ← inv_div (D.dens a)]
      exact inv_anti₀ (div_pos (D.dens_pos a ha) (oc_one_sub_cdf_pos D ha halt)) h
  refine ⟨hanti, fun a ha b hb hab => ?_⟩
  have := hanti ha hb hab.le
  simp only at this
  simp only [TypeDensity.virtualValue]
  linarith

/-- **Claim** (Tirole, p. 156), "any distribution with nondecreasing density" has a
nondecreasing hazard rate `f/(1 − F)` on `[θ̲, θ̄)`. -/
theorem claim_3_5_1_2_h (D : TypeDensity) (hf : MonotoneOn D.dens (Set.Icc D.lo D.hi)) :
    MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi) := by
  intro a ha b hb hab
  have ha' : a ∈ Set.Icc D.lo D.hi := Set.Ico_subset_Icc_self ha
  have hb' : b ∈ Set.Icc D.lo D.hi := Set.Ico_subset_Icc_self hb
  have hFa := oc_one_sub_cdf_pos D ha' ha.2
  have hFb := oc_one_sub_cdf_pos D hb' hb.2
  have hsplit : D.cdf b = D.cdf a + ∫ s in a..b, D.dens s :=
    (intervalIntegral.integral_add_adjacent_intervals D.integrable_dens.intervalIntegrable
      D.integrable_dens.intervalIntegrable).symm
  have hI : 0 ≤ ∫ s in a..b, D.dens s :=
    intervalIntegral.integral_nonneg hab fun s _ => D.dens_nonneg s
  have hfab := hf ha' hb' hab
  have key : D.dens b * (1 - D.cdf a) =
      D.dens b * (1 - D.cdf b) + D.dens b * ∫ s in a..b, D.dens s := by rw [hsplit]; ring
  simp only
  rw [div_le_div_iff₀ hFa hFb]
  linarith [mul_le_mul_of_nonneg_right hfab hFb.le, mul_nonneg (D.dens_nonneg b) hI]

/-- **Claim** (Tirole, p. 156): the uniform distribution has a nondecreasing hazard rate. -/
theorem claim_3_5_1_2_h_uniform {a b : ℝ} (h : a < b) :
    MonotoneOn (fun θ => (uniformDensity a b h).dens θ / (1 - (uniformDensity a b h).cdf θ))
      (Set.Ico a b) := by
  refine claim_3_5_1_2_h (uniformDensity a b h) fun x hx y hy _ => le_of_eq ?_
  change (Set.Icc a b).indicator (fun _ => (b - a)⁻¹) x =
    (Set.Icc a b).indicator (fun _ => (b - a)⁻¹) y
  rw [Set.indicator_of_mem (show x ∈ Set.Icc a b from hx),
    Set.indicator_of_mem (show y ∈ Set.Icc a b from hy)]

/-- **Claim** (Tirole, p. 156), "from equation 3.14 ... `q(θ)` increases with `θ`": with a
nondecreasing hazard rate and `V` strictly increasing on `q ≥ 0`, any pointwise maximiser of the
virtual surplus is nondecreasing in `θ` (monotone comparative statics, MWG `oc_maximizer_mono`). -/
theorem claim_3_5_1_2_i (D : TypeDensity) {c : ℝ} {V q : ℝ → ℝ}
    (hV : StrictMonoOn V (Set.Ici 0))
    (hhaz : MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c V θ) (q θ)) :
    MonotoneOn q (Set.Icc D.lo D.hi) := by
  have hJ := (claim_3_5_1_2_g D hhaz).2
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact oc_maximizer_mono (v := fun x => -c * x) hV (hJ ha hb h)
      ((nc_argmax_iff D c V ha).1 (hmax a ha)) ((nc_argmax_iff D c V hb).1 (hmax b hb))

/-- **Footnote 52** (Tirole, p. 156). With `U(θ, θ̂) = θV(q(θ̂)) − T(q(θ̂))` and the first-order
condition (3.10) at every type, `∂U/∂θ̂(θ, x) = (θ − x)V'(q(x))q'(x)`; in particular
`∂²U/∂θ∂θ̂ = V'(q)q' ≥ 0` when `q` is nondecreasing. -/
theorem footnote_3_52_cross {V q Tf V' T' : ℝ → ℝ} {θ x q'x : ℝ}
    (hq : HasDerivAt q q'x x) (hV : HasDerivAt V (V' (q x)) (q x))
    (hT : HasDerivAt Tf (T' (q x)) (q x)) (hfoc : x * V' (q x) = T' (q x)) :
    HasDerivAt (fun y => θ * V (q y) - Tf (q y)) ((θ - x) * (V' (q x) * q'x)) x := by
  refine (((hV.comp x hq).const_mul θ).sub (hT.comp x hq)).congr_deriv ?_
  rw [← hfoc]; ring

/-- **Footnote 52** (Tirole, p. 156), the global argument: if `q` is differentiable and
nondecreasing (`q' ≥ 0`), `V' ≥ 0`, and the first-order condition (3.10)
`θV'(q(θ)) = T'(q(θ))` holds at every type, then the tariff `T(·)` satisfies all the incentive
constraints (3.9), not only the local ones. -/
theorem footnote_3_52 {V q Tf V' T' q' : ℝ → ℝ} {lo hi : ℝ}
    (hq : ∀ x ∈ Set.Icc lo hi, HasDerivAt q (q' x) x) (hV : ∀ y, HasDerivAt V (V' y) y)
    (hT : ∀ y, HasDerivAt Tf (T' y) y) (hfoc : ∀ x ∈ Set.Icc lo hi, x * V' (q x) = T' (q x))
    (hV' : ∀ x ∈ Set.Icc lo hi, 0 ≤ V' (q x)) (hq' : ∀ x ∈ Set.Icc lo hi, 0 ≤ q' x) :
    NCIC V q (fun x => Tf (q x)) lo hi := by
  intro θ hθ θh hθh
  have hder : ∀ x ∈ Set.Icc lo hi, HasDerivAt (fun y => θ * V (q y) - Tf (q y))
      ((θ - x) * (V' (q x) * q' x)) x := fun x hx =>
    footnote_3_52_cross (hq x hx) (hV (q x)) (hT (q x)) (hfoc x hx)
  have hcont : ContinuousOn (fun y => θ * V (q y) - Tf (q y)) (Set.Icc lo hi) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  change θ * V (q θh) - Tf (q θh) ≤ θ * V (q θ) - Tf (q θ)
  rcases le_total θ θh with h | h
  · have hanti : AntitoneOn (fun y => θ * V (q y) - Tf (q y)) (Set.Icc θ hi) := by
      have hsub : Set.Icc θ hi ⊆ Set.Icc lo hi := Set.Icc_subset_Icc_left hθ.1
      refine antitoneOn_of_deriv_nonpos (convex_Icc θ hi) (hcont.mono hsub) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hder x (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' := hsub (Set.Ioo_subset_Icc_self hx)
        rw [(hder x hx').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1])
          (mul_nonneg (hV' x hx') (hq' x hx'))
    exact hanti ⟨le_rfl, hθ.2⟩ ⟨h, hθh.2⟩ h
  · have hmono : MonotoneOn (fun y => θ * V (q y) - Tf (q y)) (Set.Icc lo θ) := by
      have hsub : Set.Icc lo θ ⊆ Set.Icc lo hi := Set.Icc_subset_Icc_right hθ.2
      refine monotoneOn_of_deriv_nonneg (convex_Icc lo θ) (hcont.mono hsub) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hder x (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' := hsub (Set.Ioo_subset_Icc_self hx)
        rw [(hder x hx').deriv]
        exact mul_nonneg (by linarith [hx.2]) (mul_nonneg (hV' x hx') (hq' x hx'))
    exact hmono ⟨hθh.1, h⟩ ⟨hθ.1, le_rfl⟩ h

/-! ### Instance: uniform types on `[2, 3]` and `V = quadV` -/

/-- The schedule of the instance, `q(θ) = 1 − c/(2θ − 3)` on `[2, 3]` (the denominator is
floored at `1`, which keeps `q` continuous and nonnegative on `ℝ`). -/
noncomputable def ncQuadQ (c θ : ℝ) : ℝ := 1 - c / max 1 (2 * θ - 3)

/-- The instance schedule is continuous. -/
theorem ncQuadQ_continuous (c : ℝ) : Continuous (ncQuadQ c) :=
  continuous_const.sub (continuous_const.div (continuous_const.max
    ((continuous_const.mul continuous_id).sub continuous_const))
    fun _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')

/-- On `[2, 3]`, `q(θ) = 1 − c/(2θ − 3)`. -/
theorem ncQuadQ_of_mem {c θ : ℝ} (hθ : θ ∈ Set.Icc (2 : ℝ) 3) :
    ncQuadQ c θ = 1 - c / (2 * θ - 3) := by
  unfold ncQuadQ; rw [max_eq_right (by linarith [hθ.1])]

/-- The rent of the instance in closed form:
`∫_2^θ V(q(u)) du = (θ − 2)/2 + (c²/4)(1/(2θ − 3) − 1)` for `θ ∈ [2, 3]`. -/
theorem nc_quad_integral {c θ : ℝ} (hθ : θ ∈ Set.Icc (2 : ℝ) 3) :
    ∫ u in (2 : ℝ)..θ, quadV (ncQuadQ c u) = (θ - 2) / 2 + c ^ 2 / 4 * (1 / (2 * θ - 3) - 1) := by
  have hG : ∀ u, 1 ≤ 2 * u - 3 → HasDerivAt (fun u => u / 2 + c ^ 2 / 4 * (2 * u - 3)⁻¹)
      (quadV (1 - c / (2 * u - 3))) u := by
    intro u hu
    have hne : 2 * u - 3 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u => 2 * u - 3) (2 * 1) u :=
      ((hasDerivAt_id' u).const_mul 2).sub_const 3
    refine (((hasDerivAt_id' u).div_const 2).add ((h1.inv hne).const_mul (c ^ 2 / 4))).congr_deriv
      ?_
    unfold quadV
    field_simp
    ring
  have hint : IntervalIntegrable (fun u => quadV (ncQuadQ c u)) volume 2 θ :=
    (quadV_differentiable.continuous.comp (ncQuadQ_continuous c)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
    (f := fun u => u / 2 + c ^ 2 / 4 * (2 * u - 3)⁻¹)
    (fun u hu => (hG u (by linarith [hu.1])).continuousAt.continuousWithinAt)
    (fun u hu => by
      rw [ncQuadQ_of_mem ⟨hu.1.le, hu.2.le.trans hθ.2⟩]
      exact hG u (by linarith [hu.1])) hint]
  norm_num
  ring

/-- **Claim** (Tirole, §3.5.1.2, pp. 155-156), a concrete instance of the sufficiency theorem
`claim_3_5_1_2_d`: `θ` uniform on `[2, 3]` (`f = 1`, `F(θ) = θ − 2`, `θ − (1 − F)/f = 2θ − 3`),
`V = quadV` and `0 ≤ c ≤ 1`. The schedule `q(θ) = 1 − c/(2θ − 3)` (which solves (3.14),
`θ(1 − q) = c + (3 − θ)(1 − q)`) with the payment
`T(θ) = θV(q(θ)) − (θ − 2)/2 − (c²/4)(1/(2θ − 3) − 1)` from (3.13) is feasible, leaves
`U(2) = 0`, and maximises `Πᵐ` among all feasible menus. -/
theorem nc_quad_uniform_instance {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := uniformDensity 2 3 (by norm_num)
    let q := ncQuadQ c
    NCFeasible D quadV q (ncTariff quadV q D.lo) ∧
      ncU quadV q (ncTariff quadV q D.lo) D.lo = 0 ∧
      (∀ q' T', NCFeasible D quadV q' T' →
        ncProfit D c q' T' ≤ ncProfit D c q (ncTariff quadV q D.lo)) ∧
      ∀ θ ∈ Set.Icc (2 : ℝ) 3, q θ = 1 - c / (2 * θ - 3) ∧
        ncTariff quadV q D.lo θ =
          θ * quadV (q θ) - ((θ - 2) / 2 + c ^ 2 / 4 * (1 / (2 * θ - 3) - 1)) := by
  intro D q
  have hlo : D.lo = 2 := rfl
  have hq01 : ∀ θ ∈ Set.Icc (2 : ℝ) 3,
      0 ≤ q θ ∧ q θ ≤ 1 ∧ (2 * θ - 3) * q θ = 2 * θ - 3 - c := by
    intro θ hθ
    have hpos : 0 < 2 * θ - 3 := by linarith [hθ.1]
    have h1 : c / (2 * θ - 3) ≤ c := div_le_self hc0 (by linarith [hθ.1])
    have h2 : 0 ≤ c / (2 * θ - 3) := div_nonneg hc0 hpos.le
    simp only [q]
    rw [ncQuadQ_of_mem hθ]
    refine ⟨by linarith, by linarith, ?_⟩
    field_simp
  have hq0 : ∀ θ, 0 ≤ q θ := by
    intro θ
    have : c / max 1 (2 * θ - 3) ≤ c := div_le_self hc0 (le_max_left _ _)
    simp only [q, ncQuadQ]
    linarith
  have hVb : ∀ θ ∈ Set.Icc (2 : ℝ) 3, 0 ≤ quadV (q θ) ∧ quadV (q θ) ≤ 1 / 2 := by
    intro θ hθ
    obtain ⟨h0, h1, -⟩ := hq01 θ hθ
    unfold quadV
    constructor <;> nlinarith
  have hT : ∀ θ ∈ Set.Icc (2 : ℝ) 3, ncTariff quadV q D.lo θ =
      θ * quadV (q θ) - ((θ - 2) / 2 + c ^ 2 / 4 * (1 / (2 * θ - 3) - 1)) := by
    intro θ hθ
    rw [hlo]
    exact congrArg (fun z => θ * quadV (q θ) - z) (nc_quad_integral hθ)
  have hmono : MonotoneOn (fun θ => quadV (q θ)) (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    obtain ⟨ha0, ha1, -⟩ := hq01 a ha
    obtain ⟨hb0, hb1, -⟩ := hq01 b hb
    have hqab : q a ≤ q b := by
      simp only [q]
      rw [ncQuadQ_of_mem ha, ncQuadQ_of_mem hb]
      have := div_le_div_of_nonneg_left hc0 (by linarith [ha.1] : (0 : ℝ) < 2 * a - 3)
        (by linarith : 2 * a - 3 ≤ 2 * b - 3)
      linarith
    simp only
    unfold quadV
    nlinarith
  have hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (ncVirtualSurplus D c quadV θ) (q θ) := by
    intro θ hθ
    refine (nc_argmax_iff D c quadV hθ).2 ⟨hq0 θ, fun y _ => ?_⟩
    have hJ : D.virtualValue θ = 2 * θ - 3 := oa_uniform_virtualValue (by norm_num) hθ
    obtain ⟨-, -, hJq⟩ := hq01 θ hθ
    have hJ1 : 0 ≤ 2 * θ - 3 := by linarith [hθ.1, show (2 : ℝ) ≤ θ from hθ.1]
    have key : (-c * q θ + quadV (q θ) * D.virtualValue θ) -
        (-c * y + quadV y * D.virtualValue θ) = (2 * θ - 3) / 2 * (y - q θ) ^ 2 := by
      rw [hJ]; unfold quadV; linear_combination (y - q θ) * hJq
    have := mul_nonneg (div_nonneg hJ1 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (y - q θ))
    linarith
  have hVq : Continuous fun θ => quadV (q θ) :=
    quadV_differentiable.continuous.comp (ncQuadQ_continuous c)
  have hr : ∀ θ ∈ Set.Icc D.lo D.hi, (1 - D.cdf θ) / D.dens θ = 3 - θ := by
    intro θ hθ
    have hd : D.dens θ = ((3 : ℝ) - 2)⁻¹ := by
      change (Set.Icc (2 : ℝ) 3).indicator (fun _ => ((3 : ℝ) - 2)⁻¹) θ = _
      exact Set.indicator_of_mem hθ _
    have h := oa_uniform_cdf (a := (2 : ℝ)) (b := 3) (by norm_num) (x := θ) hθ
    change (1 - (uniformDensity 2 3 (by norm_num)).cdf θ) / D.dens θ = _
    rw [h, hd]; norm_num; ring
  have hfeas := claim_3_5_1_2_d D c hq0 hmono (fun θ hθ => (hVb θ hθ).1) hmax
    (oc_integrable_of_bound D (ncQuadQ_continuous c).measurable 1 fun θ hθ => by
      obtain ⟨h0, h1, -⟩ := hq01 θ hθ
      rw [abs_le]; constructor <;> linarith)
    (oc_integrable_of_bound D ((continuous_id.mul hVq).sub
      (intervalIntegral.continuous_primitive (fun a b => hVq.intervalIntegrable a b) 2)).measurable
      3 fun θ hθ => by
        rw [hT θ hθ]
        obtain ⟨h0, h1⟩ := hVb θ hθ
        have h2 : (2 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 3 := hθ.2
        have hw0 : 0 ≤ 1 / (2 * θ - 3) := div_nonneg zero_le_one (by linarith)
        have hw1 : 1 / (2 * θ - 3) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hc2 : c ^ 2 ≤ 1 := by nlinarith
        have hp1 : 0 ≤ c ^ 2 * (1 - 1 / (2 * θ - 3)) := mul_nonneg (sq_nonneg c) (by linarith)
        have hp2 : c ^ 2 * (1 - 1 / (2 * θ - 3)) ≤ 1 := by nlinarith
        have hp3 : 0 ≤ θ * quadV (q θ) := mul_nonneg (by linarith) h0
        have hp4 : θ * quadV (q θ) ≤ 3 * (1 / 2) := mul_le_mul h3 h1 h0 (by norm_num)
        rw [abs_le]; constructor <;> nlinarith)
    (oc_integrable_of_bound D (continuous_id.mul hVq).measurable 3 fun θ hθ => by
      obtain ⟨h0, h1⟩ := hVb θ hθ
      have h2 : (2 : ℝ) ≤ θ := hθ.1
      have hp3 : 0 ≤ θ * quadV (q θ) := mul_nonneg (by linarith) h0
      have hp4 : θ * quadV (q θ) ≤ 3 * (1 / 2) := mul_le_mul hθ.2 h1 h0 (by norm_num)
      rw [abs_le]; constructor <;> linarith)
    (oc_integrable_of_bound D (hVq.measurable.mul
      ((measurable_const.sub D.continuous_cdf.measurable).div D.measurable_dens)) 1
      fun θ hθ => by
        rw [hr θ hθ]
        obtain ⟨h0, h1⟩ := hVb θ hθ
        have h2 : (2 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 3 := hθ.2
        have hp : quadV (q θ) * (3 - θ) ≤ 1 / 2 * 1 := mul_le_mul h1 (by linarith) (by linarith)
          (by norm_num)
        have hp' : 0 ≤ quadV (q θ) * (3 - θ) := mul_nonneg h0 (by linarith)
        rw [abs_le]; constructor <;> linarith)
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2, fun θ hθ => ⟨ncQuadQ_of_mem hθ, hT θ hθ⟩⟩

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The shape of the optimal nonlinear tariff, Exercise 3.7 and Ramsey prices

Tirole, Supplementary Section §3.5.1.2, pp. 156-158 (from "the price-cost margin decreases"),
Exercise 3.7 (p. 157, Answers and Hints p. 165), and §3.5.1.3, p. 158. The model is
`TIOPriceDiscrimination.NonlinearContinuum`.

* p. 156-157: the margin `(1 − F)/(θf)` decreases with the type and with output
  (`claim_3_5_1_2_j`); the marginal price decreases with the type and the tariff is concave
  (`claim_3_5_1_2_k_price`, `claim_3_5_1_2_k`); the average price `T(q)/q` decreases
  (Maskin-Riley, `claim_3_5_1_2_l`, from `footnote_3_54` and `ts_avg_strictAntiOn`); the tariff is
  the lower envelope of its tangents and the menu of tangent two-part tariffs implements it
  (`claim_3_5_1_2_m`); with two types no menu of two-part tariffs implements the optimum
  (`footnote_3_56`, `footnote_3_56_instance`; `TPImplements`,
  `tp_implements_instance`); (3.14') (`eq_3_14_prime`).
* Exercise 3.7: (i) `exercise_3_7_i`, `exercise_3_7_i_cdf`; (ii) `exercise_3_7_ii`;
  (iii) `exercise_3_7_iii` (the optimal tariff `T(q) = ((1 + αc)q − q²/2)/(1 + α)`, optimal among
  all feasible menus) and `exercise_3_7_iii_discount` (quantity discounts).
* p. 156, the hazard-rate list: the normal (`claim_3_5_1_2_h_normal`, any mean and variance,
  Mathlib's `gaussianReal`; via the Mills ratio `hrMills`), the logistic
  (`claim_3_5_1_2_h_logistic`) and the exponential (`claim_3_5_1_2_h_exponential`, constant
  hazard) have nondecreasing hazard rates; the Pareto does NOT (`claim_3_5_1_2_h_pareto`: hazard
  `α/x`, strictly decreasing); truncation to `[a, b]` preserves a nondecreasing hazard rate
  (`claim_3_5_1_2_h_truncation`).
* p. 157, general `V(q, θ)` ("the above theory holds"): under `GVRegular` (sorting condition in
  integrated form, `V` Lipschitz in `θ` on bounded quantity sets), IC menus have nondecreasing
  `q` (`claim_3_5_1_2_o_monotone`) and satisfy the envelope formula
  `U(θ) = U(θ̲) + ∫ ∂V/∂θ(q(u), u) du` (`claim_3_5_1_2_o`); profit equals expected virtual
  surplus less `U(θ̲)` (`claim_3_5_1_2_o_profit`); a nondecreasing pointwise maximiser of the
  virtual surplus gives an optimal feasible menu (`claim_3_5_1_2_p`), with an instance
  `V = [1 − (1 − q)²]/2 + θq`, uniform types on `[2, 3]` (`claim_3_5_1_2_p_instance`).
* p. 158: quantity premia (`claim_3_5_1_2_n`).
* §3.5.1.3: the demand for the `q`th unit and the inverse-elasticity rule give (3.15)
  (`claim_3_5_1_3_a`, `claim_3_5_1_3_b`, `claim_3_5_1_3_c`).

Departures: `T'' < 0` is proved as concavity of `T` (no second derivatives); the two-part-tariff
implementation needs the marginal prices to lie in `[θ̄V'(q(θ̄)), θ̲V'(q(θ̲))]`; Exercise 3.7 has
`θ = −t ≤ 0`, outside Tirole's `0 ≤ θ̲`, which MWG's model allows; (iii) assumes `0 ≤ c ≤ 1`.
-/

namespace TIO.PriceDiscrimination

open MeasureTheory MWG.MechanismDesign

/-! ### Margins, prices and the concave tariff (pp. 156-157) -/

/-- **Claim** (Tirole, pp. 156-157). With a nondecreasing hazard rate and `θ̲ > 0`,
`(1 − F(θ))/(θf(θ))` decreases with `θ`, "and, therefore, decreases with output": along a
nondecreasing schedule `q`, `q(θ₁) < q(θ₂)` implies a weakly smaller margin at `θ₂`. -/
theorem claim_3_5_1_2_j (D : TypeDensity) (hlo : 0 < D.lo)
    (hhaz : MonotoneOn (fun θ => D.dens θ / (1 - D.cdf θ)) (Set.Ico D.lo D.hi)) :
    AntitoneOn (fun θ => (1 - D.cdf θ) / (θ * D.dens θ)) (Set.Icc D.lo D.hi) ∧
      ∀ q : ℝ → ℝ, MonotoneOn q (Set.Icc D.lo D.hi) → ∀ a ∈ Set.Icc D.lo D.hi,
        ∀ b ∈ Set.Icc D.lo D.hi, q a < q b →
          (1 - D.cdf b) / (b * D.dens b) ≤ (1 - D.cdf a) / (a * D.dens a) := by
  have hr := (claim_3_5_1_2_g D hhaz).1
  have hanti : AntitoneOn (fun θ => (1 - D.cdf θ) / (θ * D.dens θ)) (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    have ha0 : 0 < a := hlo.trans_le ha.1
    have hrab := hr ha hb hab
    have hrb : 0 ≤ (1 - D.cdf b) / D.dens b :=
      div_nonneg (oc_one_sub_cdf_nonneg D hb) (D.dens_pos b hb).le
    simp only at hrab ⊢
    rw [mul_comm a, mul_comm b, ← div_div, ← div_div]
    exact div_le_div₀ (hrb.trans hrab) hrab ha0 hab
  refine ⟨hanti, fun q hq a ha b hb hlt => hanti ha hb ?_⟩
  by_contra h
  exact absurd (hq hb ha (le_of_lt (not_le.1 h))) (not_le.2 hlt)

/-- **Claim** (Tirole, p. 157), "from equation 3.15, `dp/dθ < 0`": if the price-cost margin
`(p(θ) − c)/p(θ) = m(θ)` with `c > 0`, `p > 0` and `m` nonincreasing, the marginal price `p` is
nonincreasing in `θ`. -/
theorem claim_3_5_1_2_k_price {c : ℝ} {p m : ℝ → ℝ} {S : Set ℝ} (hc : 0 < c)
    (hp : ∀ θ ∈ S, 0 < p θ) (hm : ∀ θ ∈ S, (p θ - c) / p θ = m θ) (hanti : AntitoneOn m S) :
    AntitoneOn p S := by
  intro a ha b hb hab
  have ea := hm a ha
  have eb := hm b hb
  rw [div_eq_iff (hp a ha).ne'] at ea
  rw [div_eq_iff (hp b hb).ne'] at eb
  have hmab := hanti ha hb hab
  have hpa := hp a ha
  have hpb := hp b hb
  by_contra h
  rw [not_le] at h
  nlinarith [mul_le_mul_of_nonneg_left hmab hpb.le]

/-- **Claim** (Tirole, p. 157), "the payment function is concave": if `q` is continuous and
strictly increasing on `[θ̲, θ̄]`, the tariff `T(·)` has derivative `p(x)` on
`[q(θ̲), q(θ̄)]`, and the marginal price `p(q(θ)) = P(θ)` is nonincreasing in `θ`, then `T` is
concave on `[q(θ̲), q(θ̄)]`. -/
theorem claim_3_5_1_2_k {q Tf pf P : ℝ → ℝ} {lo hi : ℝ} (hlo : lo ≤ hi)
    (hqc : ContinuousOn q (Set.Icc lo hi)) (hqm : StrictMonoOn q (Set.Icc lo hi))
    (hT : ∀ x ∈ Set.Icc (q lo) (q hi), HasDerivAt Tf (pf x) x)
    (hP : ∀ θ ∈ Set.Icc lo hi, pf (q θ) = P θ) (hPa : AntitoneOn P (Set.Icc lo hi)) :
    ConcaveOn ℝ (Set.Icc (q lo) (q hi)) Tf := by
  have hsurj : ∀ x ∈ Set.Icc (q lo) (q hi), ∃ θ ∈ Set.Icc lo hi, q θ = x :=
    fun x hx => intermediate_value_Icc hlo hqc hx
  have hpf : AntitoneOn pf (Set.Icc (q lo) (q hi)) := by
    intro x hx y hy hxy
    obtain ⟨θx, hθx, rfl⟩ := hsurj x hx
    obtain ⟨θy, hθy, rfl⟩ := hsurj y hy
    rw [hP θx hθx, hP θy hθy]
    exact hPa hθx hθy ((hqm.le_iff_le hθx hθy).1 hxy)
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x hx => (hT x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hT x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [(hT x (Set.Ioo_subset_Icc_self hx)).deriv, (hT y (Set.Ioo_subset_Icc_self hy)).deriv]
    exact hpf (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy

/-- A concave function lies below its tangent: `f(x) ≤ f(y) + f'(y)(x − y)` on `S`. -/
theorem ts_tangent_le {f : ℝ → ℝ} {S : Set ℝ} (hf : ConcaveOn ℝ S f) {x y d : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hd : HasDerivAt f d y) : f x ≤ f y + d * (x - y) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf.le_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    nlinarith
  · subst h; simp
  · have := hf.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    nlinarith

/-- **Footnote 54** (Tirole, p. 157). With `V` strictly concave on `q ≥ 0`, `V(0) = 0`,
`q(θ̲) > 0` and `θ̲ > 0`, the slope of `T` at `q(θ̲)` is below the ray through the origin:
`θ̲V'(q(θ̲)) < θ̲V(q(θ̲))/q(θ̲)`. -/
theorem footnote_3_54 {V : ℝ → ℝ} {θl q v : ℝ} (hV : StrictConcaveOn ℝ (Set.Ici 0) V)
    (hV0 : V 0 = 0) (hθ : 0 < θl) (hq : 0 < q) (hv : HasDerivAt V v q) :
    θl * v < θl * (V q / q) := by
  have h := hV.neg.slope_lt_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq hv.neg
  rw [slope_def_field] at h
  simp only [Pi.neg_apply, hV0, neg_zero, sub_zero] at h
  have h' : v < V q / q := by rw [neg_div] at h; linarith
  exact mul_lt_mul_of_pos_left h' hθ

/-- The average of a concave function decreases: if `T` is concave on `[a, b]`, `a > 0`, and the
slope `T'(a)` is below the ray, `T'(a)a < T(a)`, then `T(x)/x` is strictly decreasing on
`[a, b]`. -/
theorem ts_avg_strictAntiOn {T : ℝ → ℝ} {a b τ : ℝ} (hT : ConcaveOn ℝ (Set.Icc a b) T)
    (ha : 0 < a) (hd : HasDerivAt T τ a) (hτ : τ * a < T a) :
    StrictAntiOn (fun x => T x / x) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := ha.trans_le hx.1
  have hy0 : 0 < y := hx0.trans hxy
  have haS : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  set s := slope T x y with hs
  have hsy : s * (y - x) = T y - T x := by
    rw [hs, slope_def_field, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']
  have key : s ≤ τ ∧ T a - s * a ≤ T x - s * x := by
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · subst hax
      exact ⟨hT.slope_le_of_hasDerivAt hx hy hxy hd, le_rfl⟩
    · have h1 : s ≤ slope T x a :=
        hT.slope_anti hx ⟨haS, (ne_of_lt hax)⟩ ⟨hy, (ne_of_gt hxy)⟩ (hax.le.trans hxy.le)
      rw [slope_comm] at h1
      have h2 := hT.slope_le_of_hasDerivAt haS hx hax hd
      refine ⟨h1.trans h2, ?_⟩
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hax)] at h1
      nlinarith
  have hpos : 0 < T x - s * x := by nlinarith [key.1, key.2]
  simp only
  rw [div_lt_div_iff₀ hy0 hx0]
  nlinarith [mul_pos hpos (sub_pos.2 hxy)]

/-- **Claim** (Tirole, p. 157), the Maskin-Riley quantity-discount result: if the optimal tariff
`T` is concave on `[q(θ̲), q̄]` with `q(θ̲) > 0`, the lowest type has no surplus
(`T(q(θ̲)) = θ̲V(q(θ̲))`) and (3.10) holds there (`T'(q(θ̲)) = θ̲V'(q(θ̲))`), with `V` strictly
concave and `V(0) = 0`, then the average price `T(q)/q` strictly decreases with `q`. -/
theorem claim_3_5_1_2_l {V T : ℝ → ℝ} {θl a b v : ℝ} (hV : StrictConcaveOn ℝ (Set.Ici 0) V)
    (hV0 : V 0 = 0) (hθ : 0 < θl) (ha : 0 < a) (hv : HasDerivAt V v a)
    (hT : ConcaveOn ℝ (Set.Icc a b) T) (hTa : T a = θl * V a) (hTd : HasDerivAt T (θl * v) a) :
    StrictAntiOn (fun x => T x / x) (Set.Icc a b) := by
  have h := footnote_3_54 hV hV0 hθ ha hv
  refine ts_avg_strictAntiOn hT ha hTd ?_
  rw [hTa]
  have e : θl * (V a / a) * a = θl * V a := by field_simp
  nlinarith [mul_lt_mul_of_pos_right h ha]

/-- **Claim** (Tirole, p. 157), "a concave function is the lower envelope of its tangents, [so]
the optimal nonlinear payment schedule can also be implemented by offering a menu of two-part
tariffs": the tariff `y` has fixed fee `T(y) − p(y)y` and marginal price `p(y) = T'(y)`.
(a) `T(x) = min_y [T(y) − p(y)y + p(y)x]` on `[a, b]`; (b) if `V` is concave and differentiable
on `q ≥ 0` with `V'(a), V'(b) ≥ 0`, the marginal prices lie in `[θ̄V'(b), θ̲V'(a)]`, `0 ≤ θ̲`,
and type `θ ∈ [θ̲, θ̄]` optimally buys `x₀` under `T` on `[a, b]`, then no two-part tariff of
the menu and no quantity `x ≥ 0` gives him more than `θV(x₀) − T(x₀)`; (c) the tangent tariff
at `x₀` gives exactly that. -/
theorem claim_3_5_1_2_m {V V' Tf pf : ℝ → ℝ} {a b lo hi θ x₀ : ℝ}
    (hV : ConcaveOn ℝ (Set.Ici 0) V) (hVd : ∀ x, 0 ≤ x → HasDerivAt V (V' x) x)
    (ha : 0 ≤ a) (hVa : 0 ≤ V' a) (hVb : 0 ≤ V' b)
    (hT : ConcaveOn ℝ (Set.Icc a b) Tf) (hTd : ∀ y ∈ Set.Icc a b, HasDerivAt Tf (pf y) y)
    (hp : ∀ y ∈ Set.Icc a b, hi * V' b ≤ pf y ∧ pf y ≤ lo * V' a) (hlo : 0 ≤ lo)
    (hθ : θ ∈ Set.Icc lo hi) (hx₀ : x₀ ∈ Set.Icc a b)
    (hIC : ∀ x ∈ Set.Icc a b, θ * V x - Tf x ≤ θ * V x₀ - Tf x₀) :
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, Tf x ≤ (Tf y - pf y * y) + pf y * x) ∧
      (∀ y ∈ Set.Icc a b, ∀ x, 0 ≤ x →
        θ * V x - ((Tf y - pf y * y) + pf y * x) ≤ θ * V x₀ - Tf x₀) ∧
      θ * V x₀ - ((Tf x₀ - pf x₀ * x₀) + pf x₀ * x₀) = θ * V x₀ - Tf x₀ := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have htan : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, Tf x ≤ (Tf y - pf y * y) + pf y * x := by
    intro x hx y hy
    have := ts_tangent_le hT hx hy (hTd y hy)
    linarith
  have hθ0 : 0 ≤ θ := hlo.trans hθ.1
  refine ⟨htan, fun y hy x hx => ?_, by ring⟩
  obtain ⟨hp1, hp2⟩ := hp y hy
  rcases lt_or_ge x a with hxa | hxa
  · -- below the range: the net surplus increases up to `a`
    have h1 := ts_tangent_le hV (Set.mem_Ici.2 hx) (Set.mem_Ici.2 ha) (hVd a ha)
    have h2 : θ * V x ≤ θ * (V a + V' a * (x - a)) := mul_le_mul_of_nonneg_left h1 hθ0
    have h3 : lo * V' a ≤ θ * V' a := mul_le_mul_of_nonneg_right hθ.1 hVa
    have h4 : 0 ≤ (θ * V' a - pf y) * (a - x) := mul_nonneg (by linarith) (by linarith)
    have h5 := htan a ⟨le_rfl, hab⟩ y hy
    have h6 := hIC a ⟨le_rfl, hab⟩
    nlinarith
  rcases le_or_gt x b with hxb | hxb
  · have h5 := htan x ⟨hxa, hxb⟩ y hy
    have h6 := hIC x ⟨hxa, hxb⟩
    linarith
  · -- above the range: the net surplus decreases beyond `b`
    have hb0 : 0 ≤ b := ha.trans hab
    have h1 := ts_tangent_le hV (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hb0) (hVd b hb0)
    have h2 : θ * V x ≤ θ * (V b + V' b * (x - b)) := mul_le_mul_of_nonneg_left h1 hθ0
    have h3 : θ * V' b ≤ hi * V' b := mul_le_mul_of_nonneg_right hθ.2 hVb
    have h4 : (θ * V' b - pf y) * (x - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h5 := htan b ⟨hab, le_rfl⟩ y hy
    have h6 := hIC b ⟨hab, le_rfl⟩
    nlinarith

/-! ### Footnote 56: two types and two-part tariffs -/

/-- A menu of two-part tariffs `(A k, p k)`, `k ∈ ι` (fixed fee, marginal price) implements the
bundle `(q, T)` for type `θ` if `(q, T)` lies on one of the tariffs and no tariff and quantity
`x ≥ 0` gives type `θ` more (Tirole, p. 157, fn. 56). -/
def TPImplements {ι : Type*} (V : ℝ → ℝ) (A p : ι → ℝ) (θ q T : ℝ) : Prop :=
  (∃ k, T = A k + p k * q) ∧ ∀ k x, 0 ≤ x → θ * V x - (A k + p k * x) ≤ θ * V q - T

/-- `TPImplements` is satisfiable: the single two-part tariff with fee `0` and marginal price
`1/2` implements `(1/2, 1/4)` for type `θ = 1` with `V = quadV`. -/
theorem tp_implements_instance :
    TPImplements quadV (fun _ : Unit => (0 : ℝ)) (fun _ => 1 / 2) 1 (1 / 2) (1 / 4) := by
  refine ⟨⟨(), by norm_num⟩, fun _ x _ => ?_⟩
  unfold quadV
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- **Footnote 56** (Tirole, p. 157). "With two types of consumers, ... two two-part tariffs do
not allow for the implementation of the optimal nonlinear tariff": at an optimal two-type menu
with the low type served (`q₁ > 0`, `V'(q₁) > 0`, `θ₁ < θ₂`), no menu of two-part tariffs (of any
size) implements both bundles. The low type's tariff has marginal price `θ₁V'(q₁)`, at which
the high type, indifferent between his bundle and `q₁`, would buy more than `q₁`. -/
theorem footnote_3_56 {ι : Type*} {V : ℝ → ℝ} {θ₁ θ₂ lam c q₁ T₁ q₂ T₂ v : ℝ} (A p : ι → ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (h12 : θ₁ < θ₂) (hV1 : 0 ≤ V q₁) (hq₁ : 0 < q₁)
    (hv : HasDerivAt V v q₁) (hvpos : 0 < v) (h : IsNTOptimal V θ₁ θ₂ lam c q₁ T₁ q₂ T₂) :
    ¬ (TPImplements V A p θ₁ q₁ T₁ ∧ TPImplements V A p θ₂ q₂ T₂) := by
  rintro ⟨⟨⟨k, hk⟩, h1⟩, -, h2⟩
  obtain ⟨-, e2, e3⟩ := claim_3_5_1_1_c hl0 hl1 h12.le hV1 h
  unfold ntUtil at e2 e3
  have d1 : IsTypeDemand V θ₁ (p k) q₁ := ⟨hq₁.le, fun y hy => by
    have := h1 k y hy
    unfold typeNetSurplus
    rw [hk] at this
    linarith⟩
  have d2 : IsTypeDemand V θ₂ (p k) q₁ := ⟨hq₁.le, fun y hy => by
    have := h2 k y hy
    unfold typeNetSurplus
    rw [hk] at e2
    linarith⟩
  have f1 := nt_demand_foc hv hq₁ d1
  have f2 := nt_demand_foc hv hq₁ d2
  nlinarith [mul_pos (sub_pos.2 h12) hvpos]

/-- **Footnote 56** (Tirole, p. 157), instance: the optimal menu `(2/5, 16/25)`, `(2/3, 76/75)`
of `nt_quad_instance` (`V = quadV`, `θ₁ = 2`, `θ₂ = 3`, `lam = 3/4`, `c = 1`) cannot be
implemented by any menu of two-part tariffs. -/
theorem footnote_3_56_instance {ι : Type*} (A p : ι → ℝ) :
    ¬ (TPImplements quadV A p 2 (2 / 5) (16 / 25) ∧ TPImplements quadV A p 3 (2 / 3) (76 / 75)) :=
  footnote_3_56 (lam := 3 / 4) (c := 1) A p (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [quadV]) (by norm_num) (quadV_deriv _).1 (by norm_num) nt_quad_instance.1

/-! ### More general demand functions: (3.14') -/

/-- **(3.14')** (Tirole, p. 157). For a gross surplus `V(q, θ)`, at a type with `f(θ) > 0`, an
interior maximiser `x > 0` of `[V(q, θ) − cq]f(θ) − (∂V/∂θ)(q, θ)[1 − F(θ)]` (with
`W = V(·, θ)`, `Wθ = ∂V/∂θ(·, θ)`) satisfies `∂V/∂q = c + ((1 − F)/f) ∂²V/∂q∂θ`. -/
theorem eq_3_14_prime {W Wθ : ℝ → ℝ} {c Fθ fθ x wq wqθ : ℝ} (hf : 0 < fθ) (hx : 0 < x)
    (hW : HasDerivAt W wq x) (hWθ : HasDerivAt Wθ wqθ x)
    (hmax : OCArgmax (fun y => (W y - c * y) * fθ - Wθ y * (1 - Fθ)) x) :
    wq = c + (1 - Fθ) / fθ * wqθ := by
  have hloc : IsLocalMax (fun y => (W y - c * y) * fθ - Wθ y * (1 - Fθ)) x :=
    Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => hmax.2 y (le_of_lt hy)
  have hder : HasDerivAt (fun y => (W y - c * y) * fθ - Wθ y * (1 - Fθ))
      ((wq - c * 1) * fθ - wqθ * (1 - Fθ)) x :=
    ((hW.sub ((hasDerivAt_id' x).const_mul c)).mul_const fθ).sub (hWθ.mul_const (1 - Fθ))
  have h0 := hloc.hasDerivAt_eq_zero hder
  have h1 : (1 - Fθ) / fθ * wqθ = wq - c := by
    rw [div_mul_eq_mul_div, div_eq_iff hf.ne']
    linear_combination (-1 : ℝ) * h0
  linarith

/-! ### Quantity premia (p. 158) -/

/-- **Claim** (Tirole, p. 158). The low-demand consumer's gross surplus: `1` for one unit or
more, `0` otherwise. -/
def premiaLow (n : ℕ) : ℝ := if 1 ≤ n then 1 else 0

/-- **Claim** (Tirole, p. 158). The high-demand consumer's gross surplus: `4` for two units or
more, `0` otherwise. -/
def premiaHigh (n : ℕ) : ℝ := if 2 ≤ n then 4 else 0

/-- A feasible menu `(n₁, T₁)`, `(n₂, T₂)` of integer quantities and payments: individual
rationality and incentive compatibility for both types (Tirole, p. 158). -/
def PremiaFeasible (n₁ : ℕ) (T₁ : ℝ) (n₂ : ℕ) (T₂ : ℝ) : Prop :=
  0 ≤ premiaLow n₁ - T₁ ∧ 0 ≤ premiaHigh n₂ - T₂ ∧ premiaLow n₂ - T₂ ≤ premiaLow n₁ - T₁ ∧
    premiaHigh n₁ - T₁ ≤ premiaHigh n₂ - T₂

/-- The profit `lam(T₁ − cn₁) + (1 − lam)(T₂ − cn₂)` (unit cost `c`). -/
def premiaProfit (lam c : ℝ) (n₁ : ℕ) (T₁ : ℝ) (n₂ : ℕ) (T₂ : ℝ) : ℝ :=
  lam * (T₁ - c * n₁) + (1 - lam) * (T₂ - c * n₂)

/-- **Claim** (Tirole, p. 158), quantity premia. The tariff `T(1) = 1`, `T(2) = 4` is feasible,
extracts both types' whole surplus (perfect discrimination) and maximises profit over all
feasible menus (for any proportion `lam ∈ [0, 1]` and unit cost `0 ≤ c ≤ 1`, the book's case
being `c = 0`); the average price is `1` for one unit and `2` for two units, a premium. -/
theorem claim_3_5_1_2_n {lam c : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) :
    PremiaFeasible 1 1 2 4 ∧
      (∀ n₁ T₁ n₂ T₂, PremiaFeasible n₁ T₁ n₂ T₂ →
        premiaProfit lam c n₁ T₁ n₂ T₂ ≤ premiaProfit lam c 1 1 2 4) ∧
      premiaLow 1 - 1 = 0 ∧ premiaHigh 2 - 4 = 0 ∧ (1 : ℝ) / 1 < 4 / 2 := by
  refine ⟨by norm_num [PremiaFeasible, premiaLow, premiaHigh], fun n₁ T₁ n₂ T₂ h => ?_,
    by norm_num [premiaLow], by norm_num [premiaHigh], by norm_num⟩
  obtain ⟨h1, h2, -, -⟩ := h
  have b1 : premiaLow n₁ - c * n₁ ≤ 1 - c := by
    unfold premiaLow
    split_ifs with hn
    · have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn
      nlinarith
    · have : n₁ = 0 := by omega
      subst this; simp; linarith
  have b2 : premiaHigh n₂ - c * n₂ ≤ 4 - c * 2 := by
    unfold premiaHigh
    split_ifs with hn
    · have : (2 : ℝ) ≤ n₂ := by exact_mod_cast hn
      nlinarith
    · have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      nlinarith
  have e1 : T₁ - c * n₁ ≤ 1 - c := by linarith
  have e2 : T₂ - c * n₂ ≤ 4 - c * 2 := by linarith
  unfold premiaProfit
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left e1 hl0, mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hl1)]

/-! ### Ramsey prices (§3.5.1.3, p. 158) -/

/-- **Claim** (Tirole, §3.5.1.3, p. 158). For the `q`th unit (with `V'(q) = v > 0`) at price `p`,
the indifferent type is `θ*(p) = p/v` (`θ*(p)V'(q) = p`), `dθ*/dp = 1/v = θ*/p` (i.e.
`dθ*/θ* = dp/p`), and the demand `D_q(p) = 1 − F(θ*(p))` has `dD_q/dp = −f(θ*)dθ*/dp`. -/
theorem claim_3_5_1_3_a {F : ℝ → ℝ} {v p fθ : ℝ} (hv : 0 < v) (hp : p ≠ 0)
    (hF : HasDerivAt F fθ (p / v)) :
    p / v * v = p ∧ HasDerivAt (fun p' => p' / v) (1 / v) p ∧ 1 / v = p / v / p ∧
      HasDerivAt (fun p' => 1 - F (p' / v)) (-(fθ * (1 / v))) p := by
  have hd : HasDerivAt (fun p' => p' / v) (1 / v) p := (hasDerivAt_id' p).div_const v
  refine ⟨by field_simp, hd, by field_simp, ?_⟩
  exact (hF.comp p hd).const_sub 1

/-- **Claim** (Tirole, p. 158), the inverse-elasticity rule: if the price `p > 0` of the `q`th
unit maximises (locally) `(p − c)D_q(p)` and `D_q'(p) = d ≠ 0`, then
`(p − c)/p = −(dp/dD_q)(D_q/p)` with `dp/dD_q = 1/d`. -/
theorem claim_3_5_1_3_b {D : ℝ → ℝ} {c p d : ℝ} (hp : 0 < p) (hd : HasDerivAt D d p)
    (hd0 : d ≠ 0) (hmax : IsLocalMax (fun p' => (p' - c) * D p') p) :
    (p - c) / p = -(1 / d) * (D p / p) := by
  have hder : HasDerivAt (fun p' => (p' - c) * D p') (1 * D p + (p - c) * d) p :=
    ((hasDerivAt_id' p).sub_const c).mul hd
  have h0 := hmax.hasDerivAt_eq_zero hder
  have h1 : p - c = -(D p) / d := by
    rw [eq_div_iff hd0]; linarith
  rw [h1]
  field_simp

/-- **Claim** (Tirole, p. 158), "which is nothing but equation 3.15": the profit-maximising price
`p > 0` of the `q`th unit (`V'(q) = v > 0`, `f(θ*) > 0`) satisfies
`(p − c)/p = (1 − F(θ*(p)))/(θ*(p)f(θ*(p)))`, `θ*(p) = p/v`. -/
theorem claim_3_5_1_3_c {F : ℝ → ℝ} {c v p fθ : ℝ} (hv : 0 < v) (hp : 0 < p) (hf : 0 < fθ)
    (hF : HasDerivAt F fθ (p / v))
    (hmax : IsLocalMax (fun p' => (p' - c) * (1 - F (p' / v))) p) :
    (p - c) / p = (1 - F (p / v)) / (p / v * fθ) := by
  obtain ⟨-, -, -, hD⟩ := claim_3_5_1_3_a hv hp.ne' hF
  have hd0 : -(fθ * (1 / v)) ≠ 0 := by
    have : 0 < fθ * (1 / v) := mul_pos hf (by positivity)
    linarith
  rw [claim_3_5_1_3_b hp hD hd0 hmax]
  field_simp

/-! ### Exercise 3.7 -/

/-- **Exercise 3.7** (Tirole, p. 157; Answers p. 165). The gross surplus
`V(q, θ) = [1 − (1 − q)²]/2 + θq` with `θ = −t`. -/
noncomputable def ex37V (q θ : ℝ) : ℝ := quadV q + θ * q

/-- **Exercise 3.7 (i)** (Tirole, p. 157). With `θ ≡ −t` the consumer's utility
`[1 − (1 − q)²]/2 − tq − T` is `V(q, θ) − T`; `∂V/∂θ = q` (positive for `q > 0`),
`∂V/∂q = 1 − q + θ`, `∂²V/∂θ∂q = 1 > 0`; and with `F(θ) = 1 − G(−θ)`, `F'(θ) = g(−θ) = f(θ)`
wherever `G'(−θ) = g(−θ)`. -/
theorem exercise_3_7_i {G : ℝ → ℝ} {g : ℝ → ℝ} (q t T θ : ℝ)
    (hG : HasDerivAt G (g (-θ)) (-θ)) :
    quadV q - t * q - T = ex37V q (-t) - T ∧ HasDerivAt (fun θ' => ex37V q θ') q θ ∧
      HasDerivAt (fun y => ex37V y θ) (1 - q + θ) q ∧ HasDerivAt (fun y : ℝ => y) 1 q ∧
      HasDerivAt (fun θ' => 1 - G (-θ')) (g (-θ)) θ := by
  refine ⟨by unfold ex37V; ring, ?_, ?_, hasDerivAt_id' q, ?_⟩
  · exact ((hasDerivAt_id' θ).mul_const q).const_add (quadV q) |>.congr_deriv (by ring)
  · exact ((quadV_deriv q).1.add ((hasDerivAt_id' q).const_mul θ)).congr_deriv (by ring)
  · exact ((hG.comp θ (hasDerivAt_neg θ)).const_sub 1).congr_deriv (by ring)

/-- **Exercise 3.7 (i)** (Tirole, p. 157), `F(θ) ≡ 1 − G(−θ)` is the distribution function of
`θ = −t`: for the law `μ` of `t` with no atom at `−θ`, `P(−t ≤ θ) = 1 − G(−θ)`,
`G(x) = P(t ≤ x)`. -/
theorem exercise_3_7_i_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ) (h0 : μ {-θ} = 0) :
    μ.real {t | -t ≤ θ} = 1 - μ.real (Set.Iic (-θ)) := by
  have e1 : {t : ℝ | -t ≤ θ} = (Set.Iio (-θ))ᶜ := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt]
    constructor
    · intro h; change -t ≤ θ at h; linarith
    · intro h; change -t ≤ θ; linarith
  have e2 : μ (Set.Iic (-θ)) = μ (Set.Iio (-θ)) := by
    rw [← Set.Iio_union_right]
    refine le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [e1, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, measureReal_def, e2]

/-- **Exercise 3.7 (ii)** (Tirole, p. 157). If type `θ` optimally buys `q > 0` under a tariff with
marginal price `T'(q) = p`, then `p(q) = 1 − q + θ`; if moreover `q > 0` maximises the virtual
surplus `[V(q, θ) − cq]f(θ) − q[1 − F(θ)]` (`∂V/∂θ = q`), (3.14') gives
`p(q) = c + (1 − F(θ))/f(θ)`. -/
theorem exercise_3_7_ii {T : ℝ → ℝ} {θ q p c Fθ fθ : ℝ} (hq : 0 < q) (hT : HasDerivAt T p q)
    (hcons : ∀ y, 0 ≤ y → ex37V y θ - T y ≤ ex37V q θ - T q) (hf : 0 < fθ)
    (hmax : OCArgmax (fun y => (ex37V y θ - c * y) * fθ - y * (1 - Fθ)) q) :
    p = 1 - q + θ ∧ p = c + (1 - Fθ) / fθ := by
  have hV : HasDerivAt (fun y => ex37V y θ) (1 - q + θ) q :=
    ((quadV_deriv q).1.add ((hasDerivAt_id' q).const_mul θ)).congr_deriv (by ring)
  have hloc : IsLocalMax (fun y => ex37V y θ - T y) q :=
    Filter.mem_of_superset (Ioi_mem_nhds hq) fun y hy => hcons y (le_of_lt hy)
  have h1 := hloc.hasDerivAt_eq_zero (hV.sub hT)
  have h2 := eq_3_14_prime (W := fun y => ex37V y θ) (Wθ := fun y => y) hf hq hV
    (hasDerivAt_id' q) hmax
  refine ⟨by linarith, by rw [mul_one] at h2; linarith⟩

/-- The density of `θ = −t` when `G(t) = t^α` on `[0, 1]`: `f(θ) = α(−θ)^(α−1)` on `[−1, 0)`
(the value at the single point `θ = 0` is set to `α`, so that `f > 0` on `[−1, 0]`). -/
noncomputable def ex37dens (α : ℝ) : ℝ → ℝ :=
  (Set.Icc (-1 : ℝ) 0).indicator fun θ => if θ = 0 then α else α * (-θ) ^ (α - 1)

/-- `∫_{−1}^{θ} f = 1 − (−θ)^α` for `θ ∈ [−1, 0]`. -/
theorem ex37_integral {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) :
    ∫ x in (-1 : ℝ)..θ, ex37dens α x = 1 - (-θ) ^ α := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) θ → ex37dens α x = α * (-x) ^ (α - 1) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx hxI
    rw [Set.uIoc_of_le hθ.1] at hxI
    have hx0 : x ≠ 0 := hx
    unfold ex37dens
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (-1 : ℝ) 0 from ⟨hxI.1.le, hxI.2.trans hθ.2⟩)]
    simp only [hx0, ↓reduceIte]
  rw [intervalIntegral.integral_congr_ae hae]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := θ)
    (f := fun x => α * x ^ (α - 1))
  simp only [neg_neg] at h
  rw [h, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel, Real.one_rpow]
  field_simp

/-- **Exercise 3.7 (iii)** (Tirole, p. 157). The distribution of `θ = −t` on `[−1, 0]` when
`G(t) = t^α` on `[0, 1]` (`α > 0`), as an MWG `TypeDensity`. -/
noncomputable def ex37Density (α : ℝ) (hα : 0 < α) : TypeDensity where
  lo := -1
  hi := 0
  lo_lt_hi := by norm_num
  dens := ex37dens α
  measurable_dens := by
    unfold ex37dens
    exact (Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul (measurable_neg.pow_const _))).indicator measurableSet_Icc
  dens_pos := fun x hx => by
    unfold ex37dens
    rw [Set.indicator_of_mem hx]
    split_ifs with h
    · exact hα
    · have : x < 0 := lt_of_le_of_ne hx.2 h
      exact mul_pos hα (Real.rpow_pos_of_pos (by linarith) _)
  dens_eq_zero := fun x hx => by unfold ex37dens; exact Set.indicator_of_notMem hx _
  integral_dens := by
    rw [ex37_integral (θ := 0) hα ⟨by norm_num, le_rfl⟩, neg_zero, Real.zero_rpow hα.ne', sub_zero]

/-- The unconstrained optimal quantity `1 − c + θ(1 + α)/α` of type `θ` in (iii). -/
noncomputable def ex37Star (α c θ : ℝ) : ℝ := 1 - c + θ * (1 + α) / α

/-- The optimal quantity schedule of (iii), `q(θ) = max(0, 1 − c + θ(1 + α)/α)` (types with
`t > α(1 − c)/(1 + α)` are excluded). -/
noncomputable def ex37Q (α c θ : ℝ) : ℝ := max 0 (ex37Star α c θ)

/-- The optimal tariff of (iii), `T(q) = ((1 + αc)q − q²/2)/(1 + α)`, with marginal price
`p(q) = (α/(1 + α))c + (1/(1 + α))(1 − q)`. -/
noncomputable def ex37Tariff (α c x : ℝ) : ℝ := ((1 + α * c) * x - x ^ 2 / 2) / (1 + α)

/-- **Exercise 3.7** feasibility (Tirole, p. 157): `q ≥ 0`, incentive compatibility and
individual rationality for `V(q, θ) − T`, and the integrability of the schedules. -/
def Ex37Feasible (D : TypeDensity) (q T : ℝ → ℝ) : Prop :=
  (∀ θ, 0 ≤ q θ) ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, ∀ θh ∈ Set.Icc D.lo D.hi,
      ex37V (q θh) θ - T θh ≤ ex37V (q θ) θ - T θ) ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ex37V (q θ) θ - T θ) ∧ Integrable q D.measure ∧
    Integrable T D.measure ∧ Integrable (fun θ => quadV (q θ)) D.measure ∧
    Integrable (fun θ => θ * q θ) D.measure ∧
    Integrable (fun θ => q θ * ((1 - D.cdf θ) / D.dens θ)) D.measure

/-- Bridge to MWG Example 23.F.1: `g(e) = e`, `v(e) = V₀(e) − ce` (`V₀ = quadV`), and transfer
`t = V₀(q) − T`. -/
theorem ex37_ocFeasible {D : TypeDensity} {q T : ℝ → ℝ} (c : ℝ) (h : Ex37Feasible D q T) :
    OCFeasible D (fun x => quadV x - c * x) (fun x => x) 0 q (fun θ => quadV (q θ) - T θ) := by
  obtain ⟨hq, hIC, hIR, hqi, hT, hV, hθq, hr⟩ := h
  refine ⟨hq, fun θ hθ θh hθh => ?_, fun θ hθ => ?_, hV.sub (hqi.const_mul c), hV.sub hT, hθq,
    hr⟩
  · have := hIC θ hθ θh hθh
    unfold ex37V at this
    linarith
  · have := hIR θ hθ
    unfold ex37V at this
    unfold ocU
    linarith

/-- Profit as MWG's principal payoff in Exercise 3.7. -/
theorem ex37_profit_eq (D : TypeDensity) (c : ℝ) (q T : ℝ → ℝ) :
    ncProfit D c q T =
      ocPayoff D (fun x => quadV x - c * x) q (fun θ => quadV (q θ) - T θ) := by
  unfold ncProfit ocPayoff
  congr 1; funext θ; ring

/-- `x ↦ xs − x²/2` is maximised over `x ≥ 0` at `max(0, s)`, with a nonnegative maximum. -/
theorem ex37_quad_max (s x : ℝ) (hx : 0 ≤ x) :
    x * s - x ^ 2 / 2 ≤ max 0 s * s - (max 0 s) ^ 2 / 2 ∧
      0 ≤ max 0 s * s - (max 0 s) ^ 2 / 2 := by
  rcases le_total s 0 with h | h
  · rw [max_eq_left h]; constructor <;> nlinarith
  · rw [max_eq_right h]; constructor <;> nlinarith [sq_nonneg (x - s)]

/-- **Exercise 3.7 (iii)** (Tirole, p. 157; Answers p. 165). With `G(t) = t^α` on `[0, 1]`
(`α > 0`) and `0 ≤ c ≤ 1`: `F(θ) = 1 − (−θ)^α` and `(1 − F)/f = −θ/α = t/α` on `[−1, 0]`; the
menu `q(θ) = max(0, 1 − c + θ(1 + α)/α)` with the tariff `T(q) = ((1 + αc)q − q²/2)/(1 + α)` is
feasible and maximises profit among all feasible menus; `T'(q) = (αc + 1 − q)/(1 + α)`, which
for every served type equals both `1 − q − t` and `c + t/α`. -/
theorem exercise_3_7_iii {α c : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := ex37Density α hα
    (∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ = 1 - (-θ) ^ α ∧ (1 - D.cdf θ) / D.dens θ = -θ / α) ∧
      Ex37Feasible D (ex37Q α c) (fun θ => ex37Tariff α c (ex37Q α c θ)) ∧
      (∀ q T, Ex37Feasible D q T →
        ncProfit D c q T ≤ ncProfit D c (ex37Q α c) (fun θ => ex37Tariff α c (ex37Q α c θ))) ∧
      (∀ x, HasDerivAt (ex37Tariff α c) ((α * c + 1 - x) / (1 + α)) x) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, 0 < ex37Q α c θ →
        (α * c + 1 - ex37Q α c θ) / (1 + α) = 1 - ex37Q α c θ + θ ∧
          (α * c + 1 - ex37Q α c θ) / (1 + α) = c + -θ / α := by
  intro D
  have hα1 : (0 : ℝ) < 1 + α := by linarith
  have hcdf : ∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ = 1 - (-θ) ^ α := fun θ hθ => ex37_integral hα hθ
  have hr : ∀ θ ∈ Set.Icc D.lo D.hi, (1 - D.cdf θ) / D.dens θ = -θ / α := by
    intro θ hθ
    rw [hcdf θ hθ]
    have hd : D.dens θ = if θ = 0 then α else α * (-θ) ^ (α - 1) := by
      change ex37dens α θ = _
      unfold ex37dens
      exact Set.indicator_of_mem hθ _
    rw [hd]
    split_ifs with h0
    · rw [h0, neg_zero, Real.zero_rpow hα.ne']; simp
    · have hneg : 0 < -θ := by have : θ < 0 := lt_of_le_of_ne hθ.2 h0; linarith
      rw [Real.rpow_sub_one hneg.ne']
      have := Real.rpow_pos_of_pos hneg α
      field_simp
      ring
  have hJ : ∀ θ ∈ Set.Icc D.lo D.hi, D.virtualValue θ = θ * (1 + α) / α := by
    intro θ hθ
    simp only [TypeDensity.virtualValue]
    rw [hr θ hθ]
    field_simp
    ring
  -- the net utility of type `θ` from `x` under `T` is `(α/(1+α))(x s − x²/2)`
  have hutil : ∀ θ x, ex37V x θ - ex37Tariff α c x =
      α / (1 + α) * (x * ex37Star α c θ - x ^ 2 / 2) := by
    intro θ x
    unfold ex37V ex37Tariff ex37Star quadV
    field_simp
    ring
  have hk : 0 ≤ α / (1 + α) := div_nonneg hα.le hα1.le
  have hQb : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ex37Q α c θ ∧ ex37Q α c θ ≤ 1 := by
    intro θ hθ
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have h1 : θ * (1 + α) / α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθ.2 hα1.le) hα.le
    unfold ex37Star
    linarith
  have hQc : Continuous (ex37Q α c) := by unfold ex37Q ex37Star; fun_prop
  have hTc : Continuous (fun θ => ex37Tariff α c (ex37Q α c θ)) := by
    unfold ex37Tariff; fun_prop
  have hTb : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ex37Tariff α c (ex37Q α c θ) ∧
      ex37Tariff α c (ex37Q α c θ) ≤ 1 := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hQb θ hθ
    have hac : 0 ≤ α * c := mul_nonneg hα.le hc0
    have hac1 : α * c ≤ α := by nlinarith
    unfold ex37Tariff
    refine ⟨div_nonneg (by nlinarith) hα1.le, (div_le_one hα1).2 (by nlinarith)⟩
  have hfeas : Ex37Feasible D (ex37Q α c) (fun θ => ex37Tariff α c (ex37Q α c θ)) := by
    refine ⟨fun θ => le_max_left _ _, fun θ _ θh _ => ?_, fun θ _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hutil, hutil]
      exact mul_le_mul_of_nonneg_left (ex37_quad_max _ _ (le_max_left _ _)).1 hk
    · rw [hutil]
      exact mul_nonneg hk (ex37_quad_max _ _ le_rfl).2
    · exact oc_integrable_of_bound D hQc.measurable 1 fun θ hθ => by
        obtain ⟨h0, h1⟩ := hQb θ hθ
        rw [abs_le]; constructor <;> linarith
    · exact oc_integrable_of_bound D hTc.measurable 1 fun θ hθ => by
        obtain ⟨h0, h1⟩ := hTb θ hθ
        rw [abs_le]; constructor <;> linarith
    · exact oc_integrable_of_bound D (quadV_differentiable.continuous.comp hQc).measurable 1
        fun θ hθ => by
          obtain ⟨h0, h1⟩ := hQb θ hθ
          unfold quadV
          rw [abs_le]; constructor <;> nlinarith
    · exact oc_integrable_of_bound D (continuous_id.mul hQc).measurable 1 fun θ hθ => by
        obtain ⟨h0, h1⟩ := hQb θ hθ
        have h2 : (-1 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 0 := hθ.2
        rw [abs_le]; constructor <;> nlinarith
    · exact oc_integrable_of_bound D (hQc.measurable.mul
        ((measurable_const.sub D.continuous_cdf.measurable).div D.measurable_dens)) (1 / α)
        fun θ hθ => by
          obtain ⟨h0, h1⟩ := hQb θ hθ
          rw [hr θ hθ]
          have h2 : (-1 : ℝ) ≤ θ := hθ.1
          have h3 : θ ≤ 0 := hθ.2
          have h4 : 0 ≤ -θ / α := div_nonneg (by linarith) hα.le
          have h5 : -θ / α ≤ 1 / α := div_le_div_of_nonneg_right (by linarith) hα.le
          have h6 : ex37Q α c θ * (-θ / α) ≤ 1 * (1 / α) := mul_le_mul h1 h5 h4 zero_le_one
          rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 h4]
  have hlo : D.lo = -1 := rfl
  have hU : ocU (fun x => x) (ex37Q α c)
      (fun θ => quadV (ex37Q α c θ) - ex37Tariff α c (ex37Q α c θ)) D.lo = 0 := by
    have hs : ex37Star α c (-1) < 0 := by
      unfold ex37Star
      have : (-1) * (1 + α) / α = -1 - 1 / α := by field_simp; ring
      rw [this]
      have := one_div_pos.2 hα
      linarith
    have hq : ex37Q α c (-1) = 0 := max_eq_left hs.le
    rw [hlo]
    simp only [ocU, hq, ex37Tariff, quadV]
    norm_num
  have hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax
      (fun x => (fun x => quadV x - c * x) x + (fun x => x) x * D.virtualValue θ)
      (ex37Q α c θ) := by
    intro θ hθ
    have e : ∀ x, (quadV x - c * x) + x * D.virtualValue θ = x * ex37Star α c θ - x ^ 2 / 2 := by
      intro x; rw [hJ θ hθ]; unfold quadV ex37Star; ring
    refine ⟨le_max_left _ _, fun x hx => ?_⟩
    simp only [e]
    exact (ex37_quad_max _ _ hx).1
  refine ⟨fun θ hθ => ⟨hcdf θ hθ, hr θ hθ⟩, hfeas, fun q T h => ?_, fun x => ?_,
    fun θ hθ hpos => ?_⟩
  · rw [ex37_profit_eq, ex37_profit_eq]
    exact example_23_F_1 D (ex37_ocFeasible c hfeas) hU hmax (ex37_ocFeasible c h)
  · have h1 : HasDerivAt (fun x => (1 + α * c) * x - x ^ 2 / 2) ((1 + α * c) * 1 - x) x := by
      have := ((hasDerivAt_id' x).const_mul (1 + α * c)).sub ((hasDerivAt_pow 2 x).div_const 2)
      exact this.congr_deriv (by push_cast; ring)
    exact (h1.div_const (1 + α)).congr_deriv (by ring)
  · have hs : 0 < ex37Star α c θ := by
      rcases lt_max_iff.1 hpos with h | h
      · exact absurd h (lt_irrefl 0)
      · exact h
    have hq : ex37Q α c θ = ex37Star α c θ := max_eq_right hs.le
    rw [hq]
    unfold ex37Star
    constructor <;> field_simp <;> ring

/-- **Exercise 3.7 (iii)** (Tirole, p. 157; Answers p. 165), quantity discounts: the marginal
price `p(q) = (αc + 1 − q)/(1 + α)` is strictly decreasing in `q`, and so is the average price
`T(q)/q = (1 + αc − q/2)/(1 + α)` (`q > 0`). -/
theorem exercise_3_7_iii_discount {α c : ℝ} (hα : 0 < α) :
    StrictAnti (fun x : ℝ => (α * c + 1 - x) / (1 + α)) ∧
      StrictAntiOn (fun x => ex37Tariff α c x / x) (Set.Ioi 0) := by
  have hα1 : (0 : ℝ) < 1 + α := by linarith
  have e : ∀ x : ℝ, 0 < x → ex37Tariff α c x / x = (1 + α * c - x / 2) / (1 + α) := by
    intro x hx
    unfold ex37Tariff
    field_simp
  refine ⟨fun x y hxy => div_lt_div_of_pos_right (by linarith) hα1, fun x hx y hy hxy => ?_⟩
  simp only
  rw [e x hx, e y hy]
  exact div_lt_div_of_pos_right (by linarith) hα1

/-! ### Hazard rates of the distributions listed on p. 156 -/

/-- The exponential distribution function `F(x) = 1 − e^{−rx}` (support `[0, ∞)`). -/
noncomputable def hrExpCdf (r x : ℝ) : ℝ := 1 - Real.exp (-(r * x))

/-- The exponential density `f(x) = re^{−rx}`. -/
noncomputable def hrExpPdf (r x : ℝ) : ℝ := r * Real.exp (-(r * x))

/-- **Claim** (Tirole, p. 156), the exponential distribution: with rate `r > 0`, `F' = f > 0`,
`F(0) = 0`, and the hazard rate `f/(1 − F)` is the constant `r`, hence nondecreasing on the
support `[0, ∞)` (weakly: it is not strictly increasing). -/
theorem claim_3_5_1_2_h_exponential {r : ℝ} (hr : 0 < r) :
    (∀ x, HasDerivAt (hrExpCdf r) (hrExpPdf r x) x) ∧ (∀ x, 0 < hrExpPdf r x) ∧
      hrExpCdf r 0 = 0 ∧ (∀ x, hrExpPdf r x / (1 - hrExpCdf r x) = r) ∧
      MonotoneOn (fun x => hrExpPdf r x / (1 - hrExpCdf r x)) (Set.Ici 0) := by
  have hhaz : ∀ x, hrExpPdf r x / (1 - hrExpCdf r x) = r := by
    intro x
    unfold hrExpPdf hrExpCdf
    have := (Real.exp_pos (-(r * x))).ne'
    field_simp
    ring
  refine ⟨fun x => ?_, fun x => mul_pos hr (Real.exp_pos _), by simp [hrExpCdf], hhaz,
    fun x _ y _ _ => by simp only [hhaz]; rfl⟩
  have h : HasDerivAt (fun y => Real.exp (-(r * y))) (Real.exp (-(r * x)) * -(r * 1)) x :=
    ((hasDerivAt_id' x).const_mul r).neg.exp
  unfold hrExpCdf hrExpPdf
  convert (hasDerivAt_const x (1 : ℝ)).sub h using 1
  ring

/-- The logistic distribution function `F(x) = 1/(1 + e^{−x})` (support `ℝ`). -/
noncomputable def hrLogCdf (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

/-- The logistic density `f(x) = e^{−x}/(1 + e^{−x})²`. -/
noncomputable def hrLogPdf (x : ℝ) : ℝ := Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

/-- **Claim** (Tirole, p. 156), the logistic distribution: `F' = f > 0`, and the hazard rate
`f/(1 − F)` equals `F` itself, hence is strictly increasing on `ℝ`. -/
theorem claim_3_5_1_2_h_logistic :
    (∀ x, HasDerivAt hrLogCdf (hrLogPdf x) x) ∧ (∀ x, 0 < hrLogPdf x) ∧
      (∀ x, hrLogPdf x / (1 - hrLogCdf x) = hrLogCdf x) ∧
      StrictMono (fun x => hrLogPdf x / (1 - hrLogCdf x)) := by
  have hhaz : ∀ x, hrLogPdf x / (1 - hrLogCdf x) = hrLogCdf x := by
    intro x
    unfold hrLogPdf hrLogCdf
    have h1 := Real.exp_pos (-x)
    have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨fun x => ?_, fun x => by unfold hrLogPdf; positivity, hhaz, fun a b hab => ?_⟩
  · have h1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (Real.exp (-x) * -1) x :=
      ((hasDerivAt_id' x).neg.exp).const_add 1
    have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
    unfold hrLogCdf hrLogPdf
    convert h1.inv h2 using 1
    ring
  · simp only [hhaz]
    unfold hrLogCdf
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    have := Real.exp_lt_exp.2 (neg_lt_neg hab)
    linarith

/-- The Pareto distribution function `F(x) = 1 − m^α x^{−α}` (support `[m, ∞)`). -/
noncomputable def hrParCdf (α m x : ℝ) : ℝ := 1 - m ^ α * x ^ (-α)

/-- The Pareto density `f(x) = αm^α x^{−α−1}`. -/
noncomputable def hrParPdf (α m x : ℝ) : ℝ := α * m ^ α * x ^ (-α - 1)

/-- **Claim** (Tirole, p. 156), the Pareto distribution, a correction: with `α, m > 0`,
`F' = f > 0` on `(0, ∞)`, `F(m) = 0`, and the hazard rate is `f/(1 − F) = α/x`, which is strictly
DECREASING on the support `[m, ∞)`; so the Pareto distribution does not have an increasing hazard
rate, contrary to the text. -/
theorem claim_3_5_1_2_h_pareto {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    (∀ x, 0 < x → HasDerivAt (hrParCdf α m) (hrParPdf α m x) x) ∧
      (∀ x, 0 < x → 0 < hrParPdf α m x) ∧ hrParCdf α m m = 0 ∧
      (∀ x, 0 < x → hrParPdf α m x / (1 - hrParCdf α m x) = α / x) ∧
      StrictAntiOn (fun x => hrParPdf α m x / (1 - hrParCdf α m x)) (Set.Ici m) ∧
      ¬ MonotoneOn (fun x => hrParPdf α m x / (1 - hrParCdf α m x)) (Set.Ici m) := by
  have hma : 0 < m ^ α := Real.rpow_pos_of_pos hm α
  have hhaz : ∀ x, 0 < x → hrParPdf α m x / (1 - hrParCdf α m x) = α / x := by
    intro x hx
    unfold hrParPdf hrParCdf
    have hxa : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx _
    rw [Real.rpow_sub_one hx.ne', sub_sub_cancel]
    field_simp
  have hanti : StrictAntiOn (fun x => hrParPdf α m x / (1 - hrParCdf α m x)) (Set.Ici m) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le hm ha
    simp only
    rw [hhaz a ha0, hhaz b (ha0.trans hab)]
    exact div_lt_div_of_pos_left hα ha0 hab
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, hhaz, hanti, fun hmono => ?_⟩
  · have h := ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).const_mul
      (m ^ α)).const_sub 1
    unfold hrParCdf hrParPdf
    convert h using 1
    ring
  · unfold hrParPdf
    have := Real.rpow_pos_of_pos hx (-α - 1)
    positivity
  · unfold hrParCdf
    rw [Real.rpow_neg hm.le, mul_inv_cancel₀ hma.ne', sub_self]
  · have hm0 : m ∈ Set.Ici m := Set.mem_Ici.2 le_rfl
    have hm1 : m + 1 ∈ Set.Ici m := Set.mem_Ici.2 (by linarith)
    have h1 := hmono hm0 hm1 (by linarith)
    have h2 := hanti hm0 hm1 (by linarith)
    exact absurd h1 (not_le.2 h2)

/-- The normal density shifted by `s`: `φ(x + s) = φ(x)e^{−(2(x − μ)s + s²)/(2v)}`. -/
theorem hr_normal_shift (μ : ℝ) (v : NNReal) (x s : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ v (s + x) =
      ProbabilityTheory.gaussianPDFReal μ v x *
        Real.exp (-((2 * (x - μ) * s + s ^ 2) / (2 * v))) := by
  simp only [ProbabilityTheory.gaussianPDFReal]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The normal Mills ratio `M(x) = ∫_0^∞ e^{−(2(x − μ)s + s²)/(2v)} ds` (`= (1 − Φ(x))/φ(x)`). -/
noncomputable def hrMills (μ : ℝ) (v : NNReal) (x : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-((2 * (x - μ) * s + s ^ 2) / (2 * v)))

/-- The Mills-ratio integrand is integrable on `(0, ∞)`. -/
theorem hr_mills_integrable (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    IntegrableOn (fun s => Real.exp (-((2 * (x - μ) * s + s ^ 2) / (2 * v))))
      (Set.Ioi (0 : ℝ)) := by
  have hpos := ProbabilityTheory.gaussianPDFReal_pos μ v x hv
  have h := ((ProbabilityTheory.integrable_gaussianPDFReal μ v).comp_add_right x).const_mul
    (ProbabilityTheory.gaussianPDFReal μ v x)⁻¹
  refine (h.congr (Filter.Eventually.of_forall fun s => ?_)).integrableOn
  simp only [hr_normal_shift]
  field_simp

/-- The normal tail: `1 − Φ(x) = ∫_x^∞ φ = φ(x)M(x)`. -/
theorem hr_normal_tail (μ : ℝ) (v : NNReal) (x : ℝ) :
    ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t =
      ProbabilityTheory.gaussianPDFReal μ v x * hrMills μ v x := by
  have h1 : ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t =
      ∫ s in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal μ v (s + x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ x]
    congr 1
    funext s
    simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left]
  rw [h1, hrMills, ← integral_const_mul]
  simp only [hr_normal_shift]

/-- The Mills ratio is positive and strictly decreasing. -/
theorem hr_mills_pos_strictAnti (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (∀ x, 0 < hrMills μ v x) ∧ StrictAnti (hrMills μ v) := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.1 h.symm))
  have hvol : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ)) := by simp
  refine ⟨fun x => ?_, fun a b hab => ?_⟩
  · unfold hrMills
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le) (hr_mills_integrable μ hv x)]
    refine lt_of_lt_of_le hvol (measure_mono fun s hs => ⟨?_, hs⟩)
    exact (Real.exp_pos _).ne'
  · have hd : 0 < hrMills μ v a - hrMills μ v b := by
      unfold hrMills
      rw [← integral_sub (hr_mills_integrable μ hv a) (hr_mills_integrable μ hv b)]
      have hlt : ∀ s ∈ Set.Ioi (0 : ℝ),
          Real.exp (-((2 * (b - μ) * s + s ^ 2) / (2 * v))) <
            Real.exp (-((2 * (a - μ) * s + s ^ 2) / (2 * v))) := by
        intro s hs
        refine Real.exp_lt_exp.2 (neg_lt_neg (div_lt_div_of_pos_right ?_ (by positivity)))
        have : 0 < s := hs
        nlinarith
      have h0 : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun s =>
          Real.exp (-((2 * (a - μ) * s + s ^ 2) / (2 * v))) -
            Real.exp (-((2 * (b - μ) * s + s ^ 2) / (2 * v))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact (sub_pos.2 (hlt s hs)).le
      refine (setIntegral_pos_iff_support_of_nonneg_ae h0
        ((hr_mills_integrable μ hv a).sub (hr_mills_integrable μ hv b))).2 ?_
      refine lt_of_lt_of_le hvol (measure_mono fun s hs => ⟨?_, hs⟩)
      exact (sub_pos.2 (hlt s hs)).ne'
    linarith

/-- **Claim** (Tirole, p. 156), the normal distribution `N(μ, v)`, `v > 0` (Mathlib's
`gaussianReal`, density `gaussianPDFReal`): `1 − Φ(x) = ∫_x^∞ φ = φ(x)M(x)` with the Mills ratio
`M` strictly decreasing, so the hazard rate `φ/(1 − Φ) = 1/M` is strictly increasing on `ℝ`.
(This is the Mills-ratio inequality `φ(x) > ((x − μ)/v)(1 − Φ(x))` in integrated form.) -/
theorem claim_3_5_1_2_h_normal (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (∀ x, 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x =
      ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t) ∧
      (∀ x, 0 < 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x) ∧
      StrictMono (fun x => ProbabilityTheory.gaussianPDFReal μ v x /
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x)) := by
  obtain ⟨hMpos, hManti⟩ := hr_mills_pos_strictAnti μ hv
  have htail : ∀ x, 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x =
      ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ v t := by
    intro x
    rw [ProbabilityTheory.cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic,
      Set.compl_Iic, measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral μ hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        fun t _ => ProbabilityTheory.gaussianPDFReal_nonneg μ v t)]
  have hpos : ∀ x, 0 < 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) x := by
    intro x
    rw [htail, hr_normal_tail]
    exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos μ v x hv) (hMpos x)
  refine ⟨htail, hpos, fun a b hab => ?_⟩
  simp only [htail, hr_normal_tail]
  have ha := ProbabilityTheory.gaussianPDFReal_pos μ v a hv
  have hb := ProbabilityTheory.gaussianPDFReal_pos μ v b hv
  rw [div_mul_cancel_left₀ ha.ne', div_mul_cancel_left₀ hb.ne']
  exact (inv_lt_inv₀ (hMpos a) (hMpos b)).2 (hManti hab)

/-- **Claim** (Tirole, p. 156), truncation: if `F` (with `F ≤ 1`) has a nondecreasing hazard rate
`f/(1 − F)` on `[a, b)` and `F(x) < F(b)` there, the distribution truncated to `[a, b]` (density
`f/(F(b) − F(a))`, distribution function `(F − F(a))/(F(b) − F(a))`) has hazard rate
`f/(F(b) − F)`, which is again nondecreasing on `[a, b)`. -/
theorem claim_3_5_1_2_h_truncation {f F : ℝ → ℝ} {a b : ℝ} (hFb : F b ≤ 1)
    (hlt : ∀ x ∈ Set.Ico a b, F x < F b) (hmono : MonotoneOn F (Set.Ico a b))
    (hf0 : ∀ x, 0 ≤ f x) (hhaz : MonotoneOn (fun x => f x / (1 - F x)) (Set.Ico a b)) :
    (∀ x ∈ Set.Ico a b,
      (f x / (F b - F a)) / (1 - (F x - F a) / (F b - F a)) = f x / (F b - F x)) ∧
      MonotoneOn (fun x => f x / (F b - F x)) (Set.Ico a b) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have ha : F a < F b := hlt a ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩
    have hx' := hlt x hx
    have h1 : F b - F a ≠ 0 := (sub_pos.2 ha).ne'
    have h2 : F b - F x ≠ 0 := (sub_pos.2 hx').ne'
    rw [one_sub_div h1, div_div_div_cancel_right₀ h1]
    congr 1
    ring
  · have hx' := hlt x hx
    have hy' := hlt y hy
    have hFxy := hmono hx hy hxy
    have hx1 : 0 < 1 - F x := by linarith
    have hy1 : 0 < 1 - F y := by linarith
    have hr : (1 - F x) / (F b - F x) ≤ (1 - F y) / (F b - F y) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hh := hhaz hx hy hxy
    simp only at hh ⊢
    have ex : f x / (F b - F x) = f x / (1 - F x) * ((1 - F x) / (F b - F x)) := by
      field_simp
    have ey : f y / (F b - F y) = f y / (1 - F y) * ((1 - F y) / (F b - F y)) := by
      field_simp
    rw [ex, ey]
    exact mul_le_mul hh hr (div_nonneg hx1.le (by linarith))
      (div_nonneg (hf0 y) hy1.le)

/-! ### More general gross surplus functions `V(q, θ)` (p. 157) -/

/-- **Model** (Tirole, p. 157). With a general gross surplus `V(q, θ)` (`V x θ`), the utility of
type `θ` from his own bundle, `U(θ) = V(q(θ), θ) − T(q(θ))`. -/
def gvU (V : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) (θ : ℝ) : ℝ := V (q θ) θ - T θ

/-- **Model** (Tirole, p. 157). Incentive compatibility for a general `V(q, θ)`:
`V(q(θ), θ) − T(q(θ)) ≥ V(q(θ̂), θ) − T(q(θ̂))` for all `θ, θ̂ ∈ [θ̲, θ̄]`. -/
def GVIC (V : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, ∀ θh ∈ Set.Icc lo hi, V (q θh) θ - T θh ≤ gvU V q T θ

/-- **Model** (Tirole, p. 157). Individual rationality for a general `V(q, θ)`. -/
def GVIR (V : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc lo hi, 0 ≤ gvU V q T θ

/-- **Model** (Tirole, p. 157), the regularity of a general `V(q, θ)` used below, with `Vθ` the
partial derivative `∂V/∂θ`: (i) `∂V/∂θ` exists at interior types; (ii) `V` is Lipschitz in `θ`
uniformly over bounded quantity sets; (iii) `∂V/∂θ` is strictly increasing in `q` (the sorting
condition `∂²V/∂q∂θ > 0`, in integrated form); (iv) `∂V/∂θ ≥ 0`; (v) `∂V/∂θ(x, ·)` is
integrable on `[θ̲, θ̄]`. -/
def GVRegular (V Vθ : ℝ → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  (∀ x, 0 ≤ x → ∀ t ∈ Set.Ioo lo hi, HasDerivAt (V x) (Vθ x t) t) ∧
    (∀ M, ∃ K, ∀ x ∈ Set.Icc 0 M, ∀ b ∈ Set.Icc lo hi, ∀ d ∈ Set.Icc lo hi,
      |V x b - V x d| ≤ K * |b - d|) ∧
    (∀ x x', 0 ≤ x → x < x' → ∀ t ∈ Set.Icc lo hi, Vθ x t < Vθ x' t) ∧
    (∀ x, 0 ≤ x → ∀ t ∈ Set.Icc lo hi, 0 ≤ Vθ x t) ∧
    (∀ x, 0 ≤ x → IntervalIntegrable (Vθ x) volume lo hi)

/-- **Model** (Tirole, p. 157). A feasible menu for a general `V(q, θ)`: `q ≥ 0`, incentive
compatibility, individual rationality, and the integrability that makes `Πᵐ` and its
integration by parts meaningful. -/
def GVFeasible (D : TypeDensity) (V Vθ : ℝ → ℝ → ℝ) (q T : ℝ → ℝ) : Prop :=
  (∀ θ, 0 ≤ q θ) ∧ GVIC V q T D.lo D.hi ∧ GVIR V q T D.lo D.hi ∧ Integrable q D.measure ∧
    Integrable T D.measure ∧ Integrable (fun θ => V (q θ) θ) D.measure ∧
    Integrable (fun θ => Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ)) D.measure ∧
    IntervalIntegrable (fun θ => Vθ (q θ) θ) volume D.lo D.hi

/-- **Model** (Tirole, p. 157). The virtual surplus for a general `V(q, θ)`:
`[V(x, θ) − cx]f(θ) − (∂V/∂θ)(x, θ)[1 − F(θ)]`. -/
noncomputable def gvVirtualSurplus (D : TypeDensity) (c : ℝ) (V Vθ : ℝ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  (V x θ - c * x) * D.dens θ - Vθ x θ * (1 - D.cdf θ)

/-- **Model** (Tirole, p. 157). The payment leaving type `θ` the utility
`U(θ) = ∫_{θ̲}^{θ} (∂V/∂θ)(q(u), u) du`. -/
noncomputable def gvTariff (V Vθ : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (lo θ : ℝ) : ℝ :=
  V (q θ) θ - ∫ u in lo..θ, Vθ (q u) u

/-- Under `GVRegular`, `V(x, ·)` is continuous on `[θ̲, θ̄]` for `x ≥ 0`. -/
theorem gv_continuousOn {V Vθ : ℝ → ℝ → ℝ} {lo hi : ℝ} (hR : GVRegular V Vθ lo hi) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousOn (V x) (Set.Icc lo hi) := by
  obtain ⟨K, hK⟩ := hR.2.1 x
  refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun b hb d hd => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
  exact (hK x ⟨hx, le_rfl⟩ b hb d hd).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- Under `GVRegular`, `∫_a^b (∂V/∂θ)(x, u) du = V(x, b) − V(x, a)` for `θ̲ ≤ a ≤ b ≤ θ̄`. -/
theorem gv_ftc {V Vθ : ℝ → ℝ → ℝ} {lo hi : ℝ} (hR : GVRegular V Vθ lo hi) {x a b : ℝ}
    (hx : 0 ≤ x) (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    ∫ u in a..b, Vθ x u = V x b - V x a := by
  have hsub : Set.Icc a b ⊆ Set.Icc lo hi := Set.Icc_subset_Icc ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((gv_continuousOn hR hx).mono hsub)
    (fun t ht => hR.1 x hx t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩) ?_
  refine (hR.2.2.2.2 x hx).mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
  exact hsub

/-- **Claim** (Tirole, p. 157), the sorting condition: under `GVRegular` (`∂²V/∂q∂θ > 0` in
integrated form), `V` has strictly increasing differences: for `0 ≤ x < x'` and
`θ̲ ≤ t < t' ≤ θ̄`, `V(x', t) − V(x, t) < V(x', t') − V(x, t')`. -/
theorem gv_increasing_differences {V Vθ : ℝ → ℝ → ℝ} {lo hi : ℝ} (hR : GVRegular V Vθ lo hi)
    {x x' t t' : ℝ} (hx : 0 ≤ x) (hxx : x < x') (ht : t ∈ Set.Icc lo hi)
    (ht' : t' ∈ Set.Icc lo hi) (htt : t < t') : V x' t - V x t < V x' t' - V x t' := by
  have hx' : 0 ≤ x' := hx.trans hxx.le
  have hmono : StrictMonoOn (fun s => V x' s - V x s) (Set.Icc lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi)
      ((gv_continuousOn hR hx').sub (gv_continuousOn hR hx)) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [show (fun s => V x' s - V x s) = V x' - V x from rfl,
      ((hR.1 x' hx' s hs).sub (hR.1 x hx s hs)).deriv]
    exact sub_pos.2 (hR.2.2.1 x x' hx hxx s (Set.Ioo_subset_Icc_self hs))
  exact hmono ht ht' htt

/-- **Claim** (Tirole, p. 157), "the above theory holds", monotonicity: under the sorting
condition, every incentive-compatible menu has a nondecreasing quantity schedule. -/
theorem claim_3_5_1_2_o_monotone {V Vθ : ℝ → ℝ → ℝ} {q T : ℝ → ℝ} {lo hi : ℝ}
    (hR : GVRegular V Vθ lo hi) (hq : ∀ θ, 0 ≤ q θ) (hIC : GVIC V q T lo hi) :
    MonotoneOn q (Set.Icc lo hi) := by
  intro a ha b hb hab
  by_contra h
  have hlt : q b < q a := not_le.1 h
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ hlt)
  have hd := gv_increasing_differences hR (hq b) hlt ha hb hab'
  have h1 := hIC a ha b hb
  have h2 := hIC b hb a ha
  unfold gvU at h1 h2
  linarith

/-- **Claim** (Tirole, p. 157), "the above theory holds", the envelope formula: under
`GVRegular`, every incentive-compatible menu has
`U(θ) = U(θ̲) + ∫_{θ̲}^{θ} (∂V/∂θ)(q(u), u) du` for all `θ ∈ [θ̲, θ̄]` (`U` is Lipschitz, hence
absolutely continuous, with `U'(θ) = ∂V/∂θ(q(θ), θ)` wherever it is differentiable). -/
theorem claim_3_5_1_2_o {V Vθ : ℝ → ℝ → ℝ} {q T : ℝ → ℝ} {lo hi : ℝ}
    (hR : GVRegular V Vθ lo hi) (hq : ∀ θ, 0 ≤ q θ) (hIC : GVIC V q T lo hi) :
    ∀ θ ∈ Set.Icc lo hi, gvU V q T θ = gvU V q T lo + ∫ u in lo..θ, Vθ (q u) u := by
  intro θ hθ
  have hle : lo ≤ hi := hθ.1.trans hθ.2
  have hmono := claim_3_5_1_2_o_monotone hR hq hIC
  obtain ⟨K, hK⟩ := hR.2.1 (q hi)
  have hqb : ∀ u ∈ Set.Icc lo hi, q u ∈ Set.Icc 0 (q hi) :=
    fun u hu => ⟨hq u, hmono hu ⟨hle, le_rfl⟩ hu.2⟩
  have hL : LipschitzOnWith K.toNNReal (gvU V q T) (Set.uIcc lo θ) := by
    rw [Set.uIcc_of_le hθ.1]
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have ha' : a ∈ Set.Icc lo hi := ⟨ha.1, ha.2.trans hθ.2⟩
    have hb' : b ∈ Set.Icc lo hi := ⟨hb.1, hb.2.trans hθ.2⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
    have h1 := hIC b hb' a ha'
    have h2 := hIC a ha' b hb'
    have k1 := hK (q a) (hqb a ha') a ha' b hb'
    have k2 := hK (q b) (hqb b hb') a ha' b hb'
    have hm : K * |a - b| ≤ max K 0 * |a - b| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    unfold gvU at h1 h2 ⊢
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hAC := hL.absolutelyContinuousOnInterval
  have hFTC := hAC.integral_deriv_eq_sub
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ θ := by
    rw [ae_iff]
    simp
  have hcongr : ∫ x in lo..θ, deriv (gvU V q T) x = ∫ x in lo..θ, Vθ (q x) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hAC.ae_differentiableAt, hne] with x hdx hxθ hxI
    rw [Set.uIoc_of_le hθ.1] at hxI
    have hxo : x ∈ Set.Ioo lo hi := ⟨hxI.1, lt_of_lt_of_le (lt_of_le_of_ne hxI.2 hxθ) hθ.2⟩
    have hd := hdx (by rw [Set.uIcc_of_le hθ.1]; exact Set.Ioc_subset_Icc_self hxI)
    have hmin : IsLocalMin (fun y => gvU V q T y - V (q x) y) x := by
      filter_upwards [Icc_mem_nhds hxo.1 hxo.2] with y hy
      have := hIC y hy x (Set.Ioo_subset_Icc_self hxo)
      unfold gvU at this ⊢
      linarith
    have h0 := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub (hR.1 (q x) (hq x) x hxo))
    linarith
  rw [← hcongr, hFTC]
  ring

/-- **Claim** (Tirole, pp. 156-157), integration by parts for a general `V(q, θ)`: for a feasible
menu, `Πᵐ = E[V(q(θ), θ) − cq(θ) − (∂V/∂θ)(q(θ), θ)(1 − F(θ))/f(θ)] − U(θ̲)`. -/
theorem claim_3_5_1_2_o_profit (D : TypeDensity) (c : ℝ) {V Vθ : ℝ → ℝ → ℝ} {q T : ℝ → ℝ}
    (hR : GVRegular V Vθ D.lo D.hi) (hF : GVFeasible D V Vθ q T) :
    ncProfit D c q T = ∫ θ, (V (q θ) θ - c * q θ -
      Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ)) ∂D.measure - gvU V q T D.lo := by
  have := D.isProbabilityMeasure
  have hle : D.lo ≤ D.hi := D.lo_lt_hi.le
  obtain ⟨hq, hIC, -, hqi, hT, hV, hr, hg⟩ := hF
  have henv := claim_3_5_1_2_o hR hq hIC
  set P : ℝ → ℝ := fun θ => ∫ s in D.lo..θ, Vθ (q s) s with hP
  have hae : ∀ᵐ θ ∂D.measure, θ ∈ Set.Icc D.lo D.hi := mem_ae_iff.2 D.measure_compl_Icc
  have htP : T =ᵐ[D.measure] fun θ => V (q θ) θ - gvU V q T D.lo - P θ := by
    filter_upwards [hae] with θ hθ
    have := henv θ hθ
    unfold gvU at this ⊢
    simp only [hP]
    linarith
  have hPint : Integrable P D.measure := by
    refine ((hV.sub (integrable_const (gvU V q T D.lo))).sub hT).congr ?_
    filter_upwards [htP] with θ hθ
    simp only [Pi.sub_apply]
    rw [hθ]
    ring
  have hEP : ∫ θ, P θ ∂D.measure = ∫ s in D.lo..D.hi, Vθ (q s) s * (1 - D.cdf s) := by
    rw [hP, td_integral_integral_eq D.measure hle D.measure_compl_Icc hg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle] at hs
    simp only [D.measureReal_Ici hs]
  have hEr : ∫ θ, Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ) ∂D.measure =
      ∫ s in D.lo..D.hi, Vθ (q s) s * (1 - D.cdf s) := by
    rw [D.integral_eq]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle] at hs
    have := (D.dens_pos s hs).ne'
    field_simp
  have hET : ∫ θ, T θ ∂D.measure =
      ∫ θ, V (q θ) θ ∂D.measure - gvU V q T D.lo - ∫ θ, P θ ∂D.measure := by
    have e1 : ∫ θ, (V (q θ) θ - gvU V q T D.lo - P θ) ∂D.measure =
        ∫ θ, (V (q θ) θ - gvU V q T D.lo) ∂D.measure - ∫ θ, P θ ∂D.measure :=
      integral_sub (hV.sub (integrable_const _)) hPint
    have e2 : ∫ θ, (V (q θ) θ - gvU V q T D.lo) ∂D.measure =
        ∫ θ, V (q θ) θ ∂D.measure - ∫ _θ, gvU V q T D.lo ∂D.measure :=
      integral_sub hV (integrable_const _)
    rw [integral_congr_ae htP, e1, e2, integral_const, probReal_univ, one_smul]
  have e3 : ∫ θ, (T θ - c * q θ) ∂D.measure = ∫ θ, T θ ∂D.measure - ∫ θ, c * q θ ∂D.measure :=
    integral_sub hT (hqi.const_mul c)
  have e4 : ∫ θ, (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ)) ∂D.measure =
      ∫ θ, (V (q θ) θ - c * q θ) ∂D.measure -
        ∫ θ, Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ) ∂D.measure :=
    integral_sub (hV.sub (hqi.const_mul c)) hr
  have e5 : ∫ θ, (V (q θ) θ - c * q θ) ∂D.measure =
      ∫ θ, V (q θ) θ ∂D.measure - ∫ θ, c * q θ ∂D.measure :=
    integral_sub hV (hqi.const_mul c)
  unfold ncProfit
  rw [e3, e4, e5, hET, hEP, hEr]
  ring

/-- **Claim** (Tirole, p. 157), "the above theory holds", sufficiency: under `GVRegular`, let
`q ≥ 0` be nondecreasing and maximise the virtual surplus
`[V(q, θ) − cq]f(θ) − (∂V/∂θ)(q, θ)[1 − F(θ)]` pointwise, and let `T` leave
`U(θ) = ∫_{θ̲}^{θ} (∂V/∂θ)(q(u), u) du`. Then (given the integrability of `q`, `T`,
`V(q(θ), θ)`, `(∂V/∂θ)(q(θ), θ)(1 − F)/f` and `(∂V/∂θ)(q(θ), θ)`) the menu is incentive
compatible, individually rational, leaves `U(θ̲) = 0`, and maximises `Πᵐ` among all feasible
menus. -/
theorem claim_3_5_1_2_p (D : TypeDensity) (c : ℝ) {V Vθ : ℝ → ℝ → ℝ} {qs : ℝ → ℝ}
    (hR : GVRegular V Vθ D.lo D.hi) (hq : ∀ θ, 0 ≤ qs θ)
    (hmono : MonotoneOn qs (Set.Icc D.lo D.hi))
    (hmax : ∀ θ ∈ Set.Icc D.lo D.hi, OCArgmax (gvVirtualSurplus D c V Vθ θ) (qs θ))
    (hqi : Integrable qs D.measure) (hTi : Integrable (gvTariff V Vθ qs D.lo) D.measure)
    (hVi : Integrable (fun θ => V (qs θ) θ) D.measure)
    (hr : Integrable (fun θ => Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ)) D.measure)
    (hg : IntervalIntegrable (fun θ => Vθ (qs θ) θ) volume D.lo D.hi) :
    GVFeasible D V Vθ qs (gvTariff V Vθ qs D.lo) ∧ gvU V qs (gvTariff V Vθ qs D.lo) D.lo = 0 ∧
      ∀ q T, GVFeasible D V Vθ q T →
        ncProfit D c q T ≤ ncProfit D c qs (gvTariff V Vθ qs D.lo) := by
  have hle : D.lo ≤ D.hi := D.lo_lt_hi.le
  set Ts := gvTariff V Vθ qs D.lo with hTs
  have hU : ∀ θ, gvU V qs Ts θ = ∫ u in D.lo..θ, Vθ (qs u) u := by
    intro θ; simp only [hTs, gvU, gvTariff]; ring
  have hgi : ∀ a b, a ∈ Set.Icc D.lo D.hi → b ∈ Set.Icc D.lo D.hi →
      IntervalIntegrable (fun θ => Vθ (qs θ) θ) volume a b := by
    intro a b ha hb
    refine hg.mono_set ?_
    rw [Set.uIcc_of_le hle]
    exact Set.uIcc_subset_Icc ha hb
  have hVθi : ∀ x, 0 ≤ x → ∀ a b, a ∈ Set.Icc D.lo D.hi → b ∈ Set.Icc D.lo D.hi →
      IntervalIntegrable (Vθ x) volume a b := by
    intro x hx a b ha hb
    refine (hR.2.2.2.2 x hx).mono_set ?_
    rw [Set.uIcc_of_le hle]
    exact Set.uIcc_subset_Icc ha hb
  have hpt : ∀ x, 0 ≤ x → ∀ u ∈ Set.Icc D.lo D.hi, x ≤ qs u → Vθ x u ≤ Vθ (qs u) u := by
    intro x hx u hu hxu
    rcases eq_or_lt_of_le hxu with h | h
    · rw [h]
    · exact (hR.2.2.1 x (qs u) hx h u hu).le
  have hpt' : ∀ x, 0 ≤ x → ∀ u ∈ Set.Icc D.lo D.hi, qs u ≤ x → Vθ (qs u) u ≤ Vθ x u := by
    intro x _ u hu hxu
    rcases eq_or_lt_of_le hxu with h | h
    · rw [h]
    · exact (hR.2.2.1 (qs u) x (hq u) h u hu).le
  have hIC : GVIC V qs Ts D.lo D.hi := by
    intro θ hθ θh hθh
    have hsplit : (∫ u in D.lo..θ, Vθ (qs u) u) - ∫ u in D.lo..θh, Vθ (qs u) u =
        ∫ u in θh..θ, Vθ (qs u) u :=
      intervalIntegral.integral_interval_sub_left (hgi _ _ ⟨le_rfl, hle⟩ hθ)
        (hgi _ _ ⟨le_rfl, hle⟩ hθh)
    have hTs' : Ts θh = V (qs θh) θh - ∫ u in D.lo..θh, Vθ (qs u) u := rfl
    rw [hU, hTs']
    rcases le_or_gt θh θ with h | h
    · have hf := gv_ftc hR (hq θh) hθh.1 h hθ.2
      have hm := intervalIntegral.integral_mono_on h (hVθi _ (hq θh) _ _ hθh hθ)
        (hgi _ _ hθh hθ) fun u hu =>
          hpt _ (hq θh) u ⟨hθh.1.trans hu.1, hu.2.trans hθ.2⟩
            (hmono hθh ⟨hθh.1.trans hu.1, hu.2.trans hθ.2⟩ hu.1)
      linarith
    · have hf := gv_ftc hR (hq θh) hθ.1 h.le hθh.2
      have hm := intervalIntegral.integral_mono_on h.le (hgi _ _ hθ hθh)
        (hVθi _ (hq θh) _ _ hθ hθh) fun u hu =>
          hpt' _ (hq θh) u ⟨hθ.1.trans hu.1, hu.2.trans hθh.2⟩
            (hmono ⟨hθ.1.trans hu.1, hu.2.trans hθh.2⟩ hθh hu.2)
      rw [intervalIntegral.integral_symm θ θh] at hsplit
      linarith
  have hIR : GVIR V qs Ts D.lo D.hi := by
    intro θ hθ
    rw [hU]
    exact intervalIntegral.integral_nonneg hθ.1 fun u hu =>
      hR.2.2.2.1 _ (hq u) u ⟨hu.1, hu.2.trans hθ.2⟩
  have hfeas : GVFeasible D V Vθ qs Ts := ⟨hq, hIC, hIR, hqi, hTi, hVi, hr, hg⟩
  have h0 : gvU V qs Ts D.lo = 0 := by rw [hU, intervalIntegral.integral_same]
  refine ⟨hfeas, h0, fun q T hF => ?_⟩
  have hIRlo := hF.2.2.1 D.lo ⟨le_rfl, hle⟩
  rw [claim_3_5_1_2_o_profit D c hR hF, claim_3_5_1_2_o_profit D c hR hfeas, h0]
  obtain ⟨hq', -, -, hqi', -, hV', hr', -⟩ := hF
  have hmon : ∫ θ, (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ))
      ∂D.measure ≤ ∫ θ, (V (qs θ) θ - c * qs θ - Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ))
      ∂D.measure := integral_mono_ae ((hV'.sub (hqi'.const_mul c)).sub hr')
    ((hVi.sub (hqi.const_mul c)).sub hr) (by
      filter_upwards [mem_ae_iff.2 D.measure_compl_Icc] with θ hθ
      have hd := D.dens_pos θ hθ
      have hm := (hmax θ hθ).2 (q θ) (hq' θ)
      unfold gvVirtualSurplus at hm
      have key : ((V (qs θ) θ - c * qs θ - Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ)) -
          (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ))) * D.dens θ =
          ((V (qs θ) θ - c * qs θ) * D.dens θ - Vθ (qs θ) θ * (1 - D.cdf θ)) -
          ((V (q θ) θ - c * q θ) * D.dens θ - Vθ (q θ) θ * (1 - D.cdf θ)) := by
        field_simp
      have hk : 0 ≤ ((V (qs θ) θ - c * qs θ - Vθ (qs θ) θ * ((1 - D.cdf θ) / D.dens θ)) -
          (V (q θ) θ - c * q θ - Vθ (q θ) θ * ((1 - D.cdf θ) / D.dens θ))) := by
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.1 hneg) hd
        linarith
      linarith)
  linarith

/-- Exercise 3.7's gross surplus `V(q, θ) = [1 − (1 − q)²]/2 + θq`, with `∂V/∂θ = q`, satisfies
`GVRegular` on every type interval (`∂²V/∂q∂θ = 1 > 0`). -/
theorem gv_regular_ex37 (lo hi : ℝ) : GVRegular ex37V (fun x _ => x) lo hi := by
  refine ⟨fun x _ t _ => ?_, fun M => ⟨M, fun x hx b _ d _ => ?_⟩, fun x x' _ h t _ => h,
    fun x hx t _ => hx, fun x _ => continuous_const.intervalIntegrable _ _⟩
  · change HasDerivAt (fun θ => quadV x + θ * x) x t
    simpa using ((hasDerivAt_id' t).mul_const x).const_add (quadV x)
  · unfold ex37V
    rw [show quadV x + b * x - (quadV x + d * x) = (b - d) * x by ring, abs_mul,
      abs_of_nonneg hx.1, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)

/-- The schedule of the general-`V` instance, `q(θ) = max(0, 2θ − 2 − c)`. -/
noncomputable def gvEx37Q (c θ : ℝ) : ℝ := max 0 (2 * θ - 2 - c)

/-- **Claim** (Tirole, p. 157), a concrete instance of `claim_3_5_1_2_p` with a gross surplus
that is not of the form `θV(q)`: `V(q, θ) = [1 − (1 − q)²]/2 + θq` (Exercise 3.7's form,
`∂V/∂θ = q`), `θ` uniform on `[2, 3]` and `0 ≤ c ≤ 1`. The schedule `q(θ) = 2θ − 2 − c` (which
solves (3.14'), `1 − q + θ = c + (3 − θ) · 1`) with
`T(θ) = V(q(θ), θ) − (θ − 2)(θ − c)` is feasible, leaves `U(2) = 0`, and maximises `Πᵐ` among
all feasible menus. -/
theorem claim_3_5_1_2_p_instance {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let D := uniformDensity 2 3 (by norm_num)
    let q := gvEx37Q c
    GVFeasible D ex37V (fun x _ => x) q (gvTariff ex37V (fun x _ => x) q D.lo) ∧
      gvU ex37V q (gvTariff ex37V (fun x _ => x) q D.lo) D.lo = 0 ∧
      (∀ q' T', GVFeasible D ex37V (fun x _ => x) q' T' →
        ncProfit D c q' T' ≤ ncProfit D c q (gvTariff ex37V (fun x _ => x) q D.lo)) ∧
      ∀ θ ∈ Set.Icc (2 : ℝ) 3, q θ = 2 * θ - 2 - c ∧
        gvTariff ex37V (fun x _ => x) q D.lo θ = ex37V (q θ) θ - (θ - 2) * (θ - c) := by
  intro D q
  have hlo : D.lo = 2 := rfl
  have hqeq : ∀ θ ∈ Set.Icc (2 : ℝ) 3, q θ = 2 * θ - 2 - c := fun θ hθ =>
    max_eq_right (by linarith [hθ.1])
  have hq0 : ∀ θ, 0 ≤ q θ := fun θ => le_max_left _ _
  have hlin : Continuous fun θ : ℝ => 2 * θ - 2 - c :=
    ((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const
  have hqc : Continuous q := continuous_const.max hlin
  have hint : ∀ θ ∈ Set.Icc (2 : ℝ) 3, ∫ u in (2 : ℝ)..θ, q u = (θ - 2) * (θ - c) := by
    intro θ hθ
    rw [intervalIntegral.integral_congr (g := fun u => 2 * u - 2 - c) fun u hu => by
      rw [Set.uIcc_of_le hθ.1] at hu
      exact hqeq u ⟨hu.1, hu.2.trans hθ.2⟩]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u ^ 2 - (2 + c) * u)
      (fun u _ => ?_) (hlin.intervalIntegrable _ _)]
    · ring
    · convert (hasDerivAt_pow 2 u).sub ((hasDerivAt_id' u).const_mul (2 + c)) using 1
      ring
  have hT : ∀ θ ∈ Set.Icc (2 : ℝ) 3,
      gvTariff ex37V (fun x _ => x) q D.lo θ = ex37V (q θ) θ - (θ - 2) * (θ - c) := by
    intro θ hθ
    change ex37V (q θ) θ - ∫ u in D.lo..θ, q u = _
    rw [hlo, hint θ hθ]
  have hmono : MonotoneOn q (Set.Icc D.lo D.hi) := by
    intro a ha b hb hab
    rw [hqeq a ha, hqeq b hb]
    linarith
  have hd : ∀ θ ∈ Set.Icc D.lo D.hi, D.dens θ = 1 := by
    intro θ hθ
    change (Set.Icc (2 : ℝ) 3).indicator (fun _ => ((3 : ℝ) - 2)⁻¹) θ = 1
    rw [Set.indicator_of_mem (show θ ∈ Set.Icc (2 : ℝ) 3 from hθ)]
    norm_num
  have hF : ∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ = θ - 2 := by
    intro θ hθ
    have h := oa_uniform_cdf (a := (2 : ℝ)) (b := 3) (by norm_num) (x := θ) hθ
    change (uniformDensity 2 3 (by norm_num)).cdf θ = _
    rw [h]
    norm_num
  have hmax : ∀ θ ∈ Set.Icc D.lo D.hi,
      OCArgmax (gvVirtualSurplus D c ex37V (fun x _ => x) θ) (q θ) := by
    intro θ hθ
    refine ⟨hq0 θ, fun y _ => ?_⟩
    unfold gvVirtualSurplus ex37V quadV
    rw [hd θ hθ, hF θ hθ, hqeq θ hθ]
    nlinarith [sq_nonneg (y - (2 * θ - 2 - c))]
  have hVc : Continuous fun θ => ex37V (q θ) θ :=
    (quadV_differentiable.continuous.comp hqc).add (continuous_id.mul hqc)
  have hb : ∀ θ ∈ Set.Icc D.lo D.hi, 1 - c ≤ q θ ∧ q θ ≤ 4 - c := by
    intro θ hθ
    rw [hqeq θ hθ]
    have h2 : (2 : ℝ) ≤ θ := hθ.1
    have h3 : θ ≤ 3 := hθ.2
    constructor <;> linarith
  have hVb : ∀ θ ∈ Set.Icc D.lo D.hi, |ex37V (q θ) θ| ≤ 20 := by
    intro θ hθ
    obtain ⟨h1, h4⟩ := hb θ hθ
    have h2 : (2 : ℝ) ≤ θ := hθ.1
    have h3 : θ ≤ 3 := hθ.2
    unfold ex37V quadV
    rw [abs_le]
    constructor <;> nlinarith
  have hfeas := claim_3_5_1_2_p D c (gv_regular_ex37 D.lo D.hi) hq0 hmono hmax
    (oc_integrable_of_bound D hqc.measurable 4 fun θ hθ => by
      obtain ⟨h1, h4⟩ := hb θ hθ
      rw [abs_le]; constructor <;> linarith)
    (oc_integrable_of_bound D (show Continuous (gvTariff ex37V (fun x _ => x) q D.lo) from
      hVc.sub (intervalIntegral.continuous_primitive (fun a b => hqc.intervalIntegrable a b)
        D.lo)).measurable 30 fun θ hθ => by
      rw [hT θ hθ]
      have hv := abs_le.1 (hVb θ hθ)
      have h2 : (2 : ℝ) ≤ θ := hθ.1
      have h3 : θ ≤ 3 := hθ.2
      rw [abs_le]
      constructor <;> nlinarith)
    (oc_integrable_of_bound D hVc.measurable 20 hVb)
    (oc_integrable_of_bound D (hqc.measurable.mul
      ((measurable_const.sub D.continuous_cdf.measurable).div D.measurable_dens)) 4
      fun θ hθ => by
        rw [hF θ hθ, hd θ hθ]
        obtain ⟨h1, h4⟩ := hb θ hθ
        have h2 : (2 : ℝ) ≤ θ := hθ.1
        have h3 : θ ≤ 3 := hθ.2
        rw [abs_le]
        constructor <;> nlinarith)
    (hqc.intervalIntegrable _ _)
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2, fun θ hθ => ⟨hqeq θ hθ, hT θ hθ⟩⟩

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Commodity bundling

Tirole, §3.5.2 (pp. 159-160), with Exercises 3.8-3.10 and the Answers and Hints to Exercises
3.8 and 3.10 (pp. 165-166).

**Two-good basket model.** A consumer ends up with a basket `x : Bool × Bool` (good 1? good 2?),
valued `v x`. A sales regime is a set of available baskets and a tariff `T x`
(`bdTariff p₁ p₂ pB`); the consumer picks an available basket maximising `v x − T x`
(`BdOptimal`). Pure bundling offers only the bundle (`bdPureAvail`), unbundled sales charge
`p₁ + p₂` for both goods (`bdUnb`), mixed bundling offers everything. The two units of a
homogeneous good are the special case `v(1,0) = v(0,1) = θV(1)`, `v(1,1) = θV(2)`.

Proved:
* Footnote 60: mixed bundling (bundle at `pB`, each good alone at `pB − c` of the other good)
  weakly dominates pure bundling, for any valuations and any finite population
  (`footnote_3_60`, per consumer `bd_mixed_dominates_pure_consumer`).
* Unbundled sales are mixed bundling with `pB = p₁ + p₂` (`claim_3_5_2_b`).
* Schmalensee (p. 160): with a competitively supplied second good (price = cost `c`) and
  independent valuations (product population), every mixed-bundling outcome is weakly beaten by
  separate sale of the monopolist's good at a single price (`claim_3_5_2_c`); footnote 64:
  selling the good at `pB − c` weakly dominates selling the bundle at `pB` (`footnote_3_64`),
  with identical consumer utilities when the consumer values the other good at least at `c`
  (`footnote_3_64_same`) but not otherwise (`footnote_3_64_counterexample`); with negatively
  correlated valuations mixed bundling can strictly gain (`footnote_3_64_correlated`).
* Footnote 62: strict concavity and `V(0) = 0` give `θ₂V(1) − θ₂V(2)/2 > 0` (`footnote_3_62`).
* Exercise 3.8 (i): pure bundling is strictly optimal iff `lam < 4/5` (`exercise_3_8_i`,
  `exercise_3_8_i_bound`, `claim_3_5_2_a`); (ii) the size-2 technology is strictly better iff
  `lam < 6/7` (`exercise_3_8_ii`), with the hint's four candidate profits (`exercise_3_8_ii_hint`).
* Exercise 3.10 (block booking): separate sales earn at most 8 (`exercise_3_10_separate`), the
  bundle earns 10 (`exercise_3_10`), which is the most any tariff can earn
  (`exercise_3_10_upper`); a strict version at `pB = 9/2` (`exercise_3_10_strict`).

Departures (docs/corrections.md): menus in Exercise 3.8 (i) are type-indexed (direct) menus with
no combining of packages (`exercise_3_8_i_combining`: with combining, the hint's menu fails);
at `lam = 4/5` both policies are optimal (the hint's "`≥` or `4/5 > lam`" is not an
equivalence); consumers break ties in the firm's favour where a supremum must be attained. The
hint to Exercise 3.10 prints "`max(2, 2 × 1) = 4`"; the value is 2 (`exercise_3_10_hint_film2`).
-/

namespace TIO.PriceDiscrimination

/-! ### The basket model (§3.5.2) -/

/-- A basket (Tirole, §3.5.2, pp. 159-160): whether the consumer ends up with good 1 and with
good 2 (for a homogeneous good, the first and the second unit). -/
abbrev BdBasket := Bool × Bool

/-- The price of each basket (Tirole, §3.5.2, p. 159): `0`, `p₁` (good 1 alone), `p₂` (good 2
alone) and `pB` (both). -/
def bdTariff (p₁ p₂ pB : ℝ) : BdBasket → ℝ
  | (false, false) => 0
  | (true, false) => p₁
  | (false, true) => p₂
  | (true, true) => pB

/-- The production cost of each basket (Tirole, §3.5.2, fn 60): unit costs `c₁`, `c₂`. -/
def bdCost (c₁ c₂ : ℝ) : BdBasket → ℝ
  | (false, false) => 0
  | (true, false) => c₁
  | (false, true) => c₂
  | (true, true) => c₁ + c₂

/-- The consumer's choice `x` is optimal (Tirole, §3.5.2): `x` is available and maximises
`v y − T y` over the available baskets. -/
def BdOptimal (v : BdBasket → ℝ) (avail : BdBasket → Prop) (T : BdBasket → ℝ)
    (x : BdBasket) : Prop :=
  avail x ∧ ∀ y, avail y → v y - T y ≤ v x - T x

/-- Pure bundling (Tirole, p. 159): only nothing or the bundle can be bought. -/
def bdPureAvail : BdBasket → Prop := fun x => x.1 = x.2

/-- Mixed bundling and unbundled sales (Tirole, pp. 159-160): every basket can be bought. -/
def bdAllAvail : BdBasket → Prop := fun _ => True

/-- Unbundled sales (Tirole, p. 160): each good at its own price. -/
def bdUnb (p₁ p₂ : ℝ) (x : BdBasket) : ℝ := (if x.1 then p₁ else 0) + (if x.2 then p₂ else 0)

/-- Additive valuations `a` for good 1 and `b` for good 2 (Tirole, p. 160, Exercise 3.10). -/
def bdAdd (a b : ℝ) (x : BdBasket) : ℝ := (if x.1 then a else 0) + (if x.2 then b else 0)

/-- With finitely many baskets an optimal choice exists when all baskets are available. -/
theorem bd_exists_optimal (v T : BdBasket → ℝ) : ∃ x, BdOptimal v bdAllAvail T x := by
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y => v y - T y)
  exact ⟨x, trivial, fun y _ => hx y⟩

/-! ### Footnote 60: mixed bundling weakly dominates pure bundling -/

/-- **Footnote 60, one consumer** (Tirole, p. 159). With the bundle at `pB ≥ c₁ + c₂` and each
good alone at `pB` less the other good's cost, for every optimal choice under pure bundling
there is an optimal choice under mixed bundling with at least the same margin. -/
theorem bd_mixed_dominates_pure_consumer {v : BdBasket → ℝ} {c₁ c₂ pB : ℝ}
    (hc : c₁ + c₂ ≤ pB) {x : BdBasket} (hx : BdOptimal v bdPureAvail (bdTariff 0 0 pB) x) :
    ∃ y, BdOptimal v bdAllAvail (bdTariff (pB - c₂) (pB - c₁) pB) y ∧
      bdTariff 0 0 pB x - bdCost c₁ c₂ x ≤
        bdTariff (pB - c₂) (pB - c₁) pB y - bdCost c₁ c₂ y := by
  obtain ⟨hxa, hxo⟩ := hx
  obtain ⟨y, hy⟩ := bd_exists_optimal v (bdTariff (pB - c₂) (pB - c₁) pB)
  have hm : ∀ z : BdBasket, 0 ≤ bdTariff (pB - c₂) (pB - c₁) pB z - bdCost c₁ c₂ z := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [bdTariff, bdCost] <;> linarith
  rcases x with ⟨_ | _, _ | _⟩
  · exact ⟨y, hy, by simpa [bdTariff, bdCost] using hm y⟩
  · exact absurd hxa (by simp [bdPureAvail])
  · exact absurd hxa (by simp [bdPureAvail])
  · have h00 := hxo (false, false) (by simp [bdPureAvail])
    simp only [bdTariff] at h00
    by_cases hy0 : y = (false, false)
    · refine ⟨(true, true), ⟨trivial, fun z _ => ?_⟩, le_rfl⟩
      have := hy.2 z trivial
      rw [hy0] at this
      simp only [bdTariff] at this ⊢
      linarith
    · refine ⟨y, hy, ?_⟩
      rcases y with ⟨_ | _, _ | _⟩
      · exact absurd rfl hy0
      · simp only [bdTariff, bdCost]; linarith
      · simp only [bdTariff, bdCost]; linarith
      · simp only [bdTariff, bdCost]; linarith

/-- **Footnote 60** (Tirole, p. 159): "mixed bundling always dominates pure bundling". For a
finite population (weights `w ≥ 0`, valuations `v i`), bundle price `pB ≥ c₁ + c₂` and any
optimal choices under pure bundling, there are optimal choices under the mixed menu (bundle at
`pB`, good 1 at `pB − c₂`, good 2 at `pB − c₁`) with at least the same profit. -/
theorem footnote_3_60 {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : ι → BdBasket → ℝ) {c₁ c₂ pB : ℝ} (hc : c₁ + c₂ ≤ pB) (x : ι → BdBasket)
    (hx : ∀ i, BdOptimal (v i) bdPureAvail (bdTariff 0 0 pB) (x i)) :
    ∃ y : ι → BdBasket, (∀ i, BdOptimal (v i) bdAllAvail (bdTariff (pB - c₂) (pB - c₁) pB) (y i))
      ∧ ∑ i, w i * (bdTariff 0 0 pB (x i) - bdCost c₁ c₂ (x i)) ≤
        ∑ i, w i * (bdTariff (pB - c₂) (pB - c₁) pB (y i) - bdCost c₁ c₂ (y i)) := by
  choose y hy hle using fun i => bd_mixed_dominates_pure_consumer hc (hx i)
  exact ⟨y, hy, Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i)⟩

/-- **Claim** (Tirole, §3.5.2, p. 160): mixed bundling "also dominates unbundled sales (for the
same reason: the monopolist has more instruments)". Unbundled sales at `p₁, p₂` are the mixed
menu with `pB = p₁ + p₂`: the tariffs coincide, so the optimal choices and profits coincide. -/
theorem claim_3_5_2_b (p₁ p₂ : ℝ) (v : BdBasket → ℝ) (x : BdBasket) :
    bdUnb p₁ p₂ = bdTariff p₁ p₂ (p₁ + p₂) ∧
      (BdOptimal v bdAllAvail (bdUnb p₁ p₂) x ↔
        BdOptimal v bdAllAvail (bdTariff p₁ p₂ (p₁ + p₂)) x) := by
  have h : bdUnb p₁ p₂ = bdTariff p₁ p₂ (p₁ + p₂) := by
    funext y; rcases y with ⟨_ | _, _ | _⟩ <;> simp [bdUnb, bdTariff]
  exact ⟨h, by rw [h]⟩

/-! ### Footnote 62 -/

/-- **Footnote 62** (Tirole, p. 159). With `V` strictly concave on `[0, 2]`, `V(0) = 0` and
`θ₂ > 0`, at the per-unit price `θ₂V(2)/2` that would extract the high type's surplus from two
units, he strictly prefers one unit:
`θ₂V(1) − θ₂V(2)/2 > θ₂V(2) − 2(θ₂V(2)/2) = 0`. -/
theorem footnote_3_62 {V : ℝ → ℝ} (hV : StrictConcaveOn ℝ (Set.Icc 0 2) V) (hV0 : V 0 = 0)
    {θ₂ : ℝ} (hθ : 0 < θ₂) :
    θ₂ * V 1 - θ₂ * V 2 / 2 > θ₂ * V 2 - 2 * (θ₂ * V 2 / 2) ∧
      θ₂ * V 2 - 2 * (θ₂ * V 2 / 2) = 0 := by
  have h := hV.2 (show (0 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num) (by norm_num : (0 : ℝ) ≠ 2)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, hV0] at h
  norm_num at h
  refine ⟨?_, by ring⟩
  nlinarith

/-! ### Exercise 3.8 -/

/-- The gross surplus of Exercise 3.8 (Tirole, p. 159): `V(0) = 0`, `V(1) = 1`, `V(2) = 7/4`
(extended by `0` off `{0, 1, 2}`; only these quantities are allowed). -/
noncomputable def bdV38 (q : ℝ) : ℝ := if q = 1 then 1 else if q = 2 then 7 / 4 else 0

theorem bdV38_zero : bdV38 0 = 0 := by norm_num [bdV38]

theorem bdV38_one : bdV38 1 = 1 := by norm_num [bdV38]

theorem bdV38_two : bdV38 2 = 7 / 4 := by norm_num [bdV38]

/-- The allowed consumptions in Exercise 3.8 (Tirole, p. 159): `q ∈ {0, 1, 2}`. -/
def bdQ38 : Set ℝ := {0, 1, 2}

/-- The key bound of Exercise 3.8 (i) (Tirole, pp. 159, 165): for a feasible menu (with
`θ₁ = 1`, `θ₂ = 2`, `c = 3/4`; `NTFeasible` of §3.5.1), the profit is at most `2(1 − lam)` if
the low type gets nothing and at most `lam/4 + (1 − lam)` otherwise. -/
theorem exercise_3_8_i_bound {lam q₁ T₁ q₂ T₂ : ℝ} (hl1 : lam ≤ 1)
    (hq₁ : q₁ ∈ bdQ38) (hq₂ : q₂ ∈ bdQ38) (hF : NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂) :
    (q₁ = 0 → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ 2 * (1 - lam)) ∧
      (q₁ ≠ 0 → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ lam / 4 + (1 - lam)) := by
  obtain ⟨-, -, hIR1, -, hIC2, -⟩ := hF
  simp only [ntUtil] at hIR1 hIC2
  have hT2 : (1 - lam) * T₂ ≤ (1 - lam) * (2 * bdV38 q₂ - 2 * bdV38 q₁ + T₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hT1 : T₁ ≤ bdV38 q₁ := by linarith
  simp only [ntProfit]
  simp only [bdQ38, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁ hq₂
  rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl <;>
    simp only [bdV38_zero, bdV38_one, bdV38_two] at hT2 hT1 <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
    | (norm_num at h; done)
    | nlinarith

/-- The pure-bundling menu of Exercise 3.8 (Tirole, pp. 159, 165): nothing for the low type,
two units at `θ₂V(2) = 7/2` for the high type; feasible, with profit `2(1 − lam)`. -/
theorem exercise_3_8_pure_menu (lam : ℝ) :
    NTFeasible bdV38 1 2 0 0 2 (7 / 2) ∧ ntProfit lam (3 / 4) 0 0 2 (7 / 2) = 2 * (1 - lam) := by
  refine ⟨⟨le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩, by simp only [ntProfit]; ring⟩ <;>
    simp only [ntUtil, bdV38_zero, bdV38_two] <;> norm_num

/-- The mixed menu of the hint to Exercise 3.8 (Tirole, p. 165): `T(1) = θ₁V(1) = 1`,
`T(2) = 5/2`; feasible, with profit `lam/4 + (1 − lam)`. -/
theorem exercise_3_8_mixed_menu (lam : ℝ) :
    NTFeasible bdV38 1 2 1 1 2 (5 / 2) ∧
      ntProfit lam (3 / 4) 1 1 2 (5 / 2) = lam / 4 + (1 - lam) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩, by simp only [ntProfit]; ring⟩ <;>
    simp only [ntUtil, bdV38_one, bdV38_two] <;> norm_num

/-- **Exercise 3.8 (i)** (Tirole, p. 159). Without a technological constraint the monopolist
uses pure commodity bundling iff `lam < 4/5`: every feasible menu that serves the low type
earns strictly less than the pure-bundling profit `2(1 − lam)` exactly when `lam < 4/5`. -/
theorem exercise_3_8_i {lam : ℝ} (hl1 : lam ≤ 1) :
    (∀ q₁ T₁ q₂ T₂, q₁ ∈ bdQ38 → q₂ ∈ bdQ38 → NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂ → q₁ ≠ 0 →
      ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ < 2 * (1 - lam)) ↔ lam < 4 / 5 := by
  constructor
  · intro h
    have := h 1 1 2 (5 / 2) (by simp [bdQ38]) (by simp [bdQ38])
      (exercise_3_8_mixed_menu lam).1 one_ne_zero
    rw [(exercise_3_8_mixed_menu lam).2] at this
    linarith
  · intro hl q₁ T₁ q₂ T₂ hq₁ hq₂ hF h0
    have := (exercise_3_8_i_bound hl1 hq₁ hq₂ hF).2 h0
    linarith

/-- **Exercise 3.8 (i), optimal menus** (Tirole, pp. 159, 165). The larger of `2(1 − lam)`
(pure bundling) and `lam/4 + (1 − lam)` (the hint's mixed menu) bounds every feasible profit,
so pure bundling is optimal for `lam ≤ 4/5` and the mixed menu for `lam ≥ 4/5` (both at
`lam = 4/5`). -/
theorem exercise_3_8_i_optimal {lam q₁ T₁ q₂ T₂ : ℝ} (hl1 : lam ≤ 1)
    (hq₁ : q₁ ∈ bdQ38) (hq₂ : q₂ ∈ bdQ38) (hF : NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂) :
    (lam ≤ 4 / 5 → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ ntProfit lam (3 / 4) 0 0 2 (7 / 2)) ∧
      (4 / 5 ≤ lam → ntProfit lam (3 / 4) q₁ T₁ q₂ T₂ ≤ ntProfit lam (3 / 4) 1 1 2 (5 / 2)) := by
  have hb := exercise_3_8_i_bound hl1 hq₁ hq₂ hF
  rw [(exercise_3_8_pure_menu lam).2, (exercise_3_8_mixed_menu lam).2]
  by_cases h0 : q₁ = 0
  · have := hb.1 h0
    exact ⟨fun _ => this, fun _ => by linarith⟩
  · have := hb.2 h0
    exact ⟨fun _ => by linarith, fun _ => this⟩

/-- **Claim** (Tirole, §3.5.2.1, p. 159), in Exercise 3.8's setting. When `lam < 4/5` every
optimal menu is pure bundling: the low type gets zero units and the high type two units at a
payment equal to his gross surplus `θ₂V(2) = 7/2`. -/
theorem claim_3_5_2_a {lam q₁ T₁ q₂ T₂ : ℝ} (hl0 : 0 ≤ lam) (hl : lam < 4 / 5)
    (hq₁ : q₁ ∈ bdQ38) (hq₂ : q₂ ∈ bdQ38) (hF : NTFeasible bdV38 1 2 q₁ T₁ q₂ T₂)
    (hopt : ntProfit lam (3 / 4) 0 0 2 (7 / 2) ≤ ntProfit lam (3 / 4) q₁ T₁ q₂ T₂) :
    q₁ = 0 ∧ q₂ = 2 ∧ T₂ = 7 / 2 := by
  have hb := exercise_3_8_i_bound (by linarith : lam ≤ 1) hq₁ hq₂ hF
  rw [(exercise_3_8_pure_menu lam).2] at hopt
  have h0 : q₁ = 0 := by
    by_contra h
    have := hb.2 h
    linarith
  subst h0
  obtain ⟨-, -, hIR1, hIR2, -, -⟩ := hF
  simp only [ntUtil, bdV38_zero] at hIR1
  simp only [ntProfit] at hopt
  simp only [bdQ38, Set.mem_insert_iff, Set.mem_singleton_iff] at hq₂
  have hT1 : lam * T₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith)
  rcases hq₂ with rfl | rfl | rfl <;> simp only [ntUtil, bdV38_zero, bdV38_one, bdV38_two]
    at hIR2
  · nlinarith
  · nlinarith
  · refine ⟨rfl, rfl, ?_⟩
    have : (1 - lam) * (7 / 2 - T₂) ≤ 0 := by nlinarith
    have h7 : 7 / 2 - T₂ ≤ 0 := by
      rcases le_or_gt (7 / 2 - T₂) 0 with h | h
      · exact h
      · nlinarith
    linarith

/-- **Exercise 3.8 (i), combining packages** (Tirole, p. 165; departure). The hint's menu
`T(1) = 1`, `T(2) = 5/2` relies on consumers not combining two one-unit packages: buying two
at `2T(1) = 2` would give the high type `θ₂V(2) − 2 = 3/2 > 1 = θ₂V(2) − T(2)`. -/
theorem exercise_3_8_i_combining : 2 * bdV38 2 - 2 * 1 > 2 * bdV38 2 - 5 / 2 := by
  rw [bdV38_two]; norm_num

/-- At `lam = 4/5` both menus of Exercise 3.8 (i) earn the same (Tirole, p. 165; the hint's
"`2(1 − lam) ≥ lam/4 + (1 − lam)`, or `4/5 > lam`" is not an equivalence at this point). -/
theorem exercise_3_8_i_tie :
    ntProfit (4 / 5) (3 / 4) 0 0 2 (7 / 2) = ntProfit (4 / 5) (3 / 4) 1 1 2 (5 / 2) := by
  simp only [ntProfit]; norm_num

/-- A type-`θ` consumer's optimal number `n ∈ {0, 1, 2}` of size-1 packages at the price `p`
per package (Tirole, Exercise 3.8 (ii), p. 159). -/
def Bd38Size1Opt (θ p : ℝ) (n : ℕ) : Prop :=
  n ≤ 2 ∧ ∀ m : ℕ, m ≤ 2 → θ * bdV38 m - p * m ≤ θ * bdV38 n - p * n

/-- The profit `(lam n₁ + (1 − lam) n₂)(p − c)` with size-1 packages (Tirole, p. 165). -/
noncomputable def bd38Size1Profit (lam p : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (lam * n₁ + (1 - lam) * n₂) * (p - 3 / 4)

/-- A type-`θ` consumer's optimal purchase (`true` = buy) of one size-2 package at `p`
(Tirole, Exercise 3.8 (ii), p. 159). -/
def Bd38Size2Opt (θ p : ℝ) (b : Bool) : Prop :=
  (b = true → p ≤ θ * (7 / 4)) ∧ (b = false → θ * (7 / 4) ≤ p)

/-- The profit with size-2 packages, `(share buying)(p − 2c)` (Tirole, p. 165). -/
noncomputable def bd38Size2Profit (lam p : ℝ) (b₁ b₂ : Bool) : ℝ :=
  (lam * (if b₁ then 1 else 0) + (1 - lam) * (if b₂ then 1 else 0)) * (p - 3 / 2)

theorem bd38_size1_opt_cases {θ p : ℝ} {n : ℕ} (h : Bd38Size1Opt θ p n) :
    (n = 0 ∧ θ - p ≤ 0 ∧ θ * (7 / 4) - 2 * p ≤ 0) ∨
      (n = 1 ∧ 0 ≤ θ - p ∧ θ * (7 / 4) - 2 * p ≤ θ - p) ∨
      (n = 2 ∧ θ - p ≤ θ * (7 / 4) - 2 * p ∧ 0 ≤ θ * (7 / 4) - 2 * p) := by
  obtain ⟨hn, h⟩ := h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, bdV38_zero, bdV38_one, bdV38_two]
    at h0 h1 h2
  interval_cases n <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, bdV38_zero, bdV38_one, bdV38_two]
      at h0 h1 h2
  · exact Or.inl ⟨rfl, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)

/-- The best size-1 profit (Tirole, Exercise 3.8 (ii), p. 165): every outcome of a per-package
price `p` with optimal purchases earns at most `max(lam/4 + (1 − lam)/2, 3(1 − lam)/2)`. -/
theorem exercise_3_8_ii_size1_bound {lam p : ℝ} {n₁ n₂ : ℕ} (hl1 : lam ≤ 1)
    (h₁ : Bd38Size1Opt 1 p n₁) (h₂ : Bd38Size1Opt 2 p n₂) :
    bd38Size1Profit lam p n₁ n₂ ≤ max (lam / 4 + (1 - lam) / 2) (3 * (1 - lam) / 2) := by
  have hl1' : 0 ≤ 1 - lam := by linarith
  simp only [bd38Size1Profit]
  rcases bd38_size1_opt_cases h₁ with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;>
    rcases bd38_size1_opt_cases h₂ with ⟨rfl, c, d⟩ | ⟨rfl, c, d⟩ | ⟨rfl, c, d⟩ <;>
    push_cast <;>
    first
    | exact le_max_of_le_left (by nlinarith [hl1'])
    | exact le_max_of_le_right (by nlinarith [hl1'])

/-- The best size-2 profit (Tirole, Exercise 3.8 (ii), p. 165): at most
`max(1/4, 2(1 − lam))`. -/
theorem exercise_3_8_ii_size2_bound {lam p : ℝ} {b₁ b₂ : Bool} (hl1 : lam ≤ 1)
    (h₁ : Bd38Size2Opt 1 p b₁) (h₂ : Bd38Size2Opt 2 p b₂) :
    bd38Size2Profit lam p b₁ b₂ ≤ max (1 / 4) (2 * (1 - lam)) := by
  obtain ⟨h₁t, h₁f⟩ := h₁
  obtain ⟨h₂t, h₂f⟩ := h₂
  simp only [bd38Size2Profit]
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, forall_const,
    reduceCtorEq, IsEmpty.forall_iff] at h₁t h₁f h₂t h₂f ⊢
  · norm_num
  · exact le_max_of_le_right (by nlinarith)
  · linarith
  · exact le_max_of_le_left (by nlinarith)

/-- **Exercise 3.8 (ii)** (Tirole, p. 159). If the monopolist must choose one package size, he
strictly prefers size 2 iff `lam < 6/7`: some size-2 outcome beats every size-1 outcome
exactly when `lam < 6/7`. -/
theorem exercise_3_8_ii {lam : ℝ} (hl1 : lam < 1) :
    (∃ p b₁ b₂, Bd38Size2Opt 1 p b₁ ∧ Bd38Size2Opt 2 p b₂ ∧
      ∀ p' n₁ n₂, Bd38Size1Opt 1 p' n₁ → Bd38Size1Opt 2 p' n₂ →
        bd38Size1Profit lam p' n₁ n₂ < bd38Size2Profit lam p b₁ b₂) ↔ lam < 6 / 7 := by
  have hs1 : Bd38Size1Opt 1 1 1 ∧ Bd38Size1Opt 2 1 2 := by
    refine ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩⟩ <;>
      interval_cases m <;> norm_num [bdV38]
  constructor
  · rintro ⟨p, b₁, b₂, h₁, h₂, h⟩
    have hlt := h 1 1 2 hs1.1 hs1.2
    have hle := exercise_3_8_ii_size2_bound hl1.le h₁ h₂
    simp only [bd38Size1Profit] at hlt
    by_contra hc
    have hc := not_lt.mp hc
    have : max (1 / 4 : ℝ) (2 * (1 - lam)) ≤ lam / 4 + (1 - lam) / 2 :=
      max_le (by linarith) (by linarith)
    norm_num at hlt
    linarith
  · intro hl
    refine ⟨7 / 2, false, true, ⟨by simp, fun _ => by norm_num⟩, ⟨fun _ => by norm_num,
      by simp⟩, fun p' n₁ n₂ h₁ h₂ => ?_⟩
    have := exercise_3_8_ii_size1_bound hl1.le h₁ h₂
    have hm : max (lam / 4 + (1 - lam) / 2) (3 * (1 - lam) / 2) < 2 * (1 - lam) :=
      max_lt (by linarith) (by linarith)
    simp only [bd38Size2Profit, Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **Exercise 3.8 (ii), the hint's numbers** (Tirole, pp. 165-166). The size-2 package at
`θ₂V(2) = 7/2` earns `2(1 − lam)` and at `θ₁V(2) = 7/4` earns `1/4`; size-1 packages earn
`lam/4 + (1 − lam)/2` at `p = 1`, `0` at `p = 3/4`, `5(1 − lam)/4` at `p = 2` and
`3(1 − lam)/2` at `p = 3/2`, each with optimal purchases. -/
theorem exercise_3_8_ii_hint (lam : ℝ) :
    (Bd38Size2Opt 1 (7 / 2) false ∧ Bd38Size2Opt 2 (7 / 2) true ∧
      bd38Size2Profit lam (7 / 2) false true = 2 * (1 - lam)) ∧
    (Bd38Size2Opt 1 (7 / 4) true ∧ Bd38Size2Opt 2 (7 / 4) true ∧
      bd38Size2Profit lam (7 / 4) true true = 1 / 4) ∧
    (Bd38Size1Opt 1 1 1 ∧ Bd38Size1Opt 2 1 2 ∧
      bd38Size1Profit lam 1 1 2 = lam / 4 + (1 - lam) / 2) ∧
    (Bd38Size1Opt 1 (3 / 4) 2 ∧ Bd38Size1Opt 2 (3 / 4) 2 ∧
      bd38Size1Profit lam (3 / 4) 2 2 = 0) ∧
    (Bd38Size1Opt 1 2 0 ∧ Bd38Size1Opt 2 2 1 ∧ bd38Size1Profit lam 2 0 1 = 5 * (1 - lam) / 4) ∧
    (Bd38Size1Opt 1 (3 / 2) 0 ∧ Bd38Size1Opt 2 (3 / 2) 2 ∧
      bd38Size1Profit lam (3 / 2) 0 2 = 3 * (1 - lam) / 2) := by
  refine ⟨⟨⟨by simp, fun _ => by norm_num⟩, ⟨fun _ => by norm_num, by simp⟩, ?_⟩,
    ⟨⟨fun _ => by norm_num, by simp⟩, ⟨fun _ => by norm_num, by simp⟩, ?_⟩,
    ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩, ?_⟩,
    ⟨⟨le_rfl, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩, ?_⟩,
    ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨by norm_num, fun m hm => ?_⟩, ?_⟩,
    ⟨⟨by norm_num, fun m hm => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩, ?_⟩⟩ <;>
    first
    | (simp only [bd38Size2Profit, bd38Size1Profit]; norm_num; ring)
    | (simp only [bd38Size2Profit, bd38Size1Profit]; norm_num)
    | (interval_cases m <;> norm_num [bdV38])

/-! ### Bundling with a competitively supplied good (Schmalensee, p. 160, fn 64) -/

/-- The monopolist's margin when good 2 is supplied competitively at price = unit cost `c`
(Tirole, p. 160 and fn 64): good 1 alone at `p₁` earns `p₁ − c₁`, the bundle at `pB` earns
`pB − c − c₁`, and a purchase of good 2 alone goes to the competitive sector. -/
def bdSchMargin (p₁ pB c c₁ : ℝ) : BdBasket → ℝ
  | (false, false) => 0
  | (true, false) => p₁ - c₁
  | (false, true) => 0
  | (true, true) => pB - c - c₁

/-- The effective acceptance threshold for good 1 of a consumer valuing good 2 at `b` under
mixed bundling (good 1 at `p₁`, bundle at `pB`, good 2 at `c`): `min(p₁, pB − b) + max(0, b − c)`
(Tirole, p. 160; used for Schmalensee's claim). -/
noncomputable def bdThr (p₁ pB c b : ℝ) : ℝ := min p₁ (pB - b) + max 0 (b - c)

/-- One consumer with additive valuations under mixed bundling with a competitive good 2
(Tirole, p. 160): if he buys good 1, the monopolist's margin plus `c₁` is at most his threshold
`bdThr`, which is at most his valuation `a` of good 1; otherwise the margin is zero. -/
theorem bd_sch_consumer {a b p₁ pB c c₁ : ℝ} {x : BdBasket}
    (hx : BdOptimal (bdAdd a b) bdAllAvail (bdTariff p₁ c pB) x) :
    (x.1 = true → bdSchMargin p₁ pB c c₁ x + c₁ ≤ bdThr p₁ pB c b ∧ bdThr p₁ pB c b ≤ a) ∧
      (x.1 = false → bdSchMargin p₁ pB c c₁ x = 0) := by
  obtain ⟨-, h⟩ := hx
  have h00 := h (false, false) trivial
  have h10 := h (true, false) trivial
  have h01 := h (false, true) trivial
  have h11 := h (true, true) trivial
  have hmx := le_max_left 0 (b - c)
  have hmn1 := min_le_left p₁ (pB - b)
  have hmn2 := min_le_right p₁ (pB - b)
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp only [bdAdd, bdTariff, bdSchMargin, bdThr, Bool.false_eq_true, ↓reduceIte,
      add_zero, zero_add, sub_zero, forall_const, reduceCtorEq, IsEmpty.forall_iff,
      and_true] at h00 h10 h01 h11 ⊢
  · have hm : min p₁ (pB - b) = p₁ := min_eq_left (by linarith)
    have hx : max 0 (b - c) ≤ a - p₁ := max_le (by linarith) (by linarith)
    rw [hm]
    constructor <;> linarith
  · have hm : min p₁ (pB - b) = pB - b := min_eq_right (by linarith)
    have hx : max 0 (b - c) ≤ a + b - pB := max_le (by linarith) (by linarith)
    have hx' := le_max_right 0 (b - c)
    rw [hm]
    constructor <;> linarith

/-- **Claim (Schmalensee 1982b)** (Tirole, §3.5.2, p. 160): "a monopolist does not gain from
bundling his product to another product that is produced competitively if the consumers'
reservation values for the two products are independent". Model: consumers `(i, j)` with
weights `wa i * wb j` (independence) and additive valuations `a i`, `b j`; good 2 sells at its
cost `c`. For every mixed-bundling menu (good 1 at `p₁`, bundle at `pB`; pure bundling is the
case of a prohibitive `p₁`) and every optimal consumer choice, some single price `p` for good 1
sold separately, with optimal choices, earns at least as much. -/
theorem claim_3_5_2_c {ιa ιb : Type*} [Fintype ιa] [Fintype ιb] (wa : ιa → ℝ) (wb : ιb → ℝ)
    (hwa : ∀ i, 0 ≤ wa i) (hwb : ∀ j, 0 ≤ wb j) (a : ιa → ℝ) (b : ιb → ℝ) {c c₁ p₁ pB : ℝ}
    (x : ιa → ιb → BdBasket)
    (hx : ∀ i j, BdOptimal (bdAdd (a i) (b j)) bdAllAvail (bdTariff p₁ c pB) (x i j)) :
    ∃ p : ℝ, ∃ y : ιa → ιb → BdBasket,
      (∀ i j, BdOptimal (bdAdd (a i) (b j)) bdAllAvail (bdTariff p c (p + c)) (y i j)) ∧
      ∑ i, ∑ j, wa i * wb j * bdSchMargin p₁ pB c c₁ (x i j) ≤
        ∑ i, ∑ j, wa i * wb j * bdSchMargin p (p + c) c c₁ (y i j) := by
  classical
  set G : ℝ → ℝ := fun t => ∑ i, wa i * (if t ≤ a i then t - c₁ else 0) with hG
  set t : ιb → ℝ := fun j => bdThr p₁ pB c (b j) with ht
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℝ, ∀ i, a i < P0 := by
    refine ⟨∑ i, |a i| + 1, fun i => ?_⟩
    have h1 : |a i| ≤ ∑ k, |a k| :=
      Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (a i)
    linarith
  have hG0 : G P0 = 0 := by
    simp only [hG]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [not_le.mpr (hP0 i)]
  obtain ⟨ts, -, hts⟩ := Finset.exists_max_image (insert P0 (Finset.univ.image t)) G
    ⟨P0, Finset.mem_insert_self _ _⟩
  have hP0le : G P0 ≤ G ts := hts P0 (Finset.mem_insert_self _ _)
  have htle : ∀ j, G (t j) ≤ G ts := fun j =>
    hts (t j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ j)))
  have hgroup : ∀ j, ∑ i, wa i * bdSchMargin p₁ pB c c₁ (x i j) ≤ G ts := by
    intro j
    have hcons := fun i => bd_sch_consumer (c₁ := c₁) (hx i j)
    by_cases hc : c₁ ≤ t j
    · refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hwa i))
        (htle j)
      rcases Bool.eq_false_or_eq_true (x i j).1 with h | h
      · obtain ⟨h1, h2⟩ := (hcons i).1 h
        simp only [ht] at hc ⊢
        simp only [h2, ↓reduceIte]
        linarith
      · rw [(hcons i).2 h]
        split_ifs <;> simp only [ht] at hc ⊢ <;> linarith
    · refine le_trans (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hwa i) ?_)
        (hG0 ▸ hP0le)
      rcases Bool.eq_false_or_eq_true (x i j).1 with h | h
      · obtain ⟨h1, -⟩ := (hcons i).1 h
        simp only [ht] at hc
        linarith
      · rw [(hcons i).2 h]
  refine ⟨ts, fun i j => (decide (ts ≤ a i), decide (c ≤ b j)), fun i j => ⟨trivial, ?_⟩, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ - <;>
      by_cases h1 : ts ≤ a i <;> by_cases h2 : c ≤ b j <;>
      simp [bdAdd, bdTariff, h1, h2] <;> linarith
  · have hL : ∑ i, ∑ j, wa i * wb j * bdSchMargin p₁ pB c c₁ (x i j) =
        ∑ j, wb j * ∑ i, wa i * bdSchMargin p₁ pB c c₁ (x i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, ∑ j, wa i * wb j *
        bdSchMargin ts (ts + c) c c₁ (decide (ts ≤ a i), decide (c ≤ b j)) =
        ∑ j, wb j * G ts := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hG]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : ts ≤ a i <;> by_cases h2 : c ≤ b j <;> simp [bdSchMargin, h1, h2] <;> ring
    rw [hL, hR]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgroup j) (hwb j)

/-- **Footnote 64** (Tirole, p. 160). Let `c` be the unit cost and price of the other product.
"If the monopolist charges `pB` for the bundle, he can do the same by selling his good
separately at price `pB − c`": for any valuations and `pB ≥ c + c₁`, every optimal choice
under bundling (bundle at `pB`, good 2 alone at `c`, good 1 not sold alone) is matched by an
optimal choice under separate sales with at least the same margin. -/
theorem footnote_3_64 {v : BdBasket → ℝ} {c c₁ pB : ℝ} (hm : c + c₁ ≤ pB) {x : BdBasket}
    (hx : BdOptimal v (fun z => z ≠ (true, false)) (bdTariff 0 c pB) x) :
    ∃ y, BdOptimal v bdAllAvail (bdTariff (pB - c) c pB) y ∧
      bdSchMargin 0 pB c c₁ x ≤ bdSchMargin (pB - c) pB c c₁ y := by
  obtain ⟨hxa, hxo⟩ := hx
  obtain ⟨y, hy⟩ := bd_exists_optimal v (bdTariff (pB - c) c pB)
  have hpos : ∀ z, 0 ≤ bdSchMargin (pB - c) pB c c₁ z := by
    rintro ⟨_ | _, _ | _⟩ <;> simp only [bdSchMargin] <;> linarith
  rcases x with ⟨_ | _, _ | _⟩
  · exact ⟨y, hy, by simp only [bdSchMargin]; exact hpos y⟩
  · exact ⟨y, hy, by simp only [bdSchMargin]; exact hpos y⟩
  · exact absurd rfl hxa
  · by_cases hy1 : y.1 = true
    · refine ⟨y, hy, ?_⟩
      rcases y with ⟨_ | _, _ | _⟩
      · exact absurd hy1 (by simp)
      · exact absurd hy1 (by simp)
      · simp only [bdSchMargin]; linarith
      · simp only [bdSchMargin]; linarith
    · have hyt : y ≠ (true, false) := fun h => hy1 (by rw [h])
      have hyp : bdTariff (pB - c) c pB y = bdTariff 0 c pB y := by
        rcases y with ⟨_ | _, _ | _⟩ <;> simp_all [bdTariff]
      refine ⟨(true, true), ⟨trivial, fun z _ => ?_⟩, le_rfl⟩
      have h1 := hy.2 z trivial
      have h2 := hxo y hyt
      rw [hyp] at h1
      simp only [bdTariff] at h1 h2 ⊢
      linarith

/-- **Footnote 64, same outcome** (Tirole, p. 160). With additive valuations and `b ≥ c` (the
consumer values the other good at least at its price), the consumer's maximal utility is the
same under bundling at `pB` and under separate sale of good 1 at `pB − c`. -/
theorem footnote_3_64_same {a b c pB : ℝ} (hb : c ≤ b) {x y : BdBasket}
    (hx : BdOptimal (bdAdd a b) (fun z => z ≠ (true, false)) (bdTariff 0 c pB) x)
    (hy : BdOptimal (bdAdd a b) bdAllAvail (bdTariff (pB - c) c pB) y) :
    bdAdd a b x - bdTariff 0 c pB x = bdAdd a b y - bdTariff (pB - c) c pB y := by
  have hT : ∀ z : BdBasket, z ≠ (true, false) → bdTariff (pB - c) c pB z = bdTariff 0 c pB z := by
    rintro ⟨_ | _, _ | _⟩ h <;> simp_all [bdTariff]
  have h1 := hy.2 x trivial
  rw [hT x hx.1] at h1
  by_cases hyt : y = (true, false)
  · have h2 := hx.2 (true, true) (by simp)
    subst hyt
    simp only [bdAdd, bdTariff, ↓reduceIte, Bool.false_eq_true, add_zero] at h1 h2 ⊢
    linarith
  · have h2 := hx.2 y hyt
    rw [hT y hyt] at h1 ⊢
    linarith

/-- **Footnote 64, departure** (Tirole, p. 160). Without `b ≥ c` the outcomes differ: a
consumer with `a = 5`, `b = 0` (`c = 1`, `pB = 3`) gets utility 2 from the bundle but 3 from
good 1 alone at `pB − c = 2`. -/
theorem footnote_3_64_counterexample :
    BdOptimal (bdAdd 5 0) (fun z => z ≠ (true, false)) (bdTariff 0 1 3) (true, true) ∧
      BdOptimal (bdAdd 5 0) bdAllAvail (bdTariff (3 - 1) 1 3) (true, false) ∧
      bdAdd 5 0 (true, true) - bdTariff 0 1 3 (true, true) <
        bdAdd 5 0 (true, false) - bdTariff (3 - 1) 1 3 (true, false) := by
  refine ⟨⟨by simp, ?_⟩, ⟨trivial, ?_⟩, by norm_num [bdAdd, bdTariff]⟩ <;>
    rintro ⟨_ | _, _ | _⟩ h <;>
    first
    | exact absurd rfl h
    | norm_num [bdAdd, bdTariff]

/-- **Footnote 64, correlated valuations** (Tirole, p. 160: "This result does not extend to
correlated valuations ... the monopolist may strictly gain by pursuing mixed bundling").
Two consumers with negatively correlated valuations `(a, b) = (3, 0)` and `(2, 3)`, `c = 2`,
`c₁ = 0`: good 1 at `14/5` and the bundle at `7/2` earn `43/10`, while every separate price
with optimal choices earns at most `4`. -/
theorem footnote_3_64_correlated :
    (BdOptimal (bdAdd 3 0) bdAllAvail (bdTariff (14 / 5) 2 (7 / 2)) (true, false) ∧
      BdOptimal (bdAdd 2 3) bdAllAvail (bdTariff (14 / 5) 2 (7 / 2)) (true, true) ∧
      bdSchMargin (14 / 5) (7 / 2) 2 0 (true, false) +
        bdSchMargin (14 / 5) (7 / 2) 2 0 (true, true) = 43 / 10) ∧
    ∀ p y₁ y₂, BdOptimal (bdAdd 3 0) bdAllAvail (bdTariff p 2 (p + 2)) y₁ →
      BdOptimal (bdAdd 2 3) bdAllAvail (bdTariff p 2 (p + 2)) y₂ →
      bdSchMargin p (p + 2) 2 0 y₁ + bdSchMargin p (p + 2) 2 0 y₂ ≤ 4 := by
  refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, by norm_num [bdSchMargin]⟩, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdTariff]
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdTariff]
  · intro p y₁ y₂ h₁ h₂
    have t₁ : bdThr p (p + 2) 2 0 = p := by
      simp only [bdThr]
      rw [min_eq_left (by linarith), max_eq_left (by norm_num)]; ring
    have t₂ : bdThr p (p + 2) 2 3 = p := by
      simp only [bdThr]
      rw [min_eq_right (by linarith), max_eq_right (by norm_num)]; ring
    have c₁ := bd_sch_consumer (c₁ := 0) h₁
    have c₂ := bd_sch_consumer (c₁ := 0) h₂
    rw [t₁] at c₁
    rw [t₂] at c₂
    rcases Bool.eq_false_or_eq_true y₁.1 with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true y₂.1 with h2 | h2
    · have := c₁.1 h1; have := c₂.1 h2; linarith
    · have := c₁.1 h1; rw [c₂.2 h2]; linarith
    · have := c₂.1 h2; rw [c₁.2 h1]; linarith
    · rw [c₁.2 h1, c₂.2 h2]; norm_num

/-! ### Exercise 3.10 (block booking) -/

/-- With additive valuations and unbundled sales, a consumer who buys a good values it at
least at its price (Tirole, Exercise 3.10, p. 160). -/
theorem bd_unb_consumer {a b p₁ p₂ : ℝ} {x : BdBasket}
    (hx : BdOptimal (bdAdd a b) bdAllAvail (bdUnb p₁ p₂) x) :
    (x.1 = true → p₁ ≤ a) ∧ (x.2 = true → p₂ ≤ b) := by
  obtain ⟨-, h⟩ := hx
  have h00 := h (false, false) trivial
  have h10 := h (true, false) trivial
  have h01 := h (false, true) trivial
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp only [bdAdd, bdUnb, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, sub_zero,
      forall_const, IsEmpty.forall_iff, and_true, true_and] at h00 h10 h01 ⊢
  · linarith
  · linarith
  · constructor <;> linarith

/-- **Exercise 3.10, film 1** (Tirole, p. 166): sold separately to theaters valuing it at 4 and
3, film 1 earns at most `max(4, 2 × 3) = 6`. -/
theorem exercise_3_10_film1 {p₁ p₂ : ℝ} {x y : BdBasket}
    (hx : BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x)
    (hy : BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y) :
    (if x.1 then p₁ else 0) + (if y.1 then p₁ else 0) ≤ 6 := by
  have h1 := (bd_unb_consumer hx).1
  have h2 := (bd_unb_consumer hy).1
  rcases Bool.eq_false_or_eq_true x.1 with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true y.1 with hy1 | hy1 <;>
    simp only [hx1, hy1, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | linarith [h1 hx1, h2 hy1]
    | linarith [h1 hx1]
    | linarith [h2 hy1]
    | norm_num

/-- **Exercise 3.10, film 2, and the hint's typo** (Tirole, p. 166). Sold separately to theaters
valuing it at 1 and 2, film 2 earns at most 2, and 2 is attained (price 2, or price 1 to both);
the hint prints "`max(2, 2 × 1) = 4`", but `max(2, 2 × 1) = 2`. -/
theorem exercise_3_10_hint_film2 :
    (∀ p₁ p₂ x y, BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x →
      BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y →
      (if x.2 then p₂ else 0) + (if y.2 then p₂ else 0) ≤ 2) ∧
    max (2 : ℝ) (2 * 1) = 2 ∧ max (2 : ℝ) (2 * 1) ≠ 4 := by
  refine ⟨fun p₁ p₂ x y hx hy => ?_, by norm_num, by norm_num⟩
  have h1 := (bd_unb_consumer hx).2
  have h2 := (bd_unb_consumer hy).2
  rcases Bool.eq_false_or_eq_true x.2 with hx1 | hx1 <;>
    rcases Bool.eq_false_or_eq_true y.2 with hy1 | hy1 <;>
    simp only [hx1, hy1, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | linarith [h1 hx1, h2 hy1]
    | linarith [h1 hx1]
    | linarith [h2 hy1]
    | norm_num

/-- **Exercise 3.10, separate sales** (Tirole, pp. 160, 166): at any prices `p₁, p₂` and any
optimal choices of the two theaters, separate sales earn at most `6 + 2 = 8`, and `8` is
attained (`p₁ = 3`, `p₂ = 1`, both theaters buy both films). -/
theorem exercise_3_10_separate :
    (∀ p₁ p₂ x y, BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x →
      BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y → bdUnb p₁ p₂ x + bdUnb p₁ p₂ y ≤ 8) ∧
    BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb 3 1) (true, true) ∧
    BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb 3 1) (true, true) ∧
    bdUnb 3 1 (true, true) + bdUnb 3 1 (true, true) = 8 := by
  refine ⟨fun p₁ p₂ x y hx hy => ?_, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩, by norm_num [bdUnb]⟩
  · have h1 := exercise_3_10_film1 hx hy
    have h2 := exercise_3_10_hint_film2.1 p₁ p₂ x y hx hy
    simp only [bdUnb]
    linarith
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdUnb]
  · rintro ⟨_ | _, _ | _⟩ _ <;> norm_num [bdAdd, bdUnb]

/-- **Exercise 3.10** (Tirole, p. 160). The film producer wants to bundle: separate sales earn
at most 8, whereas the bundle at `5` (each theater's total willingness to pay) is bought by
both theaters, earning `2 × 5 = 10`. -/
theorem exercise_3_10 :
    (∀ p₁ p₂ x y, BdOptimal (bdAdd 4 1) bdAllAvail (bdUnb p₁ p₂) x →
      BdOptimal (bdAdd 3 2) bdAllAvail (bdUnb p₁ p₂) y → bdUnb p₁ p₂ x + bdUnb p₁ p₂ y ≤ 8) ∧
    BdOptimal (bdAdd 4 1) bdPureAvail (bdTariff 0 0 5) (true, true) ∧
    BdOptimal (bdAdd 3 2) bdPureAvail (bdTariff 0 0 5) (true, true) ∧
    bdTariff 0 0 5 (true, true) + bdTariff 0 0 5 (true, true) = 10 := by
  refine ⟨exercise_3_10_separate.1, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by norm_num [bdTariff]⟩ <;>
    rintro ⟨_ | _, _ | _⟩ h <;> simp_all [bdPureAvail, bdAdd, bdTariff] <;> norm_num at *

/-- **Exercise 3.10, strict version** (Tirole, p. 160): at the bundle price `9/2` both theaters
strictly prefer to buy, so every optimal choice earns `9 > 8`. -/
theorem exercise_3_10_strict {x y : BdBasket}
    (hx : BdOptimal (bdAdd 4 1) bdPureAvail (bdTariff 0 0 (9 / 2)) x)
    (hy : BdOptimal (bdAdd 3 2) bdPureAvail (bdTariff 0 0 (9 / 2)) y) :
    bdTariff 0 0 (9 / 2) x + bdTariff 0 0 (9 / 2) y = 9 := by
  have hx2 := hx.2 (true, true) rfl
  have hy2 := hy.2 (true, true) rfl
  obtain ⟨hxa, -⟩ := hx
  obtain ⟨hya, -⟩ := hy
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    simp_all [bdPureAvail, bdAdd, bdTariff] <;> norm_num at *

/-- **Exercise 3.10, upper bound** (Tirole, p. 160): under any tariff with `T(∅) = 0` and
nothing always available, optimal choices of the two theaters pay at most their total
valuations `5 + 5 = 10`; so the bundle at `5` is optimal among all selling schemes. -/
theorem exercise_3_10_upper {avail : BdBasket → Prop} {T : BdBasket → ℝ}
    (h0 : avail (false, false)) (hT0 : T (false, false) = 0) {x y : BdBasket}
    (hx : BdOptimal (bdAdd 4 1) avail T x) (hy : BdOptimal (bdAdd 3 2) avail T y) :
    T x + T y ≤ 10 := by
  have hx0 := hx.2 _ h0
  have hy0 := hy.2 _ h0
  have hvx : bdAdd 4 1 x ≤ 5 := by
    rcases x with ⟨_ | _, _ | _⟩ <;> norm_num [bdAdd]
  have hvy : bdAdd 3 2 y ≤ 5 := by
    rcases y with ⟨_ | _, _ | _⟩ <;> norm_num [bdAdd]
  have e1 : bdAdd 4 1 (false, false) = 0 := by norm_num [bdAdd]
  have e2 : bdAdd 3 2 (false, false) = 0 := by norm_num [bdAdd]
  rw [hT0, e1] at hx0
  rw [hT0, e2] at hy0
  linarith

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The insurance market as quality discrimination

Tirole, §3.5.3 (pp. 160-162) and Figure 3.8. A consumer with income `I` loses `L` with
probability `θ`. The contract `(p, s)` (premium `p` in all states, reimbursement `s` after an
accident) gives expected utility `θU(I − p − L + s) + (1 − θ)U(I − p)` (`insEU`) and the
risk-neutral monopolist the profit `p − θs` (`insProfit`). `U` is a strictly increasing,
strictly concave, differentiable von Neumann-Morgenstern utility (`InsUtility`, instance
`insCARA`, `U(x) = −e^{−x}`).

Proved:
* (3.16) individual rationality (`eq_3_16`); under full information every profit-maximising
  contract is full insurance `s = L` with binding (3.16), and one exists (`claim_3_5_3_a`);
  Borch's rule `U'(I − p − L + s)/U'(I − p) = 1 ⇔ s = L` (`claim_3_5_3_b`); footnote 69, the
  low type's full-insurance premium is lower (`footnote_3_69`), and the high-risk type would
  like the low-risk full-insurance policy (`claim_3_5_3_g`).
* The partial derivatives `∂u/∂s = θU'`, `∂u/∂p = −(θU'(·) + (1 − θ)U'(·))` and the MRS
  (`claim_3_5_3_c`, `insMRS`); (3.17) `∂MRS/∂θ > 0` (`eq_3_17`); the MRS is strictly increasing
  in `θ` (`claim_3_5_3_d`).
* Sorting: every incentive-compatible menu has `s₂ ≥ s₁` (and `p₂ ≥ p₁`) (`claim_3_5_3_e`).
* No distortion at the top: a feasible menu with `s₂ < L` is strictly improved by moving
  the high-risk type to full insurance along his indifference curve (`claim_3_5_3_f`); every
  optimal menu (`InsOptimal`) has `s₂ = L`, `s₁ ≤ L` and the high risks at their minimal rent
  (`claim_3_5_3_i`, via `ins_improve_low_over`, `ins_improve_high`); distortion at the bottom,
  `s₁ < L` (`claim_3_5_3_j`, by an explicit first-order perturbation `ins_improve_pool`); the
  low risks get zero net surplus (`claim_3_5_3_k`).
* An optimal menu exists for every `InsUtility` (`ins_optimal_exists`, compactness via
  `ins_bounded`), so these "every optimal menu" results are not vacuous.
* Figure 3.8: indifference curves of low risks are steeper, isoprofit lines have slope
  `−(1 − θ)/θ`, tangency on the 45° line (`figure_3_8`, `figure_3_8_isoprofit`); a contract
  accepted by a consumer with positive profit involves positive insurance (`claim_3_5_3_h`).
* Figure 3.8c: below an explicit `lam` threshold in `U'(I − L)`, `U'(I)` the low risks are
  excluded at every optimum and exclusion is optimal (`figure_3_8_c`, `figure_3_8_c_threshold`);
  Figure 3.8d: above an explicit threshold in the full-information premiums every optimum has
  `0 < s₁ < L` (`figure_3_8_d`, `figure_3_8_d_threshold`); footnote 68 (`footnote_3_68`); both
  regimes on a CARA instance (`figure_3_8_cd_instance`).

Departures: `lam` is the proportion of low risks; the thresholds are sufficient conditions, not
the exact switching point; the text's "when the proportion of low-risk consumers is smaller"
(p. 162) is a misprint for "larger" (Figure 3.8 caption; `figure_3_8_cd_instance`).
-/

namespace TIO.PriceDiscrimination

/-! ### The model (§3.5.3, p. 160) -/

/-- A von Neumann-Morgenstern utility for §3.5.3 (Tirole, p. 160): strictly increasing,
strictly concave (risk averse), with derivative `dU > 0` everywhere. -/
structure InsUtility where
  /-- The utility of money. -/
  U : ℝ → ℝ
  /-- Its derivative `U'`. -/
  dU : ℝ → ℝ
  mono : StrictMono U
  concave : StrictConcaveOn ℝ Set.univ U
  deriv : ∀ x, HasDerivAt U (dU x) x
  dU_pos : ∀ x, 0 < dU x

/-- Expected utility `θU(I − p − L + s) + (1 − θ)U(I − p)` of the contract `(p, s)` (Tirole,
p. 160). -/
def insEU (U : ℝ → ℝ) (I L θ p s : ℝ) : ℝ := θ * U (I - p - L + s) + (1 - θ) * U (I - p)

/-- The firm's expected profit `p − θs` (Tirole, p. 160). -/
def insProfit (θ p s : ℝ) : ℝ := p - θ * s

/-- Individual rationality (3.16) (Tirole, p. 161): the contract beats no insurance. -/
def InsIR (U : ℝ → ℝ) (I L θ p s : ℝ) : Prop := insEU U I L θ 0 0 ≤ insEU U I L θ p s

/-- The CARA utility `U(x) = −e^{−x}` is an `InsUtility` (instance of the hypotheses). -/
noncomputable def insCARA : InsUtility where
  U := fun x => -Real.exp (-x)
  dU := fun x => Real.exp (-x)
  mono := fun x y h => by
    simp only [neg_lt_neg_iff]
    exact Real.exp_lt_exp.2 (by linarith)
  concave := by
    have hd : ∀ x, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x)) x := fun x => by
      have h := ((hasDerivAt_neg x).exp).neg
      simp only [mul_neg, mul_one, neg_neg] at h
      exact h
    have hder : deriv (fun x => -Real.exp (-x)) = fun x => Real.exp (-x) :=
      funext fun x => (hd x).deriv
    refine StrictAnti.strictConcaveOn_univ_of_deriv ?_ ?_
    · exact continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    · rw [hder]
      exact fun x y h => Real.exp_lt_exp.2 (by linarith)
  deriv := fun x => by
    have h := ((hasDerivAt_neg x).exp).neg
    simp only [mul_neg, mul_one, neg_neg] at h
    exact h
  dU_pos := fun x => Real.exp_pos _

theorem InsUtility.continuous (u : InsUtility) : Continuous u.U :=
  continuous_iff_continuousAt.2 fun x => (u.deriv x).continuousAt

/-- Full insurance gives the certain income `I − p`. -/
theorem ins_EU_full (U : ℝ → ℝ) (I L θ p : ℝ) : insEU U I L θ p L = U (I - p) := by
  simp only [insEU]; ring_nf

/-- Jensen's inequality for the two-state lottery, weak form. -/
theorem ins_jensen (u : InsUtility) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (y x : ℝ) :
    θ * u.U y + (1 - θ) * u.U x ≤ u.U (θ * y + (1 - θ) * x) := by
  have := u.concave.concaveOn.2 (Set.mem_univ y) (Set.mem_univ x) h0
    (show (0 : ℝ) ≤ 1 - θ by linarith) (by ring)
  simpa only [smul_eq_mul] using this

/-- Jensen's inequality for the two-state lottery, strict form. -/
theorem ins_jensen_strict (u : InsUtility) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {y x : ℝ}
    (hne : y ≠ x) : θ * u.U y + (1 - θ) * u.U x < u.U (θ * y + (1 - θ) * x) := by
  have := u.concave.2 (Set.mem_univ y) (Set.mem_univ x) hne h0
    (show (0 : ℝ) < 1 - θ by linarith) (by ring)
  simpa only [smul_eq_mul] using this

/-- The derivative of a strictly concave utility is strictly decreasing. -/
theorem ins_dU_strictAnti (u : InsUtility) : StrictAnti u.dU := fun x y hxy =>
  (u.concave.lt_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy (u.deriv y)).trans
    (u.concave.slope_lt_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy (u.deriv x))

/-- The tangent line lies above a concave differentiable utility. -/
theorem ins_tangent (u : InsUtility) (x y : ℝ) : u.U y ≤ u.U x + u.dU x * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · have := u.concave.concaveOn.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h
      (u.deriv x)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := u.concave.concaveOn.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h
      (u.deriv x)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-! ### Full information (pp. 160-161) -/

/-- **Equation (3.16)** (Tirole, p. 161): individual rationality reads
`θU(I − p − L + s) + (1 − θ)U(I − p) ≥ θU(I − L) + (1 − θ)U(I)`. -/
theorem eq_3_16 (U : ℝ → ℝ) (I L θ p s : ℝ) :
    InsIR U I L θ p s ↔
      θ * U (I - L) + (1 - θ) * U I ≤ θ * U (I - p - L + s) + (1 - θ) * U (I - p) := by
  simp only [InsIR, insEU, sub_zero, add_zero]

/-- **Claim** (Tirole, §3.5.3, p. 161): "the maximization of the expected profit `(p − θs)`
over the contract `(p, s)` subject to constraint 3.16 implies that `s = L`". For `0 < θ < 1`
and `L ≥ 0` there is a full-insurance contract `(p*, L)` at which (3.16) binds; it maximises
profit subject to (3.16), and every contract satisfying (3.16) with at least its profit is
`(p*, L)` itself. -/
theorem claim_3_5_3_a (u : InsUtility) {I L θ : ℝ} (hL : 0 ≤ L) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ pstar, insEU u.U I L θ pstar L = insEU u.U I L θ 0 0 ∧
      (∀ p s, InsIR u.U I L θ p s → insProfit θ p s ≤ insProfit θ pstar L) ∧
      (∀ p s, InsIR u.U I L θ p s → insProfit θ pstar L ≤ insProfit θ p s →
        s = L ∧ p = pstar) := by
  have hmem : insEU u.U I L θ 0 0 ∈ Set.Icc (u.U (I - L)) (u.U I) := by
    have hle : u.U (I - L) ≤ u.U I := u.mono.monotone (by linarith)
    simp only [insEU, sub_zero, add_zero, Set.mem_Icc]
    constructor <;> nlinarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : I - L ≤ I)
    u.continuous.continuousOn hmem
  refine ⟨I - x, ?_, ?_, ?_⟩
  · rw [ins_EU_full, sub_sub_cancel, hx]
  · intro p s hIR
    have hJ := ins_jensen u hθ0.le hθ1.le (I - p - L + s) (I - p)
    have : u.U x ≤ u.U (θ * (I - p - L + s) + (1 - θ) * (I - p)) := by
      rw [hx]; exact hIR.trans (by simpa only [insEU] using hJ)
    have := u.mono.le_iff_le.1 this
    simp only [insProfit]
    nlinarith
  · intro p s hIR hge
    by_cases hs : s = L
    · subst hs
      refine ⟨rfl, ?_⟩
      have hU : u.U x ≤ u.U (I - p) := by rw [hx, ← ins_EU_full u.U I s θ p]; exact hIR
      have := u.mono.le_iff_le.1 hU
      simp only [insProfit] at hge
      linarith
    · exfalso
      have hJ := ins_jensen_strict u hθ0 hθ1 (y := I - p - L + s) (x := I - p)
        (by intro h; apply hs; linarith)
      have : u.U x < u.U (θ * (I - p - L + s) + (1 - θ) * (I - p)) := by
        rw [hx]; exact lt_of_le_of_lt hIR (by simpa only [insEU] using hJ)
      have := u.mono.lt_iff_lt.1 this
      simp only [insProfit] at hge
      nlinarith

/-- **Claim (Borch's rule)** (Tirole, p. 161): the consumer's rate of substitution between
income in the two states, `U'(I − p − L + s)/U'(I − p)`, equals the firm's `1/1` iff
`I − p − L + s = I − p`, that is `s = L`. -/
theorem claim_3_5_3_b (u : InsUtility) (I L p s : ℝ) :
    u.dU (I - p - L + s) / u.dU (I - p) = 1 ↔ s = L := by
  rw [div_eq_one_iff_eq (u.dU_pos _).ne']
  constructor
  · intro h
    have := (ins_dU_strictAnti u).injective h
    linarith
  · rintro rfl; ring_nf

/-- **Footnote 69** (Tirole, p. 161): under full information the firm "would offer the low type
a lower premium for the service `s = L` because the low type does better without insurance than
the high type". With `L > 0` and `θ₁ < θ₂`, the full-insurance premiums at which (3.16) binds
satisfy `p₁* < p₂*`. -/
theorem footnote_3_69 (u : InsUtility) {I L θ₁ θ₂ p₁ p₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂)
    (h₁ : insEU u.U I L θ₁ p₁ L = insEU u.U I L θ₁ 0 0)
    (h₂ : insEU u.U I L θ₂ p₂ L = insEU u.U I L θ₂ 0 0) : p₁ < p₂ := by
  rw [ins_EU_full] at h₁ h₂
  have hlt : u.U (I - L) < u.U I := u.mono (by linarith)
  have : u.U (I - p₂) < u.U (I - p₁) := by
    rw [h₁, h₂]; simp only [insEU, sub_zero, add_zero]; nlinarith
  have := u.mono.lt_iff_lt.1 this
  linarith

/-- **Claim** (Tirole, p. 162): "the high-risk consumers would like to be able to purchase the
low-risk consumers' full insurance policy": with the binding full-information premiums,
`U(I − p₁*) > U(I − p₂*)`, the high-risk type's full-information utility. -/
theorem claim_3_5_3_g (u : InsUtility) {I L θ₁ θ₂ p₁ p₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂)
    (h₁ : insEU u.U I L θ₁ p₁ L = insEU u.U I L θ₁ 0 0)
    (h₂ : insEU u.U I L θ₂ p₂ L = insEU u.U I L θ₂ 0 0) :
    insEU u.U I L θ₂ p₂ L < insEU u.U I L θ₂ p₁ L := by
  rw [ins_EU_full, ins_EU_full]
  exact u.mono (by linarith [footnote_3_69 u hL h12 h₁ h₂])

/-! ### Screening (pp. 161-162) -/

/-- The marginal rate of substitution between insurance services and income,
`(∂u/∂s)/(−∂u/∂p) = θU'(I − p − L + s)/(θU'(I − p − L + s) + (1 − θ)U'(I − p))` (Tirole,
p. 161). -/
noncomputable def insMRS (dU : ℝ → ℝ) (I L θ p s : ℝ) : ℝ :=
  θ * dU (I - p - L + s) / (θ * dU (I - p - L + s) + (1 - θ) * dU (I - p))

/-- **Claim** (Tirole, p. 161): `∂u/∂s = θU'(I − p − L + s)` and
`∂u/∂p = −(θU'(I − p − L + s) + (1 − θ)U'(I − p))`, so their ratio is `insMRS`. -/
theorem claim_3_5_3_c (u : InsUtility) (I L θ p s : ℝ) :
    HasDerivAt (fun s' => insEU u.U I L θ p s') (θ * u.dU (I - p - L + s)) s ∧
      HasDerivAt (fun p' => insEU u.U I L θ p' s)
        (-(θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p))) p ∧
      insMRS u.dU I L θ p s = θ * u.dU (I - p - L + s) /
        (-(-(θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p)))) := by
  refine ⟨?_, ?_, by simp only [insMRS, neg_neg]⟩
  · have ha : HasDerivAt (fun s' : ℝ => I - p - L + s') 1 s := by
      simpa using (hasDerivAt_id s).const_add (I - p - L)
    have := ((u.deriv (I - p - L + s)).comp s ha).const_mul θ |>.add_const
      ((1 - θ) * u.U (I - p))
    convert this using 1
    · funext t; simp only [insEU, Function.comp_apply]
    · ring
  · have ha : HasDerivAt (fun p' : ℝ => I - p' - L + s) (-1) p := by
      have := ((hasDerivAt_id p).const_sub I).sub_const L |>.add_const s
      simpa using this
    have hb : HasDerivAt (fun p' : ℝ => I - p') (-1) p := by
      simpa using (hasDerivAt_id p).const_sub I
    have := (((u.deriv (I - p - L + s)).comp p ha).const_mul θ).add
      (((u.deriv (I - p)).comp p hb).const_mul (1 - θ))
    convert this using 1
    · funext t; simp only [insEU, Function.comp_apply, Pi.add_apply]
    · ring

/-- The denominator `θA + (1 − θ)B` of the MRS is positive for `A, B > 0`, `θ ∈ [0, 1]`. -/
theorem ins_denom_pos {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < θ * A + (1 - θ) * B := by
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left A B) h0,
    mul_le_mul_of_nonneg_left (min_le_right A B) (sub_nonneg.2 h1), lt_min hA hB]

/-- **Equation (3.17)** (Tirole, p. 161): `∂/∂θ [(∂u/∂s)/(−∂u/∂p)] > 0`. Holding the contract
fixed (so `U'(I − p − L + s) = A > 0`, `U'(I − p) = B > 0`), the MRS `θA/(θA + (1 − θ)B)` has
derivative `AB/(θA + (1 − θ)B)² > 0` at every `θ ∈ [0, 1]`. -/
theorem eq_3_17 (u : InsUtility) (I L p s : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasDerivAt (fun θ' => insMRS u.dU I L θ' p s)
      (u.dU (I - p - L + s) * u.dU (I - p) /
        (θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p)) ^ 2) θ ∧
      0 < u.dU (I - p - L + s) * u.dU (I - p) /
        (θ * u.dU (I - p - L + s) + (1 - θ) * u.dU (I - p)) ^ 2 := by
  set A := u.dU (I - p - L + s)
  set B := u.dU (I - p)
  have hA : 0 < A := u.dU_pos _
  have hB : 0 < B := u.dU_pos _
  have hD : 0 < θ * A + (1 - θ) * B := ins_denom_pos hA hB h0 h1
  refine ⟨?_, by positivity⟩
  have hn : HasDerivAt (fun θ' : ℝ => θ' * A) A θ := by
    simpa using (hasDerivAt_id θ).mul_const A
  have hd : HasDerivAt (fun θ' : ℝ => θ' * A + (1 - θ') * B) (A - B) θ := by
    have := ((hasDerivAt_id θ).mul_const A).add (((hasDerivAt_id θ).const_sub 1).mul_const B)
    convert this using 1
    · funext t; simp only [Pi.add_apply, id]
    · ring
  have := hn.div hd hD.ne'
  convert this using 1
  · funext t; simp only [insMRS, Pi.div_apply, A, B]
  · field_simp
    ring

/-- **Claim** (Tirole, p. 161): "when the probability of accident increases, the consumer is more
eager to buy insurance services": for `0 ≤ θ₁ < θ₂ ≤ 1` the MRS at any contract is strictly
higher for `θ₂`. -/
theorem claim_3_5_3_d (u : InsUtility) (I L p s : ℝ) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂)
    (h1 : θ₂ ≤ 1) : insMRS u.dU I L θ₁ p s < insMRS u.dU I L θ₂ p s := by
  simp only [insMRS]
  set A := u.dU (I - p - L + s)
  set B := u.dU (I - p)
  have hA : 0 < A := u.dU_pos _
  have hB : 0 < B := u.dU_pos _
  rw [div_lt_div_iff₀ (ins_denom_pos hA hB h0 (by linarith))
    (ins_denom_pos hA hB (by linarith) h1)]
  nlinarith [mul_pos (mul_pos hA hB) (sub_pos.2 h12)]

/-- **Claim** (Tirole, p. 161): inequality (3.17) "implies that the only way to discriminate
between the two types of buyers is to induce high-risk consumers to get more insurance:
`s₂ ≥ s₁`". For any menu satisfying both incentive-compatibility constraints, with
`0 ≤ θ₁ < θ₂ ≤ 1`, `s₁ ≤ s₂` and `p₁ ≤ p₂`. Only strict monotonicity of `U` is used. -/
theorem claim_3_5_3_e (u : InsUtility) {I L θ₁ θ₂ p₁ s₁ p₂ s₂ : ℝ} (h0 : 0 ≤ θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ ≤ 1)
    (hIC1 : insEU u.U I L θ₁ p₂ s₂ ≤ insEU u.U I L θ₁ p₁ s₁)
    (hIC2 : insEU u.U I L θ₂ p₁ s₁ ≤ insEU u.U I L θ₂ p₂ s₂) : s₁ ≤ s₂ ∧ p₁ ≤ p₂ := by
  simp only [insEU] at hIC1 hIC2
  set DA := u.U (I - p₁) - u.U (I - p₂)
  set DB := u.U (I - p₁ - L + s₁) - u.U (I - p₂ - L + s₂)
  have hBA : DB ≤ DA := by nlinarith
  have hA : 0 ≤ DA := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hBA)]
  have hB : DB ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hBA)]
  have hp := u.mono.le_iff_le.1 (sub_nonneg.1 hA)
  have hs := u.mono.le_iff_le.1 (sub_nonpos.1 hB)
  constructor <;> linarith

/-- A feasible insurance menu (Tirole, pp. 161-162): `(p₁, s₁)` for type `θ₁`, `(p₂, s₂)` for
type `θ₂`; both individual-rationality constraints (3.16) and both incentive constraints. -/
def InsFeasible (U : ℝ → ℝ) (I L θ₁ θ₂ p₁ s₁ p₂ s₂ : ℝ) : Prop :=
  InsIR U I L θ₁ p₁ s₁ ∧ InsIR U I L θ₂ p₂ s₂ ∧
    insEU U I L θ₁ p₂ s₂ ≤ insEU U I L θ₁ p₁ s₁ ∧ insEU U I L θ₂ p₁ s₁ ≤ insEU U I L θ₂ p₂ s₂

/-- The monopolist's expected profit `lam(p₁ − θ₁s₁) + (1 − lam)(p₂ − θ₂s₂)` (Tirole, p. 162;
`lam` the proportion of low risks). -/
def insMenuProfit (lam θ₁ θ₂ p₁ s₁ p₂ s₂ : ℝ) : ℝ :=
  lam * insProfit θ₁ p₁ s₁ + (1 - lam) * insProfit θ₂ p₂ s₂

/-- **Claim** (Tirole, p. 161, Stiglitz's conclusion "the high-risk consumers get full insurance
(`s₂ = L`)", partial). With `0 < θ₁ < θ₂ < 1` and `lam < 1`, any feasible menu with `s₂ < L`
is strictly improved by replacing `(p₂, s₂)` by the full-insurance contract `(p₂', L)` on the
high-risk type's indifference curve; so at an optimal menu `s₂ ≥ L`. -/
theorem claim_3_5_3_f (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hlam : lam < 1) (hs : s₂ < L)
    (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂) :
    ∃ p₂', InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂' L ∧
      insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ < insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂' L := by
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  set w₂ := I - p₂ - L + s₂
  set w₁ := I - p₂
  have hw : w₂ < w₁ := by simp only [w₂, w₁]; linarith
  have hUw : u.U w₂ < u.U w₁ := u.mono hw
  have hmem : insEU u.U I L θ₂ p₂ s₂ ∈ Set.Icc (u.U w₂) (u.U w₁) := by
    simp only [insEU, Set.mem_Icc]
    constructor <;> nlinarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hw.le u.continuous.continuousOn hmem
  have hnew : insEU u.U I L θ₂ (I - x) L = insEU u.U I L θ₂ p₂ s₂ := by
    rw [ins_EU_full, sub_sub_cancel, hx]
  have hnew1 : insEU u.U I L θ₁ (I - x) L = insEU u.U I L θ₂ p₂ s₂ := by
    rw [ins_EU_full, sub_sub_cancel, hx]
  have h1le : insEU u.U I L θ₂ p₂ s₂ ≤ insEU u.U I L θ₁ p₂ s₂ := by
    simp only [insEU]; nlinarith
  refine ⟨I - x, ⟨hIR1, ?_, ?_, ?_⟩, ?_⟩
  · simp only [InsIR] at hIR2 ⊢; rw [hnew]; exact hIR2
  · rw [hnew1]; exact h1le.trans hIC1
  · rw [hnew]; exact hIC2
  · have hJ := ins_jensen_strict u (by linarith) h1 hw.ne
    have : u.U x < u.U (θ₂ * w₂ + (1 - θ₂) * w₁) := by
      rw [hx]; simpa only [insEU] using hJ
    have hxlt := u.mono.lt_iff_lt.1 this
    simp only [insMenuProfit, insProfit, w₂, w₁] at hxlt ⊢
    nlinarith

/-! ### Figure 3.8 (p. 162) -/

/-- **Figure 3.8** (Tirole, p. 162). In consumption space (`x` = income without accident,
`y` = income after an accident), type `θ`'s utility `θU(y) + (1 − θ)U(x)` has partial
derivatives `(1 − θ)U'(x)` and `θU'(y)`, so its indifference curve has slope
`−(1 − θ)U'(x)/(θU'(y))`. "The low-risk consumers' indifference curve is always steeper than the
high-risk consumers'": for `0 < θ₁ < θ₂` the slope magnitude is strictly larger for `θ₁`; on
the 45° line it equals the isoprofit slope `(1 − θ)/θ`. -/
theorem figure_3_8 (u : InsUtility) {θ θ₁ θ₂ : ℝ} (x y : ℝ) (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) :
    HasDerivAt (fun x' => θ * u.U y + (1 - θ) * u.U x') ((1 - θ) * u.dU x) x ∧
      HasDerivAt (fun y' => θ * u.U y' + (1 - θ) * u.U x) (θ * u.dU y) y ∧
      (1 - θ₂) * u.dU x / (θ₂ * u.dU y) < (1 - θ₁) * u.dU x / (θ₁ * u.dU y) ∧
      (1 - θ) * u.dU x / (θ * u.dU x) = (1 - θ) / θ := by
  have hx := u.dU_pos x
  have hy := u.dU_pos y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ((u.deriv x).const_mul (1 - θ)).const_add (θ * u.U y)
  · simpa using ((u.deriv y).const_mul θ).add_const ((1 - θ) * u.U x)
  · rw [div_lt_div_iff₀ (mul_pos (by linarith) hy) (mul_pos h0 hy)]
    nlinarith [mul_pos (mul_pos hx hy) (sub_pos.2 h12)]
  · rw [mul_comm θ, ← div_div, mul_div_assoc, div_self hx.ne', mul_one]

/-- **Figure 3.8, isoprofit lines** (Tirole, p. 162): in consumption coordinates
`x = I − p`, `y = I − p − L + s` the profit is `I − θL − (1 − θ)x − θy`, a line of slope
`−(1 − θ)/θ`. -/
theorem figure_3_8_isoprofit (I L θ p s : ℝ) :
    insProfit θ p s = I - θ * L - (1 - θ) * (I - p) - θ * (I - p - L + s) := by
  simp only [insProfit]; ring

/-- **Claim** (Tirole, p. 162): "to generate gains from trade between the risk-neutral insurance
company and the risk-averse low-risk customers, this point must ... involve positive insurance".
A contract accepted by a type-`θ` consumer (3.16) with `s ≤ 0` earns the firm at most zero
(`0 ≤ θ ≤ 1`, `L ≥ 0`). -/
theorem claim_3_5_3_h (u : InsUtility) {I L θ p s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hL : 0 ≤ L)
    (hs : s ≤ 0) (hIR : InsIR u.U I L θ p s) : insProfit θ p s ≤ 0 := by
  simp only [InsIR, insEU, sub_zero, add_zero] at hIR
  have t1 := ins_tangent u (I - L) (I - p - L + s)
  have t2 := ins_tangent u I (I - p)
  have hAB : u.dU I ≤ u.dU (I - L) := (ins_dU_strictAnti u).antitone (by linarith)
  have hB := u.dU_pos I
  simp only [insProfit]
  by_contra hc
  push Not at hc
  -- the tangent bound gives `0 ≤ θA(s − p) + (1 − θ)B(−p)` with `A ≥ B > 0`
  have key : 0 ≤ θ * (u.dU (I - L) * (s - p)) + (1 - θ) * (u.dU I * (-p)) := by
    have e1 : I - p - L + s - (I - L) = s - p := by ring
    have e2 : I - p - I = -p := by ring
    rw [e1] at t1
    rw [e2] at t2
    nlinarith
  rcases le_or_gt (s - p) 0 with ha | ha
  · have : u.dU (I - L) * (s - p) ≤ u.dU I * (s - p) := mul_le_mul_of_nonpos_right hAB ha
    nlinarith
  · nlinarith

/-! ### The monopoly optimum: Stiglitz's conclusion (p. 161) -/

/-- Expected utility at the no-insurance point `E`. -/
theorem ins_EU_E (U : ℝ → ℝ) (I L θ : ℝ) :
    insEU U I L θ 0 0 = θ * U (I - L) + (1 - θ) * U I := by
  simp only [insEU, sub_zero, add_zero]

/-- The firm's profit is `I − θL` minus the consumer's mean consumption. -/
theorem ins_profit_mean (I L θ p s : ℝ) :
    insProfit θ p s = I - θ * L - (θ * (I - p - L + s) + (1 - θ) * (I - p)) := by
  simp only [insProfit]; ring

/-- The difference between two types' utilities of one contract. -/
theorem ins_EU_sub (U : ℝ → ℝ) (I L θ₁ θ₂ p s : ℝ) :
    insEU U I L θ₂ p s - insEU U I L θ₁ p s =
      (θ₂ - θ₁) * (U (I - p - L + s) - U (I - p)) := by
  simp only [insEU]; ring

/-- The higher risk values the no-insurance point `E` less (`L ≥ 0`). -/
theorem ins_EU_E_le (u : InsUtility) {I L θ₁ θ₂ : ℝ} (hL : 0 ≤ L) (h12 : θ₁ ≤ θ₂) :
    insEU u.U I L θ₂ 0 0 ≤ insEU u.U I L θ₁ 0 0 := by
  have h := ins_EU_sub u.U I L θ₁ θ₂ 0 0
  have hU : u.U (I - 0 - L + 0) ≤ u.U (I - 0) := u.mono.monotone (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hU)]

/-- The higher risk values the no-insurance point `E` strictly less (`L > 0`). -/
theorem ins_EU_E_lt (u : InsUtility) {I L θ₁ θ₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂) :
    insEU u.U I L θ₂ 0 0 < insEU u.U I L θ₁ 0 0 := by
  have h := ins_EU_sub u.U I L θ₁ θ₂ 0 0
  have hU : u.U (I - 0 - L + 0) < u.U (I - 0) := u.mono (by linarith)
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hU)]

/-- Utility is weakly decreasing in the premium. -/
theorem ins_EU_anti_p (u : InsUtility) {I L θ p p' s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : p ≤ p') : insEU u.U I L θ p' s ≤ insEU u.U I L θ p s := by
  have a := u.mono.monotone (show I - p' - L + s ≤ I - p - L + s by linarith)
  have b := u.mono.monotone (show I - p' ≤ I - p by linarith)
  simp only [insEU]
  nlinarith [mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1)]

/-- A menu is optimal for the monopolist (Tirole, p. 162): it is feasible (`InsFeasible`) and
no feasible menu earns a higher expected profit `insMenuProfit`. -/
def InsOptimal (U : ℝ → ℝ) (I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ) : Prop :=
  InsFeasible U I L θ₁ θ₂ p₁ s₁ p₂ s₂ ∧
    ∀ q₁ t₁ q₂ t₂, InsFeasible U I L θ₁ θ₂ q₁ t₁ q₂ t₂ →
      insMenuProfit lam θ₁ θ₂ q₁ t₁ q₂ t₂ ≤ insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂

/-- Over-insuring the low risks (`s₁ > L`) is strictly improvable: pooling both types at the
full-insurance contract on the low risk's indifference curve is feasible and strictly more
profitable (`0 ≤ lam < 1`). -/
theorem ins_improve_low_over (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 ≤ L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hs : L < s₁) (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂) :
    ∃ q, InsFeasible u.U I L θ₁ θ₂ q L q L ∧
      insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ < insMenuProfit lam θ₁ θ₂ q L q L := by
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  have hxy : I - p₁ < I - p₁ - L + s₁ := by linarith
  have hUxy := u.mono hxy
  have hmem : insEU u.U I L θ₁ p₁ s₁ ∈ Set.Icc (u.U (I - p₁)) (u.U (I - p₁ - L + s₁)) := by
    simp only [insEU, Set.mem_Icc]
    constructor <;> nlinarith
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hxy.le u.continuous.continuousOn hmem
  have hfull : ∀ θ, insEU u.U I L θ (I - c) L = u.U c := fun θ => by
    rw [ins_EU_full, sub_sub_cancel]
  refine ⟨I - c, ⟨?_, ?_, le_rfl, le_rfl⟩, ?_⟩
  · simp only [InsIR] at hIR1 ⊢; rw [hfull, hc]; exact hIR1
  · simp only [InsIR] at hIR1 ⊢; rw [hfull, hc]; exact (ins_EU_E_le u hL h12.le).trans hIR1
  · have hm1 : c ≤ θ₁ * (I - p₁ - L + s₁) + (1 - θ₁) * (I - p₁) := by
      apply u.mono.le_iff_le.1
      rw [hc]; exact ins_jensen u h0.le (by linarith) _ _
    have hd : insEU u.U I L θ₁ p₁ s₁ < insEU u.U I L θ₂ p₁ s₁ := by
      have := ins_EU_sub u.U I L θ₁ θ₂ p₁ s₁
      nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hUxy)]
    have hm2 : c < θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) := by
      apply u.mono.lt_iff_lt.1
      rw [hc]
      exact hd.trans_le (hIC2.trans (ins_jensen u (by linarith) h1.le _ _))
    simp only [insMenuProfit, insProfit]
    nlinarith [mul_nonneg hl0 (sub_nonneg.2 hm1), mul_pos (sub_pos.2 hl1) (sub_pos.2 hm2)]

/-- If `s₁ ≤ L` and the high risks are not fully insured at their minimal rent
`max(u(p₁, s₁, θ₂), u(0, 0, θ₂))`, replacing their contract by that full-insurance contract is
feasible and strictly more profitable (`lam < 1`). -/
theorem ins_improve_high (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 ≤ L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl1 : lam < 1) (hs₁ : s₁ ≤ L)
    (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂)
    (hne : s₂ ≠ L ∨
      max (insEU u.U I L θ₂ p₁ s₁) (insEU u.U I L θ₂ 0 0) < insEU u.U I L θ₂ p₂ s₂) :
    ∃ q, InsFeasible u.U I L θ₁ θ₂ p₁ s₁ q L ∧
      insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ < insMenuProfit lam θ₁ θ₂ p₁ s₁ q L := by
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  simp only [InsIR] at hIR1 hIR2
  set v := max (insEU u.U I L θ₂ p₁ s₁) (insEU u.U I L θ₂ 0 0) with hv
  have hv2 : v ≤ insEU u.U I L θ₂ p₂ s₂ := max_le hIC2 hIR2
  have hlo : u.U (I - L) ≤ v := by
    refine le_trans ?_ (le_max_right _ _)
    have := u.mono.monotone (show I - L ≤ I by linarith)
    rw [ins_EU_E]; nlinarith
  set hi := max (I - p₂ - L + s₂) (I - p₂)
  have hhi : insEU u.U I L θ₂ p₂ s₂ ≤ u.U hi := by
    have a := u.mono.monotone (le_max_left (I - p₂ - L + s₂) (I - p₂))
    have b := u.mono.monotone (le_max_right (I - p₂ - L + s₂) (I - p₂))
    simp only [insEU]; nlinarith
  have hlohi : I - L ≤ hi := u.mono.le_iff_le.1 ((hlo.trans hv2).trans hhi)
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hlohi u.continuous.continuousOn
    (Set.mem_Icc.2 ⟨hlo, hv2.trans hhi⟩)
  have hfull : ∀ θ, insEU u.U I L θ (I - c) L = u.U c := fun θ => by
    rw [ins_EU_full, sub_sub_cancel]
  have h21 : insEU u.U I L θ₂ p₁ s₁ ≤ insEU u.U I L θ₁ p₁ s₁ := by
    have := ins_EU_sub u.U I L θ₁ θ₂ p₁ s₁
    have hU := u.mono.monotone (show I - p₁ - L + s₁ ≤ I - p₁ by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h12.le) (sub_nonneg.2 hU)]
  refine ⟨I - c, ⟨hIR1, ?_, ?_, ?_⟩, ?_⟩
  · simp only [InsIR]; rw [hfull, hc]; exact le_max_right _ _
  · rw [hfull, hc]
    exact max_le h21 ((ins_EU_E_le u hL h12.le).trans hIR1)
  · rw [hfull, hc]; exact le_max_left _ _
  · have hm2 : c < θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) := by
      apply u.mono.lt_iff_lt.1
      rw [hc]
      rcases hne with h | h
      · exact hv2.trans_lt (ins_jensen_strict u (by linarith) h1 (by intro e; apply h; linarith))
      · exact h.trans_le (ins_jensen u (by linarith) h1.le _ _)
    simp only [insMenuProfit, insProfit]
    nlinarith [mul_pos (sub_pos.2 hl1) (sub_pos.2 hm2)]

/-- **Claim (Stiglitz's conclusion, no distortion at the top)** (Tirole, p. 161): "the
high-risk consumers get full insurance (`s₂ = L`)". With `L ≥ 0`, `0 < θ₁ < θ₂ < 1` and
`0 ≤ lam < 1`, every optimal menu has `s₂ = L` (neither under- nor over-insurance), `s₁ ≤ L`,
and the high risks get exactly the minimal utility compatible with (3.16) and their incentive
constraint: `u(p₂, s₂, θ₂) = max(u(p₁, s₁, θ₂), u(0, 0, θ₂))`. -/
theorem claim_3_5_3_i (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 ≤ L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) :
    s₁ ≤ L ∧ s₂ = L ∧
      insEU u.U I L θ₂ p₂ s₂ = max (insEU u.U I L θ₂ p₁ s₁) (insEU u.U I L θ₂ 0 0) := by
  obtain ⟨hF, hmax⟩ := hO
  have hs₁ : s₁ ≤ L := by
    by_contra h
    obtain ⟨q, hq, hlt⟩ := ins_improve_low_over u hL h0 h12 h1 hl0 hl1 (not_le.1 h) hF
    exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)
  have hs₂ : s₂ = L := by
    by_contra h
    obtain ⟨q, hq, hlt⟩ := ins_improve_high u hL h0 h12 h1 hl1 hs₁ hF (Or.inl h)
    exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)
  refine ⟨hs₁, hs₂, le_antisymm ?_ (max_le hF.2.2.2 hF.2.1)⟩
  by_contra h
  obtain ⟨q, hq, hlt⟩ := ins_improve_high u hL h0 h12 h1 hl1 hs₁ hF (Or.inr (not_le.1 h))
  exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)

/-- First-order lemma: if `g(0) ≥ 0` and `g'(0) > 0` then `g(t) > 0` for all small `t > 0`. -/
theorem ins_eventually_pos {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h0 : 0 ≤ g 0)
    (hd : 0 < g') : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g t := by
  filter_upwards [hg.tendsto_slope_zero_right.eventually_const_lt hd, self_mem_nhdsWithin]
    with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : (0 : ℝ) < t := htp
  have := mul_pos htp' ht
  rw [← mul_assoc, mul_inv_cancel₀ htp'.ne', one_mul] at this
  linarith

/-- The derivative of `t ↦ U(c + bt)` at `0` is `U'(c) b`. -/
theorem ins_hasDerivAt_affine (u : InsUtility) (c b : ℝ) :
    HasDerivAt (fun t => u.U (c + b * t)) (u.dU c * b) 0 := by
  have ha : HasDerivAt (fun t : ℝ => c + b * t) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add c
  have := (u.deriv (c + b * 0)).comp 0 ha
  simpa [Function.comp_def] using this

/-- The contract `(p − at, L + (b − a)t)` gives consumption `I − p + at` without and
`I − p + bt` after an accident. -/
theorem ins_EU_shift (U : ℝ → ℝ) (I L θ p a b t : ℝ) :
    insEU U I L θ (p - a * t) (L + (b - a) * t) =
      θ * U (I - p + b * t) + (1 - θ) * U (I - p + a * t) := by
  simp only [insEU]; ring_nf

/-- A first-order perturbation of a pooling full-insurance menu `(p, L), (p, L)`: move the
low risks to consumption `(c + u₁t, c + v₁t)` and the high risks to `(c + u₂t, c + u₂t)`
(`c = I − p`). If the low risk's utility rises at first order, both incentive constraints become
slack at first order and profit rises, the perturbed menu is feasible and strictly more
profitable for small `t > 0` (`L > 0`). -/
theorem ins_improve_pool_dir (u : InsUtility) {I L θ₁ θ₂ lam p : ℝ} (hL : 0 < L)
    (h12 : θ₁ < θ₂) (u₁ v₁ u₂ : ℝ) (hm1 : 0 < θ₁ * v₁ + (1 - θ₁) * u₁)
    (hic1 : u₂ < θ₁ * v₁ + (1 - θ₁) * u₁) (hic2 : θ₂ * v₁ + (1 - θ₂) * u₁ < u₂)
    (hprof : lam * (θ₁ * v₁ + (1 - θ₁) * u₁) + (1 - lam) * u₂ < 0)
    (hF : InsFeasible u.U I L θ₁ θ₂ p L p L) :
    ∃ t, InsFeasible u.U I L θ₁ θ₂ (p - u₁ * t) (L + (v₁ - u₁) * t) (p - u₂ * t) L ∧
      insMenuProfit lam θ₁ θ₂ p L p L <
        insMenuProfit lam θ₁ θ₂ (p - u₁ * t) (L + (v₁ - u₁) * t) (p - u₂ * t) L := by
  obtain ⟨hIR1, -, -, -⟩ := hF
  simp only [InsIR] at hIR1
  rw [ins_EU_full] at hIR1
  have hD : 0 < u.dU (I - p) := u.dU_pos _
  have hE := ins_EU_E_lt u (I := I) hL h12
  have hd1 := ((ins_hasDerivAt_affine u (I - p) v₁).const_mul θ₁).add
    ((ins_hasDerivAt_affine u (I - p) u₁).const_mul (1 - θ₁))
  have hd2 := ((ins_hasDerivAt_affine u (I - p) v₁).const_mul θ₂).add
    ((ins_hasDerivAt_affine u (I - p) u₁).const_mul (1 - θ₂))
  have hd3 := ins_hasDerivAt_affine u (I - p) u₂
  have e1 := ins_eventually_pos (hd1.sub_const (insEU u.U I L θ₁ 0 0))
    (by simp only [Pi.add_apply, mul_zero, add_zero]; linarith)
    (by nlinarith [mul_pos hD hm1])
  have e3 := ins_eventually_pos (hd1.sub hd3)
    (by simp only [Pi.add_apply, Pi.sub_apply, mul_zero, add_zero]; linarith)
    (by nlinarith [mul_pos hD (sub_pos.2 hic1)])
  have e4 := ins_eventually_pos (hd3.sub hd2)
    (by simp only [Pi.add_apply, Pi.sub_apply, mul_zero, add_zero]; linarith)
    (by nlinarith [mul_pos hD (sub_pos.2 hic2)])
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      insEU u.U I L θ₂ 0 0 < u.U (I - p + u₂ * t) := by
    have ht := (hd3.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [mul_zero, add_zero] at ht
    exact ht.eventually_const_lt (by linarith)
  obtain ⟨t, ⟨⟨h1t, h2t⟩, h3t, h4t⟩, htp⟩ :=
    (((e1.and e2).and (e3.and e4)).and self_mem_nhdsWithin).exists
  have htp' : (0 : ℝ) < t := htp
  simp only [Pi.add_apply, Pi.sub_apply] at h1t h3t h4t
  have hfull2 : ∀ θ, insEU u.U I L θ (p - u₂ * t) L = u.U (I - p + u₂ * t) := fun θ => by
    rw [ins_EU_full]; ring_nf
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [InsIR]; rw [ins_EU_shift]; linarith
  · simp only [InsIR]; rw [hfull2]; linarith
  · rw [ins_EU_shift, hfull2]; linarith
  · rw [ins_EU_shift, hfull2]; linarith
  · simp only [insMenuProfit, insProfit]
    nlinarith [mul_pos htp' (neg_pos.2 hprof)]

/-- A pooling full-insurance menu `(p, L), (p, L)` is never optimal (`L > 0`, `0 < θ₁ < θ₂ < 1`,
`0 ≤ lam < 1`): an explicit first-order perturbation improves it. -/
theorem ins_improve_pool (u : InsUtility) {I L θ₁ θ₂ lam p : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hF : InsFeasible u.U I L θ₁ θ₂ p L p L) :
    ∃ q₁ t₁ q₂, InsFeasible u.U I L θ₁ θ₂ q₁ t₁ q₂ L ∧
      insMenuProfit lam θ₁ θ₂ p L p L < insMenuProfit lam θ₁ θ₂ q₁ t₁ q₂ L := by
  have hδ : 0 < θ₂ - θ₁ := sub_pos.2 h12
  have hη : 0 < (1 - lam) * (θ₂ - θ₁) / 4 := by
    have := mul_pos (sub_pos.2 hl1) hδ; positivity
  have hηle : (1 - lam) * (θ₂ - θ₁) / 4 ≤ (θ₂ - θ₁) / 4 := by
    have := mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 by linarith) hδ.le
    linarith
  have hm1 : θ₁ * (-(1 - θ₁)) + (1 - θ₁) * (θ₁ + (1 - lam) * (θ₂ - θ₁) / 4) =
      (1 - θ₁) * ((1 - lam) * (θ₂ - θ₁) / 4) := by ring
  have hm2 : θ₂ * (-(1 - θ₁)) + (1 - θ₂) * (θ₁ + (1 - lam) * (θ₂ - θ₁) / 4) =
      -(θ₂ - θ₁) + (1 - θ₂) * ((1 - lam) * (θ₂ - θ₁) / 4) := by ring
  have hpos : 0 < (1 - θ₁) * ((1 - lam) * (θ₂ - θ₁) / 4) :=
    mul_pos (by linarith) hη
  have hle1 : (1 - θ₂) * ((1 - lam) * (θ₂ - θ₁) / 4) ≤ (θ₂ - θ₁) / 4 := by
    have := mul_le_mul_of_nonneg_right (show 1 - θ₂ ≤ 1 by linarith) hη.le
    linarith
  have hle2 : lam * ((1 - θ₁) * ((1 - lam) * (θ₂ - θ₁) / 4)) ≤
      (1 - lam) * (θ₂ - θ₁) / 4 := by
    have a := mul_le_mul_of_nonneg_right (show 1 - θ₁ ≤ 1 by linarith) hη.le
    have b := mul_le_mul_of_nonneg_left a hl0
    have c := mul_le_mul_of_nonneg_right (show lam ≤ 1 by linarith) hη.le
    nlinarith
  obtain ⟨t, hFt, hlt⟩ := ins_improve_pool_dir u hL h12 (lam := lam)
    (θ₁ + (1 - lam) * (θ₂ - θ₁) / 4) (-(1 - θ₁)) (-((θ₂ - θ₁) / 2))
    (by rw [hm1]; exact hpos) (by rw [hm1]; linarith) (by rw [hm2]; linarith)
    (by rw [hm1]; nlinarith) hF
  exact ⟨_, _, _, hFt, hlt⟩

/-- **Claim (Stiglitz's conclusion, distortion at the bottom)** (Tirole, p. 161): "the
low-risk consumers get suboptimal insurance (`s₁ < L`)". With `L > 0`, `0 < θ₁ < θ₂ < 1` and
`0 ≤ lam < 1`, every optimal menu has `s₁ < L` (and `s₂ = L`, `claim_3_5_3_i`). -/
theorem claim_3_5_3_j (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) : s₁ < L := by
  obtain ⟨hs₁, hs₂, -⟩ := claim_3_5_3_i u hL.le h0 h12 h1 hl0 hl1 hO
  rcases hs₁.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨hF, hmax⟩ := hO
  rw [h, hs₂] at hF hmax
  have hp : p₁ = p₂ := by
    have a := hF.2.2.1
    have b := hF.2.2.2
    rw [ins_EU_full, ins_EU_full] at a b
    have := u.mono.le_iff_le.1 a
    have := u.mono.le_iff_le.1 b
    linarith
  rw [hp] at hF hmax
  obtain ⟨q₁, t₁, q₂, hq, hlt⟩ := ins_improve_pool u hL h0 h12 h1 hl0 hl1 hF
  exact absurd (hmax _ _ _ _ hq) (not_le.2 hlt)

/-- **Claim (Figure 3.8c-d, zero surplus for low risks)** (Tirole, p. 162): the low-risk
consumers "do not derive a net surplus from the possibility of insurance". With `L > 0`,
`0 < θ₁ < θ₂ < 1` and `0 < lam < 1`, every optimal menu makes (3.16) bind for type `θ₁`. -/
theorem claim_3_5_3_k (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) :
    insEU u.U I L θ₁ p₁ s₁ = insEU u.U I L θ₁ 0 0 := by
  obtain ⟨-, hs₂, hv⟩ := claim_3_5_3_i u hL.le h0 h12 h1 hl0.le hl1 hO
  have hs₁ := claim_3_5_3_j u hL h0 h12 h1 hl0.le hl1 hO
  obtain ⟨hF, hmax⟩ := hO
  obtain ⟨hIR1, hIR2, hIC1, hIC2⟩ := hF
  simp only [InsIR] at hIR1
  by_contra hne
  have hslack : insEU u.U I L θ₁ 0 0 < insEU u.U I L θ₁ p₁ s₁ :=
    lt_of_le_of_ne hIR1 (fun h => hne h.symm)
  have h21 : insEU u.U I L θ₂ p₁ s₁ < insEU u.U I L θ₁ p₁ s₁ := by
    have := ins_EU_sub u.U I L θ₁ θ₂ p₁ s₁
    have hU := u.mono (show I - p₁ - L + s₁ < I - p₁ by linarith)
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hU)]
  have hIC1s : insEU u.U I L θ₁ p₂ s₂ < insEU u.U I L θ₁ p₁ s₁ := by
    have e : insEU u.U I L θ₁ p₂ s₂ = insEU u.U I L θ₂ p₂ s₂ := by
      rw [hs₂, ins_EU_full, ins_EU_full]
    rw [e, hv]
    exact max_lt h21 ((ins_EU_E_le u hL.le h12.le).trans_lt hslack)
  have hcont : Continuous (fun t => insEU u.U I L θ₁ (p₁ + t) s₁) := by
    have hU := u.continuous
    simp only [insEU]
    fun_prop
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  obtain ⟨t, ⟨h1t, h2t⟩, htp⟩ :=
    (((ht.eventually_const_lt hslack).and (ht.eventually_const_lt hIC1s)).and
      self_mem_nhdsWithin).exists
  have htp' : (0 : ℝ) < t := htp
  have hnew : InsFeasible u.U I L θ₁ θ₂ (p₁ + t) s₁ p₂ s₂ :=
    ⟨h1t.le, hIR2, h2t.le,
      (ins_EU_anti_p u (h0.trans h12).le h1.le (by linarith)).trans hIC2⟩
  have := hmax _ _ _ _ hnew
  simp only [insMenuProfit, insProfit] at this
  nlinarith [mul_pos hl0 htp']

/-! ### Figure 3.8c-d (p. 162): exclusion or service of the low risks -/

/-- The low-risk profit bound: if a contract satisfies (3.16) for type `θ`, then
`U'(I − L)(p − θs) ≤ (1 − θ)(U'(I − L) − U'(I)) p` (tangent lines of `U` at `I − L` and `I`). In
particular a contract with `p ≤ 0` earns at most zero. -/
theorem ins_low_profit_bound (u : InsUtility) {I L θ p s : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hIR : InsIR u.U I L θ p s) :
    u.dU (I - L) * insProfit θ p s ≤ (1 - θ) * (u.dU (I - L) - u.dU I) * p := by
  simp only [InsIR, insEU, sub_zero, add_zero] at hIR
  have tA := ins_tangent u (I - L) (I - p - L + s)
  have tB := ins_tangent u I (I - p)
  rw [show I - p - L + s - (I - L) = s - p by ring] at tA
  rw [show I - p - I = -p by ring] at tB
  simp only [insProfit]
  nlinarith [mul_le_mul_of_nonneg_left tA h0, mul_le_mul_of_nonneg_left tB (sub_nonneg.2 h1)]

/-- The key estimate behind Figure 3.8c. Let `p₂*` be the high risk's full-information premium
and suppose `lam (1 − θ₁)(U'(I − L) − U'(I)) < (1 − lam)(θ₂ − θ₁)U'(I)`. Then every feasible menu
earns at most `(1 − lam)(p₂* − θ₂L)`, the profit of excluding the low risks, and a menu earning
that much gives the low risks the null contract `(0, 0)`. -/
theorem ins_exclusion_bound (u : InsUtility) {I L θ₁ θ₂ lam p₂s p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam)
    (hthr : lam * (1 - θ₁) * (u.dU (I - L) - u.dU I) < (1 - lam) * (θ₂ - θ₁) * u.dU I)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0)
    (hF : InsFeasible u.U I L θ₁ θ₂ p₁ s₁ p₂ s₂) :
    insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ ≤ (1 - lam) * (p₂s - θ₂ * L) ∧
      ((1 - lam) * (p₂s - θ₂ * L) ≤ insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ →
        p₁ = 0 ∧ s₁ = 0) := by
  obtain ⟨hIR1, hIR2, -, hIC2⟩ := hF
  have hθ1 : 0 < 1 - θ₁ := by linarith
  have hb := u.dU_pos I
  have hab : u.dU I < u.dU (I - L) := ins_dU_strictAnti u (by linarith)
  have ha : 0 < u.dU (I - L) := hb.trans hab
  have hK : 0 < (1 - θ₁) * (u.dU (I - L) - u.dU I) := mul_pos hθ1 (sub_pos.2 hab)
  have hl1 : lam < 1 := by
    by_contra h
    push Not at h
    have := mul_pos (sub_pos.2 h12) hb
    nlinarith [mul_pos hl0 hK]
  have hbound := ins_low_profit_bound u h0.le (by linarith) hIR1
  have hc : u.U (I - p₂s) = insEU u.U I L θ₂ 0 0 := by rw [← hp₂, ins_EU_full]
  have hcl : I - L ≤ I - p₂s := by
    apply u.mono.le_iff_le.1
    have := u.mono.monotone (show I - L ≤ I by linarith)
    rw [hc, ins_EU_E]; nlinarith
  have hdc : u.dU (I - p₂s) ≤ u.dU (I - L) := (ins_dU_strictAnti u).antitone hcl
  have hdcpos := u.dU_pos (I - p₂s)
  have hJ : insEU u.U I L θ₂ p₂ s₂ ≤
      u.U (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂)) := ins_jensen u (by linarith) h1.le _ _
  have htan := ins_tangent u (I - p₂s) (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂))
  have hm2c : I - p₂s ≤ θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) :=
    u.mono.le_iff_le.1 (by rw [hc]; exact hIR2.trans hJ)
  have hprof : insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ - (1 - lam) * (p₂s - θ₂ * L) =
      lam * insProfit θ₁ p₁ s₁ +
        (1 - lam) * ((I - p₂s) - (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂))) := by
    simp only [insMenuProfit, insProfit]; ring
  rcases lt_or_ge 0 p₁ with hp | hp
  · -- the low risks buy positive premium: strictly worse than exclusion
    have tB := ins_tangent u I (I - p₁)
    rw [show I - p₁ - I = -p₁ by ring] at tB
    have hIR1' := hIR1
    simp only [InsIR, insEU, sub_zero, add_zero] at hIR1'
    have hBneg : u.U (I - p₁) - u.U I ≤ -(u.dU I * p₁) := by linarith
    have hbp : 0 < u.dU I * p₁ := mul_pos hb hp
    have hA : u.U (I - L) ≤ u.U (I - p₁ - L + s₁) := by
      by_contra h
      push Not at h
      nlinarith [mul_pos h0 (sub_pos.2 h), mul_pos hθ1 (show 0 < u.U I - u.U (I - p₁) by linarith)]
    have hΔ : (θ₂ - θ₁) * (u.dU I * p₁) ≤
        insEU u.U I L θ₂ p₁ s₁ - insEU u.U I L θ₂ 0 0 := by
      rw [ins_EU_E]
      simp only [insEU]
      nlinarith [mul_nonneg (sub_nonneg.2 h12.le) (sub_nonneg.2 hA),
        mul_le_mul_of_nonneg_left hBneg (sub_nonneg.2 h12.le)]
    have hstep : (θ₂ - θ₁) * (u.dU I * p₁) ≤ u.dU (I - p₂s) *
        (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂) - (I - p₂s)) := by
      linarith
    have hlhs : 0 < (θ₂ - θ₁) * (u.dU I * p₁) := mul_pos (sub_pos.2 h12) hbp
    have hgap := pos_of_mul_pos_right (hlhs.trans_le hstep) hdcpos.le
    have ha2 := mul_le_mul_of_nonneg_right hdc hgap.le
    have X1 := mul_le_mul_of_nonneg_left hbound hl0.le
    have X2 := mul_le_mul_of_nonneg_left (hstep.trans ha2) (sub_nonneg.2 hl1.le)
    have X3 := mul_lt_mul_of_pos_right hthr hp
    have key : u.dU (I - L) *
        (insMenuProfit lam θ₁ θ₂ p₁ s₁ p₂ s₂ - (1 - lam) * (p₂s - θ₂ * L)) < 0 := by
      rw [hprof]; linarith
    have hneg := neg_of_mul_neg_right key ha.le
    exact ⟨by linarith, fun h => absurd h (by linarith)⟩
  · -- the low risks pay `p₁ ≤ 0`: they earn the firm at most zero
    have hπ1 : insProfit θ₁ p₁ s₁ ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos ha h, mul_nonpos_of_nonneg_of_nonpos hK.le hp]
    have Y1 := mul_nonpos_of_nonneg_of_nonpos hl0.le hπ1
    have Y2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hl1.le) (sub_nonpos.2 hm2c)
    refine ⟨by linarith, fun h => ?_⟩
    have hπ0 : insProfit θ₁ p₁ s₁ = 0 := by
      refine le_antisymm hπ1 ?_
      by_contra h'
      push Not at h'
      nlinarith [mul_neg_of_pos_of_neg hl0 h']
    rw [hπ0, mul_zero] at hbound
    have hp0 : p₁ = 0 := by
      refine le_antisymm hp ?_
      by_contra h'
      push Not at h'
      nlinarith [mul_pos hK (neg_pos.2 h')]
    refine ⟨hp0, ?_⟩
    simp only [insProfit, hp0, zero_sub, neg_eq_zero, mul_eq_zero] at hπ0
    exact hπ0.resolve_left h0.ne'

/-- **Figure 3.8c** (Tirole, p. 162): "`lam` small. Low-risk consumers do not buy insurance";
the high risks get full insurance at zero net surplus (point `c₂ = A₂`). Precisely: let `L > 0`,
`0 < θ₁ < θ₂ < 1`, `0 < lam` and
`lam (1 − θ₁)(U'(I − L) − U'(I)) < (1 − lam)(θ₂ − θ₁)U'(I)`, and let `p₂*` be the high risk's
full-information premium. Then excluding the low risks (null contract `(0, 0)`) and selling
`(p₂*, L)` to the high risks is optimal, and every optimal menu gives the low risks `(0, 0)`. -/
theorem figure_3_8_c (u : InsUtility) {I L θ₁ θ₂ lam p₂s : ℝ} (hL : 0 < L) (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam)
    (hthr : lam * (1 - θ₁) * (u.dU (I - L) - u.dU I) < (1 - lam) * (θ₂ - θ₁) * u.dU I)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0) :
    InsOptimal u.U I L θ₁ θ₂ lam 0 0 p₂s L ∧
      ∀ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ → p₁ = 0 ∧ s₁ = 0 := by
  have hFE : InsFeasible u.U I L θ₁ θ₂ 0 0 p₂s L := by
    refine ⟨le_rfl, hp₂.ge, ?_, hp₂.ge⟩
    rw [ins_EU_full, ← ins_EU_full u.U I L θ₂ p₂s, hp₂]
    exact ins_EU_E_le u hL.le h12.le
  have hE : insMenuProfit lam θ₁ θ₂ 0 0 p₂s L = (1 - lam) * (p₂s - θ₂ * L) := by
    simp only [insMenuProfit, insProfit]; ring
  refine ⟨⟨hFE, fun q₁ t₁ q₂ t₂ hq => ?_⟩, fun p₁ s₁ p₂ s₂ hO => ?_⟩
  · rw [hE]; exact (ins_exclusion_bound u hL h0 h12 h1 hl0 hthr hp₂ hq).1
  · refine (ins_exclusion_bound u hL h0 h12 h1 hl0 hthr hp₂ hO.1).2 ?_
    rw [← hE]; exact hO.2 _ _ _ _ hFE

/-- **Figure 3.8c, threshold** (Tirole, p. 162): the condition of `figure_3_8_c` holds for every
`lam` below the explicit threshold
`(θ₂ − θ₁)U'(I) / ((1 − θ₁)(U'(I − L) − U'(I)) + (θ₂ − θ₁)U'(I)) > 0`. -/
theorem figure_3_8_c_threshold (u : InsUtility) {I L θ₁ θ₂ : ℝ} (hL : 0 < L) (h12 : θ₁ < θ₂)
    (h1 : θ₂ < 1) : ∃ lbar, 0 < lbar ∧ ∀ lam, lam < lbar →
      lam * (1 - θ₁) * (u.dU (I - L) - u.dU I) < (1 - lam) * (θ₂ - θ₁) * u.dU I := by
  have hK1 : 0 < (1 - θ₁) * (u.dU (I - L) - u.dU I) :=
    mul_pos (by linarith) (sub_pos.2 (ins_dU_strictAnti u (by linarith)))
  have hK2 : 0 < (θ₂ - θ₁) * u.dU I := mul_pos (sub_pos.2 h12) (u.dU_pos I)
  refine ⟨(θ₂ - θ₁) * u.dU I / ((1 - θ₁) * (u.dU (I - L) - u.dU I) + (θ₂ - θ₁) * u.dU I),
    div_pos hK2 (add_pos hK1 hK2), fun lam hlam => ?_⟩
  rw [lt_div_iff₀ (add_pos hK1 hK2)] at hlam
  nlinarith

/-- In every optimal menu (`L > 0`, `0 < θ₁ < θ₂ < 1`, `0 < lam < 1`) the low risks either get
the null contract `(0, 0)` or buy positive insurance `s₁ > 0`. -/
theorem ins_optimal_dichotomy (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) : (p₁ = 0 ∧ s₁ = 0) ∨ 0 < s₁ := by
  rcases lt_or_ge 0 s₁ with h | h
  · exact Or.inr h
  left
  obtain ⟨hF, hmax⟩ := hO
  obtain ⟨r, hr, hR, -⟩ := claim_3_5_3_a u (I := I) hL.le (h0.trans h12) h1
  have hFE : InsFeasible u.U I L θ₁ θ₂ 0 0 r L := by
    refine ⟨le_rfl, hr.ge, ?_, hr.ge⟩
    rw [ins_EU_full, ← ins_EU_full u.U I L θ₂ r, hr]
    exact ins_EU_E_le u hL.le h12.le
  have hle := hmax _ _ _ _ hFE
  have hπ1 := claim_3_5_3_h u h0.le (by linarith) hL.le h hF.1
  have hπ2 := hR p₂ s₂ hF.2.1
  simp only [insMenuProfit] at hle
  have hπ1' : 0 ≤ insProfit θ₁ p₁ s₁ := by
    by_contra h'
    push Not at h'
    have := mul_le_mul_of_nonneg_left hπ2 (sub_nonneg.2 hl1.le)
    simp only [insProfit] at hle this h' ⊢
    nlinarith [mul_neg_of_pos_of_neg hl0 h']
  have hπ0 : insProfit θ₁ p₁ s₁ = 0 := le_antisymm hπ1 hπ1'
  have hbound := ins_low_profit_bound u h0.le (by linarith) hF.1
  rw [hπ0, mul_zero] at hbound
  have hK : 0 < (1 - θ₁) * (u.dU (I - L) - u.dU I) :=
    mul_pos (by linarith) (sub_pos.2 (ins_dU_strictAnti u (by linarith)))
  have hp : 0 ≤ p₁ := by
    by_contra h'
    push Not at h'
    nlinarith [mul_pos hK (neg_pos.2 h')]
  simp only [insProfit] at hπ0
  have hp0 : p₁ = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos h0.le h]
  refine ⟨hp0, ?_⟩
  rw [hp0, zero_sub, neg_eq_zero, mul_eq_zero] at hπ0
  exact hπ0.resolve_left h0.ne'

/-- Boundedness: the contracts satisfying a participation constraint `u(p, s, θ) ≥ v₀` and a
profit floor `p − θs ≥ K` form a bounded set (`0 < θ < 1`; strict concavity of `U`). -/
theorem ins_bounded (u : InsUtility) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (I L v₀ K : ℝ) :
    ∃ B, ∀ p s, v₀ ≤ insEU u.U I L θ p s → K ≤ insProfit θ p s → |p| ≤ B ∧ |s| ≤ B := by
  have hd : u.dU 1 < u.dU 0 := ins_dU_strictAnti u zero_lt_one
  have hd1 := u.dU_pos 1
  have hθ' : 0 < 1 - θ := by linarith
  have hy : 0 < θ * (u.dU 0 - u.dU 1) := mul_pos h0 (sub_pos.2 hd)
  have hx : 0 < (1 - θ) * (u.dU 0 - u.dU 1) := mul_pos hθ' (sub_pos.2 hd)
  obtain ⟨ylo, hylo⟩ : ∃ ylo, ylo * (θ * (u.dU 0 - u.dU 1)) =
      v₀ - θ * u.U 0 - (1 - θ) * (u.U 1 - u.dU 1) - u.dU 1 * (I - θ * L - K) :=
    ⟨_, div_mul_cancel₀ _ hy.ne'⟩
  obtain ⟨xlo, hxlo⟩ : ∃ xlo, xlo * ((1 - θ) * (u.dU 0 - u.dU 1)) =
      v₀ - (1 - θ) * u.U 0 - θ * (u.U 1 - u.dU 1) - u.dU 1 * (I - θ * L - K) :=
    ⟨_, div_mul_cancel₀ _ hx.ne'⟩
  obtain ⟨xhi, hxhi⟩ : ∃ xhi, xhi * (1 - θ) = (I - θ * L - K) - θ * ylo :=
    ⟨_, div_mul_cancel₀ _ hθ'.ne'⟩
  obtain ⟨yhi, hyhi⟩ : ∃ yhi, yhi * θ = (I - θ * L - K) - (1 - θ) * xlo :=
    ⟨_, div_mul_cancel₀ _ h0.ne'⟩
  refine ⟨|I - xhi| + |I - xlo| + |ylo - xhi + L| + |yhi - xlo + L|, fun p s hv hK => ?_⟩
  rw [ins_profit_mean I L] at hK
  have hm : θ * (I - p - L + s) + (1 - θ) * (I - p) ≤ I - θ * L - K := by linarith
  have t0y := ins_tangent u 0 (I - p - L + s)
  have t1x := ins_tangent u 1 (I - p)
  have t0x := ins_tangent u 0 (I - p)
  have t1y := ins_tangent u 1 (I - p - L + s)
  simp only [insEU] at hv
  have hyl : ylo ≤ I - p - L + s := by
    refine le_of_mul_le_mul_right ?_ hy
    rw [hylo]
    nlinarith [mul_le_mul_of_nonneg_left t0y h0.le, mul_le_mul_of_nonneg_left t1x hθ'.le,
      mul_le_mul_of_nonneg_left hm hd1.le]
  have hxl : xlo ≤ I - p := by
    refine le_of_mul_le_mul_right ?_ hx
    rw [hxlo]
    nlinarith [mul_le_mul_of_nonneg_left t0x hθ'.le, mul_le_mul_of_nonneg_left t1y h0.le,
      mul_le_mul_of_nonneg_left hm hd1.le]
  have hxh : I - p ≤ xhi := by
    refine le_of_mul_le_mul_right ?_ hθ'
    rw [hxhi]
    nlinarith [mul_le_mul_of_nonneg_left hyl h0.le]
  have hyh : I - p - L + s ≤ yhi := by
    refine le_of_mul_le_mul_right ?_ h0
    rw [hyhi]
    nlinarith [mul_le_mul_of_nonneg_left hxl hθ'.le]
  have a1 := neg_abs_le (I - xhi)
  have a2 := le_abs_self (I - xlo)
  have a3 := neg_abs_le (ylo - xhi + L)
  have a4 := le_abs_self (yhi - xlo + L)
  have b1 := abs_nonneg (I - xhi)
  have b2 := abs_nonneg (I - xlo)
  have b3 := abs_nonneg (ylo - xhi + L)
  have b4 := abs_nonneg (yhi - xlo + L)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Existence of an optimal menu** (Tirole, p. 162; Stiglitz 1977). For every utility
`InsUtility`, `L ≥ 0`, `0 < θ₁ < θ₂ < 1` and `0 < lam < 1` the monopoly insurer's problem has a
solution: the feasible menus earning nonnegative profit form a compact set (`ins_bounded`) and
profit is continuous. So the "every optimal menu" results above are not vacuous. -/
theorem ins_optimal_exists (u : InsUtility) {I L θ₁ θ₂ lam : ℝ} (hL : 0 ≤ L) (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ := by
  obtain ⟨r₁, -, hR₁, -⟩ := claim_3_5_3_a u (I := I) hL h0 (h12.trans h1)
  obtain ⟨r₂, -, hR₂, -⟩ := claim_3_5_3_a u (I := I) hL (h0.trans h12) h1
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ * lam = -((1 - lam) * insProfit θ₂ r₂ L) :=
    ⟨_, div_mul_cancel₀ _ hl0.ne'⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ * (1 - lam) = -(lam * insProfit θ₁ r₁ L) :=
    ⟨_, div_mul_cancel₀ _ (sub_pos.2 hl1).ne'⟩
  obtain ⟨B₁, hB₁⟩ := ins_bounded u h0 (h12.trans h1) I L (insEU u.U I L θ₁ 0 0) K₁
  obtain ⟨B₂, hB₂⟩ := ins_bounded u (h0.trans h12) h1 I L (insEU u.U I L θ₂ 0 0) K₂
  set S : Set (ℝ × ℝ × ℝ × ℝ) := {v | InsFeasible u.U I L θ₁ θ₂ v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
    0 ≤ insMenuProfit lam θ₁ θ₂ v.1 v.2.1 v.2.2.1 v.2.2.2} with hS
  have hU := u.continuous
  have hcE : ∀ θ, Continuous (fun v : ℝ × ℝ × ℝ × ℝ => insEU u.U I L θ v.1 v.2.1) :=
    fun θ => by simp only [insEU]; fun_prop
  have hcE2 : ∀ θ, Continuous (fun v : ℝ × ℝ × ℝ × ℝ => insEU u.U I L θ v.2.2.1 v.2.2.2) :=
    fun θ => by simp only [insEU]; fun_prop
  have hcP : Continuous
      (fun v : ℝ × ℝ × ℝ × ℝ => insMenuProfit lam θ₁ θ₂ v.1 v.2.1 v.2.2.1 v.2.2.2) := by
    simp only [insMenuProfit, insProfit]; fun_prop
  have hclosed : IsClosed S :=
    ((isClosed_le continuous_const (hcE θ₁)).inter ((isClosed_le continuous_const (hcE2 θ₂)).inter
      ((isClosed_le (hcE2 θ₁) (hcE θ₁)).inter (isClosed_le (hcE θ₂) (hcE2 θ₂))))).inter
      (isClosed_le continuous_const hcP)
  have hsub : S ⊆ Set.Icc (-B₁, -B₁, -B₂, -B₂) (B₁, B₁, B₂, B₂) := by
    rintro ⟨p₁, s₁, p₂, s₂⟩ ⟨hF, hP⟩
    have hπ1 := hR₁ p₁ s₁ hF.1
    have hπ2 := hR₂ p₂ s₂ hF.2.1
    simp only [insMenuProfit] at hP
    have k1 : K₁ ≤ insProfit θ₁ p₁ s₁ := by
      refine le_of_mul_le_mul_right ?_ hl0
      rw [hK₁]
      nlinarith [mul_le_mul_of_nonneg_left hπ2 (sub_nonneg.2 hl1.le)]
    have k2 : K₂ ≤ insProfit θ₂ p₂ s₂ := by
      refine le_of_mul_le_mul_right ?_ (sub_pos.2 hl1)
      rw [hK₂]
      nlinarith [mul_le_mul_of_nonneg_left hπ1 hl0.le]
    obtain ⟨c1, c2⟩ := hB₁ p₁ s₁ hF.1 k1
    obtain ⟨c3, c4⟩ := hB₂ p₂ s₂ hF.2.1 k2
    rw [abs_le] at c1 c2 c3 c4
    simp only [Set.mem_Icc, Prod.mk_le_mk]
    exact ⟨⟨c1.1, c2.1, c3.1, c4.1⟩, c1.2, c2.2, c3.2, c4.2⟩
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ S :=
    ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by simp only [insMenuProfit, insProfit]; ring_nf; rfl⟩
  obtain ⟨v, hvS, hvmax⟩ := hcomp.exists_isMaxOn ⟨_, hne⟩ hcP.continuousOn
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hvS.1, fun q₁ t₁ q₂ t₂ hq => ?_⟩
  by_cases hq0 : 0 ≤ insMenuProfit lam θ₁ θ₂ q₁ t₁ q₂ t₂
  · exact isMaxOn_iff.1 hvmax (q₁, t₁, q₂, t₂) ⟨hq, hq0⟩
  · exact (not_le.1 hq0).le.trans hvS.2

/-- **Figure 3.8d** (Tirole, p. 162): "`lam` large. Low-risk consumers buy a suboptimal amount
of insurance": they buy positive insurance `0 < s₁ < L` at zero net surplus, and the high risks
are fully insured. Precisely: with `L > 0`, `0 < θ₁ < θ₂ < 1`, `0 < lam < 1`, the
full-information premiums `p₁*`, `p₂*` and `(1 − lam)(p₂* − p₁*) < lam(p₁* − θ₁L)` (pooling both
types at the low risk's full-information contract beats exclusion), an optimal menu exists and
every optimal menu has `0 < s₁ < L`, `s₂ = L` and (3.16) binding for the low risks. -/
theorem figure_3_8_d (u : InsUtility) {I L θ₁ θ₂ lam p₁s p₂s : ℝ} (hL : 0 < L) (h0 : 0 < θ₁)
    (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hp₁ : insEU u.U I L θ₁ p₁s L = insEU u.U I L θ₁ 0 0)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0)
    (hthr : (1 - lam) * (p₂s - p₁s) < lam * (p₁s - θ₁ * L)) :
    (∃ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) ∧
      ∀ p₁ s₁ p₂ s₂, InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ →
        0 < s₁ ∧ s₁ < L ∧ s₂ = L ∧ insEU u.U I L θ₁ p₁ s₁ = insEU u.U I L θ₁ 0 0 := by
  refine ⟨ins_optimal_exists u hL.le h0 h12 h1 hl0 hl1, fun p₁ s₁ p₂ s₂ hO => ?_⟩
  refine ⟨?_, claim_3_5_3_j u hL h0 h12 h1 hl0.le hl1 hO,
    (claim_3_5_3_i u hL.le h0 h12 h1 hl0.le hl1 hO).2.1,
    claim_3_5_3_k u hL h0 h12 h1 hl0 hl1 hO⟩
  by_contra h
  push Not at h
  obtain ⟨hF, hmax⟩ := hO
  have hpool : InsFeasible u.U I L θ₁ θ₂ p₁s L p₁s L := by
    refine ⟨hp₁.ge, ?_, le_rfl, le_rfl⟩
    simp only [InsIR]
    rw [ins_EU_full, ← ins_EU_full u.U I L θ₁ p₁s, hp₁]
    exact ins_EU_E_le u hL.le h12.le
  have hle := hmax _ _ _ _ hpool
  have hπ1 := claim_3_5_3_h u h0.le (by linarith) hL.le h hF.1
  have hπ2 : insProfit θ₂ p₂ s₂ ≤ p₂s - θ₂ * L := by
    have hJ : insEU u.U I L θ₂ p₂ s₂ ≤
        u.U (θ₂ * (I - p₂ - L + s₂) + (1 - θ₂) * (I - p₂)) := ins_jensen u (by linarith) h1.le _ _
    have hc : u.U (I - p₂s) = insEU u.U I L θ₂ 0 0 := by rw [← hp₂, ins_EU_full]
    have := u.mono.le_iff_le.1 (hc.trans_le (hF.2.1.trans hJ))
    rw [ins_profit_mean I L]; linarith
  simp only [insMenuProfit] at hle
  have Z1 := mul_le_mul_of_nonneg_left hπ1 hl0.le
  have Z2 := mul_le_mul_of_nonneg_left hπ2 (sub_nonneg.2 hl1.le)
  simp only [insProfit] at hle Z1 Z2
  nlinarith

/-- **Figure 3.8d, threshold** (Tirole, p. 162): with `L > 0` the low risk's full-information
profit `p₁* − θ₁L` is positive, so the condition of `figure_3_8_d` holds for every `lam` above
the explicit threshold `(p₂* − p₁*)/((p₁* − θ₁L) + (p₂* − p₁*)) < 1`. -/
theorem figure_3_8_d_threshold (u : InsUtility) {I L θ₁ θ₂ p₁s p₂s : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1)
    (hp₁ : insEU u.U I L θ₁ p₁s L = insEU u.U I L θ₁ 0 0)
    (hp₂ : insEU u.U I L θ₂ p₂s L = insEU u.U I L θ₂ 0 0) :
    θ₁ * L < p₁s ∧ ∃ lund, lund < 1 ∧ ∀ lam, lund < lam →
      (1 - lam) * (p₂s - p₁s) < lam * (p₁s - θ₁ * L) := by
  have hR : θ₁ * L < p₁s := by
    have hJ := ins_jensen_strict u h0 (h12.trans h1) (y := I - L) (x := I) (by linarith)
    have hc : u.U (I - p₁s) = insEU u.U I L θ₁ 0 0 := by rw [← hp₁, ins_EU_full]
    rw [ins_EU_E] at hc
    rw [← hc] at hJ
    have := u.mono.lt_iff_lt.1 hJ
    nlinarith
  have hD : p₁s < p₂s := footnote_3_69 u hL h12 hp₁ hp₂
  refine ⟨hR, (p₂s - p₁s) / ((p₁s - θ₁ * L) + (p₂s - p₁s)), ?_, fun lam hlam => ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)] at hlam; nlinarith

/-- **Footnote 68** (Tirole, p. 161): "the type who is most eager to buy the services benefits
from the asymmetry of information if and only if the other type is served by the monopolist".
At every optimal menu (`L > 0`, `0 < θ₁ < θ₂ < 1`, `0 < lam < 1`) the high risks get strictly
more than their no-insurance utility iff the low risks do not get the null contract `(0, 0)`. -/
theorem footnote_3_68 (u : InsUtility) {I L θ₁ θ₂ lam p₁ s₁ p₂ s₂ : ℝ} (hL : 0 < L)
    (h0 : 0 < θ₁) (h12 : θ₁ < θ₂) (h1 : θ₂ < 1) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hO : InsOptimal u.U I L θ₁ θ₂ lam p₁ s₁ p₂ s₂) :
    insEU u.U I L θ₂ 0 0 < insEU u.U I L θ₂ p₂ s₂ ↔ ¬(p₁ = 0 ∧ s₁ = 0) := by
  have hv := (claim_3_5_3_i u hL.le h0 h12 h1 hl0.le hl1 hO).2.2
  have hk := claim_3_5_3_k u hL h0 h12 h1 hl0 hl1 hO
  have hd := ins_optimal_dichotomy u hL h0 h12 h1 hl0 hl1 hO
  rw [hv]
  constructor
  · rintro h ⟨rfl, rfl⟩
    simp only [max_self, lt_self_iff_false] at h
  · intro hne
    have hs : 0 < s₁ := hd.resolve_left hne
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [ins_EU_E] at hk ⊢
    simp only [insEU] at hk ⊢
    have hθ1 : 0 < 1 - θ₁ := by linarith
    have hA : u.U (I - L) < u.U (I - p₁ - L + s₁) := by
      by_contra hA
      push Not at hA
      have hB : u.U I ≤ u.U (I - p₁) := by
        by_contra hB
        push Not at hB
        nlinarith [mul_nonneg h0.le (sub_nonneg.2 hA), mul_pos hθ1 (sub_pos.2 hB)]
      have := u.mono.le_iff_le.1 hB
      have := u.mono (show I - L < I - p₁ - L + s₁ by linarith)
      linarith
    have hX : (1 - θ₁) * (θ₂ * (u.U (I - p₁ - L + s₁) - u.U (I - L)) +
        (1 - θ₂) * (u.U (I - p₁) - u.U I)) =
        (θ₂ - θ₁) * (u.U (I - p₁ - L + s₁) - u.U (I - L)) := by
      linear_combination (1 - θ₂) * hk
    have hpos := pos_of_mul_pos_right
      (hX ▸ mul_pos (sub_pos.2 h12) (sub_pos.2 hA)) hθ1.le
    nlinarith

/-- **Figure 3.8c-d on a concrete instance** (Tirole, p. 162; also the counterexample for the
misprint "when the proportion of low-risk consumers is smaller" on p. 162). For CARA utility
`U(x) = −e^{−x}` (`insCARA`) with `I = L = 1`, `θ₁ = 1/4`, `θ₂ = 1/2` there are proportions
`0 < lam₀ < lam₁ < 1` of low risks such that optimal menus exist for both; at the smaller
`lam₀` every optimal menu excludes the low risks, and at the larger `lam₁` every optimal menu
sells them positive but incomplete insurance `0 < s₁ < L`. -/
theorem figure_3_8_cd_instance :
    ∃ lam₀ lam₁ : ℝ, 0 < lam₀ ∧ lam₀ < lam₁ ∧ lam₁ < 1 ∧
      (∃ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₀ p₁ s₁ p₂ s₂) ∧
      (∀ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₀ p₁ s₁ p₂ s₂ →
        p₁ = 0 ∧ s₁ = 0) ∧
      (∃ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₁ p₁ s₁ p₂ s₂) ∧
      (∀ p₁ s₁ p₂ s₂, InsOptimal insCARA.U 1 1 (1 / 4) (1 / 2) lam₁ p₁ s₁ p₂ s₂ →
        0 < s₁ ∧ s₁ < 1) := by
  have hL : (0 : ℝ) < 1 := one_pos
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h12 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨p₁s, hp₁, -, -⟩ := claim_3_5_3_a insCARA (I := 1) hL.le h0 (h12.trans h1)
  obtain ⟨p₂s, hp₂, -, -⟩ := claim_3_5_3_a insCARA (I := 1) hL.le (h0.trans h12) h1
  obtain ⟨lbar, hlbar, hc⟩ := figure_3_8_c_threshold insCARA (I := 1) hL h12 h1
  obtain ⟨-, lund, hlund, hd⟩ := figure_3_8_d_threshold insCARA hL h0 h12 h1 hp₁ hp₂
  have m1 : 0 < min lbar (1 / 2) := lt_min hlbar (by norm_num)
  have m2 : min lbar (1 / 2) ≤ lbar := min_le_left _ _
  have m3 : min lbar (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have n1 : lund ≤ max lund (1 / 2) := le_max_left _ _
  have n2 : (1 / 2 : ℝ) ≤ max lund (1 / 2) := le_max_right _ _
  have n3 : max lund (1 / 2) < 1 := max_lt hlund (by norm_num)
  have a0 : 0 < min lbar (1 / 2) / 2 := by positivity
  have a1 : (max lund (1 / 2) + 1) / 2 < 1 := by linarith
  have hc' := figure_3_8_c insCARA hL h0 h12 h1 a0 (hc _ (by linarith)) hp₂
  have hd' := figure_3_8_d insCARA hL h0 h12 h1 (by linarith) a1 hp₁ hp₂ (hd _ (by linarith))
  refine ⟨min lbar (1 / 2) / 2, (max lund (1 / 2) + 1) / 2, a0, by linarith, a1,
    ⟨_, _, _, _, hc'.1⟩, hc'.2, hd'.1, fun p₁ s₁ p₂ s₂ hO => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := hd'.2 p₁ s₁ p₂ s₂ hO
  exact ⟨h₁, h₂⟩

end TIO.PriceDiscrimination

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 10-18 (first tag [3])

Tirole, Review Exercises, pp. 463-465: Exercises 10, 11, 12, 13, 14 [3], 15, 16 [3, 4] and
17, 18 [3, 7].

* Exercise 10 (third-degree discrimination, `q₁ = 1 − p₁`, `q₂ = 1/2 − p₂`): uniform price
  `3/8` (`review_exercise_10_i`); discriminatory prices `1/2`, `1/4` as an
  `IsDiscriminatoryOptimum` of §3.2 (`review_exercise_10_ii`); welfare falls, output unchanged
  (`review_exercise_10_iii`), not a general result (`review_exercise_10_iii_not_general`);
  forward integration into the more elastic market 2 replicates discrimination, integration
  into market 1 earns at most the uniform profit (`review_exercise_10_iv`).
* Exercise 11 (basic good, competitive complement): efficient consumptions, first-degree
  prices with known types, single price `v₁` efficient, the student signal (third degree)
  excludes the low nonstudents, the tie-in menu `v₁`, `v₁ + (w₂ − v₂)` is the unique optimum and
  raises profit (`review_exercise_11_i` to `review_exercise_11_v`).
* Exercise 12 (aluminium): integration replicates discrimination (`review_exercise_12_i`,
  strict gain `review_exercise_12_i_strict`); with linear demands the monopolist integrates
  into the more elastic market (`review_exercise_12_ii`); the price squeeze
  (`review_exercise_12_iii`).
* Exercise 13 (Disneyland): a two-package menu beats every per-ride fee
  (`review_exercise_13_i`, single-type version `review_exercise_13_i_single`).
* Exercise 14 (competitive fringe at `p₀`): linear and two-part optima
  (`review_exercise_14_i`); third-degree versus uniform pricing (`review_exercise_14_ii_*`):
  uniform pricing may lower or raise welfare, unlike Robinson-Schmalensee; every two-part
  tariff is weakly beaten by one whose marginal price is at most the linear monopoly price
  (`review_exercise_14_iii`, `review_exercise_14_iii_both`).
* Exercise 16 (iii): the tied supplies are priced above the market price
  (`review_exercise_16_iii`).
* Exercise 17 (Hotelling line): uniform-pricing equilibrium `c + t` with generalized costs in
  `[c + t, c + 3t/2]` (`review_exercise_17_i`); location-based Bertrand equilibrium with
  generalized costs in `[c + t/2, c + t]` (`review_exercise_17_ii`), versus the monopoly
  delivered price `s` of §3.2.3 (`review_exercise_17_ii_monopoly`).
* Exercise 18: the vertical-differentiation duopoly (Ch. 7 material, built here) gives the
  higher quality the larger price-cost margin (`review_exercise_18`).

Exercises 15, 13 (ii) and most of 16 are verbal. Departures (docs/corrections.md): consumers
break ties in the seller's favour; the Hotelling and vertical-differentiation markets are
covered; Exercise 11 (iv)'s inefficiency needs `β < 1`; Exercise 16's sixth part is printed
"(iv)".
-/

namespace TIO.PriceDiscrimination

/-! ### Linear demand building blocks -/

/-- A linear demand truncated at zero, `max(0, a − bp)` (Review Exercises 10, 12, 13, 16). -/
def rxDem (a b p : ℝ) : ℝ := max 0 (a - b * p)

/-- Revenue (the profit at zero cost) from a linear demand at the price `p`:
`p · max(0, a − bp)`. -/
def rxLin (a b p : ℝ) : ℝ := p * rxDem a b p

/-- The revenue from a linear demand is at most `a²/(4b)`. -/
theorem rxLin_le {a b : ℝ} (hb : 0 < b) (p : ℝ) : rxLin a b p ≤ a ^ 2 / (4 * b) := by
  unfold rxLin rxDem
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (a - b * p) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg a]
  · rw [max_eq_right h]; nlinarith [sq_nonneg (a - 2 * b * p)]

/-- The revenue from a linear demand is strictly below `a²/(4b)` away from `a/(2b)`. -/
theorem rxLin_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : ℝ} (hp : p ≠ a / (2 * b)) :
    rxLin a b p < a ^ 2 / (4 * b) := by
  unfold rxLin rxDem
  rw [lt_div_iff₀ (by positivity)]
  rcases le_total (a - b * p) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg a]
  · rw [max_eq_right h]
    have hne : a - 2 * b * p ≠ 0 := by
      intro h0; apply hp; field_simp; linarith
    have hpos : 0 < (a - 2 * b * p) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    nlinarith

/-- The revenue at `a/(2b)` is `a²/(4b)`. -/
theorem rxLin_at {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    rxLin a b (a / (2 * b)) = a ^ 2 / (4 * b) := by
  unfold rxLin rxDem
  have h : a - b * (a / (2 * b)) = a / 2 := by field_simp; ring
  rw [h, max_eq_right (by linarith)]
  field_simp
  ring

/-- The revenue is nondecreasing below `a/(2b)`. -/
theorem rxLin_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {p q : ℝ} (hpq : p ≤ q)
    (hq : q ≤ a / (2 * b)) : rxLin a b p ≤ rxLin a b q := by
  have hq' : q * (2 * b) ≤ a := (le_div_iff₀ (by positivity)).1 hq
  have hbpq : b * p ≤ b * q := mul_le_mul_of_nonneg_left hpq hb.le
  unfold rxLin rxDem
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hpq) (show 0 ≤ a - b * (p + q) by nlinarith)]

/-- The revenue is nonincreasing above `a/(2b)`. -/
theorem rxLin_anti {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {p q : ℝ} (hp : a / (2 * b) ≤ p)
    (hpq : p ≤ q) : rxLin a b q ≤ rxLin a b p := by
  have hp' : a ≤ p * (2 * b) := (div_le_iff₀ (by positivity)).1 hp
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  have hbpq : b * p ≤ b * q := mul_le_mul_of_nonneg_left hpq hb.le
  unfold rxLin rxDem
  rcases le_total (a - b * q) 0 with h | h
  · rw [max_eq_left h, mul_zero]; exact mul_nonneg hp0 (le_max_left _ _)
  · rw [max_eq_right h, max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hpq) (show 0 ≤ b * (p + q) - a by nlinarith)]

/-! ### Review Exercise 10 -/

/-- Review Exercise 10's uniform-price profit (zero costs): `p(D₁(p) + D₂(p))` with
`D₁ = max(0, 1 − p)` and `D₂ = max(0, 1/2 − p)`. -/
noncomputable def rx10Uniform (p : ℝ) : ℝ := rxLin 1 1 p + rxLin (1 / 2) 1 p

/-- **Review Exercise 10 (i)** (Tirole, p. 463). With `q₁ = 1 − p₁`, `q₂ = 1/2 − p₂` and zero
costs, the profit-maximising uniform price is `3/8` (profit `9/32`); it is the unique
maximiser, and both regions are served. -/
theorem review_exercise_10_i :
    rx10Uniform (3 / 8) = 9 / 32 ∧ (∀ p, p ≠ 3 / 8 → rx10Uniform p < 9 / 32) ∧
      0 < rxDem 1 1 (3 / 8) ∧ 0 < rxDem (1 / 2) 1 (3 / 8) := by
  refine ⟨by norm_num [rx10Uniform, rxLin, rxDem, max_def], fun p hp => ?_,
    by norm_num [rxDem], by norm_num [rxDem]⟩
  unfold rx10Uniform
  rcases le_or_gt p (1 / 2) with h | h
  · unfold rxLin rxDem
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have hne : p - 3 / 8 ≠ 0 := sub_ne_zero.2 hp
    have hpos : 0 < (p - 3 / 8) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    nlinarith
  · have h2 : rxLin (1 / 2) 1 p = 0 := by
      unfold rxLin rxDem; rw [max_eq_left (by linarith), mul_zero]
    have h1 := rxLin_le (a := 1) one_pos p
    rw [h2]; norm_num at h1 ⊢; linarith

/-- The uniform profit of Review Exercise 10 never exceeds `9/32`. -/
theorem rx10Uniform_le (p : ℝ) : rx10Uniform p ≤ 9 / 32 := by
  rcases eq_or_ne p (3 / 8) with h | h
  · rw [h, review_exercise_10_i.1]
  · exact (review_exercise_10_i.2.1 p h).le

/-- The two regional demands of Review Exercise 10 as a family indexed by `Fin 2`. -/
noncomputable def rx10Dem : Fin 2 → ℝ → ℝ := ![rxDem 1 1, rxDem (1 / 2) 1]

/-- **Review Exercise 10 (ii)** (Tirole, p. 463). Under third-degree discrimination the
profit-maximising prices are `p₁ = 1/2` and `p₂ = 1/4` (a discriminatory optimum in the sense of
§3.2, `IsDiscriminatoryOptimum`), with profit `5/16 > 9/32`; no price vector earns more. -/
theorem review_exercise_10_ii :
    IsDiscriminatoryOptimum rx10Dem (fun _ => 0) ![1 / 2, 1 / 4] ∧
      multimarketProfit rx10Dem (fun _ => 0) ![1 / 2, 1 / 4] = 5 / 16 ∧
      (∀ q : Fin 2 → ℝ, multimarketProfit rx10Dem (fun _ => 0) q ≤ 5 / 16) ∧
      (9 / 32 : ℝ) < 5 / 16 := by
  have hval : multimarketProfit rx10Dem (fun _ => 0) ![1 / 2, 1 / 4] = 5 / 16 := by
    norm_num [multimarketProfit, Fin.sum_univ_two, rx10Dem, rxDem, max_def]
  have hle : ∀ q : Fin 2 → ℝ, multimarketProfit rx10Dem (fun _ => 0) q ≤ 5 / 16 := by
    intro q
    have h1 := rxLin_le (a := 1) one_pos (q 0)
    have h2 := rxLin_le (a := 1 / 2) one_pos (q 1)
    simp only [multimarketProfit, Fin.sum_univ_two, rx10Dem, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    unfold rxLin at h1 h2
    norm_num at h1 h2 ⊢
    linarith
  refine ⟨⟨fun i => ?_, fun q _ => hval ▸ hle q⟩, hval, hle, by norm_num⟩
  fin_cases i <;> norm_num

/-- Welfare in a market with demand `max(0, a − p)` at the price `p`: the consumer surplus
`max(0, a − p)²/2` plus the revenue (zero costs). -/
noncomputable def rxWelfare (a p : ℝ) : ℝ := rxDem a 1 p ^ 2 / 2 + rxLin a 1 p

/-- **Review Exercise 10 (iii)** (Tirole, p. 463). Third-degree discrimination decreases
welfare here (`15/32 < 31/64`), and total output is unchanged (`3/4`), as in the
Robinson-Schmalensee analysis of linear demands (§3.2.2). -/
theorem review_exercise_10_iii :
    rxWelfare 1 (1 / 2) + rxWelfare (1 / 2) (1 / 4) = 15 / 32 ∧
      rxWelfare 1 (3 / 8) + rxWelfare (1 / 2) (3 / 8) = 31 / 64 ∧
      rxWelfare 1 (1 / 2) + rxWelfare (1 / 2) (1 / 4) <
        rxWelfare 1 (3 / 8) + rxWelfare (1 / 2) (3 / 8) ∧
      rxDem 1 1 (1 / 2) + rxDem (1 / 2) 1 (1 / 4) =
        rxDem 1 1 (3 / 8) + rxDem (1 / 2) 1 (3 / 8) := by
  norm_num [rxWelfare, rxLin, rxDem, max_def]

/-- **Review Exercise 10 (iii)** (Tirole, p. 463), "Is this a general result?": no. With
`q₂ = 1/10 − p₂` instead, the unique uniform monopoly price is `1/2`, which closes region 2;
discrimination (`p₁ = 1/2`, `p₂ = 1/20`, each the regional optimum) opens it and raises
welfare. -/
theorem review_exercise_10_iii_not_general :
    rxLin 1 1 (1 / 2) + rxLin (1 / 10) 1 (1 / 2) = 1 / 4 ∧
      (∀ p, p ≠ 1 / 2 → rxLin 1 1 p + rxLin (1 / 10) 1 p < 1 / 4) ∧
      rxDem (1 / 10) 1 (1 / 2) = 0 ∧
      (∀ p, rxLin (1 / 10) 1 p ≤ rxLin (1 / 10) 1 (1 / 20)) ∧
      rxWelfare 1 (1 / 2) + rxWelfare (1 / 10) (1 / 2) <
        rxWelfare 1 (1 / 2) + rxWelfare (1 / 10) (1 / 20) := by
  refine ⟨by norm_num [rxLin, rxDem, max_def], fun p hp => ?_, by norm_num [rxDem],
    fun p => ?_, by norm_num [rxWelfare, rxLin, rxDem, max_def]⟩
  · rcases le_or_gt p (1 / 10) with h | h
    · unfold rxLin rxDem
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (p - 11 / 40)]
    · have h2 : rxLin (1 / 10) 1 p = 0 := by
        unfold rxLin rxDem; rw [max_eq_left (by linarith), mul_zero]
      have h1 := rxLin_lt (a := 1) (b := 1) one_pos one_pos (p := p) (by norm_num; exact hp)
      rw [h2]; norm_num at h1 ⊢; linarith
  · have h1 := rxLin_le (a := 1 / 10) one_pos p
    have h2 : rxLin (1 / 10) 1 (1 / 20) = 1 / 400 := by norm_num [rxLin, rxDem, max_def]
    rw [h2]; norm_num at h1 ⊢; linarith

/-- The profit of an input monopolist integrated into downstream market `B` (Review
Exercises 10 (iv) and 12): the independent competitive downstream firms buy the input at the
open price `w`, so market `A`'s final price is `w`; in market `B` the integrated firm sells the
final good at `P`, and independents there also sell at `w`, so `B`'s final price is
`min w P`. With one-for-one technology, `fA`, `fB` are the revenue functions `p ↦ pDᵢ(p)`. -/
def rxIntProfit (fA fB : ℝ → ℝ) (w P : ℝ) : ℝ := fA w + fB (min w P)

/-- Integrating into the market `H` whose stand-alone optimal price `pH` is the higher one
gains nothing over uniform pricing: whatever `w, P`, some uniform price does as well (for
revenue functions unimodal around `pH`, `pL`). -/
theorem rx_int_high_le {fH fL : ℝ → ℝ} {pH pL : ℝ} (hLH : pL ≤ pH)
    (hHmax : ∀ p, fH p ≤ fH pH) (hHmono : ∀ p q, p ≤ q → q ≤ pH → fH p ≤ fH q)
    (hLanti : ∀ p q, pL ≤ p → p ≤ q → fL q ≤ fL p) (w P : ℝ) :
    ∃ p, rxIntProfit fL fH w P ≤ fH p + fL p := by
  unfold rxIntProfit
  rcases le_total w pH with h | h
  · exact ⟨w, by linarith [hHmono _ _ (min_le_left w P) h]⟩
  · exact ⟨pH, by linarith [hLanti pH w hLH h, hHmax (min w P)]⟩

/-- Integration into the market `L` with the lower stand-alone price replicates
discrimination: `w = pH`, `P = pL` give `fH(pH) + fL(pL)`. -/
theorem rx_int_low_eq {fH fL : ℝ → ℝ} {pH pL : ℝ} (hLH : pL ≤ pH) :
    rxIntProfit fH fL pH pL = fH pH + fL pL := by
  unfold rxIntProfit; rw [min_eq_right hLH]

/-- **Review Exercise 10 (iv)** (Tirole, p. 463). If the demands are derived demands of two
competitive downstream industries and input-price discrimination is impossible, integrating
forward into market 2 (`w = 1/2` to market 1's independents, final price `1/4` in market 2)
earns the discriminatory profit `5/16`, the most any integrated policy can earn; integrating
into market 1 instead earns at most the uniform profit `9/32`. Market 2 is the one chosen: its
demand is the more elastic at every common price (`p/(1/2 − p) > p/(1 − p)`), so its
discriminatory price is the lower one, and an integrated firm can only undercut its own input
price downstream. -/
theorem review_exercise_10_iv :
    rxIntProfit (rxLin 1 1) (rxLin (1 / 2) 1) (1 / 2) (1 / 4) = 5 / 16 ∧
      (∀ w P, rxIntProfit (rxLin 1 1) (rxLin (1 / 2) 1) w P ≤ 5 / 16) ∧
      (∀ w P, rxIntProfit (rxLin (1 / 2) 1) (rxLin 1 1) w P ≤ 9 / 32) ∧
      (∀ p : ℝ, 0 < p → p < 1 / 2 → p / (1 - p) < p / (1 / 2 - p)) := by
  refine ⟨by norm_num [rxIntProfit, rxLin, rxDem, max_def], fun w P => ?_, fun w P => ?_,
    fun (p : ℝ) hp hp' => ?_⟩
  · unfold rxIntProfit
    have h1 := rxLin_le (a := 1) one_pos w
    have h2 := rxLin_le (a := 1 / 2) one_pos (min w P)
    norm_num at h1 h2 ⊢; linarith
  · obtain ⟨p, hp⟩ := rx_int_high_le (fH := rxLin 1 1) (fL := rxLin (1 / 2) 1) (pH := 1 / 2)
      (pL := 1 / 4) (by norm_num)
      (fun p => by
        have := rxLin_le (a := 1) one_pos p
        have h2 : rxLin 1 1 (1 / 2) = 1 / 4 := by norm_num [rxLin, rxDem, max_def]
        rw [h2]; norm_num at this; linarith)
      (fun p q h hq => rxLin_mono zero_le_one one_pos h (by norm_num; exact hq))
      (fun p q hp hpq => rxLin_anti (by norm_num) one_pos (by norm_num; exact hp) hpq) w P
    have := rx10Uniform_le p
    unfold rx10Uniform at this
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### Review Exercise 11 -/

/-- The data of Review Exercise 11 (Tirole, p. 463): a basic good produced by a monopolist at
no cost and a complementary good sold competitively at cost `c`; type `i` values the basic
good at `vᵢ` and the bundle at `wᵢ`, with `wᵢ > vᵢ > 0`, `v₂ ≥ v₁`,
`w₂ − v₂ > c > w₁ − v₁`, `α(w₂ − c) < v₁`; `α ∈ (0, 1)` is the share of type 2. -/
structure RxEx11 where
  /-- Type 1's value of the basic good. -/
  v₁ : ℝ
  /-- Type 2's value of the basic good. -/
  v₂ : ℝ
  /-- Type 1's value of the bundle. -/
  w₁ : ℝ
  /-- Type 2's value of the bundle. -/
  w₂ : ℝ
  /-- The cost (= competitive price) of the complementary good. -/
  c : ℝ
  /-- The share of type-2 consumers. -/
  α : ℝ
  v₁_pos : 0 < v₁
  v₁_lt_w₁ : v₁ < w₁
  v₁_le_v₂ : v₁ ≤ v₂
  v₂_lt_w₂ : v₂ < w₂
  gap₂ : c < w₂ - v₂
  gap₁ : w₁ - v₁ < c
  low_share : α * (w₂ - c) < v₁
  α_pos : 0 < α
  α_lt_one : α < 1

/-- A concrete instance of Review Exercise 11's assumptions: `v₁ = v₂ = 1`, `w₁ = 3/2`,
`w₂ = 3`, `c = 1`, `α = 1/4`. -/
noncomputable def rxEx11Example : RxEx11 where
  v₁ := 1
  v₂ := 1
  w₁ := 3 / 2
  w₂ := 3
  c := 1
  α := 1 / 4
  v₁_pos := by norm_num
  v₁_lt_w₁ := by norm_num
  v₁_le_v₂ := by norm_num
  v₂_lt_w₂ := by norm_num
  gap₂ := by norm_num
  gap₁ := by norm_num
  low_share := by norm_num
  α_pos := by norm_num
  α_lt_one := by norm_num

/-- The social surplus of each consumption (Review Exercise 11): `0` (nothing), `v` (basic
good, produced at no cost), `w − c` (basic good and complement). Options are indexed by
`Fin 3`: `0` nothing, `1` basic good, `2` both. -/
def rxSurplus (v w c : ℝ) : Fin 3 → ℝ := ![0, v, w - c]

/-- The consumer's net surplus at the basic-good price `p` (no tie-in): `0`, `v − p`,
`w − p − c` (Tirole, p. 463). -/
def rxNet (v w c p : ℝ) : Fin 3 → ℝ := ![0, v - p, w - p - c]

/-- The monopolist's revenue from a consumer's choice at the basic-good price `p`. -/
def rxRev (p : ℝ) : Fin 3 → ℝ := ![0, p, p]

/-- `o` is a best response (a utility-maximising choice) for the utility vector `u`. -/
def RxBR (u : Fin 3 → ℝ) (o : Fin 3) : Prop := ∀ o', u o' ≤ u o

/-- The expected profit when a share `1 − α` of consumers choose `o₁` and a share `α`
choose `o₂` at the price `p`. -/
def rx11Profit (α p : ℝ) (o₁ o₂ : Fin 3) : ℝ := (1 - α) * rxRev p o₁ + α * rxRev p o₂

/-- **Review Exercise 11 (i)** (Tirole, p. 463). The socially efficient consumptions: type 1
consumes the basic good only, type 2 the basic good and the complement (each strictly better
than the alternatives). -/
theorem review_exercise_11_i (E : RxEx11) :
    (∀ o, o ≠ 1 → rxSurplus E.v₁ E.w₁ E.c o < rxSurplus E.v₁ E.w₁ E.c 1) ∧
      (∀ o, o ≠ 2 → rxSurplus E.v₂ E.w₂ E.c o < rxSurplus E.v₂ E.w₂ E.c 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩ <;> fin_cases o <;>
    simp [rxSurplus] at ho ⊢ <;> linarith

/-- **Review Exercise 11 (ii)** (Tirole, p. 463). If the monopolist knows the types he charges
type 1 the price `v₁` (type 1 buys the basic good alone) and type 2 the price `w₂ − c` (type 2
buys the basic good and the complement); no price and no best response of the consumer yields
more from either type. Each type's revenue equals its efficient social surplus: perfect
(first-degree) discrimination. -/
theorem review_exercise_11_ii (E : RxEx11) :
    (RxBR (rxNet E.v₁ E.w₁ E.c E.v₁) 1 ∧
      ∀ p o, RxBR (rxNet E.v₁ E.w₁ E.c p) o → rxRev p o ≤ E.v₁) ∧
    (RxBR (rxNet E.v₂ E.w₂ E.c (E.w₂ - E.c)) 2 ∧
      ∀ p o, RxBR (rxNet E.v₂ E.w₂ E.c p) o → rxRev p o ≤ E.w₂ - E.c) ∧
    rxRev E.v₁ 1 = rxSurplus E.v₁ E.w₁ E.c 1 ∧
      rxRev (E.w₂ - E.c) 2 = rxSurplus E.v₂ E.w₂ E.c 2 := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  refine ⟨⟨fun o' => ?_, fun p o h => ?_⟩, ⟨fun o' => ?_, fun p o h => ?_⟩,
    by simp [rxRev, rxSurplus], by simp [rxRev, rxSurplus]⟩
  · fin_cases o' <;> simp [rxNet]
    linarith
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    fin_cases o <;> simp [rxNet, rxRev] at a0 a1 a2 ⊢ <;> linarith
  · fin_cases o' <;> simp [rxNet]
    linarith
  · have a0 := h 0; have a1 := h 1; have a2 := h 2
    fin_cases o <;> simp [rxNet, rxRev] at a0 a1 a2 ⊢ <;> linarith

/-- **Review Exercise 11 (iii)** (Tirole, p. 463). If the monopolist cannot tell the types
apart, the monopoly price is `v₁`: at `v₁` type 1 buys the basic good and type 2 the bundle
(the efficient allocation of (i)), with profit `v₁`; no price and no best responses earn more,
and every price-choice profile earning `v₁` is exactly this one. -/
theorem review_exercise_11_iii (E : RxEx11) :
    RxBR (rxNet E.v₁ E.w₁ E.c E.v₁) 1 ∧ RxBR (rxNet E.v₂ E.w₂ E.c E.v₁) 2 ∧
      rx11Profit E.α E.v₁ 1 2 = E.v₁ ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        rx11Profit E.α p o₁ o₂ ≤ E.v₁) ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        E.v₁ ≤ rx11Profit E.α p o₁ o₂ → p = E.v₁ ∧ o₁ = 1 ∧ o₂ = 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  have := E.α_pos; have := E.α_lt_one; have := E.low_share
  refine ⟨fun o' => ?_, fun o' => ?_, by simp [rx11Profit, rxRev]; ring, ?_, ?_⟩
  · fin_cases o' <;> simp [rxNet]
    linarith
  · fin_cases o' <;> simp [rxNet] <;> linarith
  · intro p o₁ o₂ h₁ h₂
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;> simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 ⊢ <;>
      nlinarith
  · intro p o₁ o₂ h₁ h₂ hge
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 hge ⊢ <;> nlinarith

/-- **Review Exercise 11 (iv)** (Tirole, pp. 463-464). With the signal (all students are of
type 1; a nonstudent is of type 2 with probability `β`, `β(w₂ − c) > v₁`), the
optimal student price is `v₁` (Review Exercise 11 (ii)) and the optimal nonstudent price is
`w₂ − c`: type-1 nonstudents then buy nothing, type-2 nonstudents buy the bundle; no price or
best responses do better, and every optimal nonstudent profile is this one (third-degree
discrimination). For `β < 1` the outcome is inefficient: nonstudent welfare falls short of the
efficient level by `(1 − β)v₁`. The book's `β > α` (and even `β ≤ 1`) is not needed. -/
theorem review_exercise_11_iv (E : RxEx11) {β : ℝ}
    (hβ : E.v₁ < β * (E.w₂ - E.c)) :
    RxBR (rxNet E.v₁ E.w₁ E.c (E.w₂ - E.c)) 0 ∧ RxBR (rxNet E.v₂ E.w₂ E.c (E.w₂ - E.c)) 2 ∧
      rx11Profit β (E.w₂ - E.c) 0 2 = β * (E.w₂ - E.c) ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        rx11Profit β p o₁ o₂ ≤ β * (E.w₂ - E.c)) ∧
      (∀ p o₁ o₂, RxBR (rxNet E.v₁ E.w₁ E.c p) o₁ → RxBR (rxNet E.v₂ E.w₂ E.c p) o₂ →
        β * (E.w₂ - E.c) ≤ rx11Profit β p o₁ o₂ → p = E.w₂ - E.c ∧ o₁ = 0 ∧ o₂ = 2) ∧
      (β < 1 → (1 - β) * rxSurplus E.v₁ E.w₁ E.c 0 + β * rxSurplus E.v₂ E.w₂ E.c 2 <
        (1 - β) * rxSurplus E.v₁ E.w₁ E.c 1 + β * rxSurplus E.v₂ E.w₂ E.c 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  have hβ0 : 0 < β := by
    by_contra h
    have : β * (E.w₂ - E.c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith)
    linarith
  refine ⟨fun o' => ?_, fun o' => ?_, by simp [rx11Profit, rxRev], ?_, ?_, fun h => ?_⟩
  · fin_cases o' <;> simp [rxNet] <;> nlinarith
  · fin_cases o' <;> simp [rxNet]
    linarith
  · intro p o₁ o₂ h₁ h₂
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;> simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 ⊢ <;>
      nlinarith
  · intro p o₁ o₂ h₁ h₂ hge
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxNet, rxRev, rx11Profit] at a0 a1 a2 b0 b1 b2 hge ⊢ <;> nlinarith
  · simp only [rxSurplus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    nlinarith

/-- **Review Exercise 11 (iv)**, the printed claim at `β = 1` (Tirole, p. 464): then there
are no type-1 nonstudents and the discriminatory outcome attains the efficient nonstudent
welfare, so "discrimination leads to an inefficient outcome" needs `β < 1`. -/
theorem review_exercise_11_iv_beta_one (E : RxEx11) :
    (1 - 1) * rxSurplus E.v₁ E.w₁ E.c 0 + 1 * rxSurplus E.v₂ E.w₂ E.c 2 =
      (1 - 1) * rxSurplus E.v₁ E.w₁ E.c 1 + 1 * rxSurplus E.v₂ E.w₂ E.c 2 := by
  ring

/-- The consumer's net surplus with a tie-in (Review Exercise 11 (v)): the monopolist sells the
basic good alone at `pb` and the bundle (basic good plus complement) at `pB`; the complement
cannot be combined with a separately bought basic good. -/
def rxTieNet (v w pb pB : ℝ) : Fin 3 → ℝ := ![0, v - pb, w - pB]

/-- The monopolist's revenue net of the complement's cost `c` under the tie-in. -/
def rxTieRev (c pb pB : ℝ) : Fin 3 → ℝ := ![0, pb, pB - c]

/-- The expected profit under the tie-in. -/
def rx11TieProfit (α c pb pB : ℝ) (o₁ o₂ : Fin 3) : ℝ :=
  (1 - α) * rxTieRev c pb pB o₁ + α * rxTieRev c pb pB o₂

/-- **Review Exercise 11 (v)** (Tirole, p. 464). With the tie-in (and no signal), selling the
basic good alone at `v₁` and the bundle at `v₁ + (w₂ − v₂)` (type 1 buys the basic good, type
2 the bundle: second-degree discrimination) earns `v₁ + α(w₂ − v₂ − c) > v₁`, the no-tie
profit of (iii); no prices and best responses earn more, and every optimal profile is exactly
this one. -/
theorem review_exercise_11_v (E : RxEx11) :
    RxBR (rxTieNet E.v₁ E.w₁ E.v₁ (E.v₁ + (E.w₂ - E.v₂))) 1 ∧
      RxBR (rxTieNet E.v₂ E.w₂ E.v₁ (E.v₁ + (E.w₂ - E.v₂))) 2 ∧
      rx11TieProfit E.α E.c E.v₁ (E.v₁ + (E.w₂ - E.v₂)) 1 2 =
        E.v₁ + E.α * (E.w₂ - E.v₂ - E.c) ∧
      E.v₁ < E.v₁ + E.α * (E.w₂ - E.v₂ - E.c) ∧
      (∀ pb pB o₁ o₂, RxBR (rxTieNet E.v₁ E.w₁ pb pB) o₁ → RxBR (rxTieNet E.v₂ E.w₂ pb pB) o₂ →
        rx11TieProfit E.α E.c pb pB o₁ o₂ ≤ E.v₁ + E.α * (E.w₂ - E.v₂ - E.c)) ∧
      (∀ pb pB o₁ o₂, RxBR (rxTieNet E.v₁ E.w₁ pb pB) o₁ → RxBR (rxTieNet E.v₂ E.w₂ pb pB) o₂ →
        E.v₁ + E.α * (E.w₂ - E.v₂ - E.c) ≤ rx11TieProfit E.α E.c pb pB o₁ o₂ →
        pb = E.v₁ ∧ pB = E.v₁ + (E.w₂ - E.v₂) ∧ o₁ = 1 ∧ o₂ = 2) := by
  have := E.v₁_pos; have := E.v₁_le_v₂; have := E.gap₂; have := E.gap₁; have := E.v₂_lt_w₂
  have := E.α_pos; have := E.α_lt_one; have := E.low_share
  refine ⟨fun o' => ?_, fun o' => ?_, by simp [rx11TieProfit, rxTieRev]; ring,
    by nlinarith, ?_, ?_⟩
  · fin_cases o' <;> simp [rxTieNet]
    linarith
  · fin_cases o' <;> simp [rxTieNet] <;> linarith
  · intro pb pB o₁ o₂ h₁ h₂
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxTieNet, rxTieRev, rx11TieProfit] at a0 a1 a2 b0 b1 b2 ⊢ <;> nlinarith
  · intro pb pB o₁ o₂ h₁ h₂ hge
    have a0 := h₁ 0; have a1 := h₁ 1; have a2 := h₁ 2
    have b0 := h₂ 0; have b1 := h₂ 1; have b2 := h₂ 2
    fin_cases o₁ <;> fin_cases o₂ <;>
      simp [rxTieNet, rxTieRev, rx11TieProfit] at a0 a1 a2 b0 b1 b2 hge <;>
      first
      | (exfalso; nlinarith)
      | exact ⟨by nlinarith, by nlinarith, rfl, rfl⟩

/-! ### Review Exercise 12 -/

/-- **Review Exercise 12 (i)** (Tirole, p. 464). If explicit (input-price) discrimination is
impossible, the input monopolist can still realise the discriminatory profit by integrating
into the final-goods market whose stand-alone optimal price is the lower one: for any revenue
functions with maximisers `p₁`, `p₂`, some integrated policy earns `f₁(p₁) + f₂(p₂)`, which is
at least every uniform profit. -/
theorem review_exercise_12_i {f₁ f₂ : ℝ → ℝ} {p₁ p₂ : ℝ} (h₁ : ∀ p, f₁ p ≤ f₁ p₁)
    (h₂ : ∀ p, f₂ p ≤ f₂ p₂) :
    (∃ w P, rxIntProfit f₁ f₂ w P = f₁ p₁ + f₂ p₂ ∨ rxIntProfit f₂ f₁ w P = f₁ p₁ + f₂ p₂) ∧
      ∀ p, f₁ p + f₂ p ≤ f₁ p₁ + f₂ p₂ := by
  refine ⟨?_, fun p => add_le_add (h₁ p) (h₂ p)⟩
  rcases le_total p₂ p₁ with h | h
  · exact ⟨p₁, p₂, Or.inl (rx_int_low_eq h)⟩
  · exact ⟨p₂, p₁, Or.inr (by rw [rx_int_low_eq h, add_comm])⟩

/-- **Review Exercise 12 (i)**, strict incentive (Tirole, p. 464): if each market's optimal
price is unique and the two differ, the discriminatory profit (hence the integrated profit)
strictly exceeds every uniform profit. -/
theorem review_exercise_12_i_strict {f₁ f₂ : ℝ → ℝ} {p₁ p₂ : ℝ}
    (h₁ : ∀ p, p ≠ p₁ → f₁ p < f₁ p₁) (h₂ : ∀ p, p ≠ p₂ → f₂ p < f₂ p₂) (hne : p₁ ≠ p₂) :
    ∀ p, f₁ p + f₂ p < f₁ p₁ + f₂ p₂ := by
  intro p
  have h₂' : f₂ p ≤ f₂ p₂ := by
    rcases eq_or_ne p p₂ with h | h
    · rw [h]
    · exact (h₂ p h).le
  rcases eq_or_ne p p₁ with h | h
  · rw [h]; linarith [h₂ p₁ hne]
  · linarith [h₁ p h]

/-- The elasticity `bp/(a − bp)` of the linear demand `a − bp` at the price `p`. -/
noncomputable def rxElast (a b p : ℝ) : ℝ := b * p / (a - b * p)

/-- **Review Exercise 12 (ii)** (Tirole, p. 464), linear demands `max(0, aᵢ − bᵢp)`. If market
2's demand is the more elastic at some common price `p` where both are positive, then its
optimal price is the lower one, integration into market 2 earns the full discriminatory profit,
and integration into market 1 earns strictly less, whatever its prices. So the monopolist
integrates into the market with the more elastic demand. -/
theorem review_exercise_12_ii {a₁ b₁ a₂ b₂ p : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂)
    (hb₂ : 0 < b₂) (hp : 0 < p) (hp₁ : b₁ * p < a₁) (hp₂ : b₂ * p < a₂)
    (hel : rxElast a₁ b₁ p < rxElast a₂ b₂ p) :
    a₂ / (2 * b₂) < a₁ / (2 * b₁) ∧
      rxIntProfit (rxLin a₁ b₁) (rxLin a₂ b₂) (a₁ / (2 * b₁)) (a₂ / (2 * b₂)) =
        a₁ ^ 2 / (4 * b₁) + a₂ ^ 2 / (4 * b₂) ∧
      ∀ w P, rxIntProfit (rxLin a₂ b₂) (rxLin a₁ b₁) w P <
        a₁ ^ 2 / (4 * b₁) + a₂ ^ 2 / (4 * b₂) := by
  have key : b₁ * a₂ < b₂ * a₁ := by
    unfold rxElast at hel
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hel
    by_contra hc
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
  have hlt : a₂ / (2 * b₂) < a₁ / (2 * b₁) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨hlt, ?_, fun w P => ?_⟩
  · rw [rx_int_low_eq hlt.le, rxLin_at ha₁.le hb₁, rxLin_at ha₂.le hb₂]
  · obtain ⟨q, hq⟩ := rx_int_high_le (fH := rxLin a₁ b₁) (fL := rxLin a₂ b₂) hlt.le
      (fun q => by rw [rxLin_at ha₁.le hb₁]; exact rxLin_le hb₁ q)
      (fun q r h hr => rxLin_mono ha₁.le hb₁ h hr)
      (fun q r hq hqr => rxLin_anti ha₂.le hb₂ hq hqr) w P
    have hs := review_exercise_12_i_strict (f₁ := rxLin a₁ b₁) (f₂ := rxLin a₂ b₂)
      (fun q hq => by rw [rxLin_at ha₁.le hb₁]; exact rxLin_lt ha₁ hb₁ hq)
      (fun q hq => by rw [rxLin_at ha₂.le hb₂]; exact rxLin_lt ha₂ hb₂ hq) hlt.ne' q
    rw [rxLin_at ha₁.le hb₁, rxLin_at ha₂.le hb₂] at hs
    linarith

/-- **Review Exercise 12 (iii)** (Tirole, p. 464), the squeeze. After integration into the more
elastic market, independent producers there buy the input at the open price `pH` (the other
market's discriminatory price), above that market's final price `pL`; at any final price
`m ≤ pL` each unit they sell (one-for-one technology) loses `pH − m > 0`, so any positive
output `y` makes a loss. -/
theorem review_exercise_12_iii {pL pH m y : ℝ} (hLH : pL < pH) (hm : m ≤ pL) (hy : 0 < y) :
    (m - pH) * y < 0 :=
  mul_neg_of_neg_of_pos (by linarith) hy

/-! ### Review Exercise 13 -/

/-- The gross value of `n` rides for a visitor with ride demand `max(0, a − p)`:
`a·min(n, a) − min(n, a)²/2` (rides beyond `a` are worth nothing). -/
noncomputable def rxRideU (a n : ℝ) : ℝ := a * min n a - min n a ^ 2 / 2

/-- **Review Exercise 13 (i)** (Tirole, p. 464), one visitor type (ride demand `a − p`, zero
marginal cost of a ride). A per-ride fee earns at most `a²/4`; a package of `a` rides at the
fee `a²/2` is (just) accepted and earns `a²/2`, the most any accepted package can earn. -/
theorem review_exercise_13_i_single {a : ℝ} (ha : 0 < a) :
    (∀ p, rxLin a 1 p ≤ a ^ 2 / 4) ∧ rxRideU a a - a ^ 2 / 2 = 0 ∧
      (∀ n F, 0 ≤ rxRideU a n - F → F ≤ a ^ 2 / 2) ∧ a ^ 2 / 4 < a ^ 2 / 2 := by
  refine ⟨fun p => by simpa using rxLin_le (a := a) one_pos p, ?_, fun n F h => ?_,
    by nlinarith [mul_pos ha ha]⟩
  · unfold rxRideU; rw [min_self]; ring
  · unfold rxRideU at h; nlinarith [sq_nonneg (a - min n a)]

/-- **Review Exercise 13 (i)** (Tirole, p. 464), two visitor types (ride demands `1 − p` and
`2 − p`, equal shares, zero marginal cost). No per-ride fee earns more than `9/16`. The
two-package menu "economy" (1 ride for `1/2`) and "adventure" (2 rides for `1`) is
self-selecting (type 1 picks economy, type 2 adventure; option `0` is no purchase) and earns
`3/4 > 9/16`. -/
theorem review_exercise_13_i :
    (∀ p, (1 / 2) * rxLin 1 1 p + (1 / 2) * rxLin 2 1 p ≤ 9 / 16) ∧
      RxBR ![0, rxRideU 1 1 - 1 / 2, rxRideU 1 2 - 1] 1 ∧
      RxBR ![0, rxRideU 2 1 - 1 / 2, rxRideU 2 2 - 1] 2 ∧
      (1 / 2) * (![0, 1 / 2, 1] : Fin 3 → ℝ) 1 + (1 / 2) * (![0, 1 / 2, 1] : Fin 3 → ℝ) 2 =
        3 / 4 ∧
      (9 / 16 : ℝ) < 3 / 4 := by
  refine ⟨fun p => ?_, fun o => ?_, fun o => ?_, by norm_num, by norm_num⟩
  · rcases le_or_gt p 1 with h | h
    · unfold rxLin rxDem
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (p - 3 / 4)]
    · have h1 : rxLin 1 1 p = 0 := by
        unfold rxLin rxDem; rw [max_eq_left (by linarith), mul_zero]
      have h2 := rxLin_le (a := 2) one_pos p
      rw [h1]; norm_num at h2 ⊢; linarith
  · fin_cases o <;> norm_num [rxRideU, min_def]
  · fin_cases o <;> norm_num [rxRideU, min_def]

/-! ### Review Exercise 14 -/

/-- The consumer surplus `(a − p)²/2` of the demand `a − p` at a price `p ≤ a`
(Review Exercise 14). -/
noncomputable def rx14S (a p : ℝ) : ℝ := (a - p) ^ 2 / 2

/-- The monopolist's linear-pricing profit facing the demand `a − p` (zero marginal cost) and a
competitive fringe at `p₀`: the consumer buys from the monopolist iff `p ≤ p₀` (ties to the
monopolist). -/
noncomputable def rx14Lin (a p₀ p : ℝ) : ℝ := if p ≤ p₀ then p * (a - p) else 0

/-- The monopolist's profit from a two-part tariff (fixed fee `A`, marginal price `p`) with the
fringe at `p₀`: the consumer accepts iff her surplus at the price `min(p, p₀)` net of `A` is at
least her fringe-only surplus (ties to acceptance); if `p > p₀` she buys the units from the
fringe. -/
noncomputable def rx14TP (a p₀ A p : ℝ) : ℝ :=
  if rx14S a p₀ ≤ rx14S a (min p p₀) - A then A + rx14Lin a p₀ p else 0

/-- The capped linear monopoly price `min(a/2, p₀)` maximises the linear-pricing profit. -/
theorem rx14Lin_max {a p₀ : ℝ} (hp₀ : 0 < p₀) (ha : p₀ < a) (p : ℝ) :
    rx14Lin a p₀ p ≤ rx14Lin a p₀ (min (a / 2) p₀) := by
  have hm : min (a / 2) p₀ ≤ p₀ := min_le_right _ _
  have hm0 : 0 < min (a / 2) p₀ := lt_min (by linarith) hp₀
  unfold rx14Lin
  simp only [hm, ↓reduceIte]
  split_ifs with h
  · rcases le_total (a / 2) p₀ with h2 | h2
    · rw [min_eq_left h2]; nlinarith [sq_nonneg (p - a / 2)]
    · rw [min_eq_right h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ a - p - p₀ by linarith)]
  · exact mul_nonneg hm0.le (by linarith)

/-- **Review Exercise 14 (i)** (Tirole, p. 464). One consumer with demand `a − p`, zero
marginal cost, a competitive fringe at `0 < p₀ < a`. Under a linear tariff the optimal price
is `min(a/2, p₀)`. Under two-part pricing the optimum is the marginal price `0` (marginal
cost) with the fee `S(0) − S(p₀)`, earning `ap₀ − p₀²/2`; no two-part tariff earns more, and
this strictly exceeds the linear profit. -/
theorem review_exercise_14_i {a p₀ : ℝ} (hp₀ : 0 < p₀) (ha : p₀ < a) :
    (∀ p, rx14Lin a p₀ p ≤ rx14Lin a p₀ (min (a / 2) p₀)) ∧
      rx14TP a p₀ (rx14S a 0 - rx14S a p₀) 0 = a * p₀ - p₀ ^ 2 / 2 ∧
      (∀ A p, rx14TP a p₀ A p ≤ a * p₀ - p₀ ^ 2 / 2) ∧
      rx14Lin a p₀ (min (a / 2) p₀) < a * p₀ - p₀ ^ 2 / 2 := by
  have hpos : 0 < p₀ * (a - p₀) := mul_pos hp₀ (by linarith)
  refine ⟨rx14Lin_max hp₀ ha, ?_, fun A p => ?_, ?_⟩
  · unfold rx14TP rx14Lin
    rw [min_eq_left hp₀.le]
    split_ifs with h1 h2
    · unfold rx14S; ring
    · exact absurd hp₀.le h2
    · exact (h1 (by linarith)).elim
  · unfold rx14TP rx14Lin
    split_ifs with h1 h2
    · rw [min_eq_left h2] at h1; unfold rx14S at h1; nlinarith [sq_nonneg p]
    · rw [min_eq_right (not_le.1 h2).le] at h1; nlinarith
    · nlinarith
  · rcases le_total (a / 2) p₀ with h2 | h2
    · rw [min_eq_left h2]
      simp only [rx14Lin, h2, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left (show a - p₀ ≤ a / 2 by linarith)
        (show 0 ≤ a - p₀ by linarith)]
    · rw [min_eq_right h2]
      simp only [rx14Lin, le_refl, ↓reduceIte]
      nlinarith [mul_pos hp₀ hp₀]

/-- Welfare (consumer surplus plus profit) when a type with demand `a − p` buys from the
monopolist at the price `p` (Review Exercise 14; the fringe then sells nothing). -/
noncomputable def rx14W (a p : ℝ) : ℝ := rx14S a p + p * (a - p)

/-- **Review Exercise 14 (ii)** (Tirole, p. 464), the prices. Two types with demands `a₁ − p`
(share `x`) and `a₂ − p`, `p₀ < a₁ < a₂`, in the case `a₂/2 > p₀ > a₁/2`: third-degree
discrimination charges `a₁/2` and `p₀`; the uniform linear profit is the linear profit of the
average demand `ā − p`, `ā = xa₁ + (1 − x)a₂`, maximised at `min(ā/2, p₀)`. -/
theorem review_exercise_14_ii {a₁ a₂ p₀ x : ℝ} (hp₀ : 0 < p₀) (h₁ : p₀ < a₁) (h₁₂ : a₁ < a₂)
    (hx1 : x ≤ 1) (hc₁ : a₁ / 2 < p₀) (hc₂ : p₀ < a₂ / 2) :
    (∀ p, rx14Lin a₁ p₀ p ≤ rx14Lin a₁ p₀ (a₁ / 2)) ∧
      (∀ p, rx14Lin a₂ p₀ p ≤ rx14Lin a₂ p₀ p₀) ∧
      (∀ p, x * rx14Lin a₁ p₀ p + (1 - x) * rx14Lin a₂ p₀ p =
        rx14Lin (x * a₁ + (1 - x) * a₂) p₀ p) ∧
      ∀ p, rx14Lin (x * a₁ + (1 - x) * a₂) p₀ p ≤
        rx14Lin (x * a₁ + (1 - x) * a₂) p₀ (min ((x * a₁ + (1 - x) * a₂) / 2) p₀) := by
  have hā : p₀ < x * a₁ + (1 - x) * a₂ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h₁₂.le)]
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, rx14Lin_max hp₀ hā⟩
  · have := rx14Lin_max hp₀ h₁ p; rwa [min_eq_left hc₁.le] at this
  · have := rx14Lin_max hp₀ (h₁.trans h₁₂) p; rwa [min_eq_right hc₂.le] at this
  · unfold rx14Lin; split_ifs <;> ring

/-- **Review Exercise 14 (ii)** (Tirole, p. 464), the case `ā/2 ≥ p₀`: the uniform price is
`p₀`; type 1's price rises from `a₁/2` to `p₀` while type 2's is unchanged, so uniform pricing
strictly lowers both total output and welfare. -/
theorem review_exercise_14_ii_uniform_lowers {a₁ a₂ p₀ x : ℝ} (hx0 : 0 < x)
    (hc₁ : a₁ / 2 < p₀) (h₁ : p₀ < a₁) (hbar : p₀ ≤ (x * a₁ + (1 - x) * a₂) / 2) :
    min ((x * a₁ + (1 - x) * a₂) / 2) p₀ = p₀ ∧
      x * (a₁ - p₀) + (1 - x) * (a₂ - p₀) < x * (a₁ - a₁ / 2) + (1 - x) * (a₂ - p₀) ∧
      x * rx14W a₁ p₀ + (1 - x) * rx14W a₂ p₀ <
        x * rx14W a₁ (a₁ / 2) + (1 - x) * rx14W a₂ p₀ := by
  refine ⟨min_eq_right hbar, by nlinarith, ?_⟩
  unfold rx14W rx14S
  nlinarith [mul_pos hx0 (show 0 < p₀ ^ 2 - (a₁ / 2) ^ 2 by nlinarith)]

/-- **Review Exercise 14 (ii)** (Tirole, p. 464), output in the case `ā/2 < p₀ < a₂/2`: the
uniform price is `ā/2`, and third-degree discrimination yields strictly larger total output
(by `(1 − x)(a₂/2 − p₀)`), unlike linear demands without a fringe, where output is unchanged
(Robinson, `claim_3_2_2_1_c`). -/
theorem review_exercise_14_ii_output {a₁ a₂ p₀ x : ℝ} (hx1 : x < 1)
    (hbar : (x * a₁ + (1 - x) * a₂) / 2 < p₀) (hc₂ : p₀ < a₂ / 2) :
    min ((x * a₁ + (1 - x) * a₂) / 2) p₀ = (x * a₁ + (1 - x) * a₂) / 2 ∧
      x * (a₁ - (x * a₁ + (1 - x) * a₂) / 2) + (1 - x) * (a₂ - (x * a₁ + (1 - x) * a₂) / 2) <
        x * (a₁ - a₁ / 2) + (1 - x) * (a₂ - p₀) := by
  refine ⟨min_eq_left hbar.le, ?_⟩
  nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hc₂)]

/-- **Review Exercise 14 (ii)** (Tirole, p. 464): "Would uniform (linear) pricing increase
welfare?" Not necessarily, and when `ā/2 < p₀ < a₂/2` it can go either way. With `a₁ = 2`,
`a₂ = 4`, `p₀ = 3/2`, `x = 3/5` (uniform price `ā/2 = 7/5`) uniform pricing lowers welfare; with
`a₂ = 151/50`, `x = 1/2` (uniform price `251/200`) it raises welfare. Under
Robinson-Schmalensee (linear demands, all markets served, no fringe) uniform pricing always
weakly raises welfare (`claim_3_2_2_1_d`); here the fringe kinks type 2's demand at `p₀`. -/
theorem review_exercise_14_ii_welfare :
    ((3 / 5 : ℝ) * 2 + (1 - 3 / 5) * 4) / 2 = 7 / 5 ∧ (7 / 5 : ℝ) < 3 / 2 ∧
      (2 / 2 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 4 / 2 ∧
      (3 / 5) * rx14W 2 (7 / 5) + (1 - 3 / 5) * rx14W 4 (7 / 5) <
        (3 / 5) * rx14W 2 (2 / 2) + (1 - 3 / 5) * rx14W 4 (3 / 2) ∧
      ((1 / 2 : ℝ) * 2 + (1 - 1 / 2) * (151 / 50)) / 2 = 251 / 200 ∧
      (251 / 200 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 151 / 50 / 2 ∧
      (1 / 2) * rx14W 2 (2 / 2) + (1 - 1 / 2) * rx14W (151 / 50) (3 / 2) <
        (1 / 2) * rx14W 2 (251 / 200) + (1 - 1 / 2) * rx14W (151 / 50) (251 / 200) := by
  norm_num [rx14W, rx14S]

/-- The expected two-part-tariff profit when two types (shares `x`, `1 − x`) face one tariff
`(A, p)` and the fringe at `p₀` (Review Exercise 14 (iii)). -/
noncomputable def rx14TP2 (x a₁ a₂ p₀ A p : ℝ) : ℝ :=
  x * rx14TP a₁ p₀ A p + (1 - x) * rx14TP a₂ p₀ A p

/-- A two-part tariff whose marginal price exceeds the fringe price earns at most `0`. -/
theorem rx14TP_le_zero_above {a p₀ A p : ℝ} (hp : p₀ < p) : rx14TP a p₀ A p ≤ 0 := by
  unfold rx14TP rx14Lin
  rw [min_eq_right hp.le]
  split_ifs with h1 h2
  · exact absurd h2 (not_le.2 hp)
  · linarith
  · exact le_rfl

/-- With a nonnegative fee and a marginal price in `[0, p₀]` the profit is nonnegative. -/
theorem rx14TP_nonneg {a p₀ A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq : q ≤ p₀) (ha : p₀ < a) :
    0 ≤ rx14TP a p₀ A q := by
  unfold rx14TP rx14Lin
  rw [min_eq_left hq]
  split_ifs with h1
  · nlinarith [mul_nonneg hq0 (show 0 ≤ a - q by linarith)]
  · exact le_rfl

/-- The profit from a participating type when `p ≤ p₀`. -/
theorem rx14TP_part {a p₀ A p : ℝ} (hp : p ≤ p₀) (h : rx14S a p₀ ≤ rx14S a p - A) :
    rx14TP a p₀ A p = A + p * (a - p) := by
  unfold rx14TP rx14Lin
  rw [min_eq_left hp]
  simp only [h, hp, ↓reduceIte]

/-- The profit from a non-participating type when `p ≤ p₀`. -/
theorem rx14TP_not_part {a p₀ A p : ℝ} (hp : p ≤ p₀) (h : ¬ rx14S a p₀ ≤ rx14S a p - A) :
    rx14TP a p₀ A p = 0 := by
  unfold rx14TP
  rw [min_eq_left hp]
  simp only [h, ↓reduceIte]

/-- If the low-demand type accepts a two-part tariff with `p ≤ p₀`, so does the high type. -/
theorem rx14_part_mono {a₁ a₂ p₀ A p : ℝ} (hp : p ≤ p₀) (h₁₂ : a₁ ≤ a₂)
    (h : rx14S a₁ p₀ ≤ rx14S a₁ p - A) : rx14S a₂ p₀ ≤ rx14S a₂ p - A := by
  unfold rx14S at *
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 h₁₂)]

/-- **Review Exercise 14 (iii)** (Tirole, p. 464), second-degree discrimination with the
fringe. Every two-part tariff whose marginal price exceeds the linear monopoly price
`min(ā/2, p₀)` is weakly beaten by a two-part tariff whose marginal price is at most that
price: the marginal price under a two-part tariff can be taken no higher than the monopoly
price under linear pricing. -/
theorem review_exercise_14_iii {a₁ a₂ p₀ x : ℝ} (hp₀ : 0 < p₀) (h₁ : p₀ < a₁) (h₁₂ : a₁ ≤ a₂)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (A p : ℝ)
    (hp : min ((x * a₁ + (1 - x) * a₂) / 2) p₀ < p) :
    ∃ A' p', p' ≤ min ((x * a₁ + (1 - x) * a₂) / 2) p₀ ∧
      rx14TP2 x a₁ a₂ p₀ A p ≤ rx14TP2 x a₁ a₂ p₀ A' p' := by
  have hā1 : a₁ ≤ x * a₁ + (1 - x) * a₂ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h₁₂)]
  have hpu0 : 0 < min ((x * a₁ + (1 - x) * a₂) / 2) p₀ := lt_min (by linarith) hp₀
  have hpup : min ((x * a₁ + (1 - x) * a₂) / 2) p₀ ≤ p₀ := min_le_right _ _
  have hfall : 0 ≤ rx14TP2 x a₁ a₂ p₀ 0 (min ((x * a₁ + (1 - x) * a₂) / 2) p₀) := by
    unfold rx14TP2
    exact add_nonneg (mul_nonneg hx0 (rx14TP_nonneg le_rfl hpu0.le hpup h₁))
      (mul_nonneg (sub_nonneg.2 hx1) (rx14TP_nonneg le_rfl hpu0.le hpup (by linarith)))
  by_cases hpp : p ≤ p₀
  swap
  · refine ⟨0, _, le_rfl, ?_⟩
    have e1 := rx14TP_le_zero_above (a := a₁) (A := A) (not_le.1 hpp)
    have e2 := rx14TP_le_zero_above (a := a₂) (A := A) (not_le.1 hpp)
    unfold rx14TP2 at hfall ⊢
    nlinarith [mul_nonneg hx0 (neg_nonneg.2 e1), mul_nonneg (sub_nonneg.2 hx1) (neg_nonneg.2 e2)]
  have hā2 : (x * a₁ + (1 - x) * a₂) / 2 < p₀ := by
    by_contra hc
    rw [min_eq_right (not_lt.1 hc)] at hp
    linarith
  have hpu : min ((x * a₁ + (1 - x) * a₂) / 2) p₀ = (x * a₁ + (1 - x) * a₂) / 2 :=
    min_eq_left hā2.le
  by_cases hP1 : rx14S a₁ p₀ ≤ rx14S a₁ p - A
  · have hP2 := rx14_part_mono hpp h₁₂ hP1
    refine ⟨rx14S a₁ ((x * a₁ + (1 - x) * a₂) / 2) - rx14S a₁ p₀,
      (x * a₁ + (1 - x) * a₂) / 2, hpu.ge, ?_⟩
    have q1 : rx14S a₁ p₀ ≤ rx14S a₁ ((x * a₁ + (1 - x) * a₂) / 2) -
        (rx14S a₁ ((x * a₁ + (1 - x) * a₂) / 2) - rx14S a₁ p₀) := by linarith
    have f1 := rx14TP_part (a := a₁) hā2.le q1
    have f2 := rx14TP_part (a := a₂) hā2.le (rx14_part_mono hā2.le h₁₂ q1)
    unfold rx14TP2
    rw [rx14TP_part hpp hP1, rx14TP_part hpp hP2, f1, f2]
    rw [hpu] at hp
    have key : 0 ≤ (p - (x * a₁ + (1 - x) * a₂) / 2) *
        ((p + (x * a₁ + (1 - x) * a₂) / 2) / 2 - (x * a₁ + (1 - x) * a₂ - a₁)) :=
      mul_nonneg (by linarith) (by linarith)
    unfold rx14S at hP1 ⊢
    nlinarith [key, hP1]
  · by_cases hP2 : rx14S a₂ p₀ ≤ rx14S a₂ p - A
    · refine ⟨rx14S a₂ 0 - rx14S a₂ p₀, 0, hpu0.le, ?_⟩
      have hA'' : 0 ≤ rx14S a₂ 0 - rx14S a₂ p₀ := by
        unfold rx14S; nlinarith [mul_pos hp₀ (show 0 < a₂ - p₀ by linarith)]
      have q2 : rx14S a₂ p₀ ≤ rx14S a₂ 0 - (rx14S a₂ 0 - rx14S a₂ p₀) := by linarith
      have f1 := rx14TP_nonneg (a := a₁) hA'' le_rfl hp₀.le h₁
      unfold rx14TP2
      rw [rx14TP_not_part hpp hP1, rx14TP_part hpp hP2, rx14TP_part hp₀.le q2]
      have hgap : A + p * (a₂ - p) ≤ rx14S a₂ 0 - rx14S a₂ p₀ + 0 * (a₂ - 0) := by
        unfold rx14S at hP2 ⊢; nlinarith [sq_nonneg p]
      nlinarith [mul_nonneg hx0 f1, mul_le_mul_of_nonneg_left hgap (sub_nonneg.2 hx1)]
    · refine ⟨0, _, le_rfl, ?_⟩
      unfold rx14TP2 at hfall ⊢
      rw [rx14TP_not_part hpp hP1, rx14TP_not_part hpp hP2]
      linarith

/-- **Review Exercise 14 (iii)** (Tirole, p. 464), the tariff serving both types. With the low
type's participation binding, `A = S₁(p) − S₁(p₀)`, the profit `S₁(p) − S₁(p₀) + p(ā − p)` is
maximised over `p ≤ p₀` at `min(ā − a₁, p₀)`, which lies at or below the linear monopoly price
`min(ā/2, p₀)` (and above marginal cost `0` when `a₁ < a₂`, `x < 1`). -/
theorem review_exercise_14_iii_both {a₁ a₂ p₀ x : ℝ} (h₁ : p₀ < a₁) :
    min (x * a₁ + (1 - x) * a₂ - a₁) p₀ ≤ min ((x * a₁ + (1 - x) * a₂) / 2) p₀ ∧
      ∀ p, p ≤ p₀ → rx14S a₁ p - rx14S a₁ p₀ + p * (x * a₁ + (1 - x) * a₂ - p) ≤
        rx14S a₁ (min (x * a₁ + (1 - x) * a₂ - a₁) p₀) - rx14S a₁ p₀ +
          min (x * a₁ + (1 - x) * a₂ - a₁) p₀ *
            (x * a₁ + (1 - x) * a₂ - min (x * a₁ + (1 - x) * a₂ - a₁) p₀) := by
  refine ⟨?_, fun p hp => ?_⟩
  · rcases le_total (x * a₁ + (1 - x) * a₂) (2 * a₁) with h | h
    · exact min_le_min (by linarith) le_rfl
    · rw [min_eq_right (show p₀ ≤ (x * a₁ + (1 - x) * a₂) / 2 by linarith)]
      exact min_le_right _ _
  · unfold rx14S
    rcases le_total (x * a₁ + (1 - x) * a₂ - a₁) p₀ with h | h
    · rw [min_eq_left h]; nlinarith [sq_nonneg (p - (x * a₁ + (1 - x) * a₂ - a₁))]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.2 hp)
        (show 0 ≤ x * a₁ + (1 - x) * a₂ - a₁ - (p₀ + p) / 2 by linarith)]

/-! ### Review Exercises 15 and 16 -/

/-- The franchisor's profit when it buys supplies at the market price `c`, resells them to its
franchisees at `w` and charges no franchise fee (Review Exercise 16): franchisees (shares `x`,
`1 − x`) have supply demands `max(0, A₁ − w)` and `max(0, A₂ − w)`. -/
def rx16Profit (x A₁ A₂ c w : ℝ) : ℝ := (w - c) * (x * rxDem A₁ 1 w + (1 - x) * rxDem A₂ 1 w)

/-- **Review Exercise 16 (iii)** (Tirole, pp. 464-465). With the tie-in and no franchise fee,
every profit-maximising price of the tied supplies exceeds the price `c` franchisees would have
paid third parties: the tie-in acts as a metering device. -/
theorem review_exercise_16_iii {x A₁ A₂ c w : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h₁ : c < A₁)
    (h₂ : c < A₂) (hopt : ∀ w', rx16Profit x A₁ A₂ c w' ≤ rx16Profit x A₁ A₂ c w) : c < w := by
  by_contra hw
  have hw' : w - c ≤ 0 := by linarith [not_lt.1 hw]
  have hm := lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)
  have hm1 := min_le_left (A₁ - c) (A₂ - c)
  have hm2 := min_le_right (A₁ - c) (A₂ - c)
  have hd1 : min (A₁ - c) (A₂ - c) / 2 ≤ rxDem A₁ 1 (c + min (A₁ - c) (A₂ - c) / 2) :=
    le_max_of_le_right (by linarith)
  have hd2 : min (A₁ - c) (A₂ - c) / 2 ≤ rxDem A₂ 1 (c + min (A₁ - c) (A₂ - c) / 2) :=
    le_max_of_le_right (by linarith)
  have hpos : 0 < rx16Profit x A₁ A₂ c (c + min (A₁ - c) (A₂ - c) / 2) := by
    unfold rx16Profit
    have hs : min (A₁ - c) (A₂ - c) / 2 ≤ x * rxDem A₁ 1 (c + min (A₁ - c) (A₂ - c) / 2) +
        (1 - x) * rxDem A₂ 1 (c + min (A₁ - c) (A₂ - c) / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hd1 hx0,
        mul_le_mul_of_nonneg_left hd2 (sub_nonneg.2 hx1)]
    nlinarith
  have hneg : rx16Profit x A₁ A₂ c w ≤ 0 := by
    unfold rx16Profit
    exact mul_nonpos_of_nonpos_of_nonneg hw' (add_nonneg (mul_nonneg hx0 (le_max_left _ _))
      (mul_nonneg (sub_nonneg.2 hx1) (le_max_left _ _)))
  linarith [hopt (c + min (A₁ - c) (A₂ - c) / 2)]

/-! ### Review Exercise 17 -/

/-- The demand of a Hotelling firm at an end of the unit segment charging `p` when its rival at
the other end charges `q` (Review Exercise 17): consumers buy from it iff it gives the lower
generalized cost (price plus `t` times distance; ties to it) and that cost is at most the gross
surplus `s`; they form the interval from its end to `min(x̂, (s − p)/t)`,
`x̂ = (q − p + t)/(2t)`, clamped to `[0, 1]`. -/
noncomputable def rxHotD (t s p q : ℝ) : ℝ :=
  max 0 (min 1 (min ((q - p + t) / (2 * t)) ((s - p) / t)))

/-- The clamped linear bound: `m · max(0, min(1, X)) ≤ K²/(4Δ)` whenever `XΔ = K − m`. -/
theorem rx_clamp_le {K Δ m X : ℝ} (hΔ : 0 < Δ) (hX : X * Δ = K - m) :
    m * max 0 (min 1 X) ≤ K ^ 2 / (4 * Δ) := by
  rw [le_div_iff₀ (by positivity)]
  have hM : 0 ≤ max 0 (min 1 X) := le_max_left _ _
  rcases le_total m 0 with hm | hm
  · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hm) hM) hΔ.le, sq_nonneg K]
  · rcases le_total X 0 with hX0 | hX0
    · rw [max_eq_left (le_trans (min_le_right _ _) hX0)]; nlinarith [sq_nonneg K]
    · have hMX : max 0 (min 1 X) ≤ X := max_le hX0 (min_le_right _ _)
      have e : m * X * (4 * Δ) = 4 * m * (K - m) := by rw [← hX]; ring
      have h1 : m * max 0 (min 1 X) * (4 * Δ) ≤ m * X * (4 * Δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMX hm) (by positivity)
      nlinarith [sq_nonneg (K - 2 * m)]

/-- **Review Exercise 17 (i)** (Tirole, p. 465). Under uniform pricing, with gross surplus
`s ≥ c + 3t/2`, both firms charging `c + t` is a Bertrand(-Nash) equilibrium: each serves half
the market, and no price earns a firm more than `t/2` against `c + t` (the game is symmetric,
so this inequality is also firm 2's). Consumers' generalized cost
`min(c + t + ty, c + t + t(1 − y))` then lies between `c + t` (at the ends) and `c + 3t/2` (in
the middle), and every consumer buys. -/
theorem review_exercise_17_i {c t s : ℝ} (ht : 0 < t) (hs : c + 3 * t / 2 ≤ s) :
    rxHotD t s (c + t) (c + t) = 1 / 2 ∧
      (∀ p, (p - c) * rxHotD t s p (c + t) ≤ (c + t - c) * rxHotD t s (c + t) (c + t)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, c + t ≤ min (c + t + t * y) (c + t + t * (1 - y)) ∧
        min (c + t + t * y) (c + t + t * (1 - y)) ≤ c + 3 * t / 2) ∧
      min (c + t + t * 0) (c + t + t * (1 - 0)) = c + t ∧
      min (c + t + t * (1 / 2)) (c + t + t * (1 - 1 / 2)) = c + 3 * t / 2 := by
  have hD : rxHotD t s (c + t) (c + t) = 1 / 2 := by
    unfold rxHotD
    have h1 : (c + t - (c + t) + t) / (2 * t) = 1 / 2 := by field_simp; ring
    have h2 : 1 / 2 ≤ (s - (c + t)) / t := by rw [le_div_iff₀ ht]; linarith
    rw [h1, min_eq_left h2, min_eq_right (by norm_num), max_eq_right (by norm_num)]
  refine ⟨hD, fun p => ?_, fun y hy => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hD]
    have hle : max 0 (min 1 (min ((c + t - p + t) / (2 * t)) ((s - p) / t))) ≤
        max 0 (min 1 ((c + t - p + t) / (2 * t))) :=
      max_le_max le_rfl (min_le_min le_rfl (min_le_left _ _))
    have hb := rx_clamp_le (K := 2 * t) (Δ := 2 * t) (m := p - c)
      (X := (c + t - p + t) / (2 * t)) (by positivity) (by field_simp; ring)
    have e : (2 * t) ^ 2 / (4 * (2 * t)) = t / 2 := by field_simp; ring
    rw [e] at hb
    unfold rxHotD
    rcases le_total p c with hpc | hpc
    · nlinarith [mul_nonneg (neg_nonneg.2 (sub_nonpos.2 hpc))
        (le_max_left 0 (min 1 (min ((c + t - p + t) / (2 * t)) ((s - p) / t))))]
    · nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hpc)]
  · obtain ⟨h0, h1⟩ := hy
    exact le_min (by nlinarith [mul_nonneg ht.le h0])
      (by nlinarith [mul_nonneg ht.le (sub_nonneg.2 h1)])
  · obtain ⟨h0, h1⟩ := hy
    rcases le_total y (1 / 2) with h | h
    · exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
    · exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_left (by linarith)]; ring

/-- Firm 1's payoff in the delivered-price game at one location (Review Exercise 17 (ii)):
the consumer buys from the cheaper firm if its price is at most `s`, ties going to the firm with
the lower delivery cost (to firm 1 if equal); `c₁`, `c₂` are the firms' costs of serving her. -/
noncomputable def rxLocU₁ (s c₁ c₂ P₁ P₂ : ℝ) : ℝ :=
  if (P₁ < P₂ ∨ (P₁ = P₂ ∧ c₁ ≤ c₂)) ∧ P₁ ≤ s then P₁ - c₁ else 0

/-- Firm 2's payoff in the delivered-price game at one location. -/
noncomputable def rxLocU₂ (s c₁ c₂ P₁ P₂ : ℝ) : ℝ :=
  if (P₂ < P₁ ∨ (P₂ = P₁ ∧ c₂ < c₁)) ∧ P₂ ≤ s then P₂ - c₂ else 0

/-- `(P₁, P₂)` is a Nash equilibrium of the delivered-price game at one location. -/
def RxLocNE (s c₁ c₂ P₁ P₂ : ℝ) : Prop :=
  (∀ P, rxLocU₁ s c₁ c₂ P P₂ ≤ rxLocU₁ s c₁ c₂ P₁ P₂) ∧
    ∀ P, rxLocU₂ s c₁ c₂ P₁ P ≤ rxLocU₂ s c₁ c₂ P₁ P₂

/-- Asymmetric Bertrand at one location: both firms quoting the higher delivery cost is an
equilibrium (the lower-cost firm serves the consumer). -/
theorem rx_loc_ne {s c₁ c₂ : ℝ} (hs : max c₁ c₂ ≤ s) :
    RxLocNE s c₁ c₂ (max c₁ c₂) (max c₁ c₂) := by
  have h1s : c₁ ≤ s := (le_max_left _ _).trans hs
  have h2s : c₂ ≤ s := (le_max_right _ _).trans hs
  rcases le_total c₁ c₂ with h | h
  · rw [max_eq_right h]
    have hR1 : rxLocU₁ s c₁ c₂ c₂ c₂ = c₂ - c₁ := by
      unfold rxLocU₁
      split_ifs with hc
      · rfl
      · exact absurd ⟨Or.inr ⟨rfl, h⟩, h2s⟩ hc
    have hR2 : rxLocU₂ s c₁ c₂ c₂ c₂ = 0 := by
      unfold rxLocU₂; split_ifs <;> ring
    refine ⟨fun P => ?_, fun P => ?_⟩
    · rw [hR1]; unfold rxLocU₁
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · linarith
    · rw [hR2]; unfold rxLocU₂
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · exact le_rfl
  · rw [max_eq_left h]
    have hR1 : rxLocU₁ s c₁ c₂ c₁ c₁ = 0 := by
      unfold rxLocU₁; split_ifs <;> ring
    have hR2 : rxLocU₂ s c₁ c₂ c₁ c₁ = c₁ - c₂ := by
      unfold rxLocU₂
      split_ifs with hc
      · rfl
      · have : ¬ c₂ < c₁ := fun h' => hc ⟨Or.inr ⟨rfl, h'⟩, h1s⟩
        linarith [not_lt.1 this]
    refine ⟨fun P => ?_, fun P => ?_⟩
    · rw [hR1]; unfold rxLocU₁
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · exact le_rfl
    · rw [hR2]; unfold rxLocU₂
      split_ifs with hc
      · rcases hc.1 with h' | ⟨h', -⟩ <;> linarith
      · linarith

/-- **Review Exercise 17 (ii)** (Tirole, p. 465). With delivered prices chosen location by
location (each location a separate market: third-degree discrimination, which with unit demands
would be perfect discrimination for a monopolist), at the consumer at `y ∈ [0, 1]` (costs
`c + ty` and `c + t(1 − y)`) both firms quoting the higher cost is a Bertrand equilibrium, and
the generalized cost it implies lies between `c + t/2` (attained at `y = 1/2`) and `c + t`
(attained at the ends); it never exceeds the uniform-pricing generalized cost of (i). -/
theorem review_exercise_17_ii {c t s : ℝ} (ht : 0 < t) (hs : c + t ≤ s) (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    RxLocNE s (c + t * y) (c + t * (1 - y)) (max (c + t * y) (c + t * (1 - y)))
        (max (c + t * y) (c + t * (1 - y))) ∧
      c + t / 2 ≤ max (c + t * y) (c + t * (1 - y)) ∧
      max (c + t * y) (c + t * (1 - y)) ≤ c + t ∧
      max (c + t * y) (c + t * (1 - y)) ≤ min (c + t + t * y) (c + t + t * (1 - y)) := by
  obtain ⟨h0, h1⟩ := hy
  have a1 : t * y ≤ t := by nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
  have a2 : t * (1 - y) ≤ t := by nlinarith [mul_nonneg ht.le h0]
  have a3 : 0 ≤ t * y := mul_nonneg ht.le h0
  have a4 : 0 ≤ t * (1 - y) := mul_nonneg ht.le (sub_nonneg.2 h1)
  refine ⟨rx_loc_ne (max_le (by linarith) (by linarith)), ?_, max_le (by linarith) (by linarith),
    le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))⟩
  rcases le_total y (1 / 2) with h | h
  · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])
  · exact le_max_of_le_left (by nlinarith [mul_le_mul_of_nonneg_left h ht.le])

/-- **Review Exercise 17 (ii)**, the bounds are attained (Tirole, p. 465): the generalized cost
is `c + t/2` in the middle and `c + t` at the ends. -/
theorem review_exercise_17_ii_bounds {c t : ℝ} (ht : 0 ≤ t) :
    max (c + t * (1 / 2)) (c + t * (1 - 1 / 2)) = c + t / 2 ∧
      max (c + t * 0) (c + t * (1 - 0)) = c + t := by
  refine ⟨?_, ?_⟩
  · rw [show c + t * (1 - 1 / 2) = c + t * (1 / 2) by ring, max_self]; ring
  · rw [max_eq_right (by linarith)]; ring

/-- **Review Exercise 17 (ii)**, comparison with monopoly (Tirole, p. 465; §3.2.3). A
monopolist at one end who can discriminate by location faces unit demand up to `s` at every
location `y`; its optimal delivered price there (`IsSpatialPrice` of §3.2.3) is `s`,
extracting all the surplus, whereas duopoly competition caps the delivered price at
`c + t ≤ s`. -/
theorem review_exercise_17_ii_monopoly {c t s y : ℝ} (hs : 0 < s) (hy : c + t * y ≤ s) :
    IsSpatialPrice (fun p => if p ≤ s then 1 else 0) c t y s := by
  refine ⟨hs, fun q _ => ?_⟩
  unfold spatialProfit
  simp only [le_refl, ↓reduceIte, mul_one]
  split_ifs <;> linarith

/-! ### Review Exercise 18 (vertical differentiation, Ch. 7 material) -/

/-- Demand for the low-quality good in the vertical-differentiation duopoly (Tirole, §7.5.1,
built here for Review Exercise 18): tastes `θ` uniform on `[L, L + 1]`, utility `θsᵢ − pᵢ`,
quality gap `Δ = s₂ − s₁ > 0`, covered market; consumers with `θ ≤ (p₂ − p₁)/Δ` buy good 1. -/
noncomputable def rxVD₁ (L Δ p₁ p₂ : ℝ) : ℝ := max 0 (min 1 ((p₂ - p₁) / Δ - L))

/-- Demand for the high-quality good: consumers with `θ ≥ (p₂ − p₁)/Δ`. -/
noncomputable def rxVD₂ (L Δ p₁ p₂ : ℝ) : ℝ := max 0 (min 1 (L + 1 - (p₂ - p₁) / Δ))

/-- **Review Exercise 18** (Tirole, p. 465), a model for Bresnahan's first finding. In the
vertical-differentiation duopoly with unit cost `c` and `0 ≤ L < 1` (that is, `θ̄ > 2θ̲`), the
prices `p₁ = c + (1 − L)Δ/3` and `p₂ = c + (2 + L)Δ/3` form a Bertrand-Nash equilibrium (each
is a best response against every price), with demands `(1 − L)/3`, `(2 + L)/3` and profits
`(1 − L)²Δ/9`, `(2 + L)²Δ/9`: the higher-quality firm has the strictly larger price-cost
margin, and both profits rise with the quality gap `Δ`. -/
theorem review_exercise_18 {L Δ c : ℝ} (hΔ : 0 < Δ) (hL0 : 0 ≤ L) (hL1 : L < 1) :
    rxVD₁ L Δ (c + (1 - L) * Δ / 3) (c + (2 + L) * Δ / 3) = (1 - L) / 3 ∧
      rxVD₂ L Δ (c + (1 - L) * Δ / 3) (c + (2 + L) * Δ / 3) = (2 + L) / 3 ∧
      (∀ p, (p - c) * rxVD₁ L Δ p (c + (2 + L) * Δ / 3) ≤ (1 - L) ^ 2 * Δ / 9) ∧
      (∀ p, (p - c) * rxVD₂ L Δ (c + (1 - L) * Δ / 3) p ≤ (2 + L) ^ 2 * Δ / 9) ∧
      (c + (1 - L) * Δ / 3 - c) * ((1 - L) / 3) = (1 - L) ^ 2 * Δ / 9 ∧
      (c + (2 + L) * Δ / 3 - c) * ((2 + L) / 3) = (2 + L) ^ 2 * Δ / 9 ∧
      c + (1 - L) * Δ / 3 - c < c + (2 + L) * Δ / 3 - c := by
  have e1 : (c + (2 + L) * Δ / 3 - (c + (1 - L) * Δ / 3)) / Δ - L = (1 - L) / 3 := by
    field_simp; ring
  have e2 : L + 1 - (c + (2 + L) * Δ / 3 - (c + (1 - L) * Δ / 3)) / Δ = (2 + L) / 3 := by
    field_simp; ring
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_, by ring, by ring, by nlinarith⟩
  · unfold rxVD₁; rw [e1, min_eq_right (by linarith), max_eq_right (by linarith)]
  · unfold rxVD₂; rw [e2, min_eq_right (by linarith), max_eq_right (by linarith)]
  · have hb := rx_clamp_le (K := (2 - 2 * L) * Δ / 3) (Δ := Δ) (m := p - c)
      (X := (c + (2 + L) * Δ / 3 - p) / Δ - L) hΔ (by field_simp; ring)
    have e : ((2 - 2 * L) * Δ / 3) ^ 2 / (4 * Δ) = (1 - L) ^ 2 * Δ / 9 := by field_simp; ring
    rw [e] at hb; exact hb
  · have hb := rx_clamp_le (K := (4 + 2 * L) * Δ / 3) (Δ := Δ) (m := p - c)
      (X := L + 1 - (p - (c + (1 - L) * Δ / 3)) / Δ) hΔ (by field_simp; ring)
    have e : ((4 + 2 * L) * Δ / 3) ^ 2 / (4 * Δ) = (2 + L) ^ 2 * Δ / 9 := by field_simp; ring
    rw [e] at hb; exact hb

end TIO.PriceDiscrimination

set_option linter.style.longLine false
#print axioms TIO.PriceDiscrimination.pd_integral_le_const
#print axioms TIO.PriceDiscrimination.pd_const_le_integral
#print axioms TIO.PriceDiscrimination.pd_gross_sub_le
#print axioms TIO.PriceDiscrimination.pd_gross_zero
#print axioms TIO.PriceDiscrimination.netSurplusAt
#print axioms TIO.PriceDiscrimination.netSurplusAt_eq
#print axioms TIO.PriceDiscrimination.twoPartTariff
#print axioms TIO.PriceDiscrimination.IsBestResponse
#print axioms TIO.PriceDiscrimination.tariffProfit
#print axioms TIO.PriceDiscrimination.socialSurplus
#print axioms TIO.PriceDiscrimination.twoPartTariff_at
#print axioms TIO.PriceDiscrimination.pd_twoPart_net_le
#print axioms TIO.PriceDiscrimination.pd_twoPart_bestResponse
#print axioms TIO.PriceDiscrimination.claim_3_1_a
#print axioms TIO.PriceDiscrimination.claim_3_1_g
#print axioms TIO.PriceDiscrimination.claim_3_1_h
#print axioms TIO.PriceDiscrimination.indivGross
#print axioms TIO.PriceDiscrimination.indivGross_eq
#print axioms TIO.PriceDiscrimination.IsCompetitiveOutcome
#print axioms TIO.PriceDiscrimination.isCompetitiveOutcome_example
#print axioms TIO.PriceDiscrimination.pd_identical_signs
#print axioms TIO.PriceDiscrimination.pd_identical_integrable
#print axioms TIO.PriceDiscrimination.pd_indiv_fee
#print axioms TIO.PriceDiscrimination.claim_3_1_b
#print axioms TIO.PriceDiscrimination.claim_3_1_c
#print axioms TIO.PriceDiscrimination.claim_3_1_d
#print axioms TIO.PriceDiscrimination.claim_3_1_e
#print axioms TIO.PriceDiscrimination.claim_3_1_f
#print axioms TIO.PriceDiscrimination.unitAggDemand
#print axioms TIO.PriceDiscrimination.postedPriceProfit
#print axioms TIO.PriceDiscrimination.postedPriceProfit_eq
#print axioms TIO.PriceDiscrimination.IsMenuOutcome
#print axioms TIO.PriceDiscrimination.isMenuOutcome_posted
#print axioms TIO.PriceDiscrimination.footnote_3_4
#print axioms TIO.PriceDiscrimination.claim_3_1_i
#print axioms TIO.PriceDiscrimination.epsGrossTariff
#print axioms TIO.PriceDiscrimination.exercise_3_1_i
#print axioms TIO.PriceDiscrimination.exercise_3_1_i_printed_counterexample
#print axioms TIO.PriceDiscrimination.residualInvDemand
#print axioms TIO.PriceDiscrimination.fringePayoff
#print axioms TIO.PriceDiscrimination.pd_residual_low
#print axioms TIO.PriceDiscrimination.pd_residual_high
#print axioms TIO.PriceDiscrimination.exercise_3_1_ii
#print axioms TIO.PriceDiscrimination.exercise_3_1_ii_gross
#print axioms TIO.PriceDiscrimination.multimarketProfit
#print axioms TIO.PriceDiscrimination.IsDiscriminatoryOptimum
#print axioms TIO.PriceDiscrimination.isDiscriminatoryOptimum_example
#print axioms TIO.PriceDiscrimination.multimarketProfit_update
#print axioms TIO.PriceDiscrimination.claim_3_2_1_a
#print axioms TIO.PriceDiscrimination.td_price_lt_of_elasticity_lt
#print axioms TIO.PriceDiscrimination.claim_3_2_1_b
#print axioms TIO.PriceDiscrimination.claim_3_2_2_a
#print axioms TIO.PriceDiscrimination.consSurplus
#print axioms TIO.PriceDiscrimination.consSurplus_sub
#print axioms TIO.PriceDiscrimination.consSurplus_antitone
#print axioms TIO.PriceDiscrimination.claim_3_2_2_c
#print axioms TIO.PriceDiscrimination.claim_3_2_2_d
#print axioms TIO.PriceDiscrimination.figure_3_2
#print axioms TIO.PriceDiscrimination.welfareCRS
#print axioms TIO.PriceDiscrimination.multimarketProfit_crs
#print axioms TIO.PriceDiscrimination.eq_3_1
#print axioms TIO.PriceDiscrimination.eq_3_2
#print axioms TIO.PriceDiscrimination.claim_3_2_2_e
#print axioms TIO.PriceDiscrimination.footnote_3_6_foc
#print axioms TIO.PriceDiscrimination.footnote_3_6
#print axioms TIO.PriceDiscrimination.td_price_le_of_margin_le
#print axioms TIO.PriceDiscrimination.claim_3_2_2_b
#print axioms TIO.PriceDiscrimination.claim_3_2_2_1_a
#print axioms TIO.PriceDiscrimination.claim_3_2_2_1_b
#print axioms TIO.PriceDiscrimination.footnote_3_8
#print axioms TIO.PriceDiscrimination.claim_3_2_2_1_c
#print axioms TIO.PriceDiscrimination.consSurplus_linear_sub
#print axioms TIO.PriceDiscrimination.td_linear_welfare_change
#print axioms TIO.PriceDiscrimination.claim_3_2_2_1_d
#print axioms TIO.PriceDiscrimination.claim_3_2_2_2_a
#print axioms TIO.PriceDiscrimination.claim_3_2_2_2_b
#print axioms TIO.PriceDiscrimination.footnote_3_9
#print axioms TIO.PriceDiscrimination.spatialProfit
#print axioms TIO.PriceDiscrimination.IsSpatialPrice
#print axioms TIO.PriceDiscrimination.claim_3_2_3_1_a
#print axioms TIO.PriceDiscrimination.claim_3_2_3_1_b
#print axioms TIO.PriceDiscrimination.sv_linear_max
#print axioms TIO.PriceDiscrimination.claim_3_2_3_1_c
#print axioms TIO.PriceDiscrimination.claim_3_2_3_1_d
#print axioms TIO.PriceDiscrimination.IsArbitrageProof
#print axioms TIO.PriceDiscrimination.claim_3_2_3_1_e
#print axioms TIO.PriceDiscrimination.fobProfit
#print axioms TIO.PriceDiscrimination.uniformFobProfit
#print axioms TIO.PriceDiscrimination.exercise_3_2_i
#print axioms TIO.PriceDiscrimination.uniformFobProfit_eq
#print axioms TIO.PriceDiscrimination.exercise_3_2_ii
#print axioms TIO.PriceDiscrimination.exercise_3_2_ii_cross
#print axioms TIO.PriceDiscrimination.exercise_3_2_iii_served
#print axioms TIO.PriceDiscrimination.fobProfit_continuous
#print axioms TIO.PriceDiscrimination.exercise_3_2_iii
#print axioms TIO.PriceDiscrimination.exercise_3_2_iii_hint
#print axioms TIO.PriceDiscrimination.claim_3_2_3_2_a
#print axioms TIO.PriceDiscrimination.claim_3_2_3_2_b
#print axioms TIO.PriceDiscrimination.claim_3_2_3_2_example
#print axioms TIO.PriceDiscrimination.typeNetSurplus
#print axioms TIO.PriceDiscrimination.IsTypeDemand
#print axioms TIO.PriceDiscrimination.typeSurplus
#print axioms TIO.PriceDiscrimination.twoTypeDemand
#print axioms TIO.PriceDiscrimination.twoTypeWelfare
#print axioms TIO.PriceDiscrimination.tt_surplus_nonneg
#print axioms TIO.PriceDiscrimination.tt_surplus_ge
#print axioms TIO.PriceDiscrimination.tt_surplus_le
#print axioms TIO.PriceDiscrimination.tt_demand_anti
#print axioms TIO.PriceDiscrimination.tt_demand_not_max_of_ne
#print axioms TIO.PriceDiscrimination.claim_3_3_1_a
#print axioms TIO.PriceDiscrimination.claim_3_3_1_b
#print axioms TIO.PriceDiscrimination.footnote_3_17
#print axioms TIO.PriceDiscrimination.claim_3_3_1_c
#print axioms TIO.PriceDiscrimination.quadV
#print axioms TIO.PriceDiscrimination.quadDemand
#print axioms TIO.PriceDiscrimination.quadDemandCut
#print axioms TIO.PriceDiscrimination.quadSurplus
#print axioms TIO.PriceDiscrimination.harmonicMean
#print axioms TIO.PriceDiscrimination.quadV_zero
#print axioms TIO.PriceDiscrimination.quadV_deriv
#print axioms TIO.PriceDiscrimination.quadV_differentiable
#print axioms TIO.PriceDiscrimination.quadV_pos
#print axioms TIO.PriceDiscrimination.quad_netSurplus_eq
#print axioms TIO.PriceDiscrimination.claim_3_3_1_d
#print axioms TIO.PriceDiscrimination.quad_isTypeDemand_zero
#print axioms TIO.PriceDiscrimination.quadDemandCut_isTypeDemand
#print axioms TIO.PriceDiscrimination.quadDemandCut_continuous
#print axioms TIO.PriceDiscrimination.claim_3_3_1_e
#print axioms TIO.PriceDiscrimination.claim_3_3_1_f
#print axioms TIO.PriceDiscrimination.figure_3_4
#print axioms TIO.PriceDiscrimination.claim_3_3_1_g
#print axioms TIO.PriceDiscrimination.harmonicMean_mem
#print axioms TIO.PriceDiscrimination.harmonicMean_pos
#print axioms TIO.PriceDiscrimination.harmonicMean_bounds
#print axioms TIO.PriceDiscrimination.harmonicMean_eq
#print axioms TIO.PriceDiscrimination.linearProfit
#print axioms TIO.PriceDiscrimination.twoPartProfit
#print axioms TIO.PriceDiscrimination.perfectDiscProfit
#print axioms TIO.PriceDiscrimination.quadLinearProfit
#print axioms TIO.PriceDiscrimination.linearPrice
#print axioms TIO.PriceDiscrimination.linearMonopolyProfit
#print axioms TIO.PriceDiscrimination.highOnlyProfit
#print axioms TIO.PriceDiscrimination.twoPartPrice
#print axioms TIO.PriceDiscrimination.serveBothThreshold
#print axioms TIO.PriceDiscrimination.claim_3_3_1_1_a
#print axioms TIO.PriceDiscrimination.claim_3_3_1_1_b
#print axioms TIO.PriceDiscrimination.claim_3_3_1_1_c
#print axioms TIO.PriceDiscrimination.claim_3_3_1_1_d
#print axioms TIO.PriceDiscrimination.footnote_3_18
#print axioms TIO.PriceDiscrimination.claim_3_3_1_1_e
#print axioms TIO.PriceDiscrimination.claim_3_3_1_1_f
#print axioms TIO.PriceDiscrimination.tpt_linear_eq
#print axioms TIO.PriceDiscrimination.claim_3_3_1_2_a
#print axioms TIO.PriceDiscrimination.claim_3_3_1_2_b
#print axioms TIO.PriceDiscrimination.tpt_lp_low
#print axioms TIO.PriceDiscrimination.tpt_lp_mid
#print axioms TIO.PriceDiscrimination.tpt_lp_high
#print axioms TIO.PriceDiscrimination.tpt_low_le_mid
#print axioms TIO.PriceDiscrimination.tpt_lp_le_max
#print axioms TIO.PriceDiscrimination.tpt_gap_eq
#print axioms TIO.PriceDiscrimination.exercise_3_3_i
#print axioms TIO.PriceDiscrimination.exercise_3_3_iv
#print axioms TIO.PriceDiscrimination.exercise_3_3_ii
#print axioms TIO.PriceDiscrimination.exercise_3_3_iii
#print axioms TIO.PriceDiscrimination.claim_3_3_1_2_c
#print axioms TIO.PriceDiscrimination.exercise_3_3_lambda_zero
#print axioms TIO.PriceDiscrimination.exercise_3_3_not_monotone
#print axioms TIO.PriceDiscrimination.claim_3_3_1_3_a
#print axioms TIO.PriceDiscrimination.claim_3_3_1_3_b
#print axioms TIO.PriceDiscrimination.claim_3_3_1_3_c
#print axioms TIO.PriceDiscrimination.tpt_twoPart_quad_eq
#print axioms TIO.PriceDiscrimination.tpt_twoPart_square
#print axioms TIO.PriceDiscrimination.tpt_quad_twoPart_max
#print axioms TIO.PriceDiscrimination.claim_3_3_1_3_d
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_a
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_c
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_b
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_d
#print axioms TIO.PriceDiscrimination.tpt_quadDemand_deriv
#print axioms TIO.PriceDiscrimination.tpt_quadSurplus_deriv
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_e
#print axioms TIO.PriceDiscrimination.tpt_example_deriv_at_monopoly
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_f
#print axioms TIO.PriceDiscrimination.tpt_example_deriv_at_cost
#print axioms TIO.PriceDiscrimination.footnote_3_19
#print axioms TIO.PriceDiscrimination.tpt_quad_welfare_eq
#print axioms TIO.PriceDiscrimination.claim_3_3_1_4_g
#print axioms TIO.PriceDiscrimination.exercise_3_4
#print axioms TIO.PriceDiscrimination.exercise_3_4_example
#print axioms TIO.PriceDiscrimination.exercise_3_4_example_high
#print axioms TIO.PriceDiscrimination.exercise_3_4_answer_counterexample
#print axioms TIO.PriceDiscrimination.tieInPayoff
#print axioms TIO.PriceDiscrimination.tieInProfit
#print axioms TIO.PriceDiscrimination.noTiePayoff
#print axioms TIO.PriceDiscrimination.noTieProfit
#print axioms TIO.PriceDiscrimination.noTieWelfare
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_a
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_b
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_c
#print axioms TIO.PriceDiscrimination.tiein_noTieProfit_values
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_d
#print axioms TIO.PriceDiscrimination.footnote_3_24
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_e
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_e_example
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_f
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_f_example
#print axioms TIO.PriceDiscrimination.footnote_3_26
#print axioms TIO.PriceDiscrimination.tiein_highOnly_le
#print axioms TIO.PriceDiscrimination.claim_3_3_1_5_g
#print axioms TIO.PriceDiscrimination.tiein_noTie_isMaxOn_iff
#print axioms TIO.PriceDiscrimination.exercise_3_5_i
#print axioms TIO.PriceDiscrimination.tiein_ex35_harmonicMean
#print axioms TIO.PriceDiscrimination.tiein_ex35_twoPart
#print axioms TIO.PriceDiscrimination.tiein_ex35_tieInWelfare
#print axioms TIO.PriceDiscrimination.exercise_3_5_ii
#print axioms TIO.PriceDiscrimination.exercise_3_5_ii_tiebreak
#print axioms TIO.PriceDiscrimination.exercise_3_5_answer_price
#print axioms TIO.PriceDiscrimination.ntUtil
#print axioms TIO.PriceDiscrimination.ntProfit
#print axioms TIO.PriceDiscrimination.NTFeasible
#print axioms TIO.PriceDiscrimination.IsNTOptimal
#print axioms TIO.PriceDiscrimination.ntHighTariff
#print axioms TIO.PriceDiscrimination.ntReduced
#print axioms TIO.PriceDiscrimination.IsNTReducedSolution
#print axioms TIO.PriceDiscrimination.ntVirtualTaste
#print axioms TIO.PriceDiscrimination.ntLowPrice
#print axioms TIO.PriceDiscrimination.ntC2Tariff
#print axioms TIO.PriceDiscrimination.nt_isTypeDemand_iff_ocArgmax
#print axioms TIO.PriceDiscrimination.nt_ic_sum
#print axioms TIO.PriceDiscrimination.nt_isTypeDemand_smul
#print axioms TIO.PriceDiscrimination.nt_demand_rescale
#print axioms TIO.PriceDiscrimination.nt_lt_of_not_demand
#print axioms TIO.PriceDiscrimination.nt_demand_foc
#print axioms TIO.PriceDiscrimination.nt_not_demand_of_taste_ne
#print axioms TIO.PriceDiscrimination.nt_lowObjective_eq
#print axioms TIO.PriceDiscrimination.nt_reduced_eq
#print axioms TIO.PriceDiscrimination.nt_reducedSolution_of
#print axioms TIO.PriceDiscrimination.nt_reduced_V_le
#print axioms TIO.PriceDiscrimination.eq_3_3
#print axioms TIO.PriceDiscrimination.eq_3_3_counterexample
#print axioms TIO.PriceDiscrimination.eq_3_4
#print axioms TIO.PriceDiscrimination.nt_profit_le_reduced
#print axioms TIO.PriceDiscrimination.nt_candidate_profit
#print axioms TIO.PriceDiscrimination.nt_candidate_feasible
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_a
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_b
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_c
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_d
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_e
#print axioms TIO.PriceDiscrimination.eq_3_5
#print axioms TIO.PriceDiscrimination.eq_3_5_foc
#print axioms TIO.PriceDiscrimination.eq_3_6
#print axioms TIO.PriceDiscrimination.eq_3_6_foc
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_f
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_g
#print axioms TIO.PriceDiscrimination.IsSubstituteValue
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_h
#print axioms TIO.PriceDiscrimination.footnote_3_46
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_i
#print axioms TIO.PriceDiscrimination.footnote_3_28
#print axioms TIO.PriceDiscrimination.footnote_3_28_single_crossing
#print axioms TIO.PriceDiscrimination.claim_3_3_2_a
#print axioms TIO.PriceDiscrimination.footnote_3_29
#print axioms TIO.PriceDiscrimination.claim_3_3_2_b
#print axioms TIO.PriceDiscrimination.claim_3_3_2_c
#print axioms TIO.PriceDiscrimination.claim_3_3_2_c_foc
#print axioms TIO.PriceDiscrimination.claim_3_3_2_d
#print axioms TIO.PriceDiscrimination.claim_3_3_2_e
#print axioms TIO.PriceDiscrimination.claim_3_3_2_f
#print axioms TIO.PriceDiscrimination.footnote_3_31
#print axioms TIO.PriceDiscrimination.claim_3_3_2_1_a
#print axioms TIO.PriceDiscrimination.claim_3_3_2_1_b
#print axioms TIO.PriceDiscrimination.claim_3_5_1_1_a_example
#print axioms TIO.PriceDiscrimination.nt_quad_optimum
#print axioms TIO.PriceDiscrimination.nt_quad_instance
#print axioms TIO.PriceDiscrimination.QualityCost
#print axioms TIO.PriceDiscrimination.QualityCost.mk
#print axioms TIO.PriceDiscrimination.QualityCost.cost
#print axioms TIO.PriceDiscrimination.QualityCost.inv
#print axioms TIO.PriceDiscrimination.QualityCost.cost_zero
#print axioms TIO.PriceDiscrimination.QualityCost.cost_strictMonoOn
#print axioms TIO.PriceDiscrimination.QualityCost.cost_convexOn
#print axioms TIO.PriceDiscrimination.QualityCost.inv_nonneg
#print axioms TIO.PriceDiscrimination.QualityCost.inv_cost
#print axioms TIO.PriceDiscrimination.QualityCost.cost_inv
#print axioms TIO.PriceDiscrimination.qdSquareCost
#print axioms TIO.PriceDiscrimination.qdUtil
#print axioms TIO.PriceDiscrimination.qdProfit
#print axioms TIO.PriceDiscrimination.QDFeasible
#print axioms TIO.PriceDiscrimination.IsQDOptimal
#print axioms TIO.PriceDiscrimination.qdReduced
#print axioms TIO.PriceDiscrimination.IsQDReducedSolution
#print axioms TIO.PriceDiscrimination.qd_cost_nonneg
#print axioms TIO.PriceDiscrimination.qd_cost_pos
#print axioms TIO.PriceDiscrimination.claim_3_3_3_a
#print axioms TIO.PriceDiscrimination.claim_3_3_3_b
#print axioms TIO.PriceDiscrimination.claim_3_3_3_c
#print axioms TIO.PriceDiscrimination.qd_isQDOptimal_iff
#print axioms TIO.PriceDiscrimination.qd_reducedSolution
#print axioms TIO.PriceDiscrimination.qd_social_iff
#print axioms TIO.PriceDiscrimination.claim_3_3_3_d
#print axioms TIO.PriceDiscrimination.footnote_3_33
#print axioms TIO.PriceDiscrimination.qd_square_instance
#print axioms TIO.PriceDiscrimination.claim_3_3_3_2_a
#print axioms TIO.PriceDiscrimination.claim_3_3_3_2_b
#print axioms TIO.PriceDiscrimination.csUtil
#print axioms TIO.PriceDiscrimination.footnote_3_36
#print axioms TIO.PriceDiscrimination.claim_3_3_3_2_c
#print axioms TIO.PriceDiscrimination.ncU
#print axioms TIO.PriceDiscrimination.NCIR
#print axioms TIO.PriceDiscrimination.NCIC
#print axioms TIO.PriceDiscrimination.ncProfit
#print axioms TIO.PriceDiscrimination.NCFeasible
#print axioms TIO.PriceDiscrimination.ncVirtualSurplus
#print axioms TIO.PriceDiscrimination.ncTariff
#print axioms TIO.PriceDiscrimination.eq_3_9
#print axioms TIO.PriceDiscrimination.nc_U_eq_ocU
#print axioms TIO.PriceDiscrimination.nc_profit_eq_ocPayoff
#print axioms TIO.PriceDiscrimination.nc_feasible_ocFeasible
#print axioms TIO.PriceDiscrimination.nc_virtualSurplus_eq
#print axioms TIO.PriceDiscrimination.nc_argmax_iff
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_a
#print axioms TIO.PriceDiscrimination.eq_3_8
#print axioms TIO.PriceDiscrimination.footnote_3_48
#print axioms TIO.PriceDiscrimination.nc_tariff_le_of_quantity_le
#print axioms TIO.PriceDiscrimination.footnote_3_48_tariff
#print axioms TIO.PriceDiscrimination.eq_3_10
#print axioms TIO.PriceDiscrimination.eq_3_11
#print axioms TIO.PriceDiscrimination.nc_U_convexOn
#print axioms TIO.PriceDiscrimination.eq_3_12
#print axioms TIO.PriceDiscrimination.eq_3_12_ae
#print axioms TIO.PriceDiscrimination.eq_3_13_iff
#print axioms TIO.PriceDiscrimination.eq_3_13
#print axioms TIO.PriceDiscrimination.nc_U_lo_eq_zero
#print axioms TIO.PriceDiscrimination.footnote_3_50
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_b
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_c
#print axioms TIO.PriceDiscrimination.footnote_3_51
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_d
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_d_necessity
#print axioms TIO.PriceDiscrimination.eq_3_14
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_e
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_f
#print axioms TIO.PriceDiscrimination.eq_3_15
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_g
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h_uniform
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_i
#print axioms TIO.PriceDiscrimination.footnote_3_52_cross
#print axioms TIO.PriceDiscrimination.footnote_3_52
#print axioms TIO.PriceDiscrimination.ncQuadQ
#print axioms TIO.PriceDiscrimination.ncQuadQ_continuous
#print axioms TIO.PriceDiscrimination.ncQuadQ_of_mem
#print axioms TIO.PriceDiscrimination.nc_quad_integral
#print axioms TIO.PriceDiscrimination.nc_quad_uniform_instance
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_j
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_k_price
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_k
#print axioms TIO.PriceDiscrimination.ts_tangent_le
#print axioms TIO.PriceDiscrimination.footnote_3_54
#print axioms TIO.PriceDiscrimination.ts_avg_strictAntiOn
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_l
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_m
#print axioms TIO.PriceDiscrimination.TPImplements
#print axioms TIO.PriceDiscrimination.tp_implements_instance
#print axioms TIO.PriceDiscrimination.footnote_3_56
#print axioms TIO.PriceDiscrimination.footnote_3_56_instance
#print axioms TIO.PriceDiscrimination.eq_3_14_prime
#print axioms TIO.PriceDiscrimination.premiaLow
#print axioms TIO.PriceDiscrimination.premiaHigh
#print axioms TIO.PriceDiscrimination.PremiaFeasible
#print axioms TIO.PriceDiscrimination.premiaProfit
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_n
#print axioms TIO.PriceDiscrimination.claim_3_5_1_3_a
#print axioms TIO.PriceDiscrimination.claim_3_5_1_3_b
#print axioms TIO.PriceDiscrimination.claim_3_5_1_3_c
#print axioms TIO.PriceDiscrimination.ex37V
#print axioms TIO.PriceDiscrimination.exercise_3_7_i
#print axioms TIO.PriceDiscrimination.exercise_3_7_i_cdf
#print axioms TIO.PriceDiscrimination.exercise_3_7_ii
#print axioms TIO.PriceDiscrimination.ex37dens
#print axioms TIO.PriceDiscrimination.ex37_integral
#print axioms TIO.PriceDiscrimination.ex37Density
#print axioms TIO.PriceDiscrimination.ex37Star
#print axioms TIO.PriceDiscrimination.ex37Q
#print axioms TIO.PriceDiscrimination.ex37Tariff
#print axioms TIO.PriceDiscrimination.Ex37Feasible
#print axioms TIO.PriceDiscrimination.ex37_ocFeasible
#print axioms TIO.PriceDiscrimination.ex37_profit_eq
#print axioms TIO.PriceDiscrimination.ex37_quad_max
#print axioms TIO.PriceDiscrimination.exercise_3_7_iii
#print axioms TIO.PriceDiscrimination.exercise_3_7_iii_discount
#print axioms TIO.PriceDiscrimination.hrExpCdf
#print axioms TIO.PriceDiscrimination.hrExpPdf
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h_exponential
#print axioms TIO.PriceDiscrimination.hrLogCdf
#print axioms TIO.PriceDiscrimination.hrLogPdf
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h_logistic
#print axioms TIO.PriceDiscrimination.hrParCdf
#print axioms TIO.PriceDiscrimination.hrParPdf
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h_pareto
#print axioms TIO.PriceDiscrimination.hr_normal_shift
#print axioms TIO.PriceDiscrimination.hrMills
#print axioms TIO.PriceDiscrimination.hr_mills_integrable
#print axioms TIO.PriceDiscrimination.hr_normal_tail
#print axioms TIO.PriceDiscrimination.hr_mills_pos_strictAnti
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h_normal
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_h_truncation
#print axioms TIO.PriceDiscrimination.gvU
#print axioms TIO.PriceDiscrimination.GVIC
#print axioms TIO.PriceDiscrimination.GVIR
#print axioms TIO.PriceDiscrimination.GVRegular
#print axioms TIO.PriceDiscrimination.GVFeasible
#print axioms TIO.PriceDiscrimination.gvVirtualSurplus
#print axioms TIO.PriceDiscrimination.gvTariff
#print axioms TIO.PriceDiscrimination.gv_continuousOn
#print axioms TIO.PriceDiscrimination.gv_ftc
#print axioms TIO.PriceDiscrimination.gv_increasing_differences
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_o_monotone
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_o
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_o_profit
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_p
#print axioms TIO.PriceDiscrimination.gv_regular_ex37
#print axioms TIO.PriceDiscrimination.gvEx37Q
#print axioms TIO.PriceDiscrimination.claim_3_5_1_2_p_instance
#print axioms TIO.PriceDiscrimination.BdBasket
#print axioms TIO.PriceDiscrimination.bdTariff
#print axioms TIO.PriceDiscrimination.bdCost
#print axioms TIO.PriceDiscrimination.BdOptimal
#print axioms TIO.PriceDiscrimination.bdPureAvail
#print axioms TIO.PriceDiscrimination.bdAllAvail
#print axioms TIO.PriceDiscrimination.bdUnb
#print axioms TIO.PriceDiscrimination.bdAdd
#print axioms TIO.PriceDiscrimination.bd_exists_optimal
#print axioms TIO.PriceDiscrimination.bd_mixed_dominates_pure_consumer
#print axioms TIO.PriceDiscrimination.footnote_3_60
#print axioms TIO.PriceDiscrimination.claim_3_5_2_b
#print axioms TIO.PriceDiscrimination.footnote_3_62
#print axioms TIO.PriceDiscrimination.bdV38
#print axioms TIO.PriceDiscrimination.bdV38_zero
#print axioms TIO.PriceDiscrimination.bdV38_one
#print axioms TIO.PriceDiscrimination.bdV38_two
#print axioms TIO.PriceDiscrimination.bdQ38
#print axioms TIO.PriceDiscrimination.exercise_3_8_i_bound
#print axioms TIO.PriceDiscrimination.exercise_3_8_pure_menu
#print axioms TIO.PriceDiscrimination.exercise_3_8_mixed_menu
#print axioms TIO.PriceDiscrimination.exercise_3_8_i
#print axioms TIO.PriceDiscrimination.exercise_3_8_i_optimal
#print axioms TIO.PriceDiscrimination.claim_3_5_2_a
#print axioms TIO.PriceDiscrimination.exercise_3_8_i_combining
#print axioms TIO.PriceDiscrimination.exercise_3_8_i_tie
#print axioms TIO.PriceDiscrimination.Bd38Size1Opt
#print axioms TIO.PriceDiscrimination.bd38Size1Profit
#print axioms TIO.PriceDiscrimination.Bd38Size2Opt
#print axioms TIO.PriceDiscrimination.bd38Size2Profit
#print axioms TIO.PriceDiscrimination.bd38_size1_opt_cases
#print axioms TIO.PriceDiscrimination.exercise_3_8_ii_size1_bound
#print axioms TIO.PriceDiscrimination.exercise_3_8_ii_size2_bound
#print axioms TIO.PriceDiscrimination.exercise_3_8_ii
#print axioms TIO.PriceDiscrimination.exercise_3_8_ii_hint
#print axioms TIO.PriceDiscrimination.bdSchMargin
#print axioms TIO.PriceDiscrimination.bdThr
#print axioms TIO.PriceDiscrimination.bd_sch_consumer
#print axioms TIO.PriceDiscrimination.claim_3_5_2_c
#print axioms TIO.PriceDiscrimination.footnote_3_64
#print axioms TIO.PriceDiscrimination.footnote_3_64_same
#print axioms TIO.PriceDiscrimination.footnote_3_64_counterexample
#print axioms TIO.PriceDiscrimination.footnote_3_64_correlated
#print axioms TIO.PriceDiscrimination.bd_unb_consumer
#print axioms TIO.PriceDiscrimination.exercise_3_10_film1
#print axioms TIO.PriceDiscrimination.exercise_3_10_hint_film2
#print axioms TIO.PriceDiscrimination.exercise_3_10_separate
#print axioms TIO.PriceDiscrimination.exercise_3_10
#print axioms TIO.PriceDiscrimination.exercise_3_10_strict
#print axioms TIO.PriceDiscrimination.exercise_3_10_upper
#print axioms TIO.PriceDiscrimination.InsUtility
#print axioms TIO.PriceDiscrimination.InsUtility.mk
#print axioms TIO.PriceDiscrimination.InsUtility.U
#print axioms TIO.PriceDiscrimination.InsUtility.dU
#print axioms TIO.PriceDiscrimination.InsUtility.mono
#print axioms TIO.PriceDiscrimination.InsUtility.concave
#print axioms TIO.PriceDiscrimination.InsUtility.deriv
#print axioms TIO.PriceDiscrimination.InsUtility.dU_pos
#print axioms TIO.PriceDiscrimination.insEU
#print axioms TIO.PriceDiscrimination.insProfit
#print axioms TIO.PriceDiscrimination.InsIR
#print axioms TIO.PriceDiscrimination.insCARA
#print axioms TIO.PriceDiscrimination.InsUtility.continuous
#print axioms TIO.PriceDiscrimination.ins_EU_full
#print axioms TIO.PriceDiscrimination.ins_jensen
#print axioms TIO.PriceDiscrimination.ins_jensen_strict
#print axioms TIO.PriceDiscrimination.ins_dU_strictAnti
#print axioms TIO.PriceDiscrimination.ins_tangent
#print axioms TIO.PriceDiscrimination.eq_3_16
#print axioms TIO.PriceDiscrimination.claim_3_5_3_a
#print axioms TIO.PriceDiscrimination.claim_3_5_3_b
#print axioms TIO.PriceDiscrimination.footnote_3_69
#print axioms TIO.PriceDiscrimination.claim_3_5_3_g
#print axioms TIO.PriceDiscrimination.insMRS
#print axioms TIO.PriceDiscrimination.claim_3_5_3_c
#print axioms TIO.PriceDiscrimination.ins_denom_pos
#print axioms TIO.PriceDiscrimination.eq_3_17
#print axioms TIO.PriceDiscrimination.claim_3_5_3_d
#print axioms TIO.PriceDiscrimination.claim_3_5_3_e
#print axioms TIO.PriceDiscrimination.InsFeasible
#print axioms TIO.PriceDiscrimination.insMenuProfit
#print axioms TIO.PriceDiscrimination.claim_3_5_3_f
#print axioms TIO.PriceDiscrimination.figure_3_8
#print axioms TIO.PriceDiscrimination.figure_3_8_isoprofit
#print axioms TIO.PriceDiscrimination.claim_3_5_3_h
#print axioms TIO.PriceDiscrimination.ins_EU_E
#print axioms TIO.PriceDiscrimination.ins_profit_mean
#print axioms TIO.PriceDiscrimination.ins_EU_sub
#print axioms TIO.PriceDiscrimination.ins_EU_E_le
#print axioms TIO.PriceDiscrimination.ins_EU_E_lt
#print axioms TIO.PriceDiscrimination.ins_EU_anti_p
#print axioms TIO.PriceDiscrimination.InsOptimal
#print axioms TIO.PriceDiscrimination.ins_improve_low_over
#print axioms TIO.PriceDiscrimination.ins_improve_high
#print axioms TIO.PriceDiscrimination.claim_3_5_3_i
#print axioms TIO.PriceDiscrimination.ins_eventually_pos
#print axioms TIO.PriceDiscrimination.ins_hasDerivAt_affine
#print axioms TIO.PriceDiscrimination.ins_EU_shift
#print axioms TIO.PriceDiscrimination.ins_improve_pool_dir
#print axioms TIO.PriceDiscrimination.ins_improve_pool
#print axioms TIO.PriceDiscrimination.claim_3_5_3_j
#print axioms TIO.PriceDiscrimination.claim_3_5_3_k
#print axioms TIO.PriceDiscrimination.ins_low_profit_bound
#print axioms TIO.PriceDiscrimination.ins_exclusion_bound
#print axioms TIO.PriceDiscrimination.figure_3_8_c
#print axioms TIO.PriceDiscrimination.figure_3_8_c_threshold
#print axioms TIO.PriceDiscrimination.ins_optimal_dichotomy
#print axioms TIO.PriceDiscrimination.ins_bounded
#print axioms TIO.PriceDiscrimination.ins_optimal_exists
#print axioms TIO.PriceDiscrimination.figure_3_8_d
#print axioms TIO.PriceDiscrimination.figure_3_8_d_threshold
#print axioms TIO.PriceDiscrimination.footnote_3_68
#print axioms TIO.PriceDiscrimination.figure_3_8_cd_instance
#print axioms TIO.PriceDiscrimination.rxDem
#print axioms TIO.PriceDiscrimination.rxLin
#print axioms TIO.PriceDiscrimination.rxLin_le
#print axioms TIO.PriceDiscrimination.rxLin_lt
#print axioms TIO.PriceDiscrimination.rxLin_at
#print axioms TIO.PriceDiscrimination.rxLin_mono
#print axioms TIO.PriceDiscrimination.rxLin_anti
#print axioms TIO.PriceDiscrimination.rx10Uniform
#print axioms TIO.PriceDiscrimination.review_exercise_10_i
#print axioms TIO.PriceDiscrimination.rx10Uniform_le
#print axioms TIO.PriceDiscrimination.rx10Dem
#print axioms TIO.PriceDiscrimination.review_exercise_10_ii
#print axioms TIO.PriceDiscrimination.rxWelfare
#print axioms TIO.PriceDiscrimination.review_exercise_10_iii
#print axioms TIO.PriceDiscrimination.review_exercise_10_iii_not_general
#print axioms TIO.PriceDiscrimination.rxIntProfit
#print axioms TIO.PriceDiscrimination.rx_int_high_le
#print axioms TIO.PriceDiscrimination.rx_int_low_eq
#print axioms TIO.PriceDiscrimination.review_exercise_10_iv
#print axioms TIO.PriceDiscrimination.RxEx11
#print axioms TIO.PriceDiscrimination.RxEx11.mk
#print axioms TIO.PriceDiscrimination.RxEx11.v₁
#print axioms TIO.PriceDiscrimination.RxEx11.v₂
#print axioms TIO.PriceDiscrimination.RxEx11.w₁
#print axioms TIO.PriceDiscrimination.RxEx11.w₂
#print axioms TIO.PriceDiscrimination.RxEx11.c
#print axioms TIO.PriceDiscrimination.RxEx11.α
#print axioms TIO.PriceDiscrimination.RxEx11.v₁_pos
#print axioms TIO.PriceDiscrimination.RxEx11.v₁_lt_w₁
#print axioms TIO.PriceDiscrimination.RxEx11.v₁_le_v₂
#print axioms TIO.PriceDiscrimination.RxEx11.v₂_lt_w₂
#print axioms TIO.PriceDiscrimination.RxEx11.gap₂
#print axioms TIO.PriceDiscrimination.RxEx11.gap₁
#print axioms TIO.PriceDiscrimination.RxEx11.low_share
#print axioms TIO.PriceDiscrimination.RxEx11.α_pos
#print axioms TIO.PriceDiscrimination.RxEx11.α_lt_one
#print axioms TIO.PriceDiscrimination.rxEx11Example
#print axioms TIO.PriceDiscrimination.rxSurplus
#print axioms TIO.PriceDiscrimination.rxNet
#print axioms TIO.PriceDiscrimination.rxRev
#print axioms TIO.PriceDiscrimination.RxBR
#print axioms TIO.PriceDiscrimination.rx11Profit
#print axioms TIO.PriceDiscrimination.review_exercise_11_i
#print axioms TIO.PriceDiscrimination.review_exercise_11_ii
#print axioms TIO.PriceDiscrimination.review_exercise_11_iii
#print axioms TIO.PriceDiscrimination.review_exercise_11_iv
#print axioms TIO.PriceDiscrimination.review_exercise_11_iv_beta_one
#print axioms TIO.PriceDiscrimination.rxTieNet
#print axioms TIO.PriceDiscrimination.rxTieRev
#print axioms TIO.PriceDiscrimination.rx11TieProfit
#print axioms TIO.PriceDiscrimination.review_exercise_11_v
#print axioms TIO.PriceDiscrimination.review_exercise_12_i
#print axioms TIO.PriceDiscrimination.review_exercise_12_i_strict
#print axioms TIO.PriceDiscrimination.rxElast
#print axioms TIO.PriceDiscrimination.review_exercise_12_ii
#print axioms TIO.PriceDiscrimination.review_exercise_12_iii
#print axioms TIO.PriceDiscrimination.rxRideU
#print axioms TIO.PriceDiscrimination.review_exercise_13_i_single
#print axioms TIO.PriceDiscrimination.review_exercise_13_i
#print axioms TIO.PriceDiscrimination.rx14S
#print axioms TIO.PriceDiscrimination.rx14Lin
#print axioms TIO.PriceDiscrimination.rx14TP
#print axioms TIO.PriceDiscrimination.rx14Lin_max
#print axioms TIO.PriceDiscrimination.review_exercise_14_i
#print axioms TIO.PriceDiscrimination.rx14W
#print axioms TIO.PriceDiscrimination.review_exercise_14_ii
#print axioms TIO.PriceDiscrimination.review_exercise_14_ii_uniform_lowers
#print axioms TIO.PriceDiscrimination.review_exercise_14_ii_output
#print axioms TIO.PriceDiscrimination.review_exercise_14_ii_welfare
#print axioms TIO.PriceDiscrimination.rx14TP2
#print axioms TIO.PriceDiscrimination.rx14TP_le_zero_above
#print axioms TIO.PriceDiscrimination.rx14TP_nonneg
#print axioms TIO.PriceDiscrimination.rx14TP_part
#print axioms TIO.PriceDiscrimination.rx14TP_not_part
#print axioms TIO.PriceDiscrimination.rx14_part_mono
#print axioms TIO.PriceDiscrimination.review_exercise_14_iii
#print axioms TIO.PriceDiscrimination.review_exercise_14_iii_both
#print axioms TIO.PriceDiscrimination.rx16Profit
#print axioms TIO.PriceDiscrimination.review_exercise_16_iii
#print axioms TIO.PriceDiscrimination.rxHotD
#print axioms TIO.PriceDiscrimination.rx_clamp_le
#print axioms TIO.PriceDiscrimination.review_exercise_17_i
#print axioms TIO.PriceDiscrimination.rxLocU₁
#print axioms TIO.PriceDiscrimination.rxLocU₂
#print axioms TIO.PriceDiscrimination.RxLocNE
#print axioms TIO.PriceDiscrimination.rx_loc_ne
#print axioms TIO.PriceDiscrimination.review_exercise_17_ii
#print axioms TIO.PriceDiscrimination.review_exercise_17_ii_bounds
#print axioms TIO.PriceDiscrimination.review_exercise_17_ii_monopoly
#print axioms TIO.PriceDiscrimination.rxVD₁
#print axioms TIO.PriceDiscrimination.rxVD₂
#print axioms TIO.PriceDiscrimination.review_exercise_18
