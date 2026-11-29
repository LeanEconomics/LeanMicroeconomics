/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
