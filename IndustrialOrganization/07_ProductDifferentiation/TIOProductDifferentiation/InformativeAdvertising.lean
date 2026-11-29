/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Informative advertising: Butters' model

Tirole, *The Theory of Industrial Organization*, §7.3-§7.3.2.1, pp. 289-292.

Butters (1977): a homogeneous good with unit cost `c`, unit demands and gross surplus `s̄`; `N`
consumers, `s` ads sent at random, each reaching a given consumer with probability `1/N` and
quoting its sender's price; an ad costs `c'`, and `s̄ > c + c'`.

* `claim_7_3_a_prob`, `claim_7_3_a_bound`, `claim_7_3_a_tendsto`: the probability of receiving
  no ad is `(1 − 1/N)^s`, at most `e^{−s/N}`, and tends to `e^{−κ}` as `N → ∞` with `s/N = κ`.
  `claim_7_3_a`: in the exponential model `1 − Φ = e^{−s/N}` the cost of reaching `Φ` is
  `A(Φ) = c's = c'N ln(1/(1 − Φ))`, i.e. `c' ln(1/(1 − Φ))` per consumer;
  `claim_7_3_a_exact`: with the exact probability the cost is at most that;
  `claim_7_3_a_printed_approx`: the printed `=` is only approximate (`N = 2`, `Φ = 1/2`).
* `butters_no_ad_below`: an ad below `c + c'` loses money.
* `eq_7_12`, `claim_7_3_c`: the zero-profit condition `(p − c)x(p) = c'` on `[c + c', s̄]`
  forces `x(p) = c'/(p − c)`, so `x(c + c') = 1`; this acceptance probability is a decreasing
  "demand" in `(0, 1]`. `claim_7_3_c_recover`: in the exponential model the expected number of
  lower-priced ads per consumer is recovered from `x`.
* `claim_7_3_d`: `1 − Φ^c = x(s̄) = c'/(s̄ − c)`.
* `claim_7_3_e`: the planner's objective `Φ(s̄ − c) − c' ln(1/(1 − Φ))` has the unique global
  maximiser `Φ* = Φ^c` on `Φ < 1` (first-order condition `claim_7_3_e_foc`);
  `claim_7_3_e_incentive`: every ad's private incentive equals the planner's.
* `footnote_7_25`: the nonappropriability and business-stealing effects offset exactly.

Departures (see `docs/corrections.md`): the cost formula `A(Φ) = c'N ln(1/(1 − Φ))` holds in the
exponential approximation, and is an upper bound for the exact `(1 − 1/N)^s`; recovering the ad
distribution is done in the exponential model; Butters' existence result (any price in
`[c + c', s̄]` is advertised) is cited, not proved.
-/

namespace TIO.ProductDifferentiation

open Filter Topology

/-! ### Reaching consumers (p. 291) -/

/-- Probability that a given consumer receives none of `s` ads, each reaching him independently
with probability `1/N` (Tirole, p. 291): `1 − Φ = (1 − 1/N)^s`. -/
noncomputable def buttersNoAdProb (N : ℝ) (s : ℕ) : ℝ := (1 - 1 / N) ^ s

/-- Butters' social cost of reaching a fraction `Φ` of `N` consumers, `c'N ln(1/(1 − Φ))`. -/
noncomputable def buttersAdCost (c' N Φ : ℝ) : ℝ := c' * N * Real.log (1 / (1 - Φ))

/-- Butters' advertising cost per consumer, `c' ln(1/(1 − Φ))`. -/
noncomputable def buttersCostPerConsumer (c' Φ : ℝ) : ℝ := c' * Real.log (1 / (1 - Φ))

/-- **Claim** (Tirole, §7.3.2.1, p. 291). The probability of not getting any of `s` independent
ads is the product of the `s` probabilities `1 − 1/N`, i.e. `(1 − 1/N)^s`. -/
theorem claim_7_3_a_prob (N : ℝ) (s : ℕ) :
    ∏ _i ∈ Finset.range s, (1 - 1 / N) = buttersNoAdProb N s := by
  rw [Finset.prod_const, Finset.card_range]
  rfl

/-- **Claim** (Tirole, §7.3.2.1, p. 291). `(1 − 1/N)^s ≤ e^{−s/N}` for `N ≥ 1`: the exponential
expression over-states the probability of receiving no ad. -/
theorem claim_7_3_a_bound {N : ℝ} (hN : 1 ≤ N) (s : ℕ) :
    buttersNoAdProb N s ≤ Real.exp (-(s : ℝ) / N) := by
  have h0 : 0 ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hN
  have h1 : 1 - 1 / N ≤ Real.exp (-1 / N) := by
    have := Real.add_one_le_exp (-1 / N)
    rw [neg_div] at this ⊢; linarith
  unfold buttersNoAdProb
  calc (1 - 1 / N) ^ s ≤ Real.exp (-1 / N) ^ s := pow_le_pow_left₀ h0 h1 s
    _ = Real.exp (-(s : ℝ) / N) := by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Claim** (Tirole, §7.3.2.1, p. 291). `1 − Φ ≃ e^{−s/N}` for `N` large: with the ratio
`s/N = κ` held fixed, `(1 − 1/N)^{κN} → e^{−κ}` as `N → ∞`. -/
theorem claim_7_3_a_tendsto (κ : ℝ) :
    Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) ^ (κ * N)) atTop (𝓝 (Real.exp (-κ))) := by
  have hlim : Tendsto (fun N : ℕ => (1 + (-1) / (N : ℝ)) ^ (N : ℝ)) atTop
      (𝓝 (Real.exp (-1))) :=
    (Real.tendsto_one_add_div_rpow_exp (-1)).comp tendsto_natCast_atTop_atTop
  have h2 := hlim.rpow_const (p := κ) (Or.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul, neg_one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ 1 + (-1) / (N : ℝ) := by
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one (by linarith)]; exact hN'
  rw [← Real.rpow_mul h0, mul_comm, neg_div, ← sub_eq_add_neg]

/-- **Claim** (Tirole, §7.3.2.1, p. 291). In the exponential model `1 − Φ = e^{−s/N}`, the
social cost of reaching the fraction `Φ` is `A(Φ) = c's = c'N ln(1/(1 − Φ))`, and the cost per
consumer is `c' ln(1/(1 − Φ))`. -/
theorem claim_7_3_a {c' N s Φ : ℝ} (hN : 0 < N) (hΦ : 1 - Φ = Real.exp (-s / N)) :
    c' * s = buttersAdCost c' N Φ ∧ buttersAdCost c' N Φ / N = buttersCostPerConsumer c' Φ := by
  unfold buttersAdCost buttersCostPerConsumer
  refine ⟨?_, by field_simp⟩
  rw [hΦ, one_div, Real.log_inv, Real.log_exp]
  field_simp

/-- **Claim, exact version** (Tirole, §7.3.2.1, p. 291). With the exact probability
`(1 − 1/N)^s = 1 − Φ` (`N > 1`), the cost `c's` of reaching `Φ` is at most `c'N ln(1/(1 − Φ))`.
-/
theorem claim_7_3_a_exact {c' N : ℝ} {s : ℕ} {Φ : ℝ} (hc' : 0 ≤ c') (hN : 1 < N)
    (hΦ : buttersNoAdProb N s = 1 - Φ) : c' * s ≤ buttersAdCost c' N Φ := by
  have hNpos : 0 < N := by linarith
  have hb : 0 < 1 - 1 / N := by
    rw [sub_pos, div_lt_one hNpos]; exact hN
  have hlog : Real.log (1 - 1 / N) ≤ -(1 / N) := by
    have := Real.log_le_sub_one_of_pos hb; linarith
  have hl : Real.log (1 / (1 - Φ)) = -(s * Real.log (1 - 1 / N)) := by
    rw [one_div, Real.log_inv, ← hΦ, buttersNoAdProb, Real.log_pow]
  unfold buttersAdCost
  rw [hl]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have : (s : ℝ) / N ≤ -(s * Real.log (1 - 1 / N)) := by
    have := mul_le_mul_of_nonneg_left hlog hs
    rw [div_eq_mul_one_div]; linarith
  have h2 : (s : ℝ) ≤ N * -(s * Real.log (1 - 1 / N)) := by
    rw [div_le_iff₀ hNpos] at this; linarith
  calc c' * s ≤ c' * (N * -(s * Real.log (1 - 1 / N))) := mul_le_mul_of_nonneg_left h2 hc'
    _ = c' * N * -(s * Real.log (1 - 1 / N)) := by ring

/-- **Claim, printed equality only approximate** (Tirole, §7.3.2.1, p. 291). With `N = 2`
consumers and `s = 1` ad, exactly `Φ = 1/2` of the consumers are reached at cost `c'`, while
`c'N ln(1/(1 − Φ)) = 2c' ln 2 > c'`. -/
theorem claim_7_3_a_printed_approx {c' : ℝ} (hc' : 0 < c') :
    buttersNoAdProb 2 1 = 1 - 1 / 2 ∧ c' * (1 : ℕ) < buttersAdCost c' 2 (1 / 2) := by
  refine ⟨by norm_num [buttersNoAdProb], ?_⟩
  unfold buttersAdCost
  have h : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h]
  have := Real.log_two_gt_d9
  push_cast
  nlinarith

/-! ### The free-entry equilibrium (p. 291) -/

/-- Acceptance probability solving the zero-profit condition (7.12): `x(p) = c'/(p − c)`. -/
noncomputable def buttersAccept (c c' p : ℝ) : ℝ := c' / (p - c)

/-- Equilibrium fraction of consumers reached, `Φ^c = 1 − c'/(s̄ − c)` (Tirole, p. 291). -/
noncomputable def buttersPhiC (c c' sbar : ℝ) : ℝ := 1 - c' / (sbar - c)

/-- **Claim** (Tirole, §7.3.2.1, p. 291). Ads specifying prices below `c + c'` are not sent:
with any acceptance probability `x ∈ [0, 1]` such an ad makes a loss. -/
theorem butters_no_ad_below {c c' p x : ℝ} (hc' : 0 < c') (hp : p < c + c') (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : (p - c) * x - c' < 0 := by
  rcases le_or_gt c p with h | h
  · nlinarith
  · nlinarith

/-- **Equation (7.12)** (Tirole, §7.3.2.1, p. 291). If every ad price `p ∈ [c + c', s̄]` makes
zero expected profit, `(p − c)x(p) − c' = 0`, then `x(p) = c'/(p − c)` on `[c + c', s̄]`, and in
particular `x(c + c') = 1`. -/
theorem eq_7_12 {c c' sbar : ℝ} (hc' : 0 < c') (hs : c + c' ≤ sbar) (x : ℝ → ℝ)
    (hzero : ∀ p ∈ Set.Icc (c + c') sbar, (p - c) * x p - c' = 0) :
    (∀ p ∈ Set.Icc (c + c') sbar, x p = buttersAccept c c' p) ∧ x (c + c') = 1 := by
  have key : ∀ p ∈ Set.Icc (c + c') sbar, x p = buttersAccept c c' p := by
    intro p hp
    have hpc : 0 < p - c := by linarith [hp.1]
    unfold buttersAccept
    rw [eq_div_iff hpc.ne']
    linarith [hzero p hp]
  refine ⟨key, ?_⟩
  rw [key _ ⟨le_rfl, hs⟩, buttersAccept, add_sub_cancel_left, div_self hc'.ne']

/-- **Claim** (Tirole, §7.3.2.1, p. 291). The acceptance probability `x(p) = c'/(p − c)`
satisfies (7.12), lies in `(0, 1]` on `[c + c', s̄]`, equals `1` at `c + c'` and is strictly
decreasing (a downward-sloping "demand"). -/
theorem claim_7_3_c {c c' sbar : ℝ} (hc' : 0 < c') :
    (∀ p ∈ Set.Icc (c + c') sbar, (p - c) * buttersAccept c c' p - c' = 0) ∧
      (∀ p ∈ Set.Icc (c + c') sbar, 0 < buttersAccept c c' p ∧ buttersAccept c c' p ≤ 1) ∧
      buttersAccept c c' (c + c') = 1 ∧
      StrictAntiOn (buttersAccept c c') (Set.Icc (c + c') sbar) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, fun p hp q hq hpq => ?_⟩
  · have hpc : 0 < p - c := by linarith [hp.1]
    unfold buttersAccept; field_simp; ring
  · have hpc : 0 < p - c := by linarith [hp.1]
    unfold buttersAccept
    exact ⟨div_pos hc' hpc, by rw [div_le_one hpc]; linarith [hp.1]⟩
  · rw [buttersAccept, add_sub_cancel_left, div_self hc'.ne']
  · have hpc : 0 < p - c := by linarith [hp.1]
    unfold buttersAccept
    exact div_lt_div_of_pos_left hc' hpc (by linarith)

/-- **Claim** (Tirole, §7.3.2.1, p. 291). "One can recover the distribution of ads from `x(p)`",
in the exponential model: if `x(p) = e^{−σ(p)}`, `σ(p)` being the expected number of ads per
consumer quoting less than `p`, and (7.12) holds, then `σ(p) = ln((p − c)/c')`; so `σ` is
determined, vanishes at `c + c'` and is strictly increasing. -/
theorem claim_7_3_c_recover {c c' sbar : ℝ} (hc' : 0 < c') (hs : c + c' ≤ sbar)
    (x σ : ℝ → ℝ) (hzero : ∀ p ∈ Set.Icc (c + c') sbar, (p - c) * x p - c' = 0)
    (hσ : ∀ p ∈ Set.Icc (c + c') sbar, x p = Real.exp (-σ p)) :
    (∀ p ∈ Set.Icc (c + c') sbar, σ p = Real.log ((p - c) / c')) ∧ σ (c + c') = 0 ∧
      StrictMonoOn σ (Set.Icc (c + c') sbar) := by
  have key : ∀ p ∈ Set.Icc (c + c') sbar, σ p = Real.log ((p - c) / c') := by
    intro p hp
    have hx := (eq_7_12 hc' hs x hzero).1 p hp
    rw [hσ p hp, buttersAccept] at hx
    have := congrArg Real.log hx
    rw [Real.log_exp, Real.log_div hc'.ne' (by linarith [hp.1] : p - c ≠ 0)] at this
    rw [Real.log_div (by linarith [hp.1] : p - c ≠ 0) hc'.ne']
    linarith
  refine ⟨key, ?_, fun p hp q hq hpq => ?_⟩
  · rw [key _ ⟨le_rfl, hs⟩, add_sub_cancel_left, div_self hc'.ne', Real.log_one]
  · rw [key p hp, key q hq]
    have hpc : 0 < p - c := by linarith [hp.1]
    exact Real.log_lt_log (div_pos hpc hc') (div_lt_div_of_pos_right (by linarith) hc')

/-- **Claim** (Tirole, §7.3.2.1, p. 291). An ad at `s̄` triggers a sale only if it is the only
ad received, so `1 − Φ^c = x(s̄)`; by (7.12), `1 − Φ^c = c'/(s̄ − c)`. With `s̄ > c + c'` this
`Φ^c` lies in `(0, 1)`. -/
theorem claim_7_3_d {c c' sbar Φ : ℝ} (hc' : 0 < c') (hs : c + c' < sbar) (x : ℝ → ℝ)
    (hzero : ∀ p ∈ Set.Icc (c + c') sbar, (p - c) * x p - c' = 0) (hΦ : 1 - Φ = x sbar) :
    1 - Φ = c' / (sbar - c) ∧ Φ = buttersPhiC c c' sbar ∧
      0 < buttersPhiC c c' sbar ∧ buttersPhiC c c' sbar < 1 := by
  have h := (eq_7_12 hc' hs.le x hzero).1 sbar ⟨hs.le, le_rfl⟩
  have hsc : 0 < sbar - c := by linarith
  have h' : x sbar = c' / (sbar - c) := h
  refine ⟨by rw [hΦ, h'], by unfold buttersPhiC; linarith, ?_, ?_⟩
  · unfold buttersPhiC
    rw [sub_pos, div_lt_one hsc]; linarith
  · unfold buttersPhiC
    have := div_pos hc' hsc; linarith

/-! ### Welfare (p. 291) -/

/-- The planner's objective `Φ(s̄ − c) − c' ln(1/(1 − Φ))` (Tirole, p. 291). -/
noncomputable def buttersWelfare (c c' sbar Φ : ℝ) : ℝ :=
  Φ * (sbar - c) - c' * Real.log (1 / (1 - Φ))

/-- **Claim, first-order condition** (Tirole, §7.3.2.1, p. 291). For `Φ < 1` the derivative of
the planner's objective is `s̄ − c − c'/(1 − Φ)`, which vanishes exactly at `Φ^c`. -/
theorem claim_7_3_e_foc {c c' sbar Φ : ℝ} (hc' : 0 < c') (hs : c + c' < sbar) (hΦ : Φ < 1) :
    HasDerivAt (buttersWelfare c c' sbar) (sbar - c - c' / (1 - Φ)) Φ ∧
      (sbar - c - c' / (1 - Φ) = 0 ↔ Φ = buttersPhiC c c' sbar) := by
  have hu : 0 < 1 - Φ := by linarith
  have hsc : 0 < sbar - c := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) Φ := by
      simpa using (hasDerivAt_id Φ).const_sub 1
    have h2 := (h1.log hu.ne')
    have h3 : HasDerivAt (fun y : ℝ => y * (sbar - c)) (sbar - c) Φ := by
      simpa using (hasDerivAt_id Φ).mul_const (sbar - c)
    have h4 := h3.add (h2.const_mul c')
    have e : buttersWelfare c c' sbar =
        (fun y => y * (sbar - c)) + fun y => c' * Real.log (1 - y) := by
      funext y; unfold buttersWelfare; rw [one_div, Real.log_inv]; simp only [Pi.add_apply]; ring
    rw [e]
    convert h4 using 1
    field_simp
    ring
  · unfold buttersPhiC
    constructor
    · intro h
      have : c' / (1 - Φ) = sbar - c := by linarith
      rw [div_eq_iff hu.ne'] at this
      field_simp
      linarith
    · intro h
      rw [h, sub_sub_cancel]
      field_simp
      ring

/-- **Claim** (Tirole, §7.3.2.1, p. 291). "The monopolistically competitive level of advertising
is socially optimal": `Φ^c` is the unique global maximiser of the planner's objective over all
`Φ < 1` (in particular over `[0, 1)`). -/
theorem claim_7_3_e {c c' sbar : ℝ} (hc' : 0 < c') (hs : c + c' < sbar) :
    buttersPhiC c c' sbar < 1 ∧ ∀ Φ < 1, Φ ≠ buttersPhiC c c' sbar →
      buttersWelfare c c' sbar Φ < buttersWelfare c c' sbar (buttersPhiC c c' sbar) := by
  have hsc : 0 < sbar - c := by linarith
  have huc : 0 < c' / (sbar - c) := div_pos hc' hsc
  refine ⟨by unfold buttersPhiC; linarith, fun Φ hΦ hne => ?_⟩
  have hu : 0 < 1 - Φ := by linarith
  set k := sbar - c with hk
  set uc := c' / k with huc_def
  have hkuc : k * uc = c' := by rw [huc_def]; field_simp
  have hy : 0 < (1 - Φ) / uc := div_pos hu huc
  have hy1 : (1 - Φ) / uc ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq huc.ne'] at h
    exact hne (by unfold buttersPhiC; rw [← hk, ← huc_def]; linarith)
  have hlt := Real.log_lt_sub_one_of_pos hy hy1
  rw [Real.log_div hu.ne' huc.ne'] at hlt
  have hW : ∀ y, y < 1 → buttersWelfare c c' sbar y = y * k + c' * Real.log (1 - y) := by
    intro y _; unfold buttersWelfare; rw [one_div, Real.log_inv, ← hk]; ring
  have hΦc : buttersPhiC c c' sbar = 1 - uc := by unfold buttersPhiC; rw [← hk, ← huc_def]
  rw [hW Φ hΦ, hW _ (by rw [hΦc]; linarith), hΦc, sub_sub_cancel]
  have key : c' * ((1 - Φ) / uc - 1) = k * (1 - Φ) - c' := by
    rw [← hkuc]; field_simp
  have := mul_lt_mul_of_pos_left hlt hc'
  nlinarith

/-- **Claim, intuition** (Tirole, §7.3.2.1, p. 291). By the zero-profit condition the private
incentive `(p − c)x(p)` to send an ad is the same for every `p ∈ [c + c', s̄]` and equals the
planner's gain `(s̄ − c)(1 − Φ^c)` from an ad, which creates surplus `s̄ − c` only if the
consumer receives no other ad. -/
theorem claim_7_3_e_incentive {c c' sbar : ℝ} (hc' : 0 < c') (hs : c + c' < sbar) :
    ∀ p ∈ Set.Icc (c + c') sbar,
      (p - c) * buttersAccept c c' p = (sbar - c) * (1 - buttersPhiC c c' sbar) := by
  intro p hp
  have hpc : 0 < p - c := by linarith [hp.1]
  have hsc : 0 < sbar - c := by linarith
  unfold buttersAccept buttersPhiC
  field_simp
  ring

/-- **Footnote 25** (Tirole, p. 291). For `p ∈ [c + c', s̄)` the private incentive decomposes
into two effects: the margin `p − c` falls short of the social surplus `s̄ − c`
(nonappropriability), and the acceptance probability `x(p)` exceeds the socially relevant
`1 − Φ^c` (business stealing, `x(p) − (1 − Φ^c) > 0` being the probability of diverting the
consumer from another firm). The two effects offset exactly:
`(s̄ − p)x(p) = (s̄ − c)(x(p) − (1 − Φ^c))`. -/
theorem footnote_7_25 {c c' sbar : ℝ} (hc' : 0 < c') (hs : c + c' < sbar) :
    ∀ p ∈ Set.Ico (c + c') sbar,
      p - c < sbar - c ∧ 1 - buttersPhiC c c' sbar < buttersAccept c c' p ∧
        (sbar - p) * buttersAccept c c' p =
          (sbar - c) * (buttersAccept c c' p - (1 - buttersPhiC c c' sbar)) := by
  intro p hp
  have hpc : 0 < p - c := by linarith [hp.1]
  have hsc : 0 < sbar - c := by linarith
  refine ⟨by linarith [hp.2], ?_, ?_⟩
  · unfold buttersAccept buttersPhiC
    rw [sub_sub_cancel]
    exact div_lt_div_of_pos_left hc' hpc (by linarith [hp.2])
  · unfold buttersAccept buttersPhiC
    field_simp
    ring

end TIO.ProductDifferentiation
