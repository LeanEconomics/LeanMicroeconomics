/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.RetailCompetition
import TIOPriceDiscrimination.ThirdDegree

/-!
# Welfare analysis of retail competition and exclusive territories

Tirole, §4.6.1.3 "Welfare Analysis", pp. 191-193 (to the start of §4.6.2), with footnotes 43-48.

**Model.** The finite-state model of `RetailCompetition` (`RCDist`, `rcRetailerProfit`,
`rcManufacturerProfit`, the participation constraint (4.6) `IsRCParticipating` and its infinite
risk aversion form `IsRCParticipatingMin`) with linear demand `D(p, d) = d − p`. Consumer net
surplus is `S(p, d) = (d − p)²/2` (`rwSurplus`), aggregate welfare is expected surplus plus the
manufacturer's expected profit (`rwAggWelfare`). Under competition the retail price is
`p_w + γ` (`rwCompPrices`); under exclusive territories each retailer charges
`(d + p_w + γ)/2` (`rwTerrPrices`, fn 47). The manufacturer chooses the two-part tariff
optimally subject to an acceptance criterion `acc` on the retailers' random profit:
`IsRWCompOptimal`, `IsRWTerrOptimal` (exclusive territories with positive sales in every state),
`IsRWRPMOptimal` (resale price maintenance, fn 48).

**Results.**
* `claim_4_6_1_surplus`: `∫_p^d (d − u) du = (d − p)²/2`, Ch 3's `consSurplus`;
  `claim_4_6_1_surplus_misprint`: the printed `∫_p^∞ (d − u) du` is not integrable (Lean's
  `consumerSurplusAt` gives `0`); `claim_4_6_1_surplus_truncated`: with demand `max(d − u, 0)`
  the printed integral is `(d − p)²/2`.
* `claim_4_6_1_j`: `E S = [(dᵉ − pᵉ)² + var(d − p)]/2`; `claim_4_6_1_j_mono`.
* `claim_4_6_1_variance`: consumption variance `var(d − γ)` under competition, a quarter of it
  under exclusive territories.
* `claim_4_6_1_welfare`: aggregate welfare is expected total surplus less the retailers'
  expected profit (zero for risk-neutral retailers at their reservation utility).
* `footnote_4_46`: under competition the fee is zero and `p_w`, `p_w + γᵉ` depend only on the
  means; `footnote_4_47`, `footnote_4_47_choice`: the exclusive-territory price and its slopes.
* `claim_4_6_1_k_wholesale`: under exclusive territories the optimal `p_w ≥ c` for every concave
  `U` (and under infinite risk aversion); `claim_4_6_1_k`: the average exclusive-territory price
  exceeds the competitive one by `(p_w − c)/2 ≥ 0`; `claim_4_6_1_k_riskNeutral` (`p_w = c`),
  `claim_4_6_1_k_strict_min` (infinite risk aversion and uncertainty: `p_w > c`).
* Proposition 2 (`claim_4_6_1_prop2`, alias `rw_proposition_2`; `claim_4_6_1_prop2_min`): for
  every concave strictly increasing `U` (and for infinite risk aversion), expected consumer
  surplus and aggregate welfare are weakly higher under competition, strictly when
  `var(d − γ) > 0`; `rw_prop2_core` is the version for an abstract acceptance criterion.
  `claim_4_6_1_prop2_planner`: an instance where the manufacturer prefers exclusive territories
  but welfare is higher under competition. Instances of the hypothesis bundles:
  `claim_4_6_1_prop2_instance`, `claim_4_6_1_k_strict_min_instance`,
  `rw_terr_optimal_riskNeutral`, `rw_comp_optimal_of`, `rw_rpm_optimal_riskNeutral`.
* Footnote 48 (RPM), risk-neutral retailers: `footnote_4_48_welfare` (welfare higher under
  competition by `var γ/2`), `footnote_4_48_surplus` (surplus higher iff
  `var(d − γ) ≥ var d`), `footnote_4_48_counterexample` (correlated `d`, `γ`: surplus higher
  under RPM).
* `claim_4_6_1_l`: Whinston's analogy: with risk-neutral retailers and demand shocks only,
  exclusive territories are Ch 3's third-degree discrimination and competition its uniform
  price, so Proposition 2 is `claim_3_2_2_1_d` (Robinson-Schmalensee).

**Departures.** Finite state space; demand `d − p` without truncation (the formulas are the true
demand where quantities are nonnegative); exclusive territories require positive sales
`p_w < d − γ` in every state and integrated sales `c < d − γ`. Proposition 2 is proved for the
optimal arrangements (Tirole cites the proof). Strict `p_w > c` is proved for smooth `U`
(differentiable, `U'` strictly decreasing and positive) with `var(d − γ) > 0`
(`claim_4_6_1_k_strict_improve`, `claim_4_6_1_k_strict`, CARA instance
`claim_4_6_1_k_strict_instance`). Footnote 48's consumer-surplus claim is false in general; its
welfare claim is proved for risk-neutral retailers, for risk-averse retailers whenever the RPM
price is not in `(p* − (E(d − γ) − c), p*)` (`footnote_4_48_welfare_gap`,
`footnote_4_48_welfare_concave`) and with demand uncertainty only
(`footnote_4_48_welfare_demandOnly`); the general risk-averse case is OPEN.
-/

namespace TIO.VerticalControl

variable {Ω : Type*} [Fintype Ω]

/-! ### Linear demand and consumer surplus -/

/-- Net consumer surplus `S(p, d) = (d − p)²/2` for linear demand `q = D(p, d) = d − p`
(Tirole, §4.6.1.3, p. 191). -/
noncomputable def rwSurplus (p d : ℝ) : ℝ := (d - p) ^ 2 / 2

/-- **Claim** (Tirole, §4.6.1.3, p. 191). For `D(p, d) = d − p` the net surplus
`∫_p^d (d − u) du` is `(d − p)²/2`; this is Ch 3's `consSurplus` with choke price `d`. -/
theorem claim_4_6_1_surplus (p d : ℝ) :
    ∫ u in p..d, (d - u) = rwSurplus p d ∧
      PriceDiscrimination.consSurplus (fun u => d - u) d p = rwSurplus p d := by
  have h := PriceDiscrimination.consSurplus_linear_sub d 1 d p d
  have h0 : PriceDiscrimination.consSurplus (fun x => d - 1 * x) d d = 0 :=
    intervalIntegral.integral_same
  simp only [one_mul] at h h0
  have e : PriceDiscrimination.consSurplus (fun u => d - u) d p = rwSurplus p d := by
    rw [rwSurplus]
    linarith [h, h0]
  exact ⟨e, e⟩

/-- **Misprint** (Tirole, §4.6.1.3, p. 191). The printed `∫_p^∞ (d − u) du` diverges: the
integrand is not integrable on `(p, ∞)`, and Lean's `consumerSurplusAt` (`∫_{(p,∞)}`) of the
untruncated demand is `0`, not `(d − p)²/2`. -/
theorem claim_4_6_1_surplus_misprint (p d : ℝ) :
    ¬ MeasureTheory.IntegrableOn (fun u => d - u) (Set.Ioi p) ∧
      consumerSurplusAt (fun u => d - u) p = 0 := by
  have hn : ¬ MeasureTheory.IntegrableOn (fun u => d - u) (Set.Ioi p) := by
    intro h
    set q := max p d + 1
    have hq : Set.Ioi q ⊆ Set.Ioi p := Set.Ioi_subset_Ioi (by
      have := le_max_left p d
      linarith)
    have h1 : MeasureTheory.IntegrableOn (fun u => d - u) (Set.Ioi q) := h.mono_set hq
    have h2 : MeasureTheory.IntegrableOn (fun _ => (1 : ℝ)) (Set.Ioi q) := by
      refine MeasureTheory.Integrable.mono' h1.norm
        MeasureTheory.aestronglyMeasurable_const ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have hu' : q < u := hu
      have := le_max_right p d
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_sub_comm,
        abs_of_pos (by linarith)]
      linarith
    rw [MeasureTheory.integrableOn_const_iff] at h2
    rcases h2 with h2 | h2
    · simp at h2
    · rw [Real.volume_Ioi] at h2
      exact lt_irrefl _ h2
  exact ⟨hn, MeasureTheory.integral_undef hn⟩

/-- **Misprint, corrected reading** (Tirole, §4.6.1.3, p. 191). With the demand truncated at
zero, `max(d − u, 0)`, the printed `∫_p^∞` is `(d − p)²/2` for `p ≤ d`. -/
theorem claim_4_6_1_surplus_truncated {p d : ℝ} (hpd : p ≤ d) :
    consumerSurplusAt (fun u => max (d - u) 0) p = rwSurplus p d := by
  have hcont : Continuous (fun u : ℝ => max (d - u) 0) := by fun_prop
  have hsplit : Set.Ioi p = Set.Ioc p d ∪ Set.Ioi d := (Set.Ioc_union_Ioi_eq_Ioi hpd).symm
  have hdis : Disjoint (Set.Ioc p d) (Set.Ioi d) := Set.Ioc_disjoint_Ioi le_rfl
  have hint1 : MeasureTheory.IntegrableOn (fun u : ℝ => max (d - u) 0) (Set.Ioc p d) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn (fun u : ℝ => max (d - u) 0) (Set.Ioi d) := by
    have h0 : Set.EqOn (fun u : ℝ => max (d - u) 0) (fun _ => (0 : ℝ)) (Set.Ioi d) :=
      fun u hu => max_eq_right (by have : d < u := hu; linarith)
    exact (MeasureTheory.integrableOn_congr_fun h0 measurableSet_Ioi).2
      (MeasureTheory.integrableOn_zero)
  have hz : ∫ u in Set.Ioi d, max (d - u) 0 = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun u hu =>
      max_eq_right (by have : d < u := hu; linarith))
  have hc : ∫ u in Set.Ioc p d, max (d - u) 0 = ∫ u in Set.Ioc p d, (d - u) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      (fun u hu => max_eq_left (by linarith [hu.2]))
  unfold consumerSurplusAt
  rw [hsplit, MeasureTheory.setIntegral_union hdis measurableSet_Ioi hint1 hint2, hz, add_zero,
    hc, ← intervalIntegral.integral_of_le hpd]
  exact (claim_4_6_1_surplus p d).1

/-! ### Expected surplus: Tirole's formula for `E S` -/

/-- The variance `var f = E (f − E f)²` (Tirole, §4.6.1.3, p. 192). -/
def rwVar (P : RCDist Ω) (f : Ω → ℝ) : ℝ := P.expect (fun ω => (f ω - P.expect f) ^ 2)

/-- The variance is nonnegative. -/
theorem rw_var_nonneg (P : RCDist Ω) (f : Ω → ℝ) : 0 ≤ rwVar P f := by
  have h := rc_expect_le P (f := fun _ => (0 : ℝ)) (g := fun ω => (f ω - P.expect f) ^ 2)
    (fun ω => sq_nonneg _)
  rwa [rc_expect_const] at h

/-- `E[α(f − k)²] = α[(E f − k)² + var f]`. -/
theorem rw_expect_mul_sq_sub (P : RCDist Ω) (f : Ω → ℝ) (k α : ℝ) :
    P.expect (fun ω => α * (f ω - k) ^ 2) = α * ((P.expect f - k) ^ 2 + rwVar P f) := by
  simp only [rwVar, RCDist.expect]
  set m := ∑ ω, P.prob ω * f ω with hm
  have e : ∀ ω, P.prob ω * (α * (f ω - k) ^ 2) = α * (P.prob ω * (f ω - m) ^ 2) +
      (2 * α * (m - k)) * (P.prob ω * f ω) + (α * (m - k) ^ 2 - 2 * α * (m - k) * m) *
        P.prob ω := fun ω => by ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, P.prob_sum, ← hm]
  ring

/-- `E[a + b(f − k)] = a + b(E f − k)`. -/
theorem rw_expect_affine (P : RCDist Ω) (f : Ω → ℝ) (a b k : ℝ) :
    P.expect (fun ω => a + b * (f ω - k)) = a + b * (P.expect f - k) := by
  simp only [RCDist.expect]
  have e : ∀ ω, P.prob ω * (a + b * (f ω - k)) = (a - b * k) * P.prob ω +
      b * (P.prob ω * f ω) := fun ω => by ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, P.prob_sum]
  ring

/-- **Claim** (Tirole, §4.6.1.3, p. 192). For linear demand the expected net consumer surplus
over `d` and `γ` is `E S = E[(d − p)²/2] = [(dᵉ − pᵉ)² + var(d − p)]/2`. -/
theorem claim_4_6_1_j (P : RCDist Ω) (d p : Ω → ℝ) :
    P.expect (fun ω => rwSurplus (p ω) (d ω)) =
      ((P.expect d - P.expect p) ^ 2 + rwVar P (fun ω => d ω - p ω)) / 2 := by
  have h := rw_expect_mul_sq_sub P (fun ω => d ω - p ω) 0 (1 / 2)
  have e : (fun ω => rwSurplus (p ω) (d ω)) = fun ω => 1 / 2 * (d ω - p ω - 0) ^ 2 := by
    funext ω
    simp only [rwSurplus]
    ring
  rw [e, h, rc_expect_sub]
  ring

/-- **Claim** (Tirole, §4.6.1.3, p. 192). The expected net surplus decreases with the average
retail price (when it is below the average `dᵉ`) and increases with the variance of
consumption. -/
theorem claim_4_6_1_j_mono (P : RCDist Ω) (d p₁ p₂ : Ω → ℝ)
    (hp : P.expect p₁ ≤ P.expect p₂) (hpd : P.expect p₂ ≤ P.expect d)
    (hv : rwVar P (fun ω => d ω - p₂ ω) ≤ rwVar P (fun ω => d ω - p₁ ω)) :
    P.expect (fun ω => rwSurplus (p₂ ω) (d ω)) ≤ P.expect (fun ω => rwSurplus (p₁ ω) (d ω)) := by
  rw [claim_4_6_1_j, claim_4_6_1_j]
  have : (P.expect d - P.expect p₂) ^ 2 ≤ (P.expect d - P.expect p₁) ^ 2 := by nlinarith
  linarith

/-! ### Aggregate welfare -/

/-- Expected net consumer surplus at the retail prices `p` (Tirole, §4.6.1.3, p. 192). -/
noncomputable def rwExpSurplus (P : RCDist Ω) (d p : Ω → ℝ) : ℝ :=
  P.expect (fun ω => rwSurplus (p ω) (d ω))

/-- Aggregate welfare: expected net consumer surplus plus the manufacturer's (expected) profit
`profitM`; the retailers are at their reservation utility (Tirole, §4.6.1.3, p. 192). -/
noncomputable def rwAggWelfare (P : RCDist Ω) (d p : Ω → ℝ) (profitM : ℝ) : ℝ :=
  rwExpSurplus P d p + profitM

/-- The manufacturer's expected profit `E[n(A + p_w q) − c nq]` when each of the `n` retailers
sells `q = (d − p)/n` at the retail price `p` (Tirole, §4.6.1.2-§4.6.1.3, pp. 190-192). -/
noncomputable def rwManufProfit (P : RCDist Ω) (d p : Ω → ℝ) (n : ℕ) (c w A : ℝ) : ℝ :=
  P.expect (fun ω => rcManufacturerProfit n c w A ((d ω - p ω) / n))

omit [Fintype Ω] in
/-- A retailer's random profit `(p − p_w − γ)(d − p)/n − A` (Tirole, fn 47, p. 192). -/
noncomputable def rwRetailProfit (d γ p : Ω → ℝ) (n : ℕ) (w A : ℝ) : Ω → ℝ :=
  fun ω => rcRetailerProfit w (γ ω) A (p ω) ((d ω - p ω) / n)

/-- **Claim** (Tirole, §4.6.1.3, p. 192). Aggregate welfare equals expected total surplus
`E[S + (p − c − γ)(d − p)]` minus the retailers' total expected profit; when the retailers are
held to their reservation level in expectation (risk neutrality) the two coincide. -/
theorem claim_4_6_1_welfare (P : RCDist Ω) (d γ p : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwAggWelfare P d p (rwManufProfit P d p n c w A) =
      P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ ω) * (d ω - p ω)) -
        n * P.expect (rwRetailProfit d γ p n w A) ∧
    (P.expect (rwRetailProfit d γ p n w A) = 0 →
      rwAggWelfare P d p (rwManufProfit P d p n c w A) =
        P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ ω) * (d ω - p ω))) := by
  have h : rwAggWelfare P d p (rwManufProfit P d p n c w A) =
      P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ ω) * (d ω - p ω)) -
        n * P.expect (rwRetailProfit d γ p n w A) := by
    have e : (fun ω => rcManufacturerProfit n c w A ((d ω - p ω) / n)) = fun ω =>
        (p ω - c - γ ω) * (d ω - p ω) - n * rwRetailProfit d γ p n w A ω := by
      funext ω
      exact rc_profit_split hn c w (γ ω) A (p ω) (d ω - p ω)
    rw [rwAggWelfare, rwExpSurplus, rwManufProfit, e, rc_expect_sub, rc_expect_const_mul,
      rc_expect_add]
    ring
  exact ⟨h, fun h0 => by rw [h, h0, mul_zero, sub_zero]⟩

/-! ### The two arrangements with linear demand -/

omit [Fintype Ω] in
/-- The competitive retail prices `p = p_w + γ` (Tirole, §4.6.1.3, p. 192). -/
def rwCompPrices (γ : Ω → ℝ) (w : ℝ) : Ω → ℝ := fun ω => w + γ ω

/-- The exclusive-territory retail price `p = (d + p_w + γ)/2` (Tirole, fn 47, p. 192). -/
noncomputable def rwTerrPrice (w d γ : ℝ) : ℝ := (d + w + γ) / 2

omit [Fintype Ω] in
/-- The exclusive-territory retail prices, state by state (Tirole, fn 47, p. 192). -/
noncomputable def rwTerrPrices (d γ : Ω → ℝ) (w : ℝ) : Ω → ℝ :=
  fun ω => rwTerrPrice w (d ω) (γ ω)

/-- The manufacturer's optimal competitive tariff `(p_w, A)` for the acceptance criterion `acc`
on the retailers' random profit (Tirole, §4.6.1.3, p. 192 and fn 46): accepted, and at least as
profitable as every accepted competitive tariff. -/
def IsRWCompOptimal (acc : (Ω → ℝ) → Prop) (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ) (c w A : ℝ) :
    Prop :=
  acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ∧
    ∀ w' A', acc (rwRetailProfit d γ (rwCompPrices γ w') n w' A') →
      rwManufProfit P d (rwCompPrices γ w') n c w' A' ≤ rwManufProfit P d (rwCompPrices γ w) n c w A

/-- The manufacturer's optimal exclusive-territory tariff `(p_w, A)` (Tirole, §4.6.1.3,
p. 192): positive sales `p_w < d − γ` in every state, accepted, and at least as profitable as
every such accepted tariff. -/
def IsRWTerrOptimal (acc : (Ω → ℝ) → Prop) (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ) (c w A : ℝ) :
    Prop :=
  (∀ ω, w < d ω - γ ω) ∧ acc (rwRetailProfit d γ (rwTerrPrices d γ w) n w A) ∧
    ∀ w' A', (∀ ω, w' < d ω - γ ω) → acc (rwRetailProfit d γ (rwTerrPrices d γ w') n w' A') →
      rwManufProfit P d (rwTerrPrices d γ w') n c w' A' ≤
        rwManufProfit P d (rwTerrPrices d γ w) n c w A

omit [Fintype Ω] in
/-- A competing retailer's profit is the constant `−A`. -/
theorem rw_retail_comp (d γ : Ω → ℝ) (n : ℕ) (w A : ℝ) :
    rwRetailProfit d γ (rwCompPrices γ w) n w A = fun _ => -A := by
  funext ω
  exact rc_comp_retailerProfit w (γ ω) A _

omit [Fintype Ω] in
/-- An exclusive-territory retailer's profit is `(d − γ − p_w)²/(4n) − A`. -/
theorem rw_retail_terr (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (w A : ℝ) :
    rwRetailProfit d γ (rwTerrPrices d γ w) n w A =
      fun ω => 1 / (4 * n) * (d ω - γ ω - w) ^ 2 - A := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  funext ω
  simp only [rwRetailProfit, rwTerrPrices, rwTerrPrice, rcRetailerProfit]
  field_simp
  ring

/-- The competitive manufacturer's profit: `nA + (p_w − c)(E(d − γ) − p_w)`. -/
theorem rw_manuf_comp (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwManufProfit P d (rwCompPrices γ w) n c w A =
      n * A + (w - c) * (P.expect (fun ω => d ω - γ ω) - w) := by
  have e : (fun ω => rcManufacturerProfit n c w A ((d ω - rwCompPrices γ w ω) / n)) =
      fun ω => n * A + (w - c) * ((d ω - γ ω) - w) := by
    funext ω
    rw [rc_manufacturerProfit_eq hn]
    simp only [rwCompPrices]
    ring
  rw [rwManufProfit, e, rw_expect_affine]

/-- The exclusive-territory manufacturer's profit: `nA + (p_w − c)(E(d − γ) − p_w)/2`. -/
theorem rw_manuf_terr (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwManufProfit P d (rwTerrPrices d γ w) n c w A =
      n * A + (w - c) / 2 * (P.expect (fun ω => d ω - γ ω) - w) := by
  have e : (fun ω => rcManufacturerProfit n c w A ((d ω - rwTerrPrices d γ w ω) / n)) =
      fun ω => n * A + (w - c) / 2 * ((d ω - γ ω) - w) := by
    funext ω
    rw [rc_manufacturerProfit_eq hn]
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  rw [rwManufProfit, e, rw_expect_affine]

/-- Expected surplus under competition: `[(E(d − γ) − p_w)² + var(d − γ)]/2`. -/
theorem rw_surplus_comp (P : RCDist Ω) (d γ : Ω → ℝ) (w : ℝ) :
    rwExpSurplus P d (rwCompPrices γ w) =
      1 / 2 * ((P.expect (fun ω => d ω - γ ω) - w) ^ 2 + rwVar P (fun ω => d ω - γ ω)) := by
  have e : (fun ω => rwSurplus (rwCompPrices γ w ω) (d ω)) =
      fun ω => 1 / 2 * ((d ω - γ ω) - w) ^ 2 := by
    funext ω
    simp only [rwSurplus, rwCompPrices]
    ring
  rw [rwExpSurplus, e, rw_expect_mul_sq_sub]

/-- Expected surplus under exclusive territories: `[(E(d − γ) − p_w)² + var(d − γ)]/8`. -/
theorem rw_surplus_terr (P : RCDist Ω) (d γ : Ω → ℝ) (w : ℝ) :
    rwExpSurplus P d (rwTerrPrices d γ w) =
      1 / 8 * ((P.expect (fun ω => d ω - γ ω) - w) ^ 2 + rwVar P (fun ω => d ω - γ ω)) := by
  have e : (fun ω => rwSurplus (rwTerrPrices d γ w ω) (d ω)) =
      fun ω => 1 / 8 * ((d ω - γ ω) - w) ^ 2 := by
    funext ω
    simp only [rwSurplus, rwTerrPrices, rwTerrPrice]
    ring
  rw [rwExpSurplus, e, rw_expect_mul_sq_sub]

/-- An exclusive-territory retailer's expected profit: `[(E(d − γ) − p_w)² + var(d − γ)]/(4n) −
A`. -/
theorem rw_retail_terr_expect (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (w A : ℝ) :
    P.expect (rwRetailProfit d γ (rwTerrPrices d γ w) n w A) =
      1 / (4 * n) * ((P.expect (fun ω => d ω - γ ω) - w) ^ 2 +
        rwVar P (fun ω => d ω - γ ω)) - A := by
  rw [rw_retail_terr d γ hn, rc_expect_sub P (fun ω => 1 / (4 * n) * (d ω - γ ω - w) ^ 2)
    (fun _ => A), rc_expect_const, rw_expect_mul_sq_sub P (fun ω => d ω - γ ω) w]

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "consumption has a higher variance under
competition"). Consumption `d − p` has variance `var(d − γ)` under competition and
`var(d − γ)/4` under exclusive territories, whatever the wholesale prices. -/
theorem claim_4_6_1_variance (P : RCDist Ω) (d γ : Ω → ℝ) (w w' : ℝ) :
    rwVar P (fun ω => d ω - rwCompPrices γ w ω) = rwVar P (fun ω => d ω - γ ω) ∧
    rwVar P (fun ω => d ω - rwTerrPrices d γ w' ω) = rwVar P (fun ω => d ω - γ ω) / 4 ∧
    rwVar P (fun ω => d ω - rwTerrPrices d γ w' ω) ≤
      rwVar P (fun ω => d ω - rwCompPrices γ w ω) := by
  set m := P.expect (fun ω => d ω - γ ω) with hm
  have eC : P.expect (fun ω => d ω - rwCompPrices γ w ω) = m - w := by
    have := rw_expect_affine P (fun ω => d ω - γ ω) 0 1 w
    simp only [zero_add, one_mul] at this
    rw [← this]
    congr 1
    funext ω
    simp only [rwCompPrices]
    ring
  have eE : P.expect (fun ω => d ω - rwTerrPrices d γ w' ω) = 1 / 2 * (m - w') := by
    have := rw_expect_affine P (fun ω => d ω - γ ω) 0 (1 / 2) w'
    simp only [zero_add] at this
    rw [← this]
    congr 1
    funext ω
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  have hC : rwVar P (fun ω => d ω - rwCompPrices γ w ω) = rwVar P (fun ω => d ω - γ ω) := by
    simp only [rwVar]
    rw [eC, ← hm]
    congr 1
    funext ω
    simp only [rwCompPrices]
    ring
  have hE : rwVar P (fun ω => d ω - rwTerrPrices d γ w' ω) =
      rwVar P (fun ω => d ω - γ ω) / 4 := by
    simp only [rwVar]
    have h4 := rc_expect_const_mul P (1 / 4) (fun ω => (d ω - γ ω - m) ^ 2)
    rw [eE, ← hm, show (P.expect fun ω => (d ω - γ ω - m) ^ 2) / 4 =
      1 / 4 * P.expect (fun ω => (d ω - γ ω - m) ^ 2) by ring, ← h4]
    congr 1
    funext ω
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  have hv := rw_var_nonneg P (fun ω => d ω - γ ω)
  exact ⟨hC, hE, by rw [hC, hE]; linarith⟩

/-! ### Acceptance criteria: concave utility and infinite risk aversion -/

/-- Concave `U`, chord comparison: for `y' + t' < y' ≤ y < y + t` the chord slope of `U` on
`[y, y + t]` is at most that on `[y' + t', y']`. -/
theorem rw_concave_chord {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U) {y y' t t' : ℝ}
    (ht' : t' < 0) (ht : 0 < t) (hy : y' ≤ y) :
    (U (y + t) - U y) / t ≤ (U (y' + t') - U y') / t' := by
  have e1 : (U (y + t) - U y) / t = (U (y + t) - U y) / (y + t - y) := by ring_nf
  have e2 : (U (y' + t') - U y') / t' = (U y' - U (y' + t')) / (y' - (y' + t')) := by
    rw [show y' - (y' + t') = -t' by ring, div_neg, ← neg_div, neg_sub]
  rw [e1, e2]
  rcases hy.lt_or_eq with hlt | heq
  · have h1 := hU.slope_anti_adjacent (Set.mem_univ y') (Set.mem_univ (y + t)) hlt
      (by linarith : y < y + t)
    have h2 := hU.slope_anti_adjacent (Set.mem_univ (y' + t')) (Set.mem_univ y)
      (by linarith : y' + t' < y') hlt
    linarith
  · subst heq
    exact hU.slope_anti_adjacent (Set.mem_univ (y' + t')) (Set.mem_univ (y' + t))
      (by linarith) (by linarith)

/-- **Comonotone spreads lower expected utility.** For concave `U`, a zero-mean `t` that moves
with `y` (`t ω' < t ω` implies `y ω' ≤ y ω`) lowers expected utility:
`E U(y + t) ≤ E U(y)` (Tirole, §4.6.1.3, p. 192: the risk-sharing step behind `p_w > c`). -/
theorem rw_concave_spread (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (y t : Ω → ℝ) (ht : P.expect t = 0) (hco : ∀ ω ω', t ω' < t ω → y ω' ≤ y ω) :
    P.expect (fun ω => U (y ω + t ω)) ≤ P.expect (fun ω => U (y ω)) := by
  classical
  set s : Ω → ℝ := fun ω => (U (y ω + t ω) - U (y ω)) / t ω with hsdef
  have hs : ∀ ω, U (y ω + t ω) - U (y ω) = s ω * t ω := by
    intro ω
    by_cases h : t ω = 0
    · simp [h]
    · simp only [hsdef]
      field_simp
  have hchord : ∀ ω ω', t ω' < 0 → 0 < t ω → s ω ≤ s ω' := fun ω ω' h' h =>
    rw_concave_chord hU h' h (hco ω ω' (by linarith))
  rw [← sub_nonpos, ← rc_expect_sub]
  simp only [RCDist.expect] at ht ⊢
  by_cases hpos : ∃ ω, 0 < t ω
  · obtain ⟨ω₀, hω₀⟩ := hpos
    obtain ⟨ω₁, hω₁, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ω => 0 < t ω) s
      ⟨ω₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hω₀⟩⟩
    have hω₁' : 0 < t ω₁ := (Finset.mem_filter.1 hω₁).2
    have key : ∀ ω, P.prob ω * (U (y ω + t ω) - U (y ω)) ≤ s ω₁ * (P.prob ω * t ω) := by
      intro ω
      rw [hs]
      have hP := P.prob_nonneg ω
      rcases lt_trichotomy (t ω) 0 with h | h | h
      · have h1 := hchord ω₁ ω h hω₁'
        have : 0 ≤ P.prob ω * ((-t ω) * (s ω - s ω₁)) :=
          mul_nonneg hP (mul_nonneg (by linarith) (by linarith))
        nlinarith
      · simp [h]
      · have h1 := hmax ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have : 0 ≤ P.prob ω * (t ω * (s ω₁ - s ω)) :=
          mul_nonneg hP (mul_nonneg h.le (by linarith))
        nlinarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => key ω
    rw [← Finset.mul_sum, ht, mul_zero] at hsum
    exact hsum
  · push Not at hpos
    have hz : ∀ ω ∈ Finset.univ, P.prob ω * t ω = 0 := by
      have hnp : ∀ ω ∈ Finset.univ, P.prob ω * t ω ≤ 0 := fun ω _ =>
        mul_nonpos_of_nonneg_of_nonpos (P.prob_nonneg ω) (hpos ω)
      exact (Finset.sum_eq_zero_iff_of_nonpos hnp).1 ht
    refine le_of_eq (Finset.sum_eq_zero fun ω hω => ?_)
    rw [hs, show P.prob ω * (s ω * t ω) = s ω * (P.prob ω * t ω) by ring, hz ω hω, mul_zero]

/-- Concave, strictly increasing `U`: an accepted random profit has nonnegative mean
(Jensen: `U(E r) ≥ E U(r) ≥ U(0)`). -/
theorem rw_concave_mean (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) (r : Ω → ℝ) (h : IsRCParticipating P U r) : 0 ≤ P.expect r := by
  have hJ := rc_jensen P (U₂ := fun y => y) hU (fun _ => Set.mem_univ _) (fun _ => rfl) r
  exact hmono.le_iff_le.mp (h.trans hJ)

/-- Concave `U`: acceptance survives removing a comonotone zero-mean spread. -/
theorem rw_concave_accept (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (y t : Ω → ℝ) (ht : P.expect t = 0) (hco : ∀ ω ω', t ω' < t ω → y ω' ≤ y ω)
    (h : IsRCParticipating P U (fun ω => y ω + t ω)) : IsRCParticipating P U y :=
  h.trans (rw_concave_spread P hU y t ht hco)

/-- Infinite risk aversion: an accepted random profit has nonnegative mean. -/
theorem rw_min_mean (P : RCDist Ω) (r : Ω → ℝ) (h : IsRCParticipatingMin P r) :
    0 ≤ P.expect r := by
  refine Finset.sum_nonneg fun ω _ => ?_
  rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
  · exact mul_nonneg hp.le (h ω hp)
  · rw [← hp, zero_mul]

/-- Infinite risk aversion: acceptance survives removing a comonotone zero-mean spread. -/
theorem rw_min_accept (P : RCDist Ω) (y t : Ω → ℝ) (ht : P.expect t = 0)
    (hco : ∀ ω ω', t ω' < t ω → y ω' ≤ y ω)
    (h : IsRCParticipatingMin P (fun ω => y ω + t ω)) : IsRCParticipatingMin P y := by
  intro ω hω
  by_cases htω : t ω ≤ 0
  · have := h ω hω
    linarith
  · push Not at htω
    obtain ⟨ω', hω', ht'⟩ : ∃ ω', 0 < P.prob ω' ∧ t ω' ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have hlt : 0 < ∑ ω, P.prob ω * t ω := by
        refine Finset.sum_pos' (fun ω _ => ?_) ⟨ω, Finset.mem_univ _, mul_pos hω (by
          rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
          · exact hcon ω hp
          · exact absurd hp.symm hω.ne')⟩
        rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
        · exact (mul_pos hp (hcon ω hp)).le
        · rw [← hp, zero_mul]
      have : P.expect t = ∑ ω, P.prob ω * t ω := rfl
      linarith
    have h1 := hco ω ω' (by linarith)
    have h2 := h ω' hω'
    linarith

/-- Infinite risk aversion: competing retailers accept iff `A ≤ 0`. -/
theorem rw_min_comp_iff (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ) (w A : ℝ) :
    IsRCParticipatingMin P (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0 := by
  rw [rw_retail_comp]
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := rc_exists_pos P
    have := h ω hω
    linarith
  · intro h ω _
    linarith

/-- Concave `U`: competing retailers accept iff `A ≤ 0` (`rc_comp_participating_iff`). -/
theorem rw_concave_comp_iff (P : RCDist Ω) {U : ℝ → ℝ} (hmono : StrictMono U)
    (d γ : Ω → ℝ) (n : ℕ) (w A : ℝ) :
    IsRCParticipating P U (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0 :=
  rc_comp_participating_iff P hmono γ (fun ω => (d ω - (w + γ ω)) / n) w A

/-! ### The optimal competitive tariff (footnote 46) -/

/-- The optimal competitive tariff (Tirole, fn 46, p. 192): if competing retailers accept exactly
the tariffs with `A ≤ 0`, the optimal tariff has `A = 0` and `p_w = (E(d − γ) + c)/2`. -/
theorem rw_comp_optimal_eq {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c : ℝ}
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0) {w A : ℝ}
    (hC : IsRWCompOptimal acc P d γ n c w A) :
    w = (P.expect (fun ω => d ω - γ ω) + c) / 2 ∧ A = 0 := by
  set m := P.expect (fun ω => d ω - γ ω)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA : A ≤ 0 := (hcomp w A).1 hC.1
  have h := hC.2 ((m + c) / 2) 0 ((hcomp _ _).2 le_rfl)
  rw [rw_manuf_comp P d γ hn, rw_manuf_comp P d γ hn] at h
  have hnA : n * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn'.le hA
  have hsq : (w - (m + c) / 2) ^ 2 ≤ 0 := by nlinarith
  have hw : w - (m + c) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm hsq (sq_nonneg _))
  refine ⟨by linarith, ?_⟩
  have : n * A = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hn'.ne'
  · exact h0

/-- The tariff `((E(d − γ) + c)/2, 0)` is the optimal competitive tariff when competing retailers
accept exactly the tariffs with `A ≤ 0` (an instance of `IsRWCompOptimal`). -/
theorem rw_comp_optimal_of {acc : (Ω → ℝ) → Prop} (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ}
    (hn : 0 < n) (c : ℝ)
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0) :
    IsRWCompOptimal acc P d γ n c ((P.expect (fun ω => d ω - γ ω) + c) / 2) 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨(hcomp _ _).2 le_rfl, fun w' A' h' => ?_⟩
  have hA := (hcomp w' A').1 h'
  rw [rw_manuf_comp P d γ hn, rw_manuf_comp P d γ hn]
  nlinarith [sq_nonneg (w' - (P.expect (fun ω => d ω - γ ω) + c) / 2),
    mul_nonpos_of_nonneg_of_nonpos hn'.le hA]

/-- **Footnote 46** (Tirole, p. 192). Under competition the retail price is `p_w + γ` and the
franchise fee is zero; the manufacturer maximises
`E(p_w − c)[d − (p_w + γ)] = (p_w − c)(dᵉ − p_w − γᵉ)`, so the optimal `p_w = (dᵉ − γᵉ + c)/2`
and the average retail price `p_w + γᵉ = (dᵉ + γᵉ + c)/2` depend only on the means: two
economies with the same `dᵉ`, `γᵉ` (e.g. with and without uncertainty around the means) have the
same optimal `p_w` and average retail price. Stated for every strictly increasing `U`. -/
theorem footnote_4_46 {P P' : RCDist Ω} {U : ℝ → ℝ} (hU : StrictMono U) {d γ d' γ' : Ω → ℝ}
    {n : ℕ} (hn : 0 < n) {c w A w' A' : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c w A)
    (hC' : IsRWCompOptimal (IsRCParticipating P' U) P' d' γ' n c w' A')
    (hd : P'.expect d' = P.expect d) (hγ : P'.expect γ' = P.expect γ) :
    (∀ w₀, rwManufProfit P d (rwCompPrices γ w₀) n c w₀ 0 =
      (w₀ - c) * (P.expect d - w₀ - P.expect γ)) ∧
    A = 0 ∧ w = (P.expect d - P.expect γ + c) / 2 ∧
    P.expect (rwCompPrices γ w) = (P.expect d + P.expect γ + c) / 2 ∧
    w' = w ∧ P'.expect (rwCompPrices γ' w') = P.expect (rwCompPrices γ w) := by
  obtain ⟨hw, hA⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P hU d γ n) hC
  obtain ⟨hw', -⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P' hU d' γ' n) hC'
  rw [rc_expect_sub] at hw hw'
  have e : ∀ (Q : RCDist Ω) (g : Ω → ℝ) (v : ℝ), Q.expect (rwCompPrices g v) =
      v + Q.expect g := fun Q g v => by
    have := rc_expect_add Q (fun _ => v) g
    rw [rc_expect_const] at this
    exact this
  refine ⟨fun w₀ => ?_, hA, hw, ?_, ?_, ?_⟩
  · rw [rw_manuf_comp P d γ hn, rc_expect_sub]
    ring
  · rw [e, hw]
    ring
  · rw [hw, hw', hd, hγ]
  · rw [e, e, hw, hw', hd, hγ]

/-! ### Footnote 47: the exclusive-territory retail price -/

/-- **Footnote 47** (Tirole, p. 192). Under exclusive territories the retailer ex post maximises
`(p − p_w − γ)(d − p)/n − A`; when `(d + p_w + γ)/2 > 0` his choice (`IsRCTerritoryChoice`) is
exactly `p = (d + p_w + γ)/2`. -/
theorem footnote_4_47_choice {n : ℕ} (hn : 0 < n) {w γ d A : ℝ} (hpos : 0 < d + w + γ)
    (p : ℝ) : IsRCTerritoryChoice (fun p d => d - p) n w γ d A p ↔ p = rwTerrPrice w d γ := by
  rw [rc_territoryChoice_iff hn]
  constructor
  · intro h
    have h1 := h.2 _ (by linarith : 0 < (d + w + γ) / 2)
    simp only [Monopoly.priceProfit] at h1
    have : (p - (d + w + γ) / 2) ^ 2 ≤ 0 := by nlinarith
    have h0 : p - (d + w + γ) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm this (sq_nonneg _))
    simp only [rwTerrPrice]
    linarith
  · rintro rfl
    exact claim_4_6_1_a (c := w) (γ := γ) (d := d) hpos

/-- **Footnote 47** (Tirole, p. 192). The exclusive-territory price `p = (d + p_w + γ)/2` has
`∂p/∂d = ∂p/∂γ = 1/2`, and consumption `d − p` has `|∂(d − p)/∂d| = |∂(d − p)/∂γ| = 1/2`,
whereas competitive consumption `d − p_w − γ` responds fully (slopes `1`, `−1`). -/
theorem footnote_4_47 (w d γ : ℝ) :
    HasDerivAt (fun x => rwTerrPrice w x γ) (1 / 2) d ∧
    HasDerivAt (fun x => rwTerrPrice w d x) (1 / 2) γ ∧
    HasDerivAt (fun x => x - rwTerrPrice w x γ) (1 / 2) d ∧
    HasDerivAt (fun x => d - rwTerrPrice w d x) (-(1 / 2)) γ ∧
    |(1 : ℝ) / 2| = 1 / 2 ∧ |-((1 : ℝ) / 2)| = 1 / 2 ∧
    HasDerivAt (fun x => x - (w + γ)) 1 d ∧ HasDerivAt (fun x => d - (w + x)) (-1) γ := by
  have hd : HasDerivAt (fun x => rwTerrPrice w x γ) (1 / 2) d := by
    have h := (((hasDerivAt_id d).add_const w).add_const γ).div_const 2
    simpa [rwTerrPrice] using h
  have hγ : HasDerivAt (fun x => rwTerrPrice w d x) (1 / 2) γ := by
    have h := ((hasDerivAt_id γ).const_add (d + w)).div_const 2
    simpa [rwTerrPrice] using h
  refine ⟨hd, hγ, ?_, ?_, by norm_num [abs_of_pos], by norm_num [abs_of_pos], ?_, ?_⟩
  · have h := (hasDerivAt_id d).sub hd
    convert h using 1
    · rfl
    · norm_num
  · have h := hγ.const_sub d
    convert h using 1
  · simpa using (hasDerivAt_id d).sub_const (w + γ)
  · have h := ((hasDerivAt_id γ).const_add w).const_sub d
    simpa using h

/-! ### Exclusive territories: the optimal wholesale price is at least `c` -/

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`", weak form). Let the acceptance criterion `acc` survive removal of comonotone
zero-mean spreads (true for every concave `U`, `rw_concave_accept`, and for infinite risk
aversion, `rw_min_accept`), and let integrated sales be positive (`c < d − γ`) in every state.
Then every optimal exclusive-territory tariff has `p_w ≥ c`: a tariff with `p_w < c` is beaten by
`(c, A − E g)`, where `g` is the (comonotone) extra profit the low wholesale price gives the
retailers, by `(c − p_w)²/4`. -/
theorem claim_4_6_1_k_wholesale {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hspread : ∀ y t : Ω → ℝ, P.expect t = 0 → (∀ ω ω', t ω' < t ω → y ω' ≤ y ω) →
      acc (fun ω => y ω + t ω) → acc y)
    {w A : ℝ} (hE : IsRWTerrOptimal acc P d γ n c w A) : c ≤ w := by
  by_contra hlt
  push Not at hlt
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set g : Ω → ℝ := fun ω => (c - w) / (2 * n) * ((d ω - γ ω) - (w + c) / 2) with hg
  set G := P.expect g with hG
  have hGv : G = (c - w) / (2 * n) * (m - (w + c) / 2) := by
    have := rw_expect_affine P (fun ω => d ω - γ ω) 0 ((c - w) / (2 * n)) ((w + c) / 2)
    simp only [zero_add] at this
    rw [hG, hg, this]
  set y := rwRetailProfit d γ (rwTerrPrices d γ c) n c (A - G) with hy
  set t : Ω → ℝ := fun ω => g ω - G with ht
  have hyt : (fun ω => y ω + t ω) = rwRetailProfit d γ (rwTerrPrices d γ w) n w A := by
    rw [hy, rw_retail_terr d γ hn, rw_retail_terr d γ hn]
    funext ω
    simp only [ht, hg]
    field_simp
    ring
  have hacc : acc y := by
    refine hspread y t ?_ ?_ (hyt ▸ hE.2.1)
    · rw [ht, rc_expect_sub, rc_expect_const, ← hG, sub_self]
    · intro ω ω' hlt'
      have hxx : d ω' - γ ω' < d ω - γ ω := by
        simp only [ht, hg] at hlt'
        have hc : 0 < (c - w) / (2 * n) := div_pos (by linarith) (by positivity)
        nlinarith
      rw [hy, rw_retail_terr d γ hn]
      have h1 := hx ω'
      have hsq : (d ω' - γ ω' - c) ^ 2 ≤ (d ω - γ ω - c) ^ 2 := by nlinarith
      have hk : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hk]
  have hopt := hE.2.2 c (A - G) hx hacc
  rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm, hGv] at hopt
  have hnG : (n : ℝ) * ((c - w) / (2 * n) * (m - (w + c) / 2)) =
      (c - w) * (2 * m - w - c) / 4 := by
    field_simp
    ring
  have : (n : ℝ) * (A - (c - w) / (2 * n) * (m - (w + c) / 2)) =
      n * A - (c - w) * (2 * m - w - c) / 4 := by rw [mul_sub, hnG]
  rw [this] at hopt
  nlinarith [mul_pos (by linarith : (0 : ℝ) < c - w) (by linarith : (0 : ℝ) < c - w)]

/-! ### Proposition 2 -/

/-- **Proposition 2, general form** (Tirole, §4.6.1.3, p. 192). Linear demand `D = d − p`,
integrated sales positive in every state (`c < d − γ`). Let the acceptance criterion `acc` (i)
accept competitive tariffs exactly when `A ≤ 0`, (ii) accept only random profits with
nonnegative mean, (iii) survive removal of comonotone zero-mean spreads. Then for the optimal
competitive tariff `(p_wᶜ, Aᶜ)` and any optimal exclusive-territory tariff `(p_wᵉ, Aᵉ)`, the
expected net consumer surplus and aggregate welfare are (weakly) higher under competition, and
strictly higher when `var(d − γ) > 0`. -/
theorem rw_prop2_core {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0)
    (hmean : ∀ r, acc r → 0 ≤ P.expect r)
    (hspread : ∀ y t : Ω → ℝ, P.expect t = 0 → (∀ ω ω', t ω' < t ω → y ω' ≤ y ω) →
      acc (fun ω => y ω + t ω) → acc y)
    {wC AC wE AE : ℝ} (hC : IsRWCompOptimal acc P d γ n c wC AC)
    (hE : IsRWTerrOptimal acc P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P (fun ω => d ω - γ ω) →
      rwExpSurplus P d (rwTerrPrices d γ wE) < rwExpSurplus P d (rwCompPrices γ wC) ∧
      rwAggWelfare P d (rwTerrPrices d γ wE)
          (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn hcomp hC
  have hwE := claim_4_6_1_k_wholesale hn hx hspread hE
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set v := rwVar P (fun ω => d ω - γ ω) with hv
  have hv0 : 0 ≤ v := rw_var_nonneg P _
  have hmw : wE ≤ m := by
    have h := rc_expect_le P (f := fun _ => wE) (g := fun ω => d ω - γ ω)
      (fun ω => (hE.1 ω).le)
    rwa [rc_expect_const] at h
  have hA := hmean _ hE.2.1
  rw [rw_retail_terr_expect P d γ hn, ← hm, ← hv] at hA
  have hnA : n * AE ≤ ((m - wE) ^ 2 + v) / 4 := by
    have : AE ≤ 1 / (4 * n) * ((m - wE) ^ 2 + v) := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hn'.le
    have e : (n : ℝ) * (1 / (4 * n) * ((m - wE) ^ 2 + v)) = ((m - wE) ^ 2 + v) / 4 := by
      field_simp
    linarith
  simp only [rwAggWelfare]
  rw [rw_surplus_terr, rw_surplus_comp, rw_manuf_terr P d γ hn, rw_manuf_comp P d γ hn, ← hm,
    ← hv, hwC, hAC]
  have k1 : 0 ≤ (wE - c) * (2 * m - c - wE) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (wE - c) * (2 * m - 3 * c + wE) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by nlinarith, by nlinarith, fun hvpos => ⟨by nlinarith, by nlinarith⟩⟩

/-- **Proposition 2** (Tirole, §4.6.1.3, p. 192; proof cited to Rey-Tirole 1986b, fn 44). With
linear demand `D(p, d) = d − p`, for any concave (strictly increasing) utility `U` of the
retailers, both the expected net consumer surplus and aggregate welfare are higher under
competition than under exclusive territories (each with its optimal two-part tariff); weakly in
general, strictly when `var(d − γ) > 0`. -/
theorem claim_4_6_1_prop2 {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P (fun ω => d ω - γ ω) →
      rwExpSurplus P d (rwTerrPrices d γ wE) < rwExpSurplus P d (rwCompPrices γ wC) ∧
      rwAggWelfare P d (rwTerrPrices d γ wE)
          (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) :=
  rw_prop2_core hn hx (rw_concave_comp_iff P hmono d γ n) (rw_concave_mean P hU hmono)
    (rw_concave_accept P hU) hC hE

/-- **Proposition 2** (Tirole, p. 192), descriptive alias of `claim_4_6_1_prop2`. -/
theorem rw_proposition_2 {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) :=
  ⟨(claim_4_6_1_prop2 hU hmono hn hx hC hE).1, (claim_4_6_1_prop2 hU hmono hn hx hC hE).2.1⟩

/-- **Proposition 2, infinite risk aversion** (Tirole, p. 192, the polar case of "any concave
`U`"): with the worst-case acceptance criterion, expected consumer surplus and aggregate welfare
are weakly higher under competition, strictly when `var(d − γ) > 0`. -/
theorem claim_4_6_1_prop2_min {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipatingMin P) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipatingMin P) P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P (fun ω => d ω - γ ω) →
      rwExpSurplus P d (rwTerrPrices d γ wE) < rwExpSurplus P d (rwCompPrices γ wC) ∧
      rwAggWelfare P d (rwTerrPrices d γ wE)
          (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) :=
  rw_prop2_core hn hx (rw_min_comp_iff P d γ n) (rw_min_mean P) (rw_min_accept P) hC hE

/-! ### Risk neutrality: the optimal exclusive-territory tariff -/

/-- Risk-neutral retailers (`U = id`): the tariff `(c, [(E(d − γ) − c)² + var(d − γ)]/(4n))` is
an optimal exclusive-territory tariff (an instance of `IsRWTerrOptimal`; it yields the expected
integrated profit, cf. `claim_4_6_1_i`). -/
theorem rw_terr_optimal_riskNeutral (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) :
    IsRWTerrOptimal (IsRCParticipating P id) P d γ n c c
      (1 / (4 * n) * ((P.expect (fun ω => d ω - γ ω) - c) ^ 2 +
        rwVar P (fun ω => d ω - γ ω))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : ∀ r : Ω → ℝ, IsRCParticipating P id r ↔ 0 ≤ P.expect r := fun r => Iff.rfl
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set v := rwVar P (fun ω => d ω - γ ω) with hv
  refine ⟨hx, ?_, fun w' A' _ h' => ?_⟩
  · rw [hid, rw_retail_terr_expect P d γ hn, ← hm, ← hv, sub_self]
  · rw [hid, rw_retail_terr_expect P d γ hn, ← hm, ← hv] at h'
    rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm]
    have e : (n : ℝ) * (1 / (4 * n) * ((m - w') ^ 2 + v)) = ((m - w') ^ 2 + v) / 4 := by
      field_simp
    have e2 : (n : ℝ) * (1 / (4 * n) * ((m - c) ^ 2 + v)) = ((m - c) ^ 2 + v) / 4 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left (by linarith : A' ≤ 1 / (4 * n) * ((m - w') ^ 2 + v))
      hn'.le
    rw [e] at h2
    rw [e2]
    nlinarith [sq_nonneg (w' - c)]

/-- **Claim** (Tirole, §4.6.1.3, p. 192, with p. 193: "the monopoly retailers face a wholesale
price equal to the marginal cost `c`"). Under risk neutrality every optimal exclusive-territory
tariff has `p_w = c`. -/
theorem claim_4_6_1_k_riskNeutral {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {w A : ℝ}
    (hE : IsRWTerrOptimal (IsRCParticipating P id) P d γ n c w A) : w = c := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR := rw_terr_optimal_riskNeutral P d γ hn hx
  have h1 := hE.2.2 c _ hx hR.2.1
  have hA : 0 ≤ P.expect (rwRetailProfit d γ (rwTerrPrices d γ w) n w A) := hE.2.1
  rw [rw_retail_terr_expect P d γ hn] at hA
  rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn] at h1
  set m := P.expect (fun ω => d ω - γ ω)
  set v := rwVar P (fun ω => d ω - γ ω)
  have e : (n : ℝ) * (1 / (4 * n) * ((m - w) ^ 2 + v)) = ((m - w) ^ 2 + v) / 4 := by
    field_simp
  have e2 : (n : ℝ) * (1 / (4 * n) * ((m - c) ^ 2 + v)) = ((m - c) ^ 2 + v) / 4 := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (by linarith : A ≤ 1 / (4 * n) * ((m - w) ^ 2 + v))
    hn'.le
  rw [e] at h2
  rw [e2] at h1
  have hsq : (w - c) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  linarith

/-- **Claim** (Tirole, §4.6.1.3, p. 192). The rise of the wholesale price is partly passed into
the retail price: the average exclusive-territory price exceeds the average competitive price by
exactly `(p_wᵉ − c)/2 ≥ 0`, for every concave strictly increasing `U` (weak: the difference is
`0` under risk neutrality, `claim_4_6_1_k_riskNeutral`). -/
theorem claim_4_6_1_k {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c wE AE) :
    P.expect (rwTerrPrices d γ wE) - P.expect (rwCompPrices γ wC) = (wE - c) / 2 ∧
      P.expect (rwCompPrices γ wC) ≤ P.expect (rwTerrPrices d γ wE) := by
  obtain ⟨hwC, -⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P hmono d γ n) hC
  have hwE := claim_4_6_1_k_wholesale hn hx (rw_concave_accept P hU) hE
  have e1 : P.expect (rwTerrPrices d γ wE) = wE / 2 + 1 / 2 * (P.expect d + P.expect γ - 0) := by
    rw [← rc_expect_add, ← rw_expect_affine]
    congr 1
    funext ω
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  have e2 : P.expect (rwCompPrices γ wC) = wC + P.expect γ := by
    have := rc_expect_add P (fun _ => wC) γ
    rw [rc_expect_const] at this
    exact this
  rw [rc_expect_sub] at hwC
  rw [e1, e2, hwC]
  constructor <;> [ring; linarith]

/-! ### Infinite risk aversion: `p_w > c` -/

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`"), strict form for infinitely risk-averse retailers: if `var(d − γ) > 0`,
every optimal exclusive-territory tariff has `p_w > c`, so the average exclusive-territory price
is strictly above the competitive one. -/
theorem claim_4_6_1_k_strict_min {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) (hv : 0 < rwVar P (fun ω => d ω - γ ω)) {w A : ℝ}
    (hE : IsRWTerrOptimal (IsRCParticipatingMin P) P d γ n c w A) : c < w := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcw := claim_4_6_1_k_wholesale hn hx (rw_min_accept P) hE
  rcases hcw.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  set x : Ω → ℝ := fun ω => d ω - γ ω with hxdef
  set m := P.expect x with hm
  obtain ⟨ω₀, hω₀P⟩ := rc_exists_pos P
  obtain ⟨ωs, hωs, hmins⟩ := Finset.exists_min_image (Finset.univ.filter fun ω => 0 < P.prob ω)
    x ⟨ω₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hω₀P⟩⟩
  have hωsP : 0 < P.prob ωs := (Finset.mem_filter.1 hωs).2
  obtain ⟨ωa, -, hmina⟩ := Finset.exists_min_image Finset.univ x ⟨ω₀, Finset.mem_univ _⟩
  have hsupp : ∀ ω, 0 < P.prob ω → x ωs ≤ x ω := fun ω hω =>
    hmins ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hω⟩)
  have hall : ∀ ω, x ωa ≤ x ω := fun ω => hmina ω (Finset.mem_univ _)
  have hxa : c < x ωa := hx ωa
  have has : x ωa ≤ x ωs := hall ωs
  -- the mean exceeds the support minimum
  have hterm : ∀ ω, 0 ≤ P.prob ω * (x ω - x ωs) := fun ω => by
    rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
    · exact mul_nonneg hp.le (by linarith [hsupp ω hp])
    · rw [← hp, zero_mul]
  have hmxs : x ωs < m := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ ω, P.prob ω * (x ω - x ωs) = m - x ωs := by
      have := rw_expect_affine P x 0 1 (x ωs)
      simp only [zero_add, one_mul] at this
      exact this
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hterm ω).1
      (le_antisymm (by linarith) (Finset.sum_nonneg fun ω _ => hterm ω))
    have hmeq : m = x ωs := by
      have := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => hterm ω
      linarith
    have hv0 : rwVar P x = 0 := by
      simp only [rwVar, RCDist.expect]
      rw [show (∑ ω, P.prob ω * x ω) = m from rfl, hmeq]
      refine Finset.sum_eq_zero fun ω hω => ?_
      rw [sq, ← mul_assoc, hz ω hω, zero_mul]
    rw [hxdef] at hv0
    linarith
  -- the improving tariff
  set δ := min (x ωa - c) (m - x ωs) / 2 with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ1 : δ < x ωa - c := by
    have := min_le_left (x ωa - c) (m - x ωs)
    rw [hδ]
    linarith
  have hδ2 : δ < 2 * (m - x ωs) := by
    have := min_le_right (x ωa - c) (m - x ωs)
    rw [hδ]
    linarith
  have hfeas : ∀ ω, c + δ < d ω - γ ω := fun ω => by
    have := hall ω
    simp only [hxdef] at this
    linarith
  have hacc : IsRCParticipatingMin P (rwRetailProfit d γ (rwTerrPrices d γ (c + δ)) n (c + δ)
      (1 / (4 * n) * (x ωs - (c + δ)) ^ 2)) := by
    intro ω hω
    rw [rw_retail_terr d γ hn]
    have h1 := hsupp ω hω
    have h2 : (x ωs - (c + δ)) ^ 2 ≤ (d ω - γ ω - (c + δ)) ^ 2 := by
      simp only [hxdef] at h1 ⊢
      nlinarith
    have hk : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hk]
  have hopt := hE.2.2 _ _ hfeas hacc
  rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm] at hopt
  have hAc := hE.2.1 ωs hωsP
  rw [rw_retail_terr d γ hn] at hAc
  have e : (n : ℝ) * (1 / (4 * n) * (x ωs - (c + δ)) ^ 2) = (x ωs - (c + δ)) ^ 2 / 4 := by
    field_simp
  have hnA : (n : ℝ) * A ≤ (x ωs - c) ^ 2 / 4 := by
    have h3 := mul_le_mul_of_nonneg_left (by linarith :
      A ≤ 1 / (4 * n) * (d ωs - γ ωs - c) ^ 2) hn'.le
    have e3 : (n : ℝ) * (1 / (4 * n) * (d ωs - γ ωs - c) ^ 2) = (x ωs - c) ^ 2 / 4 := by
      simp only [hxdef]
      field_simp
    linarith
  rw [e] at hopt
  nlinarith [mul_pos hδpos (by linarith : (0 : ℝ) < 2 * (m - x ωs) - δ)]

/-! ### Instances of the hypothesis bundles -/

/-- Instance of `claim_4_6_1_prop2` (Tirole, p. 192): two equally likely states `d ∈ {1, 3}`,
`γ = c = 0`, one risk-neutral retailer; the optimal competitive tariff is `(1, 0)`, the optimal
exclusive-territory tariff `(0, 5/4)`, and integrated sales are positive. -/
theorem claim_4_6_1_prop2_instance :
    IsRWCompOptimal (IsRCParticipating rcCoin id) rcCoin ![1, 3] (fun _ => 0) 1 0 1 0 ∧
    IsRWTerrOptimal (IsRCParticipating rcCoin id) rcCoin ![1, 3] (fun _ => 0) 1 0 0 (5 / 4) ∧
    (∀ ω, (0 : ℝ) < (![1, 3] : Fin 2 → ℝ) ω - 0) ∧
    rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) = 1 := by
  have hm : rcCoin.expect (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) = 2 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hv : rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) = 1 := by
    simp only [rwVar, hm]
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hx : ∀ ω, (0 : ℝ) < (![1, 3] : Fin 2 → ℝ) ω - 0 := by
    intro ω
    fin_cases ω <;> norm_num
  have hC := rw_comp_optimal_of (acc := IsRCParticipating rcCoin id) rcCoin ![1, 3]
    (fun _ => 0) one_pos 0 (rw_concave_comp_iff rcCoin strictMono_id _ _ 1)
  have hE := rw_terr_optimal_riskNeutral rcCoin ![1, 3] (fun _ => 0) one_pos hx
  rw [hm] at hC
  rw [hm, hv] at hE
  norm_num at hC hE
  exact ⟨hC, hE, hx, hv⟩

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "even when the manufacturer prefers exclusive
territories, a social planner will want to prohibit this restraint"). In the instance of
`claim_4_6_1_prop2_instance` the manufacturer earns `5/4` under exclusive territories and `1`
under competition, while aggregate welfare is `15/8` under exclusive territories and `2` under
competition. -/
theorem claim_4_6_1_prop2_planner :
    rwManufProfit rcCoin ![1, 3] (rwCompPrices (fun _ => 0) 1) 1 0 1 0 = 1 ∧
    rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0 (5 / 4) = 5 / 4 ∧
    rwAggWelfare rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0)
      (rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0 (5 / 4)) =
        15 / 8 ∧
    rwAggWelfare rcCoin ![1, 3] (rwCompPrices (fun _ => 0) 1)
      (rwManufProfit rcCoin ![1, 3] (rwCompPrices (fun _ => 0) 1) 1 0 1 0) = 2 := by
  simp only [rwAggWelfare, rwExpSurplus, rwManufProfit, rwSurplus, rwCompPrices, rwTerrPrices,
    rwTerrPrice, rcManufacturerProfit, RCDist.expect, rcCoin, Fin.sum_univ_two]
  norm_num

/-- Instance for infinitely risk-averse retailers (Tirole, p. 192): `d ∈ {2, 4}` equally likely,
`γ = c = 0`, one retailer. The optimal exclusive-territory tariff is `(1, 1/4)` (so `p_w = 1 > c`,
as `claim_4_6_1_k_strict_min` requires), the optimal competitive tariff `(3/2, 0)`, and
`var(d − γ) = 1 > 0`: the hypotheses of `claim_4_6_1_prop2_min` and
`claim_4_6_1_k_strict_min` hold. -/
theorem claim_4_6_1_k_strict_min_instance :
    IsRWTerrOptimal (IsRCParticipatingMin rcCoin) rcCoin ![2, 4] (fun _ => 0) 1 0 1 (1 / 4) ∧
    IsRWCompOptimal (IsRCParticipatingMin rcCoin) rcCoin ![2, 4] (fun _ => 0) 1 0 (3 / 2) 0 ∧
    (∀ ω, (0 : ℝ) < (![2, 4] : Fin 2 → ℝ) ω - 0) ∧
    0 < rwVar rcCoin (fun ω => (![2, 4] : Fin 2 → ℝ) ω - 0) := by
  have hm : rcCoin.expect (fun ω => (![2, 4] : Fin 2 → ℝ) ω - 0) = 3 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hv : rwVar rcCoin (fun ω => (![2, 4] : Fin 2 → ℝ) ω - 0) = 1 := by
    simp only [rwVar, hm]
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hx : ∀ ω, (0 : ℝ) < (![2, 4] : Fin 2 → ℝ) ω - 0 := by
    intro ω
    fin_cases ω <;> norm_num
  have hC := rw_comp_optimal_of (acc := IsRCParticipatingMin rcCoin) rcCoin ![2, 4]
    (fun _ => 0) one_pos 0 (rw_min_comp_iff rcCoin _ _ 1)
  rw [hm] at hC
  norm_num at hC
  refine ⟨⟨fun ω => by fin_cases ω <;> norm_num, fun ω _ => ?_, fun w' A' _ h' => ?_⟩,
    hC, hx, by rw [hv]; norm_num⟩
  · rw [rw_retail_terr _ _ one_pos]
    fin_cases ω <;> norm_num
  · have h0 : 0 ≤ 1 / (4 * ((1 : ℕ) : ℝ)) * ((![2, 4] : Fin 2 → ℝ) 0 - 0 - w') ^ 2 - A' := by
      have := h' 0 (by simp only [rcCoin]; norm_num)
      rwa [rw_retail_terr _ _ one_pos] at this
    rw [rw_manuf_terr _ _ _ one_pos, rw_manuf_terr _ _ _ one_pos, hm]
    norm_num at h0 ⊢
    nlinarith [sq_nonneg (w' - 1)]

/-! ### Footnote 48: resale price maintenance -/

/-- The manufacturer's optimal RPM contract `(p_w, A, p₀)` (Tirole, fn 48, p. 192): the retail
price is fixed at `p₀` in every state, the contract is accepted, and it is at least as profitable
as every accepted RPM contract. -/
def IsRWRPMOptimal (acc : (Ω → ℝ) → Prop) (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ)
    (c w A p₀ : ℝ) : Prop :=
  acc (rwRetailProfit d γ (fun _ => p₀) n w A) ∧
    ∀ w' A' p₀', acc (rwRetailProfit d γ (fun _ => p₀') n w' A') →
      rwManufProfit P d (fun _ => p₀') n c w' A' ≤ rwManufProfit P d (fun _ => p₀) n c w A

/-- Expected total (vertical-structure) profit at the retail prices `p`:
`E[(p − c − γ)(d − p)]`. -/
def rwTotalProfit (P : RCDist Ω) (d γ p : Ω → ℝ) (c : ℝ) : ℝ :=
  P.expect (fun ω => (p ω - c - γ ω) * (d ω - p ω))

/-- The manufacturer's profit is the total profit less the retailers' expected profits. -/
theorem rw_manuf_split (P : RCDist Ω) (d γ p : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwManufProfit P d p n c w A =
      rwTotalProfit P d γ p c - n * P.expect (rwRetailProfit d γ p n w A) := by
  have e : (fun ω => rcManufacturerProfit n c w A ((d ω - p ω) / n)) = fun ω =>
      (p ω - c - γ ω) * (d ω - p ω) - n * rwRetailProfit d γ p n w A ω := by
    funext ω
    exact rc_profit_split hn c w (γ ω) A (p ω) (d ω - p ω)
  rw [rwManufProfit, e, rc_expect_sub, rc_expect_const_mul, rwTotalProfit]

/-- The RPM total profit is a concave quadratic in `p₀` with vertex `p* = (dᵉ + c + γᵉ)/2`:
`T(p₀) = T(p*) − (p₀ − p*)²`. -/
theorem rw_rpm_total (P : RCDist Ω) (d γ : Ω → ℝ) (c p₀ : ℝ) :
    rwTotalProfit P d γ (fun _ => p₀) c = rwTotalProfit P d γ
      (fun _ => (P.expect d + c + P.expect γ) / 2) c -
        (p₀ - (P.expect d + c + P.expect γ) / 2) ^ 2 := by
  have h := rc_expect_sub P (fun ω => (p₀ - c - γ ω) * (d ω - p₀))
    (fun ω => ((P.expect d + c + P.expect γ) / 2 - c - γ ω) *
      (d ω - (P.expect d + c + P.expect γ) / 2))
  have e : (fun ω => (p₀ - c - γ ω) * (d ω - p₀) - ((P.expect d + c + P.expect γ) / 2 - c -
      γ ω) * (d ω - (P.expect d + c + P.expect γ) / 2)) =
      fun ω => 0 + (p₀ - (P.expect d + c + P.expect γ) / 2) * ((d ω + γ ω) -
        (p₀ + (P.expect d + c + P.expect γ) / 2 - c)) := by
    funext ω
    ring
  rw [e, rw_expect_affine, rc_expect_add] at h
  simp only [rwTotalProfit]
  linear_combination -h

/-- The RPM total profit at the vertex in terms of variances:
`T(p*) = (E(d − γ) − c)²/4 + [var(d − γ) − var d − var γ]/2`. -/
theorem rw_rpm_total_vertex (P : RCDist Ω) (d γ : Ω → ℝ) (c : ℝ) :
    rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c =
      (P.expect (fun ω => d ω - γ ω) - c) ^ 2 / 4 +
        (rwVar P (fun ω => d ω - γ ω) - rwVar P d - rwVar P γ) / 2 := by
  set ps := (P.expect d + c + P.expect γ) / 2 with hps
  have e : (fun ω => (ps - c - γ ω) * (d ω - ps)) = fun ω =>
      (1 / 2 * ((d ω - γ ω) - c) ^ 2 + (-(1 / 2)) * (γ ω - (ps - c)) ^ 2) +
        (-(1 / 2)) * (d ω - ps) ^ 2 := by
    funext ω
    ring
  rw [rwTotalProfit, e, rc_expect_add, rc_expect_add, rw_expect_mul_sq_sub,
    rw_expect_mul_sq_sub, rw_expect_mul_sq_sub, rc_expect_sub, hps]
  ring

/-- Risk-neutral retailers: the RPM contract `(c, T(p*)/n, p*)`, `p* = (dᵉ + c + γᵉ)/2`, is
optimal (an instance of `IsRWRPMOptimal`). -/
theorem rw_rpm_optimal_riskNeutral (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    IsRWRPMOptimal (IsRCParticipating P id) P d γ n c c
      (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n)
      ((P.expect d + c + P.expect γ) / 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ps := (P.expect d + c + P.expect γ) / 2 with hps
  have hid : ∀ r : Ω → ℝ, IsRCParticipating P id r ↔ 0 ≤ P.expect r := fun r => Iff.rfl
  have hr : P.expect (rwRetailProfit d γ (fun _ => ps) n c
      (rwTotalProfit P d γ (fun _ => ps) c / n)) = 0 := by
    have e : rwRetailProfit d γ (fun _ => ps) n c (rwTotalProfit P d γ (fun _ => ps) c / n) =
        fun ω => 1 / n * ((ps - c - γ ω) * (d ω - ps)) -
          rwTotalProfit P d γ (fun _ => ps) c / n := by
      funext ω
      simp only [rwRetailProfit, rcRetailerProfit]
      ring
    rw [e, rc_expect_sub P (fun ω => 1 / n * ((ps - c - γ ω) * (d ω - ps))), rc_expect_const,
      rc_expect_const_mul]
    simp only [rwTotalProfit]
    ring
  refine ⟨(hid _).2 hr.ge, fun w' A' p₀' h' => ?_⟩
  rw [hid] at h'
  rw [rw_manuf_split P d γ _ hn, rw_manuf_split P d γ _ hn, hr, mul_zero, sub_zero,
    rw_rpm_total P d γ c p₀', ← hps]
  nlinarith [mul_nonneg hn'.le h', sq_nonneg (p₀' - ps)]

/-- Risk-neutral retailers: every optimal RPM contract fixes `p₀ = p* = (dᵉ + c + γᵉ)/2` and gives
the manufacturer the total profit `T(p*)`. -/
theorem rw_rpm_optimal_eq {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c w A p₀ : ℝ}
    (hR : IsRWRPMOptimal (IsRCParticipating P id) P d γ n c w A p₀) :
    p₀ = (P.expect d + c + P.expect γ) / 2 ∧ rwManufProfit P d (fun _ => p₀) n c w A =
      rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 := rw_rpm_optimal_riskNeutral P d γ hn c
  have h1 := hR.2 _ _ _ h0.1
  have hr : 0 ≤ P.expect (rwRetailProfit d γ (fun _ => p₀) n w A) := hR.1
  rw [rw_manuf_split P d γ _ hn, rw_manuf_split P d γ _ hn] at h1
  have hr0 : P.expect (rwRetailProfit d γ (fun _ => (P.expect d + c + P.expect γ) / 2) n c
      (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n)) = 0 := by
    have := h0.1
    have hmax := h0.2 w A p₀ hR.1
    rw [rw_manuf_split P d γ _ hn, rw_manuf_split P d γ _ hn] at hmax
    have h0' : 0 ≤ P.expect (rwRetailProfit d γ (fun _ => (P.expect d + c + P.expect γ) / 2) n
        c (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n)) := this
    have e : rwRetailProfit d γ (fun _ => (P.expect d + c + P.expect γ) / 2) n c
        (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n) =
        fun ω => 1 / n * (((P.expect d + c + P.expect γ) / 2 - c - γ ω) *
          (d ω - (P.expect d + c + P.expect γ) / 2)) -
          rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n := by
      funext ω
      simp only [rwRetailProfit, rcRetailerProfit]
      ring
    rw [e, rc_expect_sub, rc_expect_const, rc_expect_const_mul]
    simp only [rwTotalProfit]
    ring
  rw [hr0, mul_zero, sub_zero, rw_rpm_total P d γ c p₀] at h1
  have hnr := mul_nonneg hn'.le hr
  have hsq : (p₀ - (P.expect d + c + P.expect γ) / 2) ^ 2 ≤ 0 := by nlinarith
  have hp := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  refine ⟨by linarith, ?_⟩
  rw [rw_manuf_split P d γ _ hn, rw_rpm_total P d γ c p₀, hp]
  nlinarith

/-- Expected surplus under RPM at `p₀`: `[(dᵉ − p₀)² + var d]/2`. -/
theorem rw_surplus_rpm (P : RCDist Ω) (d : Ω → ℝ) (p₀ : ℝ) :
    rwExpSurplus P d (fun _ => p₀) = 1 / 2 * ((P.expect d - p₀) ^ 2 + rwVar P d) := by
  have e : (fun ω => rwSurplus ((fun _ => p₀) ω) (d ω)) = fun ω => 1 / 2 * (d ω - p₀) ^ 2 := by
    funext ω
    simp only [rwSurplus]
    ring
  rw [rwExpSurplus, e, rw_expect_mul_sq_sub]

/-- **Footnote 48, welfare** (Tirole, p. 192: "for linear demand ... aggregate welfare [is]
higher under competition than under RPM"), risk-neutral retailers: at the optimal contracts,
welfare under RPM falls short of welfare under competition by exactly `var γ/2 ≥ 0` (strict iff
the retail cost is uncertain). -/
theorem footnote_4_48_welfare {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c wC AC w A p₀ : ℝ} (hC : IsRWCompOptimal (IsRCParticipating P id) P d γ n c wC AC)
    (hR : IsRWRPMOptimal (IsRCParticipating P id) P d γ n c w A p₀) :
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) -
        rwVar P γ / 2 ∧
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) := by
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P strictMono_id d γ n) hC
  obtain ⟨hp, hprof⟩ := rw_rpm_optimal_eq hn hR
  have hvγ := rw_var_nonneg P γ
  have e : rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) -
        rwVar P γ / 2 := by
    simp only [rwAggWelfare]
    rw [hprof, rw_rpm_total_vertex, rw_surplus_rpm, rw_surplus_comp, rw_manuf_comp P d γ hn, hwC,
      hAC, hp, rc_expect_sub]
    ring
  exact ⟨e, by linarith⟩

/-- **Footnote 48, consumer surplus, precise version** (Tirole, p. 192), risk-neutral retailers:
at the optimal contracts the average consumption is the same under RPM and competition, and
expected consumer surplus is higher under competition by `[var(d − γ) − var d]/2`; so it is
(weakly) higher under competition iff `var(d − γ) ≥ var d`, e.g. when `d` and `γ` are
uncorrelated. -/
theorem footnote_4_48_surplus {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c wC AC w A p₀ : ℝ} (hC : IsRWCompOptimal (IsRCParticipating P id) P d γ n c wC AC)
    (hR : IsRWRPMOptimal (IsRCParticipating P id) P d γ n c w A p₀) :
    rwExpSurplus P d (rwCompPrices γ wC) - rwExpSurplus P d (fun _ => p₀) =
      (rwVar P (fun ω => d ω - γ ω) - rwVar P d) / 2 ∧
    (rwExpSurplus P d (fun _ => p₀) ≤ rwExpSurplus P d (rwCompPrices γ wC) ↔
      rwVar P d ≤ rwVar P (fun ω => d ω - γ ω)) := by
  obtain ⟨hwC, -⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P strictMono_id d γ n) hC
  obtain ⟨hp, -⟩ := rw_rpm_optimal_eq hn hR
  have e : rwExpSurplus P d (rwCompPrices γ wC) - rwExpSurplus P d (fun _ => p₀) =
      (rwVar P (fun ω => d ω - γ ω) - rwVar P d) / 2 := by
    rw [rw_surplus_rpm, rw_surplus_comp, hwC, hp, rc_expect_sub]
    ring
  refine ⟨e, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Footnote 48, counterexample** (Tirole, p. 192: "the expected net consumer surplus ... [is]
higher under competition than under RPM" is false in general). Risk-neutral retailer,
`(d, γ) ∈ {(9, 5), (11, 7)}` equally likely (perfectly correlated), `c = 0`: the optimal RPM
contract fixes `p₀ = 8` (fee `3`) and gives expected consumer surplus `5/2`, while the optimal
competitive contract (`p_w = 2`, no fee) gives `2`. Welfare is still higher under competition
(`footnote_4_48_welfare`). -/
theorem footnote_4_48_counterexample :
    IsRWRPMOptimal (IsRCParticipating rcCoin id) rcCoin ![9, 11] ![5, 7] 1 0 0 3 8 ∧
    IsRWCompOptimal (IsRCParticipating rcCoin id) rcCoin ![9, 11] ![5, 7] 1 0 2 0 ∧
    rwExpSurplus rcCoin ![9, 11] (fun _ => 8) = 5 / 2 ∧
    rwExpSurplus rcCoin ![9, 11] (rwCompPrices ![5, 7] 2) = 2 := by
  have hd : rcCoin.expect ![9, 11] = 10 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hγ : rcCoin.expect ![5, 7] = 6 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hx : rcCoin.expect (fun ω => (![9, 11] : Fin 2 → ℝ) ω - (![5, 7] : Fin 2 → ℝ) ω) = 4 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hT : rwTotalProfit rcCoin ![9, 11] ![5, 7] (fun _ => 8) 0 = 3 := by
    simp only [rwTotalProfit, RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hR := rw_rpm_optimal_riskNeutral rcCoin ![9, 11] ![5, 7] one_pos 0
  have hC := rw_comp_optimal_of (acc := IsRCParticipating rcCoin id) rcCoin ![9, 11] ![5, 7]
    one_pos 0 (rw_concave_comp_iff rcCoin strictMono_id _ _ 1)
  rw [hd, hγ] at hR
  rw [hx] at hC
  norm_num at hR hC
  rw [hT] at hR
  refine ⟨by simpa using hR, hC, ?_, ?_⟩
  · simp only [rwExpSurplus, rwSurplus, RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  · simp only [rwExpSurplus, rwSurplus, rwCompPrices, RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num

/-! ### Whinston's analogy: Robinson's theorem (p. 193) -/

/-- Ch 3's welfare `∑ Sᵢ(pᵢ) + ∑ (pᵢ − c')Dᵢ(pᵢ)` for the markets `Dω(x) = P(ω)d(ω) − P(ω)x`
(a group of consumers of size `P(ω)` per demand state), with marginal cost `c' = c + γ₀`, is the
expected total surplus `E[S(p, d) + (p − c − γ₀)(d − p)]`. -/
theorem rw_welfareCRS_eq (P : RCDist Ω) (d p : Ω → ℝ) (c γ₀ : ℝ) :
    PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀) p =
      P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ₀) * (d ω - p ω)) := by
  have hcs : ∀ ω, PriceDiscrimination.consSurplus (fun x => P.prob ω * d ω - P.prob ω * x)
      (d ω) (p ω) = P.prob ω * ((d ω - p ω) ^ 2 / 2) := fun ω => by
    have h := PriceDiscrimination.consSurplus_linear_sub (P.prob ω * d ω) (P.prob ω) (d ω)
      (p ω) (d ω)
    have h0 : PriceDiscrimination.consSurplus (fun x => P.prob ω * d ω - P.prob ω * x) (d ω)
        (d ω) = 0 := intervalIntegral.integral_same
    rw [h0, sub_zero] at h
    rw [h]
    ring
  simp only [PriceDiscrimination.welfareCRS, RCDist.expect, rwSurplus, hcs,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Claim** (Whinston's analogy; Tirole, §4.6.1.3, p. 193). Risk-neutral retailers, demand
shocks only (`γ ≡ γ₀`), every state of positive probability. Think of demand state `ω` as a
market of consumers of size `P(ω)`, demand `aω − bω p` with `aω = P(ω)d(ω)`, `bω = P(ω)`, and
marginal cost `c' = c + γ₀`. Then:
* exclusive territories (optimal, so `p_w = c`) yield Ch 3's third-degree discriminatory prices
  `(aω + c'bω)/2bω` (the monopoly price for each `d`);
* competition (optimal) yields Ch 3's uniform price `(∑a + c'∑b)/2∑b`, independent of `d`;
* aggregate welfare under each arrangement is Ch 3's `welfareCRS` at those prices;
* so Proposition 2 here is Robinson's theorem `claim_3_2_2_1_d` (uniform pricing dominates
  third-degree discrimination for linear demands), strictly when `d` is not constant. -/
theorem claim_4_6_1_l {P : RCDist Ω} (hP : ∀ ω, 0 < P.prob ω) {d : Ω → ℝ} {γ₀ c : ℝ} {n : ℕ}
    (hn : 0 < n) (hx : ∀ ω, c < d ω - γ₀) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P id) P d (fun _ => γ₀) n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P id) P d (fun _ => γ₀) n c wE AE) :
    (∀ ω, rwTerrPrices d (fun _ => γ₀) wE ω =
      (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω)) ∧
    (∀ ω : Ω, rwCompPrices (fun _ : Ω => γ₀) wC ω =
      (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω)) ∧
    rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
        (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun ω => (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω)) ∧
    rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
        (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun _ => (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω)) ∧
    rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
        (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
        (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) ∧
    ((∃ ω, d ω ≠ P.expect d) →
      rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
          (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
          (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : Nonempty Ω := ⟨(rc_exists_pos P).choose⟩
  have hwE : wE = c := claim_4_6_1_k_riskNeutral hn hx hE
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn
    (rw_concave_comp_iff P strictMono_id d (fun _ => γ₀) n) hC
  have hsum1 : ∑ ω, P.prob ω = 1 := P.prob_sum
  have hsumd : ∑ ω, P.prob ω * d ω = P.expect d := rfl
  have hmx : P.expect (fun ω => d ω - γ₀) = P.expect d - γ₀ := by
    rw [rc_expect_sub P d (fun _ => γ₀), rc_expect_const]
  -- prices
  have hdisc : ∀ ω, (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω) =
      (d ω + c + γ₀) / 2 := fun ω => by
    have := (hP ω).ne'
    field_simp
    ring
  have hunif : (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω) =
      (P.expect d + c + γ₀) / 2 := by
    rw [hsum1, hsumd]
    ring
  have hpE : ∀ ω, rwTerrPrices d (fun _ => γ₀) wE ω =
      (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω) := fun ω => by
    rw [hdisc, hwE]
    simp only [rwTerrPrices, rwTerrPrice]
  have hpC : ∀ ω : Ω, rwCompPrices (fun _ : Ω => γ₀) wC ω =
      (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω) := fun ω => by
    rw [hunif, hwC, hmx]
    simp only [rwCompPrices]
    ring
  -- the retailers' expected profits are zero at the optima
  have hrE : P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE
      AE) = 0 := by
    have h0 : 0 ≤ P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n
        wE AE) := hE.2.1
    set r := P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE AE)
      with hr
    have hacc : IsRCParticipating P id
        (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE (AE + r)) := by
      change 0 ≤ P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE
        (AE + r))
      rw [rw_retail_terr_expect P d _ hn] at hr ⊢
      linarith
    have h1 := hE.2.2 wE (AE + r) hE.1 hacc
    rw [rw_manuf_terr P d _ hn, rw_manuf_terr P d _ hn] at h1
    nlinarith
  have hrC : P.expect (rwRetailProfit d (fun _ => γ₀) (rwCompPrices (fun _ => γ₀) wC) n wC
      AC) = 0 := by
    rw [rw_retail_comp, rc_expect_const, hAC, neg_zero]
  have hWE : rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
      (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun ω => (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω)) := by
    rw [(claim_4_6_1_welfare P d (fun _ => γ₀) _ hn c wE AE).2 hrE, rw_welfareCRS_eq]
    simp only [hpE]
  have hWC : rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
      (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun _ => (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω)) := by
    rw [(claim_4_6_1_welfare P d (fun _ => γ₀) _ hn c wC AC).2 hrC, rw_welfareCRS_eq]
    simp only [hpC]
  obtain ⟨-, hle, hlt⟩ := PriceDiscrimination.claim_3_2_2_1_d (a := fun ω => P.prob ω * d ω)
    (b := fun ω => P.prob ω) (c := c + γ₀) hP d
  refine ⟨hpE, hpC, hWE, hWC, ?_, fun ⟨ω, hω⟩ => ?_⟩
  · rw [hWE, hWC]
    exact hle
  · rw [hWE, hWC]
    refine hlt ⟨ω, ?_⟩
    rw [hdisc, hunif]
    intro h
    exact hω (by linarith)

/-! ### Smooth strictly concave `U`: strict `p_w > c` (p. 192) -/

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`"), the first-order perturbation. Let `U` be differentiable with a strictly
decreasing, positive derivative `U'` (smooth, strictly concave, strictly increasing), integrated
sales positive (`c < d − γ`) in every state and `var(d − γ) > 0`. Then every accepted
exclusive-territory tariff `(c, A)` is strictly beaten by an accepted tariff `(c + δ, A − kδ)`
with a small `δ > 0`: retailers' marginal utility is low exactly when their sales are high, so
the covariance `E[U'(r)(d − γ)] < E U'(r) E(d − γ)` makes a higher wholesale price a cheaper way
to pay them. -/
theorem claim_4_6_1_k_strict_improve {P : RCDist Ω} {U U' : ℝ → ℝ}
    (hU : ∀ y, HasDerivAt U (U' y) y) (hanti : StrictAnti U') (hpos : ∀ y, 0 < U' y)
    {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hv : 0 < rwVar P (fun ω => d ω - γ ω)) {A : ℝ}
    (hacc : IsRCParticipating P U (rwRetailProfit d γ (rwTerrPrices d γ c) n c A)) :
    ∃ w' A', c < w' ∧ (∀ ω, w' < d ω - γ ω) ∧
      IsRCParticipating P U (rwRetailProfit d γ (rwTerrPrices d γ w') n w' A') ∧
      rwManufProfit P d (rwTerrPrices d γ c) n c c A <
        rwManufProfit P d (rwTerrPrices d γ w') n c w' A' := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hUmono : StrictMono U := strictMono_of_deriv_pos fun y => by
    rw [(hU y).deriv]
    exact hpos y
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set r0 : Ω → ℝ := fun ω => 1 / (4 * n) * (d ω - γ ω - c) ^ 2 - A with hr0
  have hr0eq : rwRetailProfit d γ (rwTerrPrices d γ c) n c A = r0 := rw_retail_terr d γ hn c A
  rw [hr0eq] at hacc
  obtain ⟨ω₀, hω₀⟩ := rc_exists_pos P
  -- the mean exceeds `c`
  have hmc : c < m := by
    have h1 : 0 < P.expect (fun ω => (d ω - γ ω) - c) :=
      Finset.sum_pos' (fun ω _ => mul_nonneg (P.prob_nonneg ω) (by linarith [hx ω]))
        ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (by linarith [hx ω₀])⟩
    rw [rc_expect_sub, rc_expect_const] at h1
    linarith
  -- expected marginal utility and its covariance with sales
  set EUp := P.expect (fun ω => U' (r0 ω)) with hEUp
  set EUx := P.expect (fun ω => U' (r0 ω) * (d ω - γ ω - c)) with hEUx
  have hEUp0 : 0 < EUp :=
    Finset.sum_pos' (fun ω _ => mul_nonneg (P.prob_nonneg ω) (hpos _).le)
      ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (hpos _)⟩
  set b := U' (1 / (4 * n) * (m - c) ^ 2 - A) with hb
  have hdev : ∃ ω, 0 < P.prob ω ∧ d ω - γ ω ≠ m := by
    by_contra hcon
    push Not at hcon
    have h0 : rwVar P (fun ω => d ω - γ ω) = 0 := by
      simp only [rwVar, RCDist.expect]
      refine Finset.sum_eq_zero fun ω _ => ?_
      rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
      · rw [show (∑ ω, P.prob ω * (d ω - γ ω)) = m from rfl, hcon ω hp, sub_self]
        ring
      · rw [← hp, zero_mul]
    linarith
  have hterm : ∀ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) ≤ 0 ∧
      (0 < P.prob ω → d ω - γ ω ≠ m →
        P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) < 0) := by
    intro ω
    have hk : (0 : ℝ) < 1 / (4 * n) := by positivity
    have hxc := hx ω
    have key : (U' (r0 ω) - b) * ((d ω - γ ω) - m) ≤ 0 ∧
        (d ω - γ ω ≠ m → (U' (r0 ω) - b) * ((d ω - γ ω) - m) < 0) := by
      rcases lt_trichotomy (d ω - γ ω) m with hlt | heq | hgt
      · have hsq : (d ω - γ ω - c) ^ 2 < (m - c) ^ 2 := by nlinarith
        have hr : r0 ω < 1 / (4 * n) * (m - c) ^ 2 - A := by
          simp only [hr0]
          linarith [mul_lt_mul_of_pos_left hsq hk]
        have := hanti hr
        exact ⟨by nlinarith, fun _ => by nlinarith⟩
      · rw [heq, sub_self, mul_zero]
        exact ⟨le_rfl, fun h => absurd rfl h⟩
      · have hsq : (m - c) ^ 2 < (d ω - γ ω - c) ^ 2 := by nlinarith
        have hr : 1 / (4 * n) * (m - c) ^ 2 - A < r0 ω := by
          simp only [hr0]
          linarith [mul_lt_mul_of_pos_left hsq hk]
        have := hanti hr
        exact ⟨by nlinarith, fun _ => by nlinarith⟩
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (P.prob_nonneg ω) key.1, fun hp hne => ?_⟩
    exact mul_neg_of_pos_of_neg hp (key.2 hne)
  have hcovsum : ∑ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) < 0 := by
    obtain ⟨ω₁, hp₁, hne₁⟩ := hdev
    have := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun ω => P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m))) (g := fun _ => 0)
      (fun ω _ => (hterm ω).1) ⟨ω₁, Finset.mem_univ _, (hterm ω₁).2 hp₁ hne₁⟩
    simpa using this
  have hcovid : ∑ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) =
      EUx - (m - c) * EUp := by
    have e : ∀ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) =
        P.prob ω * (U' (r0 ω) * (d ω - γ ω - c)) - (m - c) * (P.prob ω * U' (r0 ω)) -
          b * (P.prob ω * (d ω - γ ω)) + (b * m) * P.prob ω := fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, P.prob_sum]
    simp only [hEUx, hEUp, hm, RCDist.expect]
    ring
  set q := EUx / EUp with hq
  have hqEU : q * EUp = EUx := div_mul_cancel₀ EUx hEUp0.ne'
  have hqlt : q < m - c := by
    rw [hq, div_lt_iff₀ hEUp0]
    linarith
  -- the perturbation
  set k := ((m - c) + q) / (4 * n) with hk
  set t : Ω → ℝ := fun ω => k - (d ω - γ ω - c) / (2 * n) with ht
  set φ : ℝ → ℝ := fun δ => ∑ ω, P.prob ω * U (r0 ω + δ * t ω) with hφ
  have hder : HasDerivAt φ (∑ ω, P.prob ω * (U' (r0 ω) * t ω)) 0 := by
    refine HasDerivAt.fun_sum fun ω _ => ?_
    have h1 : HasDerivAt (fun δ => r0 ω + δ * t ω) (t ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t ω)).const_add (r0 ω)
    have h2 := (hU (r0 ω + 0 * t ω)).comp 0 h1
    rw [zero_mul, add_zero] at h2
    exact h2.const_mul (P.prob ω)
  have hφ' : ∑ ω, P.prob ω * (U' (r0 ω) * t ω) = EUp * ((m - c) - q) / (4 * n) := by
    have e : ∀ ω, P.prob ω * (U' (r0 ω) * t ω) =
        k * (P.prob ω * U' (r0 ω)) - 1 / (2 * n) * (P.prob ω * (U' (r0 ω) * (d ω - γ ω - c))) :=
      fun ω => by simp only [ht]; ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    change k * EUp - 1 / (2 * n) * EUx = _
    rw [← hqEU, hk]
    field_simp
    ring
  have hφpos : 0 < ∑ ω, P.prob ω * (U' (r0 ω) * t ω) := by
    rw [hφ']
    exact div_pos (mul_pos hEUp0 (by linarith)) (by positivity)
  obtain ⟨ωa, -, hmina⟩ := Finset.exists_min_image Finset.univ (fun ω => d ω - γ ω)
    ⟨ω₀, Finset.mem_univ _⟩
  set ε := min (d ωa - γ ωa - c) (((m - c) - q) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith [hx ωa]) (by linarith)
  have hev1 := hder.tendsto_slope_zero_right.eventually (lt_mem_nhds hφpos)
  obtain ⟨δ, hδ1, hδ2⟩ := (hev1.and (Ioo_mem_nhdsGT hεpos)).exists
  simp only [smul_eq_mul, zero_add] at hδ1
  have hδ0 : 0 < δ := hδ2.1
  have hδε : δ < ε := hδ2.2
  have hδa : δ < d ωa - γ ωa - c := lt_of_lt_of_le hδε (min_le_left _ _)
  have hδq : δ < ((m - c) - q) / 2 := lt_of_lt_of_le hδε (min_le_right _ _)
  have hφδ : φ 0 < φ δ := by
    have h := mul_pos hδ0 hδ1
    rw [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at h
    linarith
  refine ⟨c + δ, A - k * δ, by linarith, fun ω => ?_, ?_, ?_⟩
  · have := hmina ω (Finset.mem_univ _)
    linarith
  · have hr' : ∀ ω, r0 ω + δ * t ω ≤ rwRetailProfit d γ (rwTerrPrices d γ (c + δ)) n (c + δ)
        (A - k * δ) ω := by
      intro ω
      rw [rw_retail_terr d γ hn]
      have e : 1 / (4 * n) * (d ω - γ ω - (c + δ)) ^ 2 - (A - k * δ) - (r0 ω + δ * t ω) =
          δ ^ 2 * (1 / (4 * n)) := by
        simp only [hr0, ht]
        field_simp
        ring
      have : 0 ≤ δ ^ 2 * (1 / (4 * (n : ℝ))) := by positivity
      linarith
    have h0 : φ 0 = P.expect (fun ω => U (r0 ω)) := by
      simp only [hφ, zero_mul, add_zero]
      rfl
    have h1 : φ δ ≤ P.expect (fun ω => U (rwRetailProfit d γ (rwTerrPrices d γ (c + δ)) n
        (c + δ) (A - k * δ) ω)) := rc_expect_le P fun ω => hUmono.monotone (hr' ω)
    unfold IsRCParticipating at hacc ⊢
    linarith
  · rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm]
    have hnk : (n : ℝ) * k = ((m - c) + q) / 4 := by
      rw [hk]
      field_simp
    have hgap : 0 < δ * (((m - c) - q) / 4 - δ / 2) := mul_pos hδ0 (by linarith)
    nlinarith

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`"), strict form for smooth strictly concave `U`: with `U` differentiable, `U'`
strictly decreasing and positive, integrated sales positive in every state and
`var(d − γ) > 0`, every optimal exclusive-territory tariff has `p_w > c`. -/
theorem claim_4_6_1_k_strict {P : RCDist Ω} {U U' : ℝ → ℝ}
    (hU : ∀ y, HasDerivAt U (U' y) y) (hanti : StrictAnti U') (hpos : ∀ y, 0 < U' y)
    {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hv : 0 < rwVar P (fun ω => d ω - γ ω)) {w A : ℝ}
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c w A) : c < w := by
  have hUd : Differentiable ℝ U := fun y => (hU y).differentiableAt
  have hderiv : deriv U = U' := funext fun y => (hU y).deriv
  have hconc : ConcaveOn ℝ Set.univ U :=
    Antitone.concaveOn_univ_of_deriv hUd (hderiv ▸ hanti.antitone)
  have hcw := claim_4_6_1_k_wholesale hn hx (rw_concave_accept P hconc) hE
  rcases hcw.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  obtain ⟨w', A', -, hf, hacc, hlt⟩ := claim_4_6_1_k_strict_improve hU hanti hpos hn hx hv hE.2.1
  exact absurd (hE.2.2 w' A' hf hacc) (not_le.2 hlt)

/-- Instance of `claim_4_6_1_k_strict_improve` and `claim_4_6_1_k_strict` (Tirole, p. 192):
CARA utility `U(y) = −e^{−y}` (`U' = e^{−y}` strictly decreasing and positive), two equally
likely states `d ∈ {1, 3}`, `γ = c = 0`, one retailer; the tariff `(0, 0)` is accepted and is
strictly improved upon by an accepted tariff with `p_w > 0`. -/
theorem claim_4_6_1_k_strict_instance :
    (∀ y, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-y)) y) ∧
    StrictAnti (fun y : ℝ => Real.exp (-y)) ∧ (∀ y : ℝ, 0 < Real.exp (-y)) ∧
    0 < rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) ∧
    IsRCParticipating rcCoin (fun y => -Real.exp (-y))
      (rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0) ∧
    ∃ w' A', (0 : ℝ) < w' ∧ (∀ ω, w' < (![1, 3] : Fin 2 → ℝ) ω - 0) ∧
      IsRCParticipating rcCoin (fun y => -Real.exp (-y))
        (rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) w') 1 w' A') ∧
      rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0 0 <
        rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) w') 1 0 w' A' := by
  have hU : ∀ y, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-y)) y := fun y => by
    have h := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).neg
    rw [show -(Real.exp (-y) * -1) = Real.exp (-y) by ring] at h
    exact h
  have hanti : StrictAnti (fun y : ℝ => Real.exp (-y)) := fun a b hab =>
    Real.exp_lt_exp.2 (by linarith)
  have hpos : ∀ y : ℝ, 0 < Real.exp (-y) := fun y => Real.exp_pos _
  have hv : 0 < rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) := by
    rw [claim_4_6_1_prop2_instance.2.2.2]
    norm_num
  have hx : ∀ ω, (0 : ℝ) < (![1, 3] : Fin 2 → ℝ) ω - 0 := claim_4_6_1_prop2_instance.2.2.1
  have hacc : IsRCParticipating rcCoin (fun y => -Real.exp (-y))
      (rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0) := by
    unfold IsRCParticipating
    have h := rc_expect_le rcCoin (f := fun _ => -Real.exp (-0)) (g := fun ω =>
      -Real.exp (-(rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0
        0 ω))) fun ω => by
      rw [rw_retail_terr _ _ one_pos]
      have : 0 ≤ 1 / (4 * ((1 : ℕ) : ℝ)) * ((![1, 3] : Fin 2 → ℝ) ω - 0 - 0) ^ 2 - 0 := by
        simp only [sub_zero]
        positivity
      simp only [neg_le_neg_iff, Real.exp_le_exp]
      linarith
    rwa [rc_expect_const] at h
  exact ⟨hU, hanti, hpos, hv, hacc,
    claim_4_6_1_k_strict_improve hU hanti hpos one_pos hx hv hacc⟩

/-! ### Footnote 48 with risk-averse retailers -/

/-- **Footnote 48, welfare gap** (Tirole, p. 192). For any acceptance criterion under which
competing retailers accept exactly the tariffs with `A ≤ 0`, at the optimal competitive tariff
and for ANY RPM contract `(p_w, A, p₀)` (optimal or not), with `p* = (dᵉ + c + γᵉ)/2` the
risk-neutral RPM price:
`W_comp − W_RPM = var γ/2 + (p₀ − p*)²/2 + (E(d − γ) − c)(p₀ − p*)/2 + n E r`,
`r` the RPM retailer's random profit. -/
theorem footnote_4_48_welfare_gap {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c wC AC : ℝ}
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0)
    (hC : IsRWCompOptimal acc P d γ n c wC AC) (w A p₀ : ℝ) :
    rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) -
      rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
    rwVar P γ / 2 + (p₀ - (P.expect d + c + P.expect γ) / 2) ^ 2 / 2 +
      (P.expect (fun ω => d ω - γ ω) - c) / 2 * (p₀ - (P.expect d + c + P.expect γ) / 2) +
      n * P.expect (rwRetailProfit d γ (fun _ => p₀) n w A) := by
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn hcomp hC
  simp only [rwAggWelfare]
  rw [rw_surplus_comp, rw_manuf_comp P d γ hn, rw_surplus_rpm, rw_manuf_split P d γ _ hn,
    rw_rpm_total, rw_rpm_total_vertex, hwC, hAC, rc_expect_sub]
  ring

/-- **Footnote 48, welfare, risk-averse retailers** (Tirole, p. 192: "aggregate welfare [is]
higher under competition than under RPM"). For every concave strictly increasing `U` and every
ACCEPTED RPM contract whose price `p₀` lies outside the interval `(p* − (E(d − γ) − c), p*)`,
`p* = (dᵉ + c + γᵉ)/2` (in particular whenever `p₀ ≥ p*`), welfare is (weakly) higher under
competition (at its optimal tariff), and strictly when `var γ > 0`. -/
theorem footnote_4_48_welfare_concave {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c wC AC w A p₀ : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hacc : IsRCParticipating P U (rwRetailProfit d γ (fun _ => p₀) n w A))
    (hp : 0 ≤ (p₀ - (P.expect d + c + P.expect γ) / 2) *
      (p₀ - (P.expect d + c + P.expect γ) / 2 + (P.expect (fun ω => d ω - γ ω) - c))) :
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P γ →
      rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap := footnote_4_48_welfare_gap hn (rw_concave_comp_iff P hmono d γ n) hC w A p₀
  have hr := mul_nonneg hn'.le (rw_concave_mean P hU hmono _ hacc)
  have hvγ := rw_var_nonneg P γ
  set u := p₀ - (P.expect d + c + P.expect γ) / 2
  set h := P.expect (fun ω => d ω - γ ω) - c
  set E := (n : ℝ) * P.expect (rwRetailProfit d γ (fun _ => p₀) n w A)
  have e : rwVar P γ / 2 + u ^ 2 / 2 + h / 2 * u + E = rwVar P γ / 2 + u * (u + h) / 2 + E := by
    ring
  refine ⟨?_, fun hv => ?_⟩
  · rw [← sub_nonneg, hgap, e]
    exact add_nonneg (add_nonneg (div_nonneg hvγ two_pos.le) (div_nonneg hp two_pos.le)) hr
  · rw [← sub_pos, hgap, e]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (half_pos hv)
      (div_nonneg hp two_pos.le)) hr

/-- Demand uncertainty only (`γ ≡ γ₀`): for every concave strictly increasing `U`, the RPM
contract `(p* − γ₀, 0, p*)`, `p* = (dᵉ + c + γ₀)/2`, is optimal (the retailers bear no risk);
an instance of `IsRWRPMOptimal` for every such `U`. -/
theorem rw_rpm_optimal_demandOnly (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) (d : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c γ₀ : ℝ) :
    IsRWRPMOptimal (IsRCParticipating P U) P d (fun _ => γ₀) n c
      ((P.expect d + c + γ₀) / 2 - γ₀) 0 ((P.expect d + c + γ₀) / 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz : rwRetailProfit d (fun _ => γ₀) (fun _ => (P.expect d + c + γ₀) / 2) n
      ((P.expect d + c + γ₀) / 2 - γ₀) 0 = fun _ => 0 := by
    funext ω
    simp only [rwRetailProfit, rcRetailerProfit]
    ring
  have hacc : IsRCParticipating P U (rwRetailProfit d (fun _ => γ₀)
      (fun _ => (P.expect d + c + γ₀) / 2) n ((P.expect d + c + γ₀) / 2 - γ₀) 0) := by
    rw [hz]
    unfold IsRCParticipating
    rw [rc_expect_const]
  refine ⟨hacc, fun w' A' p₀' h' => ?_⟩
  have hr := mul_nonneg hn'.le (rw_concave_mean P hU hmono _ h')
  rw [rw_manuf_split P d (fun _ => γ₀) _ hn, rw_manuf_split P d (fun _ => γ₀) _ hn, hz,
    rc_expect_const, mul_zero,
    sub_zero, rw_rpm_total P d _ c p₀', rc_expect_const]
  nlinarith [sq_nonneg (p₀' - (P.expect d + c + γ₀) / 2)]

/-- **Footnote 48, welfare, demand uncertainty only** (Tirole, p. 192), every concave strictly
increasing `U`: if `γ ≡ γ₀`, every optimal RPM contract fixes `p₀ = (dᵉ + c + γ₀)/2`, leaves the
retailers zero expected profit, and gives exactly the welfare of competition (so welfare is
weakly higher under competition; the gap `var γ/2` vanishes). -/
theorem footnote_4_48_welfare_demandOnly {P : RCDist Ω} {U : ℝ → ℝ}
    (hU : ConcaveOn ℝ Set.univ U) (hmono : StrictMono U) {d : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c γ₀ wC AC w A p₀ : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d (fun _ => γ₀) n c wC AC)
    (hR : IsRWRPMOptimal (IsRCParticipating P U) P d (fun _ => γ₀) n c w A p₀) :
    p₀ = (P.expect d + c + γ₀) / 2 ∧
    P.expect (rwRetailProfit d (fun _ => γ₀) (fun _ => p₀) n w A) = 0 ∧
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
      rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
        (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hO := rw_rpm_optimal_demandOnly P hU hmono d hn c γ₀
  have h1 := hR.2 _ _ _ hO.1
  have hr0 := rw_concave_mean P hU hmono _ hR.1
  have hz : rwRetailProfit d (fun _ => γ₀) (fun _ => (P.expect d + c + γ₀) / 2) n
      ((P.expect d + c + γ₀) / 2 - γ₀) 0 = fun _ => 0 := by
    funext ω
    simp only [rwRetailProfit, rcRetailerProfit]
    ring
  rw [rw_manuf_split P d (fun _ => γ₀) _ hn, rw_manuf_split P d (fun _ => γ₀) _ hn, hz,
    rc_expect_const, mul_zero,
    sub_zero, rw_rpm_total P d _ c p₀, rc_expect_const] at h1
  have hnr := mul_nonneg hn'.le hr0
  have hsq : (p₀ - (P.expect d + c + γ₀) / 2) ^ 2 ≤ 0 := by linarith
  have hp := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  have hEr : P.expect (rwRetailProfit d (fun _ => γ₀) (fun _ => p₀) n w A) = 0 := by
    have : (n : ℝ) * P.expect (rwRetailProfit d (fun _ => γ₀) (fun _ => p₀) n w A) ≤ 0 := by
      linarith [sq_nonneg (p₀ - (P.expect d + c + γ₀) / 2)]
    have h2 := le_antisymm (nonpos_of_mul_nonpos_right this hn') hr0
    exact h2
  have hgap := footnote_4_48_welfare_gap hn (rw_concave_comp_iff P hmono d _ n) hC w A p₀
  have hvγ : rwVar P (fun _ => γ₀) = 0 := by
    simp only [rwVar, rc_expect_const, sub_self]
    norm_num
  rw [hvγ, hEr, rc_expect_const, show p₀ - (P.expect d + c + γ₀) / 2 = 0 by linarith] at hgap
  refine ⟨by linarith, hEr, by linarith⟩

end TIO.VerticalControl
