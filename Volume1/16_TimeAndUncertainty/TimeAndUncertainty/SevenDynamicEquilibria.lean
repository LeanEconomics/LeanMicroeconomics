/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SevenSecurities
import TimeAndUncertainty.RealDividends

/-!
# Exact financial and real-dividend equilibria for Problem 16.9

Kreps I, pp. 434–435. Parts (b), (c) and (d) have full certificates in the
existing EPPPE and RealEPPPE definitions. Every portfolio, contingency budget,
consumer optimum and market-clearing identity is proved. The two financial
systems have the source's prescribed state prices; part (c) values real dividends
at unit spot prices through the existing realDividendMarket bridge.

The incomplete-market case (d) uses distinct positive supporting pricing vectors
for the two consumers, not a complete-market allocation theorem. Its explicit
allocation differs from the unique Walrasian allocation. Optimality is global,
using the log supporting inequality and zero value of every legitimate transfer.
The ordinal utility representation covers the nonnegative boundary and the final
bridge proves optimality for the book's expected-log preferences on their true
positive domain. No fictitious economic interpretation of log(0) is used.
-/

namespace Kreps.TimeAndUncertainty

/-- Positive pricing vectors and exact marginal-value identities prove global consumer
optimality and full EPPPE from explicit clearing portfolios. -/
theorem seven_epppe_certificate (q : Fin 7 → Fin 2 → ℝ) (r : Fin 7 → ℝ)
    (x : Fin 2 → Fin 7 → ℝ) (y : Fin 2 → Fin 7 → Fin 2 → ℝ)
    (σ : Fin 2 → Fin 7 → ℝ) (hr : ∀ n, 0 ≤ r n) (hx : ∀ h n, 0 < x h n)
    (hy : ∀ h, Legitimate (sevenMarket q) (y h))
    (hb : ∀ h n, r n * x h n = r n * sevenEndowment h n + transfer (sevenMarket q) (y h) n)
    (hσ : ∀ h, σ h ∈ PricingVectors (transferSpace (sevenMarket q)))
    (hg : ∀ h n, sevenShares n / x h n = σ h n * r n / 3)
    (hc : ∀ n, ∑ h, x h n = ∑ h, sevenEndowment h n)
    (hs : ∀ n s, ∑ h, y h n s = 0) :
    EPPPE (sevenMarket q) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun n _ => r n) (fun h n _ => x h n) y := by
  refine ⟨fun n _ => hr n, ?_, ?_, ?_, hs⟩
  · intro h
    refine ⟨hy h, fun n _ => (hx h n).le, ?_⟩
    intro n
    simpa [dotProduct] using (hb h n).le
  · intro h z v hv
    apply sevenOrdinalUtility_support (hx h) (fun n => hv.2.1 n ())
    have hval : ∑ n, σ h n * (r n * (z n () - x h n)) ≤ 0 := by
      calc
        _ ≤ ∑ n, σ h n * (transfer (sevenMarket q) v n - transfer (sevenMarket q) (y h) n) := by
          apply Finset.sum_le_sum
          intro n _
          apply mul_le_mul_of_nonneg_left _ ((hσ h).1 n).le
          have hz := hv.2.2 n
          simp only [dotProduct, Fintype.sum_unique] at hz
          rw [mul_sub]
          linarith [hb h n]
        _ = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          change σ h ⬝ᵥ transfer (sevenMarket q) v - σ h ⬝ᵥ transfer (sevenMarket q) (y h) = 0
          rw [(hσ h).2 _ ((mem_transferSpace _ _).mpr ⟨v, hv.1, rfl⟩),
            (hσ h).2 _ ((mem_transferSpace _ _).mpr ⟨y h, hy h, rfl⟩), sub_self]
    have he : (∑ n, (sevenShares n / x h n) * (z n () - x h n)) =
        (∑ n, σ h n * (r n * (z n () - x h n))) / 3 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n _
      rw [hg]
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg hval (by norm_num)
  · intro n _
    exact (hc n).le

/-- The exact root portfolios financing the Walrasian allocation in part (b), closed at date
one. -/
noncomputable def sevenHoldingsB : Fin 2 → Fin 7 → Fin 2 → ℝ :=
  fun h n s => if h = 0 then if n = 0 then (![-11 / 80, 17 / 160] : Fin 2 → ℝ) s else 0
    else if n = 0 then (![11 / 80, -17 / 160] : Fin 2 → ℝ) s else 0

/-- The real-dividend portfolios, scaled to unit commodity spot prices. -/
noncomputable def sevenHoldingsC : Fin 2 → Fin 7 → Fin 2 → ℝ :=
  fun h n s => 36 * sevenHoldingsB h n s

/-- Exact spot prices for the incomplete-market equilibrium in part (d). -/
noncomputable def sevenSpotsD : Fin 7 → ℝ :=
  ![1, 2 / 15, 2 / 15, 8 / 135, 4 / 135, 4 / 135, 4 / 135]

/-- The explicit different consumption allocation for the two consumers in part (d). -/
noncomputable def sevenConsumptionD : Fin 2 → Fin 7 → ℝ :=
  ![![1, 3, 5, 27 / 4, 27 / 4, 45 / 4, 45 / 4],
    ![1, 5, 3, 45 / 4, 45 / 4, 27 / 4, 27 / 4]]

/-- The clearing portfolios in part (d): no root trade, date-one positions carried through
maturity. -/
noncomputable def sevenHoldingsD : Fin 2 → Fin 7 → Fin 2 → ℝ :=
  fun h n s =>
    (if h = 0 then 1 else -1) *
      (![![0, 0], ![-1 / 150, -1 / 100], ![0, 1 / 60], ![-1 / 150, -1 / 100],
        ![-1 / 150, -1 / 100], ![0, 1 / 60], ![0, 1 / 60]] : Fin 7 → Fin 2 → ℝ) n s

/-- Problem 16.9(b), pp. 434–435: a full financial EPPPE at all-ones state prices, with explicit
trading plans. -/
theorem problem_16_9b :
    EPPPE (sevenMarket sevenQuotesB) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun n _ => sevenPrices n)
      (fun _ n _ => sevenConsumption n) sevenHoldingsB := by
  apply seven_epppe_certificate sevenQuotesB sevenPrices (fun _ => sevenConsumption)
    sevenHoldingsB (fun _ _ => 1)
  · exact fun n => (sevenPrices_positive n).le
  · exact fun _ => sevenConsumption_positive
  · intro h n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenMarket, sevenHoldingsB, inherited, sevenPredecessor] at *
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [transfer, inherited, sevenMarket, sevenQuotesB, sevenHoldingsB,
        sevenPredecessor, sevenDividends, sevenPrices, sevenConsumption, sevenEndowment,
        Fin.sum_univ_two]
  · exact fun _ => seven_quotesB_pricing
  · intro h n
    fin_cases n <;> norm_num [sevenShares, sevenPrices, sevenConsumption]
  · intro n
    fin_cases n <;> norm_num [sevenEndowment, sevenConsumption, Fin.sum_univ_two]
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenHoldingsB, Fin.sum_univ_two]

/-- The unit-spot financial budget certificate used for the real-dividend equilibrium. -/
theorem seven_real_financial_equilibrium :
    EPPPE (sevenMarket sevenQuotesC) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun _ _ => 1)
      (fun _ n _ => sevenConsumption n) sevenHoldingsC := by
  apply seven_epppe_certificate sevenQuotesC (fun _ => 1) (fun _ => sevenConsumption)
    sevenHoldingsC (fun _ => sevenPrices)
  · exact fun _ => zero_le_one
  · exact fun _ => sevenConsumption_positive
  · intro h n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenMarket, sevenHoldingsC, sevenHoldingsB, inherited, sevenPredecessor] at *
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [transfer, inherited, sevenMarket, sevenQuotesC, sevenHoldingsC, sevenHoldingsB,
        sevenPredecessor, sevenDividends, sevenConsumption, sevenEndowment, Fin.sum_univ_two]
  · exact fun _ => seven_quotesC_pricing
  · intro h n
    fin_cases n <;> norm_num [sevenShares, sevenPrices, sevenConsumption]
  · intro n
    fin_cases n <;> norm_num [sevenEndowment, sevenConsumption, Fin.sum_univ_two]
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenHoldingsC, sevenHoldingsB, Fin.sum_univ_two]

/-- Problem 16.9(d), p. 435: the specified state-price vector has an explicit incomplete-market
EPPPE with a different allocation. -/
theorem problem_16_9d :
    EPPPE (sevenMarket sevenQuotesD) (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun n _ => sevenSpotsD n)
      (fun h n _ => sevenConsumptionD h n) sevenHoldingsD := by
  apply seven_epppe_certificate sevenQuotesD sevenSpotsD sevenConsumptionD
    sevenHoldingsD sevenPersonalPricesD
  · intro n
    fin_cases n <;> norm_num [sevenSpotsD]
  · intro h n
    fin_cases h <;> fin_cases n <;> norm_num [sevenConsumptionD]
  · intro h n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenMarket, sevenHoldingsD, inherited, sevenPredecessor] at *
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [transfer, inherited, sevenMarket, sevenQuotesD, sevenHoldingsD,
        sevenPredecessor, sevenDividends, sevenSpotsD, sevenConsumptionD, sevenEndowment,
        Fin.sum_univ_two]
  · exact seven_personalD_pricing
  · intro h n
    fin_cases h <;> fin_cases n <;>
      norm_num [sevenShares, sevenPersonalPricesD, sevenSpotsD, sevenConsumptionD]
  · intro n
    fin_cases n <;> norm_num [sevenEndowment, sevenConsumptionD, Fin.sum_univ_two]
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenHoldingsD, Fin.sum_univ_two]

/-- Problem 16.9(c), p. 435: the Walrasian allocation is an equilibrium for real dividends in
the existing RealEPPPE model. -/
theorem problem_16_9c :
    RealEPPPE (sevenMarket sevenQuotesC) ()
      (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) (fun _ _ => 1)
      (fun _ n _ => sevenConsumption n) sevenHoldingsC :=
  (realEPPPE_iff _ _ _ _ _ _ _).mpr ⟨fun _ => rfl, seven_real_financial_equilibrium⟩

/-- The incomplete-market equilibrium allocation differs from the unique Walrasian allocation. -/
theorem seven_different_allocation : sevenConsumptionD 0 ≠ sevenConsumption := by
  intro he
  have h := congrFun he 1
  norm_num [sevenConsumptionD, sevenConsumption] at h

/-- The full-orthant EPPPE certificate also maximizes the book's expected-log preferences over
every strictly positive feasible alternative. -/
theorem seven_epppe_log_optimal {S : Type*} [Fintype S] (A : Securities (Fin 7) S)
    {r : Fin 7 → Unit → ℝ} {x : Fin 2 → Fin 7 → Unit → ℝ}
    {y : Fin 2 → Fin 7 → S → ℝ}
    (he : EPPPE A (fun _ z => sevenOrdinalUtility (fun n => z n ()))
      (fun h n _ => sevenEndowment h n) r x y)
    (hx : ∀ h n, 0 < x h n ()) (h : Fin 2) (z : Fin 7 → Unit → ℝ) (v : Fin 7 → S → ℝ)
    (hz : FeasiblePlan A r (fun n _ => sevenEndowment h n) z v)
    (hzp : ∀ n, 0 < z n ()) :
    sevenUtility (fun n => z n ()) ≤ sevenUtility (fun n => x h n ()) :=
  (sevenOrdinalUtility_order hzp (hx h)).mp (he.optimal h z v hz)

end Kreps.TimeAndUncertainty
