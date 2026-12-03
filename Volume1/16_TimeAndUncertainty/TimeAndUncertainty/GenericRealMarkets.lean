/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.GenericFinancialMarkets
import TimeAndUncertainty.SecurityCurrencyChange
import TimeAndUncertainty.RealDividends

/-!
# Generic implementation with real dividends

Kreps I, Problem 16.8, p. 434. For each fixed Walrasian equilibrium, positive
contingent wheat prices weight the random terminal dividends. Independence and
null singletons survive this scaling. A currency change gives the original real
dividends and the correct state prices; spot wheat prices are normalized to one.
The existing RealEPPPE bridge supplies all budgets, global optima and clearing.

The exceptional null set may depend on the fixed equilibrium prices. There is
no interchange of an uncountable price quantifier with almost-sure validity and
no assertion of completeness at every viable quote vector. The primitive wheat
consumer wrapper derives positive prices rather than assuming them.
-/

namespace Kreps.TimeAndUncertainty

open MeasureTheory MeasureTheory.Measure

open Classical in
/-- Problem 16.8 real-dividend question: each fixed Walrasian equilibrium with positive
contingent wheat prices is implemented almost surely at unit wheat spot prices, using
weighted terminal draws and a currency change. -/
theorem problem_16_8_real {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree N) (μ : S × TerminalState T → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {p : N → K → ℝ} (w : K)
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h))
    (hw : ∀ n, 0 < p n w) :
    ∀ᵐ d ∂Measure.pi μ, ∃ q y, RealEPPPE (reprice (terminalDividendMarket T d) q)
      w u e (fun n k => p n k / p n w) x y := by
  classical
  let : Nonempty N := ⟨T.root⟩
  have hgeneric := scaled_draws_ae μ (fun i => p i.2.val w) (fun i => (hw i.2.val).ne')
    (fun ν hf hn => terminalDividendMarket_ae_complete T ν hc)
  filter_upwards [hgeneric] with d hd
  let A := terminalDividendMarket T (fun i => p i.2.val w * d i)
  let B := securityCurrencyChange A (fun n => p n w)
  have hB := securityCurrencyChange_complete A (fun n => p n w) hw
    (terminalDividendMarket_pricing T _) hd T.root
  have hp : (fun n k => p n w * (p n k / p n w)) = p := by
    funext n k
    exact mul_div_cancel₀ _ (hw n).ne'
  obtain ⟨y, hy⟩ := walrasian_to_epppe hB.1 hB.2
    (fun n k => div_nonneg (he.price_nonnegative n k) (hw n).le)
    (by rw [hp]; exact he) hl
  have hmarket : B = reprice (terminalDividendMarket T d) B.price := by
    dsimp [B, A, securityCurrencyChange, reprice, terminalDividendMarket]
    congr 1
    funext n s
    by_cases hn : Terminal T n
    · simp [hn, (hw n).ne']
    · simp [hn]
  refine ⟨B.price, y, (realEPPPE_iff _ _ _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · intro n
    exact div_self (hw n).ne'
  · rw [← hmarket]
    exact hy

open Classical in
/-- The i.i.d. absolutely continuous real-dividend wrapper derives positive wheat prices from
the existing primitive consumer assumptions. -/
theorem problem_16_8_real_iid {N S H K : Type*}
    [Fintype N] [Fintype S] [Fintype H] [Fintype K] [Nonempty H]
    (T : EventTree (Option N)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hac : ν ≪ volume)
    (hc : ∀ n, Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card S)
    {u : H → (Option N → K → ℝ) → ℝ} {e x : H → Option N → K → ℝ}
    {p : Option N → K → ℝ} (w : K) (hu : WheatRegularConsumers w u)
    (he : WalrasianExchange u e p x) :
    ∀ᵐ d ∂Measure.pi (fun _ : S × TerminalState T => ν), ∃ q y,
      RealEPPPE (reprice (terminalDividendMarket T d) q) w u e
        (fun n k => p n k / p n w) x y := by
  have : NullSingletonClass ν := ⟨fun z => hac (measure_singleton z)⟩
  apply problem_16_8_real T (fun _ => ν) ?_ w he (fun h => (hu.1 h).2.2)
    (walrasian_wheat_positive he hu.2)
  intro n
  convert hc n using 1
  congr! 8

end Kreps.TimeAndUncertainty
