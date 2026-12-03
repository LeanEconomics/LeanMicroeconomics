/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.ProducerEnvelope

/-!
# Consumers as sellers and firms as buyers

Kreps I, Problem 12.3, p. 304. A firm's input purchases are the negative of its
netput supply, so buyer surplus is again exactly a profit change. A consumer's
endowment makes income price-dependent. Seller surplus integrates net sales,
whereas exact money compensation integrates endowment minus compensated demand.
Thus consumer sellers retain the EV/CV distinction; reclassifying them as sellers
does not turn their ordinary uncompensated surplus into a profit identity.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory

variable {k : ℕ}

/-- **Problem 12.3:** cash income plus the market value of a nonnegative endowment. -/
def EndowmentIncome (cash : ℝ) (e p : Fin k → ℝ) : ℝ := cash + p ⬝ᵥ e

/-- Positive prices and a nonnegative endowment give nonnegative consumer income. -/
theorem endowmentIncome_nonneg {cash : ℝ} (hc : 0 ≤ cash) {e p : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp : StrictlyPositive p) : 0 ≤ EndowmentIncome cash e p :=
  add_nonneg hc (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (he i))

/-- The varying-price good's endowment is exactly the income exposure to its price. -/
theorem endowmentIncome_price_change (cash : ℝ) (e p : Fin k → ℝ) (i : Fin k) (a b : ℝ) :
    EndowmentIncome cash e (PriceLine p i b) - EndowmentIncome cash e (PriceLine p i a) =
      (b - a) * e i := by
  have h := priceLine_dot_sub p i b a e
  dsimp [EndowmentIncome]
  linarith

/-- Equivalent variation for an endowed consumer, accounting for both prices and income. -/
noncomputable def EndowedEquivalentVariation (u : (Fin k → ℝ) → ℝ)
    (cash : ℝ) (e p₀ p₁ : Fin k → ℝ) : ℝ :=
  EquivalentVariation u p₀ p₁ (EndowmentIncome cash e p₁) +
    EndowmentIncome cash e p₁ - EndowmentIncome cash e p₀

/-- Compensating variation for an endowed consumer, accounting for the endowment income change. -/
noncomputable def EndowedCompensatingVariation (u : (Fin k → ℝ) → ℝ)
    (cash : ℝ) (e p₀ p₁ : Fin k → ℝ) : ℝ :=
  CompensatingVariation u p₀ p₁ (EndowmentIncome cash e p₀) +
    EndowmentIncome cash e p₁ - EndowmentIncome cash e p₀

/-- Endowed EV is money added at old prices to attain the new allocation's utility. -/
theorem endowedEquivalentVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {cash : ℝ} (hc : 0 ≤ cash) {e p₀ p₁ : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) :
    indirectUtility u p₀ (EndowmentIncome cash e p₀ +
      EndowedEquivalentVariation u cash e p₀ p₁) =
        indirectUtility u p₁ (EndowmentIncome cash e p₁) := by
  have h := equivalentVariation_indifference hu hl hp₀ hp₁
    (endowmentIncome_nonneg hc he hp₁)
  convert h using 1
  congr 1
  unfold EndowedEquivalentVariation
  ring

/-- Endowed CV is money subtracted at new prices to retain old utility. -/
theorem endowedCompensatingVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {cash : ℝ} (hc : 0 ≤ cash) {e p₀ p₁ : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) :
    indirectUtility u p₁ (EndowmentIncome cash e p₁ -
      EndowedCompensatingVariation u cash e p₀ p₁) =
        indirectUtility u p₀ (EndowmentIncome cash e p₀) := by
  have h := compensatingVariation_indifference hu hl hp₀ hp₁
    (endowmentIncome_nonneg hc he hp₀)
  convert h using 1
  congr 1
  unfold EndowedCompensatingVariation
  ring

/-- Integrating consumer net sales adds endowment revaluation to the signed demand integral. -/
theorem seller_surplus_net_quantity (e : ℝ) (d : ℝ → ℝ) (a b : ℝ)
    (hi : IntervalIntegrable d volume a b) :
    ProducerSurplusChange (fun t => e - d t) a b =
      (b - a) * e + ConsumerSurplusChange d a b := by
  unfold ProducerSurplusChange ConsumerSurplusChange
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_symm a b]
  simp only [smul_eq_mul]
  ring

/-- **Problem 12.3, consumer sellers:** exact EV and CV integrate compensated net sales,
at new and old utility respectively. Ordinary seller surplus uses uncompensated net sales. -/
theorem problem_12_3_consumer {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {cash : ℝ} (hc : 0 ≤ cash) {e p : Fin k → ℝ}
    (he : e ∈ nonnegOrthant k) (hp : StrictlyPositive p) (i : Fin k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hnew hold : ℝ → ℝ)
    (hn : ∀ t ∈ Set.uIcc a b, hnew t ∈ HicksianGood u p i
      (indirectUtility u (PriceLine p i b) (EndowmentIncome cash e (PriceLine p i b))) t)
    (ho : ∀ t ∈ Set.uIcc a b, hold t ∈ HicksianGood u p i
      (indirectUtility u (PriceLine p i a) (EndowmentIncome cash e (PriceLine p i a))) t) :
    EndowedEquivalentVariation u cash e (PriceLine p i a) (PriceLine p i b) =
      ProducerSurplusChange (fun t => e i - hnew t) a b ∧
    EndowedCompensatingVariation u cash e (PriceLine p i a) (PriceLine p i b) =
      ProducerSurplusChange (fun t => e i - hold t) a b := by
  have hpa := priceLine_positive hp i ha
  have hpb := priceLine_positive hp i hb
  have hya := endowmentIncome_nonneg hc he hpa
  have hyb := endowmentIncome_nonneg hc he hpb
  have hev := (proposition_12_9 hu hl hpa hpb hyb).1
  have hcv := (proposition_12_9 hu hl hpa hpb hya).2
  have hrev := endowmentIncome_price_change cash e p i a b
  obtain ⟨hin, hnv⟩ := hicksian_integral_on_interval u hp i _ hnew ha hb hn
  obtain ⟨hio, hov⟩ := hicksian_integral_on_interval u hp i _ hold ha hb ho
  rw [seller_surplus_net_quantity _ _ _ _ hin, seller_surplus_net_quantity _ _ _ _ hio]
  unfold EndowedEquivalentVariation EndowedCompensatingVariation ConsumerSurplusChange
  rw [hev, hcv, intervalIntegral.integral_symm a b (f := hnew),
    intervalIntegral.integral_symm a b (f := hold), hnv, hov]
  constructor <;> linarith

/-- Input demand is the negative of the firm's netput supply, reversing integration limits. -/
theorem buyer_surplus_neg_supply (s : ℝ → ℝ) (a b : ℝ) :
    ConsumerSurplusChange (fun t => -s t) a b = ProducerSurplusChange s a b := by
  unfold ConsumerSurplusChange ProducerSurplusChange
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm a b]
  simp

/-- **Problem 12.3, firm buyers:** buyer surplus from input demand is an exact profit change. -/
theorem problem_12_3_firm {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s : ℝ → ℝ)
    (hs : ∀ t ∈ Set.uIcc a b, s t ∈ OutputSupply Y p i t) :
    ConsumerSurplusChange (fun t => -s t) a b =
      Production.profit Y (PriceLine p i b) - Production.profit Y (PriceLine p i a) := by
  rw [buyer_surplus_neg_supply]
  exact (corollary_12_4 hY hp i ha hb s hs).2

end Kreps.ProducerConsumerSurplus
