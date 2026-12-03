/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FirmConsumerBudgets
import TimeAndUncertainty.StateClaims

/-!
# Dynamic production equilibrium

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436.

Firms clear their books contingency by contingency. Actual equity holdings have supply one;
exogenous financial positions clear jointly across firms and consumers. The forward
correspondence uses the original Chapter 14 equilibrium definition.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F K H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype K] [Fintype H]

open Kreps.TimeAndUncertainty.GeneralEquilibrium

variable (E : Economy H F (Fintype.card (N × K))) (T : EventTree N)
  (A : Securities N S) (B : Securities N F) (π : N → ℝ) (r : N → K → ℝ)
  (x : H → Fin (Fintype.card (N × K)) → ℝ) (z : F → Fin (Fintype.card (N × K)) → ℝ)
  (finance : F → N → S → ℝ) (consumerFinance : H → N → S → ℝ)
  (stock : H → N → F → ℝ)

/-- The production EPPPE of pp. 426–427: legitimate financing with balanced books, endogenous
fairly priced equity, initial ownership, global optimization, goods clearing, joint
financial clearing, and equity supply one. -/
structure ProductionEPPPE : Prop where
  financial_predecessor : A.predecessor = T.predecessor
  equity_predecessor : B.predecessor = T.predecessor
  equity_trades : ∀ n f, B.trades n f ↔ ¬ Terminal T n
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  financial_pricing : π ∈ PricingVectors (transferSpace A)
  equity_pricing : π ∈ PricingVectors (transferSpace B)
  firm_feasible : ∀ f, z f ∈ E.production f
  firm_financed : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
    (fun n => B.dividend n f) (finance f)
  firm_optimal : ∀ f v, v ∈ E.production f →
    firmNetPresentProfit π r (relabelConsumption.symm v) T.root ≤
      firmNetPresentProfit π r (relabelConsumption.symm (z f)) T.root
  consumer_feasible : ∀ h, FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
    (relabelConsumption.symm (x h)) (E.share h) (consumerFinance h) (stock h)
  consumer_optimal : ∀ h v y shares,
    FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
      (relabelConsumption.symm v) (E.share h) y shares → E.utility h v ≤ E.utility h (x h)
  goods_clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i
  financial_clearing : ∀ n s, (∑ h, consumerFinance h n s) + (∑ f, finance f n s) = 0
  equity_clearing : ∀ n f, ∑ h, stock h n f = 1

/-- Every complete-market production EPPPE is a Walrasian equilibrium of the original Chapter 14
economy at state-price-weighted spot prices. -/
theorem productionEPPPE_to_walrasian
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0) :
    WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z := by
  let : Nonempty N := ⟨T.root⟩
  have hb (h : H) (v : Fin (Fintype.card (N × K)) → ℝ) :=
    firmConsumerPlan_walrasian_budget E he.financial_pricing he.equity_pricing hd hX r z finance
      he.firm_financed h v
  have hfeas (h : H) := (hb h (x h)).mp
    ⟨consumerFinance h, stock h, he.consumer_feasible h⟩
  refine ⟨fun h => (hfeas h).1, fun h => (hfeas h).2, ?_, he.firm_feasible, ?_,
    he.goods_clearing⟩
  · intro h v hv hbudget
    obtain ⟨y, shares, hy⟩ := (hb h v).mpr ⟨hv, hbudget⟩
    exact he.consumer_optimal h v y shares hy
  · intro f v hv
    have h := (firmNetPresentProfit_order π r _ _ T.root
      (he.financial_pricing.1 T.root)).mp (he.firm_optimal f v hv)
    simpa only [← contingentValue_relabel, Equiv.apply_symm_apply] using h

/-- In a production EPPPE, each traded equity quote is the present value of its future
dividends, as required on p. 427. -/
theorem productionEPPPE_equity_quotes
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock) (n : N)
    (hn : ¬ Terminal T n) (f : F) : B.price n f = presentValuePrice T B π n f :=
  lemma_16_11a_formula T B he.equity_predecessor he.equity_pricing
    ((he.equity_trades n f).mpr hn)

/-- Local insatiability and complementary slackness give exact spot-value clearing at every
contingency, even when zero-price goods may be freely disposed of. -/
theorem production_spot_value_clearing
    (he : WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z)
    (hπ : ∀ n, 0 < π n) (hr : ∀ n k, 0 ≤ r n k)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (n : N) :
    (∑ h, firmOperatingCash r (relabelConsumption.symm (x h)) n) =
      (∑ h, firmOperatingCash r (relabelConsumption.symm (E.endowment h)) n) +
        ∑ f, firmOperatingCash r (relabelConsumption.symm (z f)) n := by
  have hp : ∀ i, 0 ≤ relabelConsumption (fun n k => π n * r n k) i := by
    intro i
    exact mul_nonneg (hπ _).le (hr _ _)
  have hk (k : K) : r n k *
      ((∑ h, E.endowment h (stampedCommodity N K (n, k))) +
        (∑ f, z f (stampedCommodity N K (n, k))) -
          ∑ h, x h (stampedCommodity N K (n, k))) = 0 := by
    have hc := equilibrium_complementarity he hp hu (stampedCommodity N K (n, k))
    simp only [relabelConsumption, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      excessSupply] at hc
    apply (mul_eq_zero.mp (show π n * (r n k * _) = 0 by
      simpa only [mul_assoc] using hc)).resolve_left (hπ n).ne'
  simp only [firmOperatingCash, dotProduct, relabelConsumption, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun h k => r n k * _),
    Finset.sum_comm (f := fun f k => r n k * _), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hh := hk k
  simp only [mul_sub, mul_add, Finset.mul_sum] at hh
  linarith

open Classical in
/-- Equities trade at every nonterminal node and quote the present value of future dividends. -/
noncomputable def firmEquityMarket (dividend : F → N → ℝ) : Securities N F where
  predecessor := T.predecessor
  trades n _ := ¬ Terminal T n
  dividend n f := dividend f n
  price n f := (∑ m, if StrictDescendant T n m then π m * dividend f m else 0) / π n

/-- Present-value equity quotes share the exogenous market's positive state prices. -/
theorem firmEquityMarket_pricing (dividend : F → N → ℝ) (hp : ∀ n, 0 < π n) :
    π ∈ PricingVectors (transferSpace (firmEquityMarket T π dividend)) := by
  apply presentValue_pricing T _ rfl hp
  intro n f _
  rfl

omit [Fintype N] in
/-- Retaining initial ownership yields exactly initial-share-weighted dividends at each node. -/
theorem initialEquityCash_constant (B : Securities N F) (initial : F → ℝ) (n : N) :
    initialEquityCash B initial (fun _ => initial) n = ∑ f, initial f * B.dividend n f := by
  rw [initialEquityCash_decomposition]
  have hz : (fun (_ : N) (f : F) => initial f - initial f) = 0 := by ext; simp
  rw [hz]
  have ht : transfer B 0 = 0 := (transferLinear B).map_zero
  rw [ht, Pi.zero_apply, add_zero]



end Kreps.TimeAndUncertainty
