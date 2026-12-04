/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ProductionEquilibrium

/-!
# Production equilibrium correspondence and financing invariance

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436.

The reverse direction constructs jointly clearing portfolios for consumers and firms. Arbitrary
nonnegative dividends of the right present value are supported. Any specified financing plan
can then be retained by moving a zero-transfer portfolio to a household. This proves allocation
equivalence and financing/dividend invariance; `SubsequentOwners` proves the separate
technology qualification.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F K H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype K] [Fintype H]

open Kreps.TimeAndUncertainty.GeneralEquilibrium

variable (E : Economy H F (Fintype.card (N × K))) (T : EventTree N)
  (A : Securities N S) (B : Securities N F) (π : N → ℝ) (r : N → K → ℝ)
  (x : H → Fin (Fintype.card (N × K)) → ℝ) (z : F → Fin (Fintype.card (N × K)) → ℝ)
  (finance : F → N → S → ℝ) (consumerFinance : H → N → S → ℝ)
  (stock : H → N → F → ℝ)

/-- Any nonnegative dividend schedules with the correct production value implement a Walrasian
allocation as a production EPPPE. Consumer and firm portfolios are chosen jointly to clear
every financial market. -/
theorem walrasian_to_productionEPPPE [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (he : WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z)
    (dividend : F → N → ℝ) (hδ : ∀ f n, 0 ≤ dividend f n)
    (hvalue : ∀ f, π ⬝ᵥ dividend f =
      π ⬝ᵥ firmOperatingCash r (relabelConsumption.symm (z f))) :
    ∃ finance consumerFinance, ProductionEPPPE E T A (firmEquityMarket T π dividend)
      π r x z finance consumerFinance (fun h _ => E.share h) := by
  classical
  let : Nonempty N := ⟨T.root⟩
  let cash (v : Fin (Fintype.card (N × K)) → ℝ) :=
    firmOperatingCash r (relabelConsumption.symm v)
  have hv (v : Fin (Fintype.card (N × K)) → ℝ) :
      π ⬝ᵥ cash v = relabelConsumption (fun n k => π n * r n k) ⬝ᵥ v := by
    rw [firmOperatingCash_contingentValue, ← contingentValue_relabel, Equiv.apply_symm_apply]
  let income : H → N → ℝ := fun h n => ∑ f, E.share h f * dividend f n
  have hinc (h : H) : π ⬝ᵥ income h =
      ∑ f, E.share h f * (π ⬝ᵥ cash (z f)) := by
    simp only [income, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    calc
      _ = E.share h f * (π ⬝ᵥ dividend f) := by
        simp only [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = _ := by rw [hvalue]; simp only [dotProduct, Finset.mul_sum, cash]
  let m : H ⊕ F → N → ℝ := Sum.elim
    (fun h => cash (x h) - cash (E.endowment h) - income h)
    (fun f => dividend f - cash (z f))
  let L : tradingSpace A →ₗ[ℝ] (N → ℝ) :=
    (transferLinear A).comp (tradingSpace A).subtype
  have hm : ∀ i, m i ∈ LinearMap.range L := by
    intro i
    have hz : π ⬝ᵥ m i = 0 := by
      cases i with
      | inl h =>
        change π ⬝ᵥ (cash (x h) - cash (E.endowment h) - income h) = 0
        rw [dotProduct_sub, dotProduct_sub, hinc]
        simp_rw [hv]
        have hb := proposition_14_4b he (hu h)
        dsimp [wealth] at hb
        linarith
      | inr f =>
        change π ⬝ᵥ (dividend f - cash (z f)) = 0
        rw [dotProduct_sub, hvalue, sub_self]
    obtain ⟨v, hleg, htrans⟩ := (mem_transferSpace A _).mp
      ((complete_mem_iff hA hd _).mpr hz)
    exact ⟨⟨v, hleg⟩, htrans⟩
  have hsum : ∑ i, m i = 0 := by
    funext n
    have hi : ∑ h, income h n = ∑ f, dividend f n := by
      dsimp [income]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_mul, E.share_sum, one_mul]
    have hc := production_spot_value_clearing E π r x z he hA.1 hr hu n
    simp only [Fintype.sum_sum_type, Finset.sum_apply, m, Sum.elim_inl, Sum.elim_inr,
      Pi.sub_apply, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [hi]
    change ((∑ h, cash (x h) n) - (∑ h, cash (E.endowment h) n) -
      (∑ f, dividend f n)) + ((∑ f, dividend f n) - ∑ f, cash (z f) n) = 0
    linarith
  obtain ⟨v, htrans, hclear⟩ := zeroSum_preimages L m hm hsum
  let finance : F → N → S → ℝ := fun f => (v (Sum.inr f)).val
  let cons : H → N → S → ℝ := fun h => (v (Sum.inl h)).val
  have hf : ∀ f, FirmBooksClear A (cash (z f)) (dividend f) (finance f) := by
    intro f
    refine ⟨(v (Sum.inr f)).property, hδ f, ?_⟩
    intro n
    have ht : transfer A (finance f) = dividend f - cash (z f) := htrans (Sum.inr f)
    rw [ht, Pi.sub_apply]
    ring
  have hB := firmEquityMarket_pricing T π dividend hA.1
  refine ⟨finance, cons, hp, rfl, fun _ _ => Iff.rfl, hr, hA, hB,
    he.production_mem, hf, ?_, ?_, ?_, he.clearing, ?_, ?_⟩
  · intro f w hw
    apply (firmNetPresentProfit_order π r _ _ T.root (hA.1 T.root)).mpr
    simpa only [← contingentValue_relabel, Equiv.apply_symm_apply] using he.firm_optimal f w hw
  · intro h
    refine ⟨initialEquity_constant_legitimate _ _, (v (Sum.inl h)).property, ?_, ?_⟩
    · rw [← relabelConsumption_nonnegative, Equiv.apply_symm_apply]
      simpa only [hX, Set.mem_Ici] using he.consumption_mem h
    · intro n
      rw [initialEquityCash_constant]
      have ht : transfer A (cons h) = cash (x h) - cash (E.endowment h) - income h :=
        htrans (Sum.inl h)
      rw [ht]
      change cash (x h) n ≤ cash (E.endowment h) n + income h n +
        (cash (x h) n - cash (E.endowment h) n - income h n)
      linarith
  · intro h w y shares hw
    have hb := (firmConsumerPlan_walrasian_budget E hA hB hd hX r z finance hf h w).mp
      ⟨y, shares, hw⟩
    exact he.consumer_optimal h w hb.1 hb.2
  · intro n s
    have hc := congrArg (fun w : tradingSpace A => w.val n s) hclear
    simpa only [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum,
      Finset.sum_apply, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply] using hc
  · intro n f
    exact E.share_sum f



open Classical in
/-- When zero production is feasible, the entire firm value can be distributed at any selected
contingency, in particular a terminal node. -/
theorem productionEPPPE_single_payout [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (he : WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z)
    (h0 : ∀ f, 0 ∈ E.production f) (payout : N) :
    ∃ finance consumerFinance, ProductionEPPPE E T A
      (firmEquityMarket T π (fun f => Pi.single payout
        ((π ⬝ᵥ firmOperatingCash r (relabelConsumption.symm (z f))) / π payout)))
      π r x z finance consumerFinance (fun h _ => E.share h) := by
  apply walrasian_to_productionEPPPE E T A π r x z hp hA hd hr hX hu he
  · intro f n
    have hv : 0 ≤ π ⬝ᵥ firmOperatingCash r (relabelConsumption.symm (z f)) := by
      rw [firmOperatingCash_contingentValue, ← contingentValue_relabel, Equiv.apply_symm_apply]
      exact equilibrium_profit_nonneg he (h0 f)
    by_cases hn : n = payout <;> simp [hn, div_nonneg hv (hA.1 payout).le]
  · intro f
    simp [dotProduct_single, mul_div_cancel₀ _ (hA.1 payout).ne']

/-- At fixed complete exogenous security prices and nonnegative spot prices, production EPPPE
allocations are exactly the original Walrasian allocations. -/
theorem productionEPPPE_allocation_iff [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) :
    (∃ B finance consumerFinance stock,
      ProductionEPPPE E T A B π r x z finance consumerFinance stock) ↔
    WalrasianEquilibrium E (relabelConsumption (fun n k => π n * r n k)) x z := by
  constructor
  · rintro ⟨B, finance, cons, stock, he⟩
    exact productionEPPPE_to_walrasian E T A B π r x z finance cons stock he hd hX
  · intro he
    obtain ⟨payout, _⟩ := terminal_descendant T T.root
    obtain ⟨finance, cons, hf⟩ :=
      productionEPPPE_single_payout E T A π r x z hp hA hd hr hX hu he h0 payout.val
    exact ⟨_, finance, cons, _, hf⟩

/-- Changing dividend timing or contingency while preserving present value preserves the
equilibrium consumption and production allocation at fixed spot and exogenous security
prices. -/
theorem productionEPPPE_dividend_invariance [Nonempty H]
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (dividend : F → N → ℝ) (hδ : ∀ f n, 0 ≤ dividend f n)
    (hv : ∀ f, π ⬝ᵥ dividend f = π ⬝ᵥ (fun n => B.dividend n f)) :
    ∃ finance' cons', ProductionEPPPE E T A (firmEquityMarket T π dividend)
      π r x z finance' cons' (fun h _ => E.share h) := by
  apply walrasian_to_productionEPPPE E T A π r x z he.financial_predecessor
    he.financial_pricing hd he.spot_nonnegative hX hu
    (productionEPPPE_to_walrasian E T A B π r x z finance consumerFinance stock he hd hX)
    dividend hδ
  intro f
  exact (hv f).trans (firmBooksClear_value he.financial_pricing (he.firm_financed f))

/-- **Problem 16.15, p. 436 (allocation correspondence):** primitive Assumption 16.1 derives
nonnegative spot prices and implements every original Walrasian allocation in the dynamic
firms model. -/
theorem problem_16_15_allocations [Nonempty H]
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (h0 : ∀ f, 0 ∈ E.production f) {w : K}
    (hu : ProductionRegularConsumers E (stampedWheat (N := N) w))
    (p : Fin (Fintype.card (N × K)) → ℝ)
    (he : WalrasianEquilibrium E p x z) :
    ∃ r B finance consumerFinance stock,
      ProductionEPPPE E T A B π r x z finance consumerFinance stock ∧
        relabelConsumption (fun n k => π n * r n k) = p := by
  classical
  let r : N → K → ℝ := fun n k => p (stampedCommodity N K (n, k)) / π n
  have hprice : relabelConsumption (fun n k => π n * r n k) = p := by
    funext i
    simp [relabelConsumption, r, mul_div_cancel₀ _ (hA.1 _).ne']
  have hpnonneg := (production_equilibrium_consequences he hu).1
  have hr : ∀ n k, 0 ≤ r n k := fun n k => div_nonneg (hpnonneg _) (hA.1 n).le
  obtain ⟨B, finance, cons, stock, hf⟩ :=
    (productionEPPPE_allocation_iff E T A π r x z hp hA hd hr
      (fun h => (hu.1 h).1) (fun h => (hu.1 h).2.2.2) h0).mpr (hprice.symm ▸ he)
  exact ⟨r, B, finance, cons, stock, hf, hprice⟩



/-- Any specified financing portfolio clearing the same firm books can be retained in
equilibrium by reallocating a zero-transfer portfolio to a household; equity holdings and
real allocations are unchanged. -/
theorem productionEPPPE_replace_finance [Nonempty H]
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (finance' : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
      (fun n => B.dividend n f) (finance' f)) :
    ∃ cons', ProductionEPPPE E T A B π r x z finance' cons' stock := by
  classical
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let d : N → S → ℝ := ∑ f, (finance f - finance' f)
  have hd : Legitimate A d := (tradingSpace A).sum_mem fun f _ =>
    (tradingSpace A).sub_mem (he.firm_financed f).1 (hf f).1
  have ht : transfer A d = 0 := by
    change transferLinear A (∑ f, (finance f - finance' f)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro f _
    rw [map_sub]
    funext n
    change transfer A (finance f) n - transfer A (finance' f) n = 0
    linarith [(he.firm_financed f).2.2 n, (hf f).2.2 n]
  let cons' : H → N → S → ℝ := fun h => consumerFinance h + if h = h₀ then d else 0
  have hc : ∀ h, FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
      (relabelConsumption.symm (x h)) (E.share h) (cons' h) (stock h) := by
    intro h
    have ho := he.consumer_feasible h
    refine ⟨ho.1, ?_, ho.2.2.1, ?_⟩
    · apply (tradingSpace A).add_mem ho.2.1
      split_ifs
      · exact hd
      · exact (tradingSpace A).zero_mem
    · have htrans : transfer A (cons' h) = transfer A (consumerFinance h) := by
        change transferLinear A (consumerFinance h + _) = _
        rw [map_add]
        by_cases hh : h = h₀
        · rw [ite_eq_left hh]
          change transfer A (consumerFinance h) + transfer A d = _
          rw [ht, add_zero]
        · rw [ite_eq_right hh, map_zero, add_zero]
          rfl
      intro n
      rw [htrans]
      exact ho.2.2.2 n
  refine ⟨cons', he.financial_predecessor, he.equity_predecessor, he.equity_trades,
    he.spot_nonnegative, he.financial_pricing, he.equity_pricing, he.firm_feasible,
    hf, he.firm_optimal, hc, he.consumer_optimal, he.goods_clearing, ?_, he.equity_clearing⟩
  intro n s
  have hsum : ∑ h, cons' h = (∑ h, consumerFinance h) + d := by
    simp [cons', Finset.sum_add_distrib]
  have hs := congrArg (fun y : N → S → ℝ => y n s) hsum
  simp only [Finset.sum_apply, Pi.add_apply, d, Pi.sub_apply] at hs
  rw [Finset.sum_sub_distrib] at hs
  linarith [he.financial_clearing n s]

/-- **General-equilibrium Modigliani–Miller, p. 427:** any specified book-clearing financing and
dividend plans support the same real allocation at fixed spot and exogenous security prices,
with equity repriced by present value. -/
theorem productionEPPPE_modigliani_miller [Nonempty H]
    (he : ProductionEPPPE E T A B π r x z finance consumerFinance stock)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (dividend : F → N → ℝ) (finance' : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
      (dividend f) (finance' f)) :
    ∃ cons', ProductionEPPPE E T A (firmEquityMarket T π dividend)
      π r x z finance' cons' (fun h _ => E.share h) := by
  obtain ⟨fin, cons, hnew⟩ := productionEPPPE_dividend_invariance E T A B π r x z
    finance consumerFinance stock he hd hX hu dividend (fun f => (hf f).2.1)
    (fun f => (firmBooksClear_value he.financial_pricing (hf f)).trans
      (firmBooksClear_value he.financial_pricing (he.firm_financed f)).symm)
  exact productionEPPPE_replace_finance E T A _ π r x z fin cons _ hnew finance' hf

end Kreps.TimeAndUncertainty
