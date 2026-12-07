/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SevenLogEconomy
import TimeAndUncertainty.MartingalePricing

/-!
# The literal seven-node security market

Kreps I, Problem 16.9(b–d), pp. 434–435. Node order is root, first and second
date-one information cells, then states one through four at maturity. Both
securities trade before maturity and have exactly the printed dividend vectors.
All three quote systems satisfy the existing present-value identities and are
economically viable. The first is complete. In the last, distinct positive
pricing vectors prove incompleteness after the date-one quote rows coincide.
-/

namespace Kreps.TimeAndUncertainty

/-- The literal root, two date-one cells and four terminal states, indexed in that order. -/
def sevenPredecessor : Fin 7 → Option (Fin 7) :=
  ![none, some 0, some 0, some 1, some 1, some 2, some 2]

/-- The exact three-date event tree in Problem 16.9, with acyclicity verified. -/
def sevenTree : EventTree (Fin 7) where
  root := 0
  predecessor := sevenPredecessor
  date := ![0, 1, 1, 2, 2, 2, 2]
  root_predecessor := rfl
  root_unique := by
    intro n hn
    fin_cases n <;> norm_num [sevenPredecessor] at *
  earlier := by
    intro n p hn
    fin_cases n <;> fin_cases p <;> norm_num [sevenPredecessor] at *

/-- Every contingency has exactly the printed path of predecessor information cells. -/
theorem seven_ancestry (n : Fin 7) : ancestry sevenTree n =
    (![ [0], [1, 0], [2, 0], [3, 1, 0], [4, 1, 0], [5, 2, 0], [6, 2, 0] ] :
      Fin 7 → List (Fin 7)) n := by
  fin_cases n <;> simp [ancestry, sevenTree, sevenPredecessor]

/-- The two literal terminal payoff vectors (2,7,3,5) and (12,2,4,4). -/
def sevenDividends : Fin 7 → Fin 2 → ℝ :=
  ![![0, 0], ![0, 0], ![0, 0], ![2, 12], ![7, 2], ![3, 4], ![5, 4]]

/-- Both financial securities trade at each of the three preterminal contingencies and pay only
at maturity. -/
def sevenMarket (q : Fin 7 → Fin 2 → ℝ) : Securities (Fin 7) (Fin 2) where
  predecessor := sevenPredecessor
  trades := fun n _ => n.val < 3
  price := q
  dividend := sevenDividends

/-- The exact security quotes when all node state prices are one. -/
def sevenQuotesB : Fin 7 → Fin 2 → ℝ :=
  ![![17, 22], ![9, 14], ![8, 8], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The exact quotes when only the first terminal state price is halved; both date-one quote
rows coincide. -/
def sevenQuotesD : Fin 7 → Fin 2 → ℝ :=
  ![![16, 16], ![8, 8], ![8, 8], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The real-dividend quotes at unit spot prices, using the all-at-once commodity prices as
state prices. -/
noncomputable def sevenQuotesC : Fin 7 → Fin 2 → ℝ :=
  ![![17 / 36, 22 / 36], ![2, 28 / 9], ![16 / 9, 16 / 9],
    ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The literal state-price vector specified in part (d). -/
noncomputable def sevenStatePricesD : Fin 7 → ℝ := ![1, 1, 1, 1 / 2, 1, 1, 1]

/-- The existing present-value theorem certifies state prices for the literal market. -/
theorem seven_market_pricing (q : Fin 7 → Fin 2 → ℝ) (π : Fin 7 → ℝ)
    (hp : ∀ n, 0 < π n)
    (hquote : ∀ n s, n.val < 3 → q n s = presentValuePrice sevenTree (sevenMarket q) π n s) :
    π ∈ PricingVectors (transferSpace (sevenMarket q)) :=
  presentValue_pricing sevenTree (sevenMarket q) rfl hp hquote

/-- The part-(b) quotes are priced by the all-ones vector. -/
theorem seven_quotesB_pricing :
    (fun _ => (1 : ℝ)) ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesB)) := by
  apply seven_market_pricing _ _ (fun _ => zero_lt_one)
  intro n s hn
  fin_cases n <;> fin_cases s <;>
    norm_num [sevenQuotesB, presentValuePrice, futureDividendValue, sevenMarket,
      sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- The real-dividend quotes are priced by the normalized contingent-commodity vector. -/
theorem seven_quotesC_pricing :
    sevenPrices ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesC)) := by
  apply seven_market_pricing _ _ sevenPrices_positive
  intro n s hn
  fin_cases n <;> fin_cases s <;>
    norm_num [sevenQuotesC, sevenPrices, presentValuePrice, futureDividendValue, sevenMarket,
      sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- The part-(d) quotes are priced by its prescribed half-weight terminal vector. -/
theorem seven_quotesD_pricing :
    sevenStatePricesD ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesD)) := by
  refine seven_market_pricing _ _ ?_ ?_
  · intro n
    fin_cases n <;> norm_num [sevenStatePricesD]
  · intro n s hn
    fin_cases n <;> fin_cases s <;>
      norm_num [sevenQuotesD, sevenStatePricesD, presentValuePrice, futureDividendValue,
        sevenMarket, sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- The two consumers' distinct positive supporting pricing vectors in the incomplete market. -/
noncomputable def sevenPersonalPricesD : Fin 2 → Fin 7 → ℝ :=
  ![![1, 5 / 4, 3 / 4, 5 / 8, 5 / 4, 3 / 4, 3 / 4],
    ![1, 3 / 4, 5 / 4, 3 / 8, 3 / 4, 5 / 4, 5 / 4]]

/-- Each consumer's supporting vector annihilates every legitimate transfer at the same security
quotes. -/
theorem seven_personalD_pricing (h : Fin 2) :
    sevenPersonalPricesD h ∈ PricingVectors (transferSpace (sevenMarket sevenQuotesD)) := by
  refine seven_market_pricing _ _ ?_ ?_
  · intro n
    fin_cases h <;> fin_cases n <;> norm_num [sevenPersonalPricesD]
  · intro n s hn
    fin_cases h <;> fin_cases n <;> fin_cases s <;>
      norm_num [sevenQuotesD, sevenPersonalPricesD, presentValuePrice, futureDividendValue,
        sevenMarket, sevenDividends, StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at *

/-- Two nonproportional positive pricing vectors prove that part (d) has incomplete markets. -/
theorem seven_quotesD_incomplete :
    Module.finrank ℝ (transferSpace (sevenMarket sevenQuotesD)) ≠ Fintype.card (Fin 7) - 1 := by
  intro hd
  have he := complete_pricing_proportional (seven_personalD_pricing 0) (seven_personalD_pricing 1)
    hd 0
  have hn := congrFun he 1
  norm_num [sevenPersonalPricesD] at hn

/-- The literal tree, trading dates and dividend vectors satisfy Assumption 16.5. -/
theorem seven_market_bookSecurities (q : Fin 7 → Fin 2 → ℝ) :
    BookSecurities sevenTree (sevenMarket q) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [sevenMarket, sevenDividends]
  · intro n s hn
    refine ⟨if n = 0 then 1 else if n = 1 then 3 else 5, ?_⟩
    fin_cases n <;>
      norm_num [sevenMarket, StrictDescendant, seven_ancestry] at *
  · intro n s hn
    have hne : n ≠ 0 := by
      rintro rfl
      fin_cases s <;> norm_num [sevenMarket, sevenDividends] at hn
    exact ⟨0, ⟨root_mem_ancestry sevenTree n, Ne.symm hne⟩, by norm_num [sevenMarket]⟩

/-- The six pricing equations force all state prices to be proportional, proving actual
transfer-space completeness in part (b). -/
theorem seven_quotesB_complete :
    Module.finrank ℝ (transferSpace (sevenMarket sevenQuotesB)) = Fintype.card (Fin 7) - 1 := by
  apply complete_of_pricing_proportional seven_quotesB_pricing 0
  intro σ hσ
  have hform (n : Fin 7) (s : Fin 2) (hn : n.val < 3) :
      σ n * sevenQuotesB n s = futureDividendValue sevenTree (sevenMarket sevenQuotesB) σ n s := by
    have hh := lemma_16_11a_formula sevenTree (sevenMarket sevenQuotesB) rfl hσ (s := s) hn
    change sevenQuotesB n s =
      futureDividendValue sevenTree (sevenMarket sevenQuotesB) σ n s / σ n at hh
    simpa only [mul_comm] using (eq_div_iff (hσ.1 n).ne').mp hh
  have h00 := hform 0 0 (by decide)
  have h01 := hform 0 1 (by decide)
  have h10 := hform 1 0 (by decide)
  have h11 := hform 1 1 (by decide)
  have h20 := hform 2 0 (by decide)
  have h21 := hform 2 1 (by decide)
  norm_num [sevenQuotesB, futureDividendValue, sevenMarket, sevenDividends,
    StrictDescendant, seven_ancestry, Fin.sum_univ_succ] at h00 h01 h10 h11 h20 h21
  funext n
  change σ n = (σ 0 / 1) * 1
  simp only [div_one, mul_one]
  fin_cases n <;> norm_num <;> linarith only [h00, h01, h10, h11, h20, h21]

/-- All three quoted markets are economically viable under the chapter's original definition. -/
theorem seven_all_markets_viable :
    Viable (sevenMarket sevenQuotesB) ∧ Viable (sevenMarket sevenQuotesC) ∧
      Viable (sevenMarket sevenQuotesD) :=
  ⟨viable_of_pricing seven_quotesB_pricing, viable_of_pricing seven_quotesC_pricing,
    viable_of_pricing seven_quotesD_pricing⟩

end Kreps.TimeAndUncertainty
