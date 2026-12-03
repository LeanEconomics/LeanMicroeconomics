/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.Figure16

/-!
# Literal market counts in Table 16.1

Kreps I, Table 16.1 and its counting conventions, p. 415. Counts are calculated
from the actual information partitions of Figure 16.1. A state claim trades only
while its terminal state remains possible; rolling claims trade once for each
immediate successor. Maxima range over the sixteen realized state histories.
These counting results do not assert the separate completeness results for the
three security structures, which remain separate source obligations.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The still-possible terminal states in a realized contingency of Figure 16.1. -/
def figure16PossibleStates (t : Fin 5) (ω : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter fun ν => figure16Cell t ν = figure16Cell t ω

/-- Immediate successors, represented by the next date's distinct canonical cells. -/
def figure16Successors (t : Fin 4) (ω : Fin 16) : Finset (Fin 16) :=
  (figure16PossibleStates t.castSucc ω).image (figure16Cell t.succ)

/-- Total state-claim markets actually opened along one realized history. -/
def figure16StateMarkets (ω : Fin 16) : ℕ :=
  ∑ t : Fin 4, (figure16PossibleStates t.castSucc ω).card

/-- Rolling claims are distinct at successive dates, and are counted once at issue. -/
def figure16RollingMarkets (ω : Fin 16) : ℕ :=
  ∑ t : Fin 4, (figure16Successors t ω).card

/-- The most state-claim trading venues on any history is twenty-nine. -/
theorem figure16_state_markets_max :
    Finset.univ.sup figure16StateMarkets = 29 := by decide

/-- At most ten rolling claims are issued along any history. -/
theorem figure16_rolling_markets_max :
    Finset.univ.sup figure16RollingMarkets = 10 := by decide

/-- At most three rolling claims trade simultaneously, calculated from all successor sets. -/
theorem figure16_rolling_simultaneous_max :
    Finset.univ.sup (fun t : Fin 4 =>
      Finset.univ.sup (fun ω : Fin 16 => (figure16Successors t ω).card)) = 3 := by decide

/-- At most sixteen state claims trade simultaneously; none is traded after maturity. -/
theorem figure16_state_simultaneous_max :
    Finset.univ.sup (fun t : Fin 4 =>
      Finset.univ.sup (fun ω : Fin 16 => (figure16PossibleStates t.castSucc ω).card)) =
      16 := by decide

/-- The full set of future contingent claims has one claim for each noninitial node. -/
def figure16FullClaims : ℕ :=
  (∑ t : Fin 5, (Finset.univ.image (figure16Cell t)).card) - 1

/-- There are thirty-two noninitial contingencies in the literal tree. -/
theorem figure16_full_claims_count : figure16FullClaims = 32 := by decide

/-- Table 16.1, computed from the tree. Rows follow the printed order; columns are
all-at-once, full contingent claims, state claims and rolling claims, respectively. -/
def figure16MarketTable : Fin 5 → Fin 4 → ℕ :=
  let full := figure16FullClaims
  let stateTotal := Finset.univ.sup figure16StateMarkets
  let rollingTotal := Finset.univ.sup figure16RollingMarkets
  let stateNow := Finset.univ.sup fun t : Fin 4 =>
    Finset.univ.sup fun ω : Fin 16 => (figure16PossibleStates t.castSucc ω).card
  let rollingNow := Finset.univ.sup fun t : Fin 4 =>
    Finset.univ.sup fun ω : Fin 16 => (figure16Successors t ω).card
  ![![10, 5 * 10, 5 * 10, 5 * 10],
    ![10 * full, full, 16, rollingTotal],
    ![10 * full, full, stateTotal, rollingTotal],
    ![10 * full, full, stateNow, rollingNow],
    ![10 + 10 * full, 10 + full, 10 + stateNow, 10 + rollingNow]]

/-- Every entry of the printed Table 16.1 follows from the literal information tree. -/
theorem table_16_1 : figure16MarketTable =
    ![![10, 50, 50, 50], ![320, 32, 16, 10], ![320, 32, 29, 10],
      ![320, 32, 16, 3], ![330, 42, 26, 13]] := by decide

end Kreps.TimeAndUncertainty
