import TIOShortRunPriceCompetition.BertrandParadox
import TIOProductSelection.ProductSpace
import MWGMarketPower.LinearCity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.Analysis.Convex.Deriv
import TIOMonopoly.Pricing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Quasiconvex
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The linear city: price competition

Tirole, *The Theory of Industrial Organization*, Chapter 7 introduction and §7.1.1.1,
pp. 277-281.

Consumers are uniform with density `1` on the city `[0, 1]` and have unit demands; firm 1 is at
`a ≥ 0`, firm 2 at `1 − b` with `b ≥ 0`, both with unit cost `c`. A consumer at `x` who buys
from a store at `y` at price `p` pays the generalized cost `p + t|x − y|` (linear transport,
`linCost`) or `p + t(x − y)²` (quadratic transport, `quadCost`). With the market covered
(Tirole's assumption that `s̄` is large) a firm's demand is the length of the set of
consumers whose generalized cost is weakly lowest at that firm (`coveredDemand`); with a finite
surplus `s̄` the consumer must also be willing to buy (`cityDemand`).

* `claim_7_0_a`: free entry with a strictly decreasing per-firm profit gives the integer part
  of the real zero-profit number of firms.
* `lc_demand₁`, `lc_demand₂`, `eq_7_5`, `eq_7_6`, `claim_7_1_a`: the quadratic-cost demands; at
  the extremes, linear and quadratic costs give the same demands (`claim_7_1_a_remark`), but
  not at interior locations (`claim_7_1_a_remark_not_robust`).
* `claim_7_1_b`: the profit `(pᵢ − c)(pⱼ − pᵢ + t)/2t` and strategic complementarity.
* `claim_7_1_c`, `eq_7_1`, `eq_7_2`: the best response and the unique Nash equilibrium
  `p = c + t`, profit `t/2`, of the global (covered-market) price game, for both transport
  technologies; `eq_7_1_mwg` matches MWG Example 12.C.2.
* `claim_7_1_d`, `eq_7_3`, `eq_7_4`: at a common location the game is Bertrand's; `eq_7_3` as
  printed (`p = 0`) is false when `c > 0` (`eq_7_3_printed_false`); the true price is `c`.
* `lcgProfit`, `lcg_nash_iff`: the generic covered-market price game, with global best
  responses and a unique Nash equilibrium; `lc_quadProfit₁_eq`, `lc_quadProfit₂_eq` put the
  quadratic-cost game at general locations in that form.

General locations (`claim_7_1_e`-`claim_7_1_g`, (7.5)-(7.8) equilibrium, Exercise 7.1) are in
`TIOProductDifferentiation.LinearCityGeneral`.

Departures (see `docs/corrections.md`): ties between firms (a null set of consumers) count for
both firms' demands; the equilibria are proved for the covered-market game (Tirole's
assumption); free entry is pinned down by a strictly decreasing per-firm profit; (7.3) is
corrected to `p = c`.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### Free entry (p. 278) -/

/-- `N` firms is a free-entry number of firms for the per-firm profit `prof(n)` with `n` firms:
active firms do not lose money and one more entrant would. -/
def IsFreeEntryNumber (prof : ℝ → ℝ) (N : ℕ) : Prop :=
  0 ≤ prof N ∧ prof (N + 1) < 0

/-- **Claim** (Tirole, Ch 7 introduction, p. 278). If the zero-profit condition gives a
noninteger number of firms `n*`, "the actual solution ... is the integer closest to but not
exceeding the real number calculated". Pinned down: with a strictly decreasing per-firm profit
`prof` and `prof(n*) = 0`, the free-entry numbers of firms are exactly `⌊n*⌋`, which is the
largest integer not exceeding `n*`. -/
theorem claim_7_0_a {prof : ℝ → ℝ} (hanti : StrictAnti prof) {nstar : ℝ} (h0 : 0 ≤ nstar)
    (hz : prof nstar = 0) (N : ℕ) :
    (IsFreeEntryNumber prof N ↔ N = ⌊nstar⌋₊) ∧ (⌊nstar⌋₊ : ℝ) ≤ nstar ∧
      ∀ m : ℕ, (m : ℝ) ≤ nstar → m ≤ ⌊nstar⌋₊ := by
  refine ⟨?_, Nat.floor_le h0, fun m hm => Nat.le_floor hm⟩
  rw [eq_comm, Nat.floor_eq_iff h0, IsFreeEntryNumber, ← hz]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      push Not at hc
      linarith [hanti hc]
    · by_contra hc
      push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · linarith [hanti hc]
      · rw [hc] at h2; exact absurd h2 (lt_irrefl _)
  · rintro ⟨h1, h2⟩
    refine ⟨hanti.antitone h1, hanti h2⟩

/-- **Claim, instance** (Tirole, p. 278). With `prof(n) = 5/2 − n` the zero-profit number is
`5/2` and the free-entry number of firms is `2`. -/
theorem claim_7_0_a_instance :
    IsFreeEntryNumber (fun n => 5 / 2 - n) 2 ∧ ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

/-! ### The model (p. 279) -/

/-- Linear generalized cost `p + t|x − y|` of a consumer at `x` buying at price `p` from the
store at `y` (Tirole, p. 279). -/
def linCost (t p y x : ℝ) : ℝ := p + t * |x - y|

/-- Quadratic generalized cost `p + t(x − y)²` (Tirole, p. 279). -/
def quadCost (t p y x : ℝ) : ℝ := p + t * (x - y) ^ 2

/-- Covered-market demand for a firm whose consumers face generalized cost `C₁` against the
rival's `C₂`: the length of the set of consumers in `[0, 1]` for whom `C₁ ≤ C₂`. -/
noncomputable def coveredDemand (C₁ C₂ : ℝ → ℝ) : ℝ :=
  volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ C₁ x ≤ C₂ x}

/-- Demand with gross surplus `s̄`: the consumer must also be willing to buy (`C₁ ≤ s̄`). -/
noncomputable def cityDemand (sbar : ℝ) (C₁ C₂ : ℝ → ℝ) : ℝ :=
  volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ C₁ x ≤ C₂ x ∧ C₁ x ≤ sbar}

/-- The clamp of a real number to `[0, 1]`. -/
def clamp01 (m : ℝ) : ℝ := max (min 1 m) 0

theorem clamp01_of_mem {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : clamp01 m = m := by
  unfold clamp01; rw [min_eq_right h1, max_eq_left h0]

theorem clamp01_nonneg (m : ℝ) : 0 ≤ clamp01 m := le_max_right _ _

theorem clamp01_le_one (m : ℝ) : clamp01 m ≤ 1 :=
  max_le (min_le_left _ _) zero_le_one

theorem clamp01_of_nonpos {m : ℝ} (h : m ≤ 0) : clamp01 m = 0 := by
  unfold clamp01; rw [min_eq_right (by linarith), max_eq_right h]

theorem clamp01_of_one_le {m : ℝ} (h : 1 ≤ m) : clamp01 m = 1 := by
  unfold clamp01; rw [min_eq_left h, max_eq_left zero_le_one]

theorem clamp01_pos {m : ℝ} (h : 0 < m) : 0 < clamp01 m := by
  unfold clamp01; exact lt_max_of_lt_left (lt_min one_pos h)

theorem clamp01_lt_one {m : ℝ} (h : m < 1) : clamp01 m < 1 := by
  unfold clamp01; exact max_lt (min_lt_of_right_lt h) one_pos

theorem clamp01_one_sub (m : ℝ) : clamp01 (1 - m) = 1 - clamp01 m := by
  rcases le_or_gt m 0 with h | h
  · rw [clamp01_of_nonpos h, clamp01_of_one_le (by linarith)]; ring
  rcases le_or_gt m 1 with h' | h'
  · rw [clamp01_of_mem h.le h', clamp01_of_mem (by linarith) (by linarith)]
  · rw [clamp01_of_one_le h'.le, clamp01_of_nonpos (by linarith)]; ring

theorem continuous_clamp01 : Continuous clamp01 :=
  (continuous_const.min continuous_id).max continuous_const

/-- The consumers in `[0, 1]` to the left of `m` have total length `clamp01 m`. -/
theorem lc_vol_le (m : ℝ) : volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x ≤ m} = clamp01 m := by
  have hs : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x ≤ m} = Set.Icc 0 (min 1 m) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    tauto
  rw [hs, Real.volume_real_Icc, sub_zero]
  rfl

/-- The consumers in `[0, 1]` to the right of `m` have total length `clamp01 (1 − m)`. -/
theorem lc_vol_ge (m : ℝ) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ m ≤ x} = clamp01 (1 - m) := by
  have hs : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ m ≤ x} = Set.Icc (max 0 m) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff]
    tauto
  rw [hs, Real.volume_real_Icc]
  unfold clamp01
  congr 1
  rcases le_total 0 m with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

/-- Two demand sets with the same members in `[0, 1]` have the same length. -/
theorem lc_set_congr {P Q : ℝ → Prop} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, P x ↔ Q x) :
    {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ P x} = {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ Q x} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, hp⟩ => ⟨hx, (h x hx).1 hp⟩, fun ⟨hx, hq⟩ => ⟨hx, (h x hx).2 hq⟩⟩

/-- Every demand lies in `[0, 1]`. -/
theorem coveredDemand_le_one (C₁ C₂ : ℝ → ℝ) : coveredDemand C₁ C₂ ≤ 1 := by
  unfold coveredDemand
  calc volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ C₁ x ≤ C₂ x}
      ≤ volume.real (Set.Icc (0 : ℝ) 1) :=
        measureReal_mono (fun x hx => hx.1) measure_Icc_lt_top.ne
    _ = 1 := by rw [Real.volume_real_Icc]; norm_num

/-! ### Quadratic transport costs: demands (pp. 279-281) -/

/-- The indifferent consumer with quadratic costs, firm 1 at `a`, firm 2 at `1 − b`
((7.5), p. 280): `x = a + (1 − a − b)/2 + (p₂ − p₁)/(2t(1 − a − b))`. -/
noncomputable def xq (t a b p₁ p₂ : ℝ) : ℝ :=
  a + (1 - a - b) / 2 + (p₂ - p₁) / (2 * t * (1 - a - b))

/-- With quadratic costs a consumer weakly prefers firm 1 iff she lives left of `xq`. -/
theorem lc_quad_pref {t a b p₁ p₂ x : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    quadCost t p₁ a x ≤ quadCost t p₂ (1 - b) x ↔ x ≤ xq t a b p₁ p₂ := by
  have hL : 0 < 2 * t * (1 - a - b) := mul_pos (by positivity) (by linarith)
  have hx : xq t a b p₁ p₂ =
      ((a + (1 - a - b) / 2) * (2 * t * (1 - a - b)) + (p₂ - p₁)) / (2 * t * (1 - a - b)) := by
    have hL' : (1 - a - b) ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
    unfold xq; field_simp
  rw [hx, le_div_iff₀ hL, quadCost, quadCost]
  constructor <;> intro h <;> nlinarith

/-- With quadratic costs a consumer weakly prefers firm 2 iff she lives right of `xq`. -/
theorem lc_quad_pref' {t a b p₁ p₂ x : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    quadCost t p₂ (1 - b) x ≤ quadCost t p₁ a x ↔ xq t a b p₁ p₂ ≤ x := by
  have hL : 0 < 2 * t * (1 - a - b) := mul_pos (by positivity) (by linarith)
  have hx : xq t a b p₁ p₂ =
      ((a + (1 - a - b) / 2) * (2 * t * (1 - a - b)) + (p₂ - p₁)) / (2 * t * (1 - a - b)) := by
    have hL' : (1 - a - b) ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
    unfold xq; field_simp
  rw [hx, div_le_iff₀ hL, quadCost, quadCost]
  constructor <;> intro h <;> nlinarith

/-- Firm 1's covered-market demand with quadratic costs is `xq` clamped to `[0, 1]`. -/
theorem lc_demand₁ {t a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (p₁ p₂ : ℝ) :
    coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b)) = clamp01 (xq t a b p₁ p₂) := by
  unfold coveredDemand
  rw [lc_set_congr (Q := fun x => x ≤ xq t a b p₁ p₂) (fun x _ => lc_quad_pref ht hab),
    lc_vol_le]

/-- Firm 2's covered-market demand with quadratic costs is `1 − xq` clamped to `[0, 1]`. -/
theorem lc_demand₂ {t a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (p₁ p₂ : ℝ) :
    coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a) = clamp01 (1 - xq t a b p₁ p₂) := by
  unfold coveredDemand
  rw [lc_set_congr (Q := fun x => xq t a b p₁ p₂ ≤ x) (fun x _ => lc_quad_pref' ht hab),
    lc_vol_ge]

/-- `1 − xq = b + (1 − a − b)/2 + (p₁ − p₂)/(2t(1 − a − b))`. -/
theorem lc_one_sub_xq (t a b p₁ p₂ : ℝ) :
    1 - xq t a b p₁ p₂ = b + (1 - a - b) / 2 + (p₁ - p₂) / (2 * t * (1 - a - b)) := by
  unfold xq
  have : (p₁ - p₂) / (2 * t * (1 - a - b)) = -((p₂ - p₁) / (2 * t * (1 - a - b))) := by
    rw [← neg_div]; ring_nf
  rw [this]; ring

/-- The two covered-market demands add up to the whole city. -/
theorem lc_demand_sum {t a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (p₁ p₂ : ℝ) :
    coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b)) +
      coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a) = 1 := by
  rw [lc_demand₁ ht hab, lc_demand₂ ht hab, clamp01_one_sub]; ring

/-- **Equation (7.5)** (Tirole, §7.1.1.1, p. 280). With quadratic costs, firm 1 at `a`, firm 2
at `1 − b`, `a + b < 1`, and the market covered, the indifferent consumer `x` equates the
generalized costs, and firm 1's demand is `D₁ = x = a + (1 − a − b)/2 + (p₂ − p₁)/2t(1 − a − b)`
as long as this lies in `[0, 1]`. -/
theorem eq_7_5 {t a b p₁ p₂ : ℝ} (ht : 0 < t) (hab : a + b < 1) (h0 : 0 ≤ xq t a b p₁ p₂)
    (h1 : xq t a b p₁ p₂ ≤ 1) :
    quadCost t p₁ a (xq t a b p₁ p₂) = quadCost t p₂ (1 - b) (xq t a b p₁ p₂) ∧
      coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b)) =
        a + (1 - a - b) / 2 + (p₂ - p₁) / (2 * t * (1 - a - b)) := by
  refine ⟨le_antisymm ((lc_quad_pref ht hab).2 le_rfl) ((lc_quad_pref' ht hab).2 le_rfl), ?_⟩
  rw [lc_demand₁ ht hab, clamp01_of_mem h0 h1]
  rfl

/-- **Equation (7.6)** (Tirole, §7.1.1.1, p. 281). Under the same conditions firm 2's demand is
`D₂ = 1 − x = b + (1 − a − b)/2 + (p₁ − p₂)/2t(1 − a − b)`. -/
theorem eq_7_6 {t a b p₁ p₂ : ℝ} (ht : 0 < t) (hab : a + b < 1) (h0 : 0 ≤ xq t a b p₁ p₂)
    (h1 : xq t a b p₁ p₂ ≤ 1) :
    coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a) =
      b + (1 - a - b) / 2 + (p₁ - p₂) / (2 * t * (1 - a - b)) := by
  rw [lc_demand₂ ht hab, clamp01_of_mem (by linarith) (by linarith), lc_one_sub_xq]

/-- At the extremes (`a = b = 0`) the indifferent consumer is `(p₂ − p₁ + t)/2t`. -/
theorem lc_xq_zero {t : ℝ} (ht : 0 < t) (p₁ p₂ : ℝ) :
    xq t 0 0 p₁ p₂ = (p₂ - p₁ + t) / (2 * t) := by
  unfold xq; field_simp; ring

/-- **Claim** (Tirole, §7.1.1.1, p. 279). Quadratic costs, stores at the extremes: the
indifferent consumer solves `p₁ + tx² = p₂ + t(1 − x)²`, i.e. `x = (p₂ − p₁ + t)/2t`, and when
the prices differ by at most `t` (neither firm loses all demand) the covered-market demands are
`D₁ = (p₂ − p₁ + t)/2t` and `D₂ = (p₁ − p₂ + t)/2t`. -/
theorem claim_7_1_a {t p₁ p₂ : ℝ} (ht : 0 < t) :
    (∀ x, p₁ + t * x ^ 2 = p₂ + t * (1 - x) ^ 2 ↔ x = (p₂ - p₁ + t) / (2 * t)) ∧
      (p₂ - p₁ ≤ t → p₁ - p₂ ≤ t →
        coveredDemand (quadCost t p₁ 0) (quadCost t p₂ 1) = (p₂ - p₁ + t) / (2 * t) ∧
          coveredDemand (quadCost t p₂ 1) (quadCost t p₁ 0) = (p₁ - p₂ + t) / (2 * t)) := by
  refine ⟨fun x => ?_, fun h₁ h₂ => ?_⟩
  · rw [eq_div_iff (by positivity)]
    constructor <;> intro h <;> linear_combination h
  · have hx0 : 0 ≤ xq t 0 0 p₁ p₂ := by
      rw [lc_xq_zero ht]; exact div_nonneg (by linarith) (by positivity)
    have hx1 : xq t 0 0 p₁ p₂ ≤ 1 := by
      rw [lc_xq_zero ht, div_le_one (by positivity)]; linarith
    have hd₁ := (eq_7_5 ht (by norm_num) hx0 hx1).2
    have hd₂ := eq_7_6 ht (by norm_num) hx0 hx1
    rw [sub_zero] at hd₁ hd₂
    refine ⟨?_, ?_⟩
    · rw [hd₁]; field_simp; ring
    · rw [hd₂]; field_simp; ring

/-- **Remark** (Tirole, §7.1.1.1, p. 279). When the stores are at the two extremes of the city
the covered-market demands are the same for linear as for quadratic transport costs. -/
theorem claim_7_1_a_remark (t p₁ p₂ : ℝ) :
    coveredDemand (linCost t p₁ 0) (linCost t p₂ 1) =
        coveredDemand (quadCost t p₁ 0) (quadCost t p₂ 1) ∧
      coveredDemand (linCost t p₂ 1) (linCost t p₁ 0) =
        coveredDemand (quadCost t p₂ 1) (quadCost t p₁ 0) := by
  have key : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      linCost t p₁ 0 x - linCost t p₂ 1 x = quadCost t p₁ 0 x - quadCost t p₂ 1 x := by
    intro x hx
    unfold linCost quadCost
    rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonpos (by linarith [hx.2])]
    ring
  unfold coveredDemand
  constructor
  · rw [lc_set_congr (Q := fun x => quadCost t p₁ 0 x ≤ quadCost t p₂ 1 x)
      (fun x hx => by have := key x hx; constructor <;> intro h <;> linarith)]
  · rw [lc_set_congr (Q := fun x => quadCost t p₂ 1 x ≤ quadCost t p₁ 0 x)
      (fun x hx => by have := key x hx; constructor <;> intro h <;> linarith)]

/-- **Footnote 3** (Tirole, p. 279), bridge to §2.1 (`TIO.ProductSelection.claim_2_1_2_b`). The
linear-cost demands derived in Chapter 2 (with surplus `s̄`, unit mass) are the covered-market
demands used here whenever `|p₂ − p₁| ≤ t` and the indifferent consumer buys. -/
theorem footnote_7_3 {sbar t p₁ p₂ : ℝ} (ht : 0 < t) (h₁ : p₂ - p₁ ≤ t) (h₂ : p₁ - p₂ ≤ t)
    (hbuy : p₁ + p₂ + t ≤ 2 * sbar) :
    TIO.ProductSelection.cityD₁ 1 sbar t p₁ p₂ = coveredDemand (linCost t p₁ 0) (linCost t p₂ 1) ∧
      TIO.ProductSelection.cityD₂ 1 sbar t p₁ p₂ =
        coveredDemand (linCost t p₂ 1) (linCost t p₁ 0) := by
  obtain ⟨e₁, e₂⟩ := TIO.ProductSelection.claim_2_1_2_b (N := 1) ht h₁ h₂ hbuy
  obtain ⟨r₁, r₂⟩ := claim_7_1_a_remark t p₁ p₂
  obtain ⟨d₁, d₂⟩ := (claim_7_1_a (p₁ := p₁) (p₂ := p₂) ht).2 h₁ h₂
  rw [e₁, e₂, r₁, r₂, d₁, d₂, TIO.ProductSelection.xTilde]
  constructor
  · ring
  · field_simp; ring

/-- **Remark, not robust** (Tirole, §7.1.1.1, pp. 279-280). Away from the extremes linear and
quadratic costs give different demands: with `t = 1`, firm 1 at `0`, firm 2 at `1/2`,
`p₁ = 2/5`, `p₂ = 1`, firm 1 serves the whole city with linear costs but only `17/20` of it
with quadratic costs. -/
theorem claim_7_1_a_remark_not_robust :
    coveredDemand (linCost 1 (2 / 5) 0) (linCost 1 1 (1 - 1 / 2)) = 1 ∧
      coveredDemand (quadCost 1 (2 / 5) 0) (quadCost 1 1 (1 - 1 / 2)) = 17 / 20 := by
  refine ⟨?_, ?_⟩
  · have hs : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧
        linCost 1 (2 / 5) 0 x ≤ linCost 1 1 (1 - 1 / 2) x} = Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx
      unfold linCost
      rw [abs_of_nonneg (by linarith [hx.1])]
      rcases le_total (1 / 2) x with h | h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    unfold coveredDemand
    rw [hs, Real.volume_real_Icc]; norm_num
  · rw [lc_demand₁ one_pos (by norm_num), clamp01_of_mem (by norm_num [xq]) (by norm_num [xq])]
    norm_num [xq]

/-! ### The price game: a generic covered-market profit -/

/-- A firm's covered-market profit `(p − c)·clamp((q + K − p)/2T)` against the rival price `q`.
With quadratic costs firm 1 has `T = t(1 − a − b)`, `K = T(1 + a − b)` and firm 2 has
`K = T(1 + b − a)` (`lc_quadProfit₁_eq`, `lc_quadProfit₂_eq`). -/
noncomputable def lcgProfit (T K c p q : ℝ) : ℝ := (p - c) * clamp01 ((q + K - p) / (2 * T))

theorem lcg_mid {T K c p q : ℝ} (hT : 0 < T) (h1 : q + K - 2 * T ≤ p) (h2 : p ≤ q + K) :
    lcgProfit T K c p q = (p - c) * ((q + K - p) / (2 * T)) := by
  unfold lcgProfit
  rw [clamp01_of_mem (div_nonneg (by linarith) (by positivity))
    ((div_le_one (by positivity)).2 (by linarith))]

theorem lcg_low {T K c p q : ℝ} (hT : 0 < T) (h : p ≤ q + K - 2 * T) :
    lcgProfit T K c p q = p - c := by
  unfold lcgProfit
  rw [clamp01_of_one_le ((one_le_div (by positivity)).2 (by linarith)), mul_one]

theorem lcg_high {T K c p q : ℝ} (hT : 0 < T) (h : q + K ≤ p) : lcgProfit T K c p q = 0 := by
  unfold lcgProfit
  rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]

theorem lcg_at_cost (T K c q : ℝ) : lcgProfit T K c c q = 0 := by
  simp [lcgProfit]

/-- **Best response, interior region.** If `0 ≤ q + K − c ≤ 4T`, the price `(q + K + c)/2` is a
global best response, earning `(q + K − c)²/8T`; if `q + K − c > 0` it is the only one. -/
theorem lcg_br_interior {T K c q : ℝ} (hT : 0 < T) (hu0 : 0 ≤ q + K - c)
    (hu4 : q + K - c ≤ 4 * T) :
    lcgProfit T K c ((q + K + c) / 2) q = (q + K - c) ^ 2 / (8 * T) ∧
      (∀ p, lcgProfit T K c p q ≤ lcgProfit T K c ((q + K + c) / 2) q) ∧
      (0 < q + K - c → ∀ p, p ≠ (q + K + c) / 2 →
        lcgProfit T K c p q < lcgProfit T K c ((q + K + c) / 2) q) := by
  set m := (q + K + c) / 2 with hm
  have hmid : lcgProfit T K c m q = (m - c) * ((q + K - m) / (2 * T)) :=
    lcg_mid hT (by rw [hm]; linarith) (by rw [hm]; linarith)
  have hval : lcgProfit T K c m q = (q + K - c) ^ 2 / (8 * T) := by
    rw [hmid, hm]; field_simp; ring
  have key : ∀ p, (m - c) * ((q + K - m) / (2 * T)) - (p - c) * ((q + K - p) / (2 * T)) =
      (p - m) ^ 2 / (2 * T) := fun p => by rw [hm]; field_simp; ring
  have hv0 : 0 ≤ (q + K - c) ^ 2 / (8 * T) := by positivity
  -- the general comparison, strict when `p ≠ m` and `u > 0`
  have main : ∀ p, lcgProfit T K c p q ≤ lcgProfit T K c m q ∧
      (0 < q + K - c → p ≠ m → lcgProfit T K c p q < lcgProfit T K c m q) := by
    intro p
    have hsq : 0 ≤ (p - m) ^ 2 / (2 * T) := by positivity
    have hsq' : p ≠ m → 0 < (p - m) ^ 2 / (2 * T) := fun hne => by
      have : p - m ≠ 0 := sub_ne_zero.2 hne
      positivity
    have hvpos : 0 < q + K - c → 0 < (q + K - c) ^ 2 / (8 * T) := fun hu => by positivity
    rcases le_or_gt (q + K) p with h | h
    · rw [lcg_high hT h, hval]
      exact ⟨hv0, fun hu _ => hvpos hu⟩
    rcases le_or_gt p (q + K - 2 * T) with h' | h'
    · rw [lcg_low hT h']
      rcases le_or_gt p c with hc | hc
      · rw [hval]
        exact ⟨by linarith, fun hu _ => by linarith [hvpos hu]⟩
      · have hge : p - c ≤ (p - c) * ((q + K - p) / (2 * T)) :=
          le_mul_of_one_le_right (by linarith) ((one_le_div (by positivity)).2 (by linarith))
        rw [hmid]
        have := key p
        exact ⟨by linarith, fun _ hne => by linarith [hsq' hne]⟩
    · rw [lcg_mid hT h'.le h.le, hmid]
      have := key p
      exact ⟨by linarith, fun _ hne => by linarith [hsq' hne]⟩
  exact ⟨hval, fun p => (main p).1, fun hu p hne => (main p).2 hu hne⟩

/-- **Best response, upper region.** If `q + K − c > 4T`, the unique best response is the
price `q + K − 2T` that just captures the whole market. -/
theorem lcg_br_high {T K c q : ℝ} (hT : 0 < T) (hu : 4 * T < q + K - c) :
    lcgProfit T K c (q + K - 2 * T) q = q + K - 2 * T - c ∧
      ∀ p, p ≠ q + K - 2 * T → lcgProfit T K c p q < lcgProfit T K c (q + K - 2 * T) q := by
  have hval : lcgProfit T K c (q + K - 2 * T) q = q + K - 2 * T - c := lcg_low hT le_rfl
  refine ⟨hval, fun p hne => ?_⟩
  rw [hval]
  rcases le_or_gt (q + K) p with h | h
  · rw [lcg_high hT h]; linarith
  rcases lt_or_ge p (q + K - 2 * T) with h' | h'
  · rw [lcg_low hT h'.le]; linarith
  · have hgt : q + K - 2 * T < p := lt_of_le_of_ne h' (Ne.symm hne)
    rw [lcg_mid hT h' h.le]
    have key : q + K - 2 * T - c - (p - c) * ((q + K - p) / (2 * T)) =
        (p - (q + K - 2 * T)) * (p - 2 * T - c) / (2 * T) := by field_simp; ring
    have : 0 < (p - (q + K - 2 * T)) * (p - 2 * T - c) / (2 * T) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith

/-- A firm facing `q + K − c > 0` can earn a strictly positive profit. -/
theorem lcg_pos {T K c q : ℝ} (hT : 0 < T) (hu : 0 < q + K - c) :
    0 < lcgProfit T K c ((q + K + c) / 2) q := by
  unfold lcgProfit
  refine mul_pos (by linarith) (clamp01_pos (div_pos (by linarith) (by positivity)))

/-- In a Nash equilibrium of the covered-market game, each firm's rival leaves it room:
`p_b + K_a − c > 0`. -/
theorem lcg_eqm_u_pos {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hKa : 0 < Ka)
    (hsum : Ka + Kb = 2 * T)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : 0 < pb + Ka - c := by
  by_contra hcon
  push Not at hcon
  have hna : 0 ≤ lcgProfit T Ka c pa pb := by have := ha c; rwa [lcg_at_cost] at this
  have hnb : 0 ≤ lcgProfit T Kb c pb pa := by have := hb c; rwa [lcg_at_cost] at this
  -- firm `b` prices below cost, so it must sell nothing
  have hD : clamp01 ((pa + Kb - pb) / (2 * T)) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : lcgProfit T Kb c pb pa < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
    linarith
  have harg : pa + Kb - pb ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [clamp01_pos (div_pos hpos (by positivity) : 0 < (pa + Kb - pb) / (2 * T))]
  -- then firm `a` serves everyone below cost
  rw [lcg_low hT (by linarith)] at hna
  linarith

/-- In a Nash equilibrium of the covered-market game each price is the interior best response
`(p_b + K_a + c)/2` to the other. -/
theorem lcg_eqm_br {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hKa : 0 < Ka) (hKb : 0 < Kb)
    (hsum : Ka + Kb = 2 * T)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : pa = (pb + Ka + c) / 2 := by
  have hua := lcg_eqm_u_pos hT hKa hsum ha hb
  have hub := lcg_eqm_u_pos hT hKb (by linarith) hb ha
  -- firm `b` earns a positive profit, so it has positive demand
  have hPb : 0 < lcgProfit T Kb c pb pa := (lcg_pos hT hub).trans_le (hb _)
  have hDb : pb + Ka - 2 * T < pa := by
    by_contra hle
    push Not at hle
    rw [lcg_high hT (by linarith)] at hPb
    exact lt_irrefl _ hPb
  rcases le_or_gt (pb + Ka - c) (4 * T) with h4 | h4
  · by_contra hne
    linarith [(lcg_br_interior hT hua.le h4).2.2 hua pa hne, ha ((pb + Ka + c) / 2)]
  · exact absurd (ha (pb + Ka - 2 * T))
      (not_le.2 ((lcg_br_high hT h4).2 pa (by intro h; linarith)))

/-- **The covered-market price game.** With `T > 0`, `K₁, K₂ > 0`, `K₁ + K₂ = 2T`, the unique
Nash equilibrium is `p₁ = c + (2K₁ + K₂)/3`, `p₂ = c + (K₁ + 2K₂)/3`. -/
theorem lcg_nash_iff {T K₁ K₂ c : ℝ} (hT : 0 < T) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hsum : K₁ + K₂ = 2 * T) (p₁ p₂ : ℝ) :
    IsNashPair (lcgProfit T K₁ c) (lcgProfit T K₂ c) p₁ p₂ ↔
      p₁ = c + (2 * K₁ + K₂) / 3 ∧ p₂ = c + (K₁ + 2 * K₂) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := lcg_eqm_br hT hK₁ hK₂ hsum h1 h2
    have e2 := lcg_eqm_br hT hK₂ hK₁ (by linarith) h2 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h := (lcg_br_interior (K := K₁) (c := c) (q := c + (K₁ + 2 * K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (K₁ + 2 * K₂) / 3 + K₁ + c) / 2 = c + (2 * K₁ + K₂) / 3 by ring] at h
    · have h := (lcg_br_interior (K := K₂) (c := c) (q := c + (2 * K₁ + K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (2 * K₁ + K₂) / 3 + K₂ + c) / 2 = c + (K₁ + 2 * K₂) / 3 by ring] at h

/-! ### Quadratic costs, general locations: the profits -/

/-- Firm 1's covered-market profit with quadratic costs, firm 1 at `a`, firm 2 at `1 − b`. -/
noncomputable def quadProfit₁ (t c a b p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b))

/-- Firm 2's covered-market profit (own price first). -/
noncomputable def quadProfit₂ (t c a b p₂ p₁ : ℝ) : ℝ :=
  (p₂ - c) * coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a)

theorem lc_quadProfit₁_eq {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    quadProfit₁ t c a b = lcgProfit (t * (1 - a - b)) (t * (1 - a - b) * (1 + a - b)) c := by
  have hL : (1 - a - b) ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  funext p₁ p₂
  rw [quadProfit₁, lc_demand₁ ht hab, lcgProfit]
  congr 2
  unfold xq; field_simp; ring

theorem lc_quadProfit₂_eq {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    quadProfit₂ t c a b = lcgProfit (t * (1 - a - b)) (t * (1 - a - b) * (1 + b - a)) c := by
  have hL : (1 - a - b) ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  funext p₂ p₁
  rw [quadProfit₂, lc_demand₂ ht hab, lcgProfit, lc_one_sub_xq]
  congr 2
  field_simp; ring

/-! ### Stores at the extremes (p. 280) -/

/-- Firm 1's covered-market profit with linear costs, stores at the extremes. -/
noncomputable def linProfit₁ (t c p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * coveredDemand (linCost t p₁ 0) (linCost t p₂ 1)

/-- Firm 2's covered-market profit with linear costs, stores at the extremes. -/
noncomputable def linProfit₂ (t c p₂ p₁ : ℝ) : ℝ :=
  (p₂ - c) * coveredDemand (linCost t p₂ 1) (linCost t p₁ 0)

/-- The profit `Πⁱ(pᵢ, pⱼ) = (pᵢ − c)(pⱼ − pᵢ + t)/2t` of the text (Tirole, p. 280). -/
noncomputable def lcIntProfit (t c p q : ℝ) : ℝ := (p - c) * (q - p + t) / (2 * t)

theorem lc_quadProfit₁_zero {t c : ℝ} (ht : 0 < t) : quadProfit₁ t c 0 0 = lcgProfit t t c := by
  rw [lc_quadProfit₁_eq ht (by norm_num)]; norm_num

theorem lc_quadProfit₂_zero {t c : ℝ} (ht : 0 < t) : quadProfit₂ t c 0 0 = lcgProfit t t c := by
  rw [lc_quadProfit₂_eq ht (by norm_num)]; norm_num

theorem lc_linProfit₁_eq (t c : ℝ) : linProfit₁ t c = quadProfit₁ t c 0 0 := by
  funext p₁ p₂
  rw [linProfit₁, quadProfit₁, (claim_7_1_a_remark t p₁ p₂).1, sub_zero]

theorem lc_linProfit₂_eq (t c : ℝ) : linProfit₂ t c = quadProfit₂ t c 0 0 := by
  funext p₂ p₁
  rw [linProfit₂, quadProfit₂, (claim_7_1_a_remark t p₁ p₂).2, sub_zero]

/-- **Claim** (Tirole, §7.1.1.1, p. 280). Stores at the extremes, linear or quadratic costs:
(i) as long as `|pᵢ − pⱼ| ≤ t` each firm's profit is `Πⁱ(pᵢ, pⱼ) = (pᵢ − c)(pⱼ − pᵢ + t)/2t`;
(ii) `∂Πⁱ/∂pᵢ = (pⱼ + c + t − 2pᵢ)/2t`; (iii) `Πⁱᵢⱼ = 1/2t > 0`: prices are strategic
complements. -/
theorem claim_7_1_b {t c : ℝ} (ht : 0 < t) :
    (∀ p q, |p - q| ≤ t →
      quadProfit₁ t c 0 0 p q = lcIntProfit t c p q ∧
        quadProfit₂ t c 0 0 p q = lcIntProfit t c p q ∧
        linProfit₁ t c p q = lcIntProfit t c p q ∧ linProfit₂ t c p q = lcIntProfit t c p q) ∧
      (∀ p q, HasDerivAt (fun x => lcIntProfit t c x q) ((q + c + t - 2 * p) / (2 * t)) p) ∧
      (∀ p q, HasDerivAt (fun y => (y + c + t - 2 * p) / (2 * t)) (1 / (2 * t)) q) ∧
      StrategicComplements (fun _ _ => 1 / (2 * t)) := by
  refine ⟨fun p q hpq => ?_, fun p q => ?_, fun p q => ?_, fun _ _ => by positivity⟩
  · have hint : lcgProfit t t c p q = lcIntProfit t c p q := by
      rw [abs_le] at hpq
      rw [lcg_mid ht (by linarith) (by linarith), lcIntProfit]
      ring
    rw [lc_linProfit₁_eq, lc_linProfit₂_eq, lc_quadProfit₁_zero ht, lc_quadProfit₂_zero ht]
    exact ⟨hint, hint, hint, hint⟩
  · have h := ((((hasDerivAt_id' p).sub_const c).mul
      (((hasDerivAt_const p q).sub (hasDerivAt_id' p)).add_const t)).div_const (2 * t))
    convert h using 1
    · funext x; simp only [lcIntProfit, Pi.mul_apply, Pi.sub_apply]
    · simp only [Pi.sub_apply]; ring
  · have h := ((((hasDerivAt_id' q).add_const c).add_const t).sub_const (2 * p)).div_const (2 * t)
    convert h using 1

/-- **Claim** (Tirole, §7.1.1.1, p. 280). Stores at the extremes: the first-order condition
`pⱼ + c + t − 2pᵢ = 0` (the derivative of `(7.1.b)` vanishes) gives the reaction function
`Rᵢ(pⱼ) = (pⱼ + c + t)/2`; the second-order condition holds (`∂²Πⁱ/∂pᵢ² = −1/t < 0`); and
`Rᵢ(pⱼ)` is a global best response in the covered-market game (both transport technologies)
whenever `c − t ≤ pⱼ ≤ c + 3t`, the unique one if `pⱼ > c − t`. When `t = 0` all consumers
compare prices only (`claim_7_1_d`), the Bertrand case. -/
theorem claim_7_1_c {t c : ℝ} (ht : 0 < t) :
    (∀ p q, (q + c + t - 2 * p) / (2 * t) = 0 ↔ p = (q + c + t) / 2) ∧
      (∀ p q, HasDerivAt (fun x => (q + c + t - 2 * x) / (2 * t)) (-1 / t) p) ∧ -1 / t < 0 ∧
      ∀ q, c - t ≤ q → q ≤ c + 3 * t → ∀ p,
        quadProfit₁ t c 0 0 p q ≤ quadProfit₁ t c 0 0 ((q + c + t) / 2) q ∧
          linProfit₁ t c p q ≤ linProfit₁ t c ((q + c + t) / 2) q ∧
          (c - t < q → p ≠ (q + c + t) / 2 →
            quadProfit₁ t c 0 0 p q < quadProfit₁ t c 0 0 ((q + c + t) / 2) q) := by
  refine ⟨fun p q => ?_, fun p q => ?_, by
    have : 0 < 1 / t := by positivity
    rw [neg_div]; linarith, fun q h1 h2 p => ?_⟩
  · rw [div_eq_zero_iff, or_iff_left (by positivity)]
    constructor <;> intro h <;> linarith
  · have h := ((hasDerivAt_const p (q + c + t)).sub ((hasDerivAt_id' p).const_mul 2)).div_const
      (2 * t)
    convert h using 1
    field_simp
    ring
  · have hbr := lcg_br_interior (K := t) (c := c) (q := q) ht (by linarith) (by linarith)
    rw [show (q + t + c) / 2 = (q + c + t) / 2 by ring] at hbr
    rw [lc_linProfit₁_eq, lc_quadProfit₁_zero ht]
    exact ⟨hbr.2.1 p, hbr.2.1 p, fun hq hne => hbr.2.2 (by linarith) p hne⟩

/-- **Equation (7.1)** (Tirole, p. 280). Stores at the extremes, linear or quadratic costs:
`p₁ᶜ = p₂ᶜ = c + t` is a Nash equilibrium of the covered-market price game, and the only one. -/
theorem eq_7_1 {t c : ℝ} (ht : 0 < t) :
    IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0) (c + t) (c + t) ∧
      IsNashPair (linProfit₁ t c) (linProfit₂ t c) (c + t) (c + t) ∧
      ∀ p₁ p₂, (IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0) p₁ p₂ ∨
        IsNashPair (linProfit₁ t c) (linProfit₂ t c) p₁ p₂) → p₁ = c + t ∧ p₂ = c + t := by
  have key : ∀ p₁ p₂, IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0) p₁ p₂ ↔
      p₁ = c + t ∧ p₂ = c + t := fun p₁ p₂ => by
    rw [lc_quadProfit₁_zero ht, lc_quadProfit₂_zero ht, lcg_nash_iff ht ht ht (by ring)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [lc_linProfit₁_eq, lc_linProfit₂_eq]
  have hN := (key (c + t) (c + t)).2 ⟨rfl, rfl⟩
  exact ⟨hN, hN, fun p₁ p₂ h => (key p₁ p₂).1 (h.elim id id)⟩

/-- **Equation (7.2)** (Tirole, p. 280). In that equilibrium `Π¹ = Π² = t/2`. -/
theorem eq_7_2 {t c : ℝ} (ht : 0 < t) :
    quadProfit₁ t c 0 0 (c + t) (c + t) = t / 2 ∧ quadProfit₂ t c 0 0 (c + t) (c + t) = t / 2 ∧
      linProfit₁ t c (c + t) (c + t) = t / 2 ∧ linProfit₂ t c (c + t) (c + t) = t / 2 := by
  have h : lcgProfit t t c (c + t) (c + t) = t / 2 := by
    rw [lcg_mid ht (by linarith) (by linarith)]; field_simp; ring
  rw [lc_linProfit₁_eq, lc_linProfit₂_eq, lc_quadProfit₁_zero ht, lc_quadProfit₂_zero ht]
  exact ⟨h, h, h, h⟩

/-- Bridge to MWG (Example 12.C.2, `MWG.MarketPower.lcDemand`): stores at the extremes, the
covered-market profit is MWG's linear-city profit with unit mass. -/
theorem lc_profit_eq_mwg {t c : ℝ} (ht : 0 < t) :
    quadProfit₁ t c 0 0 = MWG.MarketPower.lcProfit t 1 c ∧
      quadProfit₂ t c 0 0 = MWG.MarketPower.lcProfit t 1 c := by
  have h : lcgProfit t t c = MWG.MarketPower.lcProfit t 1 c := by
    funext p q
    unfold lcgProfit MWG.MarketPower.lcProfit MWG.MarketPower.lcDemand
    congr 1
    split_ifs with h1 h2
    · exact clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · exact clamp01_of_one_le ((one_le_div (by positivity)).2 (by linarith))
    · push Not at h1 h2
      rw [clamp01_of_mem (div_nonneg (by linarith) (by positivity))
        ((div_le_one (by positivity)).2 (by linarith))]
      ring
  rw [lc_quadProfit₁_zero ht, lc_quadProfit₂_zero ht]
  exact ⟨h, h⟩

/-- **Equation (7.1), MWG form** (Tirole, p. 280; MWG Example 12.C.2). The Nash equilibria of
Tirole's game at the extremes are exactly those of MWG's linear-city game (`IsLCNash`, unit
mass), so `MWG.MarketPower.example_12_C_2` gives (7.1) again. -/
theorem eq_7_1_mwg {t c : ℝ} (ht : 0 < t) (p₁ p₂ : ℝ) :
    IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0) p₁ p₂ ↔
      MWG.MarketPower.IsLCNash t 1 c p₁ p₂ := by
  rw [(lc_profit_eq_mwg ht).1, (lc_profit_eq_mwg ht).2]
  rfl

/-! ### Identical locations: Bertrand (p. 280) -/

/-- **Claim** (Tirole, §7.1.1.1, p. 280). At a common location `x₀` (or when `t = 0`) comparing
the generalized costs `pᵢ + t|x − x₀|` (or `pᵢ + t(x − x₀)²`) amounts to comparing prices. -/
theorem claim_7_1_d (t x₀ p₁ p₂ x : ℝ) :
    (linCost t p₁ x₀ x ≤ linCost t p₂ x₀ x ↔ p₁ ≤ p₂) ∧
      (quadCost t p₁ x₀ x ≤ quadCost t p₂ x₀ x ↔ p₁ ≤ p₂) ∧
      linCost 0 p₁ x₀ x = p₁ ∧ quadCost 0 p₁ x₀ x = p₁ := by
  unfold linCost quadCost
  refine ⟨?_, ?_, by ring, by ring⟩ <;> constructor <;> intro h <;> linarith

/-- With a common location the cheaper firm serves the whole (covered) city and the dearer one
nobody: off ties the covered-market demand is Chapter 5's `tieDemand` with market demand `1`. -/
theorem claim_7_1_d_demand {p₁ p₂ : ℝ} (g : ℝ → ℝ) (h : p₁ < p₂) :
    coveredDemand (fun x => p₁ + g x) (fun x => p₂ + g x) = tieDemand (fun _ => 1) p₁ p₂ ∧
      coveredDemand (fun x => p₂ + g x) (fun x => p₁ + g x) = tieDemand (fun _ => 1) p₂ p₁ := by
  have hs₁ : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ p₁ + g x ≤ p₂ + g x} = Set.Icc 0 1 :=
    Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, by linarith⟩⟩
  have hs₂ : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ p₂ + g x ≤ p₁ + g x} = ∅ :=
    Set.ext fun x => ⟨fun hx => absurd hx.2 (not_le.2 (by linarith)), fun hx => hx.elim⟩
  unfold coveredDemand tieDemand
  rw [hs₁, hs₂, Real.volume_real_Icc]
  simp [h, h.not_gt, h.ne']

/-- The covered-market demand `D ≡ 1` satisfies Chapter 5's demand assumptions. -/
theorem lc_const_demand : IsTiroleDemand (fun _ => (1 : ℝ)) :=
  ⟨continuous_const, fun _ => zero_le_one, fun _ _ _ => le_rfl⟩

/-- **Equation (7.3), corrected** (Tirole, p. 280). With identical locations the Bertrand
result holds (`TIO.ShortRunPriceCompetition.claim_5_1_c`): for every market demand satisfying
Chapter 5's assumptions with `D(c) > 0` (e.g. the covered market, `D ≡ 1`), the unique
equilibrium is `p₁ᶜ = p₂ᶜ = c`. The book prints `p₁ᶜ = p₂ᶜ = 0`; see `eq_7_3_printed_false`. -/
theorem eq_7_3 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    IsBertrandEqm D c c c c ∧ ∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ → p₁ = c ∧ p₂ = c :=
  ⟨(claim_5_1_c hT hDc).1, (claim_5_1_c hT hDc).2.1⟩

/-- **Equation (7.3) as printed is false** (Tirole, p. 280). If `c > 0` and `D(0) > 0`, the
prices `p₁ = p₂ = 0` are not an equilibrium: each firm loses `cD(0)/2` and would rather price
above its rival and sell nothing. In particular this holds for the covered market `D ≡ 1`
with `c = 1`. -/
theorem eq_7_3_printed_false {D : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hD0 : 0 < D 0) :
    ¬ IsBertrandEqm D c c 0 0 := by
  intro h
  have h1 := h.1 1
  rw [MWG.MarketPower.mbProfit_of_gt D (show (0 : ℝ) < 1 by norm_num),
    MWG.MarketPower.mbProfit_self] at h1
  nlinarith [mul_pos hc hD0]

/-- Instance of `eq_7_3_printed_false`: covered market, `c = 1`. -/
theorem eq_7_3_printed_false_instance : ¬ IsBertrandEqm (fun _ => (1 : ℝ)) 1 1 0 0 :=
  eq_7_3_printed_false one_pos one_pos

/-- **Equation (7.4)** (Tirole, p. 280). With identical locations `Π¹ = Π² = 0`. -/
theorem eq_7_4 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    MWG.MarketPower.mbProfit D c c c = 0 :=
  (claim_5_1_c hT hDc).2.2


end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The linear city: general locations

Tirole, *The Theory of Industrial Organization*, §7.1.1.1, pp. 280-281.

Firm 1 is at `a ≥ 0`, firm 2 at `1 − b`, `b ≥ 0`, `a + b < 1` (the model, the demands and the
generic covered-market price game are in `TIOProductDifferentiation.LinearCity`).

* `claim_7_1_g`, `eq_7_7`, `eq_7_8`, `claim_7_1_g_demands`: with quadratic costs the prices
  (7.7)-(7.8) form the unique Nash equilibrium (global best responses) of the covered-market
  price game, with interior demands `(3 ± (a − b))/6`.
* `claim_7_1_g_sbar`: they are also a Nash equilibrium of the game with finite gross surplus
  `s̄` whenever `s̄ ≥ c + 3t` (the market is then covered).
* `footnote_7_4`, `claim_7_1_e`: with linear costs a consumer on firm 2's turf compares
  `p₁` with `p₂ − t(1 − a − b)` independently of her location; firm 1's demand jumps from `1`
  to at most `1 − b` there, so demand and profit are discontinuous and the profit is not
  concave (`claim_7_1_e_nonconcave`). The nonexistence result of
  d'Aspremont, Gabszewicz and Thisse (1979) and the mixed-strategy existence of footnote 5
  (Dasgupta and Maskin 1986) are only cited (OPEN).
* `claim_7_1_f`: with quadratic costs demands are continuous and the interior profit concave.
* `exercise_7_1`: equations (7.5)-(7.8) (the Answer, on the missing p. 300, is OPEN).

Departure: "which always exists" is pinned down as `t > 0`, `a, b ≥ 0`, `a + b < 1`, for the
covered-market game, and for the finite-`s̄` game under `s̄ ≥ c + 3t`.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### Quadratic costs, general locations: the price equilibrium (pp. 280-281) -/

/-- **Claim** (Tirole, §7.1.1.1, p. 281). "The Nash equilibrium in prices, which always
exists": for quadratic costs, `t > 0`, `a, b ≥ 0` and `a + b < 1`, the covered-market price
game has exactly one Nash equilibrium (global best responses), namely (7.7)-(7.8). -/
theorem claim_7_1_g {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1)
    (p₁ p₂ : ℝ) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ ↔
      p₁ = c + t * (1 - a - b) * (1 + (a - b) / 3) ∧
        p₂ = c + t * (1 - a - b) * (1 + (b - a) / 3) := by
  have hL : 0 < 1 - a - b := by linarith
  have hT : 0 < t * (1 - a - b) := mul_pos ht hL
  rw [lc_quadProfit₁_eq ht hab, lc_quadProfit₂_eq ht hab,
    lcg_nash_iff hT (mul_pos hT (by linarith)) (mul_pos hT (by linarith)) (by ring)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Equation (7.7)** (Tirole, p. 281). `p₁ᶜ(a, b) = c + t(1 − a − b)(1 + (a − b)/3)` is firm
1's price in the (unique) Nash equilibrium, which exists. -/
theorem eq_7_7 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b)
        (c + t * (1 - a - b) * (1 + (a - b) / 3)) (c + t * (1 - a - b) * (1 + (b - a) / 3)) ∧
      ∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
        p₁ = c + t * (1 - a - b) * (1 + (a - b) / 3) :=
  ⟨(claim_7_1_g ht ha hb hab _ _).2 ⟨rfl, rfl⟩,
    fun _ _ h => ((claim_7_1_g ht ha hb hab _ _).1 h).1⟩

/-- **Equation (7.8)** (Tirole, p. 281). Firm 2's equilibrium price is
`p₂ᶜ(a, b) = c + t(1 − a − b)(1 + (b − a)/3)`. -/
theorem eq_7_8 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    ∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
      p₂ = c + t * (1 - a - b) * (1 + (b - a) / 3) :=
  fun _ _ h => ((claim_7_1_g ht ha hb hab _ _).1 h).2

/-- **Claim** (Tirole, p. 281). At the equilibrium (7.7)-(7.8) both demands are interior:
`D₁ = (3 + a − b)/6` and `D₂ = (3 + b − a)/6`, both in `(0, 1)`, so (7.5)-(7.6) apply. -/
theorem claim_7_1_g_demands {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    xq t a b (c + t * (1 - a - b) * (1 + (a - b) / 3))
        (c + t * (1 - a - b) * (1 + (b - a) / 3)) = (3 + a - b) / 6 ∧
      0 < (3 + a - b) / 6 ∧ (3 + a - b) / 6 < 1 ∧
      1 - (3 + a - b) / 6 = (3 + b - a) / 6 := by
  have hL : (1 - a - b) ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨?_, by linarith, by linarith, by ring⟩
  unfold xq; field_simp; ring

/-- Firm 1's profit with gross surplus `s̄` (consumers buy only if the generalized cost is at
most `s̄`). -/
noncomputable def sProfit₁ (sbar t c a b p₁ p₂ : ℝ) : ℝ :=
  (p₁ - c) * cityDemand sbar (quadCost t p₁ a) (quadCost t p₂ (1 - b))

/-- Firm 2's profit with gross surplus `s̄` (own price first). -/
noncomputable def sProfit₂ (sbar t c a b p₂ p₁ : ℝ) : ℝ :=
  (p₂ - c) * cityDemand sbar (quadCost t p₂ (1 - b)) (quadCost t p₁ a)

theorem cityDemand_nonneg (sbar : ℝ) (C₁ C₂ : ℝ → ℝ) : 0 ≤ cityDemand sbar C₁ C₂ :=
  measureReal_nonneg

theorem cityDemand_le_covered (sbar : ℝ) (C₁ C₂ : ℝ → ℝ) :
    cityDemand sbar C₁ C₂ ≤ coveredDemand C₁ C₂ :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1⟩)
    ((measure_mono (fun _ hx => hx.1)).trans_lt (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1))).ne

theorem cityDemand_eq_covered {sbar : ℝ} {C₁ C₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, C₁ x ≤ sbar) : cityDemand sbar C₁ C₂ = coveredDemand C₁ C₂ := by
  unfold cityDemand coveredDemand
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, h1, _⟩ => ⟨hx, h1⟩, fun ⟨hx, h1⟩ => ⟨hx, h1, h x hx⟩⟩

/-- **Claim, finite surplus** (Tirole, p. 281: "as long as `s̄` is sufficiently large that the
market is covered"). If `s̄ ≥ c + 3t`, the prices (7.7)-(7.8) are also a Nash equilibrium of
the game in which consumers buy only when their generalized cost is at most `s̄`. -/
theorem claim_7_1_g_sbar {sbar t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) (hs : c + 3 * t ≤ sbar) :
    IsNashPair (sProfit₁ sbar t c a b) (sProfit₂ sbar t c a b)
      (c + t * (1 - a - b) * (1 + (a - b) / 3)) (c + t * (1 - a - b) * (1 + (b - a) / 3)) := by
  set p₁ := c + t * (1 - a - b) * (1 + (a - b) / 3) with hp₁
  set p₂ := c + t * (1 - a - b) * (1 + (b - a) / 3) with hp₂
  obtain ⟨h1, h2⟩ := (claim_7_1_g (c := c) ht ha hb hab p₁ p₂).2 ⟨rfl, rfl⟩
  have hL0 : 0 < 1 - a - b := by linarith
  have hL1 : 1 - a - b ≤ 1 := by linarith
  -- every consumer can afford both stores at the equilibrium prices
  have hm₁ : t * (1 - a - b) * (1 + (a - b) / 3) ≤ 2 * t := by
    have : (1 - a - b) * (1 + (a - b) / 3) ≤ 2 := by nlinarith
    nlinarith
  have hm₂ : t * (1 - a - b) * (1 + (b - a) / 3) ≤ 2 * t := by
    have : (1 - a - b) * (1 + (b - a) / 3) ≤ 2 := by nlinarith
    nlinarith
  have hcov₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, quadCost t p₁ a x ≤ sbar := fun x hx => by
    have : (x - a) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    unfold quadCost; nlinarith
  have hcov₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, quadCost t p₂ (1 - b) x ≤ sbar := fun x hx => by
    have : (x - (1 - b)) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    unfold quadCost; nlinarith
  have e₁ : sProfit₁ sbar t c a b p₁ p₂ = quadProfit₁ t c a b p₁ p₂ := by
    rw [sProfit₁, quadProfit₁, cityDemand_eq_covered hcov₁]
  have e₂ : sProfit₂ sbar t c a b p₂ p₁ = quadProfit₂ t c a b p₂ p₁ := by
    rw [sProfit₂, quadProfit₂, cityDemand_eq_covered hcov₂]
  have n₁ : 0 ≤ quadProfit₁ t c a b p₁ p₂ := by
    have := h1 c; rwa [quadProfit₁, sub_self, zero_mul] at this
  have n₂ : 0 ≤ quadProfit₂ t c a b p₂ p₁ := by
    have := h2 c; rwa [quadProfit₂, sub_self, zero_mul] at this
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [e₁]
    rcases le_or_gt c x with hx | hx
    · exact (mul_le_mul_of_nonneg_left (cityDemand_le_covered _ _ _) (by linarith)).trans (h1 x)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (cityDemand_nonneg _ _ _)).trans n₁
  · rw [e₂]
    rcases le_or_gt c x with hx | hx
    · exact (mul_le_mul_of_nonneg_left (cityDemand_le_covered _ _ _) (by linarith)).trans (h2 x)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (cityDemand_nonneg _ _ _)).trans n₂

/-! ### General locations, linear costs: discontinuous demand (p. 280) -/

/-- **Footnote 4** (Tirole, p. 280). Linear costs, firm 1 at `a`, firm 2 at `1 − b > a`. A
consumer on firm 2's turf, `x ≥ 1 − b`, prefers firm 1 iff `p₁ < p₂ − t(1 − a − b)`,
independently of `x`; so every consumer on that turf makes the same choice as the consumer
located at firm 2. -/
theorem footnote_7_4 {t a b p₁ p₂ x : ℝ} (hab : a + b < 1) (hx : 1 - b ≤ x) :
    (linCost t p₁ a x < linCost t p₂ (1 - b) x ↔ p₁ < p₂ - t * (1 - a - b)) ∧
      (linCost t p₁ a x ≤ linCost t p₂ (1 - b) x ↔
        linCost t p₁ a (1 - b) ≤ linCost t p₂ (1 - b) (1 - b)) := by
  unfold linCost
  rw [abs_of_nonneg (by linarith : 0 ≤ x - a), abs_of_nonneg (by linarith : 0 ≤ x - (1 - b)),
    abs_of_nonneg (by linarith : 0 ≤ 1 - b - a), sub_self, abs_zero]
  constructor <;> constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §7.1.1.1, p. 280). Linear costs, firm 1 at `a ≥ 0`, firm 2 at `1 − b`,
`b ≥ 0`, `a + b < 1`: firm 1's demand is `1` for `p₁ < p̂ = p₂ − t(1 − a − b)` and at most
`1 − b` for `p₁ > p̂` (all of firm 2's turf switches at `p̂`). Hence when `b > 0` the demand is
discontinuous at `p̂`, and so is the profit when `p̂ ≠ c`. (The nonexistence of a pure-strategy
price equilibrium for locations near the centre, d'Aspremont, Gabszewicz and Thisse 1979, is
only cited and is OPEN here.) -/
theorem claim_7_1_e {t a b p₂ c : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    (∀ p₁, p₁ < p₂ - t * (1 - a - b) →
      coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)) = 1) ∧
    (∀ p₁, p₂ - t * (1 - a - b) < p₁ →
      coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)) ≤ 1 - b) ∧
    (0 < b → ¬ ContinuousAt (fun p₁ => coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)))
      (p₂ - t * (1 - a - b))) ∧
    (0 < b → p₂ - t * (1 - a - b) ≠ c →
      ¬ ContinuousAt (fun p₁ => (p₁ - c) * coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)))
        (p₂ - t * (1 - a - b))) := by
  set f := fun p₁ => coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b)) with hf
  set ph := p₂ - t * (1 - a - b) with hph
  have hlow : ∀ p₁, p₁ < ph → f p₁ = 1 := by
    intro p₁ hp
    have hs : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ a x ≤ linCost t p₂ (1 - b) x} =
        Set.Icc 0 1 := by
      refine Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
      have h1 := abs_sub_abs_le_abs_sub (x - a) (x - (1 - b))
      rw [show x - a - (x - (1 - b)) = 1 - a - b by ring,
        abs_of_pos (by linarith : (0 : ℝ) < 1 - a - b)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      unfold linCost
      nlinarith
    simp only [hf, coveredDemand]
    rw [hs, Real.volume_real_Icc]; norm_num
  have hhigh : ∀ p₁, ph < p₁ → f p₁ ≤ 1 - b := by
    intro p₁ hp
    have hsub : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ a x ≤ linCost t p₂ (1 - b) x} ⊆
        {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ x ≤ 1 - b} := by
      rintro x ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      by_contra hc
      push Not at hc
      have := (footnote_7_4 (t := t) (p₁ := p₁) (p₂ := p₂) hab hc.le).1
      have hlt : linCost t p₂ (1 - b) x < linCost t p₁ a x := by
        unfold linCost at hle ⊢
        rw [abs_of_nonneg (by linarith : 0 ≤ x - a),
          abs_of_nonneg (by linarith : 0 ≤ x - (1 - b))] at hle ⊢
        linarith
      linarith
    have hm := measureReal_mono (μ := volume) hsub
      ((measure_mono (fun _ hx => hx.1)).trans_lt
        (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1))).ne
    rw [lc_vol_le, clamp01_of_mem (by linarith) (by linarith)] at hm
    exact hm
  have hdisc : 0 < b → ¬ ContinuousAt f ph := by
    intro hb0 hc
    have h1 : 1 ≤ f ph := ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Iio ph) fun p hp => (hlow p hp).ge)
    have h2 : f ph ≤ 1 - b := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi ph) fun p hp => hhigh p hp)
    linarith
  refine ⟨hlow, hhigh, hdisc, fun hb0 hne hc => hdisc hb0 ?_⟩
  have hden : ContinuousAt (fun p : ℝ => p - c) ph := continuousAt_id.sub continuousAt_const
  have hq := hc.div hden (sub_ne_zero.2 hne)
  refine hq.congr ?_
  filter_upwards [hden.eventually_ne (sub_ne_zero.2 hne)] with p hp
  exact mul_div_cancel_left₀ _ hp

/-- **Claim** (Tirole, §7.1.1.1, p. 280): with linear costs and interior locations the profit
functions are "nonconcave". Under the hypotheses of `claim_7_1_e` with `b > 0` and
`p₂ − t(1 − a − b) ≠ c`, firm 1's profit is not concave in `p₁` (a concave function on `ℝ` is
continuous). -/
theorem claim_7_1_e_nonconcave {t a b p₂ c : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) (hb0 : 0 < b) (hne : p₂ - t * (1 - a - b) ≠ c) :
    ¬ ConcaveOn ℝ Set.univ
      (fun p₁ => (p₁ - c) * coveredDemand (linCost t p₁ a) (linCost t p₂ (1 - b))) := fun hcv =>
  (claim_7_1_e (c := c) ht ha hb hab).2.2.2 hb0 hne
    ((hcv.continuousOn isOpen_univ).continuousAt Filter.univ_mem)

/-! ### General locations, quadratic costs (pp. 280-281) -/

/-- **Claim** (Tirole, §7.1.1.1, p. 280). With quadratic costs the demand and profit functions
are well behaved: both covered-market demands are continuous in both prices, and on the region
of interior demands firm 1's profit `(p₁ − c)D₁`, with `D₁` given by (7.5), is concave in
`p₁` (the global optimality of the equilibrium is `claim_7_1_g`). -/
theorem claim_7_1_f {t a b c : ℝ} (ht : 0 < t) (hab : a + b < 1) (p₂ : ℝ) :
    Continuous (fun p₁ => coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b))) ∧
      Continuous (fun p₁ => coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a)) ∧
      ConcaveOn ℝ Set.univ (fun p₁ => (p₁ - c) * xq t a b p₁ p₂) := by
  have hL : 0 < 2 * t * (1 - a - b) := mul_pos (by positivity) (by linarith)
  have hxq : Continuous (fun p₁ => xq t a b p₁ p₂) := by unfold xq; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · simp only [lc_demand₁ ht hab]
    exact continuous_clamp01.comp hxq
  · simp only [lc_demand₂ ht hab]
    exact continuous_clamp01.comp (continuous_const.sub hxq)
  · refine ⟨convex_univ, fun x _ y _ μ ν hμ hν hμν => ?_⟩
    obtain rfl : ν = 1 - μ := by linarith
    simp only [smul_eq_mul]
    have key : (μ * x + (1 - μ) * y - c) * xq t a b (μ * x + (1 - μ) * y) p₂ -
        (μ * ((x - c) * xq t a b x p₂) + (1 - μ) * ((y - c) * xq t a b y p₂)) =
        μ * (1 - μ) * (x - y) ^ 2 / (2 * t * (1 - a - b)) := by
      unfold xq; field_simp; ring
    have : 0 ≤ μ * (1 - μ) * (x - y) ^ 2 / (2 * t * (1 - a - b)) := by positivity
    linarith

/-- **Exercise 7.1\*** (Tirole, p. 281): check equations (7.5) through (7.8). For quadratic
costs, `t > 0`, `a, b ≥ 0`, `a + b < 1`: whenever the indifferent consumer lies in `[0, 1]` the
demands are (7.5)-(7.6), and the prices (7.7)-(7.8) form the unique Nash equilibrium of the
covered-market price game. (The book's Answer is on p. 300, not in the source copy.) -/
theorem exercise_7_1 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    (∀ p₁ p₂, 0 ≤ xq t a b p₁ p₂ → xq t a b p₁ p₂ ≤ 1 →
      coveredDemand (quadCost t p₁ a) (quadCost t p₂ (1 - b)) =
          a + (1 - a - b) / 2 + (p₂ - p₁) / (2 * t * (1 - a - b)) ∧
        coveredDemand (quadCost t p₂ (1 - b)) (quadCost t p₁ a) =
          b + (1 - a - b) / 2 + (p₁ - p₂) / (2 * t * (1 - a - b))) ∧
      ∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ ↔
        p₁ = c + t * (1 - a - b) * (1 + (a - b) / 3) ∧
          p₂ = c + t * (1 - a - b) * (1 + (b - a) / 3) :=
  ⟨fun _ _ h0 h1 => ⟨(eq_7_5 ht hab h0 h1).2, eq_7_6 ht hab h0 h1⟩,
    claim_7_1_g ht ha hb hab⟩

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The linear city: product (location) choice

Tirole, *The Theory of Industrial Organization*, §7.1.1.2, pp. 281-282.

Two firms first choose locations simultaneously (firm 1 at `a`, firm 2 at `1 − b`), then prices
simultaneously; transport costs are quadratic. The second stage is the covered-market price
game of `TIOProductDifferentiation.LinearCityGeneral`, whose unique Nash equilibrium is
(7.7)-(7.8).

* `locPrice₁`, `locPrice₂`, `locProfit₁`, `locProfit₂`, `redProfit₁`, `eq_7_9`: the
  reduced-form profit (7.9) is the stage-2 equilibrium profit and equals
  `t(1 − a − b)(3 + a − b)²/18`.
* `claim_7_1_h_envelope`, `eq_7_10`, `eq_7_11`: the envelope theorem (`∂Π¹/∂p₁ = 0` at the
  price equilibrium), the demand effect (7.10) and the strategic effect (7.11), and
  `dΠ¹/da = (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))`; `claim_7_1_h_deriv`: this is negative
  for `a, b ≥ 0`, `a + b < 1`, also for the true stage-2 profit `locProfit₁`.
* `claim_7_1_h`: maximal differentiation `a = b = 0` is the unique equilibrium of Tirole's
  location game (firm 1 chooses `a ∈ [0, 1 − b)`, firm 2 `b ∈ [0, 1 − a)`);
  `claim_7_1_h_full`: in the location game on all of `[0, 1]²`, with leapfrogging allowed and
  the Bertrand profit `0` at a common location (`eq_7_4`), the equilibria are exactly the two
  extreme configurations.
* `claim_7_1_i`: the demand effect is positive for `a ≤ 1/2` and the strategic effect
  dominates.
* `claim_7_1_j`: with quadratic costs and consumers going to the nearer firm, the total
  transport cost is minimised exactly at locations `{1/4, 3/4}` (value `t/48`), whereas the
  market locations `0, 1` cost `t/12`; `claim_7_1_j_linear`: the same optimum `{1/4, 3/4}`
  with linear costs (value `t/8`, market `t/4`).
Exercise 7.2 (unequal costs, investment game) is in `TIOProductDifferentiation.CostInvestment`.

Departures (see `docs/corrections.md`): the location game is formalised both with Tirole's
ordered strategy space and on all of `[0, 1]²`; the social optimum is proved over all pairs of
locations in `[0, 1]`, for quadratic and for linear costs.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### The reduced-form profit (7.9) -/

/-- Firm 1's stage-2 equilibrium price (7.7). -/
noncomputable def locPrice₁ (t c a b : ℝ) : ℝ := c + t * (1 - a - b) * (1 + (a - b) / 3)

/-- Firm 2's stage-2 equilibrium price (7.8). -/
noncomputable def locPrice₂ (t c a b : ℝ) : ℝ := c + t * (1 - a - b) * (1 + (b - a) / 3)

/-- Firm 1's stage-2 equilibrium profit at locations `a`, `1 − b`. -/
noncomputable def locProfit₁ (t c a b : ℝ) : ℝ :=
  quadProfit₁ t c a b (locPrice₁ t c a b) (locPrice₂ t c a b)

/-- Firm 2's stage-2 equilibrium profit at locations `a`, `1 − b`. -/
noncomputable def locProfit₂ (t c a b : ℝ) : ℝ :=
  quadProfit₂ t c a b (locPrice₂ t c a b) (locPrice₁ t c a b)

/-- The reduced form (7.9) as printed: `[p₁ᶜ − c] D₁[a, b, p₁ᶜ, p₂ᶜ]` with `D₁` the formula
(7.5). -/
noncomputable def redProfit₁ (t c a b : ℝ) : ℝ :=
  (locPrice₁ t c a b - c) * xq t a b (locPrice₁ t c a b) (locPrice₂ t c a b)

/-- The closed form `t(1 − a − b)(3 + a − b)²/18` of the reduced-form profit. -/
noncomputable def locR (t a b : ℝ) : ℝ := t * (1 - a - b) * (3 + a - b) ^ 2 / 18

theorem loc_xq_eqm {t c a b : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    xq t a b (locPrice₁ t c a b) (locPrice₂ t c a b) = (3 + a - b) / 6 := by
  unfold xq locPrice₁ locPrice₂; field_simp; ring

theorem loc_redProfit₁_eq {t c a b : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    redProfit₁ t c a b = locR t a b := by
  rw [redProfit₁, loc_xq_eqm ht hL, locPrice₁, locR]; ring

/-- The true stage-2 profit equals the printed reduced form whenever `a + b < 1` and
`|a − b| < 3`. -/
theorem loc_locProfit₁_eq {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (h1 : -3 < a - b)
    (h2 : a - b < 3) : locProfit₁ t c a b = redProfit₁ t c a b := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  rw [locProfit₁, quadProfit₁, lc_demand₁ ht hab, redProfit₁, loc_xq_eqm ht.ne' hL,
    clamp01_of_mem (by linarith) (by linarith)]

theorem loc_locProfit₂_eq {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (h1 : -3 < a - b)
    (h2 : a - b < 3) : locProfit₂ t c a b = locR t b a := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  rw [locProfit₂, quadProfit₂, lc_demand₂ ht hab, loc_xq_eqm ht.ne' hL,
    clamp01_of_mem (by linarith) (by linarith), locPrice₂, locR]
  ring

/-- **Equation (7.9)** (Tirole, §7.1.1.2, p. 281). Quadratic costs, `t > 0`, `a, b ≥ 0`,
`a + b < 1`: the stage-2 prices `(p₁ᶜ(a, b), p₂ᶜ(a, b))` are the unique price equilibrium, and
firm 1's profit there is the reduced form
`Π¹(a, b) = [p₁ᶜ(a, b) − c] D₁[a, b, p₁ᶜ(a, b), p₂ᶜ(a, b)]` with `D₁` from (7.5), which equals
`t(1 − a − b)(3 + a − b)²/18`; symmetrically `Π²(a, b) = t(1 − a − b)(3 + b − a)²/18`. -/
theorem eq_7_9 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) (locPrice₁ t c a b)
        (locPrice₂ t c a b) ∧
      (∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
        p₁ = locPrice₁ t c a b ∧ p₂ = locPrice₂ t c a b) ∧
      locProfit₁ t c a b = (locPrice₁ t c a b - c) * (a + (1 - a - b) / 2 +
        (locPrice₂ t c a b - locPrice₁ t c a b) / (2 * t * (1 - a - b))) ∧
      locProfit₁ t c a b = locR t a b ∧ locProfit₂ t c a b = locR t b a := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨(claim_7_1_g ht ha hb hab _ _).2 ⟨rfl, rfl⟩,
    fun p₁ p₂ h => (claim_7_1_g ht ha hb hab p₁ p₂).1 h, ?_, ?_,
    loc_locProfit₂_eq ht hab (by linarith) (by linarith)⟩
  · rw [loc_locProfit₁_eq ht hab (by linarith) (by linarith)]; rfl
  · rw [loc_locProfit₁_eq ht hab (by linarith) (by linarith), loc_redProfit₁_eq ht.ne' hL]

/-! ### The envelope decomposition, (7.10) and (7.11) -/

theorem loc_hasDerivAt_xq_a {t a b p₁ p₂ : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    HasDerivAt (fun x => xq t x b p₁ p₂) (1 / 2 + (p₂ - p₁) / (2 * t * (1 - a - b) ^ 2)) a := by
  have hd : HasDerivAt (fun x => 2 * t * (1 - x - b)) (2 * t * (-1)) a :=
    (((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul (2 * t)
  have hden : 2 * t * (1 - a - b) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht) hL
  have h := ((hasDerivAt_id' a).add ((((hasDerivAt_id' a).const_sub 1).sub_const b).div_const
    2)).add ((hasDerivAt_const a (p₂ - p₁)).div hd hden)
  unfold xq
  convert h using 1
  field_simp
  ring

theorem loc_hasDerivAt_xq_p₂ {t a b p₁ p₂ : ℝ} :
    HasDerivAt (fun q => xq t a b p₁ q) (1 / (2 * t * (1 - a - b))) p₂ := by
  have h := (((hasDerivAt_id' p₂).sub_const p₁).div_const (2 * t * (1 - a - b))).const_add
    (a + (1 - a - b) / 2)
  unfold xq
  convert h using 1

theorem loc_hasDerivAt_xq_p₁ {t a b p₁ p₂ : ℝ} :
    HasDerivAt (fun p => xq t a b p p₂) (-1 / (2 * t * (1 - a - b))) p₁ := by
  have h := (((hasDerivAt_const p₁ p₂).sub (hasDerivAt_id' p₁)).div_const
    (2 * t * (1 - a - b))).const_add (a + (1 - a - b) / 2)
  unfold xq
  convert h using 1
  ring

theorem loc_hasDerivAt_price₁ (t c a b : ℝ) :
    HasDerivAt (fun x => locPrice₁ t c x b) (-2 * t * (1 + a) / 3) a := by
  have h := (((((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul t).mul
    ((((hasDerivAt_id' a).sub_const b).div_const 3).const_add 1)).const_add c
  unfold locPrice₁
  convert h using 1
  ring

theorem loc_hasDerivAt_price₂ (t c a b : ℝ) :
    HasDerivAt (fun x => locPrice₂ t c x b) (t * (-4 / 3 + 2 * a / 3)) a := by
  have h := (((((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul t).mul
    ((((hasDerivAt_const a b).sub (hasDerivAt_id' a)).div_const 3).const_add 1)).const_add c
  unfold locPrice₂
  convert h using 1
  simp only [Pi.sub_apply]
  ring

theorem loc_hasDerivAt_locR (t a b : ℝ) :
    HasDerivAt (fun x => locR t x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a := by
  have h := (((((hasDerivAt_id' a).const_sub 1).sub_const b).const_mul t).mul
    ((((hasDerivAt_id' a).const_add 3).sub_const b).pow 2)).div_const 18
  unfold locR
  convert h using 1
  simp only [Pi.pow_apply]
  push_cast
  ring

/-- The reduced form (7.9) has derivative `−t(3 + a − b)(1 + 3a + b)/18` in `a`. -/
theorem loc_hasDerivAt_redProfit₁ {t c a b : ℝ} (ht : t ≠ 0) (hL : 1 - a - b ≠ 0) :
    HasDerivAt (fun x => redProfit₁ t c x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a := by
  have hev : ∀ᶠ x in nhds a, 1 - x - b ≠ 0 :=
    ((continuous_const.sub continuous_id).sub continuous_const).continuousAt.eventually_ne hL
  exact (loc_hasDerivAt_locR t a b).congr_of_eventuallyEq
    (hev.mono fun x hx => loc_redProfit₁_eq ht hx)

/-- **Equation (7.10)** (Tirole, §7.1.1.2, p. 281). The demand effect: for given prices,
`∂D₁/∂a = 1/2 + (p₂ − p₁)/2t(1 − a − b)²` (from (7.5)); at the prices (7.7)-(7.8) this is
`(3 − 5a − b)/6(1 − a − b)`. -/
theorem eq_7_10 {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    (∀ p₁ p₂, HasDerivAt (fun x => xq t x b p₁ p₂)
      (1 / 2 + (p₂ - p₁) / (2 * t * (1 - a - b) ^ 2)) a) ∧
      1 / 2 + (locPrice₂ t c a b - locPrice₁ t c a b) / (2 * t * (1 - a - b) ^ 2) =
        (3 - 5 * a - b) / (6 * (1 - a - b)) := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨fun _ _ => loc_hasDerivAt_xq_a ht.ne' hL, ?_⟩
  unfold locPrice₁ locPrice₂
  field_simp
  ring

/-- **Equation (7.11)** (Tirole, §7.1.1.2, p. 281). The strategic effect:
`∂D₁/∂p₂ = 1/2t(1 − a − b)` (from (7.5)), `dp₂ᶜ/da = t(−4/3 + 2a/3)` (from (7.8)), and their
product is `(−2 + a)/3(1 − a − b)`. -/
theorem eq_7_11 {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    HasDerivAt (fun q => xq t a b (locPrice₁ t c a b) q) (1 / (2 * t * (1 - a - b)))
        (locPrice₂ t c a b) ∧
      HasDerivAt (fun x => locPrice₂ t c x b) (t * (-4 / 3 + 2 * a / 3)) a ∧
      1 / (2 * t * (1 - a - b)) * (t * (-4 / 3 + 2 * a / 3)) = (-2 + a) / (3 * (1 - a - b)) := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨loc_hasDerivAt_xq_p₂, loc_hasDerivAt_price₂ t c a b, ?_⟩
  field_simp
  ring

/-- **Claim, envelope decomposition** (Tirole, §7.1.1.2, p. 281). At the price equilibrium
`∂Π¹/∂p₁ = 0`, so the total derivative of the reduced form (7.9),
`dΠ¹/da = (∂Π¹/∂p₁)(dp₁ᶜ/da) + (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))`, reduces to the demand
effect plus the strategic effect: `dΠ¹/da = (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))`. -/
theorem claim_7_1_h_envelope {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) :
    HasDerivAt (fun p => (p - c) * xq t a b p (locPrice₂ t c a b)) 0 (locPrice₁ t c a b) ∧
      HasDerivAt (fun x => locPrice₁ t c x b) (-2 * t * (1 + a) / 3) a ∧
      HasDerivAt (fun x => redProfit₁ t c x b)
        (0 * (-2 * t * (1 + a) / 3) + (locPrice₁ t c a b - c) *
          ((1 / 2 + (locPrice₂ t c a b - locPrice₁ t c a b) / (2 * t * (1 - a - b) ^ 2)) +
            1 / (2 * t * (1 - a - b)) * (t * (-4 / 3 + 2 * a / 3)))) a := by
  have hL : 1 - a - b ≠ 0 := (show 0 < 1 - a - b by linarith).ne'
  refine ⟨?_, loc_hasDerivAt_price₁ t c a b, ?_⟩
  · have h := ((hasDerivAt_id' (locPrice₁ t c a b)).sub_const c).mul
      (loc_hasDerivAt_xq_p₁ (t := t) (a := a) (b := b) (p₂ := locPrice₂ t c a b))
    convert h using 1
    unfold xq locPrice₁ locPrice₂
    field_simp
    ring
  · convert loc_hasDerivAt_redProfit₁ (c := c) ht.ne' hL using 1
    unfold locPrice₁ locPrice₂
    field_simp
    ring

/-- **Claim** (Tirole, §7.1.1.2, p. 281): "`dΠ¹/da < 0`". For `t > 0`, `a, b ≥ 0`, `a + b < 1`:
the mark-up `p₁ᶜ − c` is positive, (7.10) + (7.11) `= −(1 + 3a + b)/6(1 − a − b) < 0`, and the
derivative of the reduced form, `−t(3 + a − b)(1 + 3a + b)/18`, is negative; the same holds for
the true stage-2 equilibrium profit `locProfit₁`. Firm 1 wants to move leftward. -/
theorem claim_7_1_h_deriv {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    0 < locPrice₁ t c a b - c ∧
      (3 - 5 * a - b) / (6 * (1 - a - b)) + (-2 + a) / (3 * (1 - a - b)) =
        -(1 + 3 * a + b) / (6 * (1 - a - b)) ∧
      -(1 + 3 * a + b) / (6 * (1 - a - b)) < 0 ∧
      HasDerivAt (fun x => redProfit₁ t c x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      HasDerivAt (fun x => locProfit₁ t c x b) (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      -(t * (3 + a - b) * (1 + 3 * a + b)) / 18 < 0 := by
  have hL0 : 0 < 1 - a - b := by linarith
  have hL : 1 - a - b ≠ 0 := hL0.ne'
  have hR := loc_hasDerivAt_redProfit₁ (c := c) ht.ne' hL
  refine ⟨?_, ?_, ?_, hR, ?_, ?_⟩
  · unfold locPrice₁
    have : 0 < 1 + (a - b) / 3 := by linarith
    have := mul_pos (mul_pos ht hL0) this
    linarith
  · field_simp; ring
  · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · have hev : ∀ᶠ x in nhds a, x + b < 1 ∧ -3 < x - b ∧ x - b < 3 := by
      filter_upwards [eventually_lt_nhds (show a < 1 - b by linarith),
        eventually_gt_nhds (show b - 3 < a by linarith),
        eventually_lt_nhds (show a < b + 3 by linarith)] with x h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith⟩
    exact hR.congr_of_eventuallyEq (hev.mono fun x hx => loc_locProfit₁_eq ht hx.1 hx.2.1 hx.2.2)
  · have : 0 < t * (3 + a - b) * (1 + 3 * a + b) :=
      mul_pos (mul_pos ht (by linarith)) (by linarith)
    linarith

/-! ### The location game: maximal differentiation (p. 281) -/

theorem loc_locR_pos {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a + b < 1) :
    0 < locR t a b := by
  unfold locR
  have : 0 < 3 + a - b := by linarith
  have := mul_pos (mul_pos ht (show 0 < 1 - a - b by linarith)) (pow_pos this 2)
  positivity

/-- The reduced-form profit is strictly decreasing in own location `a` on `[0, 1 − b)`. -/
theorem loc_locR_anti {t a a' b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (haa : a < a') (hb : 0 ≤ b)
    (hab : a' + b < 1) : locR t a' b < locR t a b := by
  set y₁ := 3 + a - b with hy₁
  set y₂ := 3 + a' - b with hy₂
  set Q := y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2 - (4 - 2 * b) * (y₁ + y₂) with hQ
  have key : locR t a b - locR t a' b = t * (a' - a) * Q / 18 := by
    unfold locR; rw [hQ, hy₁, hy₂]; ring
  have h1 : 0 ≤ y₁ * (a + b) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ y₂ * (a' + b) := mul_nonneg (by linarith) (by linarith)
  have h3 : 1 < (y₁ - 1) * (y₂ - 1) := by
    have e1 : 1 < y₁ - 1 := by linarith
    have e2 : 1 < y₂ - 1 := by linarith
    nlinarith
  have hQpos : 0 < Q := by
    have : Q = y₁ * (a + b) + y₂ * (a' + b) + ((y₁ - 1) * (y₂ - 1) - 1) := by
      rw [hQ, hy₁, hy₂]; ring
    rw [this]; linarith
  have : 0 < t * (a' - a) * Q / 18 := by
    have := mul_pos (mul_pos ht (sub_pos.2 haa)) hQpos
    positivity
  linarith

theorem loc_locR_le {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    locR t a b ≤ locR t 0 b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
  · exact (loc_locR_anti ht le_rfl h hb hab).le

theorem loc_profit₁_R {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    locProfit₁ t c a b = locR t a b := (eq_7_9 ht ha hb hab).2.2.2.1

theorem loc_profit₂_R {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    locProfit₂ t c a b = locR t b a := (eq_7_9 ht ha hb hab).2.2.2.2

/-- Tirole's location game (p. 281, "suppose ... that in equilibrium `0 ≤ a ≤ 1 − b ≤ 1`"):
firm 1 chooses `a ∈ [0, 1 − b)` given `b`, firm 2 chooses `b ∈ [0, 1 − a)` given `a`, each
maximising its stage-2 equilibrium profit. -/
def IsLocationEqm (t c a b : ℝ) : Prop :=
  (∀ a', 0 ≤ a' → a' + b < 1 → locProfit₁ t c a' b ≤ locProfit₁ t c a b) ∧
    ∀ b', 0 ≤ b' → a + b' < 1 → locProfit₂ t c a b' ≤ locProfit₂ t c a b

/-- **Claim** (Tirole, §7.1.1.2, p. 281; d'Aspremont, Gabszewicz and Thisse 1979). With
quadratic transport costs the equilibrium of the location game exhibits maximal
differentiation: among location pairs `a, b ≥ 0`, `a + b < 1`, the pair `(a, b)` is an
equilibrium of Tirole's location game (`IsLocationEqm`) iff `a = b = 0`. -/
theorem claim_7_1_h {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1) :
    IsLocationEqm t c a b ↔ a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
      have := h1 0 le_rfl (by linarith)
      rw [loc_profit₁_R ht le_rfl hb (by linarith), loc_profit₁_R ht ha hb hab] at this
      linarith [loc_locR_anti ht le_rfl hpos hb hab]
    · by_contra hne
      have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      have := h2 0 le_rfl (by linarith)
      rw [loc_profit₂_R ht ha le_rfl (by linarith), loc_profit₂_R ht ha hb hab] at this
      linarith [loc_locR_anti ht le_rfl hpos ha (by linarith)]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun a' ha' h => ?_, fun b' hb' h => ?_⟩
    · rw [loc_profit₁_R ht ha' le_rfl h, loc_profit₁_R ht le_rfl le_rfl (by norm_num)]
      exact loc_locR_le ht ha' le_rfl h
    · rw [loc_profit₂_R ht le_rfl hb' h, loc_profit₂_R ht le_rfl le_rfl (by norm_num)]
      exact loc_locR_le ht hb' le_rfl (by linarith)

/-- The location game on all of `[0, 1]²` (firm 1 at `x`, rival at `y`): the stage-2
equilibrium profit, with the roles of the left and right firm assigned by the order of the
locations (leapfrogging allowed), and the Bertrand profit `0` at a common location
(`eq_7_3`, `eq_7_4`; see `loc_fullPayoff_self`). Both firms have this payoff (own location
first). -/
noncomputable def fullLocPayoff (t c x y : ℝ) : ℝ :=
  if x < y then locProfit₁ t c x (1 - y) else if y < x then locProfit₂ t c y (1 - x) else 0

theorem loc_full_lt {t c x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    fullLocPayoff t c x y = locR t x (1 - y) := by
  simp only [fullLocPayoff, h, ↓reduceIte]
  exact loc_profit₁_R ht hx (by linarith) (by linarith)

theorem loc_full_gt {t c x y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hx : x ≤ 1) (h : y < x) :
    fullLocPayoff t c x y = locR t (1 - x) y := by
  simp only [fullLocPayoff, not_lt.2 h.le, h, ↓reduceIte]
  exact loc_profit₂_R ht hy (by linarith) (by linarith)

/-- At a common location the payoff is the Bertrand equilibrium profit of the covered market
(`D ≡ 1`), which is `0` (`eq_7_4`). -/
theorem loc_fullPayoff_self (t c x : ℝ) :
    fullLocPayoff t c x x = 0 ∧
      fullLocPayoff t c x x = MWG.MarketPower.mbProfit (fun _ => (1 : ℝ)) c c c := by
  have h : fullLocPayoff t c x x = 0 := by simp [fullLocPayoff]
  exact ⟨h, by rw [h, eq_7_4 lc_const_demand one_pos]⟩

theorem loc_full_le_one {t c u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    fullLocPayoff t c u 1 ≤ locR t 0 0 := by
  rcases hu1.lt_or_eq with h | h
  · rw [loc_full_lt ht hu0 le_rfl h, sub_self]
    exact loc_locR_le ht hu0 le_rfl (by linarith)
  · rw [h, (loc_fullPayoff_self t c 1).1]
    exact (loc_locR_pos ht le_rfl (by norm_num)).le

theorem loc_full_le_zero {t c u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    fullLocPayoff t c u 0 ≤ locR t 0 0 := by
  rcases hu0.lt_or_eq with h | h
  · rw [loc_full_gt ht le_rfl hu1 h]
    exact loc_locR_le ht (by linarith) le_rfl (by linarith)
  · rw [← h, (loc_fullPayoff_self t c 0).1]
    exact (loc_locR_pos ht le_rfl (by norm_num)).le

/-- **Claim, full location game** (Tirole, §7.1.1.2, p. 281). In the location game in which
each firm may choose any location in `[0, 1]` (including the rival's location and locations
beyond it), the Nash equilibria are exactly the two configurations with the firms at the two
extremes of the city: maximal differentiation. -/
theorem claim_7_1_h_full {t c : ℝ} (ht : 0 < t) (x y : Set.Icc (0 : ℝ) 1) :
    IsNashPair (fun u v : Set.Icc (0 : ℝ) 1 => fullLocPayoff t c u v)
        (fun u v : Set.Icc (0 : ℝ) 1 => fullLocPayoff t c u v) x y ↔
      ((x : ℝ) = 0 ∧ (y : ℝ) = 1) ∨ ((x : ℝ) = 1 ∧ (y : ℝ) = 0) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [IsNashPair, Subtype.forall, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x y with hlt | heq | hgt
    · left
      refine ⟨?_, ?_⟩
      · by_contra hne
        have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
        have := h1 0 ⟨le_rfl, zero_le_one⟩
        rw [loc_full_lt ht le_rfl hy1 (by linarith), loc_full_lt ht hx0 hy1 hlt] at this
        linarith [loc_locR_anti ht le_rfl hpos (by linarith : 0 ≤ 1 - y) (by linarith)]
      · by_contra hne
        have hlt1 : y < 1 := lt_of_le_of_ne hy1 hne
        have := h2 1 ⟨zero_le_one, le_rfl⟩
        rw [loc_full_gt ht hx0 le_rfl (by linarith), loc_full_gt ht hx0 hy1 hlt, sub_self]
          at this
        linarith [loc_locR_anti ht le_rfl (by linarith : 0 < 1 - y) hx0 (by linarith)]
    · subst heq
      rcases hx0.lt_or_eq with hpos | hzero
      · have := h1 0 ⟨le_rfl, zero_le_one⟩
        rw [loc_full_lt ht le_rfl hx1 hpos, (loc_fullPayoff_self t c x).1] at this
        linarith [loc_locR_pos ht le_rfl (by linarith : 0 + (1 - x) < 1)]
      · have := h1 1 ⟨zero_le_one, le_rfl⟩
        rw [← hzero, loc_full_gt ht le_rfl le_rfl one_pos, (loc_fullPayoff_self t c 0).1,
          sub_self] at this
        linarith [loc_locR_pos ht le_rfl (by norm_num : (0 : ℝ) + 0 < 1)]
    · right
      refine ⟨?_, ?_⟩
      · by_contra hne
        have hlt1 : x < 1 := lt_of_le_of_ne hx1 hne
        have := h1 1 ⟨zero_le_one, le_rfl⟩
        rw [loc_full_gt ht hy0 le_rfl (by linarith), loc_full_gt ht hy0 hx1 hgt, sub_self]
          at this
        linarith [loc_locR_anti ht le_rfl (by linarith : 0 < 1 - x) hy0 (by linarith)]
      · by_contra hne
        have hpos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hne)
        have := h2 0 ⟨le_rfl, zero_le_one⟩
        rw [loc_full_lt ht le_rfl hx1 (by linarith), loc_full_lt ht hy0 hx1 hgt] at this
        linarith [loc_locR_anti ht le_rfl hpos (by linarith : 0 ≤ 1 - x) (by linarith)]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hv : fullLocPayoff t c 0 1 = locR t 0 0 := by
        rw [loc_full_lt ht le_rfl le_rfl one_pos, sub_self]
      have hw : fullLocPayoff t c 1 0 = locR t 0 0 := by
        rw [loc_full_gt ht le_rfl le_rfl one_pos, sub_self]
      exact ⟨fun u hu => hv ▸ loc_full_le_one ht hu.1 hu.2,
        fun v hv' => hw ▸ loc_full_le_zero ht hv'.1 hv'.2⟩
    · have hv : fullLocPayoff t c 0 1 = locR t 0 0 := by
        rw [loc_full_lt ht le_rfl le_rfl one_pos, sub_self]
      have hw : fullLocPayoff t c 1 0 = locR t 0 0 := by
        rw [loc_full_gt ht le_rfl le_rfl one_pos, sub_self]
      exact ⟨fun u hu => hw ▸ loc_full_le_zero ht hu.1 hu.2,
        fun v hv' => hv ▸ loc_full_le_one ht hv'.1 hv'.2⟩

/-- **Claim** (Tirole, §7.1.1.2, pp. 281-282). For given prices, the demand effect (7.10) is
positive when `a ≤ 1/2` (using `1 − b > a`): firm 1 would like to move toward the centre.
The strategic effect (7.11) is negative, and dominates: for `a, b ≥ 0` the sum is negative,
i.e. `(7.10) < −(7.11)`. -/
theorem claim_7_1_i {a b : ℝ} (hab : a + b < 1) :
    (a ≤ 1 / 2 → 0 < (3 - 5 * a - b) / (6 * (1 - a - b))) ∧
      (0 ≤ b → (-2 + a) / (3 * (1 - a - b)) < 0) ∧
      (0 ≤ a → 0 ≤ b →
        (3 - 5 * a - b) / (6 * (1 - a - b)) < -((-2 + a) / (3 * (1 - a - b)))) := by
  have hL : 0 < 1 - a - b := by linarith
  refine ⟨fun h => div_pos (by linarith) (by linarith),
    fun hb => div_neg_of_neg_of_pos (by linarith) (by linarith), fun ha hb => ?_⟩
  rw [← neg_div, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### The social optimum (p. 282) -/

/-- Total (= average, the city has mass `1`) transport cost when firms are at `y₁` and `y₂`
and every consumer travels to the nearer firm, quadratic costs. -/
noncomputable def transportCost (t y₁ y₂ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2)

theorem loc_integral_sq (t y m n : ℝ) :
    ∫ x in m..n, t * (x - y) ^ 2 = t * ((n - y) ^ 3 - (m - y) ^ 3) / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => t * (x - y) ^ 3 / 3)
    (fun x _ => by
      have h := ((((hasDerivAt_id' x).sub_const y).pow 3).const_mul t).div_const 3
      convert h using 1
      push_cast
      ring)
    ((by fun_prop : Continuous fun x => t * (x - y) ^ 2).intervalIntegrable _ _)]
  ring

theorem loc_transportCost_symm (t y₁ y₂ : ℝ) : transportCost t y₁ y₂ = transportCost t y₂ y₁ := by
  unfold transportCost
  congr 1
  funext x
  exact min_comm _ _

/-- For ordered locations `0 ≤ y₁ ≤ y₂ ≤ 1` the consumers left of the midpoint go to firm 1, and
the total transport cost is `t(u³ + 2d³ + w³)/3` with `u = y₁`, `d = (y₂ − y₁)/2`,
`w = 1 − y₂`. -/
theorem loc_transportCost_ordered {t y₁ y₂ : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂)
    (h1 : y₂ ≤ 1) :
    transportCost t y₁ y₂ = t * (y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3) / 3 := by
  set m := (y₁ + y₂) / 2 with hm
  have hc : Continuous fun x : ℝ => min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ => t * (x - y₁) ^ 2).min (by fun_prop)
  have hL : ∫ x in (0 : ℝ)..m, min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2) =
      ∫ x in (0 : ℝ)..m, t * (x - y₁) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₁) ^ 2 ≤ (x - y₂) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ y₁ + y₂ - 2 * x by linarith [hx.2])]
    exact min_eq_left (mul_le_mul_of_nonneg_left this ht)
  have hR : ∫ x in m..1, min (t * (x - y₁) ^ 2) (t * (x - y₂) ^ 2) =
      ∫ x in m..1, t * (x - y₂) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₂) ^ 2 ≤ (x - y₁) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ 2 * x - y₁ - y₂ by linarith [hx.1])]
    exact min_eq_right (mul_le_mul_of_nonneg_left this ht)
  unfold transportCost
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hL, hR, loc_integral_sq, loc_integral_sq, hm]
  ring

/-- The cost bound in the ordered case, with the equality case. -/
theorem loc_cost_bound {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂) (h1 : y₂ ≤ 1) :
    1 / 16 ≤ y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3 ∧
      (y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3 = 1 / 16 → y₁ = 1 / 4 ∧ y₂ = 3 / 4) := by
  have e : y₁ ^ 3 + 2 * ((y₂ - y₁) / 2) ^ 3 + (1 - y₂) ^ 3 - 1 / 16 =
      (y₁ - 1 / 4) ^ 2 * (y₁ + 1 / 2) + 2 * ((y₂ - y₁) / 2 - 1 / 4) ^ 2 * ((y₂ - y₁) / 2 + 1 / 2)
        + (3 / 4 - y₂) ^ 2 * (3 / 2 - y₂) := by ring
  have t1 : 0 ≤ (y₁ - 1 / 4) ^ 2 * (y₁ + 1 / 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have t2 : 0 ≤ 2 * ((y₂ - y₁) / 2 - 1 / 4) ^ 2 * ((y₂ - y₁) / 2 + 1 / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by linarith)
  have t3 : 0 ≤ (3 / 4 - y₂) ^ 2 * (3 / 2 - y₂) := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨by linarith, fun heq => ?_⟩
  have z1 : (y₁ - 1 / 4) ^ 2 * (y₁ + 1 / 2) = 0 := by linarith
  have z3 : (3 / 4 - y₂) ^ 2 * (3 / 2 - y₂) = 0 := by linarith
  rcases mul_eq_zero.1 z1 with h | h
  · rcases mul_eq_zero.1 z3 with h' | h'
    · exact ⟨by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h],
        by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h']⟩
    · linarith
  · linarith

/-- **Claim** (Tirole, §7.1.1.2, p. 282): the social optimum. With quadratic transport costs
and every consumer buying from the nearer firm, over all pairs of locations in `[0, 1]` the
total transport cost is at least `t/48`, with equality exactly when the firms are at `1/4`
and `3/4` (the middle of each half of the market). The market outcome (locations `0` and `1`,
`claim_7_1_h`) costs `t/12 > t/48` and is more differentiated: too much differentiation. -/
theorem claim_7_1_j {t : ℝ} (ht : 0 < t) :
    (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
      t / 48 ≤ transportCost t y₁ y₂) ∧
      transportCost t (1 / 4) (3 / 4) = t / 48 ∧
      (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
        transportCost t y₁ y₂ = t / 48 →
          (y₁ = 1 / 4 ∧ y₂ = 3 / 4) ∨ (y₁ = 3 / 4 ∧ y₂ = 1 / 4)) ∧
      transportCost t 0 1 = t / 12 ∧ t / 48 < t / 12 ∧ (3 / 4 : ℝ) - 1 / 4 < 1 - 0 := by
  -- ordered case
  have ord : ∀ y₁ y₂, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → t / 48 ≤ transportCost t y₁ y₂ ∧
      (transportCost t y₁ y₂ = t / 48 → y₁ = 1 / 4 ∧ y₂ = 3 / 4) := by
    intro y₁ y₂ h0 h12 h1
    obtain ⟨hb, heq⟩ := loc_cost_bound h0 h12 h1
    rw [loc_transportCost_ordered ht.le h0 h12 h1]
    refine ⟨by nlinarith, fun h => heq ?_⟩
    field_simp at h
    nlinarith
  refine ⟨fun y₁ y₂ h₁ h₂ => ?_, ?_, fun y₁ y₂ h₁ h₂ h => ?_, ?_, by linarith, by norm_num⟩
  · rcases le_total y₁ y₂ with h | h
    · exact (ord y₁ y₂ h₁.1 h h₂.2).1
    · rw [loc_transportCost_symm]; exact (ord y₂ y₁ h₂.1 h h₁.2).1
  · rw [loc_transportCost_ordered ht.le (by norm_num) (by norm_num) (by norm_num)]; ring
  · rcases le_total y₁ y₂ with h' | h'
    · exact Or.inl ((ord y₁ y₂ h₁.1 h' h₂.2).2 h)
    · rw [loc_transportCost_symm] at h
      obtain ⟨e1, e2⟩ := (ord y₂ y₁ h₂.1 h' h₁.2).2 h
      exact Or.inr ⟨e2, e1⟩
  · rw [loc_transportCost_ordered ht.le le_rfl zero_le_one le_rfl]; ring

/-! ### The social optimum with linear transport costs -/

/-- Total transport cost with linear costs `t|x − y|`, every consumer going to the nearer
firm. -/
noncomputable def linTransportCost (t y₁ y₂ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, min (t * |x - y₁|) (t * |x - y₂|)

theorem loc_integral_abs {t y m n : ℝ} (hm : m ≤ y) (hn : y ≤ n) :
    ∫ x in m..n, t * |x - y| = t * ((y - m) ^ 2 + (n - y) ^ 2) / 2 := by
  have hc : Continuous fun x : ℝ => t * |x - y| := by fun_prop
  have h1 : ∫ x in m..y, t * |x - y| = ∫ x in m..y, t * (y - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hm] at hx
    simp only [abs_of_nonpos (by linarith [hx.2] : x - y ≤ 0), neg_sub]
  have h2 : ∫ x in y..n, t * |x - y| = ∫ x in y..n, t * (x - y) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hn] at hx
    simp only [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - y)]
  have i1 : ∫ x in m..y, t * (y - x) = t * (y - m) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(t * (y - x) ^ 2 / 2))
      (fun x _ => by
        have h := ((((hasDerivAt_const x y).sub (hasDerivAt_id' x)).pow 2).const_mul t).div_const
          2 |>.neg
        convert h using 1
        simp only [Pi.sub_apply]
        push_cast
        ring)
      ((by fun_prop : Continuous fun x => t * (y - x)).intervalIntegrable _ _)]
    ring
  have i2 : ∫ x in y..n, t * (x - y) = t * (n - y) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => t * (x - y) ^ 2 / 2)
      (fun x _ => by
        have h := ((((hasDerivAt_id' x).sub_const y).pow 2).const_mul t).div_const 2
        convert h using 1
        push_cast
        ring)
      ((by fun_prop : Continuous fun x => t * (x - y)).intervalIntegrable _ _)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h1, h2, i1, i2]
  ring

theorem loc_linTransportCost_symm (t y₁ y₂ : ℝ) :
    linTransportCost t y₁ y₂ = linTransportCost t y₂ y₁ := by
  unfold linTransportCost
  congr 1
  funext x
  exact min_comm _ _

/-- For ordered locations `0 ≤ y₁ ≤ y₂ ≤ 1` the linear total transport cost is
`t(u² + 2d² + w²)/2` with `u = y₁`, `d = (y₂ − y₁)/2`, `w = 1 − y₂`. -/
theorem loc_linTransportCost_ordered {t y₁ y₂ : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂)
    (h1 : y₂ ≤ 1) :
    linTransportCost t y₁ y₂ = t * (y₁ ^ 2 + 2 * ((y₂ - y₁) / 2) ^ 2 + (1 - y₂) ^ 2) / 2 := by
  set m := (y₁ + y₂) / 2 with hm
  have hc : Continuous fun x : ℝ => min (t * |x - y₁|) (t * |x - y₂|) :=
    (by fun_prop : Continuous fun x : ℝ => t * |x - y₁|).min (by fun_prop)
  have hL : ∫ x in (0 : ℝ)..m, min (t * |x - y₁|) (t * |x - y₂|) =
      ∫ x in (0 : ℝ)..m, t * |x - y₁| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₁) ^ 2 ≤ (x - y₂) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ y₁ + y₂ - 2 * x by linarith [hx.2])]
    exact min_eq_left (mul_le_mul_of_nonneg_left (sq_le_sq.1 this) ht)
  have hR : ∫ x in m..1, min (t * |x - y₁|) (t * |x - y₂|) = ∫ x in m..1, t * |x - y₂| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (x - y₂) ^ 2 ≤ (x - y₁) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (show 0 ≤ 2 * x - y₁ - y₂ by linarith [hx.1])]
    exact min_eq_right (mul_le_mul_of_nonneg_left (sq_le_sq.1 this) ht)
  unfold linTransportCost
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hL, hR, loc_integral_abs h0 (by linarith),
    loc_integral_abs (by linarith) h1, hm]
  ring

/-- **Claim, linear costs** (Tirole, §7.1.1.2, p. 282: "the location that minimizes the
average transportation cost on a market segment is the middle of this market segment"). With
linear transport costs and every consumer going to the nearer firm, over all pairs of
locations in `[0, 1]` the total transport cost is at least `t/8`, with equality exactly at
`{1/4, 3/4}`; the market locations `0, 1` cost `t/4`. -/
theorem claim_7_1_j_linear {t : ℝ} (ht : 0 < t) :
    (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
      t / 8 ≤ linTransportCost t y₁ y₂) ∧
      linTransportCost t (1 / 4) (3 / 4) = t / 8 ∧
      (∀ y₁ y₂, y₁ ∈ Set.Icc (0 : ℝ) 1 → y₂ ∈ Set.Icc (0 : ℝ) 1 →
        linTransportCost t y₁ y₂ = t / 8 →
          (y₁ = 1 / 4 ∧ y₂ = 3 / 4) ∨ (y₁ = 3 / 4 ∧ y₂ = 1 / 4)) ∧
      linTransportCost t 0 1 = t / 4 ∧ t / 8 < t / 4 := by
  have ord : ∀ y₁ y₂, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 → t / 8 ≤ linTransportCost t y₁ y₂ ∧
      (linTransportCost t y₁ y₂ = t / 8 → y₁ = 1 / 4 ∧ y₂ = 3 / 4) := by
    intro y₁ y₂ h0 h12 h1
    have e : y₁ ^ 2 + 2 * ((y₂ - y₁) / 2) ^ 2 + (1 - y₂) ^ 2 - 1 / 4 =
        (y₁ - 1 / 4) ^ 2 + 2 * ((y₂ - y₁) / 2 - 1 / 4) ^ 2 + (3 / 4 - y₂) ^ 2 := by ring
    have s1 := sq_nonneg (y₁ - 1 / 4)
    have s2 := sq_nonneg ((y₂ - y₁) / 2 - 1 / 4)
    have s3 := sq_nonneg (3 / 4 - y₂)
    rw [loc_linTransportCost_ordered ht.le h0 h12 h1]
    refine ⟨by nlinarith, fun h => ?_⟩
    have hz : y₁ ^ 2 + 2 * ((y₂ - y₁) / 2) ^ 2 + (1 - y₂) ^ 2 = 1 / 4 := by
      field_simp at h; nlinarith
    have z1 : (y₁ - 1 / 4) ^ 2 = 0 := by linarith
    have z3 : (3 / 4 - y₂) ^ 2 = 0 := by linarith
    exact ⟨by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 z1],
      by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 z3]⟩
  refine ⟨fun y₁ y₂ h₁ h₂ => ?_, ?_, fun y₁ y₂ h₁ h₂ h => ?_, ?_, by linarith⟩
  · rcases le_total y₁ y₂ with h | h
    · exact (ord y₁ y₂ h₁.1 h h₂.2).1
    · rw [loc_linTransportCost_symm]; exact (ord y₂ y₁ h₂.1 h h₁.2).1
  · rw [loc_linTransportCost_ordered ht.le (by norm_num) (by norm_num) (by norm_num)]; ring
  · rcases le_total y₁ y₂ with h' | h'
    · exact Or.inl ((ord y₁ y₂ h₁.1 h' h₂.2).2 h)
    · rw [loc_linTransportCost_symm] at h
      obtain ⟨e1, e2⟩ := (ord y₂ y₁ h₂.1 h' h₁.2).2 h
      exact Or.inr ⟨e2, e1⟩
  · rw [loc_linTransportCost_ordered ht.le le_rfl zero_le_one le_rfl]; ring

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The linear city: unequal costs and cost-reducing investment (Exercise 7.2)

Tirole, *The Theory of Industrial Organization*, §7.1.1.2, Exercise 7.2**, p. 282, and its
Answer, p. 301.

Linear transport costs, firms at the two extremes of the city, constant marginal costs `c₁`,
`c₂` with `|c₁ − c₂| < 3t` (the costs "do not differ too much"). The price game is the
covered-market game of `TIOProductDifferentiation.LinearCity` (`linProfit₁`, `linProfit₂`),
with firm `i`'s own cost `cᵢ`.

* `ci_lcg_br_char`: the full best-response correspondence of the generic covered-market game.
* `exercise_7_2_i_reaction`: demands `Dᵢ = (pⱼ − pᵢ + t)/2t` and the reaction functions
  `Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2` (global best responses).
* `exercise_7_2_i`: the unique Nash equilibrium `pᵢ = t + (2cᵢ + cⱼ)/3`, positive market
  shares, and the reduced-form profits `Πⁱ = (t + (cⱼ − cᵢ)/3)²/2t`.
* `exercise_7_2_ii`: `∂²Πⁱ/∂cᵢ∂cⱼ = −1/9t < 0`.
* `exercise_7_2_iii`: in the first-stage investment game the derivative of firm `i`'s
  objective splits, by the envelope theorem, into the direct effect `−Dᵢ < 0` and the
  strategic effect `(pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t > 0`, `∂pⱼ/∂cᵢ = 1/3`.

The Answer on p. 301 agrees with all of these; its part (ii) is only the hint "This is
straightforward".
-/

namespace TIO.ProductDifferentiation

open TIO.ShortRunPriceCompetition

/-! ### Exercise 7.2: unequal marginal costs (p. 282; Answer p. 301) -/

/-- Exercise 7.2: firm `i`'s Nash price `pᵢ(cᵢ, cⱼ) = t + (2cᵢ + cⱼ)/3`. -/
noncomputable def ex72Price (t cᵢ cⱼ : ℝ) : ℝ := t + (2 * cᵢ + cⱼ) / 3

/-- Exercise 7.2: firm `i`'s reduced-form profit `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/2t`. -/
noncomputable def ex72Profit (t cᵢ cⱼ : ℝ) : ℝ := (t + (cⱼ - cᵢ) / 3) ^ 2 / (2 * t)

/-- Exercise 7.2: firm `i`'s reaction function `Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2`. -/
noncomputable def ex72Reaction (t cᵢ pⱼ : ℝ) : ℝ := (pⱼ + t + cᵢ) / 2

/-- Best responses in the generic covered-market game: with `u = q + K − c`, a best response
`p` satisfies `p ≥ q + K` (sells nothing) if `u ≤ 0`, `p = (q + K + c)/2` if `0 < u ≤ 4T`, and
`p = q + K − 2T` if `u > 4T`. -/
theorem ci_lcg_br_char {T K c q p : ℝ} (hT : 0 < T)
    (hbr : ∀ x, lcgProfit T K c x q ≤ lcgProfit T K c p q) :
    (q + K - c ≤ 0 → q + K ≤ p) ∧ (0 < q + K - c → q + K - c ≤ 4 * T → p = (q + K + c) / 2) ∧
      (4 * T < q + K - c → p = q + K - 2 * T) := by
  refine ⟨fun hu => ?_, fun hu h4 => ?_, fun h4 => ?_⟩
  · by_contra hlt
    push Not at hlt
    have h0 := hbr c
    rw [lcg_at_cost] at h0
    have hD : 0 < clamp01 ((q + K - p) / (2 * T)) :=
      clamp01_pos (div_pos (by linarith) (by positivity))
    have : lcgProfit T K c p q < 0 := by
      unfold lcgProfit; exact mul_neg_of_neg_of_pos (by linarith) hD
    linarith
  · by_contra hne
    have := (lcg_br_interior hT hu.le h4).2.2 hu p hne
    linarith [hbr ((q + K + c) / 2)]
  · by_contra hne
    have := (lcg_br_high hT h4).2 p hne
    linarith [hbr (q + K - 2 * T)]

theorem ci_linProfit_lcg {t : ℝ} (ht : 0 < t) (c : ℝ) :
    linProfit₁ t c = lcgProfit t t c ∧ linProfit₂ t c = lcgProfit t t c :=
  ⟨by rw [lc_linProfit₁_eq, lc_quadProfit₁_zero ht],
    by rw [lc_linProfit₂_eq, lc_quadProfit₂_zero ht]⟩

/-- **Exercise 7.2 (i), demands and reaction functions** (Tirole, p. 282; Answer, p. 301).
Linear costs, firms at the extremes, marginal costs `c₁`, `c₂`. As long as `|p₁ − p₂| ≤ t` the
demand is `Dᵢ = (pⱼ − pᵢ + t)/2t` and the profit `(pᵢ − cᵢ)Dᵢ`; the reaction function
`Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2` is a global best response in the covered-market game whenever
`cᵢ − t ≤ pⱼ ≤ cᵢ + 3t`, the unique one when `pⱼ > cᵢ − t`. -/
theorem exercise_7_2_i_reaction {t : ℝ} (ht : 0 < t) (c₁ c₂ : ℝ) :
    (∀ p₁ p₂, |p₁ - p₂| ≤ t →
      linProfit₁ t c₁ p₁ p₂ = (p₁ - c₁) * (p₂ - p₁ + t) / (2 * t) ∧
        linProfit₂ t c₂ p₂ p₁ = (p₂ - c₂) * (p₁ - p₂ + t) / (2 * t)) ∧
      (∀ q, c₁ - t ≤ q → q ≤ c₁ + 3 * t → ∀ p,
        linProfit₁ t c₁ p q ≤ linProfit₁ t c₁ (ex72Reaction t c₁ q) q ∧
          (c₁ - t < q → p ≠ ex72Reaction t c₁ q →
            linProfit₁ t c₁ p q < linProfit₁ t c₁ (ex72Reaction t c₁ q) q)) ∧
      (∀ q, c₂ - t ≤ q → q ≤ c₂ + 3 * t → ∀ p,
        linProfit₂ t c₂ p q ≤ linProfit₂ t c₂ (ex72Reaction t c₂ q) q ∧
          (c₂ - t < q → p ≠ ex72Reaction t c₂ q →
            linProfit₂ t c₂ p q < linProfit₂ t c₂ (ex72Reaction t c₂ q) q)) := by
  obtain ⟨e₁, -⟩ := ci_linProfit_lcg ht c₁
  obtain ⟨-, e₂⟩ := ci_linProfit_lcg ht c₂
  refine ⟨fun p₁ p₂ h => ?_, fun q h1 h2 p => ?_, fun q h1 h2 p => ?_⟩
  · have h' := (abs_le.1 h)
    have h'' : |p₂ - p₁| ≤ t := by rw [abs_sub_comm]; exact h
    exact ⟨((claim_7_1_b (c := c₁) ht).1 p₁ p₂ h).2.2.1,
      ((claim_7_1_b (c := c₂) ht).1 p₂ p₁ h'').2.2.2⟩
  · rw [e₁]
    have hbr := lcg_br_interior (K := t) (c := c₁) (q := q) ht (by linarith) (by linarith)
    rw [show (q + t + c₁) / 2 = ex72Reaction t c₁ q from rfl] at hbr
    exact ⟨hbr.2.1 p, fun hq hne => hbr.2.2 (by linarith) p hne⟩
  · rw [e₂]
    have hbr := lcg_br_interior (K := t) (c := c₂) (q := q) ht (by linarith) (by linarith)
    rw [show (q + t + c₂) / 2 = ex72Reaction t c₂ q from rfl] at hbr
    exact ⟨hbr.2.1 p, fun hq hne => hbr.2.2 (by linarith) p hne⟩

/-- **Exercise 7.2 (i)** (Tirole, p. 282; Answer, p. 301). Linear costs, firms at the extremes,
marginal costs with `|c₁ − c₂| < 3t` ("they do not differ too much"): the covered-market price
game has the unique Nash equilibrium `pᵢ(cᵢ, cⱼ) = t + (2cᵢ + cⱼ)/3`, the fixed point
`pᵢ = Rᵢ(Rⱼ(pᵢ))`; each firm has a positive market share `(t + (cⱼ − cᵢ)/3)/2t ∈ (0, 1)`, and
the reduced-form profits are `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/2t`. -/
theorem exercise_7_2_i {t c₁ c₂ : ℝ} (ht : 0 < t) (hc : |c₁ - c₂| < 3 * t) :
    (∀ p₁ p₂, IsNashPair (linProfit₁ t c₁) (linProfit₂ t c₂) p₁ p₂ ↔
      p₁ = ex72Price t c₁ c₂ ∧ p₂ = ex72Price t c₂ c₁) ∧
      ex72Price t c₁ c₂ = ex72Reaction t c₁ (ex72Reaction t c₂ (ex72Price t c₁ c₂)) ∧
      ex72Price t c₂ c₁ = ex72Reaction t c₂ (ex72Reaction t c₁ (ex72Price t c₂ c₁)) ∧
      0 < (ex72Price t c₂ c₁ - ex72Price t c₁ c₂ + t) / (2 * t) ∧
      (ex72Price t c₂ c₁ - ex72Price t c₁ c₂ + t) / (2 * t) < 1 ∧
      linProfit₁ t c₁ (ex72Price t c₁ c₂) (ex72Price t c₂ c₁) = ex72Profit t c₁ c₂ ∧
      linProfit₂ t c₂ (ex72Price t c₂ c₁) (ex72Price t c₁ c₂) = ex72Profit t c₂ c₁ := by
  obtain ⟨e₁, -⟩ := ci_linProfit_lcg ht c₁
  obtain ⟨-, e₂⟩ := ci_linProfit_lcg ht c₂
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hd : 0 < 2 * t := by linarith
  refine ⟨fun p₁ p₂ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁, e₂]
    simp only [ex72Price]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨A1, A2, A3⟩ := ci_lcg_br_char ht h1
      obtain ⟨B1, B2, B3⟩ := ci_lcg_br_char ht h2
      rcases le_or_gt (p₂ + t - c₁) 0 with u | u
      · have a1 := A1 u
        rcases le_or_gt (p₁ + t - c₂) 0 with v | v
        · exfalso; linarith [B1 v]
        rcases le_or_gt (p₁ + t - c₂) (4 * t) with w | w
        · exfalso; linarith [B2 v w]
        · exfalso; linarith [B3 w]
      rcases le_or_gt (p₂ + t - c₁) (4 * t) with u' | u'
      · have a2 := A2 u u'
        rcases le_or_gt (p₁ + t - c₂) 0 with v | v
        · exfalso; linarith [B1 v]
        rcases le_or_gt (p₁ + t - c₂) (4 * t) with w | w
        · have b2 := B2 v w
          constructor <;> linarith
        · exfalso; linarith [B3 w]
      · have a3 := A3 u'
        rcases le_or_gt (p₁ + t - c₂) 0 with v | v
        · exfalso; linarith [B1 v]
        rcases le_or_gt (p₁ + t - c₂) (4 * t) with w | w
        · exfalso; linarith [B2 v w]
        · exfalso; linarith [B3 w]
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have h := (lcg_br_interior (K := t) (c := c₁) (q := t + (2 * c₂ + c₁) / 3) ht
          (by linarith) (by linarith)).2.1 x
        rwa [show (t + (2 * c₂ + c₁) / 3 + t + c₁) / 2 = t + (2 * c₁ + c₂) / 3 by ring] at h
      · have h := (lcg_br_interior (K := t) (c := c₂) (q := t + (2 * c₁ + c₂) / 3) ht
          (by linarith) (by linarith)).2.1 x
        rwa [show (t + (2 * c₁ + c₂) / 3 + t + c₂) / 2 = t + (2 * c₂ + c₁) / 3 by ring] at h
  · unfold ex72Price ex72Reaction; ring
  · unfold ex72Price ex72Reaction; ring
  · unfold ex72Price; exact div_pos (by linarith) hd
  · unfold ex72Price; rw [div_lt_one hd]; linarith
  · rw [e₁, lcg_mid ht (by unfold ex72Price; linarith) (by unfold ex72Price; linarith)]
    unfold ex72Price ex72Profit; field_simp; ring
  · rw [e₂, lcg_mid ht (by unfold ex72Price; linarith) (by unfold ex72Price; linarith)]
    unfold ex72Price ex72Profit; field_simp; ring

/-- **Exercise 7.2 (ii)** (Tirole, p. 282; the Answer, p. 301, says only "This is
straightforward"). `∂Πⁱ/∂cⱼ = (t + (cⱼ − cᵢ)/3)/3t` and `∂Πⁱ/∂cᵢ = −(t + (cⱼ − cᵢ)/3)/3t`, and
the cross partial, in either order, is `∂²Πⁱ/∂cᵢ∂cⱼ = −1/9t < 0`. -/
theorem exercise_7_2_ii {t : ℝ} (ht : 0 < t) :
    (∀ cᵢ cⱼ, HasDerivAt (fun x => ex72Profit t cᵢ x) ((t + (cⱼ - cᵢ) / 3) / (3 * t)) cⱼ) ∧
      (∀ cᵢ cⱼ, HasDerivAt (fun x => ex72Profit t x cⱼ) (-((t + (cⱼ - cᵢ) / 3) / (3 * t))) cᵢ) ∧
      (∀ cᵢ cⱼ, HasDerivAt (fun x => (t + (cⱼ - x) / 3) / (3 * t)) (-1 / (9 * t)) cᵢ) ∧
      (∀ cᵢ cⱼ, HasDerivAt (fun y => -((t + (y - cᵢ) / 3) / (3 * t))) (-1 / (9 * t)) cⱼ) ∧
      -1 / (9 * t) < 0 := by
  have ht' : t ≠ 0 := ht.ne'
  refine ⟨fun cᵢ cⱼ => ?_, fun cᵢ cⱼ => ?_, fun cᵢ cⱼ => ?_, fun cᵢ cⱼ => ?_,
    div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  · have h := (((((hasDerivAt_id' cⱼ).sub_const cᵢ).div_const 3).const_add t).pow 2).div_const
      (2 * t)
    unfold ex72Profit
    convert h using 1
    push_cast
    field_simp
  · have h := (((((hasDerivAt_const cᵢ cⱼ).sub (hasDerivAt_id' cᵢ)).div_const 3).const_add
      t).pow 2).div_const (2 * t)
    unfold ex72Profit
    convert h using 1
    simp only [Pi.sub_apply]
    push_cast
    field_simp
    ring
  · have h := ((((hasDerivAt_const cᵢ cⱼ).sub (hasDerivAt_id' cᵢ)).div_const 3).const_add
      t).div_const (3 * t)
    convert h using 1
    field_simp
    ring
  · have h := (((((hasDerivAt_id' cⱼ).sub_const cᵢ).div_const 3).const_add t).div_const
      (3 * t)).neg
    convert h using 1
    field_simp
    ring

/-- **Exercise 7.2 (iii)** (Tirole, p. 282; Answer, p. 301). First stage: firm `i` chooses its
marginal cost `cᵢ` at investment cost `φ(cᵢ)`, maximising
`[pᵢ(cᵢ, cⱼ) − cᵢ][pⱼ(cᵢ, cⱼ) − pᵢ(cᵢ, cⱼ) + t]/2t − φ(cᵢ)`, which is the reduced form
`Πⁱ(cᵢ, cⱼ) − φ(cᵢ)` (and, for `|cᵢ − cⱼ| < 3t`, the stage-2 equilibrium profit,
`exercise_7_2_i`). By the envelope theorem the derivative through `pᵢ` vanishes
(`∂/∂pᵢ = 0` at `pᵢ`), with `∂pᵢ/∂cᵢ = 2/3` and `∂pⱼ/∂cᵢ = 1/3`; the derivative in `cᵢ` is
`0·(2/3) + (−Dᵢ) + (pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t − φ'(cᵢ)`: the direct effect `−Dᵢ < 0` and the
strategic effect `(pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t > 0`, as in the location game. The decomposition holds
for any `φ` differentiable at `cᵢ`; Tirole's `φ' < 0`, `φ'' > 0` are not needed for it. -/
theorem exercise_7_2_iii {t : ℝ} (ht : 0 < t) (φ : ℝ → ℝ) {φ' cᵢ cⱼ : ℝ}
    (hφ : HasDerivAt φ φ' cᵢ) :
    HasDerivAt (fun p => (p - cᵢ) * (ex72Price t cⱼ cᵢ - p + t) / (2 * t)) 0
        (ex72Price t cᵢ cⱼ) ∧
      HasDerivAt (fun x => ex72Price t x cⱼ) (2 / 3) cᵢ ∧
      HasDerivAt (fun x => ex72Price t cⱼ x) (1 / 3) cᵢ ∧
      (∀ x, (ex72Price t x cⱼ - x) * (ex72Price t cⱼ x - ex72Price t x cⱼ + t) / (2 * t) =
        ex72Profit t x cⱼ) ∧
      HasDerivAt (fun x => (ex72Price t x cⱼ - x) *
          (ex72Price t cⱼ x - ex72Price t x cⱼ + t) / (2 * t) - φ x)
        (0 * (2 / 3) + -((ex72Price t cⱼ cᵢ - ex72Price t cᵢ cⱼ + t) / (2 * t)) +
          (ex72Price t cᵢ cⱼ - cᵢ) * (1 / 3) / (2 * t) - φ') cᵢ ∧
      (|cᵢ - cⱼ| < 3 * t →
        -((ex72Price t cⱼ cᵢ - ex72Price t cᵢ cⱼ + t) / (2 * t)) < 0 ∧
          0 < (ex72Price t cᵢ cⱼ - cᵢ) * (1 / 3) / (2 * t)) := by
  have ht' : t ≠ 0 := ht.ne'
  have hid : ∀ x, (ex72Price t x cⱼ - x) * (ex72Price t cⱼ x - ex72Price t x cⱼ + t) /
      (2 * t) = ex72Profit t x cⱼ := fun x => by
    unfold ex72Price ex72Profit; field_simp; ring
  refine ⟨?_, ?_, ?_, hid, ?_, fun hc => ?_⟩
  · have h := (((hasDerivAt_id' (ex72Price t cᵢ cⱼ)).sub_const cᵢ).mul
      (((hasDerivAt_const (ex72Price t cᵢ cⱼ) (ex72Price t cⱼ cᵢ)).sub
        (hasDerivAt_id' (ex72Price t cᵢ cⱼ))).add_const t)).div_const (2 * t)
    convert h using 1
    simp only [Pi.sub_apply]
    unfold ex72Price
    field_simp
    ring
  · have h := (((hasDerivAt_id' cᵢ).const_mul 2).add_const cⱼ).div_const 3 |>.const_add t
    unfold ex72Price
    convert h using 1
    ring
  · have h := ((hasDerivAt_id' cᵢ).const_add (2 * cⱼ)).div_const 3 |>.const_add t
    unfold ex72Price
    convert h using 1
  · have h := ((exercise_7_2_ii ht).2.1 cᵢ cⱼ).sub hφ
    simp only [hid]
    convert h using 1
    unfold ex72Price; field_simp; ring
  · obtain ⟨h1, h2⟩ := abs_lt.1 hc
    unfold ex72Price
    refine ⟨neg_neg_of_pos (div_pos (by linarith) (by positivity)), ?_⟩
    exact div_pos (mul_pos (by linarith) (by norm_num)) (by positivity)

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The circular city (Salop)

Tirole, *The Theory of Industrial Organization*, §7.1.2, pp. 282-285, with Exercise 7.3 and
its Answer (p. 301).

Consumers are uniform with density `1` on a circle of perimeter `1`, have unit demands and gross
surplus `s̄`; `n ≥ 2` firms with unit cost `c` and fixed cost `f` are equally spaced. Firm `i`'s
problem is modelled from its own viewpoint: it sits at `0`, its rivals at `k/n`
(`k = 1, …, n − 1`) all charge `p`, a consumer at `θ ∈ [0, 1]` pays `q + T(d(θ, 0))` at firm `i`
and `p + T(d(θ, k/n))` at rival `k`, where `d` is arc distance (`arcDist`) and `T` the transport
cost of a distance. Firm `i`'s demand (`salopDemand`) is the length of the set of consumers for
whom firm `i` is weakly cheapest and affordable (`≤ s̄`); this is the global demand, valid for
every deviation, including undercutting a neighbour's whole turf. By rotation symmetry every
firm faces the same problem, so `p` is a symmetric price equilibrium iff `p` is a best response
(`IsBestResp`, Tirole Ch 5) to rivals at `p`.

* `salop_demand_le`, `salop_demand_ge`, `salop_demand_eq`: generic bounds on the demand.
* `figure_7_1`, `figure_7_2`: the configuration (neighbours at arc distance `1/n`).
* `claim_7_1_k_demand`: local demand `(p + t/n − pᵢ)/t`; `claim_7_1_k`: `p = c + t/n` is a
  GLOBAL best reply (covered market `c + 3t/(2n) ≤ s̄`); `claim_7_1_k_unique`: no other
  symmetric equilibrium price with `p + t/n ≤ s̄`.
* `claim_7_1_l`: zero profit, `nᶜ = √(t/f)`, `pᶜ = c + √(tf)`; `claim_7_1_m`: comparative
  statics, average transport cost `√(tf)/4`, limits as `f → 0`.
* `claim_7_1_n`: the planner's `min_n (nf + t/4n)` (with the integral), `n* = nᶜ/2`.
* `exercise_7_3`: quadratic transport costs; `footnote_7_7`: transport costs `t x^α`;
  `footnote_7_7_eqm`: the first-order-condition price is a GLOBAL symmetric equilibrium for
  `1 ≤ α ≤ 5` (covered market); `footnote_7_7_fails`: it is not one at `α = 7`.
* `claim_7_1_p`: the covered-market condition `f < f̄ = 4(s̄ − c)²/(9t)`.

Exercise 7.4 (the kinked equilibrium) is in `TIOProductDifferentiation.CircularCityExercises`.

Departures (see `docs/corrections.md`): ties count for firm `i`; the free-entry stage treats `n`
as real (as Tirole does); for `t x^α` the symmetric price is the first-order-condition price,
an equilibrium for `α ∈ [1, 5]` but not for every `α` (it fails at `α = 7`); `α ∈ (0, 1)` and
`α ∈ (5, 7)` are not settled here.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### The model (pp. 282-283) -/

/-- Arc distance on the circle of perimeter `1` between points `a, b ∈ [0, 1]`. -/
def arcDist (a b : ℝ) : ℝ := min |a - b| (1 - |a - b|)

/-- **Model** (Tirole, §7.1.2.1, p. 282, Salop 1979). Firm `i`'s demand on the circular city:
firm `i` at `0` charges `q`, rivals at `k/n` (`1 ≤ k ≤ n − 1`) charge `p`, transport cost `T`
of the distance, gross surplus `s̄`. -/
noncomputable def salopDemand (T : ℝ → ℝ) (sbar : ℝ) (n : ℕ) (q p : ℝ) : ℝ :=
  volume.real {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ q + T (arcDist θ 0) ≤ sbar ∧
    ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))}

/-- Firm `i`'s profit `(pᵢ − c)Dᵢ − f` after entry (Tirole, p. 282). -/
noncomputable def salopProfit (T : ℝ → ℝ) (sbar : ℝ) (n : ℕ) (c f q p : ℝ) : ℝ :=
  (q - c) * salopDemand T sbar n q p - f

/-- Linear transport cost `t d`. -/
def linT (t : ℝ) : ℝ → ℝ := fun d => t * d

/-- Quadratic transport cost `t d²` (Exercise 7.3). -/
def quadT (t : ℝ) : ℝ → ℝ := fun d => t * d ^ 2

theorem arcDist_zero {θ : ℝ} (h0 : 0 ≤ θ) : arcDist θ 0 = min θ (1 - θ) := by
  unfold arcDist; rw [sub_zero, abs_of_nonneg h0]

theorem arcDist_nonneg {a b : ℝ} (h : |a - b| ≤ 1) : 0 ≤ arcDist a b :=
  le_min (abs_nonneg _) (by linarith)

theorem salopDemand_nonneg (T : ℝ → ℝ) (sbar : ℝ) (n : ℕ) (q p : ℝ) :
    0 ≤ salopDemand T sbar n q p := measureReal_nonneg

theorem linT_mono {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (linT t) (Set.Ici 0) :=
  fun _ _ _ _ h => mul_le_mul_of_nonneg_left h ht

theorem quadT_mono {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (quadT t) (Set.Ici 0) :=
  fun _ ha _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) ht

theorem salop_inv_le_half {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / n ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le two_pos this

theorem salop_k_bounds {n k : ℕ} (hk : k ∈ Finset.Ico 1 n) :
    (1 : ℝ) / n ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 - 1 / n := by
  rw [Finset.mem_Ico] at hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk.2
  constructor
  · exact div_le_div_of_nonneg_right h1 hn.le
  · rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']; linarith

/-- Upper bound on firm `i`'s demand: if every affordable consumer at distance `s ≤ 1/2` who
prefers firm `i` to the rival at distance `|s − 1/n|` from him is within `r` of firm `i`, the
demand is at most `2 max(r, 0)`. -/
theorem salop_demand_le {T : ℝ → ℝ} (hT : MonotoneOn T (Set.Ici 0)) {sbar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {q p r : ℝ}
    (hup : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + T s ≤ sbar → q + T s ≤ p + T |s - 1 / n| →
      s ≤ r) :
    salopDemand T sbar n q p ≤ 2 * max r 0 := by
  have hh := salop_inv_le_half hn
  have hnpos : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hsub : {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ q + T (arcDist θ 0) ≤ sbar ∧
      ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))} ⊆
      Set.Icc 0 r ∪ Set.Icc (1 - r) 1 := by
    rintro θ ⟨⟨h0, h1⟩, hs, hk⟩
    rcases le_total θ (1 / 2) with h | h
    · left
      have hd : arcDist θ 0 = θ := by rw [arcDist_zero h0, min_eq_left (by linarith)]
      have h1k := hk 1 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      rw [hd, Nat.cast_one] at h1k
      rw [hd] at hs
      refine ⟨h0, hup θ ⟨h0, h⟩ hs (h1k.trans ?_)⟩
      have hab : |θ - 1 / n| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact add_le_add le_rfl
        (hT (arcDist_nonneg hab) (Set.mem_Ici.2 (abs_nonneg _)) (min_le_left _ _))
    · right
      have hd : arcDist θ 0 = 1 - θ := by rw [arcDist_zero h0, min_eq_right (by linarith)]
      have hmem : n - 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hkk := hk (n - 1) hmem
      have hcast : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / n := by
        have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
      rw [hd, hcast] at hkk
      rw [hd] at hs
      have hab : |θ - (1 - 1 / n)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hmono : T (arcDist θ (1 - 1 / n)) ≤ T |(1 - θ) - 1 / n| := by
        refine hT (arcDist_nonneg hab) (Set.mem_Ici.2 (abs_nonneg _)) ((min_le_left _ _).trans ?_)
        rw [show (1 - θ) - 1 / n = -(θ - (1 - 1 / n)) by ring, abs_neg]
      have := hup (1 - θ) ⟨by linarith, by linarith⟩ hs (hkk.trans (add_le_add le_rfl hmono))
      exact ⟨by linarith, h1⟩
  have hfin : volume (Set.Icc (0 : ℝ) r ∪ Set.Icc (1 - r) 1) ≠ ⊤ :=
    (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
  calc salopDemand T sbar n q p ≤ volume.real (Set.Icc 0 r ∪ Set.Icc (1 - r) 1) :=
        measureReal_mono hsub hfin
    _ ≤ volume.real (Set.Icc (0 : ℝ) r) + volume.real (Set.Icc (1 - r) 1) :=
        measureReal_union_le _ _
    _ = 2 * max r 0 := by
        rw [Real.volume_real_Icc, Real.volume_real_Icc, sub_zero, sub_sub_cancel]; ring

/-- Lower bound on firm `i`'s demand: if every consumer within `r ≤ 1/n` of firm `i` can afford
it and prefers it to a rival at distance `1/n − s`, the demand is at least `2r`. -/
theorem salop_demand_ge {T : ℝ → ℝ} (hT : MonotoneOn T (Set.Ici 0)) {sbar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {q p r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / n)
    (hlow : ∀ s ∈ Set.Icc (0 : ℝ) r, q + T s ≤ sbar ∧ q + T s ≤ p + T (1 / n - s)) :
    2 * r ≤ salopDemand T sbar n q p := by
  have hh := salop_inv_le_half hn
  have hsub : Set.Icc 0 r ∪ Set.Ioc (1 - r) 1 ⊆ {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧
      q + T (arcDist θ 0) ≤ sbar ∧
      ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))} := by
    rintro θ (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hd : arcDist θ 0 = θ := by rw [arcDist_zero h0, min_eq_left (by linarith)]
      obtain ⟨hs, hc⟩ := hlow θ ⟨h0, h1⟩
      refine ⟨⟨h0, by linarith⟩, by rw [hd]; exact hs, fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := salop_k_bounds hk
      rw [hd]
      refine hc.trans (add_le_add le_rfl (hT (by simp only [Set.mem_Ici]; linarith)
        (arcDist_nonneg (abs_le.2 ⟨by linarith, by linarith⟩)) ?_))
      unfold arcDist
      rw [abs_of_nonpos (by linarith)]
      exact le_min (by linarith) (by linarith)
    · have hd : arcDist θ 0 = 1 - θ := by
        rw [arcDist_zero (by linarith), min_eq_right (by linarith)]
      obtain ⟨hs, hc⟩ := hlow (1 - θ) ⟨by linarith, by linarith⟩
      refine ⟨⟨by linarith, h1⟩, by rw [hd]; exact hs, fun k hk => ?_⟩
      obtain ⟨hk1, hk2⟩ := salop_k_bounds hk
      rw [hd]
      refine hc.trans (add_le_add le_rfl (hT (by simp only [Set.mem_Ici]; linarith)
        (arcDist_nonneg (abs_le.2 ⟨by linarith, by linarith⟩)) ?_))
      unfold arcDist
      rw [abs_of_nonneg (by linarith)]
      exact le_min (by linarith) (by linarith)
  have hfin : volume {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ q + T (arcDist θ 0) ≤ sbar ∧
      ∀ k ∈ Finset.Ico 1 n, q + T (arcDist θ 0) ≤ p + T (arcDist θ ((k : ℝ) / n))} ≠ ⊤ :=
    (measure_mono (fun _ hx => hx.1)).trans_lt measure_Icc_lt_top |>.ne
  have hdisj : Disjoint (Set.Icc (0 : ℝ) r) (Set.Ioc (1 - r) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith
  calc 2 * r = volume.real (Set.Icc (0 : ℝ) r ∪ Set.Ioc (1 - r) 1) := by
        rw [measureReal_union hdisj measurableSet_Ioc measure_Icc_lt_top.ne
          measure_Ioc_lt_top.ne, Real.volume_real_Icc, Real.volume_real_Ioc, sub_zero,
          sub_sub_cancel, max_eq_left hr0]; ring
    _ ≤ salopDemand T sbar n q p := measureReal_mono hsub hfin

/-- Exact demand `2r` when both bounds hold. -/
theorem salop_demand_eq {T : ℝ → ℝ} (hT : MonotoneOn T (Set.Ici 0)) {sbar : ℝ} {n : ℕ}
    (hn : 2 ≤ n) {q p r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / n)
    (hlow : ∀ s ∈ Set.Icc (0 : ℝ) r, q + T s ≤ sbar ∧ q + T s ≤ p + T (1 / n - s))
    (hup : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + T s ≤ sbar → q + T s ≤ p + T |s - 1 / n| →
      s ≤ r) :
    salopDemand T sbar n q p = 2 * r := by
  have h1 := salop_demand_le hT hn hup
  rw [max_eq_left hr0] at h1
  exact le_antisymm h1 (salop_demand_ge hT hn hr0 hr hlow)

/-! ### The configuration (p. 283, Figures 7.1 and 7.2) -/

/-- **Figure 7.1** (Tirole, p. 283). The `n` firms are equally spaced: firms `k` and `k + 1`
(for every `k`; with `k + 1 = n` firm `n` is firm `0`) are at arc distance `1/n`. -/
theorem figure_7_1 {n k : ℕ} (hn : 2 ≤ n) :
    arcDist ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) = 1 / n := by
  have hh := salop_inv_le_half hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n = -(1 / n) := by
    rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
  unfold arcDist
  rw [he, abs_neg, abs_of_pos (by positivity), min_eq_left (by linarith)]

/-- **Figure 7.2** (Tirole, p. 283). Firm `i` (at `0`) has its two neighbours `i − 1` (at
`(n − 1)/n`) and `i + 1` (at `1/n`) at arc distance `1/n`. -/
theorem figure_7_2 {n : ℕ} (hn : 2 ≤ n) :
    arcDist 0 (1 / n) = 1 / n ∧ arcDist 0 (((n - 1 : ℕ) : ℝ) / n) = 1 / n := by
  have hh := salop_inv_le_half hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / n := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
  unfold arcDist
  rw [hcast, zero_sub, abs_neg, abs_of_pos hpos, min_eq_left (by linarith), zero_sub, abs_neg,
    abs_of_pos (by linarith), min_eq_right (by linarith)]
  exact ⟨rfl, by ring⟩

/-! ### The price equilibrium given `n` (p. 283) -/

/-- With linear transport costs, a consumer at distance `s` who prefers firm `i` (price `q`)
to the neighbour at distance `|s − 1/n|` (price `p < q + t/n`) is within
`(p + t/n − q)/(2t)` of firm `i`. -/
theorem salop_lin_hup {t sbar p q : ℝ} {n : ℕ} (ht : 0 < t) (hq : p - t / n < q) :
    ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + linT t s ≤ sbar →
      q + linT t s ≤ p + linT t |s - 1 / n| → s ≤ (p + t / n - q) / (2 * t) := by
  intro s _ _ hc
  simp only [linT] at hc
  rw [le_div_iff₀ (by positivity)]
  rcases le_total s (1 / n) with h | h
  · rw [abs_of_nonpos (by linarith)] at hc
    have : t * -(s - 1 / n) = t / n - t * s := by ring
    linarith
  · rw [abs_of_nonneg (by linarith)] at hc
    have : t * (s - 1 / n) = t * s - t / n := by ring
    linarith

/-- **Claim** (Tirole, §7.1.2.1, p. 283). A consumer at distance `x ∈ (0, 1/n)` from firm `i`
is indifferent iff `pᵢ + tx = p + t(1/n − x)`, so firm `i` faces the demand
`Dᵢ(pᵢ, p) = 2x = (p + t/n − pᵢ)/t`. Precisely: this is firm `i`'s global demand on the circle
whenever `p − t/n < pᵢ ≤ p + t/n` (no undercutting of a neighbour's whole turf) and the
indifferent consumers buy (`(pᵢ + p + t/n)/2 ≤ s̄`). -/
theorem claim_7_1_k_demand {t sbar p q : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hq1 : p - t / n < q) (hq2 : q ≤ p + t / n) (hs : q + p + t / n ≤ 2 * sbar) :
    salopDemand (linT t) sbar n q p = (p + t / n - q) / t := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htr : t * ((p + t / n - q) / (2 * t)) = (p + t / n - q) / 2 := by field_simp
  have hr0 : 0 ≤ (p + t / n - q) / (2 * t) := div_nonneg (by linarith) (by positivity)
  have hr1 : (p + t / n - q) / (2 * t) ≤ 1 / n := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / (n : ℝ) * (2 * t) = 2 * (t / n) := by ring
    linarith
  rw [salop_demand_eq (linT_mono ht.le) hn hr0 hr1 ?_ (salop_lin_hup ht hq1)]
  · field_simp
  · rintro s ⟨_, hs1⟩
    have : t * s ≤ t * ((p + t / n - q) / (2 * t)) := mul_le_mul_of_nonneg_left hs1 ht.le
    simp only [linT]
    have : t * (1 / n - s) = t / n - t * s := by ring
    constructor <;> linarith

/-- Firm `i`'s demand when all firms charge `p` and the furthest consumer buys. -/
theorem salop_lin_demand_self {t sbar p : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : p + t / (2 * n) ≤ sbar) : salopDemand (linT t) sbar n p p = 1 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t / n := by positivity
  have h2 : t / (2 * n) = t / n / 2 := by field_simp
  rw [claim_7_1_k_demand ht hn (by linarith) (by linarith) (by linarith)]
  field_simp; ring

/-- **Claim** (Tirole, §7.1.2.1, p. 283). Differentiating `(pᵢ − c)(p + t/n − pᵢ)/t − f` and
setting `pᵢ = p` gives the symmetric equilibrium price `p = c + t/n`. Proved: when the market
is covered (`c + 3t/(2n) ≤ s̄`), `c + t/n` is a GLOBAL best response of firm `i` to all rivals
charging `c + t/n`, with demand `1/n` and profit `t/n² − f`; every deviation, including
undercutting a neighbour's whole turf, is allowed. -/
theorem claim_7_1_k {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : c + 3 * t / (2 * n) ≤ sbar) :
    IsBestResp (salopProfit (linT t) sbar n c f) (c + t / n) (c + t / n) ∧
      salopDemand (linT t) sbar n (c + t / n) (c + t / n) = 1 / n ∧
      salopProfit (linT t) sbar n c f (c + t / n) (c + t / n) = t / n ^ 2 - f := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t / n := by positivity
  have h3 : 3 * t / (2 * n) = t / n + t / (2 * n) := by field_simp; ring
  have hD := salop_lin_demand_self (p := c + t / n) (sbar := sbar) ht hn
    (by rw [h3] at hs; linarith)
  clear h3
  have hP : salopProfit (linT t) sbar n c f (c + t / n) (c + t / n) = t / n ^ 2 - f := by
    unfold salopProfit; rw [hD]; field_simp; ring
  refine ⟨fun q => ?_, hD, hP⟩
  rw [hP]
  unfold salopProfit
  suffices (q - c) * salopDemand (linT t) sbar n q (c + t / n) ≤ t / n ^ 2 by linarith
  have hD0 := salopDemand_nonneg (linT t) sbar n q (c + t / n)
  have htn2 : 0 ≤ t / n ^ 2 := by positivity
  rcases le_or_gt q c with hq | hq
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) hD0
    linarith
  have hup := salop_demand_le (linT_mono ht.le) hn
    (salop_lin_hup (sbar := sbar) (n := n) (p := c + t / n) ht
      (by rw [add_sub_cancel_right]; exact hq))
  rcases le_total ((c + t / n + t / n - q) / (2 * t)) 0 with hr | hr
  · rw [max_eq_right hr, mul_zero] at hup
    have := mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
    linarith
  rw [max_eq_left hr] at hup
  calc (q - c) * salopDemand (linT t) sbar n q (c + t / n)
      ≤ (q - c) * (2 * ((c + t / n + t / n - q) / (2 * t))) :=
        mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
    _ ≤ t / n ^ 2 := by
        have e1 : (q - c) * (2 * ((c + t / n + t / n - q) / (2 * t))) =
            (q - c) * (2 * (t / n) - (q - c)) / t := by field_simp; ring
        have e2 : t / n ^ 2 = (t / n) ^ 2 / t := by field_simp
        rw [e1, e2]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (q - c - t / n)]) ht.le

/-- **Claim** (Tirole, §7.1.2.1, p. 283), uniqueness. `c + t/n` is the only symmetric
equilibrium price at which all consumers within `1/n` of a firm could afford it
(`p + t/n ≤ s̄`). -/
theorem claim_7_1_k_unique {t c f sbar p : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : p + t / n ≤ sbar) (h : IsBestResp (salopProfit (linT t) sbar n c f) p p) :
    p = c + t / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < t / n := by positivity
  have h1n : (1 : ℝ) / n = t / n / t := by field_simp
  have hDp := salop_lin_demand_self (p := p) (sbar := sbar) ht hn
    (by have : t / (2 * n) = t / n / 2 := by field_simp
        linarith)
  have key : ∀ q, p - t / n < q → q ≤ p + t / n → q + p + t / n ≤ 2 * sbar →
      (q - c) * (p + t / n - q) ≤ (p - c) * (t / n) := by
    intro q h1 h2 h3
    have hq := h q
    unfold salopProfit at hq
    rw [hDp, claim_7_1_k_demand ht hn h1 h2 h3, h1n] at hq
    have hq' : (q - c) * (p + t / n - q) / t ≤ (p - c) * (t / n) / t := by
      rw [mul_div_assoc, mul_div_assoc]; linarith
    exact (div_le_div_iff_of_pos_right ht).1 hq'
  rcases lt_or_ge p c with hpc | hpc
  · have := key (p + t / n) (by linarith) le_rfl (by linarith)
    nlinarith
  rcases le_or_gt (c + 3 * (t / n)) p with hp3 | hp3
  · have := key (p - t / n / 2) (by linarith) (by linarith) (by linarith)
    nlinarith
  · have := key ((p + t / n + c) / 2) (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg (p - c - t / n)]

/-! ### Free entry (pp. 283-284) -/

/-- The free-entry number of firms `nᶜ = √(t/f)` (Tirole, p. 283). -/
noncomputable def salopNc (t f : ℝ) : ℝ := √(t / f)

/-- The free-entry price `pᶜ = c + √(tf)` (Tirole, p. 283). -/
noncomputable def salopPc (c t f : ℝ) : ℝ := c + √(t * f)

theorem salopNc_pos {t f : ℝ} (ht : 0 < t) (hf : 0 < f) : 0 < salopNc t f :=
  Real.sqrt_pos.2 (div_pos ht hf)

theorem salopNc_sq {t f : ℝ} (ht : 0 < t) (hf : 0 < f) : salopNc t f ^ 2 = t / f :=
  Real.sq_sqrt (div_pos ht hf).le

theorem salop_t_div_nc {t f : ℝ} (ht : 0 < t) (hf : 0 < f) : t / salopNc t f = √(t * f) := by
  rw [div_eq_iff (salopNc_pos ht hf).ne', salopNc, ← Real.sqrt_mul (by positivity)]
  rw [show t * f * (t / f) = t ^ 2 by field_simp, Real.sqrt_sq ht.le]

/-- **Claim** (Tirole, §7.1.2.1, p. 283). The zero-profit condition
`(p − c)(1/n) − f = t/n² − f = 0` gives `nᶜ = √(t/f)` and `pᶜ = c + √(tf)` (`n` treated as a
real number, as in the text). -/
theorem claim_7_1_l {c t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → ((c + t / n) - c) * (1 / n) - f = t / n ^ 2 - f) ∧
      (∀ n : ℝ, 0 < n → (t / n ^ 2 - f = 0 ↔ n = salopNc t f)) ∧
      c + t / salopNc t f = salopPc c t f := by
  refine ⟨fun n hn => by field_simp; ring, fun n hn => ?_, by rw [salop_t_div_nc ht hf]; rfl⟩
  rw [sub_eq_zero, salopNc, eq_comm (a := n), Real.sqrt_eq_iff_eq_sq (by positivity) hn.le]
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [← h]; field_simp

/-- **Claim** (Tirole, §7.1.2.1, p. 284). Comparative statics of the free-entry equilibrium:
`nᶜ` falls and the margin `pᶜ − c = √(tf)` rises with `f`; both rise with `t`; the average
transport cost `t/(4nᶜ) = √(tf)/4` grows less than proportionally with `t` (it equals
`t · √(f/t)/4`, with `√(f/t)` decreasing); as `f → 0`, `nᶜ → ∞` and `pᶜ → c`. -/
theorem claim_7_1_m {c t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun f => salopNc t f) (Set.Ioi 0) ∧
      StrictMonoOn (fun f => salopPc c t f - c) (Set.Ioi 0) ∧
      (∀ f : ℝ, 0 < f → StrictMonoOn (fun t' => salopNc t' f) (Set.Ioi 0) ∧
        StrictMonoOn (fun t' => salopPc c t' f - c) (Set.Ioi 0) ∧
        t / (4 * salopNc t f) = √(t * f) / 4 ∧ √(t * f) / 4 = t * (√(f / t) / 4) ∧
        StrictAntiOn (fun t' => √(f / t') / 4) (Set.Ioi 0)) ∧
      Filter.Tendsto (fun f => salopNc t f) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (fun f => salopPc c t f) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  refine ⟨fun a ha b hb hab => ?_, fun a ha b _ hab => ?_, fun f hf => ⟨fun a ha b _ hab => ?_,
    fun a ha b _ hab => ?_, ?_, ?_, fun a ha b _ hab => ?_⟩, ?_, ?_⟩
  · exact Real.sqrt_lt_sqrt (div_pos ht (Set.mem_Ioi.1 hb)).le
      (div_lt_div_of_pos_left ht (Set.mem_Ioi.1 ha) hab)
  · simp only [salopPc, add_sub_cancel_left]
    exact Real.sqrt_lt_sqrt (mul_pos ht (Set.mem_Ioi.1 ha)).le
      (mul_lt_mul_of_pos_left hab ht)
  · exact Real.sqrt_lt_sqrt (div_pos (Set.mem_Ioi.1 ha) hf).le
      (div_lt_div_of_pos_right hab hf)
  · simp only [salopPc, add_sub_cancel_left]
    exact Real.sqrt_lt_sqrt (mul_pos (Set.mem_Ioi.1 ha) hf).le
      (mul_lt_mul_of_pos_right hab hf)
  · rw [div_mul_eq_div_div_swap, salop_t_div_nc ht hf]
  · rw [show t * f = t ^ 2 * (f / t) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ht.le]; ring
  · have ha' := Set.mem_Ioi.1 ha
    have := Real.sqrt_lt_sqrt (div_pos hf (ha'.trans hab)).le (div_lt_div_of_pos_left hf ha' hab)
    linarith
  · have h1 : Filter.Tendsto (fun f : ℝ => t * f⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    simp only [salopNc, div_eq_mul_inv]
    exact Real.tendsto_sqrt_atTop.comp h1
  · have hc : Continuous (fun f : ℝ => salopPc c t f) :=
      continuous_const.add (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    have := hc.tendsto 0
    simp only [salopPc, mul_zero, Real.sqrt_zero, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this

/-! ### The social optimum (p. 284) -/

/-- The consumers' total transport cost `t(2n ∫₀^{1/2n} x dx)` with `n` equally spaced firms. -/
theorem salop_transport_integral {t n : ℝ} (hn : 0 < n) :
    t * (2 * n * ∫ x in (0 : ℝ)..1 / (2 * n), x) = t / (4 * n) := by
  rw [integral_id]; field_simp; ring

/-- The planner's cost `nf + t/(4n)` (Tirole, p. 284). -/
noncomputable def salopW (t f n : ℝ) : ℝ := n * f + t / (4 * n)

/-- **Claim** (Tirole, §7.1.2.1, p. 284). The planner minimises
`nf + t(2n ∫₀^{1/2n} x dx) = nf + t/(4n)`; the unique minimiser over `n > 0` is
`n* = (1/2)√(t/f) = nᶜ/2`, so the market generates too many firms (`n* < nᶜ`). -/
theorem claim_7_1_n {t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → n * f + t * (2 * n * ∫ x in (0 : ℝ)..1 / (2 * n), x) = salopW t f n) ∧
      (∀ n : ℝ, 0 < n → salopW t f (salopNc t f / 2) ≤ salopW t f n) ∧
      (∀ n : ℝ, 0 < n → salopW t f n = salopW t f (salopNc t f / 2) → n = salopNc t f / 2) ∧
      salopNc t f / 2 < salopNc t f := by
  have hnc := salopNc_pos ht hf
  have hsq := salopNc_sq ht hf
  set ns := salopNc t f / 2 with hns
  have hns0 : 0 < ns := by positivity
  have htns : t = 4 * f * ns ^ 2 := by rw [hns, div_pow, hsq]; field_simp; norm_num
  have hdiff : ∀ n : ℝ, 0 < n → salopW t f n - salopW t f ns = f * (n - ns) ^ 2 / n := by
    intro n hn; unfold salopW; rw [htns]; field_simp; ring
  refine ⟨fun n hn => by rw [salop_transport_integral hn]; rfl, fun n hn => ?_,
    fun n hn heq => ?_, by linarith⟩
  · have := hdiff n hn; have : 0 ≤ f * (n - ns) ^ 2 / n := by positivity
    linarith
  · have h0 := hdiff n hn
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · nlinarith [pow_eq_zero_iff (n := 2) (a := n - ns) two_ne_zero |>.1 h]
    · linarith

/-! ### The covered-market condition (p. 285) -/

/-- **Claim (Remark)** (Tirole, §7.1.2.1, p. 285). The analysis assumed
`pᶜ + t/(2nᶜ) < s̄`, i.e. `(3/2)√(tf) < s̄ − c`, i.e. `f < f̄ = 4(s̄ − c)²/(9t)`: the consumer
furthest from a store (distance `1/(2nᶜ)`) gets a strictly positive net surplus. -/
theorem claim_7_1_p {c t f sbar : ℝ} (ht : 0 < t) (hf : 0 < f) (hc : c < sbar) :
    salopPc c t f + t / (2 * salopNc t f) = c + 3 / 2 * √(t * f) ∧
      (salopPc c t f + t / (2 * salopNc t f) < sbar ↔ 3 / 2 * √(t * f) < sbar - c) ∧
      (3 / 2 * √(t * f) < sbar - c ↔ f < 4 / (9 * t) * (sbar - c) ^ 2) := by
  have h1 : salopPc c t f + t / (2 * salopNc t f) = c + 3 / 2 * √(t * f) := by
    rw [mul_comm 2, ← div_div, salop_t_div_nc ht hf, salopPc]; ring
  refine ⟨h1, by rw [h1]; constructor <;> intro h <;> linarith, ?_⟩
  rw [show 3 / 2 * √(t * f) < sbar - c ↔ √(t * f) < 2 / 3 * (sbar - c) by
    constructor <;> intro h <;> linarith, Real.sqrt_lt' (by linarith)]
  rw [show 4 / (9 * t) * (sbar - c) ^ 2 = (2 / 3 * (sbar - c)) ^ 2 / t by field_simp; ring,
    lt_div_iff₀ ht, mul_comm f t]

/-- **Claim** (Tirole, §7.1.2.1, p. 285). When the furthest consumer cannot afford the
symmetric price (`s̄ < p + t/(2n)`), consumers halfway between two firms do not buy: firm `i`'s
demand at the symmetric profile is below `1/n`. -/
theorem claim_7_1_p_uncovered {t sbar p : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : sbar < p + t / (2 * n)) : salopDemand (linT t) sbar n p p < 1 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hup := salop_demand_le (linT_mono ht.le) hn (q := p) (p := p) (sbar := sbar)
    (r := (sbar - p) / t) (fun s _ hs' _ => by
      simp only [linT] at hs'; rw [le_div_iff₀ ht]; linarith)
  have hpos : (0 : ℝ) < 1 / n := by positivity
  rcases le_total ((sbar - p) / t) 0 with hr | hr
  · rw [max_eq_right hr] at hup; linarith
  · rw [max_eq_left hr] at hup
    have : 2 * ((sbar - p) / t) < 1 / n := by
      rw [mul_div_assoc', div_lt_div_iff₀ ht hnr]
      have : t / (2 * n) * (2 * n) = t := by field_simp
      nlinarith
    linarith

/-! ### Exercise 7.3: quadratic transport costs (p. 284; Answer p. 301) -/

/-- With quadratic transport costs, a consumer at distance `s` who prefers firm `i` (price `q`)
to the neighbour at distance `|s − 1/n|` (price `p`) is within `1/(2n) + n(p − q)/(2t)`. -/
theorem salop_quad_hup {t sbar p q : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), q + quadT t s ≤ sbar →
      q + quadT t s ≤ p + quadT t |s - 1 / n| → s ≤ 1 / (2 * n) + n * (p - q) / (2 * t) := by
  intro s _ _ hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [quadT, sq_abs] at hc
  rw [← sub_nonneg]
  have key : 1 / (2 * n) + n * (p - q) / (2 * t) - s =
      n / (2 * t) * (p + t * (s - 1 / n) ^ 2 - (q + t * s ^ 2)) := by field_simp; ring
  rw [key]
  exact mul_nonneg (by positivity) (by linarith)

/-- **Exercise 7.3** (Tirole, p. 284; Answer, p. 301). With transport cost `td²`, Salop's
model yields `p = c + t/n²`: when the market is covered (`c + t/n² + t/(4n²) ≤ s̄`),
`c + t/n²` is a GLOBAL best response to all rivals charging it, with demand `1/n` and profit
`t/n³ − f`. (Free entry and the planner: `exercise_7_3_free_entry`, `exercise_7_3_planner`.) -/
theorem exercise_7_3 {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : c + t / n ^ 2 + t / (4 * n ^ 2) ≤ sbar) :
    IsBestResp (salopProfit (quadT t) sbar n c f) (c + t / n ^ 2) (c + t / n ^ 2) ∧
      salopDemand (quadT t) sbar n (c + t / n ^ 2) (c + t / n ^ 2) = 1 / n ∧
      salopProfit (quadT t) sbar n c f (c + t / n ^ 2) (c + t / n ^ 2) = t / n ^ 3 - f := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := salop_inv_le_half hn
  set p := c + t / n ^ 2 with hp
  have hD : salopDemand (quadT t) sbar n p p = 1 / n := by
    have hr0 : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
    have hr1 : 1 / (2 * (n : ℝ)) ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hnr]; linarith
    rw [salop_demand_eq (quadT_mono ht.le) hn hr0 hr1 ?_ ?_]
    · field_simp
    · rintro s ⟨hs0, hs1⟩
      simp only [quadT]
      have hs2 : s ^ 2 ≤ (1 / (2 * n)) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
      have hs3 : s ^ 2 ≤ (1 / n - s) ^ 2 := by
        have : s ≤ 1 / n - s := by
          have : 1 / (2 * (n : ℝ)) = 1 / n / 2 := by field_simp
          linarith
        exact pow_le_pow_left₀ hs0 this 2
      have e : t * (1 / (2 * n)) ^ 2 = t / (4 * n ^ 2) := by field_simp; ring
      constructor
      · have := mul_le_mul_of_nonneg_left hs2 ht.le; linarith
      · have := mul_le_mul_of_nonneg_left hs3 ht.le; linarith
    · intro s hs' h1 h2
      have := salop_quad_hup (sbar := sbar) (p := p) (q := p) ht hn s hs' h1 h2
      simpa only [sub_self, mul_zero, zero_div, add_zero] using this
  have hP : salopProfit (quadT t) sbar n c f p p = t / n ^ 3 - f := by
    unfold salopProfit; rw [hD, hp]; field_simp; ring
  refine ⟨fun q => ?_, hD, hP⟩
  rw [hP]
  unfold salopProfit
  suffices (q - c) * salopDemand (quadT t) sbar n q p ≤ t / n ^ 3 by linarith
  have hD0 := salopDemand_nonneg (quadT t) sbar n q p
  have htn3 : 0 ≤ t / n ^ 3 := by positivity
  rcases le_or_gt q c with hq | hq
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) hD0
    linarith
  have hup := salop_demand_le (quadT_mono ht.le) hn (salop_quad_hup (sbar := sbar) (p := p)
    (q := q) ht hn)
  rcases le_total (1 / (2 * n) + n * (p - q) / (2 * t)) 0 with hr | hr
  · rw [max_eq_right hr, mul_zero] at hup
    have := mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
    linarith
  rw [max_eq_left hr] at hup
  have h1 := mul_le_mul_of_nonneg_left hup (sub_nonneg.2 hq.le)
  have key : t / n ^ 3 - (q - c) * (2 * (1 / (2 * n) + n * (p - q) / (2 * t))) =
      n / t * (t / n ^ 2 - (q - c)) ^ 2 := by rw [hp]; field_simp; ring
  have : 0 ≤ n / t * (t / n ^ 2 - (q - c)) ^ 2 := by positivity
  linarith

/-- `(x^{1/3})³ = x` for `x ≥ 0`. -/
theorem salop_cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow hx (by norm_num)

/-- `(x³)^{1/3} = x` for `x ≥ 0`. -/
theorem salop_cube_cbrt {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hx (by norm_num)

/-- **Exercise 7.3** (Tirole, p. 284; Answer, p. 301), free entry. With quadratic costs the
per-firm profit is `t/n³ − f`; the zero-profit number of firms is `nᶜ = (t/f)^{1/3}` (the
unique positive root) and `pᶜ = c + t/(nᶜ)² = c + f^{2/3} t^{1/3}`. -/
theorem exercise_7_3_free_entry {c t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → ((c + t / n ^ 2) - c) * (1 / n) - f = t / n ^ 3 - f) ∧
      (∀ n : ℝ, 0 < n → (t / n ^ 3 - f = 0 ↔ n = (t / f) ^ (1 / 3 : ℝ))) ∧
      c + t / ((t / f) ^ (1 / 3 : ℝ)) ^ 2 = c + f ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ) := by
  refine ⟨fun n hn => by field_simp; ring, fun n hn => ?_, ?_⟩
  · rw [sub_eq_zero]
    constructor
    · intro h
      have : n ^ 3 = t / f := by rw [← h]; field_simp
      rw [← this, salop_cube_cbrt hn.le]
    · intro h
      rw [h, salop_cbrt_cube (by positivity)]; field_simp
  · have hA : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
    have hB : 0 < f ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hf _
    have hA3 := salop_cbrt_cube ht.le
    have hB2 : f ^ (2 / 3 : ℝ) = (f ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le]; norm_num
    rw [Real.div_rpow ht.le hf.le, hB2]
    congr 1
    set A := t ^ (1 / 3 : ℝ)
    set B := f ^ (1 / 3 : ℝ)
    rw [← hA3]; field_simp

/-- `∫₀^{1/2n} x² dx = 1/(24n³)`. -/
theorem salop_quad_integral {n : ℝ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1 / (2 * n), x ^ 2) = 1 / (24 * n ^ 3) := by
  rw [integral_pow]
  have := hn.ne'
  simp only [one_div, inv_pow, mul_pow]
  field_simp
  ring

/-- The planner's cost with quadratic transport, `nf + t/(12n²)` (Answer 7.3, p. 301). -/
noncomputable def salopWq (t f n : ℝ) : ℝ := n * f + t / (12 * n ^ 2)

/-- **Exercise 7.3** (Tirole, p. 284; Answer, p. 301), the social optimum. The planner
minimises `nf + 2nt ∫₀^{1/2n} x² dx = nf + t/(12n²)`; the unique minimiser over `n > 0` is
`n* = (t/(6f))^{1/3}`, and `nᶜ = (t/f)^{1/3} > n*`. -/
theorem exercise_7_3_planner {t f : ℝ} (ht : 0 < t) (hf : 0 < f) :
    (∀ n : ℝ, 0 < n → n * f + 2 * n * t * (∫ x in (0 : ℝ)..1 / (2 * n), x ^ 2) =
        salopWq t f n) ∧
      (∀ n : ℝ, 0 < n → salopWq t f ((t / (6 * f)) ^ (1 / 3 : ℝ)) ≤ salopWq t f n) ∧
      (∀ n : ℝ, 0 < n → salopWq t f n = salopWq t f ((t / (6 * f)) ^ (1 / 3 : ℝ)) →
        n = (t / (6 * f)) ^ (1 / 3 : ℝ)) ∧
      (t / (6 * f)) ^ (1 / 3 : ℝ) < (t / f) ^ (1 / 3 : ℝ) := by
  set ns := (t / (6 * f)) ^ (1 / 3 : ℝ) with hns
  have hns0 : 0 < ns := Real.rpow_pos_of_pos (by positivity) _
  have hns3 : ns ^ 3 = t / (6 * f) := salop_cbrt_cube (by positivity)
  have htns : t = 6 * f * ns ^ 3 := by rw [hns3]; field_simp
  have hdiff : ∀ n : ℝ, 0 < n → salopWq t f n - salopWq t f ns =
      f * (n - ns) ^ 2 * (2 * n + ns) / (2 * n ^ 2) := by
    intro n hn; unfold salopWq; rw [htns]; field_simp; ring
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn heq => ?_, ?_⟩
  · rw [salop_quad_integral hn]; unfold salopWq; field_simp; ring
  · have := hdiff n hn
    have : 0 ≤ f * (n - ns) ^ 2 * (2 * n + ns) / (2 * n ^ 2) := by positivity
    linarith
  · have h0 := hdiff n hn
    rw [heq, sub_self, eq_comm, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · nlinarith [pow_eq_zero_iff (n := 2) (a := n - ns) two_ne_zero |>.1 h]
      · linarith
    · have : 0 < 2 * n ^ 2 := by positivity
      linarith
  · exact Real.rpow_lt_rpow (by positivity)
      (div_lt_div_of_pos_left ht hf (by linarith)) (by norm_num)

/-! ### Footnote 7: transport costs `t x^α` (p. 284) -/

/-- The symmetric first-order-condition markup `p − c = 2αt/(2n)^α` with costs `t d^α`: with
local demand `2x`, `pᵢ + t x^α = p + t(1/n − x)^α`, `∂Dᵢ/∂pᵢ = −(2n)^{α−1}/(αt)` at `pᵢ = p`,
and `Dᵢ + (p − c) ∂Dᵢ/∂pᵢ = 0` with `Dᵢ = 1/n`. -/
noncomputable def alphaMarkup (t α n : ℝ) : ℝ := 2 * α * t / (2 * n) ^ α

/-- The planner's cost `nf + t/((α + 1)(2n)^α)` with costs `t d^α`. -/
noncomputable def alphaW (t f α n : ℝ) : ℝ := n * f + t / ((α + 1) * (2 * n) ^ α)

/-- The free-entry number of firms with the markup `alphaMarkup`. -/
noncomputable def alphaNc (t f α : ℝ) : ℝ := (2 * α * t / (2 ^ α * f)) ^ (α + 1)⁻¹

/-- The planner's number of firms with costs `t d^α`. -/
noncomputable def alphaNstar (t f α : ℝ) : ℝ := (α * t / ((α + 1) * 2 ^ α * f)) ^ (α + 1)⁻¹

/-- With `α = 1` the markup is Salop's `t/n`. -/
theorem alpha_markup_one (t n : ℝ) : alphaMarkup t 1 n = t / n := by
  rw [alphaMarkup, Real.rpow_one, mul_one, mul_div_mul_left _ _ two_ne_zero]

/-- With `α = 2` the markup is Exercise 7.3's `t/n²`. -/
theorem alpha_markup_two (t n : ℝ) : alphaMarkup t 2 n = t / n ^ 2 := by
  rw [alphaMarkup, Real.rpow_two, mul_pow]; ring

/-- Weighted AM-GM in the form `α + 1 ≤ αz + (1/z)^α` (`α, z > 0`). -/
theorem salop_amgm {α z : ℝ} (hα : 0 < α) (hz : 0 < z) : α + 1 ≤ α * z + (1 / z) ^ α := by
  have hz' : 0 ≤ (1 / z) ^ α := Real.rpow_nonneg (by positivity) _
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := α / (α + 1)) (w₂ := 1 / (α + 1))
    (p₁ := z) (p₂ := (1 / z) ^ α) (by positivity) (by positivity) hz.le hz' (by field_simp)
  have h1 : z ^ (α / (α + 1)) * ((1 / z) ^ α) ^ (1 / (α + 1)) = 1 := by
    rw [← Real.rpow_mul (by positivity), show α * (1 / (α + 1)) = α / (α + 1) by ring,
      ← Real.mul_rpow hz.le (by positivity), mul_one_div_cancel hz.ne', Real.one_rpow]
  rw [h1] at h
  have h2 : α / (α + 1) * z + 1 / (α + 1) * (1 / z) ^ α = (α * z + (1 / z) ^ α) / (α + 1) := by
    field_simp
  rw [h2, le_div_iff₀ (by positivity), one_mul] at h
  exact h

/-- The reduced-form gross profit `m(n)/n = 2αt/(2^α n^{α+1})`. -/
theorem alpha_gross {t α n : ℝ} (hn : 0 < n) :
    alphaMarkup t α n * (1 / n) = 2 * α * t / (2 ^ α * n ^ (α + 1)) := by
  have h2 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) α
  have hnα := Real.rpow_pos_of_pos hn α
  rw [alphaMarkup, Real.mul_rpow (by norm_num) hn.le, Real.rpow_add_one hn.ne']
  field_simp

/-- **Footnote 7** (Tirole, p. 284; R. Costrell, private communication). With transport costs
`t x^α`, `α > 0`, the market offers too many products. Precisely, with the symmetric
first-order-condition markup `2αt/(2n)^α` (`alphaMarkup`; `t/n` at `α = 1`, `t/n²` at `α = 2`):
the planner's cost is `nf + 2nt ∫₀^{1/2n} x^α dx = nf + t/((α + 1)(2n)^α)`, minimised over
`n > 0` at `n*` (`alphaNstar`); the zero-profit number of firms is `nᶜ` (`alphaNc`, the unique
positive root); `(nᶜ)^{α+1} = 2(α + 1)(n*)^{α+1}`, hence `n* < nᶜ`. The first-order price is
a GLOBAL symmetric equilibrium for `1 ≤ α ≤ 5` (`footnote_7_7_eqm`), not for `α = 7`
(`footnote_7_7_fails`). -/
theorem footnote_7_7 {t f α : ℝ} (ht : 0 < t) (hf : 0 < f) (hα : 0 < α) :
    (∀ n : ℝ, 0 < n → n * f + 2 * n * t * (∫ x in (0 : ℝ)..1 / (2 * n), x ^ α) =
        alphaW t f α n) ∧
      (∀ n : ℝ, 0 < n → (alphaMarkup t α n * (1 / n) - f = 0 ↔ n = alphaNc t f α)) ∧
      (∀ n : ℝ, 0 < n → alphaW t f α (alphaNstar t f α) ≤ alphaW t f α n) ∧
      alphaNc t f α ^ (α + 1) = 2 * (α + 1) * alphaNstar t f α ^ (α + 1) ∧
      alphaNstar t f α < alphaNc t f α := by
  have h2 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) α
  have hα1 : α + 1 ≠ 0 := by linarith
  have hbc : 0 < 2 * α * t / (2 ^ α * f) := by positivity
  have hbs : 0 < α * t / ((α + 1) * 2 ^ α * f) := by positivity
  have hnc : alphaNc t f α ^ (α + 1) = 2 * α * t / (2 ^ α * f) :=
    Real.rpow_inv_rpow hbc.le hα1
  have hns : alphaNstar t f α ^ (α + 1) = α * t / ((α + 1) * 2 ^ α * f) :=
    Real.rpow_inv_rpow hbs.le hα1
  have hns0 : 0 < alphaNstar t f α := Real.rpow_pos_of_pos hbs _
  have hratio : 2 * α * t / (2 ^ α * f) = 2 * (α + 1) * (α * t / ((α + 1) * 2 ^ α * f)) := by
    field_simp
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, by rw [hnc, hns, hratio], ?_⟩
  · have h2n := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * n) α
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow hα1,
      Real.rpow_add_one (by positivity), Real.div_rpow zero_le_one (by positivity),
      Real.one_rpow, alphaW]
    field_simp
    ring
  · rw [alpha_gross hn, sub_eq_zero]
    have hnα := Real.rpow_pos_of_pos hn (α + 1)
    constructor
    · intro h
      have : n ^ (α + 1) = 2 * α * t / (2 ^ α * f) := by rw [← h]; field_simp
      rw [alphaNc, ← this, Real.rpow_rpow_inv hn.le hα1]
    · intro h
      rw [h, hnc]; field_simp
  · set ns := alphaNstar t f α
    have hpow : ns ^ α * ns = α * t / ((α + 1) * 2 ^ α * f) := by
      rw [← Real.rpow_add_one hns0.ne', hns]
    have hnsα := Real.rpow_pos_of_pos hns0 α
    have ht' : t = ns ^ α * ns * ((α + 1) * 2 ^ α * f) / α := by
      rw [hpow]; field_simp
    have hW : ∀ m : ℝ, 0 < m →
        alphaW t f α m = f * ns / α * (α * (m / ns) + (1 / (m / ns)) ^ α) := by
      intro m hm
      have hmα := Real.rpow_pos_of_pos hm α
      rw [one_div_div, Real.div_rpow hns0.le hm.le, alphaW, Real.mul_rpow (by norm_num) hm.le,
        ht']
      field_simp
    rw [hW n hn, hW ns hns0, div_self hns0.ne', div_one, Real.one_rpow, mul_one]
    exact mul_le_mul_of_nonneg_left (salop_amgm hα (div_pos hn hns0)) (by positivity)
  · refine Real.rpow_lt_rpow hbs.le ?_ (by positivity)
    rw [hratio]
    have : (1 : ℝ) < 2 * (α + 1) := by linarith
    nlinarith

/-- Transport cost `t d^α` (footnote 7). -/
noncomputable def powT (t α : ℝ) : ℝ → ℝ := fun d => t * d ^ α

theorem powT_mono {t α : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) : MonotoneOn (powT t α) (Set.Ici 0) :=
  fun _ ha _ _ hab => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα) ht

/-- The polynomial inequality behind raising the price, `α = k + r ∈ [1, 2]`. -/
theorem alpha_poly_up_one {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) :
    (1 - z) * ((1 + z) ^ 1 * (1 + r * z) - (1 - (1 + r) * z)) ≤ 2 * (1 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind raising the price, `α ∈ [2, 3]`. -/
theorem alpha_poly_up_two {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) :
    (1 - z) * ((1 + z) ^ 2 * (1 + r * z) - (1 - (2 + r) * z)) ≤ 2 * (2 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind raising the price, `α ∈ [3, 4]`. -/
theorem alpha_poly_up_three {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - z) * ((1 + z) ^ 3 * (1 + r * z) - (1 - (3 + r) * z)) ≤ 2 * (3 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind raising the price, `α ∈ [4, 5]`. -/
theorem alpha_poly_up_four {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - z) * ((1 + z) ^ 4 * (1 + r * z) - (1 - (4 + r) * z)) ≤ 2 * (4 + r) * z := by
  nlinarith [mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0, mul_nonneg hz0 hz0,
    mul_nonneg (mul_nonneg hz0 hz0) hz0, mul_nonneg (mul_nonneg (mul_nonneg hz0 hz0) hz0) hr0]

/-- The polynomial inequality behind lowering the price, `α = k + r ∈ [1, 2]`. -/
theorem alpha_poly_lo_one {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (1 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (1 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 1 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 2 + r + r ^ 2 + (2 - 2 * r) * z + (r ^ 2 - r) * z ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hz0, mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hz0)
      (sub_nonneg.2 hz1), mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hz0) hr0]
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The polynomial inequality behind lowering the price, `α ∈ [2, 3]`. -/
theorem alpha_poly_lo_two {z r : ℝ} (hz0 : 0 ≤ z) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (2 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (2 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 2 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 4 + r + r ^ 2 + (4 - 3 * r + r ^ 2) * z + (r + r ^ 2) * z ^ 2 +
      (r - r ^ 2) * z ^ 3 := by
    have h1 : 0 ≤ (r - r ^ 2) * z ^ 3 := mul_nonneg (by nlinarith) (by positivity)
    have h2 : 0 ≤ (4 - 3 * r + r ^ 2) * z := mul_nonneg (by nlinarith) hz0
    have h3 : 0 ≤ (r + r ^ 2) * z ^ 2 := by positivity
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The polynomial inequality behind lowering the price, `α ∈ [3, 4]`. -/
theorem alpha_poly_lo_three {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (3 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (3 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 3 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 6 + r + r ^ 2 + (8 - 2 * r + 2 * r ^ 2) * z + (4 + 4 * r) * z ^ 2 +
      (2 - 2 * r ^ 2) * z ^ 3 + (r ^ 2 - r) * z ^ 4 := by
    have h1 : 0 ≤ (1 - r) * (2 + 2 * r - r * z) * z ^ 3 :=
      mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    have h2 : 0 ≤ (8 - 2 * r + 2 * r ^ 2) * z := mul_nonneg (by nlinarith) hz0
    have h3 : 0 ≤ (4 + 4 * r) * z ^ 2 := by positivity
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The polynomial inequality behind lowering the price, `α ∈ [4, 5]`. -/
theorem alpha_poly_lo_four {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * (4 + r) * z * (1 + (1 - r) * z) ≤
      (1 + z) * ((1 + z) ^ (4 + 1) - (1 + (1 - r) * z) * (1 - z) ^ 4 * (1 - r * z)) := by
  simp only [Nat.reduceAdd]
  have hQ : 0 ≤ 8 + r + r ^ 2 + (16 + r + 3 * r ^ 2) * z + (16 + 6 * r - 2 * r ^ 2) * z ^ 2 +
      (8 - 4 * r - 2 * r ^ 2) * z ^ 3 + (3 * r ^ 2 - r) * z ^ 4 + (r - r ^ 2) * z ^ 5 := by
    have h1 : 0 ≤ (r - r ^ 2) * z ^ 5 := mul_nonneg (by nlinarith) (by positivity)
    have h2 : 0 ≤ (16 + r + 3 * r ^ 2) * z := mul_nonneg (by nlinarith) hz0
    have h3 : 0 ≤ (16 + 6 * r - 2 * r ^ 2) * z ^ 2 := mul_nonneg (by nlinarith) (by positivity)
    have h4 : 0 ≤ (8 - 4 * r - 2 * r ^ 2 - 1) * z ^ 3 := mul_nonneg (by nlinarith) (by positivity)
    have h5 : 0 ≤ (1 + 3 * r ^ 2 - r) * z ^ 4 := mul_nonneg (by nlinarith) (by positivity)
    have h6 : z ^ 4 ≤ z ^ 3 := pow_le_pow_of_le_one hz0 hz1 (by norm_num)
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg z) hQ]

/-- The normalised deviation inequality `v(2α − v^α + |v − 2|^α) ≤ 2α` (`v ≥ 0` is a demand
radius in units of `1/(2n)`) for `α ∈ [k, k + 1]`, `k ≥ 1`, given the two polynomial
inequalities for that `k` (obtained from Bernoulli's inequality on both sides of `α`). -/
theorem alpha_key_of {α v : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkα : (k : ℝ) ≤ α) (hαk : α ≤ k + 1)
    (hup : ∀ z r : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ r → r ≤ 1 →
      (1 - z) * ((1 + z) ^ k * (1 + r * z) - (1 - (k + r) * z)) ≤ 2 * (k + r) * z)
    (hlo : ∀ z r : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ r → r ≤ 1 →
      2 * (k + r) * z * (1 + (1 - r) * z) ≤
        (1 + z) * ((1 + z) ^ (k + 1) - (1 + (1 - r) * z) * (1 - z) ^ k * (1 - r * z)))
    (hv : 0 ≤ v) : v * (2 * α - v ^ α + |v - 2| ^ α) ≤ 2 * α := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ α := hk1.trans hkα
  have hαr : α = k + (α - k) := by ring
  have hr0 : 0 ≤ α - k := by linarith
  have hr1 : α - k ≤ 1 := by linarith
  rcases le_total 2 v with hv2 | hv2
  · have hvpos : 0 < v := by linarith
    rw [abs_of_nonneg (by linarith)]
    have hx0 : 0 ≤ 1 - 2 / v := by rw [sub_nonneg, div_le_one hvpos]; linarith
    have hx1 : 1 - 2 / v ≤ 1 := by
      have : 0 ≤ 2 / v := by positivity
      linarith
    have hsplit : v - 2 = v * (1 - 2 / v) := by field_simp
    have hle : (v - 2) ^ α ≤ v ^ α * (1 - 2 / v) := by
      rw [hsplit, Real.mul_rpow hvpos.le hx0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hx0 hx1 h1) (by positivity)
    have hb := one_add_mul_self_le_rpow_one_add (s := v - 1) (by linarith) h1
    rw [add_sub_cancel] at hb
    have h3 : v * (v - 2) ^ α ≤ v ^ α * (v - 2) := by
      have := mul_le_mul_of_nonneg_left hle hvpos.le
      have e : v * (v ^ α * (1 - 2 / v)) = v ^ α * (v - 2) := by field_simp
      linarith
    nlinarith
  rw [abs_of_nonpos (by linarith), neg_sub]
  rcases le_total 1 v with hv1 | hv1
  · obtain ⟨z, rfl⟩ : ∃ z, v = 1 + z := ⟨v - 1, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 := by linarith
    rw [show 2 - (1 + z) = 1 - z by ring]
    have hzp : 0 < 1 + z := by linarith
    have hsz : 0 < 1 + (1 - (α - k)) * z := by nlinarith
    have hB3 : (1 + z) ^ (k + 1) ≤ (1 + z) ^ α * (1 + (1 - (α - k)) * z) := by
      have e : (((k + 1 : ℕ) : ℝ)) = α + (1 - (α - k)) := by push_cast; ring
      rw [← Real.rpow_natCast, e, Real.rpow_add hzp]
      exact mul_le_mul_of_nonneg_left
        (rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith))
        (Real.rpow_nonneg hzp.le _)
    have hB4 : (1 - z) ^ α ≤ (1 - z) ^ k * (1 - (α - k) * z) := by
      have hb := rpow_one_add_le_one_add_mul_self (s := -z) (by linarith) hr0 hr1
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
      rw [hαr, Real.rpow_add_of_nonneg (by linarith) (by positivity) hr0, Real.rpow_natCast,
        show (k : ℝ) + (α - k) - k = α - k by ring]
      exact mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)
    have hl := hlo z (α - k) hz0 hz1 hr0 hr1
    rw [← hαr] at hl
    have i1 := mul_le_mul_of_nonneg_left hB3 hzp.le
    have i2 := mul_le_mul_of_nonneg_left hB4 (by positivity : 0 ≤ (1 + z) * (1 + (1 - (α - k)) * z))
    have hmain : 2 * α * z * (1 + (1 - (α - k)) * z) ≤
        (1 + z) * ((1 + z) ^ α - (1 - z) ^ α) * (1 + (1 - (α - k)) * z) := by nlinarith
    have := le_of_mul_le_mul_right hmain hsz
    nlinarith
  · obtain ⟨z, rfl⟩ : ∃ z, v = 1 - z := ⟨1 - v, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 := by linarith
    rw [show 2 - (1 - z) = 1 + z by ring]
    have hzp : 0 < 1 + z := by linarith
    have hB1 : (1 + z) ^ α ≤ (1 + z) ^ k * (1 + (α - k) * z) := by
      rw [hαr, Real.rpow_add hzp, Real.rpow_natCast, show (k : ℝ) + (α - k) - k = α - k by ring]
      exact mul_le_mul_of_nonneg_left
        (rpow_one_add_le_one_add_mul_self (by linarith) hr0 hr1) (pow_nonneg hzp.le _)
    have hB2 := one_add_mul_self_le_rpow_one_add (s := -z) (by linarith) h1
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hB2
    have hu := hup z (α - k) hz0 hz1 hr0 hr1
    rw [← hαr] at hu
    have i1 := mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ 1 - z)
    have i2 := mul_le_mul_of_nonneg_left hB2 (by linarith : (0 : ℝ) ≤ 1 - z)
    nlinarith

/-- The normalised deviation inequality for `α ∈ [1, 5]`. -/
theorem alpha_key {α v : ℝ} (h1 : 1 ≤ α) (h5 : α ≤ 5) (hv : 0 ≤ v) :
    v * (2 * α - v ^ α + |v - 2| ^ α) ≤ 2 * α := by
  rcases le_total α 2 with h2 | h2
  · exact alpha_key_of (k := 1) le_rfl (by norm_num; linarith) (by norm_num; linarith)
      (fun z r hz0 _ hr0 _ => by push_cast; exact alpha_poly_up_one hz0 hr0)
      (fun z r hz0 hz1 hr0 hr1 => by push_cast; exact alpha_poly_lo_one hz0 hz1 hr0 hr1) hv
  rcases le_total α 3 with h3 | h3
  · exact alpha_key_of (k := 2) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
      (fun z r hz0 _ hr0 _ => by push_cast; exact alpha_poly_up_two hz0 hr0)
      (fun z r hz0 _ hr0 hr1 => by push_cast; exact alpha_poly_lo_two hz0 hr0 hr1) hv
  rcases le_total α 4 with h4 | h4
  · exact alpha_key_of (k := 3) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
      (fun z r hz0 _ hr0 hr1 => by push_cast; exact alpha_poly_up_three hz0 hr0 hr1)
      (fun z r hz0 hz1 hr0 hr1 => by push_cast; exact alpha_poly_lo_three hz0 hz1 hr0 hr1) hv
  exact alpha_key_of (k := 4) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    (fun z r hz0 _ hr0 hr1 => by push_cast; exact alpha_poly_up_four hz0 hr0 hr1)
    (fun z r hz0 hz1 hr0 hr1 => by push_cast; exact alpha_poly_lo_four hz0 hz1 hr0 hr1) hv

/-- `alphaMarkup` in terms of the half-spacing `h = 1/(2n)`: `2αt/(2n)^α = 2αt h^α`. -/
theorem alpha_markup_half {t α n : ℝ} (hn : 0 < n) :
    alphaMarkup t α n = 2 * α * t * (1 / (2 * n)) ^ α := by
  rw [alphaMarkup, one_div, Real.inv_rpow (by positivity)]
  have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * n) α
  field_simp

/-- **Footnote 7** (Tirole, p. 284), the price equilibrium. With transport costs `t d^α`,
`1 ≤ α ≤ 5`, and `n ≥ 2` equally spaced firms, the first-order-condition price
`c + 2αt/(2n)^α` (`alphaMarkup`) is a GLOBAL best response of firm `i` to all rivals charging
it whenever the market is covered (`c + 2αt/(2n)^α + t(1/(2n))^α ≤ s̄`); demand is `1/n` and
profit `2αt/(2n)^α · (1/n) − f`. Every deviation (raising the price, undercutting a
neighbour's whole turf) is allowed. For large `α` this fails: `footnote_7_7_fails`. -/
theorem footnote_7_7_eqm {t c f sbar α : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) (h1 : 1 ≤ α)
    (h5 : α ≤ 5) (hs : c + alphaMarkup t α n + t * (1 / (2 * n)) ^ α ≤ sbar) :
    IsBestResp (salopProfit (powT t α) sbar n c f) (c + alphaMarkup t α n)
        (c + alphaMarkup t α n) ∧
      salopDemand (powT t α) sbar n (c + alphaMarkup t α n) (c + alphaMarkup t α n) = 1 / n ∧
      salopProfit (powT t α) sbar n c f (c + alphaMarkup t α n) (c + alphaMarkup t α n) =
        alphaMarkup t α n * (1 / n) - f := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hα0 : 0 < α := by linarith
  set h : ℝ := 1 / (2 * n) with hh
  have hpos : 0 < h := by positivity
  have hL : (1 : ℝ) / n = 2 * h := by rw [hh]; field_simp
  set m := alphaMarkup t α n with hmdef
  have hm : m = 2 * α * t * h ^ α := alpha_markup_half hnr
  have hhα := Real.rpow_pos_of_pos hpos α
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hmono := powT_mono ht.le hα0.le
  -- the key inequality in distance form
  have hkey : ∀ s : ℝ, 0 ≤ s →
      2 * s * (m - t * s ^ α + t * |s - 1 / n| ^ α) ≤ m * (1 / n) := by
    intro s hs0
    have hv : 0 ≤ s / h := div_nonneg hs0 hpos.le
    have hk := alpha_key h1 h5 hv
    have es : s ^ α = h ^ α * (s / h) ^ α := by
      rw [← Real.mul_rpow hpos.le hv, mul_div_cancel₀ _ hpos.ne']
    have ea : |s - 1 / n| ^ α = h ^ α * |s / h - 2| ^ α := by
      rw [← Real.mul_rpow hpos.le (abs_nonneg _), ← abs_of_pos hpos, ← abs_mul,
        abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne', hL]
      ring_nf
    have hc : 0 ≤ 2 * t * h ^ α * h := by positivity
    have := mul_le_mul_of_nonneg_left hk hc
    rw [es, ea, hm, hL]
    have e1 : 2 * t * h ^ α * h * (s / h * (2 * α - (s / h) ^ α + |s / h - 2| ^ α)) =
        2 * s * (2 * α * t * h ^ α - t * (h ^ α * (s / h) ^ α) +
          t * (h ^ α * |s / h - 2| ^ α)) := by field_simp
    rw [← e1]
    linarith
  -- the equilibrium demand
  have hD : salopDemand (powT t α) sbar n (c + m) (c + m) = 1 / n := by
    rw [hL]
    refine salop_demand_eq hmono hn hpos.le (by rw [hL]; linarith) ?_ ?_
    · rintro s ⟨hs0, hs1⟩
      simp only [powT]
      constructor
      · have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0 hs1 hα0.le) ht.le
        linarith
      · have := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs0 (show s ≤ 1 / n - s by rw [hL]; linarith) hα0.le) ht.le
        linarith
    · intro s ⟨hs0, _⟩ _ hpref
      by_contra hlt'
      have hlt := lt_of_not_ge hlt'
      have habs : |s - 1 / n| < s := abs_lt.2 ⟨by rw [hL]; linarith, by rw [hL]; linarith⟩
      have := Real.rpow_lt_rpow (abs_nonneg _) habs hα0
      simp only [powT] at hpref
      nlinarith
  have hP : salopProfit (powT t α) sbar n c f (c + m) (c + m) = m * (1 / n) - f := by
    unfold salopProfit; rw [hD]; ring
  refine ⟨fun q => ?_, hD, hP⟩
  rw [hP]
  unfold salopProfit
  suffices (q - c) * salopDemand (powT t α) sbar n q (c + m) ≤ m * (1 / n) by linarith
  have hD0 := salopDemand_nonneg (powT t α) sbar n q (c + m)
  rcases le_or_gt q c with hq | hq
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hq) hD0
    have : 0 ≤ m * (1 / n) := by positivity
    linarith
  have hqc : 0 < q - c := sub_pos.2 hq
  have hup := salop_demand_le hmono hn (q := q) (p := c + m) (sbar := sbar)
    (r := m * (1 / n) / (2 * (q - c))) (by
      intro s ⟨hs0, _⟩ _ hpref
      simp only [powT] at hpref
      rw [le_div_iff₀ (by positivity)]
      have := hkey s hs0
      have : 2 * s * (q - c) ≤ 2 * s * (m - t * s ^ α + t * |s - 1 / n| ^ α) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
  rw [max_eq_left (by positivity)] at hup
  calc (q - c) * salopDemand (powT t α) sbar n q (c + m)
      ≤ (q - c) * (2 * (m * (1 / n) / (2 * (q - c)))) :=
        mul_le_mul_of_nonneg_left hup hqc.le
    _ = m * (1 / n) := by field_simp

/-- **Footnote 7** (Tirole, p. 284), counterexample. The first-order-condition price is NOT an
equilibrium for every `α ≥ 1`: with `α = 7`, `n = 2`, `t = 1`, `c = f = 0`, `s̄ = 1` (the market
is covered), firm `i` gains by raising its price by `1/500` and keeping the consumers within
`1/12` of it (profit at least `(m + 1/500)/6` against at most `m/2`, `m = 14/4⁷`). -/
theorem footnote_7_7_fails :
    0 + alphaMarkup 1 7 2 + 1 * (1 / (2 * 2)) ^ (7 : ℝ) ≤ 1 ∧
      ¬ IsBestResp (salopProfit (powT 1 7) 1 2 0 0) (0 + alphaMarkup 1 7 2)
        (0 + alphaMarkup 1 7 2) := by
  have e7 : ∀ x : ℝ, x ^ (7 : ℝ) = x ^ 7 := fun x => by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hm : alphaMarkup 1 7 2 = 14 / 4 ^ 7 := by rw [alphaMarkup, e7]; norm_num
  refine ⟨by rw [hm, e7]; norm_num, fun hbr => ?_⟩
  have hmono := powT_mono (t := 1) (α := 7) zero_le_one (by norm_num)
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  set p := 0 + alphaMarkup 1 7 2 with hp
  have hp' : p = 14 / 4 ^ 7 := by rw [hp, hm, zero_add]
  -- the equilibrium demand is at most `1/2`
  have hDp : salopDemand (powT 1 7) 1 2 p p ≤ 1 / 2 := by
    have := salop_demand_le hmono h2 (q := p) (p := p) (sbar := 1) (r := 1 / 4) (by
      intro s ⟨hs0, _⟩ _ hpref
      by_contra hlt'
      have hlt := lt_of_not_ge hlt'
      have habs : |s - 1 / ((2 : ℕ) : ℝ)| < s := abs_lt.2 ⟨by norm_num; linarith, by
        norm_num⟩
      have := pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num : (7 : ℕ) ≠ 0)
      simp only [powT, e7, one_mul] at hpref
      linarith)
    rw [max_eq_left (by norm_num)] at this
    linarith
  -- the deviation `q = p + 1/500` keeps demand at least `1/6`
  have hDq : 2 * (1 / 12) ≤ salopDemand (powT 1 7) 1 2 (p + 1 / 500) p := by
    refine salop_demand_ge hmono h2 (by norm_num) (by norm_num) ?_
    rintro s ⟨hs0, hs1⟩
    simp only [powT, e7, one_mul]
    have hs7 : s ^ 7 ≤ (1 / 12) ^ 7 := pow_le_pow_left₀ hs0 hs1 7
    have hr7 : (5 / 12 : ℝ) ^ 7 ≤ (1 / ((2 : ℕ) : ℝ) - s) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 7
    rw [hp']
    constructor <;> norm_num at hs7 hr7 ⊢ <;> linarith
  have := hbr (p + 1 / 500)
  unfold salopProfit at this
  have hp0 : 0 ≤ p := by rw [hp']; norm_num
  have h3 : (p - 0) * salopDemand (powT 1 7) 1 2 p p ≤ p / 2 := by
    have := mul_le_mul_of_nonneg_left hDp hp0
    linarith
  have h4 : (p + 1 / 500 - 0) * (2 * (1 / 12)) ≤
      (p + 1 / 500 - 0) * salopDemand (powT 1 7) 1 2 (p + 1 / 500) p :=
    mul_le_mul_of_nonneg_left hDq (by linarith)
  rw [hp'] at h3 h4 this
  norm_num at h3 h4 this
  linarith

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The circular city: the kinked equilibrium (Exercise 7.4)

Tirole, *The Theory of Industrial Organization*, §7.1.2.1, Exercise 7.4, p. 285 (Answer, p. 301:
"See Salop 1979"), in the model of `TIOProductDifferentiation.CircularCity`.

When `f ≥ f̄ = 4(s̄ − c)²/(9t)` the competitive Salop equilibrium of §7.1.2.1 no longer covers
the market. The exercise asks for an equilibrium in which firms charge `p̄ = s̄ − t/(2n)`, the
price at which the consumer halfway between two firms is just indifferent between buying and
not buying.

* `exercise_7_4_a`: the residual demand of firm `i` when its rivals charge `p̄`: competitive
  branch `(p̄ + t/n − pᵢ)/t`, local-monopoly branch `2(s̄ − pᵢ)/t`, zero above `s̄`.
* `exercise_7_4_b`: the kink at `p̄`: one-sided derivatives `−1/t` and `−2/t`.
* `exercise_7_4_c`: the isoprofit/demand picture's content: `p̄` is a (global) best response
  iff `t/(2n) ≤ p̄ − c ≤ t/n`.
* `exercise_7_4`: with free entry (zero profit), `f ≥ f̄` and `n ≥ t/(s̄ − c)` the kinked
  price is an equilibrium with zero profit and every consumer served; `exercise_7_4_instance`.
* `exercise_7_4_d`: `nᶜ`, `pᶜ` as functions of `f` and `t` (real `n`), and uniqueness.
* `exercise_7_4_e`: the "counterintuitive" comparative statics: `pᶜ` falls with `f` and with
  `t`, and `nᶜ` falls with `t` (contrast `claim_7_1_m`). The explanation is verbal.

Departures (see `docs/corrections.md`): "small enough that the market remains covered" is pinned
down as `f ≤ (s̄ − c)²/(2t)` together with the larger zero-profit root `n ≥ t/(s̄ − c)`; the
isoprofit curve (graphical) is replaced by the best-response characterisation.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-- The kinked price `p̄ = s̄ − t/(2n)` (Tirole, Exercise 7.4, p. 285). -/
noncomputable def kinkPrice (sbar t : ℝ) (n : ℕ) : ℝ := sbar - t / (2 * n)

/-- **Exercise 7.4** (Tirole, p. 285), residual demand. When the other firms charge
`p̄ = s̄ − t/(2n)`, firm `i`'s demand `Dᵢ(pᵢ | p₋ᵢ)` is `(p̄ + t/n − pᵢ)/t` for
`p̄ − t/n < pᵢ ≤ p̄` (it competes with its neighbours), `2(s̄ − pᵢ)/t` for `p̄ ≤ pᵢ ≤ s̄`
(local monopoly: the marginal consumers drop out of the market rather than switch), and `0`
for `pᵢ ≥ s̄`. -/
theorem exercise_7_4_a {t sbar q : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    (kinkPrice sbar t n - t / n < q → q ≤ kinkPrice sbar t n →
      salopDemand (linT t) sbar n q (kinkPrice sbar t n) =
        (kinkPrice sbar t n + t / n - q) / t) ∧
    (kinkPrice sbar t n ≤ q → q ≤ sbar →
      salopDemand (linT t) sbar n q (kinkPrice sbar t n) = 2 * (sbar - q) / t) ∧
    (sbar ≤ q → salopDemand (linT t) sbar n q (kinkPrice sbar t n) = 0) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < t / (2 * n) := by positivity
  have hta : t / n = 2 * (t / (2 * n)) := by field_simp
  have h1n : (1 : ℝ) / n = 2 * (t / (2 * n)) / t := by field_simp
  unfold kinkPrice
  refine ⟨fun h1 h2 => claim_7_1_k_demand ht hn h1 (by linarith) (by linarith),
    fun h1 h2 => ?_, fun h1 => ?_⟩
  · have hr0 : 0 ≤ (sbar - q) / t := div_nonneg (by linarith) ht.le
    have hr1 : (sbar - q) / t ≤ 1 / n := by
      rw [h1n]; exact div_le_div_of_nonneg_right (by linarith) ht.le
    have htr : t * ((sbar - q) / t) = sbar - q := by field_simp
    rw [salop_demand_eq (linT_mono ht.le) hn hr0 hr1 ?_ ?_]
    · ring
    · rintro s ⟨_, hs1⟩
      have := mul_le_mul_of_nonneg_left hs1 ht.le
      simp only [linT]
      have : t * (1 / n - s) = t / n - t * s := by ring
      constructor <;> linarith
    · intro s _ hs _
      simp only [linT] at hs
      rw [le_div_iff₀ ht]; linarith
  · have hup := salop_demand_le (linT_mono ht.le) hn (q := q) (p := sbar - t / (2 * n))
      (sbar := sbar) (r := (sbar - q) / t) (fun s _ hs _ => by
        simp only [linT] at hs; rw [le_div_iff₀ ht]; linarith)
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le), mul_zero] at hup
    exact le_antisymm hup (salopDemand_nonneg _ _ _ _ _)

/-- **Exercise 7.4** (Tirole, p. 285), the kink. The residual demand is continuous at
`p̄ = s̄ − t/(2n)` with value `1/n`, has left derivative `−1/t` and right derivative `−2/t`
there: it is kinked (steeper above `p̄`). -/
theorem exercise_7_4_b {t sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    salopDemand (linT t) sbar n (kinkPrice sbar t n) (kinkPrice sbar t n) = 1 / n ∧
      HasDerivWithinAt (fun q => salopDemand (linT t) sbar n q (kinkPrice sbar t n)) (-1 / t)
        (Set.Iic (kinkPrice sbar t n)) (kinkPrice sbar t n) ∧
      HasDerivWithinAt (fun q => salopDemand (linT t) sbar n q (kinkPrice sbar t n)) (-2 / t)
        (Set.Ici (kinkPrice sbar t n)) (kinkPrice sbar t n) ∧
      (-2 / t < -1 / t) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t / n := by positivity
  have ha : 0 < t / (2 * n) := by positivity
  set pb := kinkPrice sbar t n with hpb
  have hpbs : pb < sbar := by rw [hpb, kinkPrice]; linarith
  have hA := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).1
  have hB := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).2.1
  have hD : salopDemand (linT t) sbar n pb pb = 1 / n := by
    rw [hA pb (by linarith) le_rfl]; field_simp; ring
  refine ⟨hD, ?_, ?_, by rw [div_lt_div_iff_of_pos_right ht]; norm_num⟩
  · have hg : HasDerivAt (fun q => (pb + t / n - q) / t) (-1 / t) pb :=
      ((hasDerivAt_id' pb).const_sub (pb + t / n)).div_const t
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hD]; field_simp; ring)
    filter_upwards [Ioc_mem_nhdsLE (show pb - t / n < pb by linarith)] with q hq
    exact hA q hq.1 hq.2
  · have hg : HasDerivAt (fun q => 2 * (sbar - q) / t) (-2 / t) pb := by
      have := (((hasDerivAt_id' pb).const_sub sbar).const_mul 2).div_const t
      convert this using 1; ring
    refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE hpbs] with q hq
      exact hB q hq.1 hq.2.le
    · rw [hD, hpb, kinkPrice]; field_simp; ring

/-- A best response at `p̄` gives the profit comparison with any deviation `q`. -/
theorem kink_br_ineq {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (h : IsBestResp (salopProfit (linT t) sbar n c f) (kinkPrice sbar t n)
      (kinkPrice sbar t n)) (q : ℝ) :
    (q - c) * salopDemand (linT t) sbar n q (kinkPrice sbar t n) ≤
      (kinkPrice sbar t n - c) * (1 / n) := by
  have hq := h q
  unfold salopProfit at hq
  rw [(exercise_7_4_b (sbar := sbar) ht hn).1] at hq
  linarith

/-- **Exercise 7.4** (Tirole, p. 285), best response at the kink. (The exercise asks to draw
the isoprofit curve in the `(Dᵢ, pᵢ)` space; its content is that the isoprofit curve through
the kink stays above the residual demand curve.) Precisely: `p̄ = s̄ − t/(2n)` is a global best
response of firm `i` to rivals charging `p̄` iff `t/(2n) ≤ p̄ − c ≤ t/n`, i.e. iff the left
derivative of profit at the kink is `≥ 0` and the right derivative `≤ 0`. -/
theorem exercise_7_4_c {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) :
    IsBestResp (salopProfit (linT t) sbar n c f) (kinkPrice sbar t n) (kinkPrice sbar t n) ↔
      t / (2 * n) ≤ kinkPrice sbar t n - c ∧ kinkPrice sbar t n - c ≤ t / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < t / (2 * n) := by positivity
  have hta : t / n = 2 * (t / (2 * n)) := by field_simp
  have h1n : (1 : ℝ) / n = 2 * (t / (2 * n)) / t := by field_simp
  have hA := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).1
  have hB := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).2.1
  have hC := fun q => (exercise_7_4_a (sbar := sbar) (q := q) ht hn).2.2
  have hsb : sbar = kinkPrice sbar t n + t / (2 * n) := by rw [kinkPrice]; ring
  set pb := kinkPrice sbar t n
  set a := t / (2 * n)
  -- the competitive and monopoly branches, multiplied by `t`
  have brA : ∀ q, pb - t / n < q → q ≤ pb →
      ((q - c) * salopDemand (linT t) sbar n q pb ≤ (pb - c) * (1 / n) ↔
        (q - c) * (pb + 2 * a - q) ≤ (pb - c) * (2 * a)) := by
    intro q h1 h2
    rw [hA q h1 h2, h1n, hta,
      show (q - c) * ((pb + 2 * a - q) / t) = (q - c) * (pb + 2 * a - q) / t by ring,
      show (pb - c) * (2 * a / t) = (pb - c) * (2 * a) / t by ring,
      div_le_div_iff_of_pos_right ht]
  have brB : ∀ q, pb ≤ q → q ≤ sbar →
      ((q - c) * salopDemand (linT t) sbar n q pb ≤ (pb - c) * (1 / n) ↔
        (q - c) * (pb + a - q) ≤ (pb - c) * a) := by
    intro q h1 h2
    rw [hB q h1 h2, h1n,
      show (q - c) * (2 * (sbar - q) / t) = (q - c) * (2 * (sbar - q)) / t by ring,
      show (pb - c) * (2 * a / t) = (pb - c) * (2 * a) / t by ring,
      div_le_div_iff_of_pos_right ht, hsb]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hbr := kink_br_ineq ht hn h
    by_contra hcon
    rcases not_and_or.1 hcon with h1 | h1
    · push Not at h1
      set δ := min ((a - (pb - c)) / 2) a
      have hδ0 : 0 < δ := lt_min (by linarith) ha
      have hδ1 : δ ≤ (a - (pb - c)) / 2 := min_le_left _ _
      have hδ2 : δ ≤ a := min_le_right _ _
      have := (brB (pb + δ) (by linarith) (by linarith)).1 (hbr (pb + δ))
      nlinarith
    · push Not at h1
      set δ := min ((pb - c - 2 * a) / 2) a
      have hδ0 : 0 < δ := lt_min (by linarith) ha
      have hδ1 : δ ≤ (pb - c - 2 * a) / 2 := min_le_left _ _
      have hδ2 : δ ≤ a := min_le_right _ _
      have := (brA (pb - δ) (by linarith) (by linarith)).1 (hbr (pb - δ))
      nlinarith
  · rintro ⟨h1, h2⟩ q
    unfold salopProfit
    rw [(exercise_7_4_b (sbar := sbar) ht hn).1]
    suffices (q - c) * salopDemand (linT t) sbar n q pb ≤ (pb - c) * (1 / n) by linarith
    have hD0 := salopDemand_nonneg (linT t) sbar n q pb
    have hR : 0 ≤ (pb - c) * (1 / n) := mul_nonneg (by linarith) (by positivity)
    rcases le_or_gt q (pb - t / n) with hq | hq
    · have := mul_nonpos_of_nonpos_of_nonneg (show q - c ≤ 0 by linarith) hD0
      linarith
    rcases le_or_gt q pb with hq' | hq'
    · rw [brA q hq hq']
      nlinarith [mul_nonneg (sub_nonneg.2 hq') (show 0 ≤ 2 * a - (pb - c) + (pb - q) by linarith)]
    rcases le_or_gt q sbar with hq'' | hq''
    · rw [brB q hq'.le hq'']
      nlinarith [mul_nonneg (sub_nonneg.2 hq'.le) (show 0 ≤ pb - c - a + (q - pb) by linarith)]
    · rw [hC q hq''.le, mul_zero]; exact hR

/-- **Exercise 7.4** (Tirole, p. 285). If `f ≥ f̄ = 4(s̄ − c)²/(9t)` but `f` is small enough
that the market remains covered, there is a free-entry equilibrium in which firms charge
`p = s̄ − t/(2n)`. Precisely: with `n ≥ 2` firms, `n ≥ t/(s̄ − c)` (the larger zero-profit
root) and zero profit `(p̄ − c)/n = f`, the kinked price is a symmetric (global) equilibrium,
every firm serves `1/n` (the market is covered, the halfway consumer being indifferent) and
profit is zero. -/
theorem exercise_7_4 {t c f sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) (hc : c < sbar)
    (hf : 4 / (9 * t) * (sbar - c) ^ 2 ≤ f) (hnt : t / (sbar - c) ≤ n)
    (hzero : (kinkPrice sbar t n - c) * (1 / n) = f) :
    IsBestResp (salopProfit (linT t) sbar n c f) (kinkPrice sbar t n) (kinkPrice sbar t n) ∧
      salopDemand (linT t) sbar n (kinkPrice sbar t n) (kinkPrice sbar t n) = 1 / n ∧
      salopProfit (linT t) sbar n c f (kinkPrice sbar t n) (kinkPrice sbar t n) = 0 ∧
      kinkPrice sbar t n + linT t (1 / (2 * n)) = sbar := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD := (exercise_7_4_b (sbar := sbar) ht hn).1
  refine ⟨(exercise_7_4_c ht hn).2 ?_, hD, by unfold salopProfit; rw [hD, hzero]; ring,
    by unfold kinkPrice linT; field_simp; ring⟩
  -- with `u = 1/n` and `x = s̄ − c`: `f = xu − tu²/2`, `tu ≤ x`
  set x := sbar - c with hx
  have hx0 : 0 < x := by linarith
  set u := (1 : ℝ) / n with hu
  have hu0 : 0 < u := by positivity
  have hkp : kinkPrice sbar t n - c = x - t * u / 2 := by
    rw [kinkPrice, hx, hu]; field_simp; ring
  have htu : t * u ≤ x := by
    rw [div_le_iff₀ hx0] at hnt
    rw [hu, mul_one_div, div_le_iff₀ hnr]; linarith
  have hf' : f = x * u - t * u ^ 2 / 2 := by rw [← hzero, hkp]; ring
  have h2 : t / (2 * n) = t * u / 2 := by rw [hu]; field_simp
  have h3 : t / n = t * u := by rw [hu]; field_simp
  rw [hkp, h2, h3]
  refine ⟨by linarith, ?_⟩
  by_contra hcon
  push Not at hcon
  -- then `u < 2x/(3t)` and `f < f̄`
  have hf2 : 4 / (9 * t) * x ^ 2 * (9 * t) = 4 * x ^ 2 := by field_simp
  have key : f * (9 * t) - 4 * x ^ 2 = -(9 / 2) * (t * u - 2 / 3 * x) * (t * u - 4 / 3 * x) := by
    rw [hf']; ring
  have : f * (9 * t) - 4 * x ^ 2 < 0 := by
    rw [key]; nlinarith
  have : 4 / (9 * t) * x ^ 2 * (9 * t) ≤ f * (9 * t) :=
    mul_le_mul_of_nonneg_right hf (by positivity)
  linarith

/-- The hypotheses of `exercise_7_4` hold at `t = 1`, `s̄ = 1/2`, `c = 0`, `n = 2`,
`f = 1/8` (where `f̄ = 1/9`). -/
theorem exercise_7_4_instance :
    IsBestResp (salopProfit (linT 1) (1 / 2) 2 0 (1 / 8)) (kinkPrice (1 / 2) 1 2)
      (kinkPrice (1 / 2) 1 2) := by
  refine (exercise_7_4 (c := 0) one_pos le_rfl (by norm_num) ?_ ?_ ?_).1 <;>
    norm_num [kinkPrice]

/-- The kinked free-entry number of firms `nᶜ = ((s̄ − c) + √((s̄ − c)² − 2tf))/(2f)`. -/
noncomputable def kinkNc (sbar c t f : ℝ) : ℝ :=
  ((sbar - c) + √((sbar - c) ^ 2 - 2 * t * f)) / (2 * f)

/-- The kinked free-entry price `pᶜ = (s̄ + c)/2 + √((s̄ − c)² − 2tf)/2`. -/
noncomputable def kinkPc (sbar c t f : ℝ) : ℝ :=
  (sbar + c) / 2 + √((sbar - c) ^ 2 - 2 * t * f) / 2

/-- **Exercise 7.4** (Tirole, p. 285), `nᶜ` and `pᶜ` as functions of `f` and `t` (`n` real).
For `0 < f ≤ (s̄ − c)²/(2t)`: `pᶜ = s̄ − t/(2nᶜ)`, profit `(pᶜ − c)/nᶜ − f = 0`, and if
`f ≥ f̄` the best-response condition `t/(2nᶜ) ≤ pᶜ − c ≤ t/nᶜ` of `exercise_7_4_c` holds.
Conversely `nᶜ` is the only `n > 0` with zero profit at the kinked price and
`t/(2n) ≤ s̄ − t/(2n) − c`. -/
theorem exercise_7_4_d {t c f sbar : ℝ} (ht : 0 < t) (hf : 0 < f) (hc : c < sbar)
    (hcov : 2 * t * f ≤ (sbar - c) ^ 2) :
    0 < kinkNc sbar c t f ∧ kinkPc sbar c t f = sbar - t / (2 * kinkNc sbar c t f) ∧
      (kinkPc sbar c t f - c) * (1 / kinkNc sbar c t f) - f = 0 ∧
      (4 / (9 * t) * (sbar - c) ^ 2 ≤ f → t / (2 * kinkNc sbar c t f) ≤ kinkPc sbar c t f - c ∧
        kinkPc sbar c t f - c ≤ t / kinkNc sbar c t f) ∧
      (∀ n : ℝ, 0 < n → (sbar - t / (2 * n) - c) * (1 / n) = f →
        t / (2 * n) ≤ sbar - t / (2 * n) - c → n = kinkNc sbar c t f) := by
  set x := sbar - c with hx
  have hx0 : 0 < x := by linarith
  set R := √(x ^ 2 - 2 * t * f) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = x ^ 2 - 2 * t * f := Real.sq_sqrt (by linarith)
  have hRx : R < x := by nlinarith [mul_pos ht hf]
  have hprod : (x + R) * (x - R) = 2 * t * f := by nlinarith
  have hnc0 : 0 < kinkNc sbar c t f := by unfold kinkNc; rw [← hx, ← hR]; positivity
  have hnc : kinkNc sbar c t f = (x + R) / (2 * f) := by unfold kinkNc; rw [← hx, ← hR]
  have hpc : kinkPc sbar c t f = c + (x + R) / 2 := by unfold kinkPc; rw [← hx, ← hR, hx]; ring
  have htnc : t / kinkNc sbar c t f = x - R := by
    rw [hnc, div_div_eq_mul_div, div_eq_iff (by positivity)]; linarith
  have ht2nc : t / (2 * kinkNc sbar c t f) = (x - R) / 2 := by
    rw [mul_comm, ← div_div, htnc]
  refine ⟨hnc0, by rw [ht2nc, hpc, hx]; ring, ?_, fun hfb => ?_, fun n hn hz hl => ?_⟩
  · rw [hpc, hnc]; field_simp; ring
  · rw [ht2nc, htnc, hpc]
    refine ⟨by linarith, ?_⟩
    -- `(x + R)/2 ≤ x − R` iff `3R ≤ x` iff `f ≥ f̄`
    have h9 : 4 / (9 * t) * x ^ 2 * (9 * t) = 4 * x ^ 2 := by field_simp
    have : 4 / (9 * t) * x ^ 2 * (9 * t) ≤ f * (9 * t) :=
      mul_le_mul_of_nonneg_right hfb (by positivity)
    have h3R : 3 * R ≤ x := by nlinarith
    linarith
  · set u := 1 / n with hu
    have hu0 : 0 < u := by positivity
    have h2 : t / (2 * n) = t * u / 2 := by rw [hu]; field_simp
    rw [h2] at hz hl
    replace hz : (x - t * u / 2) * u = f := by rw [hx, ← hz]; ring
    replace hl : t * u / 2 ≤ x - t * u / 2 := by rw [hx]; linarith
    -- `(tu − x)² = R²` with `tu ≤ x`
    have hsq : (x - t * u) ^ 2 = R ^ 2 := by rw [hR2, ← hz]; ring
    have hle : 0 ≤ x - t * u := by linarith
    have hxtu : x - t * u = R := by
      have := (sq_eq_sq₀ hle hR0).1 hsq; exact this
    have hn' : n = 1 / u := by rw [hu, one_div_one_div]
    rw [hn', hnc, one_div, inv_eq_iff_eq_inv, inv_div]
    have hxR : 0 < x + R := by linarith
    rw [eq_div_iff hxR.ne']
    have : u * (x + R) * (x - R) = u * (2 * t * f) := by rw [mul_assoc, hprod]
    rw [← hxtu] at this ⊢
    nlinarith

/-- **Exercise 7.4** (Tirole, p. 285), the "counterintuitive" comparative statics. In the
kinked free-entry equilibrium (`0 < f`, `2tf ≤ (s̄ − c)²`) the price `pᶜ` strictly DECREASES
with the fixed cost `f` and with the transport cost `t`, and the number of firms `nᶜ` strictly
decreases with `t` — the opposite of the competitive Salop equilibrium (`claim_7_1_m`). (The
explanation is verbal: the price is pinned down by the halfway consumer's reservation, so
fewer firms, further apart, must charge less.) -/
theorem exercise_7_4_e (c sbar : ℝ) :
    (∀ t : ℝ, 0 < t → StrictAntiOn (fun f => kinkPc sbar c t f)
        {f | 0 < f ∧ 2 * t * f ≤ (sbar - c) ^ 2}) ∧
      (∀ f : ℝ, 0 < f → StrictAntiOn (fun t => kinkPc sbar c t f)
        {t | 0 < t ∧ 2 * t * f ≤ (sbar - c) ^ 2}) ∧
      (∀ f : ℝ, 0 < f → StrictAntiOn (fun t => kinkNc sbar c t f)
        {t | 0 < t ∧ 2 * t * f ≤ (sbar - c) ^ 2}) := by
  refine ⟨fun t ht a _ b hb hab => ?_, fun f hf a _ b hb hab => ?_,
    fun f hf a _ b hb hab => ?_⟩
  · have := Real.sqrt_lt_sqrt (by linarith [hb.2])
      (show (sbar - c) ^ 2 - 2 * t * b < (sbar - c) ^ 2 - 2 * t * a by nlinarith)
    simp only [kinkPc]; linarith
  · have := Real.sqrt_lt_sqrt (by linarith [hb.2])
      (show (sbar - c) ^ 2 - 2 * b * f < (sbar - c) ^ 2 - 2 * a * f by nlinarith)
    simp only [kinkPc]; linarith
  · have := Real.sqrt_lt_sqrt (by linarith [hb.2])
      (show (sbar - c) ^ 2 - 2 * b * f < (sbar - c) ^ 2 - 2 * a * f by nlinarith)
    simp only [kinkNc]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maximal or minimal differentiation?

Tirole, *The Theory of Industrial Organization*, §7.1.3, pp. 286-287.

* `nearShare`: the market share of a firm when prices are fixed and common: consumers uniform on
  `[0, 1]` buy from a nearest firm, and firms at the same location share their consumers
  equally. `ms_share_left`, `ms_share_right`, `ms_share_mid`, `ms_share_all`: its value in the
  basic configurations.
* `claim_7_1_r`: Hotelling's minimal differentiation: in the two-firm location game with fixed
  prices the unique Nash equilibrium (over all of `[0, 1]²`) has both firms at the centre;
  `claim_7_1_r_demand` (step 1), `claim_7_1_r_move` (step 2) and `claim_7_1_r_centre`
  (step 3) are the three steps of the text; `claim_7_1_r_social`: the centre is socially too
  little differentiation (transport cost `t/12` against `t/48` at `1/4, 3/4`, and `t/4`
  against `t/8` with linear costs).
* `footnote_7_18`: with three firms and fixed prices there is no pure-strategy location
  equilibrium (every configuration admits a profitable deviation);
  `footnote_7_18_third`: given two firms at `1/4` and `3/4`, a third firm's best locations are
  exactly `[1/4, 3/4]` ("between them"), with share `1/4`.
* `footnote_7_12_a`: extending d'Aspremont et al.'s quadratic-cost city to the location space
  `[−1, 2]` with consumers on `[0, 1]` DOES change the analysis: the location equilibria are
  exactly the configurations with the firms at `−1/4` and `5/4`
  (`footnote_7_12_a_not_extremes`: the pair `0, 1` is not an equilibrium, firm 1 gains by
  moving to `−1/3`). `footnote_7_12_a_price`: the stage-2 prices (7.7)-(7.8) form a Nash
  equilibrium for every pair of distinct locations in `[−1, 2]`, and the unique one
  (`lcg_nash_iff_wide`: the covered-market game with a non-positive location advantage).

Departures (see `docs/corrections.md`): footnote 12(a) is false as printed when firms may
locate anywhere in `[−1, 2]`; footnote 18's sequential-entry claim is proved only for the third
entrant.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition

/-! ### The fixed-price location model -/

/-- **Model** (Tirole, §7.1.3, p. 287, Hotelling 1929). `n` firms at locations `loc j ∈ [0, 1]`
charge the same exogenous price; consumers, uniform on `[0, 1]`, buy from a nearest firm, and
firms at the same location share demand equally. Firm `i`'s market share (its payoff, since the
margin is fixed) is the length of the set of consumers for whom firm `i` is a nearest firm,
divided by the number of firms at firm `i`'s location (ties between firms at different
locations concern a single consumer). -/
noncomputable def nearShare {n : ℕ} (loc : Fin n → ℝ) (i : Fin n) : ℝ :=
  volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} /
    (Nat.card {j // loc j = loc i} : ℝ)

theorem ms_abs_le_left {z a b : ℝ} (h : a < b) : |z - a| ≤ |z - b| ↔ z ≤ (a + b) / 2 := by
  rw [← sq_le_sq]
  constructor <;> intro h' <;> nlinarith

theorem ms_abs_le_right {z a b : ℝ} (h : b < a) : |z - a| ≤ |z - b| ↔ (a + b) / 2 ≤ z := by
  rw [← sq_le_sq]
  constructor <;> intro h' <;> nlinarith

theorem ms_vol_Icc {lo hi : ℝ} (h0 : 0 ≤ lo) (hlh : lo ≤ hi) (h1 : hi ≤ 1) :
    volume.real {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ lo ≤ z ∧ z ≤ hi} = hi - lo := by
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ lo ≤ z ∧ z ≤ hi} = Set.Icc lo hi := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h2, h3⟩
  rw [hs, Real.volume_real_Icc_of_le hlh]

theorem ms_card_alone {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (h : ∀ j, j ≠ i → loc j ≠ loc i) :
    Nat.card {j // loc j = loc i} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨i, rfl⟩, fun ⟨j, hj⟩ => ?_⟩
  by_contra hne
  exact h j (fun e => hne (Subtype.ext e)) hj

theorem ms_card_all {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (h : ∀ j, loc j = loc i) :
    Nat.card {j // loc j = loc i} = n := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A firm strictly to the left of all others, with nearest rival `j₀`, has share
`(loc i + loc j₀)/2`. -/
theorem ms_share_left {n : ℕ} {loc : Fin n → ℝ} {i j₀ : Fin n} (hi : ∀ j, j ≠ i → loc i < loc j)
    (hj₀ : j₀ ≠ i) (hmin : ∀ j, j ≠ i → loc j₀ ≤ loc j) (h0 : 0 ≤ loc i) (h1 : loc j₀ ≤ 1) :
    nearShare loc i = (loc i + loc j₀) / 2 := by
  have hlt := hi j₀ hj₀
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z ∧ z ≤ (loc i + loc j₀) / 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, hz.1, (ms_abs_le_left hlt).1 (hall j₀)⟩
    · rintro ⟨hz, _, hm⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · exact (ms_abs_le_left (hi j hji)).2 (by linarith [hmin j hji])
  rw [nearShare, hs, ms_vol_Icc le_rfl (by linarith) (by linarith),
    ms_card_alone (fun j hj => (hi j hj).ne'), Nat.cast_one, div_one, sub_zero]

/-- A firm strictly to the right of all others, with nearest rival `j₀`, has share
`1 − (loc i + loc j₀)/2`. -/
theorem ms_share_right {n : ℕ} {loc : Fin n → ℝ} {i j₀ : Fin n}
    (hi : ∀ j, j ≠ i → loc j < loc i) (hj₀ : j₀ ≠ i) (hmax : ∀ j, j ≠ i → loc j ≤ loc j₀)
    (h0 : 0 ≤ loc j₀) (h1 : loc i ≤ 1) :
    nearShare loc i = 1 - (loc i + loc j₀) / 2 := by
  have hlt := hi j₀ hj₀
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (loc i + loc j₀) / 2 ≤ z ∧ z ≤ 1} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, (ms_abs_le_right hlt).1 (hall j₀), hz.2⟩
    · rintro ⟨hz, hm, _⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · exact (ms_abs_le_right (hi j hji)).2 (by linarith [hmax j hji])
  rw [nearShare, hs, ms_vol_Icc (by linarith) (by linarith) le_rfl,
    ms_card_alone (fun j hj => (hi j hj).ne), Nat.cast_one, div_one]

/-- A firm alone at its location, with nearest rivals `jl` on the left and `jr` on the right,
has share `(loc jr − loc jl)/2`. -/
theorem ms_share_mid {n : ℕ} {loc : Fin n → ℝ} {i jl jr : Fin n}
    (hne : ∀ j, j ≠ i → loc j ≠ loc i) (hl : loc jl < loc i) (hr : loc i < loc jr)
    (hlmax : ∀ j, loc j < loc i → loc j ≤ loc jl) (hrmin : ∀ j, loc i < loc j → loc jr ≤ loc j)
    (h0 : 0 ≤ loc jl) (h1 : loc jr ≤ 1) :
    nearShare loc i = (loc jr - loc jl) / 2 := by
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} =
      {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ (loc i + loc jl) / 2 ≤ z ∧ z ≤ (loc i + loc jr) / 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hall⟩
      exact ⟨hz, (ms_abs_le_right hl).1 (hall jl), (ms_abs_le_left hr).1 (hall jr)⟩
    · rintro ⟨hz, hm1, hm2⟩
      refine ⟨hz, fun j => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · rcases lt_or_gt_of_ne (hne j hji) with h | h
        · exact (ms_abs_le_right h).2 (by linarith [hlmax j h])
        · exact (ms_abs_le_left h).2 (by linarith [hrmin j h])
  rw [nearShare, hs, ms_vol_Icc (by linarith) (by linarith) (by linarith), ms_card_alone hne,
    Nat.cast_one, div_one]
  ring

/-- If all `n` firms are at the same location, each has share `1/n`. -/
theorem ms_share_all {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (h : ∀ j, loc j = loc i) :
    nearShare loc i = 1 / n := by
  have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - loc i| ≤ |z - loc j|} = Set.Icc 0 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, h, le_refl, implies_true, and_true]
  rw [nearShare, hs, Real.volume_real_Icc_of_le zero_le_one, ms_card_all h, sub_zero]

/-! ### Two firms: Hotelling's minimal differentiation (p. 287) -/

/-- Market share of a firm at `x` against a rival at `y` (two firms). -/
noncomputable def hotShare (x y : ℝ) : ℝ := nearShare ![x, y] 0

theorem ms_hot_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) : hotShare x y = (x + y) / 2 :=
  ms_share_left (loc := ![x, y]) (j₀ := 1)
    (fun j hj => by fin_cases j <;> simp_all) (by decide)
    (fun j hj => by fin_cases j <;> simp_all) hx hy

theorem ms_hot_gt {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ 1) (h : y < x) :
    hotShare x y = 1 - (x + y) / 2 :=
  ms_share_right (loc := ![x, y]) (j₀ := 1)
    (fun j hj => by fin_cases j <;> simp_all) (by decide)
    (fun j hj => by fin_cases j <;> simp_all) hy hx

theorem ms_hot_eq (x : ℝ) : hotShare x x = 1 / 2 := by
  have := ms_share_all (loc := ![x, x]) (i := 0) (fun j => by fin_cases j <;> rfl)
  rw [hotShare, this]
  norm_num

/-- **Claim, step 1** (Tirole, §7.1.3, p. 287). Firm 1 at `a`, firm 2 at `1 − b`, with
`0 ≤ a < 1 − b ≤ 1`: firm 1's demand is `a + (1 − b − a)/2`, which strictly increases with `a`
on `[0, 1 − b)` (firm 1 would like to move toward firm 2's location `1 − b`). -/
theorem claim_7_1_r_demand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < 1 - b) :
    hotShare a (1 - b) = a + (1 - b - a) / 2 ∧
      StrictMonoOn (fun a' => hotShare a' (1 - b)) (Set.Ico 0 (1 - b)) := by
  refine ⟨by rw [ms_hot_lt ha (by linarith) hab]; ring, fun u hu v hv huv => ?_⟩
  simp only
  rw [ms_hot_lt hu.1 (by linarith) hu.2, ms_hot_lt hv.1 (by linarith) hv.2]
  linarith

/-- **Claim, step 2** (Tirole, §7.1.3, p. 287). If `a = 1 − b < 1/2`, each firm's demand is
`1/2` (and `b > 1/2`); by moving to the right by `ε > 0` (with `1 − b + ε ≤ 1`), firm 2 gets
`(b − ε) + (1 − b + ε − a)/2 = b − ε/2`, which exceeds `1/2` whenever `ε < 2b − 1`
(Tirole's "`≃ b > 1/2`"). -/
theorem claim_7_1_r_move {a b ε : ℝ} (ha : 0 ≤ a) (hab : a = 1 - b) (hhalf : a < 1 / 2)
    (hε : 0 < ε) (hε1 : 1 - b + ε ≤ 1) :
    1 / 2 < b ∧ hotShare a (1 - b) = 1 / 2 ∧ hotShare (1 - b) a = 1 / 2 ∧
      hotShare (1 - b + ε) a = (b - ε) + (1 - b + ε - a) / 2 ∧
      (b - ε) + (1 - b + ε - a) / 2 = b - ε / 2 ∧
      (ε < 2 * b - 1 → 1 / 2 < hotShare (1 - b + ε) a) := by
  have e : hotShare (1 - b + ε) a = (b - ε) + (1 - b + ε - a) / 2 := by
    rw [ms_hot_gt ha hε1 (by linarith)]; ring
  refine ⟨by linarith, by rw [← hab, ms_hot_eq], by rw [← hab, ms_hot_eq], e, by rw [hab]; ring,
    fun h => ?_⟩
  rw [e, hab]
  linarith

/-- **Claim, step 3** (Tirole, §7.1.3, p. 287). At `a = 1 − b = 1/2` neither firm wants to
move: every other location gives a share strictly below `1/2`. -/
theorem claim_7_1_r_centre {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu : u ≠ 1 / 2) :
    hotShare (1 / 2) (1 / 2) = 1 / 2 ∧ hotShare u (1 / 2) < 1 / 2 := by
  refine ⟨ms_hot_eq _, ?_⟩
  rcases lt_or_gt_of_ne hu with h | h
  · rw [ms_hot_lt hu0 (by norm_num) h]; linarith
  · rw [ms_hot_gt (by norm_num) hu1 h]; linarith

/-- **Claim** (Tirole, §7.1.3, p. 287; Hotelling 1929): minimal differentiation. With an
exogenous common price, two firms choosing locations in `[0, 1]` to maximise their market
share (consumers uniform, nearest firm, equal split at a common location): a pair of
locations is a Nash equilibrium iff both firms are at the centre `1/2`. -/
theorem claim_7_1_r (x y : Set.Icc (0 : ℝ) 1) :
    IsNashPair (fun u v : Set.Icc (0 : ℝ) 1 => hotShare u v)
        (fun u v : Set.Icc (0 : ℝ) 1 => hotShare u v) x y ↔
      (x : ℝ) = 1 / 2 ∧ (y : ℝ) = 1 / 2 := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [IsNashPair, Subtype.forall, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exfalso
      have := h1 ((x + y) / 2) ⟨by linarith, by linarith⟩
      rw [ms_hot_lt hx0 hy1 hlt, ms_hot_lt (by linarith) hy1 (by linarith)] at this
      linarith
    · subst heq
      by_contra hne
      have hne' : x ≠ 1 / 2 := fun h => hne ⟨h, h⟩
      have := h1 (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [ms_hot_eq] at this
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [ms_hot_gt hx0 (by norm_num) h] at this; linarith
      · rw [ms_hot_lt (by norm_num) hx1 h] at this; linarith
    · exfalso
      have := h2 ((x + y) / 2) ⟨by linarith, by linarith⟩
      rw [ms_hot_lt hy0 hx1 hgt, ms_hot_lt (by linarith) hx1 (by linarith)] at this
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩ <;>
    · by_cases h : u = 1 / 2
      · rw [h]
      · exact (claim_7_1_r_centre hu.1 hu.2 h).2.le.trans (ms_hot_eq _).ge

/-- **Claim** (Tirole, §7.1.3, p. 287). In this example the products are socially too close:
with quadratic costs the transport cost at the equilibrium (both firms at `1/2`) is `t/12`,
against the minimum `t/48` attained only at `1/4, 3/4` (`claim_7_1_j`); with linear costs it
is `t/4` against `t/8` (`claim_7_1_j_linear`). -/
theorem claim_7_1_r_social {t : ℝ} (ht : 0 < t) :
    transportCost t (1 / 2) (1 / 2) = t / 12 ∧ transportCost t (1 / 4) (3 / 4) < t / 12 ∧
      linTransportCost t (1 / 2) (1 / 2) = t / 4 ∧ linTransportCost t (1 / 4) (3 / 4) < t / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loc_transportCost_ordered ht.le (by norm_num) le_rfl (by norm_num)]; ring
  · rw [(claim_7_1_j ht).2.1]; linarith
  · rw [loc_linTransportCost_ordered ht.le (by norm_num) le_rfl (by norm_num)]; ring
  · rw [(claim_7_1_j_linear ht).2.1]; linarith

/-! ### Three firms (footnote 18, p. 287) -/

/-- A firm strictly to the left of all others gains by moving halfway toward its nearest
rival. -/
theorem ms_dev_left {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (hn : ∃ j, j ≠ i)
    (hi : ∀ j, j ≠ i → loc i < loc j) (h01 : ∀ j, loc j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, nearShare loc i < nearShare (Function.update loc i x') i := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i) loc
    ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
  have hj₀i : j₀ ≠ i := (Finset.mem_erase.1 hj₀).1
  have hmin' : ∀ j, j ≠ i → loc j₀ ≤ loc j :=
    fun j hj => hmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have hlt := hi j₀ hj₀i
  set x' := (loc i + loc j₀) / 2 with hx'
  have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
  have hLj : ∀ j, j ≠ i → Function.update loc i x' j = loc j :=
    fun j hj => Function.update_of_ne hj x' loc
  refine ⟨x', ⟨by linarith [(h01 i).1], by linarith [(h01 j₀).2]⟩, ?_⟩
  rw [ms_share_left hi hj₀i hmin' (h01 i).1 (h01 j₀).2,
    ms_share_left (j₀ := j₀) (fun j hj => by rw [hLi, hLj j hj]; linarith [hmin' j hj]) hj₀i
      (fun j hj => by rw [hLj j₀ hj₀i, hLj j hj]; exact hmin' j hj)
      (by rw [hLi]; linarith [(h01 i).1]) (by rw [hLj j₀ hj₀i]; exact (h01 j₀).2),
    hLi, hLj j₀ hj₀i]
  linarith

/-- A firm strictly to the right of all others gains by moving halfway toward its nearest
rival. -/
theorem ms_dev_right {n : ℕ} {loc : Fin n → ℝ} {i : Fin n} (hn : ∃ j, j ≠ i)
    (hi : ∀ j, j ≠ i → loc j < loc i) (h01 : ∀ j, loc j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, nearShare loc i < nearShare (Function.update loc i x') i := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i) loc
    ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
  have hj₀i : j₀ ≠ i := (Finset.mem_erase.1 hj₀).1
  have hmax' : ∀ j, j ≠ i → loc j ≤ loc j₀ :=
    fun j hj => hmax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  have hlt := hi j₀ hj₀i
  set x' := (loc i + loc j₀) / 2 with hx'
  have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
  have hLj : ∀ j, j ≠ i → Function.update loc i x' j = loc j :=
    fun j hj => Function.update_of_ne hj x' loc
  refine ⟨x', ⟨by linarith [(h01 j₀).1], by linarith [(h01 i).2]⟩, ?_⟩
  rw [ms_share_right hi hj₀i hmax' (h01 j₀).1 (h01 i).2,
    ms_share_right (j₀ := j₀) (fun j hj => by rw [hLi, hLj j hj]; linarith [hmax' j hj]) hj₀i
      (fun j hj => by rw [hLj j₀ hj₀i, hLj j hj]; exact hmax' j hj)
      (by rw [hLj j₀ hj₀i]; exact (h01 j₀).1) (by rw [hLi]; linarith [(h01 i).2]),
    hLi, hLj j₀ hj₀i]
  linarith

/-- If `n ≥ 3` firms share one location, any of them gains by moving away toward the larger
side of the market (share at least `3/8 > 1/n`). -/
theorem ms_dev_all {n : ℕ} (hn3 : 3 ≤ n) {loc : Fin n → ℝ} {i : Fin n} (hn : ∃ j, j ≠ i)
    (h : ∀ j, loc j = loc i) (h01 : loc i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, nearShare loc i < nearShare (Function.update loc i x') i := by
  obtain ⟨j₀, hj₀⟩ := hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hshare : nearShare loc i ≤ 1 / 3 := by
    rw [ms_share_all h]
    exact one_div_le_one_div_of_le (by norm_num) hn'
  set p := loc i with hp
  obtain ⟨hp0, hp1⟩ := h01
  rcases le_or_gt p (1 / 2) with hle | hgt
  · set x' := (1 + p) / 2 with hx'
    have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
    have hLj : ∀ j, j ≠ i → Function.update loc i x' j = p :=
      fun j hj => by rw [Function.update_of_ne hj x' loc, h j]
    refine ⟨x', ⟨by linarith, by linarith⟩, ?_⟩
    rw [ms_share_right (loc := Function.update loc i x') (j₀ := j₀)
      (fun j hj => by rw [hLi, hLj j hj]; linarith) hj₀
      (fun j hj => by rw [hLj j₀ hj₀, hLj j hj]) (by rw [hLj j₀ hj₀]; exact hp0)
      (by rw [hLi]; linarith), hLi, hLj j₀ hj₀]
    linarith
  · set x' := p / 2 with hx'
    have hLi : Function.update loc i x' i = x' := Function.update_self i x' loc
    have hLj : ∀ j, j ≠ i → Function.update loc i x' j = p :=
      fun j hj => by rw [Function.update_of_ne hj x' loc, h j]
    refine ⟨x', ⟨by linarith, by linarith⟩, ?_⟩
    rw [ms_share_left (loc := Function.update loc i x') (j₀ := j₀)
      (fun j hj => by rw [hLi, hLj j hj]; linarith) hj₀
      (fun j hj => by rw [hLj j₀ hj₀, hLj j hj]) (by rw [hLi]; linarith)
      (by rw [hLj j₀ hj₀]; exact hp1), hLi, hLj j₀ hj₀]
    linarith

theorem ms_exists_ne_fin3 (i : Fin 3) : ∃ j, j ≠ i := by
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- **Footnote 18** (Tirole, §7.1.3, p. 287; Eaton and Lipsey 1975). With three firms and
exogenously fixed (common) prices, there is no pure-strategy location equilibrium: in every
configuration of three firms in `[0, 1]` (payoff = market share, nearest firm, equal split at a
common location) some firm has a strictly profitable deviation. -/
theorem footnote_7_18 (loc : Fin 3 → ℝ) (h01 : ∀ j, loc j ∈ Set.Icc (0 : ℝ) 1) :
    ¬ ∀ i, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      nearShare (Function.update loc i x') i ≤ nearShare loc i := by
  intro hN
  have dev : ∀ i, ∀ x' ∈ Set.Icc (0 : ℝ) 1,
      nearShare loc i < nearShare (Function.update loc i x') i → False :=
    fun i x' hx' hlt => absurd (hN i x' hx') (not_le.2 hlt)
  obtain ⟨im, -, him⟩ := Finset.exists_min_image Finset.univ loc Finset.univ_nonempty
  obtain ⟨iM, -, hiM⟩ := Finset.exists_max_image Finset.univ loc Finset.univ_nonempty
  by_cases hA : ∀ j, j ≠ im → loc im < loc j
  · obtain ⟨x', hx', hlt⟩ := ms_dev_left (ms_exists_ne_fin3 im) hA h01
    exact dev im x' hx' hlt
  push Not at hA
  obtain ⟨j₁, hj₁, hj₁le⟩ := hA
  have e₁ : loc j₁ = loc im := le_antisymm hj₁le (him j₁ (Finset.mem_univ _))
  by_cases hB : ∀ j, j ≠ iM → loc j < loc iM
  · obtain ⟨x', hx', hlt⟩ := ms_dev_right (ms_exists_ne_fin3 iM) hB h01
    exact dev iM x' hx' hlt
  push Not at hB
  obtain ⟨j₂, hj₂, hj₂le⟩ := hB
  have e₂ : loc j₂ = loc iM := le_antisymm (hiM j₂ (Finset.mem_univ _)) hj₂le
  rcases (him iM (Finset.mem_univ _)).lt_or_eq with hlt | heq
  · have d1 : im ≠ iM := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have d2 : im ≠ j₂ := fun h => by rw [h, e₂] at hlt; exact lt_irrefl _ hlt
    have d3 : j₁ ≠ iM := fun h => by rw [← h, e₁] at hlt; exact lt_irrefl _ hlt
    have d4 : j₁ ≠ j₂ := fun h => by rw [← e₁, h, e₂] at hlt; exact lt_irrefl _ hlt
    have v1 := Fin.val_ne_of_ne hj₁
    have v2 := Fin.val_ne_of_ne hj₂
    have v3 := Fin.val_ne_of_ne d1
    have v4 := Fin.val_ne_of_ne d2
    have v5 := Fin.val_ne_of_ne d3
    have v6 := Fin.val_ne_of_ne d4
    have := im.isLt
    have := j₁.isLt
    have := iM.isLt
    have := j₂.isLt
    omega
  · have hall : ∀ j, loc j = loc im := fun j =>
      le_antisymm (heq ▸ hiM j (Finset.mem_univ _)) (him j (Finset.mem_univ _))
    obtain ⟨x', hx', hlt⟩ := ms_dev_all le_rfl (ms_exists_ne_fin3 im) hall (h01 im)
    exact dev im x' hx' hlt

theorem ms_card_two_third {x : ℝ} (hx : x = 1 / 4 ∨ x = 3 / 4) :
    Nat.card {j // (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) j = (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 2} =
      2 := by
  rw [Nat.card_eq_two_iff]
  rcases hx with rfl | rfl
  · refine ⟨⟨0, rfl⟩, ⟨2, rfl⟩, fun h => absurd (congrArg Subtype.val h) (by decide), ?_⟩
    ext ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases j
    · exact Or.inl rfl
    · norm_num at hj
    · exact Or.inr rfl
  · refine ⟨⟨1, rfl⟩, ⟨2, rfl⟩, fun h => absurd (congrArg Subtype.val h) (by decide), ?_⟩
    ext ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases j
    · norm_num at hj
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Footnote 18, sequential entry, third firm** (Tirole, §7.1.3, p. 287; Prescott and Visscher
1977). With the first two firms at `1/4` and `3/4`, a third firm's market share is at most
`1/4`, and it attains `1/4` exactly at the locations between them, `[1/4, 3/4]`. -/
theorem footnote_7_18_third {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    nearShare ![1 / 4, 3 / 4, x] 2 ≤ 1 / 4 ∧
      (nearShare ![1 / 4, 3 / 4, x] 2 = 1 / 4 ↔ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
  have v0 : (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 0 = 1 / 4 := rfl
  have v1 : (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 1 = 3 / 4 := rfl
  have v2 : (![1 / 4, 3 / 4, x] : Fin 3 → ℝ) 2 = x := rfl
  have key : (x < 1 / 4 → nearShare ![1 / 4, 3 / 4, x] 2 < 1 / 4) ∧
      (3 / 4 < x → nearShare ![1 / 4, 3 / 4, x] 2 < 1 / 4) ∧
      (x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) → nearShare ![1 / 4, 3 / 4, x] 2 = 1 / 4) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [ms_share_left (j₀ := 0) (fun j hj => by fin_cases j <;> (simp_all; try linarith))
        (by decide) (fun j hj => by fin_cases j <;> (simp_all; try norm_num)) hx0 (by norm_num)]
      simp only [v0, v2]; linarith
    · rw [ms_share_right (j₀ := 1) (fun j hj => by fin_cases j <;> (simp_all; try linarith))
        (by decide) (fun j hj => by fin_cases j <;> (simp_all; try norm_num)) (by norm_num) hx1]
      simp only [v1, v2]; linarith
    · obtain ⟨h1, h2⟩ := h
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · rw [ms_share_mid (jl := 0) (jr := 1)
            (fun j hj => by fin_cases j <;> (simp_all; try linarith))
            (by simp only [v0, v2]; exact h1)
            (by simp only [v1, v2]; exact h2)
            (fun j hj => by fin_cases j <;> (simp_all; try linarith))
            (fun j hj => by fin_cases j <;> (simp_all; try linarith)) (by norm_num) (by norm_num)]
          simp only [v0, v1]; norm_num
        · -- `x = 3/4`: firms 2 and 3 share the consumers right of `1/2`
          subst h2
          have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - (![1 / 4, 3 / 4, 3 / 4] : Fin 3 → ℝ) 2|
              ≤ |z - (![1 / 4, 3 / 4, 3 / 4] : Fin 3 → ℝ) j|} =
              {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ z ∧ z ≤ 1} := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_Icc]
            constructor
            · rintro ⟨hz, hall⟩
              have := hall 0
              simp only [Matrix.cons_val] at this
              have h' := (ms_abs_le_right (a := 3 / 4) (b := 1 / 4) (by norm_num)).1 this
              exact ⟨hz, by linarith, hz.2⟩
            · rintro ⟨hz, hm, _⟩
              refine ⟨hz, fun j => ?_⟩
              fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                Matrix.cons_val, le_refl]
              exact (ms_abs_le_right (a := 3 / 4) (b := 1 / 4) (by norm_num)).2 (by linarith)
          rw [nearShare, hs, ms_vol_Icc (by norm_num) (by norm_num) le_rfl,
            ms_card_two_third (Or.inr rfl)]
          norm_num
      · -- `x = 1/4`: firms 1 and 3 share the consumers left of `1/2`
        subst h1
        have hs : {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j, |z - (![1 / 4, 3 / 4, 1 / 4] : Fin 3 → ℝ) 2|
            ≤ |z - (![1 / 4, 3 / 4, 1 / 4] : Fin 3 → ℝ) j|} =
            {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ z ∧ z ≤ 1 / 2} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · rintro ⟨hz, hall⟩
            have := hall 1
            simp only [Matrix.cons_val] at this
            have h' := (ms_abs_le_left (a := 1 / 4) (b := 3 / 4) (by norm_num)).1 this
            exact ⟨hz, hz.1, by linarith⟩
          · rintro ⟨hz, _, hm⟩
            refine ⟨hz, fun j => ?_⟩
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val, le_refl]
            exact (ms_abs_le_left (a := 1 / 4) (b := 3 / 4) (by norm_num)).2 (by linarith)
        rw [nearShare, hs, ms_vol_Icc le_rfl (by norm_num) (by norm_num),
          ms_card_two_third (Or.inl rfl)]
        norm_num
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨?_, ⟨fun h => ?_, k3⟩⟩
  · by_cases hm : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
    · exact (k3 hm).le
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with h | h
      · exact (k1 h).le
      · exact (k2 h).le
  · by_contra hm
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with h' | h'
    · linarith [k1 h']
    · linarith [k2 h']

/-! ### Footnote 12(a): the city extended to `[−1, 2]` (p. 286) -/

/-- In a Nash equilibrium of the covered-market game each firm's rival leaves it room,
`p_b + K_a − c > 0`, also when `K_a ≤ 0` (the firm's location advantage is negative), as long
as `K_a > −2T`. -/
theorem lcg_eqm_u_pos_wide {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hKa : -(2 * T) < Ka)
    (hsum : Ka + Kb = 2 * T)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : 0 < pb + Ka - c := by
  rcases lt_or_ge 0 Ka with hK | hK
  · exact lcg_eqm_u_pos hT hK hsum ha hb
  by_contra hcon
  have hcon' : pb + Ka - c ≤ 0 := le_of_not_gt hcon
  have hna : 0 ≤ lcgProfit T Ka c pa pb := by have := ha c; rwa [lcg_at_cost] at this
  have hnb : 0 ≤ lcgProfit T Kb c pb pa := by have := hb c; rwa [lcg_at_cost] at this
  -- firm `a` sells nothing
  have hpa : pb + Ka ≤ pa := by
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have hpos : 0 < clamp01 ((pb + Ka - pa) / (2 * T)) :=
      clamp01_pos (div_pos (by linarith) (by positivity))
    have : lcgProfit T Ka c pa pb < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
    linarith
  -- so firm `b` serves everyone, at a price at least its cost
  have hPb : lcgProfit T Kb c pb pa = pb - c := lcg_low hT (by linarith)
  have hbc : c ≤ pb := by linarith
  set u := pa + Kb - c with hu
  have hu2 : 2 * T ≤ u := by linarith
  rcases le_or_gt u (4 * T) with h4 | h4
  · have hBR := lcg_br_interior (K := Kb) (c := c) (q := pa) hT (by linarith) h4
    have hm : pb = (pa + Kb + c) / 2 := by
      by_contra hne
      linarith [hBR.2.2 (by linarith) pb hne, hb ((pa + Kb + c) / 2)]
    have : 4 * T ≤ u := by
      have := hpa
      rw [hm] at this
      linarith
    have hpb : pb = c + 2 * T := by rw [hm]; linarith
    linarith
  · have hBR := lcg_br_high (K := Kb) (c := c) (q := pa) hT h4
    have hm : pb = pa + Kb - 2 * T := by
      by_contra hne
      linarith [hBR.2 pb hne, hb (pa + Kb - 2 * T)]
    linarith

/-- In a Nash equilibrium of the covered-market game each price is the interior best response
`(p_b + K_a + c)/2` to the other, whenever `K_a, K_b > −2T`. -/
theorem lcg_eqm_br_wide {T Ka Kb c pa pb : ℝ} (hT : 0 < T) (hKa : -(2 * T) < Ka)
    (hKb : -(2 * T) < Kb) (hsum : Ka + Kb = 2 * T)
    (ha : ∀ x, lcgProfit T Ka c x pb ≤ lcgProfit T Ka c pa pb)
    (hb : ∀ x, lcgProfit T Kb c x pa ≤ lcgProfit T Kb c pb pa) : pa = (pb + Ka + c) / 2 := by
  have hua := lcg_eqm_u_pos_wide hT hKa hsum ha hb
  have hub := lcg_eqm_u_pos_wide hT hKb (by linarith) hb ha
  have hPb : 0 < lcgProfit T Kb c pb pa := (lcg_pos hT hub).trans_le (hb _)
  have hDb : pb + Ka - 2 * T < pa := by
    by_contra hle'
    have hle := le_of_not_gt hle'
    rw [lcg_high hT (by linarith)] at hPb
    exact lt_irrefl _ hPb
  rcases le_or_gt (pb + Ka - c) (4 * T) with h4 | h4
  · by_contra hne
    linarith [(lcg_br_interior hT hua.le h4).2.2 hua pa hne, ha ((pb + Ka + c) / 2)]
  · exact absurd (ha (pb + Ka - 2 * T))
      (not_le.2 ((lcg_br_high hT h4).2 pa (by intro h; linarith)))

/-- **The covered-market price game, wide form.** With `T > 0`, `K₁, K₂ > −2T`, `K₁ + K₂ = 2T`
(so `K₁, K₂ < 4T`), the unique Nash equilibrium is `p₁ = c + (2K₁ + K₂)/3`,
`p₂ = c + (K₁ + 2K₂)/3`. -/
theorem lcg_nash_iff_wide {T K₁ K₂ c : ℝ} (hT : 0 < T) (hK₁ : -(2 * T) < K₁)
    (hK₂ : -(2 * T) < K₂) (hsum : K₁ + K₂ = 2 * T) (p₁ p₂ : ℝ) :
    IsNashPair (lcgProfit T K₁ c) (lcgProfit T K₂ c) p₁ p₂ ↔
      p₁ = c + (2 * K₁ + K₂) / 3 ∧ p₂ = c + (K₁ + 2 * K₂) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := lcg_eqm_br_wide hT hK₁ hK₂ hsum h1 h2
    have e2 := lcg_eqm_br_wide hT hK₂ hK₁ (by linarith) h2 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h := (lcg_br_interior (K := K₁) (c := c) (q := c + (K₁ + 2 * K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (K₁ + 2 * K₂) / 3 + K₁ + c) / 2 = c + (2 * K₁ + K₂) / 3 by ring] at h
    · have h := (lcg_br_interior (K := K₂) (c := c) (q := c + (2 * K₁ + K₂) / 3) hT
        (by linarith) (by linarith)).2.1 x
      rwa [show (c + (2 * K₁ + K₂) / 3 + K₂ + c) / 2 = c + (K₁ + 2 * K₂) / 3 by ring] at h

/-- **Footnote 12(a), stage 2** (Tirole, §7.1.3, p. 286). With quadratic costs, consumers on
`[0, 1]`, firm 1 at `a` and firm 2 at `1 − b` with `a + b < 1` and `|a − b| < 3` (locations
need not lie in `[0, 1]`), the prices (7.7)-(7.8) form the UNIQUE Nash equilibrium of the
covered-market price game (also when `1 ≤ |a − b| < 3`, where one firm's location advantage
`K = t(1 − a − b)(1 ± (a − b))` is non-positive: `lcg_nash_iff_wide`). For distinct locations
`x < y` in `[−1, 2]` (`a = x`, `b = 1 − y`) the condition `|a − b| < 3` always holds. -/
theorem footnote_7_12_a_price {t c a b : ℝ} (ht : 0 < t) (hab : a + b < 1) (h3 : -3 < a - b)
    (h3' : a - b < 3) :
    IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) (locPrice₁ t c a b)
        (locPrice₂ t c a b) ∧
      (∀ p₁ p₂, IsNashPair (quadProfit₁ t c a b) (quadProfit₂ t c a b) p₁ p₂ →
          p₁ = locPrice₁ t c a b ∧ p₂ = locPrice₂ t c a b) := by
  have hL : 0 < 1 - a - b := by linarith
  have hT : 0 < t * (1 - a - b) := mul_pos ht hL
  rw [lc_quadProfit₁_eq ht hab, lc_quadProfit₂_eq ht hab]
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun p₁ p₂ hN => ?_⟩
  · have h := (lcg_br_interior (K := t * (1 - a - b) * (1 + a - b)) (c := c)
      (q := locPrice₂ t c a b) hT (by unfold locPrice₂; nlinarith)
      (by unfold locPrice₂; nlinarith)).2.1 x
    have e : (locPrice₂ t c a b + t * (1 - a - b) * (1 + a - b) + c) / 2 = locPrice₁ t c a b := by
      unfold locPrice₁ locPrice₂; ring
    rwa [e] at h
  · have h := (lcg_br_interior (K := t * (1 - a - b) * (1 + b - a)) (c := c)
      (q := locPrice₁ t c a b) hT (by unfold locPrice₁; nlinarith)
      (by unfold locPrice₁; nlinarith)).2.1 x
    have e : (locPrice₁ t c a b + t * (1 - a - b) * (1 + b - a) + c) / 2 = locPrice₂ t c a b := by
      unfold locPrice₁ locPrice₂; ring
    rwa [e] at h
  · rw [lcg_nash_iff_wide hT (by nlinarith) (by nlinarith) (by ring)] at hN
    unfold locPrice₁ locPrice₂
    constructor <;> linarith [hN.1, hN.2]

/-- In the extended city the payoff of the left firm of a pair `x < y` in `[−1, 2]` is the
reduced form (7.9). -/
theorem ext_lt {t c x y : ℝ} (ht : 0 < t) (hx : -1 ≤ x) (hy : y ≤ 2) (h : x < y) :
    fullLocPayoff t c x y = locR t x (1 - y) := by
  simp only [fullLocPayoff, h, ↓reduceIte]
  rw [loc_locProfit₁_eq ht (by linarith) (by linarith) (by linarith),
    loc_redProfit₁_eq ht.ne' (by linarith)]

/-- In the extended city the payoff of the right firm of a pair `y < x` in `[−1, 2]` is the
reduced form (7.9). -/
theorem ext_gt {t c x y : ℝ} (ht : 0 < t) (hy : -1 ≤ y) (hx : x ≤ 2) (h : y < x) :
    fullLocPayoff t c x y = locR t (1 - x) y := by
  simp only [fullLocPayoff, not_lt.2 h.le, h, ↓reduceIte]
  exact loc_locProfit₂_eq ht (by linarith) (by linarith) (by linarith)

/-- The reduced form `t(1 − a − b)(3 + a − b)²/18` as a function of own location `a` is
maximised at `a = −(1 + b)/3`, strictly, on `3 + a − b + (4 − 2b)/3 > 0`. -/
theorem ext_cubic {t a b : ℝ} (ht : 0 < t) (h : 0 < 3 + a - b + (4 - 2 * b) / 3) :
    locR t a b ≤ locR t (-(1 + b) / 3) b ∧
      (a ≠ -(1 + b) / 3 → locR t a b < locR t (-(1 + b) / 3) b) := by
  have key : locR t (-(1 + b) / 3) b - locR t a b =
      t * (a + (1 + b) / 3) ^ 2 * (3 + a - b + (4 - 2 * b) / 3) / 18 := by
    unfold locR; ring
  refine ⟨?_, fun hne => ?_⟩
  · have : 0 ≤ t * (a + (1 + b) / 3) ^ 2 * (3 + a - b + (4 - 2 * b) / 3) / 18 := by positivity
    linarith
  · have hsq : 0 < (a + (1 + b) / 3) ^ 2 := by
      have : a + (1 + b) / 3 ≠ 0 := fun e => hne (by linarith)
      positivity
    have : 0 < t * (a + (1 + b) / 3) ^ 2 * (3 + a - b + (4 - 2 * b) / 3) / 18 := by positivity
    linarith

theorem ext_value {t : ℝ} : locR t (-1 / 4) (-1 / 4) = 3 * t / 4 := by
  unfold locR; ring

/-- Against a rival at `5/4`, no location in `[−1, 2]` earns more than `3t/4`. -/
theorem ext_dev_vs_right {t c u : ℝ} (ht : 0 < t) (hu0 : -1 ≤ u) (hu1 : u ≤ 2) :
    fullLocPayoff t c u (5 / 4) ≤ 3 * t / 4 := by
  rcases lt_trichotomy u (5 / 4) with h | h | h
  · rw [ext_lt ht hu0 (by norm_num) h, ← ext_value]
    have := (ext_cubic (a := u) (b := 1 - 5 / 4) ht (by linarith)).1
    norm_num at this ⊢
    exact this
  · rw [h]; simp only [fullLocPayoff, lt_irrefl, ↓reduceIte]; positivity
  · rw [ext_gt ht (by norm_num) hu1 h]
    unfold locR
    have e1 : 0 ≤ u - 5 / 4 := by linarith
    have e2 : (3 + (1 - u) - 5 / 4) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
    have : (u - 5 / 4) * (3 + (1 - u) - 5 / 4) ^ 2 ≤ 3 / 4 * (3 / 2) ^ 2 :=
      mul_le_mul (by linarith) e2 (sq_nonneg _) (by norm_num)
    have e3 : t * (1 - (1 - u) - 5 / 4) * (3 + (1 - u) - 5 / 4) ^ 2 / 18 =
        t * ((u - 5 / 4) * (3 + (1 - u) - 5 / 4) ^ 2) / 18 := by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left this ht.le
    nlinarith

/-- Against a rival at `−1/4`, no location in `[−1, 2]` earns more than `3t/4`. -/
theorem ext_dev_vs_left {t c v : ℝ} (ht : 0 < t) (hv0 : -1 ≤ v) (hv1 : v ≤ 2) :
    fullLocPayoff t c v (-1 / 4) ≤ 3 * t / 4 := by
  rcases lt_trichotomy v (-1 / 4) with h | h | h
  · rw [ext_lt ht hv0 (by norm_num) h]
    unfold locR
    have e1 : 0 ≤ -1 / 4 - v := by linarith
    have e2 : (3 + v - (1 - -1 / 4)) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
    have : (-1 / 4 - v) * (3 + v - (1 - -1 / 4)) ^ 2 ≤ 3 / 4 * (3 / 2) ^ 2 :=
      mul_le_mul (by linarith) e2 (sq_nonneg _) (by norm_num)
    have e3 : t * (1 - v - (1 - -1 / 4)) * (3 + v - (1 - -1 / 4)) ^ 2 / 18 =
        t * ((-1 / 4 - v) * (3 + v - (1 - -1 / 4)) ^ 2) / 18 := by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left this ht.le
    nlinarith
  · rw [h]; simp only [fullLocPayoff, lt_irrefl, ↓reduceIte]; positivity
  · rw [ext_gt ht (by norm_num) hv1 h, ← ext_value]
    have := (ext_cubic (a := 1 - v) (b := -1 / 4) ht (by linarith)).1
    norm_num at this ⊢
    exact this

/-- In an equilibrium of the extended location game with `x < y`, the firms are at `−1/4` and
`5/4`. -/
theorem ext_ordered {t c x y : ℝ} (ht : 0 < t) (hx : -1 ≤ x) (hy : y ≤ 2) (hxy : x < y)
    (h1 : ∀ u, -1 ≤ u → u ≤ 2 → fullLocPayoff t c u y ≤ fullLocPayoff t c x y)
    (h2 : ∀ v, -1 ≤ v → v ≤ 2 → fullLocPayoff t c v x ≤ fullLocPayoff t c y x) :
    x = -1 / 4 ∧ y = 5 / 4 := by
  -- firm 1's best reply to `y` is `−(1 + (1 − y))/3`
  have e1 : x = -(1 + (1 - y)) / 3 := by
    by_contra hne
    have hd := h1 (-(1 + (1 - y)) / 3) (by linarith) (by linarith)
    rw [ext_lt ht (by linarith) hy (by linarith), ext_lt ht hx hy hxy] at hd
    have := (ext_cubic (a := x) (b := 1 - y) ht (by linarith)).2 hne
    linarith
  -- firm 2's best reply to `x` is `1 + (1 + x)/3`
  have e2 : 1 - y = -(1 + x) / 3 := by
    by_contra hne
    have hd := h2 (1 - -(1 + x) / 3) (by linarith) (by linarith)
    rw [ext_gt ht hx (by linarith) (by linarith), ext_gt ht hx hy hxy,
      show 1 - (1 - -(1 + x) / 3) = -(1 + x) / 3 by ring] at hd
    have := (ext_cubic (a := 1 - y) (b := x) ht (by linarith)).2 hne
    linarith
  constructor <;> linarith

/-- **Footnote 12(a)** (Tirole, §7.1.3, p. 286), corrected. Extend the city of d'Aspremont et
al. (quadratic costs, two-stage game) to the location space `[−1, 2]`, consumers still uniform
on `[0, 1]`; the stage-2 payoff is the equilibrium profit at prices (7.7)-(7.8)
(`footnote_7_12_a_price`: the UNIQUE stage-2 equilibrium for distinct locations, so no
selection is involved), and `0` at a common location. Then a pair of locations is an
equilibrium iff the firms are at `−1/4` and `5/4`: the analysis IS affected, and the
equilibrium locations lie outside the consumers' segment. -/
theorem footnote_7_12_a {t c : ℝ} (ht : 0 < t) (x y : Set.Icc (-1 : ℝ) 2) :
    IsNashPair (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v)
        (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v) x y ↔
      ((x : ℝ) = -1 / 4 ∧ (y : ℝ) = 5 / 4) ∨ ((x : ℝ) = 5 / 4 ∧ (y : ℝ) = -1 / 4) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [IsNashPair, Subtype.forall, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u, -1 ≤ u → u ≤ 2 → fullLocPayoff t c u y ≤ fullLocPayoff t c x y :=
      fun u a b => h1 u ⟨a, b⟩
    have h2' : ∀ v, -1 ≤ v → v ≤ 2 → fullLocPayoff t c v x ≤ fullLocPayoff t c y x :=
      fun v a b => h2 v ⟨a, b⟩
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact Or.inl (ext_ordered ht hx0 hy1 hlt h1' h2')
    · exfalso
      subst heq
      have h0 : fullLocPayoff t c x x = 0 := by simp [fullLocPayoff]
      rcases hx0.lt_or_eq with hpos | hm
      · have := h1' (-1) le_rfl (by norm_num)
        rw [ext_lt ht le_rfl hx1 hpos, h0] at this
        have : 0 < locR t (-1) (1 - x) := by
          unfold locR
          have : 0 < 1 + x := by linarith
          have e : t * (1 - -1 - (1 - x)) * (3 + -1 - (1 - x)) ^ 2 / 18 =
            t * (1 + x) * (1 + x) ^ 2 / 18 := by ring
          rw [e]; positivity
        linarith
      · have := h1' 2 (by norm_num) le_rfl
        rw [← hm] at this h0
        rw [ext_gt ht le_rfl le_rfl (by norm_num), h0] at this
        have : 0 < locR t (1 - 2) (-1) := by unfold locR; norm_num; positivity
        linarith
    · obtain ⟨e1, e2⟩ := ext_ordered ht hy0 hx1 hgt h2' h1'
      exact Or.inr ⟨e2, e1⟩
  · have v1 : fullLocPayoff t c (-1 / 4) (5 / 4) = 3 * t / 4 := by
      rw [ext_lt ht (by norm_num) (by norm_num) (by norm_num), ← ext_value]; norm_num
    have v2 : fullLocPayoff t c (5 / 4) (-1 / 4) = 3 * t / 4 := by
      rw [ext_gt ht (by norm_num) (by norm_num) (by norm_num), ← ext_value]; norm_num
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun u hu => v1 ▸ ext_dev_vs_right ht hu.1 hu.2,
        fun v hv => v2 ▸ ext_dev_vs_left ht hv.1 hv.2⟩
    · exact ⟨fun u hu => v2 ▸ ext_dev_vs_left ht hu.1 hu.2,
        fun v hv => v1 ▸ ext_dev_vs_right ht hv.1 hv.2⟩

/-- **Footnote 12(a)**, counterexample to the printed claim (Tirole, §7.1.3, p. 286). In the
extended city the maximal-differentiation locations `0, 1` are NOT an equilibrium: against a
rival at `1`, firm 1 earns `t/2` at `0` and `128t/243 > t/2` at `−1/3`. Within `[0, 1]` they
remain the equilibria (`claim_7_1_h_full`). -/
theorem footnote_7_12_a_not_extremes {t c : ℝ} (ht : 0 < t) :
    fullLocPayoff t c 0 1 = t / 2 ∧ fullLocPayoff t c (-1 / 3) 1 = 128 * t / 243 ∧
      t / 2 < 128 * t / 243 ∧
      ¬ IsNashPair (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v)
        (fun u v : Set.Icc (-1 : ℝ) 2 => fullLocPayoff t c u v)
        ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩ := by
  refine ⟨?_, ?_, by linarith, fun h => ?_⟩
  · rw [ext_lt ht (by norm_num) (by norm_num) one_pos]; unfold locR; ring
  · rw [ext_lt ht (by norm_num) (by norm_num) (by norm_num)]; unfold locR; ring
  · rcases (footnote_7_12_a ht _ _).1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> norm_num at h1

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Monopolistic competition

Tirole, *The Theory of Industrial Organization*, §7.2, pp. 287-289.

* `ChamberlinI`, `ChamberlinII`, `ChamberlinIII`, `IsChamberlin` (`claim_7_2_a`): Chamberlin's
  three properties for a symmetric configuration of single-product firms; `chamberlin_instance`:
  independent monopolies with zero profit satisfy all three.
* `salopDemandVec`: the circular-city demand with an arbitrary price vector;
  `mc_salopDemandVec_zero` links it with `salopDemand`. `claim_7_2_a`: the zero-profit
  equilibrium of Salop's model (`f = t/n²`, `p = c + t/n`) satisfies (i) and (ii) but not
  (iii): a price cut by one firm strictly lowers its neighbour's demand.
* `PerfectSymmetry`: the perfect-symmetry axiom of footnote 19; `footnote_7_19_weaker`:
  it follows from (iii); `footnote_7_19`: logit demands (`logitDemand`) satisfy it, and
  `footnote_7_19_logit_not_iii`: they violate (iii), so the axiom is strictly weaker.
* `claim_7_2_b_no_mes`: with `AC = c + f/q` there is no minimum efficient scale;
  `claim_7_2_b`: with a U-shaped average cost and a perfect substitute sold at `p_j`, the only
  output at which firm `i` makes zero (maximal) profit while firm `j` keeps positive sales is
  the efficient scale `q*` at `p = AC(q*)`; `claim_7_2_b_converse`, `claim_7_2_b_instance`.
* `figure_7_3`: tangency of a downward-sloping residual demand with the average-cost curve at
  zero maximal profit implies `q^c < q*` (the "excess capacity" of the conventional wisdom);
  `figure_7_3_instance`. `figure_7_4`: the residual demand for perfect substitutes is flat at
  `p_j` and then decreasing.

Departures (see `docs/corrections.md`): "negligible" in (iii) is formalised as "zero"; the
properties are stated for symmetric configurations, firm `0` being representative.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory Topology

/-! ### Chamberlin's definition (p. 287) -/

/-- Property (i) for a symmetric configuration in which all firms charge `p` (by symmetry
firm `0` is representative): firm `0` faces a downward-sloping demand around `p`. The demand
system `D P j` gives firm `j`'s demand at the price vector `P`. -/
def ChamberlinI (D : (ℕ → ℝ) → ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ ε > 0, StrictAntiOn (fun x => D (Function.update (fun _ => p) 0 x) 0) (Set.Ioo (p - ε) (p + ε))

/-- Property (ii): each firm makes no profit, `(p − c)D − f = 0`. -/
def ChamberlinII (D : (ℕ → ℝ) → ℕ → ℝ) (c f p : ℝ) : Prop :=
  (p - c) * D (fun _ => p) 0 - f = 0

/-- Property (iii), with "negligible" read as "zero": a price change by one firm (firm `0`)
leaves the demand of every other firm `j = 1, …, n − 1` unchanged. -/
def ChamberlinIII (D : (ℕ → ℝ) → ℕ → ℝ) (n : ℕ) (p : ℝ) : Prop :=
  ∀ j ∈ Finset.Ico 1 n, ∀ x, D (Function.update (fun _ => p) 0 x) j = D (fun _ => p) j

/-- **Definition** (Tirole, §7.2, p. 287; Chamberlin 1933). Monopolistic competition: each
firm produces at most one product and (i) faces a downward-sloping demand, (ii) makes no
profit, (iii) has only a negligible effect on the demand of any other firm by changing its
price. -/
def IsChamberlin (D : (ℕ → ℝ) → ℕ → ℝ) (n : ℕ) (c f p : ℝ) : Prop :=
  ChamberlinI D p ∧ ChamberlinII D c f p ∧ ChamberlinIII D n p

/-- The definition is not vacuous: `n` independent monopolies with demand `2 − pⱼ`, zero
marginal cost, fixed cost `1`, all pricing at `1`, satisfy (i)-(iii). -/
theorem chamberlin_instance (n : ℕ) :
    IsChamberlin (fun P j => 2 - P j) n 0 1 1 := by
  refine ⟨⟨1, one_pos, fun u _ v _ huv => ?_⟩, by norm_num [ChamberlinII], ?_⟩
  · simp only [Function.update_self]; linarith
  · intro j hj x
    have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
    simp only [Function.update_of_ne hj0]

/-! ### Salop's zero-profit equilibrium (p. 287) -/

/-- The circular city with an arbitrary price vector: firm `i` sits at `i/n` and charges `P i`;
its demand is the length of the set of consumers for whom it is weakly cheapest among the `n`
firms and affordable (linear transport cost `t`). -/
noncomputable def salopDemandVec (t sbar : ℝ) (n : ℕ) (P : ℕ → ℝ) (i : ℕ) : ℝ :=
  volume.real {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ P i + t * arcDist θ ((i : ℝ) / n) ≤ sbar ∧
    ∀ k ∈ Finset.range n, P i + t * arcDist θ ((i : ℝ) / n) ≤ P k + t * arcDist θ ((k : ℝ) / n)}

/-- Firm `0`'s demand when it charges `q` and every other firm charges `p` is the demand
`salopDemand` of `TIOProductDifferentiation.CircularCity`. -/
theorem mc_salopDemandVec_zero (t sbar : ℝ) (n : ℕ) (q p : ℝ) :
    salopDemandVec t sbar n (Function.update (fun _ => p) 0 q) 0 =
      salopDemand (linT t) sbar n q p := by
  unfold salopDemandVec salopDemand
  congr 1
  ext θ
  simp only [Set.mem_ofPred_eq, Function.update_self, Nat.cast_zero, zero_div, linT]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.1 hk).1; omega
    have := h2 k (Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
    rwa [Function.update_of_ne hk0] at this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [Function.update_of_ne hk0.ne']
      exact h2 k (Finset.mem_Ico.2 ⟨hk0, Finset.mem_range.1 hk⟩)

/-- **Claim** (Tirole, §7.2, p. 287). Properties (i) and (ii) are satisfied by the zero-profit
equilibrium of the Salop model (`n ≥ 2` firms, `f = t/n²`, price `c + t/n`, covered market
`c + 3t/(2n) < s̄`), but (iii) is not: if firm `0` cuts its price by `t/n`, the demand of its
neighbour, firm `1`, strictly falls. -/
theorem claim_7_2_a {t c sbar : ℝ} {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n)
    (hs : c + 3 * t / (2 * n) < sbar) :
    ChamberlinI (salopDemandVec t sbar n) (c + t / n) ∧
      ChamberlinII (salopDemandVec t sbar n) c (t / n ^ 2) (c + t / n) ∧
      ¬ ChamberlinIII (salopDemandVec t sbar n) n (c + t / n) ∧
      salopDemandVec t sbar n (Function.update (fun _ => c + t / n) 0 (c + t / n - t / n)) 1 <
        salopDemandVec t sbar n (fun _ => c + t / n) 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have htn : 0 < t / n := by positivity
  have h3 : 3 * t / (2 * n) = t / n + t / n / 2 := by field_simp; ring
  set p := c + t / n with hp
  -- the strict fall of firm 1's demand
  have hfall : salopDemandVec t sbar n (Function.update (fun _ => p) 0 (p - t / n)) 1 <
      salopDemandVec t sbar n (fun _ => p) 1 := by
    set A := {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ (fun _ => p) 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤
      sbar ∧ ∀ k ∈ Finset.range n, (fun _ => p) 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤
        (fun _ => p) k + t * arcDist θ ((k : ℝ) / n)} with hA
    set P' := Function.update (fun _ => p) 0 (p - t / n) with hP'
    set B := {θ | θ ∈ Set.Icc (0 : ℝ) 1 ∧ P' 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤ sbar ∧
      ∀ k ∈ Finset.range n, P' 1 + t * arcDist θ (((1 : ℕ) : ℝ) / n) ≤
        P' k + t * arcDist θ ((k : ℝ) / n)} with hB
    have hP'1 : P' 1 = p := Function.update_of_ne one_ne_zero _ _
    have hP'le : ∀ k, P' k ≤ p := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hP', Function.update_self]; linarith
      · rw [hP', Function.update_of_ne hk.ne']
    set I := Set.Ioo (1 / (2 * (n : ℝ))) (1 / n) with hI
    have h1n : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2
    have hhalf : 1 / (2 * (n : ℝ)) = 1 / n / 2 := by field_simp
    have hBA : B ⊆ A := by
      rintro θ ⟨h0, h1, h2⟩
      refine ⟨h0, by rw [hP'1] at h1; exact h1, fun k hk => ?_⟩
      have := h2 k hk
      rw [hP'1] at this
      linarith [hP'le k]
    -- a consumer in `I` is within `1/n − θ` of firm 1, and at least that far from all firms
    have hd1 : ∀ θ ∈ I, arcDist θ (((1 : ℕ) : ℝ) / n) = 1 / n - θ := by
      rintro θ ⟨hθ1, hθ2⟩
      rw [hhalf] at hθ1
      unfold arcDist
      rw [Nat.cast_one, abs_of_neg (by linarith), neg_sub]
      exact min_eq_left (by linarith)
    have hdk : ∀ θ ∈ I, ∀ k ∈ Finset.range n, 1 / n - θ ≤ arcDist θ ((k : ℝ) / n) := by
      rintro θ ⟨hθ1, hθ2⟩ k hk
      rw [hhalf] at hθ1
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
      have hkn' : (k : ℝ) / n ≤ 1 - 1 / n := by
        rw [div_le_iff₀ hnr]; field_simp; linarith
      have hk0 : (0 : ℝ) ≤ k / n := by positivity
      unfold arcDist
      refine le_min ?_ ?_
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [Nat.cast_zero, zero_div, sub_zero]
          rw [abs_of_pos (by linarith)]; linarith
        · have : (1 : ℝ) / n ≤ k / n := by
            gcongr; exact_mod_cast hk
          rw [abs_of_neg (by linarith)]; linarith
      · have : |θ - k / n| ≤ 1 - 1 / n + θ := by
          rw [abs_sub_le_iff]; constructor <;> linarith
        linarith
    have hIA : I ⊆ A := by
      intro θ hθ
      have hθ' := hθ
      obtain ⟨hθ1, hθ2⟩ := hθ'
      rw [hhalf] at hθ1
      refine ⟨⟨by linarith [one_div_pos.2 hnr], by linarith⟩, ?_, fun k hk => ?_⟩
      · simp only
        rw [hd1 θ hθ]
        have : t * (1 / n - θ) ≤ t / n / 2 := by
          have : t * (1 / n - θ) = t / n - t * θ := by ring
          rw [this]; nlinarith
        linarith
      · simp only
        rw [hd1 θ hθ]
        have := hdk θ hθ k hk
        nlinarith
    have hIB : Disjoint B I := by
      rw [Set.disjoint_left]
      rintro θ ⟨_, _, h2⟩ hθ
      have h := h2 0 (Finset.mem_range.2 (by omega))
      rw [hP'1, hd1 θ hθ] at h
      rw [hP', Function.update_self, Nat.cast_zero, zero_div] at h
      obtain ⟨hθ1, hθ2⟩ := hθ
      have hθ0 : 0 ≤ θ := by rw [hhalf] at hθ1; linarith [one_div_pos.2 hnr]
      have harc : arcDist θ 0 ≤ θ := by
        unfold arcDist; rw [sub_zero, abs_of_nonneg hθ0]; exact min_le_left _ _
      have : t * arcDist θ 0 ≤ t * θ := mul_le_mul_of_nonneg_left harc ht.le
      have e : t * (1 / n - θ) = t / n - t * θ := by ring
      have : t * θ < t / n := by
        have := mul_lt_mul_of_pos_left hθ2 ht
        rwa [mul_one_div] at this
      linarith
    have hAfin : volume A ≠ ⊤ :=
      (measure_mono (fun θ hθ => hθ.1) |>.trans_lt measure_Icc_lt_top).ne
    have hBfin : volume B ≠ ⊤ :=
      (measure_mono (fun θ hθ => hθ.1) |>.trans_lt measure_Icc_lt_top).ne
    have hIfin : volume I ≠ ⊤ := measure_Ioo_lt_top.ne
    have hvolI : volume.real I = 1 / n / 2 := by
      rw [hI, Real.volume_real_Ioo_of_le (by rw [hhalf]; linarith [one_div_pos.2 hnr]), hhalf]
      ring
    have hunion : volume.real (B ∪ I) = volume.real B + volume.real I :=
      measureReal_union hIB measurableSet_Ioo hBfin hIfin
    have hmono : volume.real (B ∪ I) ≤ volume.real A :=
      measureReal_mono (Set.union_subset hBA hIA) hAfin
    have hpos : 0 < 1 / (n : ℝ) / 2 := by positivity
    change volume.real B < volume.real A
    linarith
  refine ⟨?_, ?_, fun hIII => ?_, hfall⟩
  · -- (i): local demand `(p + t/n − x)/t`
    refine ⟨min (t / n) (sbar - c - 3 * t / (2 * n)), lt_min htn (by linarith),
      fun u hu v hv huv => ?_⟩
    have hε1 := min_le_left (t / n) (sbar - c - 3 * t / (2 * n))
    have hε2 := min_le_right (t / n) (sbar - c - 3 * t / (2 * n))
    set m := min (t / n) (sbar - c - 3 * t / (2 * n)) with hm
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hv1, hv2⟩ := hv
    rw [h3] at hε2
    simp only
    rw [mc_salopDemandVec_zero, mc_salopDemandVec_zero,
      claim_7_1_k_demand ht hn (by linarith) (by linarith) (by linarith),
      claim_7_1_k_demand ht hn (by linarith) (by linarith) (by linarith)]
    exact div_lt_div_of_pos_right (by linarith) ht
  · -- (ii): zero profit
    unfold ChamberlinII
    have e : (fun _ : ℕ => p) = Function.update (fun _ => p) 0 p := by
      rw [Function.update_eq_self]
    have h2n : t / (2 * n) = t / n / 2 := by field_simp
    rw [e, mc_salopDemandVec_zero, salop_lin_demand_self ht hn (by rw [h3] at hs; linarith),
      hp]
    field_simp
    ring
  · have := hIII 1 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) (p - t / n)
    linarith

/-! ### Footnote 19: the perfect-symmetry axiom (p. 287) -/

/-- **Footnote 19** (Tirole, §7.2, p. 287). The perfect-symmetry (absence-of-localization)
axiom for a demand system `D A j` of `n` goods, where `A i ∈ α` collects good `i`'s
instruments (price, advertising level, ...): a change in good `i`'s instruments does not affect
the ratio of good `j`'s sales to good `k`'s sales, for all `j, k ≠ i` (cross-multiplied, so
that zero sales are allowed). -/
def PerfectSymmetry {α : Type*} (D : (ℕ → α) → ℕ → ℝ) (n : ℕ) (A : ℕ → α) : Prop :=
  ∀ i < n, ∀ x : α, ∀ j < n, ∀ k < n, j ≠ i → k ≠ i →
    D (Function.update A i x) j * D A k = D A j * D (Function.update A i x) k

/-- **Footnote 19** (p. 287): the axiom is implied by property (iii) (no cross effects at all):
it is a weaker property. -/
theorem footnote_7_19_weaker {α : Type*} {D : (ℕ → α) → ℕ → ℝ} {n : ℕ} {A : ℕ → α}
    (h : ∀ i < n, ∀ x : α, ∀ j < n, j ≠ i → D (Function.update A i x) j = D A j) :
    PerfectSymmetry D n A := by
  intro i hi x j hj k hk hji hki
  rw [h i hi x j hj hji, h i hi x k hk hki]

/-- Logit (multinomial) demand: good `j`'s share `exp(v(A j)) / Σₖ exp(v(A k))`. -/
noncomputable def logitDemand {α : Type*} (v : α → ℝ) (n : ℕ) (A : ℕ → α) (j : ℕ) : ℝ :=
  Real.exp (v (A j)) / ∑ k ∈ Finset.range n, Real.exp (v (A k))

/-- **Footnote 19**, instance: logit demands satisfy the perfect-symmetry axiom at every
instrument profile. -/
theorem footnote_7_19 {α : Type*} (v : α → ℝ) (n : ℕ) (A : ℕ → α) :
    PerfectSymmetry (logitDemand v n) n A := by
  intro i _ x j _ k _ hji hki
  unfold logitDemand
  rw [Function.update_of_ne hji, Function.update_of_ne hki]
  ring

/-- Logit demands violate (iii): with two goods priced at `0` (utility `−p`), raising good
`0`'s price to `1` raises good `1`'s demand from `1/2`. So the axiom is strictly weaker than
(iii). -/
theorem footnote_7_19_logit_not_iii :
    logitDemand (fun p : ℝ => -p) 2 (fun _ => 0) 1 = 1 / 2 ∧
      logitDemand (fun p : ℝ => -p) 2 (Function.update (fun _ => 0) 0 1) 1 ≠ 1 / 2 := by
  unfold logitDemand
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.update_self, Function.update_of_ne one_ne_zero, neg_zero, Real.exp_zero]
  refine ⟨by norm_num, fun h => ?_⟩
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  rw [div_eq_iff (by positivity)] at h
  have : Real.exp (-1) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at this
  norm_num at this

/-! ### Excess capacity (p. 288) -/

/-- **Claim** (Tirole, §7.2, p. 288). In the location example the average cost is
`c + f/q`, strictly decreasing for `f > 0`: there is no minimum efficient scale
(`q* = +∞`). -/
theorem claim_7_2_b_no_mes {c f : ℝ} (hf : 0 < f) :
    StrictAntiOn (fun q => c + f / q) (Set.Ioi 0) ∧
      ¬ ∃ qs > 0, ∀ q > 0, c + f / qs ≤ c + f / q := by
  refine ⟨fun u hu v hv huv => ?_, fun ⟨qs, hqs, h⟩ => ?_⟩
  · simp only
    have := div_lt_div_of_pos_left hf (Set.mem_Ioi.1 hu) huv
    linarith
  · have := h (2 * qs) (by linarith)
    have := div_lt_div_of_pos_left hf hqs (show qs < 2 * qs by linarith)
    linarith

/-- **Claim** (Tirole, §7.2, p. 288): the flaw in the excess-capacity argument. Firm `i` has a
U-shaped average cost `AC`, strictly decreasing on `(0, q*]` and strictly increasing on
`[q*, ∞)`. Firm `j` sells the same good at `p_j`, so firm `i`'s residual demand is flat at
`p_j` up to the market demand `D(p_j)` (figure 7.4). If firm `i` produces `qᵢ ∈ (0, D(p_j))`
at `p_j` (so firm `j` keeps the positive quantity `D(p_j) − qᵢ`), makes zero profit there,
and cannot make a positive profit at any output on the flat part, then `qᵢ = q*` and
`p_j = AC(q*)`: firm `i` produces at the efficient scale, with no excess capacity. -/
theorem claim_7_2_b {AC : ℝ → ℝ} {qs pj Dj qi : ℝ} (hqs : 0 < qs)
    (hdec : StrictAntiOn AC (Set.Ioc 0 qs)) (hinc : StrictMonoOn AC (Set.Ici qs))
    (hqi : 0 < qi) (hqiD : qi < Dj) (hzero : (pj - AC qi) * qi = 0)
    (hmax : ∀ q, 0 < q → q < Dj → (pj - AC q) * q ≤ 0) :
    qi = qs ∧ pj = AC qs := by
  have hpj : pj = AC qi := by
    rcases mul_eq_zero.1 hzero with h | h
    · linarith
    · linarith
  -- `AC qs` is the minimum of `AC`
  have hmin : ∀ q, 0 < q → AC qs ≤ AC q := by
    intro q hq
    rcases le_total q qs with h | h
    · rcases h.lt_or_eq with h | h
      · exact (hdec ⟨hq, h.le⟩ ⟨hqs, le_rfl⟩ h).le
      · rw [h]
    · rcases h.lt_or_eq with h | h
      · exact (hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h).le
      · rw [h]
  have hle : ∀ q, 0 < q → q < Dj → pj ≤ AC q := by
    intro q hq hqD
    by_contra hlt
    push Not at hlt
    have := mul_pos (sub_pos.2 hlt) hq
    linarith [hmax q hq hqD]
  rcases lt_or_ge qs Dj with hD | hD
  · -- `q*` is available on the flat part: `p_j ≤ AC(q*) ≤ AC(qᵢ) = p_j`
    have h1 := hle qs hqs hD
    have h2 := hmin qi hqi
    have heq : AC qi = AC qs := by linarith
    refine ⟨?_, by linarith⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hdec ⟨hqi, h.le⟩ ⟨hqs, le_rfl⟩ h]
    · linarith [hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h]
  · -- otherwise a larger output on the flat part has lower average cost
    exfalso
    have hm : AC ((qi + Dj) / 2) < AC qi :=
      hdec ⟨hqi, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith [hle ((qi + Dj) / 2) (by linarith) (by linarith)]

/-- **Claim** (Tirole, §7.2, p. 288), converse: if the flat part extends beyond `q*`
(`q* < D(p_j)`) and `p_j = AC(q*)`, then producing `q*` leaves firm `j` the positive quantity
`D(p_j) − q*`, gives firm `i` zero profit, and no output on the flat part gives positive
profit. -/
theorem claim_7_2_b_converse {AC : ℝ → ℝ} {qs Dj : ℝ} (hqs : 0 < qs)
    (hdec : StrictAntiOn AC (Set.Ioc 0 qs)) (hinc : StrictMonoOn AC (Set.Ici qs))
    (hD : qs < Dj) :
    0 < Dj - qs ∧ (AC qs - AC qs) * qs = 0 ∧
      ∀ q, 0 < q → q < Dj → (AC qs - AC q) * q ≤ 0 := by
  refine ⟨by linarith, by ring, fun q hq _ => mul_nonpos_of_nonpos_of_nonneg ?_ hq.le⟩
  rcases le_total q qs with h | h
  · rcases h.lt_or_eq with h | h
    · linarith [hdec ⟨hq, h.le⟩ ⟨hqs, le_rfl⟩ h]
    · rw [h]; simp
  · rcases h.lt_or_eq with h | h
    · linarith [hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h]
    · rw [h]; simp

/-- The U-shape hypotheses have an instance: `AC(q) = q + 1/q`, with `q* = 1`. -/
theorem claim_7_2_b_instance :
    StrictAntiOn (fun q : ℝ => q + q⁻¹) (Set.Ioc 0 1) ∧
      StrictMonoOn (fun q : ℝ => q + q⁻¹) (Set.Ici 1) := by
  refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
  · obtain ⟨hu0, _⟩ := hu
    obtain ⟨hv0, hv1⟩ := hv
    simp only
    have huv1 : u * v < 1 := by nlinarith
    have e : u + u⁻¹ - (v + v⁻¹) = (v - u) * (1 - u * v) / (u * v) := by field_simp; ring
    have : 0 < (v - u) * (1 - u * v) / (u * v) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  · have hu1 : (1 : ℝ) ≤ u := hu
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    simp only
    have huv1 : 1 < u * v := by nlinarith
    have e : v + v⁻¹ - (u + u⁻¹) = (v - u) * (u * v - 1) / (u * v) := by
      field_simp; ring
    have : 0 < (v - u) * (u * v - 1) / (u * v) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith

/-- **Figure 7.3** (Tirole, §7.2, p. 288): the conventional wisdom. If firm `i`'s residual
inverse demand `P` is downward sloping at `q^c > 0` (`P'(q^c) < 0`), its maximal profit
`(P(q) − AC(q))q` is zero and attained at `q^c` (tangency of residual demand and average
cost), and average cost is differentiable at `q^c` and strictly increasing on `[q*, ∞)`, then
`AC'(q^c) = P'(q^c) < 0` and `q^c < q*`: output falls short of the efficient scale. -/
theorem figure_7_3 {P AC : ℝ → ℝ} {qc qs dP dA : ℝ} (hqc : 0 < qc)
    (hzero : P qc = AC qc) (hle : ∀ q, 0 < q → (P q - AC q) * q ≤ 0)
    (hP : HasDerivAt P dP qc) (hdP : dP < 0) (hA : HasDerivAt AC dA qc)
    (hinc : StrictMonoOn AC (Set.Ici qs)) :
    dA = dP ∧ dA < 0 ∧ qc < qs := by
  have hloc : IsLocalMax (fun q => P q - AC q) qc := by
    filter_upwards [eventually_gt_nhds hqc] with q hq
    have := hle q hq
    have h : P q - AC q ≤ 0 := by
      by_contra h'
      push Not at h'
      linarith [mul_pos h' hq]
    simp only [hzero, sub_self]
    exact h
  have hd := hloc.hasDerivAt_eq_zero (hP.sub hA)
  have heq : dA = dP := by linarith
  refine ⟨heq, by linarith, ?_⟩
  by_contra hge
  push Not at hge
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hA).mono_left
    (nhdsWithin_mono qc (fun y (hy : y ∈ Set.Ioi qc) => ne_of_gt hy))
  have hev : ∀ᶠ y in 𝓝[>] qc, slope AC qc y < 0 ∧ qc < y :=
    (hslope.eventually (gt_mem_nhds (by linarith : dA < 0))).and self_mem_nhdsWithin
  obtain ⟨y, hy, hqy⟩ := hev.exists
  rw [slope_def_field] at hy
  have := hinc (Set.mem_Ici.2 hge) (Set.mem_Ici.2 (by linarith)) hqy
  have : 0 < (AC y - AC qc) / (y - qc) := div_pos (by linarith) (by linarith)
  linarith

/-- The hypotheses of figure 7.3 have an instance: `AC(q) = q + 1/q` (`q* = 1`) and the
residual demand `P(q) = 4 − 3q`, tangent to `AC` at `q^c = 1/2`. -/
theorem figure_7_3_instance :
    (fun q : ℝ => 4 - 3 * q) (1 / 2) = (fun q : ℝ => q + q⁻¹) (1 / 2) ∧
      (∀ q : ℝ, 0 < q → ((4 - 3 * q) - (q + q⁻¹)) * q ≤ 0) ∧
      HasDerivAt (fun q : ℝ => 4 - 3 * q) (-3) (1 / 2) ∧
      HasDerivAt (fun q : ℝ => q + q⁻¹) (1 + -((1 / 2) ^ 2)⁻¹) (1 / 2) ∧
      StrictMonoOn (fun q : ℝ => q + q⁻¹) (Set.Ici 1) := by
  refine ⟨by norm_num, fun q hq => ?_, ?_, ?_, claim_7_2_b_instance.2⟩
  · have e : ((4 - 3 * q) - (q + q⁻¹)) * q = -(2 * q - 1) ^ 2 := by field_simp; ring
    rw [e]; nlinarith [sq_nonneg (2 * q - 1)]
  · have := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).const_sub 4
    simpa using this
  · exact (hasDerivAt_id _).add (hasDerivAt_inv (by norm_num))

/-- **Figure 7.4** (Tirole, §7.2, p. 288): the demand curve for perfectly substitutable goods.
If the market inverse demand `Pm` is strictly decreasing with `Pm(Q) = p_j`, firm `i`'s residual
inverse demand `min(p_j, Pm(q))` is flat at `p_j` up to `Q` and strictly decreasing beyond. -/
theorem figure_7_4 {Pm : ℝ → ℝ} {pj Q : ℝ} (hPm : StrictAnti Pm) (hQ : Pm Q = pj) :
    (∀ q, q ≤ Q → min pj (Pm q) = pj) ∧ StrictAntiOn (fun q => min pj (Pm q)) (Set.Ici Q) := by
  refine ⟨fun q hq => min_eq_left (hQ ▸ hPm.antitone hq), fun u hu v hv huv => ?_⟩
  have hu' : Pm u ≤ pj := hQ ▸ hPm.antitone (Set.mem_Ici.1 hu)
  have hv' : Pm v ≤ pj := hQ ▸ hPm.antitone (Set.mem_Ici.1 hv)
  simp only [min_eq_right hu', min_eq_right hv']
  exact hPm huv

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Informative advertising in oligopoly: Grossman-Shapiro

Tirole, *The Theory of Industrial Organization*, §7.3.2.2-§7.4, pp. 292-295.

The linear city of §7.1 (`LinearCity`): firms at `0` and `1`, consumers uniform on `[0, 1]`,
gross surplus `s̄`, linear transport cost `t`, unit cost `c`. A consumer can buy from firm `i`
only if he receives one of its ads; firm `i` reaches the fraction `Φᵢ` of consumers, independently
of location and of the rival's ads, at cost `aΦᵢ²/2`.

* `gsTurf`, `gsCommon`, `gsDemand`, `gsProfit`: the demand of a firm (its turf, reached by it
  only, plus its share of the common, fully informed, market, with finite `s̄`) and the profit
  game in `(pᵢ, Φᵢ) ∈ ℝ × [0, 1]`. `gs_turf₁`, `gs_turf₂`, `gs_common₁`, `gs_common₂` derive these
  demands from the measure-theoretic demands of `LinearCity`.
* `claim_7_3_g`: `D₁ = Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t]` when `|p₂ − p₁| ≤ t` and the turf buys.
* `claim_7_3_h`: the elasticity at a symmetric point is `Φp/((2 − Φ)t)`, increasing in `Φ`.
* `claim_7_3_i`, `eq_7_13`, `eq_7_14`: the first-order conditions.
* `claim_7_3_j`, `eq_7_15`, `eq_7_16`, `eq_7_17`: the symmetric solution of the first-order
  conditions; `claim_7_3_j_nash`: it is a Nash equilibrium of the game, given `a ≥ t/2`,
  `s̄ ≥ c + t + √(2at)` (the turf buys) and `(1 − Φ^c)(s̄ − c − t) ≤ aΦ^c` (serving the turf alone
  does not pay); `claim_7_3_j_instance`.
* `footnote_7_27`: for `a ≤ t/2` the full-information configuration `p = c + t`, `Φ = 1` is an
  equilibrium; for `a < t/2` the formula (7.16) exceeds `1`; for `s̄ > c + 2t` the competitive
  equilibrium exists for all `a` close enough to `t/2`; `footnote_7_27_large_sbar`: for large
  `s̄` the profile (7.15)-(7.16) is not an equilibrium.
* `claim_7_3_k` (`_price`, `_not_as_rapidly`, `_absolute_false`, `_adv`, `_profit`, `_direct`):
  comparative statics; `footnote_7_28`: a small advertising tax helps the firms, a prohibition
  hurts them. `claim_7_3_m`: the stylized-fact correlations.
* `footnote_7_29`, `footnote_7_29_avg`: the welfare optimum `Φ*`; `claim_7_3_l`: `Φ^c > Φ*` near
  `a = t/2`, `Φ^c < Φ*` for small `(λa, λt)`; `claim_7_3_l_instances`: both cases at genuine
  equilibria; `claim_7_3_l_stealing`: the business-stealing transport savings.

Departures (see `docs/corrections.md`): independence of the two firms' ads; the equilibrium
needs explicit conditions on `s̄` (the "competitive case" of footnote 27 depends on `s̄`, not
only on `a`); "not as rapidly" is proved in proportional terms (the absolute version fails
for `a > 2t`).
-/

namespace TIO.ProductDifferentiation

open MeasureTheory Filter Topology TIO.ShortRunPriceCompetition

/-! ### The model (p. 292) -/

/-- Turf demand: the consumers of `[0, 1]` reached by the firm only who buy at price `p`, i.e.
those within distance `(s̄ − p)/t` of the firm. -/
noncomputable def gsTurf (t sbar p : ℝ) : ℝ := clamp01 ((sbar - p) / t)

/-- Common demand: the fully informed consumers who buy from the firm at price `p` against the
rival's `q`. -/
noncomputable def gsCommon (t sbar p q : ℝ) : ℝ :=
  clamp01 (min ((q - p + t) / (2 * t)) ((sbar - p) / t))

/-- Demand of a firm reaching `Φ` with price `p` against a rival reaching `Ψ` with price `q`,
ads being independent: `Φ[(1 − Ψ)·turf + Ψ·common]`. -/
noncomputable def gsDemand (t sbar Φ Ψ p q : ℝ) : ℝ :=
  Φ * ((1 - Ψ) * gsTurf t sbar p + Ψ * gsCommon t sbar p q)

/-- Profit in the game where each firm chooses `(pᵢ, Φᵢ) ∈ ℝ × [0, 1]` (Tirole, p. 293), with
advertising cost `aΦᵢ²/2`. -/
noncomputable def gsProfit (t c a sbar : ℝ) (own rival : ℝ × Set.Icc (0 : ℝ) 1) : ℝ :=
  gsDemand t sbar own.2 rival.2 own.1 rival.1 * (own.1 - c) - a * (own.2 : ℝ) ^ 2 / 2

/-- Firm 1's turf demand derived from the linear city: consumers with `p + tx ≤ s̄`. -/
theorem gs_turf₁ {t sbar p : ℝ} (ht : 0 < t) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 0 x ≤ sbar} = gsTurf t sbar p := by
  rw [lc_set_congr (Q := fun x => x ≤ (sbar - p) / t), lc_vol_le]
  · rfl
  intro x hx
  unfold linCost
  rw [sub_zero, abs_of_nonneg hx.1, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Firm 2's turf demand derived from the linear city: consumers with `p + t(1 − x) ≤ s̄`. -/
theorem gs_turf₂ {t sbar p : ℝ} (ht : 0 < t) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 1 x ≤ sbar} = gsTurf t sbar p := by
  rw [lc_set_congr (Q := fun x => 1 - (sbar - p) / t ≤ x), lc_vol_ge, sub_sub_cancel]
  · rfl
  intro x hx
  unfold linCost
  rw [abs_of_nonpos (by linarith [hx.2]), sub_le_comm, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Firm 1's common demand derived from the linear city (`cityDemand`). -/
theorem gs_common₁ {t sbar p q : ℝ} (ht : 0 < t) :
    cityDemand sbar (linCost t p 0) (linCost t q 1) = gsCommon t sbar p q := by
  unfold cityDemand
  rw [lc_set_congr (Q := fun x => x ≤ min ((q - p + t) / (2 * t)) ((sbar - p) / t)), lc_vol_le]
  · rfl
  intro x hx
  unfold linCost
  rw [sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2]), le_min_iff,
    le_div_iff₀ (by positivity), le_div_iff₀ ht]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Firm 2's common demand derived from the linear city (`cityDemand`). -/
theorem gs_common₂ {t sbar p q : ℝ} (ht : 0 < t) :
    cityDemand sbar (linCost t q 1) (linCost t p 0) = gsCommon t sbar q p := by
  unfold cityDemand
  rw [lc_set_congr
    (Q := fun x => max (1 - (p - q + t) / (2 * t)) (1 - (sbar - q) / t) ≤ x), lc_vol_ge]
  · unfold gsCommon
    congr 1
    rcases le_total ((p - q + t) / (2 * t)) ((sbar - q) / t) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  intro x hx
  unfold linCost
  rw [sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2]), max_le_iff, sub_le_comm,
    sub_le_comm (b := (sbar - q) / t), le_div_iff₀ (by positivity), le_div_iff₀ ht]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The game's demands are those of the linear city with independent ads, for both firms. -/
theorem gs_demand_eq {t sbar Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) :
    Φ₁ * ((1 - Φ₂) * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ 0 x ≤ sbar} +
        Φ₂ * cityDemand sbar (linCost t p₁ 0) (linCost t p₂ 1)) = gsDemand t sbar Φ₁ Φ₂ p₁ p₂ ∧
      Φ₂ * ((1 - Φ₁) * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₂ 1 x ≤ sbar} +
        Φ₁ * cityDemand sbar (linCost t p₂ 1) (linCost t p₁ 0)) =
        gsDemand t sbar Φ₂ Φ₁ p₂ p₁ := by
  rw [gs_turf₁ ht, gs_common₁ ht, gs_turf₂ ht, gs_common₂ ht]
  exact ⟨rfl, rfl⟩

/-- **Model, advertising technology** (Tirole, §7.3.2.2, p. 292). Butters' technology
`A(Φ) = c' ln(1/(1 − Φ))` has `A' = c'/(1 − Φ) > 0` and `A'' = c'/(1 − Φ)² > 0` on `Φ < 1`;
the quadratic technology `aΦ²/2` has maximal expenditure `a/2` on `[0, 1]`. -/
theorem gs_technology {c' a Φ : ℝ} (hc' : 0 < c') (hΦ : Φ < 1) (ha : 0 ≤ a) :
    HasDerivAt (buttersCostPerConsumer c') (c' / (1 - Φ)) Φ ∧ 0 < c' / (1 - Φ) ∧
      HasDerivAt (fun y => c' / (1 - y)) (c' / (1 - Φ) ^ 2) Φ ∧ 0 < c' / (1 - Φ) ^ 2 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, a * y ^ 2 / 2 ≤ a / 2 := by
  have hu : 0 < 1 - Φ := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) Φ := by
    simpa using (hasDerivAt_id Φ).const_sub 1
  refine ⟨?_, div_pos hc' hu, ?_, by positivity, fun y hy => ?_⟩
  · have e : buttersCostPerConsumer c' = fun y => -(c' * Real.log (1 - y)) := by
      funext y; unfold buttersCostPerConsumer; rw [one_div, Real.log_inv]; ring
    rw [e]
    convert ((h1.log hu.ne').const_mul c').neg using 1
    field_simp
  · convert (h1.inv hu.ne').const_mul c' using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp
  · have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith

/-! ### Demand and elasticity (pp. 292-293) -/

/-- **Claim** (Tirole, §7.3.2.2, pp. 292-293). Firm 1's potential demand has size `Φ₁`; the
fraction `1 − Φ₂` of it is its turf and the fraction `Φ₂` is fully informed. When the turf buys
(`p₁ + t ≤ s̄`) and `|p₂ − p₁| ≤ t`, firm 1's demand (derived from the linear city) is
`D₁ = Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t]`. -/
theorem claim_7_3_g {t sbar Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) (h₁ : p₂ - p₁ ≤ t)
    (h₂ : p₁ - p₂ ≤ t) (hs : p₁ + t ≤ sbar) :
    Φ₁ * ((1 - Φ₂) * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p₁ 0 x ≤ sbar} +
        Φ₂ * cityDemand sbar (linCost t p₁ 0) (linCost t p₂ 1)) =
      Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) := by
  rw [(gs_demand_eq ht).1, gsDemand, gsTurf, gsCommon]
  have hT : 1 ≤ (sbar - p₁) / t := by rw [le_div_iff₀ ht]; linarith
  have hx1 : (p₂ - p₁ + t) / (2 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx0 : 0 ≤ (p₂ - p₁ + t) / (2 * t) := div_nonneg (by linarith) (by positivity)
  rw [clamp01_of_one_le hT, min_eq_left (hx1.trans hT), clamp01_of_mem hx0 hx1, mul_one]

theorem gs_half {t : ℝ} (ht : 0 < t) (q : ℝ) : (q - q + t) / (2 * t) = 1 / 2 := by
  rw [sub_self, zero_add, mul_comm, ← div_div, div_self ht.ne']

/-- Firm 1's demand in the region of `claim_7_3_g`. -/
noncomputable def gsDemandInt (t Φ₁ Φ₂ p₁ p₂ : ℝ) : ℝ :=
  Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t)))

/-- **Claim** (Tirole, §7.3.2.2, p. 293). `∂D₁/∂p₁ = −Φ₁Φ₂/2t`; at `p₁ = p₂ = p`,
`Φ₁ = Φ₂ = Φ ∈ (0, 1]` the elasticity is `ε₁ = −(∂D₁/∂p₁)/(D₁/p₁) = Φp/((2 − Φ)t)`, which is
strictly increasing in `Φ` on `[0, 1]` (for `p > 0`), hence increasing with advertising. -/
theorem claim_7_3_h {t : ℝ} (ht : 0 < t) :
    (∀ Φ₁ Φ₂ p₁ p₂ : ℝ,
      HasDerivAt (fun y => gsDemandInt t Φ₁ Φ₂ y p₂) (-(Φ₁ * Φ₂) / (2 * t)) p₁) ∧
    (∀ Φ p : ℝ, 0 < Φ → Φ ≤ 1 → p ≠ 0 →
      -(-(Φ * Φ) / (2 * t)) / (gsDemandInt t Φ Φ p p / p) = Φ * p / ((2 - Φ) * t)) ∧
    ∀ p : ℝ, 0 < p → StrictMonoOn (fun Φ => Φ * p / ((2 - Φ) * t)) (Set.Icc 0 1) := by
  refine ⟨fun Φ₁ Φ₂ p₁ p₂ => ?_, fun Φ p hΦ hΦ1 hp => ?_, fun p hp Φ hΦ Φ' hΦ' hlt => ?_⟩
  · have h := ((hasDerivAt_id p₁).const_mul (-(Φ₁ * Φ₂) / (2 * t))).const_add
      (Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ + t) / (2 * t))))
    convert h using 1
    · funext y; unfold gsDemandInt; simp only [id]; field_simp; ring
    · ring
  · have h2 : 0 < 2 - Φ := by linarith
    have hD : gsDemandInt t Φ Φ p p = Φ * (2 - Φ) / 2 := by
      unfold gsDemandInt; rw [gs_half ht]; ring
    rw [hD]
    field_simp
  · simp only
    have h1 : 0 < (2 - Φ) * t := mul_pos (by linarith [hΦ.2]) ht
    have h2 : 0 < (2 - Φ') * t := mul_pos (by linarith [hΦ'.2]) ht
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [mul_pos hp ht]

/-! ### First-order conditions (p. 293) -/

/-- Firm 1's profit in the region of `claim_7_3_g`, with quadratic advertising cost. -/
noncomputable def gsProfitInt (t c a Φ₁ Φ₂ p₁ p₂ : ℝ) : ℝ :=
  gsDemandInt t Φ₁ Φ₂ p₁ p₂ * (p₁ - c) - a * Φ₁ ^ 2 / 2

/-- **Claim** (Tirole, §7.3.2.2, p. 293). The partial derivatives of firm 1's objective
`Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t](p₁ − c) − aΦ₁²/2` in `p₁` and in `Φ₁`. -/
theorem claim_7_3_i {t c a Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => gsProfitInt t c a Φ₁ Φ₂ y p₂)
        (gsDemandInt t Φ₁ Φ₂ p₁ p₂ - Φ₁ * Φ₂ * (p₁ - c) / (2 * t)) p₁ ∧
      HasDerivAt (fun y => gsProfitInt t c a y Φ₂ p₁ p₂)
        (((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c) - a * Φ₁) Φ₁ := by
  refine ⟨?_, ?_⟩
  · have hD := (claim_7_3_h ht).1 Φ₁ Φ₂ p₁ p₂
    have h := (hD.mul ((hasDerivAt_id p₁).sub_const c)).sub_const (a * Φ₁ ^ 2 / 2)
    convert h using 1
    · funext y; unfold gsProfitInt; simp only [Pi.mul_apply, id]
    · simp only [id]; ring
  · have h := ((hasDerivAt_id Φ₁).mul_const
      (((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c))).sub
      (((hasDerivAt_id Φ₁).mul (hasDerivAt_id Φ₁)).const_mul a |>.div_const 2)
    convert h using 1
    · funext y; unfold gsProfitInt gsDemandInt; simp only [Pi.sub_apply, Pi.mul_apply, id]; ring
    · simp only [id]; ring

/-- **Equation (7.13)** (Tirole, §7.3.2.2, p. 293). For `Φ₁, Φ₂ > 0` the price first-order
condition holds iff `p₁ = (p₂ + t + c)/2 + ((1 − Φ₂)/Φ₂)t`; this pricing policy does not
depend on the firm's own advertising level `Φ₁`. -/
theorem eq_7_13 {t c Φ₁ Φ₂ p₁ p₂ : ℝ} (ht : 0 < t) (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂) :
    gsDemandInt t Φ₁ Φ₂ p₁ p₂ - Φ₁ * Φ₂ * (p₁ - c) / (2 * t) = 0 ↔
      p₁ = (p₂ + t + c) / 2 + (1 - Φ₂) / Φ₂ * t := by
  unfold gsDemandInt
  have key : Φ₁ * ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) - Φ₁ * Φ₂ * (p₁ - c) / (2 * t) =
      Φ₁ * Φ₂ / t * ((p₂ + t + c) / 2 + (1 - Φ₂) / Φ₂ * t - p₁) := by
    field_simp; ring
  rw [key, mul_eq_zero, sub_eq_zero, eq_comm]
  have : Φ₁ * Φ₂ / t ≠ 0 := by positivity
  tauto

/-- **Equation (7.14)** (Tirole, §7.3.2.2, p. 293). For `a > 0` the advertising first-order
condition holds iff `Φ₁ = (1/a)(p₁ − c)[1 − Φ₂ + Φ₂(p₂ − p₁ + t)/2t]`: the marginal cost `aΦ₁`
equals the margin times the probability of sale. -/
theorem eq_7_14 {t c a Φ₁ Φ₂ p₁ p₂ : ℝ} (ha : 0 < a) :
    ((1 - Φ₂) + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c) - a * Φ₁ = 0 ↔
      Φ₁ = 1 / a * (p₁ - c) * (1 - Φ₂ + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) := by
  constructor
  · intro h
    have e : 1 / a * (p₁ - c) * (1 - Φ₂ + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) =
        ((1 - Φ₂ + Φ₂ * ((p₂ - p₁ + t) / (2 * t))) * (p₁ - c)) / a := by ring
    rw [e, eq_div_iff ha.ne']
    linarith
  · intro h; rw [h]; field_simp; ring

/-! ### The symmetric equilibrium (p. 293) -/

/-- `Φ^c = 2/(1 + √(2a/t))`, (7.16). -/
noncomputable def gsPhiC (a t : ℝ) : ℝ := 2 / (1 + Real.sqrt (2 * a / t))

/-- `p^c = c + √(2at)`, (7.15). -/
noncomputable def gsPriceC (c a t : ℝ) : ℝ := c + Real.sqrt (2 * a * t)

/-- `Π^c = 2a/(1 + √(2a/t))²`, (7.17). -/
noncomputable def gsProfitC (a t : ℝ) : ℝ := 2 * a / (1 + Real.sqrt (2 * a / t)) ^ 2

theorem gs_sqrt_sq {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) : Real.sqrt (2 * a / t) ^ 2 = 2 * a / t :=
  Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two ha) ht.le)

theorem gs_sqrt_mul {a t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * a * t) = t * Real.sqrt (2 * a / t) := by
  have : 2 * a * t = t ^ 2 * (2 * a / t) := by field_simp
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

/-- **Equation (7.15)** (Tirole, §7.3.2.2, p. 293). `p^c = c + t(2 − Φ^c)/Φ^c = c + √(2at)`. -/
theorem eq_7_15 {c a t : ℝ} (ht : 0 < t) :
    gsPriceC c a t = c + t * (2 - gsPhiC a t) / gsPhiC a t := by
  unfold gsPriceC gsPhiC
  rw [gs_sqrt_mul ht]
  have : 0 < 1 + Real.sqrt (2 * a / t) := by positivity
  field_simp
  ring

/-- **Equation (7.16)** (Tirole, §7.3.2.2, p. 293). `Φ^c = 2/(1 + √(2a/t))` lies in `(0, 1]`
exactly when `a ≥ t/2` (and in `(0, 1)` when `a > t/2`). -/
theorem eq_7_16 {a t : ℝ} (ht : 0 < t) :
    0 < gsPhiC a t ∧ (gsPhiC a t ≤ 1 ↔ t / 2 ≤ a) ∧ (gsPhiC a t < 1 ↔ t / 2 < a) := by
  unfold gsPhiC
  have hu := Real.sqrt_nonneg (2 * a / t)
  have hpos : 0 < 1 + Real.sqrt (2 * a / t) := by positivity
  have e1 : 1 ≤ Real.sqrt (2 * a / t) ↔ t / 2 ≤ a := by
    rw [Real.one_le_sqrt, le_div_iff₀ ht]; constructor <;> intro h <;> linarith
  have e2 : 1 < Real.sqrt (2 * a / t) ↔ t / 2 < a := by
    rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hpos, ← e1]; constructor <;> intro h <;> linarith
  · rw [div_lt_one hpos, ← e2]; constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §7.3.2.2, p. 293). Solving (7.13) and (7.14) at a symmetric profile
`(p, Φ)`, `Φ ∈ (0, 1]`: both first-order conditions hold iff `p = p^c = c + √(2at)` and
`Φ = Φ^c = 2/(1 + √(2a/t))`. -/
theorem claim_7_3_j {t c a p Φ : ℝ} (ht : 0 < t) (ha : 0 < a) (hΦ : 0 < Φ) (hΦ1 : Φ ≤ 1) :
    (gsDemandInt t Φ Φ p p - Φ * Φ * (p - c) / (2 * t) = 0 ∧
      ((1 - Φ) + Φ * ((p - p + t) / (2 * t))) * (p - c) - a * Φ = 0) ↔
      p = gsPriceC c a t ∧ Φ = gsPhiC a t := by
  rw [eq_7_13 ht hΦ hΦ]
  set u := Real.sqrt (2 * a / t) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * a / t := gs_sqrt_sq ht ha.le
  have hau : 2 * a = t * u ^ 2 := by rw [hu2]; field_simp
  have hpc : gsPriceC c a t = c + t * u := by rw [gsPriceC, gs_sqrt_mul ht]
  have hpos : 0 < 1 + u := by positivity
  rw [hpc, gsPhiC, ← hu, gs_half ht]
  constructor
  · rintro ⟨h1, h2⟩
    have e : (1 - Φ) / Φ * t * Φ = (1 - Φ) * t := by field_simp
    have em : (p - c) * Φ = t * (2 - Φ) := by linear_combination 2 * Φ * h1 + 2 * e
    have h3 : 2 * a * Φ ^ 2 = t * (2 - Φ) ^ 2 := by
      linear_combination (-2 * Φ) * h2 + (2 - Φ) * em
    have h4 : (Φ * u) ^ 2 = (2 - Φ) ^ 2 := by
      rw [mul_pow, hu2]; field_simp; linarith [h3]
    have h5 : Φ * u = 2 - Φ := (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).1 h4
    have hΦe : Φ = 2 / (1 + u) := by rw [eq_div_iff hpos.ne']; linarith
    refine ⟨?_, hΦe⟩
    have : (p - c) * Φ = t * u * Φ := by rw [em]; linear_combination (-t) * h5
    have := mul_right_cancel₀ hΦ.ne' this
    linarith
  · rintro ⟨hp, hΦe⟩
    have hΦu : Φ * (1 + u) = 2 := by rw [hΦe]; field_simp
    have h5 : Φ * u = 2 - Φ := by linarith
    refine ⟨?_, ?_⟩
    · have : (1 - Φ) / Φ = (u - 1) / 2 := by
        rw [div_eq_iff hΦ.ne']; linear_combination (-1 / 2) * h5
      rw [this, hp]; ring
    · rw [hp]
      linear_combination (-Φ / 2) * hau + (-(t * u) / 2) * hΦu

/-- **Equation (7.17)** (Tirole, §7.3.2.2, p. 293). At the symmetric solution each firm earns
`Π¹ = Π² = 2a/(1 + √(2a/t))²` (net of its advertising cost), which equals `a(Φ^c)²/2`. -/
theorem eq_7_17 {c a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    gsProfitInt t c a (gsPhiC a t) (gsPhiC a t) (gsPriceC c a t) (gsPriceC c a t) =
      gsProfitC a t ∧ gsProfitC a t = a * gsPhiC a t ^ 2 / 2 := by
  set u := Real.sqrt (2 * a / t) with hu
  have hu2 : u ^ 2 = 2 * a / t := gs_sqrt_sq ht ha
  have hau : 2 * a = t * u ^ 2 := by rw [hu2]; field_simp
  have hpos : 0 < 1 + u := by positivity
  have hpc : gsPriceC c a t = c + t * u := by rw [gsPriceC, gs_sqrt_mul ht]
  have hΦe : gsPhiC a t = 2 / (1 + u) := rfl
  have hΦu : gsPhiC a t * (1 + u) = 2 := by rw [hΦe]; field_simp
  have h2 : gsProfitC a t = a * gsPhiC a t ^ 2 / 2 := by
    unfold gsProfitC; rw [← hu, hΦe]; field_simp
  refine ⟨?_, h2⟩
  rw [h2]
  unfold gsProfitInt gsDemandInt
  rw [gs_half ht, hpc]
  linear_combination gsPhiC a t * (-gsPhiC a t / 2) * hau +
    gsPhiC a t * (-(t * u) / 2) * hΦu

/-! ### Global equilibrium of the game -/

/-- The turf bound: if `s̄ − c ≥ 2t`, serving the turf alone at any price `p` yields margin
times turf demand at most `s̄ − c − t`. -/
theorem gs_turf_bound {t c sbar : ℝ} (ht : 0 < t) (hs : 2 * t ≤ sbar - c) (p : ℝ) :
    (p - c) * gsTurf t sbar p ≤ sbar - c - t := by
  unfold gsTurf
  have hT0 := clamp01_nonneg ((sbar - p) / t)
  have hT1 := clamp01_le_one ((sbar - p) / t)
  rcases le_or_gt p (sbar - t) with h | h
  · rcases le_or_gt c p with h' | h'
    · nlinarith
    · nlinarith
  · rcases le_or_gt p sbar with h' | h'
    · have hm0 : 0 ≤ (sbar - p) / t := div_nonneg (by linarith) ht.le
      have hm1 : (sbar - p) / t ≤ 1 := by rw [div_le_one ht]; linarith
      rw [clamp01_of_mem hm0 hm1, ← mul_div_assoc, div_le_iff₀ ht]
      nlinarith
    · rw [clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)]
      linarith

theorem gs_clamp_min_le {x y : ℝ} (hx : 0 ≤ x) : clamp01 (min x y) ≤ x := by
  rcases le_or_gt (min x y) 0 with h | h
  · rw [clamp01_of_nonpos h]; exact hx
  · unfold clamp01
    exact max_le ((min_le_right _ _).trans (min_le_left _ _)) hx

/-- **Best response** (Tirole, §7.3.2.2, p. 293). Against a rival at `(p, Φ)` with
`0 < Φ ≤ 1`, the same `(p, Φ)` is a global best response in `ℝ × [0, 1]` if the price satisfies
the symmetric (7.13), `p − c = t(2 − Φ)/Φ`; the turf buys (`p + t ≤ s̄`); serving the turf alone
does not pay, `(1 − Φ)(s̄ − c − t) ≤ R*` with `R* = (p − c)(1 − Φ/2)`; and `Φ` is the optimal
reach given `R*`: `aΦ = R*`, or `Φ = 1` and `a ≤ R*`. -/
theorem gs_bestResp {t c a sbar p Φ : ℝ} (ht : 0 < t) (ha : 0 < a) (hΦ0 : 0 < Φ)
    (hmem : Φ ∈ Set.Icc (0 : ℝ) 1) (hp : p - c = t * (2 - Φ) / Φ) (hs : p + t ≤ sbar)
    (hturf : (1 - Φ) * (sbar - c - t) ≤ (p - c) * (1 - Φ / 2))
    (hadv : a * Φ = (p - c) * (1 - Φ / 2) ∨ (Φ = 1 ∧ a ≤ (p - c) * (1 - Φ / 2))) :
    IsBestResp (gsProfit t c a sbar) (p, ⟨Φ, hmem⟩) (p, ⟨Φ, hmem⟩) := by
  have hΦ1 := hmem.2
  have hpt : t ≤ p - c := by
    rw [hp, le_div_iff₀ hΦ0]; nlinarith
  set R := (p - c) * (1 - Φ / 2) with hR
  have hR0 : 0 ≤ R := mul_nonneg (by linarith) (by linarith)
  -- the candidate's profit
  have hT : gsTurf t sbar p = 1 := by
    unfold gsTurf; apply clamp01_of_one_le; rw [le_div_iff₀ ht]; linarith
  have hC : gsCommon t sbar p p = 1 / 2 := by
    unfold gsCommon
    have h1 : (p - p + t) / (2 * t) = 1 / 2 := gs_half ht p
    have h2 : 1 / 2 ≤ (sbar - p) / t := by rw [le_div_iff₀ ht]; linarith
    rw [h1, min_eq_left h2, clamp01_of_mem (by norm_num) (by norm_num)]
  have hcand : gsProfit t c a sbar (p, ⟨Φ, hmem⟩) (p, ⟨Φ, hmem⟩) = Φ * R - a * Φ ^ 2 / 2 := by
    unfold gsProfit gsDemand
    simp only
    rw [hT, hC, hR]
    ring
  rintro ⟨p₁, ⟨Φ₁, hΦ₁⟩⟩
  rw [hcand]
  unfold gsProfit gsDemand
  simp only
  set T := gsTurf t sbar p₁ with hTdef
  set C := gsCommon t sbar p₁ p with hCdef
  have hT0 : 0 ≤ T := clamp01_nonneg _
  have hT1 : T ≤ 1 := clamp01_le_one _
  have hC0 : 0 ≤ C := clamp01_nonneg _
  -- the revenue per unit of reach is at most R
  have hrev : ((1 - Φ) * T + Φ * C) * (p₁ - c) ≤ R := by
    have hb : 0 ≤ (1 - Φ) * T + Φ * C :=
      add_nonneg (mul_nonneg (by linarith) hT0) (mul_nonneg hΦ0.le hC0)
    rcases le_or_gt p₁ c with h | h
    · nlinarith
    rcases le_or_gt p₁ (p + t) with h' | h'
    · have hx0 : 0 ≤ (p - p₁ + t) / (2 * t) := div_nonneg (by linarith) (by positivity)
      have hCle : C ≤ (p - p₁ + t) / (2 * t) := gs_clamp_min_le hx0
      have hq : (p₁ - c) * ((1 - Φ) + Φ * ((p - p₁ + t) / (2 * t))) =
          R - Φ / (2 * t) * (p₁ - p) ^ 2 := by
        rw [hR]
        have hm : (p - c) * Φ = t * (2 - Φ) := by rw [hp]; field_simp
        field_simp
        nlinarith [hm]
      have hsq : 0 ≤ Φ / (2 * t) * (p₁ - p) ^ 2 := by positivity
      have hle : (1 - Φ) * T + Φ * C ≤ (1 - Φ) + Φ * ((p - p₁ + t) / (2 * t)) := by
        nlinarith
      nlinarith
    · have hC' : C = 0 := by
        rw [hCdef, gsCommon]
        apply clamp01_of_nonpos
        refine (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) ?_)
        positivity
      rw [hC', mul_zero, add_zero]
      have hb2 := gs_turf_bound ht (by linarith : 2 * t ≤ sbar - c) p₁
      rw [← hTdef] at hb2
      nlinarith
  -- the optimal reach
  have hΦ₁0 := hΦ₁.1
  have hΦ₁1 := hΦ₁.2
  have step : Φ₁ * ((1 - Φ) * T + Φ * C) * (p₁ - c) ≤ Φ₁ * R := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrev hΦ₁0
  rcases hadv with h | ⟨h1, h2⟩
  · nlinarith [sq_nonneg (Φ - Φ₁)]
  · subst h1
    nlinarith [mul_nonneg (sub_nonneg.2 hΦ₁1) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hΦ₁1) (sub_nonneg.2 hΦ₁1)) ha.le]

/-- `Φ^c ∈ [0, 1]` for `a ≥ t/2`. -/
theorem gs_phiC_mem {a t : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) : gsPhiC a t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(eq_7_16 (a := a) ht).1.le, ((eq_7_16 (a := a) ht).2.1).2 ha⟩

/-- **Claim, Nash equilibrium** (Tirole, §7.3.2.2, p. 293). For `a ≥ t/2` the symmetric profile
`(p^c, Φ^c)` of (7.15)-(7.16) is a Nash equilibrium of the game in which each firm chooses
`(pᵢ, Φᵢ) ∈ ℝ × [0, 1]` with the linear-city demands of `gsDemand` (global best responses),
provided the turf buys, `c + √(2at) + t ≤ s̄`, and a firm does not prefer to serve its turf
alone, `(1 − Φ^c)(s̄ − c − t) ≤ aΦ^c`. -/
theorem claim_7_3_j_nash {t c a sbar : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a)
    (hs : gsPriceC c a t + t ≤ sbar) (hturf : (1 - gsPhiC a t) * (sbar - c - t) ≤ a * gsPhiC a t) :
    IsNashPair (gsProfit t c a sbar) (gsProfit t c a sbar)
      (gsPriceC c a t, ⟨gsPhiC a t, gs_phiC_mem ht ha⟩)
      (gsPriceC c a t, ⟨gsPhiC a t, gs_phiC_mem ht ha⟩) := by
  have ha0 : 0 < a := by linarith
  have hΦ0 := (eq_7_16 (a := a) ht).1
  have hΦ1 := (gs_phiC_mem ht ha).2
  have hfoc := (claim_7_3_j ht ha0 hΦ0 hΦ1 (c := c) (p := gsPriceC c a t)).2 ⟨rfl, rfl⟩
  have hp : gsPriceC c a t - c = t * (2 - gsPhiC a t) / gsPhiC a t := by
    rw [eq_7_15 (c := c) (a := a) ht]; ring
  have hR : a * gsPhiC a t = (gsPriceC c a t - c) * (1 - gsPhiC a t / 2) := by
    have h2 := hfoc.2
    rw [gs_half ht] at h2
    linarith
  have hbr := gs_bestResp (a := a) ht ha0 hΦ0 (gs_phiC_mem ht ha) hp hs (hR ▸ hturf)
    (Or.inl hR)
  exact (isNashPair_iff_bestResp _ _ _ _).2 ⟨hbr, hbr⟩

theorem gs_sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The values of `p^c`, `Φ^c` at `t = 1`, `a = 2`, `c = 0`: `p^c = 2`, `Φ^c = 2/3`. -/
theorem gs_instance_values : gsPriceC 0 2 1 = 2 ∧ gsPhiC 2 1 = 2 / 3 := by
  unfold gsPriceC gsPhiC
  norm_num [gs_sqrt_four]

/-- **Claim, instance** (Tirole, §7.3.2.2, p. 293). With `t = 1`, `a = 2`, `c = 0`, `s̄ = 5` the
hypotheses of `claim_7_3_j_nash` hold: `(p^c, Φ^c) = (2, 2/3)` is a Nash equilibrium. -/
theorem claim_7_3_j_instance :
    gsPriceC 0 2 1 + 1 ≤ 5 ∧ (1 - gsPhiC 2 1) * (5 - 0 - 1) ≤ 2 * gsPhiC 2 1 ∧
      IsNashPair (gsProfit 1 0 2 5) (gsProfit 1 0 2 5)
        (gsPriceC 0 2 1, ⟨gsPhiC 2 1, gs_phiC_mem one_pos (by norm_num)⟩)
        (gsPriceC 0 2 1, ⟨gsPhiC 2 1, gs_phiC_mem one_pos (by norm_num)⟩) := by
  obtain ⟨h1, h2⟩ := gs_instance_values
  have hs : gsPriceC 0 2 1 + 1 ≤ 5 := by rw [h1]; norm_num
  have ht : (1 - gsPhiC 2 1) * (5 - 0 - 1) ≤ 2 * gsPhiC 2 1 := by rw [h2]; norm_num
  exact ⟨hs, ht, claim_7_3_j_nash one_pos (by norm_num) hs ht⟩

/-! ### Footnote 27: the competitive case -/

/-- **Footnote 27** (Tirole, p. 292). (i) For `a ≤ t/2` the full-information configuration of
§7.1, `p = c + t` and `Φ₁ = Φ₂ = 1`, is a Nash equilibrium of the game (when `s̄ ≥ c + 2t`);
(ii) for `a < t/2` the formula (7.16) gives `Φ^c > 1`, which is infeasible; (iii) the
competitive case is "guaranteed if `a` does not exceed `t/2` too much": for `s̄ > c + 2t`, the
hypotheses of `claim_7_3_j_nash` hold for every `a` close enough to `t/2`. -/
theorem footnote_7_27 {t c sbar : ℝ} (ht : 0 < t) :
    (∀ a, 0 < a → a ≤ t / 2 → c + 2 * t ≤ sbar →
      IsNashPair (gsProfit t c a sbar) (gsProfit t c a sbar)
        (c + t, ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (c + t, ⟨1, ⟨zero_le_one, le_rfl⟩⟩)) ∧
    (∀ a, 0 ≤ a → a < t / 2 → 1 < gsPhiC a t) ∧
    (c + 2 * t < sbar → ∀ᶠ a in 𝓝 (t / 2),
      gsPriceC c a t + t ≤ sbar ∧ (1 - gsPhiC a t) * (sbar - c - t) ≤ a * gsPhiC a t) := by
  refine ⟨fun a ha hat hs => ?_, fun a ha hat => ?_, fun hs => ?_⟩
  · have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hbr := gs_bestResp (a := a) (p := c + t) ht ha one_pos hmem (by ring)
      (by linarith) (by norm_num; linarith) (Or.inr ⟨rfl, by linarith⟩)
    exact (isNashPair_iff_bestResp _ _ _ _).2 ⟨hbr, hbr⟩
  · have h := (eq_7_16 (a := a) ht).2.1
    by_contra hc
    push Not at hc
    linarith [h.1 hc]
  · have hcP : ContinuousAt (fun a => gsPriceC c a t + t) (t / 2) := by
      unfold gsPriceC; fun_prop
    have hcΦ : ContinuousAt (fun a => gsPhiC a t) (t / 2) := by
      unfold gsPhiC
      refine continuousAt_const.div (by fun_prop) ?_
      positivity
    have hP : gsPriceC c (t / 2) t + t < sbar := by
      unfold gsPriceC
      rw [show 2 * (t / 2) * t = t ^ 2 by ring, Real.sqrt_sq ht.le]; linarith
    have hΦ : gsPhiC (t / 2) t = 1 := by
      unfold gsPhiC
      rw [show 2 * (t / 2) / t = 1 by field_simp, Real.sqrt_one]; norm_num
    have h1 := hcP.eventually (gt_mem_nhds hP)
    have hf : ContinuousAt (fun a => a * gsPhiC a t - (1 - gsPhiC a t) * (sbar - c - t))
        (t / 2) := (continuousAt_id.mul hcΦ).sub ((continuousAt_const.sub hcΦ).mul
          continuousAt_const)
    have hf0 : 0 < (fun a => a * gsPhiC a t - (1 - gsPhiC a t) * (sbar - c - t)) (t / 2) := by
      simp only [hΦ]; linarith
    have h2 := hf.eventually (lt_mem_nhds hf0)
    filter_upwards [h1, h2] with a h1a h2a
    exact ⟨h1a.le, by linarith⟩

/-- **Footnote 27, the competitive case depends on `s̄`** (Tirole, p. 292). With `t = 1`, `a = 2`
(`a > t/2`), `c = 0` and `s̄ = 100`, the profile `p = 2`, `Φ = 2/3` of (7.15)-(7.16) is not an
equilibrium: charging `99` to the turf alone with `Φ₁ = 1` earns `32 > 4/9`. -/
theorem footnote_7_27_large_sbar (h : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    gsPriceC 0 2 1 = 2 ∧ gsPhiC 2 1 = 2 / 3 ∧
      gsProfit 1 0 2 100 (2, ⟨2 / 3, h⟩) (2, ⟨2 / 3, h⟩) = 4 / 9 ∧
      gsProfit 1 0 2 100 (99, ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (2, ⟨2 / 3, h⟩) = 32 ∧
      ¬ IsBestResp (gsProfit 1 0 2 100) (2, ⟨2 / 3, h⟩) (2, ⟨2 / 3, h⟩) := by
  have e1 : gsProfit 1 0 2 100 (2, ⟨2 / 3, h⟩) (2, ⟨2 / 3, h⟩) = 4 / 9 := by
    unfold gsProfit gsDemand gsTurf gsCommon
    simp only
    rw [clamp01_of_one_le (by norm_num), min_eq_left (by norm_num),
      clamp01_of_mem (by norm_num) (by norm_num)]
    norm_num
  have e2 : gsProfit 1 0 2 100 (99, ⟨1, ⟨zero_le_one, le_rfl⟩⟩) (2, ⟨2 / 3, h⟩) = 32 := by
    unfold gsProfit gsDemand gsTurf gsCommon
    simp only
    rw [clamp01_of_one_le (by norm_num), clamp01_of_nonpos (by norm_num)]
    norm_num
  refine ⟨gs_instance_values.1, gs_instance_values.2, e1, e2, fun hbr => ?_⟩
  have := hbr (99, ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
  rw [e1, e2] at this
  norm_num at this

/-! ### Comparative statics (p. 293) -/

theorem gs_u_le {a t : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) : 1 ≤ Real.sqrt (2 * a / t) := by
  rw [Real.one_le_sqrt, le_div_iff₀ ht]; linarith

/-- **Claim (k1)** (Tirole, §7.3.2.2, p. 293). The price `p^c = c + √(2at)` is at least the
full-information price `c + t` in the competitive range `a ≥ t/2` (strictly above for
`a > t/2`), and it increases strictly with `t` and with `a`. -/
theorem claim_7_3_k_price {c : ℝ} :
    (∀ a t : ℝ, 0 < t → 0 ≤ a → (c + t ≤ gsPriceC c a t ↔ t / 2 ≤ a)) ∧
    (∀ a t : ℝ, 0 < t → 0 ≤ a → (c + t < gsPriceC c a t ↔ t / 2 < a)) ∧
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' → gsPriceC c a t < gsPriceC c a t') ∧
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' → gsPriceC c a t < gsPriceC c a' t) := by
  refine ⟨fun a t ht ha => ?_, fun a t ht ha => ?_, fun a t t' ha ht htt => ?_,
    fun a a' t ht ha haa => ?_⟩
  · unfold gsPriceC
    rw [add_le_add_iff_left, Real.le_sqrt ht.le (by positivity)]
    constructor <;> intro h <;> nlinarith
  · unfold gsPriceC
    rw [add_lt_add_iff_left, Real.lt_sqrt ht.le]
    constructor <;> intro h <;> nlinarith
  · unfold gsPriceC
    have := Real.sqrt_lt_sqrt (x := 2 * a * t) (y := 2 * a * t') (by positivity) (by nlinarith)
    linarith
  · unfold gsPriceC
    have := Real.sqrt_lt_sqrt (x := 2 * a * t) (y := 2 * a' * t) (by positivity) (by nlinarith)
    linarith

/-- **Claim (k1), "not as rapidly"** (Tirole, §7.3.2.2, p. 293). In proportional terms the
margin `p^c − c = √(2at)` rises less than `t`: multiplying `t` by `λ > 1` multiplies the margin
by `√λ < λ` (whereas the full-information margin `t` is multiplied by `λ`). -/
theorem claim_7_3_k_not_as_rapidly {c a t lam : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : 1 < lam) :
    gsPriceC c a (lam * t) - c = Real.sqrt lam * (gsPriceC c a t - c) ∧
      gsPriceC c a (lam * t) - c < lam * (gsPriceC c a t - c) := by
  unfold gsPriceC
  simp only [add_sub_cancel_left]
  have e : Real.sqrt (2 * a * (lam * t)) = Real.sqrt lam * Real.sqrt (2 * a * t) := by
    rw [← Real.sqrt_mul (by linarith)]; ring_nf
  refine ⟨e, ?_⟩
  rw [e]
  have hs : Real.sqrt lam < lam := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  exact mul_lt_mul_of_pos_right hs (Real.sqrt_pos.2 (by positivity))

/-- **Claim (k1), absolute version false** (Tirole, p. 293). In absolute terms the price can rise
faster than the full-information price: with `a = 8`, raising `t` from `1` to `4` raises
`p^c − c` from `4` to `8`, by more than the rise `3` of the full-information margin. -/
theorem claim_7_3_k_absolute_false {c : ℝ} :
    gsPriceC c 8 1 = c + 4 ∧ gsPriceC c 8 4 = c + 8 ∧
      (4 : ℝ) - 1 < gsPriceC c 8 4 - gsPriceC c 8 1 := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold gsPriceC
  norm_num [h16, h64]

/-- **Claim (k2)** (Tirole, §7.3.2.2, p. 293). Advertising `Φ^c` decreases strictly with the
advertising cost `a` and increases strictly with the differentiation parameter `t`. -/
theorem claim_7_3_k_adv :
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' → gsPhiC a' t < gsPhiC a t) ∧
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' → gsPhiC a t < gsPhiC a t') := by
  refine ⟨fun a a' t ht ha haa => ?_, fun a t t' ha ht htt => ?_⟩
  · unfold gsPhiC
    have h : Real.sqrt (2 * a / t) < Real.sqrt (2 * a' / t) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) ht)
    exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  · unfold gsPhiC
    have h : Real.sqrt (2 * a / t') < Real.sqrt (2 * a / t) :=
      Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
        (div_lt_div_of_pos_left (by positivity) ht htt)
    exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)

theorem gs_profitC_eq {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    gsProfitC a t = t * (Real.sqrt (2 * a / t) / (1 + Real.sqrt (2 * a / t))) ^ 2 := by
  unfold gsProfitC
  have hu2 := gs_sqrt_sq ht ha
  have hpos : 0 < 1 + Real.sqrt (2 * a / t) := by positivity
  rw [div_pow, hu2]
  field_simp

/-- **Claim (k3)** (Tirole, §7.3.2.2, p. 293). Profits `Π^c = 2a/(1 + √(2a/t))²` increase
strictly with the transportation cost `t` and, "more remarkably", with the advertising cost
`a`. -/
theorem claim_7_3_k_profit :
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' → gsProfitC a t < gsProfitC a t') ∧
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' → gsProfitC a t < gsProfitC a' t) := by
  refine ⟨fun a t t' ha ht htt => ?_, fun a a' t ht ha haa => ?_⟩
  · unfold gsProfitC
    have h : Real.sqrt (2 * a / t') < Real.sqrt (2 * a / t) :=
      Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
        (div_lt_div_of_pos_left (by positivity) ht htt)
    have h0 := Real.sqrt_nonneg (2 * a / t')
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  · rw [gs_profitC_eq ht ha, gs_profitC_eq ht (by linarith)]
    have h : Real.sqrt (2 * a / t) < Real.sqrt (2 * a' / t) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) ht)
    have h0 := Real.sqrt_nonneg (2 * a / t)
    have hf : Real.sqrt (2 * a / t) / (1 + Real.sqrt (2 * a / t)) <
        Real.sqrt (2 * a' / t) / (1 + Real.sqrt (2 * a' / t)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hf (by positivity) two_ne_zero) ht

/-- **Claim (k3), direct effect** (Tirole, §7.3.2.2, p. 293). For given `p` and `Φ ≠ 0` an
increase in `a` strictly lowers profit (`∂Π/∂a = −Φ²/2 < 0`); the rise of `Π^c` with `a` is
therefore the strategic effect through less advertising and a higher price. -/
theorem claim_7_3_k_direct {t c Φ₁ Φ₂ p₁ p₂ a a' : ℝ} (hΦ : Φ₁ ≠ 0) (haa : a < a') :
    gsProfitInt t c a' Φ₁ Φ₂ p₁ p₂ < gsProfitInt t c a Φ₁ Φ₂ p₁ p₂ := by
  unfold gsProfitInt
  have := pow_pos (abs_pos.2 hΦ) 2
  rw [sq_abs] at this
  nlinarith

/-- **Footnote 28** (Tirole, p. 293). A small limitation of advertising, a tax raising the
advertising cost parameter from `a` to `(1 + τ)a` with `τ > 0`, strictly raises the firms'
equilibrium profit; an outright prohibition (`Φ₁ = Φ₂ = 0`) gives zero profit, strictly below
`Π^c`. -/
theorem footnote_7_28 {t c a sbar τ : ℝ} (ht : 0 < t) (ha : 0 < a) (hτ : 0 < τ) (p q : ℝ) :
    gsProfitC a t < gsProfitC ((1 + τ) * a) t ∧
      gsProfit t c a sbar (p, ⟨0, ⟨le_rfl, zero_le_one⟩⟩) (q, ⟨0, ⟨le_rfl, zero_le_one⟩⟩) = 0 ∧
      0 < gsProfitC a t := by
  refine ⟨claim_7_3_k_profit.2 a _ t ht ha.le (by nlinarith), ?_, ?_⟩
  · unfold gsProfit gsDemand; simp
  · unfold gsProfitC; positivity

/-- **Claim, stylized fact** (Tirole, §7.3.2.2, p. 294). In the model (7.16)-(7.17): a rise of
the differentiation parameter `t` raises both advertising and profit (a positive correlation),
while a rise of the advertising cost `a` lowers advertising and raises profit (a negative
correlation). -/
theorem claim_7_3_m :
    (∀ a t t' : ℝ, 0 < a → 0 < t → t < t' →
      gsPhiC a t < gsPhiC a t' ∧ gsProfitC a t < gsProfitC a t') ∧
    (∀ a a' t : ℝ, 0 < t → 0 ≤ a → a < a' →
      gsPhiC a' t < gsPhiC a t ∧ gsProfitC a t < gsProfitC a' t) :=
  ⟨fun a t t' ha ht htt => ⟨claim_7_3_k_adv.2 a t t' ha ht htt,
      claim_7_3_k_profit.1 a t t' ha ht htt⟩,
    fun a a' t ht ha haa => ⟨claim_7_3_k_adv.1 a a' t ht ha haa,
      claim_7_3_k_profit.2 a a' t ht ha haa⟩⟩

/-! ### Welfare (p. 294) -/

/-- Welfare with a symmetric reach `Φ` (footnote 29): two ads with probability `Φ²` (average
transport `t/4`), one ad with probability `2Φ(1 − Φ)` (average transport `t/2`), minus the two
advertising costs. -/
noncomputable def gsWelfare (t c a sbar Φ : ℝ) : ℝ :=
  Φ ^ 2 * (sbar - c - t / 4) + 2 * Φ * (1 - Φ) * (sbar - c - t / 2) - 2 * (a * Φ ^ 2 / 2)

/-- The welfare optimum `Φ* = [2(s̄ − c) − t]/[2(s̄ − c) − 3t/2 + 2a]` (footnote 29). -/
noncomputable def gsPhiStar (t c a sbar : ℝ) : ℝ :=
  (2 * (sbar - c) - t) / (2 * (sbar - c) - 3 * t / 2 + 2 * a)

/-- **Footnote 29, averages** (Tirole, p. 294). A consumer reached by both firms (equal prices)
travels to the nearer one, average transport cost `∫₀¹ t·min(x, 1 − x) dx = t/4`; one reached by
firm 1 only travels `x`, average `∫₀¹ tx dx = t/2`. -/
theorem footnote_7_29_avg (t : ℝ) :
    ∫ x in (0 : ℝ)..1, t * min x (1 - x) = t / 4 ∧ ∫ x in (0 : ℝ)..1, t * x = t / 2 := by
  have hc : Continuous fun x : ℝ => t * min x (1 - x) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in (0 : ℝ)..1 / 2, t * min x (1 - x) = ∫ x in (0 : ℝ)..1 / 2, t * x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_left (by linarith [hx.2])]
    have e2 : ∫ x in (1 / 2 : ℝ)..1, t * min x (1 - x) = ∫ x in (1 / 2 : ℝ)..1, t * (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_right (by linarith [hx.1])]
    rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id,
      integral_id, intervalIntegral.integral_const]
    norm_num
    ring
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring

/-- **Footnote 29** (Tirole, p. 294). With `a ≥ t/2` and `s̄ − c > t/2`, the welfare `gsWelfare`
has the unique global maximiser `Φ* = [2(s̄ − c) − t]/[2(s̄ − c) − 3t/2 + 2a]`, and
`0 < Φ* < 1` ("because `a ≥ t/2`, `Φ* < 1`"). -/
theorem footnote_7_29 {t c a sbar : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) (hK : t / 2 < sbar - c) :
    0 < gsPhiStar t c a sbar ∧ gsPhiStar t c a sbar < 1 ∧
      ∀ Φ, Φ ≠ gsPhiStar t c a sbar → gsWelfare t c a sbar Φ < gsWelfare t c a sbar
        (gsPhiStar t c a sbar) := by
  have hD : 0 < 2 * (sbar - c) - 3 * t / 2 + 2 * a := by linarith
  refine ⟨div_pos (by linarith) hD, by unfold gsPhiStar; rw [div_lt_one hD]; linarith,
    fun Φ hne => ?_⟩
  set S := gsPhiStar t c a sbar with hS
  have hstar : (2 * (sbar - c) - 3 * t / 2 + 2 * a) * S = 2 * (sbar - c) - t := by
    rw [hS, gsPhiStar, mul_comm]; exact div_mul_cancel₀ _ hD.ne'
  have key : gsWelfare t c a sbar S - gsWelfare t c a sbar Φ =
      (sbar - c - 3 * t / 4 + a) * (Φ - S) ^ 2 := by
    unfold gsWelfare; linear_combination (Φ - S) * hstar
  have hpos : 0 < (sbar - c - 3 * t / 4 + a) * (Φ - S) ^ 2 :=
    mul_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne))))
  linarith

/-- **Claim** (Tirole, §7.3.2.2, p. 294, with footnote 29). `Φ^c` can be greater or less than
`Φ*`: (i) at `a = t/2`, `Φ^c = 1 > Φ*`, and the market level exceeds the social level for all
`a` close enough to `t/2`; (ii) fixing `a > t/2` and `t`, the parameters `(λa, λt)` leave
`Φ^c < 1` unchanged while `Φ* → 1` as `λ → 0`, so for small `λ` there is too little
advertising. (Here `s̄ − c > t/2`.) -/
theorem claim_7_3_l {t c sbar : ℝ} (ht : 0 < t) (hK : t / 2 < sbar - c) :
    (gsPhiC (t / 2) t = 1 ∧ gsPhiStar t c (t / 2) sbar < gsPhiC (t / 2) t) ∧
    (∀ᶠ a in 𝓝 (t / 2), gsPhiStar t c a sbar < gsPhiC a t) ∧
    ∀ a, t / 2 < a →
      (∀ lam, 0 < lam → gsPhiC (lam * a) (lam * t) = gsPhiC a t) ∧ gsPhiC a t < 1 ∧
      Tendsto (fun lam => gsPhiStar (lam * t) c (lam * a) sbar) (𝓝[>] 0) (𝓝 1) ∧
      ∀ᶠ lam in 𝓝[>] 0, gsPhiC (lam * a) (lam * t) < gsPhiStar (lam * t) c (lam * a) sbar := by
  have hΦ : gsPhiC (t / 2) t = 1 := by
    unfold gsPhiC
    rw [show 2 * (t / 2) / t = 1 by field_simp, Real.sqrt_one]; norm_num
  have hstar1 : gsPhiStar t c (t / 2) sbar < 1 := (footnote_7_29 ht le_rfl hK).2.1
  refine ⟨⟨hΦ, hΦ ▸ hstar1⟩, ?_, fun a ha => ?_⟩
  · have hcΦ : ContinuousAt (fun a => gsPhiC a t) (t / 2) := by
      unfold gsPhiC
      refine continuousAt_const.div (by fun_prop) ?_
      positivity
    have hcS : ContinuousAt (fun a => gsPhiStar t c a sbar) (t / 2) := by
      unfold gsPhiStar
      refine continuousAt_const.div (by fun_prop) ?_
      linarith
    have h0 : 0 < (fun a => gsPhiC a t - gsPhiStar t c a sbar) (t / 2) := by
      simp only [hΦ]; linarith
    filter_upwards [(hcΦ.sub hcS).eventually (lt_mem_nhds h0)] with a h
    simp only [Pi.sub_apply] at h
    linarith
  · have hscale : ∀ lam, 0 < lam → gsPhiC (lam * a) (lam * t) = gsPhiC a t := by
      intro lam hl
      unfold gsPhiC
      rw [show 2 * (lam * a) / (lam * t) = 2 * a / t by field_simp]
    have hlt : gsPhiC a t < 1 := ((eq_7_16 (a := a) ht).2.2).2 ha
    have hK0 : 0 < sbar - c := by linarith
    have hT : Tendsto (fun lam => gsPhiStar (lam * t) c (lam * a) sbar) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun lam => gsPhiStar (lam * t) c (lam * a) sbar) 0 := by
        unfold gsPhiStar
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (by norm_num; linarith))
      have h1 : gsPhiStar (0 * t) c (0 * a) sbar = 1 := by
        unfold gsPhiStar
        rw [div_eq_one_iff_eq (ne_of_gt (by norm_num; linarith))]
        ring
      rw [← h1]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨hscale, hlt, hT, ?_⟩
    filter_upwards [hT.eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with lam h hl
    rw [hscale lam hl]
    exact h

/-- **Claim, instances** (Tirole, §7.3.2.2, p. 294). Both cases occur at genuine equilibria
(`claim_7_3_j_nash`) with `t = 1`, `c = 0`, `s̄ = 5`: for `a = 2`, `Φ^c = 2/3 < Φ* = 18/25`
(too little advertising); for `a = 1/2`, the full-information equilibrium has `Φ = 1 > Φ* =
18/19` (too much advertising). -/
theorem claim_7_3_l_instances :
    gsPhiC 2 1 = 2 / 3 ∧ gsPhiStar 1 0 2 5 = 18 / 25 ∧ gsPhiC 2 1 < gsPhiStar 1 0 2 5 ∧
      gsPhiC (1 / 2) 1 = 1 ∧ gsPhiStar 1 0 (1 / 2) 5 = 18 / 19 ∧
      gsPhiStar 1 0 (1 / 2) 5 < gsPhiC (1 / 2) 1 ∧
      IsNashPair (gsProfit 1 0 (1 / 2) 5) (gsProfit 1 0 (1 / 2) 5)
        (gsPriceC 0 (1 / 2) 1, ⟨gsPhiC (1 / 2) 1, gs_phiC_mem one_pos (by norm_num)⟩)
        (gsPriceC 0 (1 / 2) 1, ⟨gsPhiC (1 / 2) 1, gs_phiC_mem one_pos (by norm_num)⟩) := by
  have h1 : gsPhiC (1 / 2) 1 = 1 := by unfold gsPhiC; norm_num
  have hp : gsPriceC 0 (1 / 2) 1 = 1 := by unfold gsPriceC; norm_num
  have hs1 : gsPhiStar 1 0 2 5 = 18 / 25 := by unfold gsPhiStar; norm_num
  have hs2 : gsPhiStar 1 0 (1 / 2) 5 = 18 / 19 := by unfold gsPhiStar; norm_num
  refine ⟨gs_instance_values.2, hs1, by rw [gs_instance_values.2, hs1]; norm_num, h1, hs2,
    by rw [h1, hs2]; norm_num, claim_7_3_j_nash one_pos (by norm_num) ?_ ?_⟩
  · rw [hp]; norm_num
  · rw [h1]; norm_num

/-- **Claim, business stealing** (Tirole, §7.3.2.2, p. 294). An ad of firm 1 received by a
consumer also reached by firm 2 captures the segment `[0, 1/2]` next to firm 1; there it saves
the transport cost `t(1 − x) − tx ∈ [0, t]` ("at most `t`"), on average
`3t/4 − t/4 = t/2`; while the markup `p^c − c = √(2at)` is at least `t` (for `a ≥ t/2`). -/
theorem claim_7_3_l_stealing {t a c : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ t * (1 - x) - t * x ∧ t * (1 - x) - t * x ≤ t) ∧
      2 * ∫ x in (0 : ℝ)..1 / 2, t * (1 - x) = 3 * t / 4 ∧
      2 * ∫ x in (0 : ℝ)..1 / 2, t * x = t / 4 ∧ t ≤ gsPriceC c a t - c := by
  refine ⟨fun x hx => ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_id,
      intervalIntegral.integral_const]
    norm_num
    ring
  · rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · have := (claim_7_3_k_price (c := c)).1 a t ht (by linarith)
    linarith [this.2 ha]

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Vertical differentiation

Tirole, *The Theory of Industrial Organization*, §7.5.1, pp. 296-298.

Consumers with taste `θ`, uniform with density 1 on `[θ_, θ̄]`, `θ̄ = θ_ + 1`, get `θs − p` from
one unit of quality `s` at price `p` and `0` from not buying. Two firms with qualities
`0 < s₁ < s₂` and unit cost `c` compete in prices. The demands are Chapter 2's
`TIO.ProductSelection.demandHigh`/`demandLow` (`N = 1`) for the uniform measure `vdMeasure`
(`vdD₁`, `vdD₂`): Lebesgue measures of the sets of buyers, including the participation
constraint and the price regions where a firm has no demand. `vdD₁_eq`, `vdD₂_eq` compute
them in closed form for all prices.

* `claim_7_5_a`: in the covered region the demands are `D₁ = (p₂ − p₁)/Δs − θ_`,
  `D₂ = θ̄ − (p₂ − p₁)/Δs`.
* `claim_7_5_b`: under Assumptions 1 and 2, `(p₁ᶜ, p₂ᶜ)` is a Nash equilibrium (Chapter 5's
  `IsNashPair`) of the price game with the GLOBAL demands, with demands `(θ̄ − 2θ_)/3`,
  `(2θ̄ − θ_)/3` and profits `(θ̄ − 2θ_)²Δs/9`, `(2θ̄ − θ_)²Δs/9`;
  `claim_7_5_b_reaction` (reaction functions, global maxima of the interior profits),
  `claim_7_5_b_unique` (their unique intersection), `claim_7_5_b_unique_global` (the ONLY
  Nash equilibrium of the global game, boundary `θ̄ = 2θ_` included; steps `vd_eqm_cost`,
  `vd_guarantee`, `vd_eqm_boundary`, `vd_eqm_firm1_sells`, `vd_eqm_firm2_foc`,
  `vd_eqm_firm1_low`, `vd_eqm_firm1_high`), `claim_7_5_b_ranking` (higher price and
  profit for the high quality), `claim_7_5_b_bertrand` (`Δs = 0`: marginal-cost pricing).
* `footnote_7_35`; `claim_7_5_c`: in the quality game on `[s_, s̄]` the pure equilibria are
  exactly `(s_, s̄)` and `(s̄, s_)` when `θ̄ > 2θ_`; `claim_7_5_c_boundary`: when `θ̄ = 2θ_`
  they are all pairs with one quality at `s̄`; `claim_7_5_c_bridge` (the reduced-form profits
  are the price-equilibrium profits); `claim_7_5_c_sequential` (sequential choice).
* `claim_7_5_d` (precise part): a low quality no consumer values above cost earns no profit.
* `claim_7_5_e` (corrected): when `θ̄ < 2θ_`, firm 1 charges `c` and firm 2 the limit price
  `c + Δ_`, serving everyone, profit `Δ_`; `claim_7_5_e_printed_false`: the printed
  `c + Δ̄/2` is not an equilibrium price.
* `footnote_7_37`: for convex `c(s)`, every `θ ≥ θ_` prefers `s̄` at marginal-cost prices iff
  `θ_ ≥ c'(s̄)` (left derivative); `footnote_7_37_constant`.

Departures (docs/corrections.md): qualities are positive (`0 < s₁`); claim (e) is corrected.
-/

namespace TIO.ProductDifferentiation

open MeasureTheory TIO.ShortRunPriceCompetition TIO.ProductSelection

/-! ### The model (p. 296) -/

/-- The population of consumers: `θ` uniform with density 1 on `[θ_, θ̄]`, `θ̄ = θ_ + 1`
(Tirole, §7.5.1, p. 296). -/
noncomputable def vdMeasure (θl : ℝ) : Measure ℝ := volume.restrict (Set.Icc θl (θl + 1))

/-- Demand for the low quality `s₁` (Tirole, §7.5.1, p. 296): Chapter 2's `demandLow`. -/
noncomputable def vdD₁ (θl s₁ s₂ p₁ p₂ : ℝ) : ℝ := demandLow (vdMeasure θl) 1 s₁ s₂ p₁ p₂

/-- Demand for the high quality `s₂` (Tirole, §7.5.1, p. 296): Chapter 2's `demandHigh`. -/
noncomputable def vdD₂ (θl s₁ s₂ p₁ p₂ : ℝ) : ℝ := demandHigh (vdMeasure θl) 1 s₁ s₂ p₁ p₂

/-- Firm 1's profit `(p₁ − c)D₁(p₁, p₂)` (own price first) (Tirole, p. 296). -/
noncomputable def vdProfit₁ (θl s₁ s₂ c p₁ p₂ : ℝ) : ℝ := (p₁ - c) * vdD₁ θl s₁ s₂ p₁ p₂

/-- Firm 2's profit `(p₂ − c)D₂(p₁, p₂)` (own price first) (Tirole, p. 296). -/
noncomputable def vdProfit₂ (θl s₁ s₂ c p₂ p₁ : ℝ) : ℝ := (p₂ - c) * vdD₂ θl s₁ s₂ p₁ p₂

/-- Assumption 1, `θ̄ ≥ 2θ_` (Tirole, p. 296). -/
def VdAssumption1 (θl : ℝ) : Prop := 2 * θl ≤ θl + 1

/-- Assumption 2, `c + ((θ̄ − 2θ_)/3)(s₂ − s₁) ≤ θ_ s₁` (Tirole, p. 296). -/
def VdAssumption2 (θl c s₁ s₂ : ℝ) : Prop := c + (θl + 1 - 2 * θl) / 3 * (s₂ - s₁) ≤ θl * s₁

/-- The equilibrium price of the low quality, `p₁ᶜ = c + ((θ̄ − 2θ_)/3)Δs` (p. 296). -/
noncomputable def vdP₁ (θl c d : ℝ) : ℝ := c + (θl + 1 - 2 * θl) / 3 * d

/-- The equilibrium price of the high quality, `p₂ᶜ = c + ((2θ̄ − θ_)/3)Δs` (p. 296). -/
noncomputable def vdP₂ (θl c d : ℝ) : ℝ := c + (2 * (θl + 1) - θl) / 3 * d

/-- The assumptions have an instance: `θ_ = 1/4`, `s₁ = 1`, `s₂ = 2`, `c = 0`, with
`θ̄ > 2θ_` strictly. -/
theorem vd_assumptions_instance :
    VdAssumption1 (1 / 4) ∧ 2 * (1 / 4 : ℝ) < 1 / 4 + 1 ∧ VdAssumption2 (1 / 4) 0 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [VdAssumption1, VdAssumption2]

/-- The population has mass 1. -/
theorem vdMeasure_univ (θl : ℝ) : vdMeasure θl Set.univ = 1 := by
  rw [vdMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- A set of consumers sandwiched between `(a, b)` and `[a, b]` has mass `max (b − a) 0`. -/
theorem vd_real_sandwich (θl : ℝ) {T : Set ℝ} {a b : ℝ}
    (h₁ : Set.Ioo a b ⊆ T ∩ Set.Icc θl (θl + 1)) (h₂ : T ∩ Set.Icc θl (θl + 1) ⊆ Set.Icc a b) :
    (vdMeasure θl).real T = max (b - a) 0 := by
  rw [Measure.real, vdMeasure, Measure.restrict_apply' measurableSet_Icc]
  have : volume (T ∩ Set.Icc θl (θl + 1)) = ENNReal.ofReal (b - a) := by
    apply le_antisymm
    · rw [← Real.volume_Icc]; exact measure_mono h₂
    · rw [← Real.volume_Ioo]; exact measure_mono h₁
  rw [this, ENNReal.toReal_ofReal']

/-- The consumer prefers the high quality iff `θ ≥ (p₂ − p₁)/Δs`, and buys it iff moreover
`θ ≥ p₂/s₂`. -/
theorem vd_buysHigh_iff {s₁ s₂ p₁ p₂ θ : ℝ} (hs : s₁ < s₂) (hs₂ : 0 < s₂) :
    BuysHigh s₁ s₂ p₁ p₂ θ ↔ (p₂ - p₁) / (s₂ - s₁) ≤ θ ∧ p₂ / s₂ ≤ θ := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  rw [BuysHigh, div_le_iff₀ hd, div_le_iff₀ hs₂]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The consumer buys the low quality iff `p₁/s₁ ≤ θ < (p₂ − p₁)/Δs`. -/
theorem vd_buysLow_iff {s₁ s₂ p₁ p₂ θ : ℝ} (hs : s₁ < s₂) (hs₁ : 0 < s₁) :
    BuysLow s₁ s₂ p₁ p₂ θ ↔ θ < (p₂ - p₁) / (s₂ - s₁) ∧ p₁ / s₁ ≤ θ := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  rw [BuysLow, lt_div_iff₀ hd, div_le_iff₀ hs₁]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The global demand for the high quality:
`D₂ = max (θ̄ − max θ_ (max ((p₂ − p₁)/Δs) (p₂/s₂))) 0`. -/
theorem vdD₂_eq {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₂ : 0 < s₂) :
    vdD₂ θl s₁ s₂ p₁ p₂ =
      max (θl + 1 - max θl (max ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂))) 0 := by
  rw [vdD₂, demandHigh, one_mul]
  apply vd_real_sandwich
  · intro θ ⟨h1, h2⟩
    rw [max_lt_iff, max_lt_iff] at h1
    exact ⟨(vd_buysHigh_iff hs hs₂).2 ⟨h1.2.1.le, h1.2.2.le⟩, h1.1.le, h2.le⟩
  · rintro θ ⟨hb, h1, h2⟩
    have := (vd_buysHigh_iff hs hs₂).1 hb
    exact ⟨max_le h1 (max_le this.1 this.2), h2⟩

/-- The global demand for the low quality:
`D₁ = max (min θ̄ ((p₂ − p₁)/Δs) − max θ_ (p₁/s₁)) 0`. -/
theorem vdD₁_eq {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₁ : 0 < s₁) :
    vdD₁ θl s₁ s₂ p₁ p₂ =
      max (min (θl + 1) ((p₂ - p₁) / (s₂ - s₁)) - max θl (p₁ / s₁)) 0 := by
  rw [vdD₁, demandLow, one_mul]
  apply vd_real_sandwich
  · intro θ ⟨h1, h2⟩
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    exact ⟨(vd_buysLow_iff hs hs₁).2 ⟨h2.2, h1.2.le⟩, h1.1.le, h2.1.le⟩
  · rintro θ ⟨hb, h1, h2⟩
    have := (vd_buysLow_iff hs hs₁).1 hb
    exact ⟨max_le h1 this.2, le_min h2 this.1.le⟩

theorem vdD₁_nonneg (θl s₁ s₂ p₁ p₂ : ℝ) : 0 ≤ vdD₁ θl s₁ s₂ p₁ p₂ := by
  rw [vdD₁, demandLow, one_mul]; exact measureReal_nonneg

theorem vdD₂_nonneg (θl s₁ s₂ p₁ p₂ : ℝ) : 0 ≤ vdD₂ θl s₁ s₂ p₁ p₂ := by
  rw [vdD₂, demandHigh, one_mul]; exact measureReal_nonneg

/-- `D₂ ≤ max (θ̄ − (p₂ − p₁)/Δs) 0` and `D₂ ≤ 1`. -/
theorem vdD₂_le {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₂ : 0 < s₂) :
    vdD₂ θl s₁ s₂ p₁ p₂ ≤ max (θl + 1 - (p₂ - p₁) / (s₂ - s₁)) 0 ∧
      vdD₂ θl s₁ s₂ p₁ p₂ ≤ 1 := by
  rw [vdD₂_eq hs hs₂]
  have e1 := le_max_left ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂)
  have e2 := le_max_right θl (max ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂))
  have e3 := le_max_left θl (max ((p₂ - p₁) / (s₂ - s₁)) (p₂ / s₂))
  refine ⟨max_le_max (by linarith) le_rfl, max_le (by linarith) zero_le_one⟩

/-- `D₁ ≤ max ((p₂ − p₁)/Δs − θ_) 0`. -/
theorem vdD₁_le {θl s₁ s₂ p₁ p₂ : ℝ} (hs : s₁ < s₂) (hs₁ : 0 < s₁) :
    vdD₁ θl s₁ s₂ p₁ p₂ ≤ max ((p₂ - p₁) / (s₂ - s₁) - θl) 0 := by
  rw [vdD₁_eq hs hs₁]
  have e1 := min_le_right (θl + 1) ((p₂ - p₁) / (s₂ - s₁))
  have e2 := le_max_left θl (p₁ / s₁)
  exact max_le_max (by linarith) le_rfl

/-! ### Price competition (pp. 296-297) -/

/-- **Claim** (Tirole, §7.5.1, p. 296). The consumer `θ` is indifferent between the brands iff
`θs₁ − p₁ = θs₂ − p₂`, i.e. `θ = (p₂ − p₁)/Δs`. When the market is covered and both firms
compete (`θ_ ≤ (p₂ − p₁)/Δs ≤ θ̄`, and the lowest consumer accepts the low quality,
`p₁ ≤ θ_ s₁`), the demands are `D₁ = (p₂ − p₁)/Δs − θ_` and `D₂ = θ̄ − (p₂ − p₁)/Δs`. -/
theorem claim_7_5_a {θl s₁ s₂ p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hlo : θl ≤ (p₂ - p₁) / (s₂ - s₁)) (hhi : (p₂ - p₁) / (s₂ - s₁) ≤ θl + 1)
    (hcov : p₁ ≤ θl * s₁) :
    (∀ θ, θ * s₁ - p₁ = θ * s₂ - p₂ ↔ θ = (p₂ - p₁) / (s₂ - s₁)) ∧
      vdD₁ θl s₁ s₂ p₁ p₂ = (p₂ - p₁) / (s₂ - s₁) - θl ∧
      vdD₂ θl s₁ s₂ p₁ p₂ = θl + 1 - (p₂ - p₁) / (s₂ - s₁) := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  have hs₂ : 0 < s₂ := hs₁.trans hs
  set a := (p₂ - p₁) / (s₂ - s₁) with ha
  have had : a * (s₂ - s₁) = p₂ - p₁ := by rw [ha]; field_simp
  refine ⟨fun θ => ?_, ?_, ?_⟩
  · rw [ha, eq_div_iff hd.ne']
    constructor <;> intro h <;> linarith
  · rw [vdD₁_eq hs hs₁, ← ha]
    have he : p₁ / s₁ ≤ θl := by rw [div_le_iff₀ hs₁]; linarith
    rw [max_eq_left he, min_eq_right hhi, max_eq_left (by linarith)]
  · rw [vdD₂_eq hs hs₂, ← ha]
    have hb : p₂ / s₂ ≤ a := by
      rw [div_le_iff₀ hs₂]
      nlinarith [mul_le_mul_of_nonneg_right hlo hs₁.le]
    rw [max_eq_left hb, max_eq_right hlo, max_eq_left (by linarith)]

/-- **Claim** (Tirole, §7.5.1, p. 296). The reaction functions. With the interior demands,
firm 2's profit `(p₂ − c)(θ̄ − (p₂ − p₁)/Δs)` is maximised over all `p₂` at
`R₂(p₁) = (p₁ + c + Δ̄)/2`, and firm 1's profit `(p₁ − c)((p₂ − p₁)/Δs − θ_)` at
`R₁(p₂) = (p₂ + c − Δ_)/2`, where `Δ̄ = θ̄Δs`, `Δ_ = θ_Δs`. -/
theorem claim_7_5_b_reaction {θl c d : ℝ} (hd : 0 < d) (p₁ p₂ q : ℝ) :
    (q - c) * (θl + 1 - (q - p₁) / d) ≤
      ((p₁ + c + (θl + 1) * d) / 2 - c) *
        (θl + 1 - ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d) ∧
    (q - c) * ((p₂ - q) / d - θl) ≤
      ((p₂ + c - θl * d) / 2 - c) * ((p₂ - (p₂ + c - θl * d) / 2) / d - θl) := by
  constructor
  · have key : ((p₁ + c + (θl + 1) * d) / 2 - c) *
        (θl + 1 - ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d) - (q - c) * (θl + 1 - (q - p₁) / d)
        = (q - (p₁ + c + (θl + 1) * d) / 2) ^ 2 / d := by
      field_simp; ring
    have : 0 ≤ (q - (p₁ + c + (θl + 1) * d) / 2) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
    linarith
  · have key : ((p₂ + c - θl * d) / 2 - c) * ((p₂ - (p₂ + c - θl * d) / 2) / d - θl)
        - (q - c) * ((p₂ - q) / d - θl) = (q - (p₂ + c - θl * d) / 2) ^ 2 / d := by
      field_simp; ring
    have : 0 ≤ (q - (p₂ + c - θl * d) / 2) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
    linarith

/-- **Claim** (Tirole, §7.5.1, p. 296). The reaction functions intersect exactly at
`p₁ᶜ = c + (Δ̄ − 2Δ_)/3 = c + ((θ̄ − 2θ_)/3)Δs` and `p₂ᶜ = c + (2Δ̄ − Δ_)/3
= c + ((2θ̄ − θ_)/3)Δs`. -/
theorem claim_7_5_b_unique {θl c d p₁ p₂ : ℝ} :
    (p₂ = (p₁ + c + (θl + 1) * d) / 2 ∧ p₁ = (p₂ + c - θl * d) / 2) ↔
      p₁ = vdP₁ θl c d ∧ p₂ = vdP₂ θl c d := by
  unfold vdP₁ vdP₂
  constructor
  · rintro ⟨h2, h1⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- The two forms of the equilibrium prices: `c + (Δ̄ − 2Δ_)/3` and `c + (2Δ̄ − Δ_)/3`. -/
theorem vdP_delta_forms (θl c d : ℝ) :
    vdP₁ θl c d = c + ((θl + 1) * d - 2 * (θl * d)) / 3 ∧
      vdP₂ θl c d = c + (2 * ((θl + 1) * d) - θl * d) / 3 := by
  unfold vdP₁ vdP₂; constructor <;> ring

/-- **Claim** (Tirole, §7.5.1, pp. 296-297). Under Assumptions 1 and 2 (qualities
`0 < s₁ < s₂`), `(p₁ᶜ, p₂ᶜ)` is a Nash equilibrium of the price game with the global demands
(every deviation, including to prices where a firm loses all demand or where consumers drop
out, is unprofitable). The equilibrium demands are `D₁ᶜ = (θ̄ − 2θ_)/3`, `D₂ᶜ = (2θ̄ − θ_)/3`
and the profits `Π¹ = (θ̄ − 2θ_)²Δs/9`, `Π² = (2θ̄ − θ_)²Δs/9`. -/
theorem claim_7_5_b {θl c s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (h1 : VdAssumption1 θl) (h2 : VdAssumption2 θl c s₁ s₂) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c)
        (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) ∧
      vdD₁ θl s₁ s₂ (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) = (θl + 1 - 2 * θl) / 3 ∧
      vdD₂ θl s₁ s₂ (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) = (2 * (θl + 1) - θl) / 3 ∧
      vdProfit₁ θl s₁ s₂ c (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) =
        (θl + 1 - 2 * θl) ^ 2 * (s₂ - s₁) / 9 ∧
      vdProfit₂ θl s₁ s₂ c (vdP₂ θl c (s₂ - s₁)) (vdP₁ θl c (s₂ - s₁)) =
        (2 * (θl + 1) - θl) ^ 2 * (s₂ - s₁) / 9 := by
  unfold VdAssumption1 at h1
  unfold VdAssumption2 at h2
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  set d := s₂ - s₁ with hdd
  set P₁ := vdP₁ θl c d with hP₁
  set P₂ := vdP₂ θl c d with hP₂
  have hgap : (P₂ - P₁) / d = (θl + 1 + θl) / 3 := by
    rw [hP₁, hP₂, vdP₁, vdP₂, div_eq_iff hd.ne']; ring
  have hcov := claim_7_5_a (θl := θl) (p₁ := P₁) (p₂ := P₂) hs₁ hs (by rw [hgap]; linarith)
    (by rw [hgap]; linarith) (by rw [hP₁, vdP₁]; linarith)
  have hD₁ : vdD₁ θl s₁ s₂ P₁ P₂ = (θl + 1 - 2 * θl) / 3 := by
    rw [hcov.2.1, hgap]; ring
  have hD₂ : vdD₂ θl s₁ s₂ P₁ P₂ = (2 * (θl + 1) - θl) / 3 := by
    rw [hcov.2.2, hgap]; ring
  have hpr₁ : vdProfit₁ θl s₁ s₂ c P₁ P₂ = (θl + 1 - 2 * θl) ^ 2 * d / 9 := by
    rw [vdProfit₁, hD₁, hP₁, vdP₁]; ring
  have hpr₂ : vdProfit₂ θl s₁ s₂ c P₂ P₁ = (2 * (θl + 1) - θl) ^ 2 * d / 9 := by
    rw [vdProfit₂, hD₂, hP₂, vdP₂]; ring
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, hD₁, hD₂, hpr₁, hpr₂⟩
  · -- firm 1's deviations
    rw [hpr₁]
    have hpos : 0 ≤ (θl + 1 - 2 * θl) ^ 2 * d / 9 := by positivity
    unfold vdProfit₁
    rcases le_or_gt q c with hq | hq
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)).trans hpos
    have hle := mul_le_mul_of_nonneg_left (vdD₁_le (θl := θl) (p₁ := q) (p₂ := P₂) hs hs₁)
      (by linarith : 0 ≤ q - c)
    refine hle.trans ?_
    rcases le_total ((P₂ - q) / (s₂ - s₁) - θl) 0 with hm | hm
    · rw [max_eq_right hm, mul_zero]; exact hpos
    rw [max_eq_left hm, ← hdd]
    set a := (P₂ - q) / d with ha
    have had : a * d = P₂ - q := by rw [ha]; field_simp
    have hq' : q - c = (2 * (θl + 1) - θl) / 3 * d - a * d := by
      rw [had, hP₂, vdP₂]; ring
    rw [hq']
    nlinarith [mul_nonneg hd.le (sq_nonneg ((2 * (θl + 1) - θl) / 3 - a - (θl + 1 - 2 * θl) / 3))]
  · -- firm 2's deviations
    rw [hpr₂]
    have hpos : 0 ≤ (2 * (θl + 1) - θl) ^ 2 * d / 9 := by positivity
    unfold vdProfit₂
    rcases le_or_gt q c with hq | hq
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₂_nonneg _ _ _ _ _)).trans hpos
    have hle := mul_le_mul_of_nonneg_left
      (vdD₂_le (θl := θl) (p₁ := P₁) (p₂ := q) hs (hs₁.trans hs)).1 (by linarith : 0 ≤ q - c)
    refine hle.trans ?_
    rcases le_total (θl + 1 - (q - P₁) / (s₂ - s₁)) 0 with hm | hm
    · rw [max_eq_right hm, mul_zero]; exact hpos
    rw [max_eq_left hm, ← hdd]
    set a := (q - P₁) / d with ha
    have had : a * d = q - P₁ := by rw [ha]; field_simp
    have hq' : q - c = a * d + (θl + 1 - 2 * θl) / 3 * d := by
      rw [had, hP₁, vdP₁]; ring
    rw [hq']
    nlinarith [mul_nonneg hd.le (sq_nonneg (a + (θl + 1 - 2 * θl) / 3 - (2 * (θl + 1) - θl) / 3))]

/-- A first-order condition from global optimality: if `G δ ≤ v` for small `δ > 0` while
`G δ ≥ v + δF − κδ²`, then `F ≤ 0`. -/
theorem vd_foc {F κ r v : ℝ} {G : ℝ → ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hle : ∀ δ, 0 < δ → δ < r → G δ ≤ v)
    (hlow : ∀ δ, 0 < δ → δ < r → v + δ * F - κ * δ ^ 2 ≤ G δ) : F ≤ 0 := by
  by_contra hF'
  have hF : 0 < F := lt_of_not_ge hF'
  set δ := min (r / 2) (F / (2 * (κ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδF : δ ≤ F / (2 * (κ + 1)) := min_le_right _ _
  have hκδ : κ * δ < F := by
    have h1 : κ * δ ≤ κ * (F / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left hδF hκ
    have h2 : κ * (F / (2 * (κ + 1))) < F := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have := hlow δ hδ0 hδr
  have := hle δ hδ0 hδr
  nlinarith [mul_pos hδ0 (sub_pos.2 hκδ)]

/-- The high-quality demand in the interior region: `D₂ = θ̄ − (q − p₁)/Δs` when
`θ_ ≤ (q − p₁)/Δs ≤ θ̄` and the indifferent consumer buys (`p₁s₂ ≤ q s₁`). -/
theorem vd_D₂_exact {θl s₁ d p₁ q : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (h1 : θl ≤ (q - p₁) / d)
    (h2 : p₁ * (s₁ + d) ≤ q * s₁) (h3 : (q - p₁) / d ≤ θl + 1) :
    vdD₂ θl s₁ (s₁ + d) p₁ q = θl + 1 - (q - p₁) / d := by
  rw [vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left]
  have hp : q / (s₁ + d) ≤ (q - p₁) / d := by
    rw [div_le_div_iff₀ (by linarith) hd]; nlinarith
  rw [max_eq_left hp, max_eq_right h1, max_eq_left (by linarith)]

/-- The low-quality demand when the lowest consumer buys it (`q ≤ θ_ s₁`):
`D₁ = (p₂ − q)/Δs − θ_`, for `θ_ ≤ (p₂ − q)/Δs ≤ θ̄`. -/
theorem vd_D₁_exact_low {θl s₁ d q p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (h1 : q ≤ θl * s₁)
    (h2 : θl ≤ (p₂ - q) / d) (h3 : (p₂ - q) / d ≤ θl + 1) :
    vdD₁ θl s₁ (s₁ + d) q p₂ = (p₂ - q) / d - θl := by
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left, min_eq_right h3,
    max_eq_left ((div_le_iff₀ hs₁).2 h1), max_eq_left (by linarith)]

/-- The low-quality demand when the lowest consumers do not buy (`q ≥ θ_ s₁`):
`D₁ = (p₂ − q)/Δs − q/s₁`, for `q/s₁ ≤ (p₂ − q)/Δs ≤ θ̄`. -/
theorem vd_D₁_exact_high {θl s₁ d q p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (h1 : θl * s₁ ≤ q)
    (h2 : q / s₁ ≤ (p₂ - q) / d) (h3 : (p₂ - q) / d ≤ θl + 1) :
    vdD₁ θl s₁ (s₁ + d) q p₂ = (p₂ - q) / d - q / s₁ := by
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left, min_eq_right h3,
    max_eq_right ((le_div_iff₀ hs₁).2 h1), max_eq_left (by linarith)]

/-- Step 1 of `claim_7_5_b_unique_global`: in an equilibrium the low-quality firm does not
price below cost. -/
theorem vd_eqm_cost {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (hθ1 : θl ≤ 1)
    (hcθ : c ≤ θl * s₁)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂)
    (hN2 : ∀ b, vdProfit₂ θl s₁ (s₁ + d) c b p₁ ≤ vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) :
    c ≤ p₁ := by
  have hpr₁ : 0 ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ := by
    have := hN1 c; rwa [vdProfit₁, sub_self, zero_mul] at this
  have hpr₂ : 0 ≤ vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁ := by
    have := hN2 c; rwa [vdProfit₂, sub_self, zero_mul] at this
  have hD₁0 := vdD₁_nonneg θl s₁ (s₁ + d) p₁ p₂
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  have hD₁ : vdD₁ θl s₁ (s₁ + d) p₁ p₂ = 0 := by
    by_contra hne
    have : vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (lt_of_le_of_ne hD₁0 (Ne.symm hne))
    linarith
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left] at hD₁
  have hps : p₁ / s₁ < θl := by rw [div_lt_iff₀ hs₁]; linarith
  rw [max_eq_left hps.le] at hD₁
  have hm : min (θl + 1) ((p₂ - p₁) / d) ≤ θl := by
    by_contra h'
    have : 0 < min (θl + 1) ((p₂ - p₁) / d) - θl := by linarith [lt_of_not_ge h']
    rw [max_eq_left this.le] at hD₁; linarith
  have ha : (p₂ - p₁) / d ≤ θl := by
    rcases min_le_iff.1 hm with h | h
    · linarith
    · exact h
  have ha' : p₂ ≤ p₁ + θl * d := by rw [div_le_iff₀ hd] at ha; linarith
  have hD₂ : vdD₂ θl s₁ (s₁ + d) p₁ p₂ = 1 := by
    rw [vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left]
    have hb : p₂ / (s₁ + d) ≤ θl := by rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [max_eq_left (max_le ha hb), max_eq_left (by linarith)]; ring
  have hp₂c : c ≤ p₂ := by rw [vdProfit₂, hD₂, mul_one] at hpr₂; linarith
  -- firm 2's deviation to its reaction price
  have haR : ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d = (c - p₁ + (θl + 1) * d) / (2 * d) := by
    field_simp; ring
  have hDR : vdD₂ θl s₁ (s₁ + d) p₁ ((p₁ + c + (θl + 1) * d) / 2) =
      θl + 1 - ((p₁ + c + (θl + 1) * d) / 2 - p₁) / d := by
    refine vd_D₂_exact hs₁ hd ?_ ?_ ?_
    · rw [haR, le_div_iff₀ (by positivity)]; nlinarith
    · have h2p : 2 * p₁ ≤ (θl + 1) * s₁ := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hlt hs₁, mul_le_mul_of_nonneg_right h2p hd.le]
    · rw [haR, div_le_iff₀ (by positivity)]; nlinarith
  have hdev := hN2 ((p₁ + c + (θl + 1) * d) / 2)
  rw [vdProfit₂, vdProfit₂, hDR, hD₂, mul_one, haR] at hdev
  have e : ((p₁ + c + (θl + 1) * d) / 2 - c) * (θl + 1 - (c - p₁ + (θl + 1) * d) / (2 * d)) =
      (p₁ - c + θl * d + d) ^ 2 / (4 * d) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hdev
  have hu : p₁ - c + θl * d < d := by nlinarith
  have hu2 := mul_le_mul_of_nonneg_right (show p₂ - c ≤ p₁ - c + θl * d by linarith)
    (by positivity : (0 : ℝ) ≤ 4 * d)
  nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 hu)]

/-- Step 2 of `claim_7_5_b_unique_global`: against any `p₁ ≥ c`, the high-quality firm earns at
least `(θ_ + 2)(2θ_ + 1)Δs/9` at the price `p₂ᶜ`. -/
theorem vd_guarantee {θl c s₁ d p₁ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (hθ : 0 ≤ θl)
    (hθ1 : θl ≤ 1) (hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁) (hp₁ : c ≤ p₁) :
    (θl + 2) * (2 * θl + 1) * d / 9 ≤ vdProfit₂ θl s₁ (s₁ + d) c (vdP₂ θl c d) p₁ := by
  rw [vdProfit₂, vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left, vdP₂]
  have hb1 : (c + (2 * (θl + 1) - θl) / 3 * d - p₁) / d ≤ (θl + 2) / 3 := by
    rw [div_le_iff₀ hd]; nlinarith
  have hb2 : (c + (2 * (θl + 1) - θl) / 3 * d) / (s₁ + d) ≤ (θl + 2) / 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hM : max θl (max ((c + (2 * (θl + 1) - θl) / 3 * d - p₁) / d)
      ((c + (2 * (θl + 1) - θl) / 3 * d) / (s₁ + d))) ≤ (θl + 2) / 3 :=
    max_le (by linarith) (max_le hb1 hb2)
  have hDlow : (2 * θl + 1) / 3 ≤ max (θl + 1 - max θl
      (max ((c + (2 * (θl + 1) - θl) / 3 * d - p₁) / d)
        ((c + (2 * (θl + 1) - θl) / 3 * d) / (s₁ + d)))) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have := mul_le_mul_of_nonneg_left hDlow
    (show 0 ≤ c + (2 * (θl + 1) - θl) / 3 * d - c by nlinarith)
  nlinarith

/-- Step 3 of `claim_7_5_b_unique_global` (the boundary `θ̄ = 2θ_`, here `θ_ = 1`): if firm 2
charges `c + Δs`, firm 1 charges `c`; otherwise firm 2 gains by raising its price. -/
theorem vd_eqm_boundary {c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d) (hcθ : c ≤ s₁)
    (hp₁c : c ≤ p₁) (hp₂e : p₂ = c + d)
    (hN2 : ∀ b, vdProfit₂ 1 s₁ (s₁ + d) c b p₁ ≤ vdProfit₂ 1 s₁ (s₁ + d) c p₂ p₁) :
    p₁ = c := by
  by_contra hne
  have hgt : c < p₁ := lt_of_le_of_ne hp₁c (Ne.symm hne)
  have hD₂1 := (vdD₂_le (θl := 1) (p₁ := p₁) (p₂ := p₂) (by linarith : s₁ < s₁ + d)
    (by linarith)).2
  have hη0 : 0 < min s₁ (p₁ - c) / 2 := half_pos (lt_min hs₁ (by linarith))
  have hη1 : min s₁ (p₁ - c) / 2 < s₁ := by linarith [min_le_left s₁ (p₁ - c)]
  have hη2 : min s₁ (p₁ - c) / 2 ≤ p₁ - c := by linarith [min_le_right s₁ (p₁ - c)]
  generalize min s₁ (p₁ - c) / 2 = η at hη0 hη1 hη2
  have hdev := hN2 (p₂ + η)
  have hup : vdProfit₂ 1 s₁ (s₁ + d) c p₂ p₁ ≤ d := by
    rw [vdProfit₂]
    have := mul_le_mul_of_nonneg_left hD₂1 (by linarith : (0 : ℝ) ≤ p₂ - c)
    linarith
  have hlow : (d + η) * (1 - η / (s₁ + d)) ≤ vdProfit₂ 1 s₁ (s₁ + d) c (p₂ + η) p₁ := by
    rw [vdProfit₂, vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left]
    have he : 0 ≤ η / (s₁ + d) := by positivity
    have hb1 : (p₂ + η - p₁) / d ≤ 1 + η / (s₁ + d) := by
      have : (p₂ + η - p₁) / d ≤ 1 := by rw [div_le_iff₀ hd]; linarith
      linarith
    have hb2 : (p₂ + η) / (s₁ + d) ≤ 1 + η / (s₁ + d) := by
      rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
      linarith
    have hM := max_le (by linarith : (1 : ℝ) ≤ 1 + η / (s₁ + d)) (max_le hb1 hb2)
    have hX := le_max_left (1 + 1 - max 1 (max ((p₂ + η - p₁) / d) ((p₂ + η) / (s₁ + d)))) 0
    have := mul_le_mul_of_nonneg_left ((show 1 - η / (s₁ + d) ≤ _ by linarith).trans hX)
      (by linarith : (0 : ℝ) ≤ p₂ + η - c)
    rw [show p₂ + η - c = d + η by rw [hp₂e]; ring] at this ⊢
    exact this
  have e : (d + η) * (1 - η / (s₁ + d)) = d + η * (s₁ - η) / (s₁ + d) := by
    field_simp; ring
  have : 0 < η * (s₁ - η) / (s₁ + d) := div_pos (mul_pos hη0 (by linarith)) (by linarith)
  linarith

/-- Step 4 of `claim_7_5_b_unique_global`: if `p₂ > c + Δ_`, firm 1 sells a positive amount in
equilibrium: `p₁ > c`, `(p₂ − p₁)/Δs > θ_` and the indifferent consumer buys. -/
theorem vd_eqm_firm1_sells {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (hcθ : c ≤ θl * s₁) (hmain : c + θl * d < p₂)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) :
    c < p₁ ∧ θl * d < p₂ - p₁ ∧ p₁ * (s₁ + d) < p₂ * s₁ := by
  have hD₁0 := vdD₁_nonneg θl s₁ (s₁ + d) p₁ p₂
  have hU : c < min (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁)) := by
    refine lt_min (by linarith) (lt_min ?_ (by nlinarith))
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hcθ hd.le, mul_lt_mul_of_pos_right hmain hs₁]
  have hU1 := min_le_left (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁))
  have hU2 := (min_le_right (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁))).trans
    (min_le_left _ _)
  have hU3 := (min_le_right (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁))).trans
    (min_le_right _ _)
  generalize min (p₂ - θl * d) (min (p₂ * s₁ / (s₁ + d)) ((θl + 1) * s₁)) = U at hU hU1 hU2 hU3
  have hq₀ : 0 < vdProfit₁ θl s₁ (s₁ + d) c ((c + U) / 2) p₂ := by
    refine mul_pos (by linarith) ?_
    rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left]
    have hX : max θl ((c + U) / 2 / s₁) < min (θl + 1) ((p₂ - (c + U) / 2) / d) := by
      refine max_lt (lt_min (by linarith) ?_) (lt_min ?_ ?_)
      · rw [lt_div_iff₀ hd]; linarith
      · rw [div_lt_iff₀ hs₁]; linarith
      · rw [div_lt_div_iff₀ hs₁ hd]
        have : (c + U) / 2 * (s₁ + d) < p₂ * s₁ := by
          rw [le_div_iff₀ (by linarith)] at hU2; nlinarith
        nlinarith
    rw [max_eq_left (by linarith)]; linarith
  have hpos₁ : 0 < vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ := hq₀.trans_le (hN1 _)
  have hp₁c' : c < p₁ := by
    by_contra h'
    have : vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [le_of_not_gt h']) hD₁0
    linarith
  have hD₁pos : 0 < vdD₁ θl s₁ (s₁ + d) p₁ p₂ := by
    by_contra h'
    have h0 : vdD₁ θl s₁ (s₁ + d) p₁ p₂ = 0 := le_antisymm (le_of_not_gt h') hD₁0
    rw [vdProfit₁, h0, mul_zero] at hpos₁; exact lt_irrefl _ hpos₁
  rw [vdD₁_eq (by linarith) hs₁, add_sub_cancel_left] at hD₁pos
  have hX₁ : max θl (p₁ / s₁) < min (θl + 1) ((p₂ - p₁) / d) := by
    by_contra h'
    rw [max_eq_right (by linarith [le_of_not_gt h'])] at hD₁pos; exact lt_irrefl _ hD₁pos
  have haθ : θl * d < p₂ - p₁ := by
    have := (le_max_left θl (p₁ / s₁)).trans_lt (hX₁.trans_le (min_le_right _ _))
    rwa [lt_div_iff₀ hd] at this
  have hpart : p₁ * (s₁ + d) < p₂ * s₁ := by
    have := (le_max_right θl (p₁ / s₁)).trans_lt (hX₁.trans_le (min_le_right _ _))
    rw [div_lt_div_iff₀ hs₁ hd] at this; nlinarith
  exact ⟨hp₁c', haθ, hpart⟩

/-- Step 5 of `claim_7_5_b_unique_global`: in the interior region firm 2 is on its reaction
function, `p₂ = (p₁ + c + Δ̄)/2`. -/
theorem vd_eqm_firm2_foc {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (haθ : θl * d < p₂ - p₁) (hpart : p₁ * (s₁ + d) < p₂ * s₁)
    (haθ' : p₂ - p₁ < (θl + 1) * d)
    (hN2 : ∀ b, vdProfit₂ θl s₁ (s₁ + d) c b p₁ ≤ vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) :
    2 * p₂ = p₁ + c + (θl + 1) * d := by
  have hD₂q : ∀ q, θl * d ≤ q - p₁ → p₁ * (s₁ + d) ≤ q * s₁ → q - p₁ ≤ (θl + 1) * d →
      vdProfit₂ θl s₁ (s₁ + d) c q p₁ = (q - c) * (θl + 1 - (q - p₁) / d) := by
    intro q h1' h2' h3'
    rw [vdProfit₂, vd_D₂_exact hs₁ hd ((le_div_iff₀ hd).2 h1') h2' ((div_le_iff₀ hd).2 h3')]
  have hv₂ := hD₂q p₂ haθ.le hpart.le haθ'.le
  have hR2 : θl + 1 - (p₂ - p₁) / d - (p₂ - c) / d ≤ 0 := by
    refine vd_foc (G := fun δ => vdProfit₂ θl s₁ (s₁ + d) c (p₂ + δ) p₁) (κ := 1 / d)
      (v := vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) (r := (θl + 1) * d - (p₂ - p₁)) (by linarith)
      (by positivity) (fun δ _ _ => hN2 _) ?_
    intro δ hδ0 hδr
    rw [hD₂q (p₂ + δ) (by linarith) (by nlinarith) (by linarith), hv₂]
    apply le_of_eq; field_simp; ring
  have hL2 : -(θl + 1 - (p₂ - p₁) / d - (p₂ - c) / d) ≤ 0 := by
    have hr : 0 < min (p₂ - p₁ - θl * d) ((p₂ * s₁ - p₁ * (s₁ + d)) / s₁) :=
      lt_min (by linarith) (div_pos (by linarith) hs₁)
    refine vd_foc (G := fun δ => vdProfit₂ θl s₁ (s₁ + d) c (p₂ - δ) p₁) (κ := 1 / d)
      (v := vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁) (r := min (p₂ - p₁ - θl * d)
        ((p₂ * s₁ - p₁ * (s₁ + d)) / s₁)) hr (by positivity) (fun δ _ _ => hN2 _) ?_
    intro δ hδ0 hδr
    have hδ1 : δ < p₂ - p₁ - θl * d := hδr.trans_le (min_le_left _ _)
    have hδ2 : δ * s₁ < p₂ * s₁ - p₁ * (s₁ + d) :=
      (lt_div_iff₀ hs₁).1 (hδr.trans_le (min_le_right _ _))
    rw [hD₂q (p₂ - δ) (by linarith) (by nlinarith) (by linarith), hv₂]
    apply le_of_eq; field_simp; ring
  have hF0 : (θl + 1 - (p₂ - p₁) / d - (p₂ - c) / d) * d = 0 := by
    rw [le_antisymm hR2 (by linarith)]; ring
  field_simp at hF0
  linarith

/-- Step 6 of `claim_7_5_b_unique_global` (the lowest consumer buys the low quality): firm 1's
first-order conditions pin `p₁ = p₁ᶜ`. -/
theorem vd_eqm_firm1_low {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁) (hX : p₁ ≤ θl * s₁) (haθ : θl * d < p₂ - p₁)
    (haθ' : p₂ - p₁ < (θl + 1) * d) (hp₂R : 2 * p₂ = p₁ + c + (θl + 1) * d)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) :
    3 * (p₁ - c) = (1 - θl) * d := by
  have hD₁q : ∀ q, q ≤ θl * s₁ → θl * d ≤ p₂ - q → p₂ - q ≤ (θl + 1) * d →
      vdProfit₁ θl s₁ (s₁ + d) c q p₂ = (q - c) * ((p₂ - q) / d - θl) := by
    intro q h1' h2' h3'
    rw [vdProfit₁, vd_D₁_exact_low hs₁ hd h1' ((le_div_iff₀ hd).2 h2') ((div_le_iff₀ hd).2 h3')]
  have hv₁ := hD₁q p₁ hX haθ.le haθ'.le
  have hL1 : (p₁ - c) / d - ((p₂ - p₁) / d - θl) ≤ 0 := by
    refine vd_foc (G := fun δ => vdProfit₁ θl s₁ (s₁ + d) c (p₁ - δ) p₂) (κ := 1 / d)
      (v := vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) (r := (θl + 1) * d - (p₂ - p₁)) (by linarith)
      (by positivity) (fun δ _ _ => hN1 _) ?_
    intro δ hδ0 hδr
    rw [hD₁q (p₁ - δ) (by linarith) (by linarith) (by linarith), hv₁]
    apply le_of_eq; field_simp; ring
  have hle : 3 * (p₁ - c) ≤ (1 - θl) * d := by
    have := mul_nonpos_of_nonpos_of_nonneg hL1 hd.le
    field_simp at this
    linarith
  have hge : (1 - θl) * d ≤ 3 * (p₁ - c) := by
    rcases lt_or_eq_of_le hX with hXl | hXe
    · have hr : 0 < min (θl * s₁ - p₁) (p₂ - p₁ - θl * d) := lt_min (by linarith) (by linarith)
      have hR1 : -((p₁ - c) / d - ((p₂ - p₁) / d - θl)) ≤ 0 := by
        refine vd_foc (G := fun δ => vdProfit₁ θl s₁ (s₁ + d) c (p₁ + δ) p₂) (κ := 1 / d)
          (v := vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) (r := min (θl * s₁ - p₁) (p₂ - p₁ - θl * d))
          hr (by positivity) (fun δ _ _ => hN1 _) ?_
        intro δ hδ0 hδr
        have hδ1 : δ < θl * s₁ - p₁ := hδr.trans_le (min_le_left _ _)
        have hδ2 : δ < p₂ - p₁ - θl * d := hδr.trans_le (min_le_right _ _)
        rw [hD₁q (p₁ + δ) (by linarith) (by linarith) (by linarith), hv₁]
        apply le_of_eq; field_simp; ring
      have := mul_nonneg (by linarith : 0 ≤ (p₁ - c) / d - ((p₂ - p₁) / d - θl)) hd.le
      field_simp at this
      linarith
    · nlinarith
  linarith

/-- Step 7 of `claim_7_5_b_unique_global`: under Assumption 2 no equilibrium has the lowest
consumers priced out of the low quality (`p₁ > θ_ s₁`). -/
theorem vd_eqm_firm1_high {θl c s₁ d p₁ p₂ : ℝ} (hs₁ : 0 < s₁) (hd : 0 < d)
    (hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁) (hY : θl * s₁ < p₁) (hp₁c : c < p₁)
    (hpart : p₁ * (s₁ + d) < p₂ * s₁) (haθ' : p₂ - p₁ < (θl + 1) * d)
    (hp₂R : 2 * p₂ = p₁ + c + (θl + 1) * d)
    (hN1 : ∀ b, vdProfit₁ θl s₁ (s₁ + d) c b p₂ ≤ vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂) : False := by
  have hD₁q : ∀ q, θl * s₁ ≤ q → q * (s₁ + d) ≤ p₂ * s₁ → p₂ - q ≤ (θl + 1) * d →
      vdProfit₁ θl s₁ (s₁ + d) c q p₂ = (q - c) * ((p₂ - q) / d - q / s₁) := by
    intro q h1' h2' h3'
    rw [vdProfit₁, vd_D₁_exact_high hs₁ hd h1'
      ((div_le_div_iff₀ hs₁ hd).2 (by nlinarith)) ((div_le_iff₀ hd).2 h3')]
  have hv₁ := hD₁q p₁ hY.le hpart.le haθ'.le
  have hr : 0 < min ((θl + 1) * d - (p₂ - p₁)) (p₁ - θl * s₁) :=
    lt_min (by linarith) (by linarith)
  have hL1 : (p₁ - c) * (1 / d + 1 / s₁) - ((p₂ - p₁) / d - p₁ / s₁) ≤ 0 := by
    refine vd_foc (G := fun δ => vdProfit₁ θl s₁ (s₁ + d) c (p₁ - δ) p₂)
      (κ := 1 / d + 1 / s₁) (v := vdProfit₁ θl s₁ (s₁ + d) c p₁ p₂)
      (r := min ((θl + 1) * d - (p₂ - p₁)) (p₁ - θl * s₁)) hr (by positivity)
      (fun δ _ _ => hN1 _) ?_
    intro δ hδ0 hδr
    have hδ1 : δ < (θl + 1) * d - (p₂ - p₁) := hδr.trans_le (min_le_left _ _)
    have hδ2 : δ < p₁ - θl * s₁ := hδr.trans_le (min_le_right _ _)
    rw [hD₁q (p₁ - δ) (by linarith) (by nlinarith) (by linarith), hv₁]
    apply le_of_eq; field_simp; ring
  have hN : (p₁ - c) * (s₁ + d) - (p₂ - p₁) * s₁ + p₁ * d ≤ 0 := by
    have h' := mul_nonpos_of_nonpos_of_nonneg hL1 (by positivity : (0 : ℝ) ≤ d * s₁)
    have e : ((p₁ - c) * (1 / d + 1 / s₁) - ((p₂ - p₁) / d - p₁ / s₁)) * (d * s₁) =
        (p₁ - c) * (s₁ + d) - (p₂ - p₁) * s₁ + p₁ * d := by field_simp; ring
    linarith
  nlinarith [mul_pos (sub_pos.2 hY) hd, mul_pos (sub_pos.2 hp₁c) hd]

/-- **Claim** (Tirole, §7.5.1, p. 296), uniqueness among ALL equilibria. Under Assumptions 1
and 2 (qualities `0 < s₁ < s₂`), `(p₁ᶜ, p₂ᶜ)` is the ONLY Nash equilibrium of the price game
with the global demands (no restriction to interior or reaction-function equilibria; the
boundary `θ̄ = 2θ_`, where firm 1 sells nothing, is included). -/
theorem claim_7_5_b_unique_global {θl c s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) (h1 : VdAssumption1 θl) (h2 : VdAssumption2 θl c s₁ s₂) (p₁ p₂ : ℝ) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) p₁ p₂ ↔
      p₁ = vdP₁ θl c (s₂ - s₁) ∧ p₂ = vdP₂ θl c (s₂ - s₁) := by
  refine ⟨fun hN => ?_, fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ (claim_7_5_b hθ hs₁ hs h1 h2).1⟩
  obtain ⟨d, rfl⟩ : ∃ d, s₂ = s₁ + d := ⟨s₂ - s₁, by ring⟩
  have hd : 0 < d := by linarith
  rw [add_sub_cancel_left]
  unfold VdAssumption1 at h1
  unfold VdAssumption2 at h2
  rw [add_sub_cancel_left] at h2
  have hθ1 : θl ≤ 1 := by linarith
  have hA2 : c + (1 - θl) / 3 * d ≤ θl * s₁ := by linarith
  have hcθ : c ≤ θl * s₁ := by nlinarith
  obtain ⟨hN1, hN2⟩ := hN
  have hp₁c := vd_eqm_cost hs₁ hd hθ1 hcθ hN1 hN2
  have hguar := (vd_guarantee hs₁ hd hθ hθ1 hA2 hp₁c).trans (hN2 _)
  have hD₂0 := vdD₂_nonneg θl s₁ (s₁ + d) p₁ p₂
  have hD₂1 := (vdD₂_le (θl := θl) (p₁ := p₁) (p₂ := p₂) (by linarith : s₁ < s₁ + d)
    (by linarith)).2
  have hVpos : 0 < (θl + 2) * (2 * θl + 1) * d / 9 := by positivity
  have hp₂V : (θl + 2) * (2 * θl + 1) * d / 9 ≤ p₂ - c := by
    rcases le_or_gt p₂ c with hp | hp
    · have : vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hD₂0
      linarith
    · have : vdProfit₂ θl s₁ (s₁ + d) c p₂ p₁ ≤ p₂ - c := by
        rw [vdProfit₂]; nlinarith
      linarith
  rcases le_or_gt p₂ (c + θl * d) with hb | hmain
  · -- the boundary `θ̄ = 2θ_`
    have hsq : (θl - 1) ^ 2 * d ≤ 0 := by nlinarith
    have hθe : θl = 1 := by
      have h0 : (θl - 1) ^ 2 ≤ 0 := by
        by_contra h'
        have := mul_pos (lt_of_not_ge h') hd
        linarith
      have := pow_eq_zero_iff (n := 2) (a := θl - 1) two_ne_zero |>.1
        (le_antisymm h0 (sq_nonneg _))
      linarith
    subst hθe
    have hp₂e : p₂ = c + d := by nlinarith
    have hp₁e := vd_eqm_boundary hs₁ hd (by linarith) hp₁c hp₂e hN2
    refine ⟨?_, ?_⟩
    · rw [hp₁e, vdP₁]; ring
    · rw [hp₂e, vdP₂]; ring
  obtain ⟨hp₁c', haθ, hpart⟩ := vd_eqm_firm1_sells hs₁ hd hcθ hmain hN1
  -- firm 2 sells a positive amount
  have hD₂pos : 0 < vdD₂ θl s₁ (s₁ + d) p₁ p₂ := by
    by_contra h'
    have h0 : vdD₂ θl s₁ (s₁ + d) p₁ p₂ = 0 := le_antisymm (le_of_not_gt h') hD₂0
    rw [vdProfit₂, h0, mul_zero] at hguar; linarith
  rw [vdD₂_eq (by linarith) (by linarith), add_sub_cancel_left] at hD₂pos
  have haθ' : p₂ - p₁ < (θl + 1) * d := by
    have hX : max θl (max ((p₂ - p₁) / d) (p₂ / (s₁ + d))) < θl + 1 := by
      by_contra h'
      rw [max_eq_right (by linarith [le_of_not_gt h'])] at hD₂pos; exact lt_irrefl _ hD₂pos
    have := (le_max_left _ _).trans_lt ((le_max_right θl _).trans_lt hX)
    rwa [div_lt_iff₀ hd] at this
  have hp₂R := vd_eqm_firm2_foc hs₁ hd haθ hpart haθ' hN2
  rcases le_or_gt p₁ (θl * s₁) with hX | hY
  · have h3 := vd_eqm_firm1_low hs₁ hd hA2 hX haθ haθ' hp₂R hN1
    refine ⟨?_, ?_⟩
    · rw [vdP₁]; linarith
    · rw [vdP₂]; linarith
  · exact (vd_eqm_firm1_high hs₁ hd hA2 hY hp₁c' hpart haθ' hp₂R hN1).elim

/-- **Claim** (Tirole, §7.5.1, p. 297). The high-quality firm charges a higher price and, when
`Δs > 0`, makes a higher profit than the low-quality producer. -/
theorem claim_7_5_b_ranking {θl c d : ℝ} (hθ : 0 ≤ θl) (hd : 0 < d) :
    vdP₁ θl c d < vdP₂ θl c d ∧
      (θl + 1 - 2 * θl) ^ 2 * d / 9 < (2 * (θl + 1) - θl) ^ 2 * d / 9 := by
  unfold vdP₁ vdP₂
  constructor
  · nlinarith
  · have : (θl + 1 - 2 * θl) ^ 2 < (2 * (θl + 1) - θl) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_right this hd
    linarith

/-- **Claim** (Tirole, §7.5.1, p. 297). Undifferentiated firms (`Δs = 0`) charge their marginal
cost and make no profit: `p₁ = p₂ = c` is a Nash equilibrium of the price game with the global
demands, with zero profits (Bertrand). -/
theorem claim_7_5_b_bertrand (θl s c : ℝ) :
    IsNashPair (vdProfit₁ θl s s c) (vdProfit₂ θl s s c) c c ∧
      vdProfit₁ θl s s c c c = 0 ∧ vdProfit₂ θl s s c c c = 0 := by
  have z₁ : vdProfit₁ θl s s c c c = 0 := by rw [vdProfit₁, sub_self, zero_mul]
  have z₂ : vdProfit₂ θl s s c c c = 0 := by rw [vdProfit₂, sub_self, zero_mul]
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, z₁, z₂⟩
  · rw [z₁, vdProfit₁]
    rcases le_or_gt q c with hq | hq
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)
    have hempty : {θ | BuysLow s s q c θ} = ∅ := by
      ext θ
      simp only [BuysLow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h; linarith
    rw [vdD₁, demandLow, hempty, measureReal_empty, mul_zero, mul_zero]
  · rw [z₂, vdProfit₂]
    rcases le_or_gt q c with hq | hq
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₂_nonneg _ _ _ _ _)
    have hempty : {θ | BuysHigh s s c q θ} = ∅ := by
      ext θ
      simp only [BuysHigh, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h; linarith
    rw [vdD₂, demandHigh, hempty, measureReal_empty, mul_zero, mul_zero]

/-! ### Quality choice (p. 297) -/

/-- **Footnote 35** (Tirole, p. 297). If `c + ((θ̄ − 2θ_)/3)(s̄ − s_) ≤ θ_ s_`, Assumption 2
holds for any quality choices `s_ ≤ s₁ < s₂ ≤ s̄` (given Assumption 1 and `θ_ ≥ 0`). -/
theorem footnote_7_35 {θl c sl sh s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (h1 : VdAssumption1 θl)
    (h35 : c + (θl + 1 - 2 * θl) / 3 * (sh - sl) ≤ θl * sl) (hl : sl ≤ s₁) (hh : s₂ ≤ sh) :
    VdAssumption2 θl c s₁ s₂ := by
  unfold VdAssumption1 at h1
  unfold VdAssumption2
  have hB : 0 ≤ (θl + 1 - 2 * θl) / 3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : s₂ - s₁ ≤ sh - sl) hB,
    mul_le_mul_of_nonneg_left hl hθ]

/-- The reduced-form profit of a firm with quality `s` facing a rival with quality `s'` in the
second-stage price equilibrium (Tirole, p. 297): `(θ̄ − 2θ_)²(s' − s)/9` for the low quality,
`(2θ̄ − θ_)²(s − s')/9` for the high quality, and `0` when the qualities coincide. -/
noncomputable def vdQualityProfit (θl s s' : ℝ) : ℝ :=
  if s < s' then (θl + 1 - 2 * θl) ^ 2 * (s' - s) / 9
  else if s' < s then (2 * (θl + 1) - θl) ^ 2 * (s - s') / 9 else 0

/-- **Claim** (Tirole, §7.5.1, p. 297), the bridge to the price game. If `[s_, s̄]` satisfies
footnote 35's condition, for any qualities `s_ ≤ s₁ < s₂ ≤ s̄` the reduced-form profits are the
profits of the price equilibrium `(p₁ᶜ, p₂ᶜ)` of `claim_7_5_b`; for equal qualities they are
the zero Bertrand profits of `claim_7_5_b_bertrand`. -/
theorem claim_7_5_c_bridge {θl c sl sh s₁ s₂ : ℝ} (hθ : 0 ≤ θl) (h1 : VdAssumption1 θl)
    (hsl : 0 < sl) (h35 : c + (θl + 1 - 2 * θl) / 3 * (sh - sl) ≤ θl * sl) (hl : sl ≤ s₁)
    (hs : s₁ < s₂) (hh : s₂ ≤ sh) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c)
        (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) ∧
      vdQualityProfit θl s₁ s₂ =
        vdProfit₁ θl s₁ s₂ c (vdP₁ θl c (s₂ - s₁)) (vdP₂ θl c (s₂ - s₁)) ∧
      vdQualityProfit θl s₂ s₁ =
        vdProfit₂ θl s₁ s₂ c (vdP₂ θl c (s₂ - s₁)) (vdP₁ θl c (s₂ - s₁)) ∧
      vdQualityProfit θl s₁ s₁ = vdProfit₁ θl s₁ s₁ c c c := by
  have hb := claim_7_5_b hθ (hsl.trans_le hl) hs h1 (footnote_7_35 hθ h1 h35 hl hh)
  refine ⟨hb.1, ?_, ?_, ?_⟩
  · rw [hb.2.2.2.1, vdQualityProfit]; simp only [hs, ↓reduceIte]
  · rw [hb.2.2.2.2, vdQualityProfit]; simp only [not_lt.2 hs.le, hs, ↓reduceIte]
  · rw [(claim_7_5_b_bertrand θl s₁ c).2.1, vdQualityProfit]; simp

/-- The quality game: each firm picks a quality in `[s_, s̄]`, payoff `vdQualityProfit`. -/
noncomputable def vdQualityGame (θl sl sh : ℝ) : Set.Icc sl sh → Set.Icc sl sh → ℝ :=
  fun a b => vdQualityProfit θl a b

theorem vdQualityProfit_nonneg (θl s s' : ℝ) : 0 ≤ vdQualityProfit θl s s' := by
  unfold vdQualityProfit
  split_ifs with h h'
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  · exact le_rfl

/-- The reduced profit of the high-quality firm, `(2θ̄ − θ_)²(s − s')/9`, is positive when
`s' < s` (`θ_ ≥ 0`). -/
theorem vdQualityProfit_high_pos {θl s s' : ℝ} (hθ : 0 ≤ θl) (h : s' < s) :
    0 < vdQualityProfit θl s s' := by
  unfold vdQualityProfit
  simp only [not_lt.2 h.le, h, ↓reduceIte]
  have : 0 < 2 * (θl + 1) - θl := by linarith
  have : 0 < s - s' := sub_pos.2 h
  positivity

/-- **Claim** (Tirole, §7.5.1, p. 297): maximal differentiation. With `θ̄ > 2θ_` (strict
Assumption 1) and `s_ < s̄`, the pure-strategy Nash equilibria of the quality game are exactly
`(s₁ᶜ, s₂ᶜ) = (s_, s̄)` and the pair obtained by reversing the firms' indices. -/
theorem claim_7_5_c {θl sl sh : ℝ} (hθ : 0 ≤ θl) (h1 : 2 * θl < θl + 1) (hsl : sl < sh)
    (a₁ a₂ : Set.Icc sl sh) :
    IsNashPair (vdQualityGame θl sl sh) (vdQualityGame θl sl sh) a₁ a₂ ↔
      ((a₁ : ℝ) = sl ∧ (a₂ : ℝ) = sh) ∨ ((a₁ : ℝ) = sh ∧ (a₂ : ℝ) = sl) := by
  have hB0 : 0 < θl + 1 - 2 * θl := by linarith
  have hA0 : 0 < 2 * (θl + 1) - θl := by linarith
  have hB := pow_pos hB0 2
  have hA := pow_pos hA0 2
  let L : Set.Icc sl sh := ⟨sl, le_rfl, hsl.le⟩
  let H : Set.Icc sl sh := ⟨sh, hsl.le, le_rfl⟩
  -- the best payoffs against a fixed rival quality `r`
  have hiLow : ∀ x r : ℝ, x < r → vdQualityProfit θl x r = (θl + 1 - 2 * θl) ^ 2 * (r - x) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [h, ↓reduceIte]
  have hiHigh : ∀ x r : ℝ, r < x →
      vdQualityProfit θl x r = (2 * (θl + 1) - θl) ^ 2 * (x - r) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [not_lt.2 h.le, h, ↓reduceIte]
  have hiEq : ∀ x : ℝ, vdQualityProfit θl x x = 0 := fun x => by simp [vdQualityProfit]
  -- the equilibrium property of one ordered pair `(low, high) = (s_, s̄)`
  have eqm : ∀ b : ℝ, sl ≤ b → b ≤ sh → vdQualityProfit θl b sh ≤ vdQualityProfit θl sl sh ∧
      vdQualityProfit θl b sl ≤ vdQualityProfit θl sh sl := by
    intro b hb1 hb2
    constructor
    · rw [hiLow _ _ hsl]
      rcases lt_or_eq_of_le hb2 with h | h
      · rw [hiLow _ _ h]
        have := mul_le_mul_of_nonneg_left (by linarith : sh - b ≤ sh - sl) hB.le
        linarith
      · rw [h, hiEq]; positivity
    · rw [hiHigh _ _ hsl]
      rcases lt_or_eq_of_le hb1 with h | h
      · rw [hiHigh _ _ h]
        have := mul_le_mul_of_nonneg_left (by linarith : b - sl ≤ sh - sl) hA.le
        linarith
      · rw [← h, hiEq]; positivity
  constructor
  · rintro ⟨hN1, hN2⟩
    obtain ⟨x, hx1, hx2⟩ := a₁
    obtain ⟨y, hy1, hy2⟩ := a₂
    simp only [vdQualityGame] at hN1 hN2 ⊢
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · left
      constructor
      · by_contra hne
        have hlt : sl < x := lt_of_le_of_ne hx1 (Ne.symm hne)
        have := hN1 L
        simp only [L] at this
        rw [hiLow _ _ hxy, hiLow _ _ (hlt.trans hxy)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : y - x < y - sl) hB]
      · by_contra hne
        have hlt : y < sh := lt_of_le_of_ne hy2 hne
        have := hN2 H
        simp only [H] at this
        rw [hiHigh _ _ hxy, hiHigh _ _ (hxy.trans hlt)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : y - x < sh - x) hA]
    · exfalso
      subst hxy
      rcases lt_or_eq_of_le hx2 with h | h
      · have := hN1 H
        simp only [H] at this
        rw [hiEq, hiHigh _ _ h] at this
        nlinarith [mul_pos hA (sub_pos.2 h)]
      · have := hN1 L
        simp only [L] at this
        rw [hiEq, h, hiLow _ _ hsl] at this
        nlinarith [mul_pos hB (sub_pos.2 hsl)]
    · right
      constructor
      · by_contra hne
        have hlt : x < sh := lt_of_le_of_ne hx2 hne
        have := hN1 H
        simp only [H] at this
        rw [hiHigh _ _ hxy, hiHigh _ _ (hxy.trans hlt)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : x - y < sh - y) hA]
      · by_contra hne
        have hlt : sl < y := lt_of_le_of_ne hy1 (Ne.symm hne)
        have := hN2 L
        simp only [L] at this
        rw [hiLow _ _ hxy, hiLow _ _ (hlt.trans hxy)] at this
        nlinarith [mul_lt_mul_of_pos_left (by linarith : x - y < x - sl) hB]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).1
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).2
    · refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).2
      · simp only [vdQualityGame, h₁, h₂]; exact (eqm b b.2.1 b.2.2).1

/-- The quality-game instance of `claim_7_5_c`: `θ_ = 1/4`, `[s_, s̄] = [1, 2]`, `c = 0` satisfy
footnote 35's condition, and `(s_, s̄)` is a quality equilibrium. -/
theorem claim_7_5_c_instance :
    (0 : ℝ) + (1 / 4 + 1 - 2 * (1 / 4)) / 3 * (2 - 1) ≤ 1 / 4 * 1 ∧
      IsNashPair (vdQualityGame (1 / 4) 1 2) (vdQualityGame (1 / 4) 1 2)
        ⟨1, le_rfl, by norm_num⟩ ⟨2, by norm_num, le_rfl⟩ := by
  refine ⟨by norm_num, ?_⟩
  exact (claim_7_5_c (by norm_num) (by norm_num) (by norm_num) _ _).2 (Or.inl ⟨rfl, rfl⟩)

/-- **Claim** (Tirole, §7.5.1, p. 297), the boundary case `θ̄ = 2θ_` of `claim_7_5_c`. The
low-quality firm's profit `(θ̄ − 2θ_)²Δs/9` is then identically zero, and the pure-strategy
equilibria of the quality game (`s_ < s̄`) are exactly the pairs in which at least one firm
chooses `s̄`: differentiation is no longer forced (`(s̄, s̄)` is an equilibrium). -/
theorem claim_7_5_c_boundary {θl sl sh : ℝ} (h1 : θl + 1 = 2 * θl)
    (a₁ a₂ : Set.Icc sl sh) :
    IsNashPair (vdQualityGame θl sl sh) (vdQualityGame θl sl sh) a₁ a₂ ↔
      (a₁ : ℝ) = sh ∨ (a₂ : ℝ) = sh := by
  have hA0 : 0 < 2 * (θl + 1) - θl := by linarith
  have hA := pow_pos hA0 2
  have hlow : ∀ x r : ℝ, x ≤ r → vdQualityProfit θl x r = 0 := by
    intro x r h
    unfold vdQualityProfit
    rcases lt_or_eq_of_le h with h | h
    · simp only [h, ↓reduceIte]; rw [show θl + 1 - 2 * θl = 0 by linarith]; ring
    · simp [h]
  have hiHigh : ∀ x r : ℝ, r < x →
      vdQualityProfit θl x r = (2 * (θl + 1) - θl) ^ 2 * (x - r) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [not_lt.2 h.le, h, ↓reduceIte]
  let H : Set.Icc sl sh := ⟨sh, le_trans a₁.2.1 a₁.2.2, le_rfl⟩
  obtain ⟨x, hx1, hx2⟩ := a₁
  obtain ⟨y, hy1, hy2⟩ := a₂
  simp only
  constructor
  · rintro ⟨hN1, hN2⟩
    by_contra hne
    push Not at hne
    have hxs : x < sh := lt_of_le_of_ne hx2 hne.1
    have hys : y < sh := lt_of_le_of_ne hy2 hne.2
    rcases le_total x y with hxy | hxy
    · have := hN1 H
      simp only [vdQualityGame, H] at this
      rw [hlow _ _ hxy, hiHigh _ _ hys] at this
      nlinarith [mul_pos hA (sub_pos.2 hys)]
    · have := hN2 H
      simp only [vdQualityGame, H] at this
      rw [hlow _ _ hxy, hiHigh _ _ hxs] at this
      nlinarith [mul_pos hA (sub_pos.2 hxs)]
  · -- one firm at `s̄`: the other cannot gain, and the firm at `s̄` cannot gain either
    have top : ∀ u v : ℝ, u ≤ sh → v ≤ sh →
        vdQualityProfit θl u v ≤ vdQualityProfit θl sh v := by
      intro u v hu hv
      rcases le_or_gt u v with huv | huv
      · rw [hlow _ _ huv]; exact vdQualityProfit_nonneg _ _ _
      · rw [hiHigh _ _ huv, hiHigh _ _ (huv.trans_le hu)]
        have := mul_le_mul_of_nonneg_left (by linarith : u - v ≤ sh - v) hA.le
        linarith
    have zero : ∀ u : ℝ, u ≤ sh → vdQualityProfit θl u sh = 0 := fun u hu => hlow _ _ hu
    rintro (h | h)
    · subst h
      refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame]; exact top _ _ b.2.2 hy2
      · simp only [vdQualityGame]; rw [zero _ b.2.2, zero _ hy2]
    · subst h
      refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [vdQualityGame]; rw [zero _ b.2.2, zero _ hx2]
      · simp only [vdQualityGame]; exact top _ _ b.2.2 hx2

/-- **Claim** (Tirole, §7.5.1, p. 297): sequential choice of quality. With `θ̄ > 2θ_` and
`s_ < s̄`: (i) against a leader at `s̄`, the follower's unique best quality is `s_`;
(ii) whatever the follower does, a leader with quality `s ≠ s̄` earns strictly less than the
leader at `s̄` facing `s_`. So the first entrant chooses `s̄`, the second `s_`, and the outcome
is unique. -/
theorem claim_7_5_c_sequential {θl sl sh : ℝ} (hθ : 0 ≤ θl) (h1 : 2 * θl < θl + 1)
    (hsl : sl < sh) :
    (∀ y, sl ≤ y → y ≤ sh → y ≠ sl → vdQualityProfit θl y sh < vdQualityProfit θl sl sh) ∧
      ∀ s r, sl ≤ s → s ≤ sh → sl ≤ r → r ≤ sh → s ≠ sh →
        vdQualityProfit θl s r < vdQualityProfit θl sh sl := by
  have hB0 : 0 < θl + 1 - 2 * θl := by linarith
  have hA0 : 0 < 2 * (θl + 1) - θl := by linarith
  have hB := pow_pos hB0 2
  have hAB : (θl + 1 - 2 * θl) ^ 2 < (2 * (θl + 1) - θl) ^ 2 := by nlinarith
  have hiLow : ∀ x r : ℝ, x < r → vdQualityProfit θl x r = (θl + 1 - 2 * θl) ^ 2 * (r - x) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [h, ↓reduceIte]
  have hiHigh : ∀ x r : ℝ, r < x →
      vdQualityProfit θl x r = (2 * (θl + 1) - θl) ^ 2 * (x - r) / 9 :=
    fun x r h => by unfold vdQualityProfit; simp only [not_lt.2 h.le, h, ↓reduceIte]
  have hiEq : ∀ x : ℝ, vdQualityProfit θl x x = 0 := fun x => by simp [vdQualityProfit]
  have hgap : 0 < sh - sl := sub_pos.2 hsl
  refine ⟨fun y hy1 hy2 hne => ?_, fun s r hs1 hs2 hr1 hr2 hne => ?_⟩
  · have hly : sl < y := lt_of_le_of_ne hy1 (Ne.symm hne)
    rw [hiLow _ _ hsl]
    rcases lt_or_eq_of_le hy2 with h | h
    · rw [hiLow _ _ h]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : sh - y < sh - sl) hB]
    · rw [h, hiEq]; positivity
  · have hs : s < sh := lt_of_le_of_ne hs2 hne
    rw [hiHigh _ _ hsl]
    rcases lt_trichotomy s r with h | h | h
    · rw [hiLow _ _ h]
      have h2 := mul_le_mul_of_nonneg_left (by linarith : r - s ≤ sh - sl) hB.le
      nlinarith [mul_lt_mul_of_pos_right hAB hgap]
    · rw [h, hiEq]; positivity
    · rw [hiHigh _ _ h]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : s - r < sh - sl) (pow_pos hA0 2)]

/-- **Claim** (Tirole, §7.5.1, p. 297), the precise part of the robustness remark. If the low
quality is so low that no consumer values it above cost (`θ̄ s₁ ≤ c`, `s₁ ≥ 0`), the
low-quality firm faces no demand at any price above cost and earns no positive profit at any
prices. -/
theorem claim_7_5_d {θl s₁ s₂ c : ℝ} (hs₁ : 0 ≤ s₁) (hlow : (θl + 1) * s₁ ≤ c) :
    (∀ p₁ p₂, c < p₁ → vdD₁ θl s₁ s₂ p₁ p₂ = 0) ∧ ∀ p₁ p₂, vdProfit₁ θl s₁ s₂ c p₁ p₂ ≤ 0 := by
  have hzero : ∀ p₁ p₂, c < p₁ → vdD₁ θl s₁ s₂ p₁ p₂ = 0 := by
    intro p₁ p₂ hp
    rw [vdD₁, demandLow, one_mul, Measure.real, vdMeasure,
      Measure.restrict_apply' measurableSet_Icc]
    have : {θ | BuysLow s₁ s₂ p₁ p₂ θ} ∩ Set.Icc θl (θl + 1) = ∅ := by
      ext θ
      simp only [BuysLow, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, h⟩ _ hθ
      nlinarith [mul_le_mul_of_nonneg_right hθ hs₁]
    rw [this, measure_empty, ENNReal.toReal_zero]
  refine ⟨hzero, fun p₁ p₂ => ?_⟩
  unfold vdProfit₁
  rcases le_or_gt p₁ c with hp | hp
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)
  · rw [hzero p₁ p₂ hp, mul_zero]

/-- **Claim** (Tirole, §7.5.1, p. 297), CORRECTED. When Assumption 1 is violated, `θ̄ < 2θ_`
(and the lowest consumer values the low quality at least at cost, `c ≤ θ_ s₁`), the price
game has the Nash equilibrium in which firm 1 charges `c` and faces no demand, and firm 2
charges the limit price `c + Δ_ = c + θ_Δs`, serves the whole market and earns `Δ_`. (The
book prints `c + Δ̄/2` and `Δ̄/2`; see `claim_7_5_e_printed_false`.) -/
theorem claim_7_5_e {θl c s₁ s₂ : ℝ} (h1 : θl + 1 < 2 * θl) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hc : c ≤ θl * s₁) :
    IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c (c + θl * (s₂ - s₁)) ∧
      vdD₁ θl s₁ s₂ c (c + θl * (s₂ - s₁)) = 0 ∧ vdD₂ θl s₁ s₂ c (c + θl * (s₂ - s₁)) = 1 ∧
      vdProfit₁ θl s₁ s₂ c c (c + θl * (s₂ - s₁)) = 0 ∧
      vdProfit₂ θl s₁ s₂ c (c + θl * (s₂ - s₁)) c = θl * (s₂ - s₁) := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  have hs₂ : 0 < s₂ := hs₁.trans hs
  have hθ1 : 1 < θl := by linarith
  set d := s₂ - s₁ with hdd
  have ha : (c + θl * d - c) / d = θl := by field_simp; ring
  have hD₂ : vdD₂ θl s₁ s₂ c (c + θl * d) = 1 := by
    rw [vdD₂_eq hs hs₂, ← hdd, ha]
    have hb : (c + θl * d) / s₂ ≤ θl := by rw [div_le_iff₀ hs₂, hdd]; nlinarith
    rw [max_eq_left hb, max_self]; norm_num
  have hD₁ : vdD₁ θl s₁ s₂ c (c + θl * d) = 0 := by
    have := vdD₁_le (θl := θl) (p₁ := c) (p₂ := c + θl * d) hs hs₁
    rw [← hdd, ha, sub_self, max_self] at this
    exact le_antisymm this (vdD₁_nonneg _ _ _ _ _)
  have hpr₁ : vdProfit₁ θl s₁ s₂ c c (c + θl * d) = 0 := by rw [vdProfit₁, sub_self, zero_mul]
  have hpr₂ : vdProfit₂ θl s₁ s₂ c (c + θl * d) c = θl * d := by rw [vdProfit₂, hD₂]; ring
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, hD₁, hD₂, hpr₁, hpr₂⟩
  · rw [hpr₁]
    unfold vdProfit₁
    rcases le_or_gt q c with hq | hq
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₁_nonneg _ _ _ _ _)
    have h0 : vdD₁ θl s₁ s₂ q (c + θl * d) = 0 := by
      have := vdD₁_le (θl := θl) (p₁ := q) (p₂ := c + θl * d) hs hs₁
      rw [← hdd] at this
      have hlt : (c + θl * d - q) / d - θl ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hd]; linarith
      rw [max_eq_right hlt] at this
      exact le_antisymm this (vdD₁_nonneg _ _ _ _ _)
    rw [h0, mul_zero]
  · rw [hpr₂]
    unfold vdProfit₂
    have hθd : 0 < θl * d := by positivity
    rcases le_or_gt q c with hq | hq
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (vdD₂_nonneg _ _ _ _ _)).trans hθd.le
    have hle := vdD₂_le (θl := θl) (p₁ := c) (p₂ := q) hs hs₂
    rw [← hdd] at hle
    rcases le_or_gt (q - c) (θl * d) with hx | hx
    · have := mul_le_mul_of_nonneg_left hle.2 (by linarith : 0 ≤ q - c)
      linarith
    refine (mul_le_mul_of_nonneg_left hle.1 (by linarith : 0 ≤ q - c)).trans ?_
    rcases le_total (θl + 1 - (q - c) / d) 0 with hm | hm
    · rw [max_eq_right hm, mul_zero]; exact hθd.le
    rw [max_eq_left hm]
    set a := (q - c) / d with hadef
    have had : q - c = a * d := by rw [hadef]; field_simp
    have hat : θl < a := by rw [hadef, lt_div_iff₀ hd]; linarith
    rw [had]
    nlinarith [mul_pos hd (mul_pos (sub_pos.2 hat) (by linarith : (0 : ℝ) < a - 1))]

/-- **Claim** (Tirole, §7.5.1, p. 297): the printed statement is false. Under the hypotheses
of `claim_7_5_e`, no price `p₂ < c + Δ_` of firm 2 is part of an equilibrium with `p₁ = c`; in
particular neither the printed `c + Δ̄/2` (`Δ̄ = θ̄Δs`) nor `c + Δ_/2` is (firm 2 gains by
raising its price to the limit price `c + Δ_`). -/
theorem claim_7_5_e_printed_false {θl c s₁ s₂ : ℝ} (h1 : θl + 1 < 2 * θl) (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) (hc : c ≤ θl * s₁) :
    (∀ p₂, p₂ < c + θl * (s₂ - s₁) →
      ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c p₂) ∧
    ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c
        (c + (θl + 1) * (s₂ - s₁) / 2) ∧
    ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c (c + θl * (s₂ - s₁) / 2) := by
  have hd : 0 < s₂ - s₁ := sub_pos.2 hs
  have hθd : 0 < θl * (s₂ - s₁) := mul_pos (by linarith) hd
  have gen : ∀ p₂, p₂ < c + θl * (s₂ - s₁) →
      ¬ IsNashPair (vdProfit₁ θl s₁ s₂ c) (vdProfit₂ θl s₁ s₂ c) c p₂ := by
    intro p₂ hp ⟨_, hN2⟩
    have hdev := hN2 (c + θl * (s₂ - s₁))
    rw [(claim_7_5_e h1 hs₁ hs hc).2.2.2.2] at hdev
    unfold vdProfit₂ at hdev
    have hle := (vdD₂_le (θl := θl) (p₁ := c) (p₂ := p₂) hs (hs₁.trans hs)).2
    rcases le_or_gt p₂ c with hq | hq
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : p₂ - c ≤ 0)
        (vdD₂_nonneg θl s₁ s₂ c p₂)]
    · nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ p₂ - c)]
  refine ⟨gen, gen _ ?_, gen _ ?_⟩
  · have : (θl + 1) * (s₂ - s₁) < 2 * (θl * (s₂ - s₁)) := by nlinarith
    linarith
  · linarith

/-- The instance of `claim_7_5_e`: `θ_ = 2` (`θ̄ = 3 < 4 = 2θ_`), `s₁ = 1`, `s₂ = 2`, `c = 0`:
firm 2 charges `Δ_ = 2` and earns `2`, while the printed price `Δ̄/2 = 3/2` is no
equilibrium. -/
theorem claim_7_5_e_instance :
    IsNashPair (vdProfit₁ 2 1 2 0) (vdProfit₂ 2 1 2 0) 0 (0 + 2 * (2 - 1)) ∧
      ¬ IsNashPair (vdProfit₁ 2 1 2 0) (vdProfit₂ 2 1 2 0) 0 (0 + (2 + 1) * (2 - 1) / 2) :=
  ⟨(claim_7_5_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
    (claim_7_5_e_printed_false (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1⟩

/-! ### Footnote 37 (p. 297) -/

/-- **Footnote 37** (Tirole, p. 297). Quality `s ∈ [s_, s̄]` costs `c(s)` per unit, `c` convex
(Tirole's `c'' ≥ 0`; `c' ≥ 0` is not needed) with left derivative `c'(s̄)` at `s̄`. At
marginal-cost prices consumer `θ` maximises `θs − c(s)`; every consumer `θ ∈ [θ_, θ̄]` (weakly)
prefers the highest quality `s̄` iff `θ_ ≥ c'(s̄)`. -/
theorem footnote_7_37 {cs : ℝ → ℝ} {c' θl sl sh : ℝ} (hsl : sl < sh)
    (hconv : ConvexOn ℝ (Set.Icc sl sh) cs) (hder : HasDerivWithinAt cs c' (Set.Iio sh) sh) :
    (∀ θ ∈ Set.Icc θl (θl + 1), ∀ s ∈ Set.Icc sl sh, θ * s - cs s ≤ θ * sh - cs sh) ↔
      c' ≤ θl := by
  constructor
  · intro h
    have ht := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp hder
    apply le_of_tendsto ht
    have hev : ∀ᶠ t in nhdsWithin sh (Set.Iio sh), sl < t :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_gt_nhds hsl)
    filter_upwards [self_mem_nhdsWithin, hev] with t ht1 ht2
    have key := h θl ⟨le_rfl, by linarith⟩ t ⟨ht2.le, (Set.mem_Iio.1 ht1).le⟩
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 (Set.mem_Iio.1 ht1))]
    linarith
  · intro hc θ hθ s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have hsl' := hconv.slope_le_of_hasDerivWithinAt_Iio hs ⟨hsl.le, le_rfl⟩ hlt hder
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl'
      nlinarith [hθ.1, mul_le_mul_of_nonneg_right (hc.trans hθ.1) (sub_pos.2 hlt).le]
    · rw [heq]

/-- **Footnote 37** (Tirole, p. 297): "this is satisfied in particular in our model, in which
`c' ≡ 0`": with a constant unit cost and `θ_ ≥ 0`, every consumer prefers `s̄`. -/
theorem footnote_7_37_constant {k θl sl sh : ℝ} (hsl : sl < sh) (hθ : 0 ≤ θl) :
    ∀ θ ∈ Set.Icc θl (θl + 1), ∀ s ∈ Set.Icc sl sh, θ * s - k ≤ θ * sh - k :=
  (footnote_7_37 (cs := fun _ => k) hsl (convexOn_const k (convex_Icc sl sh))
    (hasDerivWithinAt_const _ _ k)).2 hθ

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A symmetric model of monopolistic competition (Dixit–Stiglitz)

Tirole, *The Theory of Industrial Organization*, §7.5.2, pp. 298-299. (Printed p. 300, the end
of §7.5.2, is not in the source copy; everything on it is OPEN.)

A representative consumer has utility `U(q₀, (Σᵢ qᵢ^ρ)^{1/ρ})` (the CES index is Chapter 2's
`TIO.ProductSelection.cesIndex`), budget `q₀ + Σ pᵢqᵢ ≤ I`; each potential producer has fixed
cost `f` and marginal cost `c`. `U : ℝ × ℝ → ℝ` is differentiable at the relevant point with
derivative `L`; its partial derivatives are `U₁ = L(1, 0)`, `U₂ = L(0, 1)`.

* `ds_concave_rho_le_one`: concavity of `U` requires `ρ ≤ 1` (via Chapter 2's
  `claim_2_1_4_a`).
* `eq_7_18`: at an interior optimum of `U(I − Σ pⱼqⱼ, (Σ qⱼ^ρ)^{1/ρ})`,
  `U₁pᵢ = U₂(Σ qⱼ^ρ)^{1/ρ−1}qᵢ^{ρ−1}`.
* `claim_7_5_h`: holding `U₁, U₂, Σ qⱼ^ρ` fixed (the large-`n` approximation), (7.18) is the
  demand `qᵢ = k pᵢ^{−1/(1−ρ)}`; `claim_7_5_h_elasticity`: its elasticity is `1/(1 − ρ)`.
* `eq_7_19`: for `0 < ρ < 1`, `p = c/ρ` maximises `(p − c)k p^{−1/(1−ρ)}` over all `p > 0`
  (Chapter 1's `IsMonopolyPrice`) and is the only maximiser; `claim_7_5_i`: the Lerner rule
  `p(1 − 1/ε) = c`; `claim_7_5_i_substitutability`: the price falls with `ρ`.
* `eq_7_20` (zero profit: `qᶜ = ρf/(c(1 − ρ))`), `eq_7_21` (from (7.18) at the symmetric
  free-entry point: `cU₁ = n^{1/ρ−1}ρU₂` at `(I − ncq/ρ, n^{1/ρ}q)`).
* `claim_7_5_k`: the first-best first-order conditions in `q` and `n`;
  `claim_7_5_k_quantity`: they give `q* = ρf/(c(1 − ρ)) = qᶜ`.
* `claim_7_5_l` (definition of the rate of appropriability `μ(q) = pq/S(q) = S'(q)q/S(q)`)
  and `footnote_7_40` (`μ ≡ ρ` for `S(q) = q^ρ`, so `μ' = 0`, and `qᶜ = q*`).

Departures (docs/corrections.md): the "large `n`" approximation is formalised as holding
`U₁, U₂, Σ qⱼ^ρ` fixed; `U` is defined on all of `ℝ × ℝ` and the consumer's optimum is taken
over positive bundles after substituting the budget; `n` is a positive real in the planner's
problem. In the scan, the signs in the Lerner rule and in (7.20) are hidden by the binding
line; the minus sign (the only one consistent with (7.19)) is used.
-/

namespace TIO.ProductDifferentiation

open TIO.ProductSelection TIO.Monopoly

/-- A linear functional on `ℝ × ℝ` in terms of the two partial derivatives. -/
theorem ds_L_apply (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-! ### The model (p. 298) -/

/-- **Claim** (Tirole, §7.5.2, p. 298). "We assume `U` to be concave, which, in particular,
requires that `ρ ≤ 1`": with at least two differentiated goods and `U` strictly increasing in
its second argument, if `q ↦ U(q₀, (Σ qᵢ^ρ)^{1/ρ})` is concave on the nonnegative orthant then
`ρ ≤ 1` (Chapter 2's `claim_2_1_4_a`). -/
theorem ds_concave_rho_le_one {n : ℕ} {ρ : ℝ} {a b : Fin n} (hab : a ≠ b) (U : ℝ × ℝ → ℝ)
    (hU : ∀ q₀, StrictMono (fun Q => U (q₀, Q))) (q₀ : ℝ)
    (hconc : ConcaveOn ℝ {q : Fin n → ℝ | ∀ i, 0 ≤ q i} (fun q => U (q₀, cesIndex ρ q))) :
    ρ ≤ 1 := by
  by_contra h
  push Not at h
  exact claim_2_1_4_a h hab (fun x Q => U (x, Q)) hU q₀ hconc.quasiconcaveOn

/-- The consumer's utility after substituting the budget constraint:
`U(I − Σ pⱼqⱼ, (Σ qⱼ^ρ)^{1/ρ})` (Tirole, §7.5.2, p. 298). -/
noncomputable def dsUtility {n : ℕ} (U : ℝ × ℝ → ℝ) (I ρ : ℝ) (p q : Fin n → ℝ) : ℝ :=
  U (I - ∑ j, p j * q j, cesIndex ρ q)

/-! ### The consumer's first-order condition (p. 298) -/

/-- **Equation (7.18)** (Tirole, §7.5.2, p. 298). If the bundle `q ≫ 0` maximises
`U(I − Σ pⱼqⱼ, (Σ qⱼ^ρ)^{1/ρ})` over positive bundles (`ρ ≠ 0`) and `U` is differentiable there,
then `U₁pᵢ = U₂(Σⱼ qⱼ^ρ)^{1/ρ−1}qᵢ^{ρ−1}` for every good `i`. -/
theorem eq_7_18 {n : ℕ} {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {I ρ : ℝ} {p q : Fin n → ℝ}
    (hρ : ρ ≠ 0) (hq : ∀ j, 0 < q j)
    (hmax : ∀ q' : Fin n → ℝ, (∀ j, 0 < q' j) → dsUtility U I ρ p q' ≤ dsUtility U I ρ p q)
    (hU : HasFDerivAt U L (I - ∑ j, p j * q j, cesIndex ρ q)) (i : Fin n) :
    L (1, 0) * p i = L (0, 1) * (∑ j, q j ^ ρ) ^ (1 / ρ - 1) * q i ^ (ρ - 1) := by
  classical
  set R := ∑ j ∈ Finset.univ \ {i}, q j ^ ρ with hR
  set M := ∑ j ∈ Finset.univ \ {i}, p j * q j with hM
  have hupd1 : ∀ t : ℝ, ∑ j, (Function.update q i t j) ^ ρ = t ^ ρ + R := by
    intro t
    have : (fun j => (Function.update q i t j) ^ ρ) = Function.update (fun j => q j ^ ρ) i
        (t ^ ρ) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hupd2 : ∀ t : ℝ, ∑ j, p j * Function.update q i t j = p i * t + M := by
    intro t
    have : (fun j => p j * Function.update q i t j) = Function.update (fun j => p j * q j) i
        (p i * t) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [this, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hS : ∑ j, q j ^ ρ = q i ^ ρ + R := by
    have := hupd1 (q i); rwa [Function.update_eq_self] at this
  have hPQ : ∑ j, p j * q j = p i * q i + M := by
    have := hupd2 (q i); rwa [Function.update_eq_self] at this
  have hRnn : 0 ≤ R := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hq j).le _
  have hqi := hq i
  have hpos : 0 < q i ^ ρ + R := by have := Real.rpow_pos_of_pos hqi ρ; linarith
  -- the utility along the `i`-th coordinate
  set γ : ℝ → ℝ × ℝ := fun t => (I - (p i * t + M), (t ^ ρ + R) ^ (1 / ρ)) with hγ
  have hg : ∀ t, dsUtility U I ρ p (Function.update q i t) = U (γ t) := by
    intro t
    simp only [dsUtility, cesIndex, hγ, hupd1, hupd2]
  have hγq : γ (q i) = (I - ∑ j, p j * q j, cesIndex ρ q) := by
    simp only [hγ, cesIndex, hS, hPQ]
  have hd1 : HasDerivAt (fun t => I - (p i * t + M)) (-p i) (q i) := by
    have := ((hasDerivAt_id (q i)).const_mul (p i)).add_const M |>.const_sub I
    simpa using this
  have hd2 : HasDerivAt (fun t => (t ^ ρ + R) ^ (1 / ρ))
      (ρ * q i ^ (ρ - 1) * (1 / ρ) * (q i ^ ρ + R) ^ (1 / ρ - 1)) (q i) :=
    ((Real.hasDerivAt_rpow_const (Or.inl hqi.ne')).add_const R).rpow_const (Or.inl hpos.ne')
  have hdγ := hd1.prodMk hd2
  rw [← hγq] at hU
  have hcomp := hU.comp_hasDerivAt (q i) hdγ
  have hmaxloc : IsLocalMax (fun t => U (γ t)) (q i) := by
    filter_upwards [Ioi_mem_nhds hqi] with t ht
    rw [← hg, ← hg, Function.update_eq_self]
    apply hmax
    intro j
    by_cases h : j = i
    · subst h; simpa using ht
    · rw [Function.update_of_ne h]; exact hq j
  have h0 := hmaxloc.hasDerivAt_eq_zero hcomp
  rw [ds_L_apply] at h0
  rw [hS]
  have : ρ * q i ^ (ρ - 1) * (1 / ρ) = q i ^ (ρ - 1) := by field_simp
  rw [this] at h0
  linarith

/-! ### The large-`n` demand (p. 299) -/

/-- **Claim** (Tirole, §7.5.2, p. 299). Holding `U₁ > 0`, `U₂ > 0` and `S = Σⱼ qⱼ^ρ > 0`
fixed (for `n` large a change of `qᵢ` has little effect on them), the first-order condition
(7.18) for good `i` (`ρ < 1`) is equivalent to the constant-elasticity demand
`qᵢ = k pᵢ^{−1/(1−ρ)}` with `k = (U₂S^{1/ρ−1}/U₁)^{1/(1−ρ)} > 0`. -/
theorem claim_7_5_h {U₁ U₂ S ρ p q : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hS : 0 < S)
    (hρ : ρ < 1) (hp : 0 < p) (hq : 0 < q) :
    (U₁ * p = U₂ * S ^ (1 / ρ - 1) * q ^ (ρ - 1) ↔
      q = (U₂ * S ^ (1 / ρ - 1) / U₁) ^ (1 / (1 - ρ)) * p ^ (-(1 / (1 - ρ)))) ∧
    0 < (U₂ * S ^ (1 / ρ - 1) / U₁) ^ (1 / (1 - ρ)) := by
  set K := U₂ * S ^ (1 / ρ - 1) with hK
  have hKpos : 0 < K := mul_pos hU₂ (Real.rpow_pos_of_pos hS _)
  set k := (K / U₁) ^ (1 / (1 - ρ)) with hk
  have hkpos : 0 < k := Real.rpow_pos_of_pos (div_pos hKpos hU₁) _
  have hne : ρ - 1 ≠ 0 := by linarith
  have h1ρ : (1 : ℝ) - ρ ≠ 0 := by linarith
  -- the candidate demand satisfies `K q^{ρ−1} = U₁ p`
  have hcand : K * (k * p ^ (-(1 / (1 - ρ)))) ^ (ρ - 1) = U₁ * p := by
    rw [Real.mul_rpow hkpos.le (Real.rpow_nonneg hp.le _), hk, ← Real.rpow_mul
      (div_pos hKpos hU₁).le, ← Real.rpow_mul hp.le]
    have e1 : 1 / (1 - ρ) * (ρ - 1) = -1 := by field_simp; ring
    have e2 : -(1 / (1 - ρ)) * (ρ - 1) = 1 := by field_simp; ring
    rw [e1, e2, Real.rpow_neg_one, Real.rpow_one]
    field_simp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hkpos⟩
  · have hc := Real.rpow_pos_of_pos (mul_pos hkpos (Real.rpow_pos_of_pos hp
      (-(1 / (1 - ρ))))) (ρ - 1)
    have heq : q ^ (ρ - 1) = (k * p ^ (-(1 / (1 - ρ)))) ^ (ρ - 1) := by
      have : K * q ^ (ρ - 1) = K * (k * p ^ (-(1 / (1 - ρ)))) ^ (ρ - 1) := by
        rw [hcand]; linarith
      exact mul_left_cancel₀ hKpos.ne' this
    have := congrArg (fun x => x ^ (ρ - 1)⁻¹) heq
    rwa [Real.rpow_rpow_inv hq.le hne, Real.rpow_rpow_inv
      (mul_pos hkpos (Real.rpow_pos_of_pos hp _)).le hne] at this
  · rw [h, ← hcand]

/-- **Claim** (Tirole, §7.5.2, p. 299). The demand `q = k p^{−1/(1−ρ)}` (`k > 0`, `p > 0`)
has elasticity `εᵢ = −(∂qᵢ/∂pᵢ)/(qᵢ/pᵢ) = 1/(1 − ρ)` (Chapter 1's `elasticity`). -/
theorem claim_7_5_h_elasticity {k ρ p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    HasDerivAt (fun x => k * x ^ (-(1 / (1 - ρ))))
        (k * (-(1 / (1 - ρ)) * p ^ (-(1 / (1 - ρ)) - 1))) p ∧
      elasticity (k * (-(1 / (1 - ρ)) * p ^ (-(1 / (1 - ρ)) - 1)))
        (k * p ^ (-(1 / (1 - ρ)))) p = 1 / (1 - ρ) :=
  ⟨hasDerivAt_constElast hp, elasticity_constElast hk hp⟩

/-! ### Pricing and free entry (p. 299) -/

/-- **Equation (7.19)** (Tirole, §7.5.2, p. 299). For `0 < ρ < 1`, `c > 0`, `k > 0`, the
entrant's price `p = c/ρ` maximises `(p − c)k p^{−1/(1−ρ)}` over all `p > 0` (the fixed cost
`f` does not affect the maximiser), and it is the only maximiser. -/
theorem eq_7_19 {k c ρ : ℝ} (hk : 0 < k) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsMonopolyPrice (fun x => k * x ^ (-(1 / (1 - ρ)))) (fun q => c * q) (c / ρ) ∧
      ∀ pm, IsMonopolyPrice (fun x => k * x ^ (-(1 / (1 - ρ)))) (fun q => c * q) pm →
        pm = c / ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  set e := 1 / (1 - ρ) with he
  have hepos : 0 < e := by positivity
  refine ⟨⟨div_pos hc hρ0, fun p hp => ?_⟩, fun pm hm => ?_⟩
  · set P := c / ρ with hP
    have hPpos : 0 < P := div_pos hc hρ0
    simp only [priceProfit]
    set t := p / P with ht
    have htpos : 0 < t := div_pos hp hPpos
    have hpt : p = t * P := by rw [ht]; field_simp
    have hpow : p ^ (-e) = (t ^ e)⁻¹ * P ^ (-e) := by
      rw [hpt, Real.mul_rpow htpos.le hPpos.le, Real.rpow_neg htpos.le]
    have hte : 0 < t ^ e := Real.rpow_pos_of_pos htpos e
    have hbern : 1 + e * (t - 1) ≤ t ^ e := by
      have := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ t - 1)
        (by rw [he, le_div_iff₀ h1ρ]; linarith : (1 : ℝ) ≤ e)
      simpa using this
    have hcP : c = ρ * P := by rw [hP]; field_simp
    have key : p - c ≤ (P - c) * t ^ e := by
      have h2 : (P - c) * (1 + e * (t - 1)) = p - c := by
        rw [hpt, hcP, he]; field_simp; ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left hbern (by rw [hcP]; nlinarith)
    have hPe : 0 < P ^ (-e) := Real.rpow_pos_of_pos hPpos _
    rw [hpow]
    have : (p - c) * (t ^ e)⁻¹ ≤ P - c := by
      rw [← div_eq_mul_inv, div_le_iff₀ hte]; exact key
    have hfin : k * ((p - c) * (t ^ e)⁻¹) * P ^ (-e) ≤ k * (P - c) * P ^ (-e) := by
      have := mul_le_mul_of_nonneg_left this hk.le
      exact mul_le_mul_of_nonneg_right this hPe.le
    calc p * (k * ((t ^ e)⁻¹ * P ^ (-e))) - c * (k * ((t ^ e)⁻¹ * P ^ (-e)))
        = k * ((p - c) * (t ^ e)⁻¹) * P ^ (-e) := by ring
      _ ≤ k * (P - c) * P ^ (-e) := hfin
      _ = P * (k * P ^ (-e)) - c * (k * P ^ (-e)) := by ring
  · have hC : HasDerivAt (fun q => c * q) c (k * pm ^ (-e)) := by
      simpa using (hasDerivAt_id (k * pm ^ (-e))).const_mul c
    have h := claim_1_1_1_1_b hk hepos hm hC
    have hp := hm.1
    rw [he, one_div_one_div] at h
    field_simp at h
    rw [eq_div_iff hρ0.ne']
    linarith

/-- **Claim** (Tirole, §7.5.2, p. 299). The Lerner rule `pᵢ(1 − 1/εᵢ) = c` (Chapter 1), with
`εᵢ = 1/(1 − ρ)`, holds at every profit-maximising price of the entrant (`k > 0`, `c > 0`,
`0 < ρ < 1`). -/
theorem claim_7_5_i {k c ρ pm : ℝ} (hk : 0 < k) (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hm : IsMonopolyPrice (fun x => k * x ^ (-(1 / (1 - ρ)))) (fun q => c * q) pm) :
    pm * (1 - 1 / (1 / (1 - ρ))) = c := by
  rw [(eq_7_19 hk hc hρ0 hρ1).2 pm hm, one_div_one_div]
  field_simp
  ring

/-- **Claim** (Tirole, §7.5.2, p. 299). "The less substitutable are the differentiated
products, the higher the price": `ρ ↦ c/ρ` is strictly decreasing on `(0, 1)` for `c > 0`. -/
theorem claim_7_5_i_substitutability {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun ρ : ℝ => c / ρ) (Set.Ioo 0 1) :=
  fun _ ha _ _ hab => div_lt_div_of_pos_left hc ha.1 hab

/-- **Equation (7.20)** (Tirole, §7.5.2, p. 299). The zero-profit condition at the symmetric
output `q`, `(c/ρ − c)q = f`, holds iff `q = qᶜ = ρf/(c(1 − ρ))` (`c > 0`, `0 < ρ < 1`). -/
theorem eq_7_20 {c ρ f q : ℝ} (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (c / ρ - c) * q = f ↔ q = ρ * f / (c * (1 - ρ)) := by
  have h1ρ : (1 : ℝ) - ρ ≠ 0 := by linarith
  rw [eq_div_iff (mul_ne_zero hc.ne' h1ρ)]
  constructor <;> intro h
  · rw [← h]; field_simp
  · field_simp; linarith

/-- The symmetric configuration: all `n` goods at output `q` and price `c/ρ` give the
arguments `(I − ncq/ρ, n^{1/ρ}q)` of `U` and `Σⱼ qⱼ^ρ = nq^ρ` (Tirole, p. 299). -/
theorem ds_symmetric_point {n : ℕ} {I c ρ q : ℝ} (hρ : ρ ≠ 0) (hq : 0 < q) :
    (I - ∑ _j : Fin n, c / ρ * q, cesIndex ρ (fun _ : Fin n => q)) =
        (I - n * c * q / ρ, (n : ℝ) ^ (1 / ρ) * q) ∧
      ∑ _j : Fin n, q ^ ρ = n * q ^ ρ := by
  have hsum : ∑ _j : Fin n, q ^ ρ = n * q ^ ρ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ _j : Fin n, c / ρ * q = n * c * q / ρ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hces : cesIndex ρ (fun _ : Fin n => q) = (n : ℝ) ^ (1 / ρ) * q := by
    rw [cesIndex, hsum, Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hq.le _), one_div,
      Real.rpow_rpow_inv hq.le hρ]
  rw [hsum2, hces]
  exact ⟨rfl, hsum⟩

/-- **Equation (7.21)** (Tirole, §7.5.2, p. 299). At the symmetric free-entry configuration
(`n ≥ 1` goods, each at output `q > 0` and price `c/ρ`), if this bundle is the consumer's
optimum and `U` is differentiable at `(I − ncq/ρ, n^{1/ρ}q)`, then (7.18) becomes
`U₁c/ρ = U₂q^{ρ−1}(nq^ρ)^{1/ρ−1}`, i.e. `cU₁ = n^{1/ρ−1}ρU₂` (with `U_h` evaluated at
`(I − ncq/ρ, n^{1/ρ}q)`). -/
theorem eq_7_21 {n : ℕ} (hn : 0 < n) {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {I c ρ q : ℝ}
    (hρ : ρ ≠ 0) (hq : 0 < q)
    (hmax : ∀ q' : Fin n → ℝ, (∀ j, 0 < q' j) →
      dsUtility U I ρ (fun _ : Fin n => c / ρ) q' ≤
        dsUtility U I ρ (fun _ : Fin n => c / ρ) (fun _ : Fin n => q))
    (hU : HasFDerivAt U L (I - n * c * q / ρ, (n : ℝ) ^ (1 / ρ) * q)) :
    L (1, 0) * (c / ρ) = L (0, 1) * q ^ (ρ - 1) * (n * q ^ ρ) ^ (1 / ρ - 1) ∧
      c * L (1, 0) = (n : ℝ) ^ (1 / ρ - 1) * ρ * L (0, 1) := by
  obtain ⟨hpt, hsum⟩ := ds_symmetric_point (n := n) (I := I) (c := c) hρ hq
  rw [← hpt] at hU
  have h := eq_7_18 hρ (fun _ => hq) hmax hU ⟨0, hn⟩
  rw [hsum] at h
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsimp : (n * q ^ ρ) ^ (1 / ρ - 1) * q ^ (ρ - 1) = (n : ℝ) ^ (1 / ρ - 1) := by
    rw [Real.mul_rpow hnpos.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
      mul_assoc, ← Real.rpow_add hq]
    have : ρ * (1 / ρ - 1) + (ρ - 1) = 0 := by field_simp; ring
    rw [this, Real.rpow_zero, mul_one]
  refine ⟨by rw [h]; ring, ?_⟩
  have h2 : L (1, 0) * (c / ρ) = L (0, 1) * (n : ℝ) ^ (1 / ρ - 1) := by
    rw [h, ← hsimp]; ring
  have h3 : c * L (1, 0) = ρ * (L (1, 0) * (c / ρ)) := by field_simp
  rw [h3, h2]; ring

/-! ### The first best (p. 299) -/

/-- The planner's objective: marginal-cost pricing, fixed costs `nf` financed by a lump-sum
tax, `n` goods at output `q`: `U(I − nf − ncq, qn^{1/ρ})` (Tirole, §7.5.2, p. 299). -/
noncomputable def dsWelfare (U : ℝ × ℝ → ℝ) (I f c ρ q n : ℝ) : ℝ :=
  U (I - n * f - n * c * q, q * n ^ (1 / ρ))

/-- **Claim** (Tirole, §7.5.2, p. 299), the first best. If `(q*, n*)` (`q* > 0`, `n* > 0`,
`n` treated as a continuous variable) maximises `U(I − nf − ncq, qn^{1/ρ})` and `U` is
differentiable there, the two first-order conditions hold:
`−ncU₁ + n^{1/ρ}U₂ = 0` (in `q`) and `−(f + cq)U₁ + (1/ρ)n^{1/ρ−1}qU₂ = 0` (in `n`). -/
theorem claim_7_5_k {U : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {I f c ρ q n : ℝ} (hq : 0 < q)
    (hn : 0 < n)
    (hmax : ∀ q' n', 0 < q' → 0 < n' → dsWelfare U I f c ρ q' n' ≤ dsWelfare U I f c ρ q n)
    (hU : HasFDerivAt U L (I - n * f - n * c * q, q * n ^ (1 / ρ))) :
    -(n * c) * L (1, 0) + n ^ (1 / ρ) * L (0, 1) = 0 ∧
      -(f + c * q) * L (1, 0) + 1 / ρ * n ^ (1 / ρ - 1) * q * L (0, 1) = 0 := by
  constructor
  · have hd1 : HasDerivAt (fun t => I - n * f - n * c * t) (-(n * c)) q := by
      simpa using ((hasDerivAt_id q).const_mul (n * c)).const_sub (I - n * f)
    have hd2 : HasDerivAt (fun t => t * n ^ (1 / ρ)) (n ^ (1 / ρ)) q := by
      simpa using (hasDerivAt_id q).mul_const (n ^ (1 / ρ))
    have hcomp := hU.comp_hasDerivAt q (hd1.prodMk hd2)
    have hloc : IsLocalMax (fun t => U (I - n * f - n * c * t, t * n ^ (1 / ρ))) q := by
      filter_upwards [Ioi_mem_nhds hq] with t ht
      exact hmax t n ht hn
    have h0 := hloc.hasDerivAt_eq_zero hcomp
    rw [ds_L_apply] at h0
    exact h0
  · have hd1 : HasDerivAt (fun t => I - t * f - t * c * q) (-(f + c * q)) n := by
      have := ((hasDerivAt_const n I).sub ((hasDerivAt_id' n).mul_const f)).sub
        (((hasDerivAt_id' n).mul_const c).mul_const q)
      convert this using 1
      ring
    have hd2 : HasDerivAt (fun t => q * t ^ (1 / ρ)) (q * (1 / ρ * n ^ (1 / ρ - 1))) n :=
      (Real.hasDerivAt_rpow_const (Or.inl hn.ne')).const_mul q
    have hcomp := hU.comp_hasDerivAt n (hd1.prodMk hd2)
    have hloc : IsLocalMax (fun t => U (I - t * f - t * c * q, q * t ^ (1 / ρ))) n := by
      filter_upwards [Ioi_mem_nhds hn] with t ht
      exact hmax q t hq ht
    have h0 := hloc.hasDerivAt_eq_zero hcomp
    rw [ds_L_apply] at h0
    linarith

/-- **Claim** (Tirole, §7.5.2, p. 299), solving the first best's two equations: if
`U₁ ≠ 0`, `c > 0` and `0 < ρ < 1`, the first-order conditions of `claim_7_5_k` give
`q* = ρf/(c(1 − ρ))`, the free-entry output `qᶜ` of (7.20). -/
theorem claim_7_5_k_quantity {U₁ U₂ f c ρ q n : ℝ} (hn : 0 < n) (hU₁ : U₁ ≠ 0) (hc : 0 < c)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq_foc : -(n * c) * U₁ + n ^ (1 / ρ) * U₂ = 0)
    (hn_foc : -(f + c * q) * U₁ + 1 / ρ * n ^ (1 / ρ - 1) * q * U₂ = 0) :
    q = ρ * f / (c * (1 - ρ)) := by
  rw [Real.rpow_sub_one hn.ne'] at hn_foc
  have h1 : n ^ (1 / ρ) / n * U₂ = c * U₁ := by
    field_simp; linarith
  have h2 : (f + c * q) * U₁ = 1 / ρ * q * (c * U₁) := by
    rw [← h1]; linarith
  have h3 : f + c * q = 1 / ρ * q * c := by
    apply mul_right_cancel₀ hU₁; linarith
  rw [← eq_7_20 hc hρ0 hρ1]
  field_simp at h3 ⊢
  linarith

/-! ### The rate of appropriability (p. 299) -/

/-- Dixit and Stiglitz's rate of appropriability of the surplus by the firm,
`μ(q) = S'(q)q/S(q)` (Tirole, §7.5.2, p. 299). -/
noncomputable def dsAppropriability (S : ℝ → ℝ) (q : ℝ) : ℝ := deriv S q * q / S q

/-- **Claim** (Tirole, §7.5.2, p. 299). The ratio of the firm's revenue `pq` to the gross
surplus `S(q)` generated by the product is `μ(q) = pq/S(q) = S'(q)q/S(q)` when the price
equals the marginal surplus, `p = S'(q)`. (The comparison of `qᶜ` and `q*` according to the
sign of `μ'` is cited from Dixit and Stiglitz and continues on p. 300: OPEN.) -/
theorem claim_7_5_l {S : ℝ → ℝ} {p q : ℝ} (hp : p = deriv S q) :
    p * q / S q = dsAppropriability S q := by
  rw [hp, dsAppropriability]

/-- **Footnote 40** (Tirole, p. 299). For the utility function used above (`S(q) = q^ρ`),
`μ(q) = ρ` for every `q > 0`, so `μ'(q) = 0`; and then `qᶜ = q*`: the first-best output (from
the first-order conditions of `claim_7_5_k`) equals the free-entry output (7.20). -/
theorem footnote_7_40 {ρ : ℝ} :
    (∀ q, 0 < q → dsAppropriability (fun x => x ^ ρ) q = ρ) ∧
    (∀ q, 0 < q → HasDerivAt (dsAppropriability (fun x => x ^ ρ)) 0 q) ∧
    ∀ {U₁ U₂ f c q n : ℝ}, 0 < n → U₁ ≠ 0 → 0 < c → 0 < ρ → ρ < 1 →
      -(n * c) * U₁ + n ^ (1 / ρ) * U₂ = 0 →
      -(f + c * q) * U₁ + 1 / ρ * n ^ (1 / ρ - 1) * q * U₂ = 0 →
      (c / ρ - c) * q = f := by
  have hmu : ∀ q, 0 < q → dsAppropriability (fun x => x ^ ρ) q = ρ := by
    intro q hq
    rw [dsAppropriability, (Real.hasDerivAt_rpow_const (p := ρ) (Or.inl hq.ne')).deriv,
      Real.rpow_sub_one hq.ne']
    have := Real.rpow_pos_of_pos hq ρ
    field_simp
  refine ⟨hmu, fun q hq => ?_, fun hn hU₁ hc hρ0 hρ1 h1 h2 => ?_⟩
  · apply (hasDerivAt_const q ρ).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hq] with x hx
    exact hmu x hx
  · exact (eq_7_20 hc hρ0 hρ1).2 (claim_7_5_k_quantity hn hU₁ hc hρ0 hρ1 h1 h2)

end TIO.ProductDifferentiation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 27 and 31 (bundling, most-favored-nation clauses)

Tirole, *The Theory of Industrial Organization*, Review Exercises, Exercise 27 [7, 8]**
(pp. 467-468) and Exercise 31 [7, 8]** (pp. 468-469). Both are built on the linear city of
`TIOProductDifferentiation.LinearCity` with linear transport costs and firms at the extremes
(`linCost`, `coveredDemand`, `linProfit₁`, `linProfit₂`, the generic covered-market profit
`lcgProfit`, `lcg_nash_iff`) and on Exercise 7.2 (`ex72Reaction`, `exercise_7_2_i`).

**Exercise 27 (Whinston, bundling).** Market A is monopolised by firm 1 (a fraction `x` of the
consumers values A at `v̄`, the rest at `v_`, `v̄ > v_ > c_A`, `x(v̄ − c_A) < v_ − c_A`); market B
is a linear city with firms 1 and 2 at the extremes and cost `c_B`.
* `review_exercise_27_i`: `p_A = v_` (unique optimal price), the reaction curves
  `Rᵢ(pⱼ) = (pⱼ + c_B + t)/2` and the unique Nash equilibrium `p₁ = p₂ = c_B + t` in market B.
* `review_exercise_27_ii_a`: under bundling each A-type has its own cutoff location.
* `review_exercise_27_ii_b`: firm 1's bundle demand `[p₂ − (p̄ − vᵉ) + t]/2t`.
* `review_exercise_27_ii_c`: the new reaction curve `R̃₁(p₂) < R₁(p₂) + v_`, and `R̃₁(p₂)` is a
  global best response; `review_exercise_27_ii_c_eqm`: the bundling equilibrium
  `p̄ = c_A + c_B + t + w/3`, `p₂ = c_B + t − w/3`, `w = vᵉ − c_A`, profits `(t ± w/3)²/2t`.
* `review_exercise_27_ii_d`: precise content of "deterrence versus accommodation".

**Exercise 31 (DeGraba, MFN).** Two linear-city markets of lengths `l₁ ≥ l₂` with a unit mass of
consumers each; a market of length `l` is the unit city with transport rate `tl`
(`re31_rescale`).
* `review_exercise_31_i`: discriminatory equilibrium `p = c + tlᵢ`, profits `tlᵢ/2`.
* `review_exercise_31_ii_eqm`: the uniform-pricing equilibrium `p₀ = c + tH`,
  `H = 2l₁l₂/(l₁ + l₂)`, `pᵢ = c + t(H + lᵢ)/2`, for `l₁ ≤ 4l₂`
  (`review_exercise_31_ii_eqm_exact`: for `9l₁² ≤ 34l₁l₂ + 39l₂²`);
  `review_exercise_31_ii_eqm_fails`: it is not an equilibrium for `l₁ = 10`, `l₂ = 1`;
  `review_exercise_31_ii_unique`: it is the only uniform-pricing equilibrium;
  `review_exercise_31_ii_exists_iff`: one exists iff `9l₁² ≤ 34l₁l₂ + 39l₂²`
  (`l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`).
* `review_exercise_31_ii_a` to `review_exercise_31_ii_e`: no change when `l₁ = l₂`; prices
  fall in market 1 and rise in market 2; firm 0 loses; `H` falls with `l₁ − l₂` at fixed
  `l₁ + l₂`; banning discrimination raises transport costs (lowers welfare).

Departures (see `docs/corrections.md`): both bundling and uniform-pricing equilibria are proved
under explicit sufficient conditions (interior cutoffs and no profitable "abandon one segment"
deviation), which the book leaves implicit; "market 1 is more profitable" holds strictly only
for `l₁ > l₂`.
-/

namespace TIO.ProductDifferentiation

open TIO.ShortRunPriceCompetition

/-! ### Generic tools: covered-market demands at the extremes and two-part profits -/

/-- At the extremes, a firm at `0` with (effective) price `P` facing a rival at `1` with price
`q` has covered-market demand `clamp((q + t − P)/2t)`. -/
theorem re_cd₁ {t : ℝ} (ht : 0 < t) (P q : ℝ) :
    coveredDemand (linCost t P 0) (linCost t q 1) = clamp01 ((q + t - P) / (2 * t)) := by
  have h := lc_demand₁ (a := 0) (b := 0) ht (by norm_num) P q
  simp only [sub_zero] at h
  rw [(claim_7_1_a_remark t P q).1, h, lc_xq_zero ht]
  congr 1; ring

/-- The rival at `1` with price `q` against the firm at `0` with price `P`. -/
theorem re_cd₂ {t : ℝ} (ht : 0 < t) (P q : ℝ) :
    coveredDemand (linCost t q 1) (linCost t P 0) = clamp01 ((P + t - q) / (2 * t)) := by
  have h := lc_demand₂ (a := 0) (b := 0) ht (by norm_num) P q
  simp only [sub_zero] at h
  rw [(claim_7_1_a_remark t P q).2, h, lc_xq_zero ht]
  congr 1; field_simp; ring

theorem re_lcg_le_lin {T K C p q : ℝ} (hT : 0 < T) (hC : C ≤ p) (hp : p ≤ q + K) :
    lcgProfit T K C p q ≤ (p - C) * ((q + K - p) / (2 * T)) := by
  unfold lcgProfit
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hz : 0 ≤ (q + K - p) / (2 * T) := div_nonneg (by linarith) (by positivity)
  unfold clamp01
  exact max_le (min_le_right _ _) hz

theorem re_lcg_nonpos {T K C p q : ℝ} (hp : p ≤ C) : lcgProfit T K C p q ≤ 0 := by
  unfold lcgProfit
  have := clamp01_nonneg ((q + K - p) / (2 * T))
  nlinarith

/-- **Two-part profits.** A price `m` that is interior for both parts, satisfies the first-order
condition of the sum, and beats every price at which one part sells nothing, is a global
maximiser of `a·Π(T₁, K₁, q₁) + b·Π(T₂, K₂, q₂)`. -/
theorem re_two_br {a b T₁ T₂ K₁ K₂ C q₁ q₂ m : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hm₁ : q₁ + K₁ - 2 * T₁ ≤ m) (hm₁' : m ≤ q₁ + K₁)
    (hm₂ : q₂ + K₂ - 2 * T₂ ≤ m) (hm₂' : m ≤ q₂ + K₂)
    (hfoc : a * (q₁ + K₁ + C - 2 * m) / (2 * T₁) + b * (q₂ + K₂ + C - 2 * m) / (2 * T₂) = 0)
    (hV : 0 ≤ a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂)
    (hB₁ : ∀ p, q₂ + K₂ < p →
      a * lcgProfit T₁ K₁ C p q₁ ≤ a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂)
    (hB₂ : ∀ p, q₁ + K₁ < p →
      b * lcgProfit T₂ K₂ C p q₂ ≤ a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂)
    (p : ℝ) :
    a * lcgProfit T₁ K₁ C p q₁ + b * lcgProfit T₂ K₂ C p q₂ ≤
      a * lcgProfit T₁ K₁ C m q₁ + b * lcgProfit T₂ K₂ C m q₂ := by
  rcases le_or_gt p C with hpC | hpC
  · have h1 := re_lcg_nonpos (T := T₁) (K := K₁) (q := q₁) hpC
    have h2 := re_lcg_nonpos (T := T₂) (K := K₂) (q := q₂) hpC
    nlinarith
  rcases lt_or_ge (q₂ + K₂) p with h2 | h2
  · rw [lcg_high hT₂ h2.le, mul_zero, add_zero]; exact hB₁ p h2
  rcases lt_or_ge (q₁ + K₁) p with h1 | h1
  · rw [lcg_high hT₁ h1.le, mul_zero, zero_add]; exact hB₂ p h1
  have e₁ := mul_le_mul_of_nonneg_left (re_lcg_le_lin hT₁ hpC.le h1) ha
  have e₂ := mul_le_mul_of_nonneg_left (re_lcg_le_lin hT₂ hpC.le h2) hb
  rw [lcg_mid hT₁ hm₁ hm₁', lcg_mid hT₂ hm₂ hm₂']
  have key : (a * ((m - C) * ((q₁ + K₁ - m) / (2 * T₁))) +
      b * ((m - C) * ((q₂ + K₂ - m) / (2 * T₂)))) -
      (a * ((p - C) * ((q₁ + K₁ - p) / (2 * T₁))) +
      b * ((p - C) * ((q₂ + K₂ - p) / (2 * T₂)))) =
      (m - p) * (a * (q₁ + K₁ + C - 2 * m) / (2 * T₁) + b * (q₂ + K₂ + C - 2 * m) / (2 * T₂)) +
      (a / (2 * T₁) + b / (2 * T₂)) * (m - p) ^ 2 := by ring
  rw [hfoc, mul_zero, zero_add] at key
  have hsq : 0 ≤ (a / (2 * T₁) + b / (2 * T₂)) * (m - p) ^ 2 :=
    mul_nonneg (add_nonneg (div_nonneg ha (by positivity)) (div_nonneg hb (by positivity)))
      (sq_nonneg _)
  linarith

/-- **Mixtures.** With a common rival price `q`, `Kb ≤ Ka`, weights `x`, `1 − x` and
`Ke = x Ka + (1 − x) Kb`, the price `m = (q + Ke + C)/2` maximises
`x·Π(T, Ka) + (1 − x)·Π(T, Kb)` when both parts are interior at `m` and serving only the
`Ka` part (at its own optimum) earns no more: `x (q + Ka − C)² ≤ (q + Ke − C)²`. -/
theorem re_mix_br {x T Ka Kb Ke C q m : ℝ} (hT : 0 < T) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hK : Kb ≤ Ka) (hKe : Ke = x * Ka + (1 - x) * Kb) (hm : m = (q + Ke + C) / 2)
    (hm1 : q + Ka - 2 * T ≤ m) (hm2 : m ≤ q + Kb) (hu0 : 0 ≤ q + Ka - C)
    (hu4 : q + Ka - C ≤ 4 * T) (hux : x * (q + Ka - C) ^ 2 ≤ (q + Ke - C) ^ 2) :
    x * lcgProfit T Ka C m q + (1 - x) * lcgProfit T Kb C m q = (q + Ke - C) ^ 2 / (8 * T) ∧
      ∀ p, x * lcgProfit T Ka C p q + (1 - x) * lcgProfit T Kb C p q ≤
        x * lcgProfit T Ka C m q + (1 - x) * lcgProfit T Kb C m q := by
  have hval : x * lcgProfit T Ka C m q + (1 - x) * lcgProfit T Kb C m q =
      (q + Ke - C) ^ 2 / (8 * T) := by
    rw [lcg_mid hT hm1 (by linarith), lcg_mid hT (by linarith) hm2, hm, hKe]
    field_simp; ring
  refine ⟨hval, fun p => re_two_br hT hT hx0 (by linarith) hm1 (by linarith) (by linarith) hm2
    ?_ ?_ ?_ ?_ p⟩
  · rw [hm, hKe]; ring
  · rw [hval]; positivity
  · intro p _
    have hb := lcg_br_interior (K := Ka) (c := C) (q := q) hT hu0 hu4
    have h := hb.2.1 p
    rw [hb.1] at h
    rw [hval]
    calc x * lcgProfit T Ka C p q ≤ x * ((q + Ka - C) ^ 2 / (8 * T)) :=
          mul_le_mul_of_nonneg_left h hx0
      _ = x * (q + Ka - C) ^ 2 / (8 * T) := by ring
      _ ≤ (q + Ke - C) ^ 2 / (8 * T) := by gcongr
  · intro p hp
    rw [lcg_high hT (by linarith : q + Kb ≤ p), mul_zero, hval]
    positivity

/-! ### Review Exercise 27: bundling (Whinston) -/

/-- Market A demand (Exercise 27): everybody buys at `p ≤ v_`, only the fraction `x` of
high-valuation consumers at `v_ < p ≤ v̄`, nobody above `v̄`. -/
noncomputable def re27DemandA (x vbar vlow p : ℝ) : ℝ :=
  if p ≤ vlow then 1 else if p ≤ vbar then x else 0

/-- Firm 1's profit in market A. -/
noncomputable def re27ProfitA (x vbar vlow cA p : ℝ) : ℝ := (p - cA) * re27DemandA x vbar vlow p

/-- The average valuation `vᵉ = x v̄ + (1 − x) v_`. -/
noncomputable def re27Ve (x vbar vlow : ℝ) : ℝ := x * vbar + (1 - x) * vlow

/-- The cutoff location of the consumers of A-type `v` under bundling: firm 1 (at `0`) sells the
bundle at `p̄`, so its effective price for good B is `p̄ − v`; firm 2 (at `1`) charges `p₂`. -/
noncomputable def re27Cutoff (t pbar v p₂ : ℝ) : ℝ := (p₂ - (pbar - v) + t) / (2 * t)

/-- Firm 1's bundle demand: each A-type's covered-market demand at the effective price `p̄ − v`,
weighted by its population share (valuations in A independent of locations in B). -/
noncomputable def re27BundleDemand (t x vbar vlow pbar p₂ : ℝ) : ℝ :=
  x * coveredDemand (linCost t (pbar - vbar) 0) (linCost t p₂ 1) +
    (1 - x) * coveredDemand (linCost t (pbar - vlow) 0) (linCost t p₂ 1)

/-- Firm 1's profit from the bundle (unit cost `c_A + c_B`). -/
noncomputable def re27BundleProfit₁ (t x vbar vlow cA cB pbar p₂ : ℝ) : ℝ :=
  (pbar - cA - cB) * re27BundleDemand t x vbar vlow pbar p₂

/-- Firm 2's profit in market B (own price first) when firm 1 bundles. -/
noncomputable def re27BundleProfit₂ (t x vbar vlow cB p₂ pbar : ℝ) : ℝ :=
  (p₂ - cB) * (x * coveredDemand (linCost t p₂ 1) (linCost t (pbar - vbar) 0) +
    (1 - x) * coveredDemand (linCost t p₂ 1) (linCost t (pbar - vlow) 0))

/-- Firm 1's reaction curve under bundling, `R̃₁(p₂) = (p₂ + vᵉ + t + c_A + c_B)/2`. -/
noncomputable def re27BundleReaction (t x vbar vlow cA cB p₂ : ℝ) : ℝ :=
  (p₂ + re27Ve x vbar vlow + t + cA + cB) / 2

theorem re27_profit₁_eq {t : ℝ} (ht : 0 < t) (x vbar vlow cA cB pbar q : ℝ) :
    re27BundleProfit₁ t x vbar vlow cA cB pbar q =
      x * lcgProfit t (t + vbar) (cA + cB) pbar q +
        (1 - x) * lcgProfit t (t + vlow) (cA + cB) pbar q := by
  unfold re27BundleProfit₁ re27BundleDemand lcgProfit
  rw [re_cd₁ ht, re_cd₁ ht, show q + t - (pbar - vbar) = q + (t + vbar) - pbar by ring,
    show q + t - (pbar - vlow) = q + (t + vlow) - pbar by ring]
  ring

theorem re27_profit₂_eq {t : ℝ} (ht : 0 < t) (x vbar vlow cB p₂ pbar : ℝ) :
    re27BundleProfit₂ t x vbar vlow cB p₂ pbar =
      (1 - x) * lcgProfit t (t - vlow) cB p₂ pbar + x * lcgProfit t (t - vbar) cB p₂ pbar := by
  unfold re27BundleProfit₂ lcgProfit
  rw [re_cd₂ ht, re_cd₂ ht, show pbar - vbar + t - p₂ = pbar + (t - vbar) - p₂ by ring,
    show pbar - vlow + t - p₂ = pbar + (t - vlow) - p₂ by ring]
  ring

/-- **Review Exercise 27 (i)** (Tirole, p. 467). Selling separately: (a) in market A the price
`p_A = v_` is optimal, uniquely, with profit `v_ − c_A` (serving only the high types earns at
most `x(v̄ − c_A) < v_ − c_A`); (b) in market B the reaction curves are
`Rᵢ(pⱼ) = (pⱼ + c_B + t)/2`, global best responses for `c_B − t ≤ pⱼ ≤ c_B + 3t`; (c) the
unique Nash equilibrium is `p₁ = p₂ = c_B + t`, with profit `t/2` each. -/
theorem review_exercise_27_i {t x vbar vlow cA cB : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hcA : cA < vlow) (hW : x * (vbar - cA) < vlow - cA) :
    re27ProfitA x vbar vlow cA vlow = vlow - cA ∧
      (∀ p, p ≠ vlow → re27ProfitA x vbar vlow cA p < re27ProfitA x vbar vlow cA vlow) ∧
      (∀ q, ex72Reaction t cB q = (q + cB + t) / 2) ∧
      (∀ q, cB - t ≤ q → q ≤ cB + 3 * t → ∀ p,
        linProfit₁ t cB p q ≤ linProfit₁ t cB (ex72Reaction t cB q) q ∧
          linProfit₂ t cB p q ≤ linProfit₂ t cB (ex72Reaction t cB q) q) ∧
      (∀ p₁ p₂, IsNashPair (linProfit₁ t cB) (linProfit₂ t cB) p₁ p₂ ↔
        p₁ = cB + t ∧ p₂ = cB + t) ∧
      linProfit₁ t cB (cB + t) (cB + t) = t / 2 ∧ linProfit₂ t cB (cB + t) (cB + t) = t / 2 := by
  have hval : re27ProfitA x vbar vlow cA vlow = vlow - cA := by
    simp only [re27ProfitA, re27DemandA, le_refl, ↓reduceIte, mul_one]
  have hR := exercise_7_2_i_reaction ht cB cB
  have hN := exercise_7_2_i (c₁ := cB) (c₂ := cB) ht
    (by rw [sub_self, abs_zero]; positivity)
  have hP : ex72Price t cB cB = cB + t := by unfold ex72Price; ring
  have hPr : ex72Profit t cB cB = t / 2 := by unfold ex72Profit; field_simp; ring
  refine ⟨hval, fun p hp => ?_, fun q => by unfold ex72Reaction; ring,
    fun q h1 h2 p => ⟨(hR.2.1 q h1 h2 p).1, (hR.2.2 q h1 h2 p).1⟩, fun p₁ p₂ => ?_, ?_, ?_⟩
  · rw [hval]
    by_cases h1 : p ≤ vlow
    · simp only [re27ProfitA, re27DemandA, h1, ↓reduceIte, mul_one]
      exact lt_of_le_of_ne (by linarith) (by intro h; exact hp (by linarith))
    by_cases h2 : p ≤ vbar
    · simp only [re27ProfitA, re27DemandA, h1, h2, ↓reduceIte]
      nlinarith
    · simp only [re27ProfitA, re27DemandA, h1, h2, ↓reduceIte, mul_zero]
      linarith
  · rw [hN.1, hP]
  · have := hN.2.2.2.2.2.1; rwa [hP, hPr] at this
  · have := hN.2.2.2.2.2.2; rwa [hP, hPr] at this

/-- **Review Exercise 27 (ii), first part** (Tirole, pp. 467-468). Firm 1 bundles and firm 2
enters: a consumer of A-type `v` at `y ∈ [0, 1]` prefers the bundle iff `y` lies left of her
type's cutoff `(p₂ − (p̄ − v) + t)/2t`; there are two cutoff locations, the high types'
strictly to the right of the low types', `x̄ − x_ = (v̄ − v_)/2t`. -/
theorem review_exercise_27_ii_a {t vbar vlow pbar p₂ : ℝ} (ht : 0 < t) (hv : vlow < vbar) :
    (∀ v y, y ∈ Set.Icc (0 : ℝ) 1 →
      (linCost t (pbar - v) 0 y ≤ linCost t p₂ 1 y ↔ y ≤ re27Cutoff t pbar v p₂)) ∧
      re27Cutoff t pbar vbar p₂ - re27Cutoff t pbar vlow p₂ = (vbar - vlow) / (2 * t) ∧
      re27Cutoff t pbar vlow p₂ < re27Cutoff t pbar vbar p₂ := by
  refine ⟨fun v y hy => ?_, by unfold re27Cutoff; field_simp; ring, ?_⟩
  · unfold linCost re27Cutoff
    rw [sub_zero, abs_of_nonneg hy.1, abs_of_nonpos (by linarith [hy.2]),
      le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · unfold re27Cutoff
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Review Exercise 27 (ii), second part** (Tirole, p. 468). Firm 1's bundle demand is the
population-weighted sum of the two types' demands `clamp(cutoff)`; when both cutoffs lie in
`[0, 1]` it equals `[p₂ − (p̄ − vᵉ) + t]/2t`, `vᵉ = x v̄ + (1 − x) v_`. -/
theorem review_exercise_27_ii_b {t x vbar vlow pbar p₂ : ℝ} (ht : 0 < t) (hv : vlow ≤ vbar) :
    re27BundleDemand t x vbar vlow pbar p₂ =
        x * clamp01 (re27Cutoff t pbar vbar p₂) + (1 - x) * clamp01 (re27Cutoff t pbar vlow p₂) ∧
      (0 ≤ re27Cutoff t pbar vlow p₂ → re27Cutoff t pbar vbar p₂ ≤ 1 →
        re27BundleDemand t x vbar vlow pbar p₂ =
          (p₂ - (pbar - re27Ve x vbar vlow) + t) / (2 * t)) := by
  have hd : re27BundleDemand t x vbar vlow pbar p₂ =
      x * clamp01 (re27Cutoff t pbar vbar p₂) + (1 - x) * clamp01 (re27Cutoff t pbar vlow p₂) := by
    unfold re27BundleDemand re27Cutoff
    rw [re_cd₁ ht, re_cd₁ ht, show p₂ + t - (pbar - vbar) = p₂ - (pbar - vbar) + t by ring,
      show p₂ + t - (pbar - vlow) = p₂ - (pbar - vlow) + t by ring]
  refine ⟨hd, fun h0 h1 => ?_⟩
  have hle : re27Cutoff t pbar vlow p₂ ≤ re27Cutoff t pbar vbar p₂ := by
    unfold re27Cutoff; gcongr
  rw [hd, clamp01_of_mem (by linarith) h1, clamp01_of_mem h0 (by linarith)]
  unfold re27Cutoff re27Ve; field_simp; ring

/-- **Review Exercise 27 (ii), third part** (Tirole, p. 468). (a) Firm 1's new reaction curve
`R̃₁(p₂) = (p₂ + vᵉ + t + c_A + c_B)/2` satisfies `R̃₁(p₂) < R₁(p₂) + v_` for every `p₂`
(`R̃₁ − R₁ − v_ = (vᵉ + c_A − 2v_)/2 < 0` by `x(v̄ − c_A) < v_ − c_A`); (b) `R̃₁(p₂)` is a global
best response to `p₂`, earning `(p₂ + t + vᵉ − c_A − c_B)²/8t`, whenever both cutoffs are
interior at `R̃₁(p₂)` and serving only the high types is not better. -/
theorem review_exercise_27_ii_c {t x vbar vlow cA cB : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hv : vlow < vbar) (hcA : cA < vlow) (hW : x * (vbar - cA) < vlow - cA) :
    (∀ p₂, re27BundleReaction t x vbar vlow cA cB p₂ < ex72Reaction t cB p₂ + vlow) ∧
      ∀ q, 0 ≤ re27Cutoff t (re27BundleReaction t x vbar vlow cA cB q) vlow q →
        re27Cutoff t (re27BundleReaction t x vbar vlow cA cB q) vbar q ≤ 1 →
        q + t + vbar - cA - cB ≤ 4 * t →
        x * (q + t + vbar - cA - cB) ^ 2 ≤ (q + t + re27Ve x vbar vlow - cA - cB) ^ 2 →
        re27BundleProfit₁ t x vbar vlow cA cB (re27BundleReaction t x vbar vlow cA cB q) q =
            (q + t + re27Ve x vbar vlow - cA - cB) ^ 2 / (8 * t) ∧
          ∀ p, re27BundleProfit₁ t x vbar vlow cA cB p q ≤
            re27BundleProfit₁ t x vbar vlow cA cB (re27BundleReaction t x vbar vlow cA cB q) q := by
  refine ⟨fun p₂ => ?_, fun q h0 h1 h4 hx => ?_⟩
  · unfold re27BundleReaction ex72Reaction re27Ve
    nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ vlow - cA)]
  · unfold re27Cutoff re27BundleReaction at h0 h1
    rw [le_div_iff₀ (by positivity), zero_mul] at h0
    rw [div_le_iff₀ (by positivity), one_mul] at h1
    have hve : re27Ve x vbar vlow - vlow = x * (vbar - vlow) := by unfold re27Ve; ring
    have hvb : vlow ≤ re27Ve x vbar vlow := by nlinarith
    have hm := re_mix_br (x := x) (T := t) (Ka := t + vbar) (Kb := t + vlow)
      (Ke := t + re27Ve x vbar vlow) (C := cA + cB) (q := q)
      (m := (q + re27Ve x vbar vlow + t + cA + cB) / 2) ht hx0 hx1 (by linarith)
      (by unfold re27Ve; ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith)
      (by convert hx using 2 <;> ring)
    simp only [re27_profit₁_eq ht]
    unfold re27BundleReaction
    refine ⟨?_, hm.2⟩
    rw [hm.1]; ring

/-- **Review Exercise 27 (ii), the bundling equilibrium** (Tirole, p. 468; derived for (ii d)).
Write `α = v_ − c_A`, `β = v̄ − c_A`, `w = vᵉ − c_A`. If `w < 3t`, both cutoffs are interior
(`2w/3 − α ≤ t`, `β − 2w/3 ≤ t`) and neither firm gains by serving only one A-type
(`x(2t − w/3 + β)² ≤ (2t + 2w/3)²`, `(1 − x)(2t + w/3 − α)² ≤ (2t − 2w/3)²`), then
`p̄ = c_A + c_B + t + w/3`, `p₂ = c_B + t − w/3` is a Nash equilibrium of the post-entry price
game under bundling, with profits `(t + w/3)²/2t` for firm 1 and `(t − w/3)²/2t` for firm 2. -/
theorem review_exercise_27_ii_c_eqm {t x vbar vlow cA cB : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hv : vlow < vbar) (hcA : cA < vlow)
    (hw3 : re27Ve x vbar vlow - cA < 3 * t)
    (hHa : 2 * (re27Ve x vbar vlow - cA) / 3 - (vlow - cA) ≤ t)
    (hHb : vbar - cA - 2 * (re27Ve x vbar vlow - cA) / 3 ≤ t)
    (hX1 : x * (2 * t - (re27Ve x vbar vlow - cA) / 3 + (vbar - cA)) ^ 2 ≤
      (2 * t + 2 * (re27Ve x vbar vlow - cA) / 3) ^ 2)
    (hX2 : (1 - x) * (2 * t + (re27Ve x vbar vlow - cA) / 3 - (vlow - cA)) ^ 2 ≤
      (2 * t - 2 * (re27Ve x vbar vlow - cA) / 3) ^ 2) :
    IsNashPair (re27BundleProfit₁ t x vbar vlow cA cB) (re27BundleProfit₂ t x vbar vlow cB)
        (cA + cB + t + (re27Ve x vbar vlow - cA) / 3) (cB + t - (re27Ve x vbar vlow - cA) / 3) ∧
      re27BundleProfit₁ t x vbar vlow cA cB (cA + cB + t + (re27Ve x vbar vlow - cA) / 3)
          (cB + t - (re27Ve x vbar vlow - cA) / 3) =
        (t + (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) ∧
      re27BundleProfit₂ t x vbar vlow cB (cB + t - (re27Ve x vbar vlow - cA) / 3)
          (cA + cB + t + (re27Ve x vbar vlow - cA) / 3) =
        (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) := by
  have hve : re27Ve x vbar vlow - vlow = x * (vbar - vlow) := by unfold re27Ve; ring
  have hvb : vlow ≤ re27Ve x vbar vlow := by nlinarith
  set w := re27Ve x vbar vlow - cA with hw
  have h1 := re_mix_br (x := x) (T := t) (Ka := t + vbar) (Kb := t + vlow)
    (Ke := t + re27Ve x vbar vlow) (C := cA + cB) (q := cB + t - w / 3)
    (m := cA + cB + t + w / 3) ht hx0 hx1 (by linarith) (by unfold re27Ve; ring)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert hX1 using 2 <;> linarith)
  have h2 := re_mix_br (x := 1 - x) (T := t) (Ka := t - vlow) (Kb := t - vbar)
    (Ke := t - re27Ve x vbar vlow) (C := cB) (q := cA + cB + t + w / 3)
    (m := cB + t - w / 3) ht (by linarith) (by linarith) (by linarith) (by unfold re27Ve; ring)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by convert hX2 using 2 <;> linarith)
  simp only [sub_sub_cancel] at h2
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, ?_, ?_⟩
  · simp only [re27_profit₁_eq ht]; exact h1.2 b
  · simp only [re27_profit₂_eq ht]; exact h2.2 b
  · rw [re27_profit₁_eq ht, h1.1]
    rw [show cB + t - w / 3 + (t + re27Ve x vbar vlow) - (cA + cB) = 2 * (t + w / 3) by
      linarith]
    field_simp; ring
  · rw [re27_profit₂_eq ht, h2.1]
    rw [show cA + cB + t + w / 3 + (t - re27Ve x vbar vlow) - cB = 2 * (t - w / 3) by
      linarith]
    field_simp; ring

/-- A concrete instance of the bundling equilibrium: `t = 1`, `c_A = c_B = 0`, `x = 1/2`,
`v_ = 1`, `v̄ = 3/2` (so `x(v̄ − c_A) = 3/4 < 1 = v_ − c_A`); `w = 5/4`, `p̄ = 17/12`,
`p₂ = 7/12`. -/
theorem review_exercise_27_ii_c_eqm_instance :
    (1 / 2 : ℝ) * (3 / 2 - 0) < 1 - 0 ∧
      IsNashPair (re27BundleProfit₁ 1 (1 / 2) (3 / 2) 1 0 0)
        (re27BundleProfit₂ 1 (1 / 2) (3 / 2) 1 0)
        (0 + 0 + 1 + (re27Ve (1 / 2) (3 / 2) 1 - 0) / 3)
        (0 + 1 - (re27Ve (1 / 2) (3 / 2) 1 - 0) / 3) ∧
      re27Ve (1 / 2) (3 / 2) 1 - 0 = 5 / 4 := by
  have hve : re27Ve (1 / 2) (3 / 2) 1 = 5 / 4 := by unfold re27Ve; norm_num
  refine ⟨by norm_num, (review_exercise_27_ii_c_eqm (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_).1, by rw [hve]; norm_num⟩ <;>
    rw [hve] <;> norm_num

/-- **Review Exercise 27 (ii), last part** (Tirole, p. 468; verbal: "informally determine whether
bundling is good for entry deterrence and for entry accommodation"). The precise content, at the
equilibria of `review_exercise_27_i` and `review_exercise_27_ii_c_eqm`, with `w = vᵉ − c_A`:
(a) bundling strictly lowers firm 2's post-entry profit, `(t − w/3)²/2t < t/2`;
(b) so for every entry cost `F` with `(t − w/3)²/2t < F ≤ t/2`, firm 2 enters without bundling
but not with it — a credible bundling commitment deters entry;
(c) if entry is accommodated, bundling strictly lowers firm 1's profit:
`(t + w/3)²/2t < (v_ − c_A) + t/2`. -/
theorem review_exercise_27_ii_d {t x vbar vlow cA : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hv : vlow < vbar) (hcA : cA < vlow) (hW : x * (vbar - cA) < vlow - cA)
    (hw3 : re27Ve x vbar vlow - cA < 3 * t) :
    (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) < t / 2 ∧
      (∀ F, (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) < F → F ≤ t / 2 →
        (t - (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) - F < 0 ∧ 0 ≤ t / 2 - F) ∧
      (t + (re27Ve x vbar vlow - cA) / 3) ^ 2 / (2 * t) < (vlow - cA) + t / 2 := by
  have hw0 : 0 < re27Ve x vbar vlow - cA := by
    unfold re27Ve; nlinarith
  have hw2 : re27Ve x vbar vlow - cA < 2 * (vlow - cA) := by
    unfold re27Ve; nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ vlow - cA)]
  set w := re27Ve x vbar vlow - cA
  refine ⟨?_, fun F h1 h2 => ⟨by linarith, by linarith⟩, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### Review Exercise 31: most-favored-nation clauses (DeGraba) -/

/-- The harmonic mean `H = 2l₁l₂/(l₁ + l₂)`, which fixes the uniform price `c + tH`. -/
noncomputable def re31H (l₁ l₂ : ℝ) : ℝ := 2 * l₁ * l₂ / (l₁ + l₂)

/-- The location of the indifferent consumer in a market of length `l` (firm 0 at `0` charging
`p₀`, the local firm at `l` charging `p`): `(p − p₀ + tl)/2t`. -/
noncomputable def re31Cutoff (t l p₀ p : ℝ) : ℝ := (p - p₀ + t * l) / (2 * t)

/-- Nash equilibrium with price discrimination: firm 0 chooses one price per market, firm `i`
(the local firm at the other extremity of market `i`) its own price. Market `i` of length `lᵢ`
is the unit city with transport rate `t lᵢ` (`re31_rescale`). -/
def re31IsDiscNash (t c l₁ l₂ p₀₁ p₀₂ p₁ p₂ : ℝ) : Prop :=
  (∀ a b, linProfit₁ (t * l₁) c a p₁ + linProfit₁ (t * l₂) c b p₂ ≤
      linProfit₁ (t * l₁) c p₀₁ p₁ + linProfit₁ (t * l₂) c p₀₂ p₂) ∧
    (∀ b, linProfit₂ (t * l₁) c b p₀₁ ≤ linProfit₂ (t * l₁) c p₁ p₀₁) ∧
    ∀ b, linProfit₂ (t * l₂) c b p₀₂ ≤ linProfit₂ (t * l₂) c p₂ p₀₂

/-- Nash equilibrium under a most-favored-nation clause: firm 0 charges one price in both
markets. -/
def re31IsUnifNash (t c l₁ l₂ p₀ p₁ p₂ : ℝ) : Prop :=
  (∀ a, linProfit₁ (t * l₁) c a p₁ + linProfit₁ (t * l₂) c a p₂ ≤
      linProfit₁ (t * l₁) c p₀ p₁ + linProfit₁ (t * l₂) c p₀ p₂) ∧
    (∀ b, linProfit₂ (t * l₁) c b p₀ ≤ linProfit₂ (t * l₁) c p₁ p₀) ∧
    ∀ b, linProfit₂ (t * l₂) c b p₀ ≤ linProfit₂ (t * l₂) c p₂ p₀

/-- A market of length `l`, consumers uniform with unit total mass: the consumer at `y ∈ [0, l]`
weakly prefers firm 0 iff `y ≤ (p − p₀ + tl)/2t`; rescaling `y = l s` makes it the unit city
with transport rate `tl`, and firm 0's demand (a mass) is `clamp(cutoff / l)`. -/
theorem re31_rescale {t l p₀ p : ℝ} (ht : 0 < t) (hl : 0 < l) :
    (∀ y, 0 ≤ y → y ≤ l →
      (p₀ + t * y ≤ p + t * (l - y) ↔ y ≤ re31Cutoff t l p₀ p) ∧
      (p₀ + t * y ≤ p + t * (l - y) ↔ linCost (t * l) p₀ 0 (y / l) ≤ linCost (t * l) p 1 (y / l))) ∧
      coveredDemand (linCost (t * l) p₀ 0) (linCost (t * l) p 1) =
        clamp01 (re31Cutoff t l p₀ p / l) := by
  refine ⟨fun y hy0 hyl => ⟨?_, ?_⟩, ?_⟩
  · unfold re31Cutoff
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · unfold linCost
    have h1 : y / l ≤ 1 := (div_le_one hl).2 hyl
    rw [sub_zero, abs_of_nonneg (div_nonneg hy0 hl.le), abs_of_nonpos (by linarith),
      show t * l * (y / l) = t * y by field_simp,
      show t * l * -(y / l - 1) = t * (l - y) by field_simp; ring]
  · rw [re_cd₁ (mul_pos ht hl)]
    unfold re31Cutoff
    congr 1; field_simp; ring

theorem re31_lcg {t l : ℝ} (ht : 0 < t) (hl : 0 < l) (c : ℝ) :
    linProfit₁ (t * l) c = lcgProfit (t * l) (t * l) c ∧
      linProfit₂ (t * l) c = lcgProfit (t * l) (t * l) c :=
  ci_linProfit_lcg (mul_pos ht hl) c

theorem re31_eq_profit {T c : ℝ} (hT : 0 < T) : lcgProfit T T c (c + T) (c + T) = T / 2 := by
  rw [lcg_mid hT (by linarith) (by linarith)]; field_simp; ring

/-- **Review Exercise 31 (i)** (Tirole, pp. 468-469). With price discrimination the Nash
equilibria in prices are exactly `p₀ᵢ = pᵢ = c + tlᵢ` in each market; each firm earns `tlᵢ/2`
in market `i`. Market 1 is at least as profitable as market 2 (`l₁ ≥ l₂`), strictly so iff
`l₁ > l₂`. -/
theorem review_exercise_31_i {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    (∀ p₀₁ p₀₂ p₁ p₂, re31IsDiscNash t c l₁ l₂ p₀₁ p₀₂ p₁ p₂ ↔
      p₀₁ = c + t * l₁ ∧ p₁ = c + t * l₁ ∧ p₀₂ = c + t * l₂ ∧ p₂ = c + t * l₂) ∧
      linProfit₁ (t * l₁) c (c + t * l₁) (c + t * l₁) = t * l₁ / 2 ∧
      linProfit₂ (t * l₁) c (c + t * l₁) (c + t * l₁) = t * l₁ / 2 ∧
      linProfit₁ (t * l₂) c (c + t * l₂) (c + t * l₂) = t * l₂ / 2 ∧
      linProfit₂ (t * l₂) c (c + t * l₂) (c + t * l₂) = t * l₂ / 2 ∧
      t * l₂ / 2 ≤ t * l₁ / 2 ∧ (t * l₂ / 2 < t * l₁ / 2 ↔ l₂ < l₁) := by
  have hl₁ : 0 < l₁ := by linarith
  have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
  have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
  obtain ⟨e₁, f₁⟩ := re31_lcg ht hl₁ c
  obtain ⟨e₂, f₂⟩ := re31_lcg ht hl₂ c
  refine ⟨fun p₀₁ p₀₂ p₁ p₂ => ?_, ?_, ?_, ?_, ?_, by nlinarith, ?_⟩
  · unfold re31IsDiscNash
    rw [e₁, e₂, f₁, f₂]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have n1 : IsNashPair (lcgProfit (t * l₁) (t * l₁) c) (lcgProfit (t * l₁) (t * l₁) c)
          p₀₁ p₁ := ⟨fun a => by linarith [h0 a p₀₂], h1⟩
      have n2 : IsNashPair (lcgProfit (t * l₂) (t * l₂) c) (lcgProfit (t * l₂) (t * l₂) c)
          p₀₂ p₂ := ⟨fun b => by linarith [h0 p₀₁ b], h2⟩
      obtain ⟨a1, a2⟩ := (lcg_nash_iff hT₁ hT₁ hT₁ (by ring) p₀₁ p₁).1 n1
      obtain ⟨b1, b2⟩ := (lcg_nash_iff hT₂ hT₂ hT₂ (by ring) p₀₂ p₂).1 n2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      have n1 := (lcg_nash_iff hT₁ hT₁ hT₁ (by ring) (c + t * l₁) (c + t * l₁)).2
        ⟨by ring, by ring⟩
      have n2 := (lcg_nash_iff hT₂ hT₂ hT₂ (by ring) (c + t * l₂) (c + t * l₂)).2
        ⟨by ring, by ring⟩
      exact ⟨fun a b => add_le_add (n1.1 a) (n2.1 b), n1.2, n2.2⟩
  · rw [e₁]; exact re31_eq_profit hT₁
  · rw [f₁]; exact re31_eq_profit hT₁
  · rw [e₂]; exact re31_eq_profit hT₂
  · rw [f₂]; exact re31_eq_profit hT₂
  · constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith

/-- Facts about the harmonic mean `H` for `0 < l₂ ≤ l₁`. -/
theorem re31_H_facts {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    re31H l₁ l₂ * (l₁ + l₂) = 2 * l₁ * l₂ ∧ l₂ ≤ re31H l₁ l₂ ∧ re31H l₁ l₂ ≤ l₁ ∧
      re31H l₁ l₂ ≤ (l₁ + l₂) / 2 ∧
      (l₂ < l₁ → l₂ < re31H l₁ l₂ ∧ re31H l₁ l₂ < l₁ ∧ re31H l₁ l₂ < (l₁ + l₂) / 2) := by
  have hs : 0 < l₁ + l₂ := by linarith
  have hmul : re31H l₁ l₂ * (l₁ + l₂) = 2 * l₁ * l₂ := by
    unfold re31H; field_simp
  refine ⟨hmul, ?_, ?_, ?_, fun h => ⟨?_, ?_, ?_⟩⟩
  · refine le_of_mul_le_mul_right ?_ hs; rw [hmul]; nlinarith
  · refine le_of_mul_le_mul_right ?_ hs; rw [hmul]; nlinarith
  · refine le_of_mul_le_mul_right ?_ hs; rw [hmul]; nlinarith [sq_nonneg (l₁ - l₂)]
  · refine lt_of_mul_lt_mul_right ?_ hs.le; rw [hmul]; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ hs.le; rw [hmul]; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ hs.le; rw [hmul]
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]

/-- The "abandon market 2" bound: `(H + 3l₁)² ≤ 32Hl₁` iff `9l₁² ≤ 34l₁l₂ + 39l₂²`. -/
theorem re31_key {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    (9 * l₁ ^ 2 ≤ 34 * l₁ * l₂ + 39 * l₂ ^ 2 ↔
      (re31H l₁ l₂ + 3 * l₁) ^ 2 ≤ 32 * re31H l₁ l₂ * l₁) := by
  have hl₁ : 0 < l₁ := by linarith
  have hs : 0 < l₁ + l₂ := by linarith
  have hmul : re31H l₁ l₂ * (l₁ + l₂) = 2 * l₁ * l₂ := (re31_H_facts hl₂ hl).1
  set H := re31H l₁ l₂
  have e1 : (H + 3 * l₁) ^ 2 * (l₁ + l₂) ^ 2 = l₁ ^ 2 * (3 * l₁ + 5 * l₂) ^ 2 := by
    have : (H + 3 * l₁) * (l₁ + l₂) = l₁ * (3 * l₁ + 5 * l₂) := by linear_combination hmul
    rw [← mul_pow, this, mul_pow]
  have e2 : 32 * H * l₁ * (l₁ + l₂) ^ 2 = l₁ ^ 2 * (64 * l₂ * (l₁ + l₂)) := by
    linear_combination (32 * l₁ * (l₁ + l₂)) * hmul
  have hsq : 0 < (l₁ + l₂) ^ 2 := by positivity
  have hl1 : 0 < l₁ ^ 2 := by positivity
  constructor
  · intro h
    have h' : (H + 3 * l₁) ^ 2 * (l₁ + l₂) ^ 2 ≤ 32 * H * l₁ * (l₁ + l₂) ^ 2 := by
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hl1.le
    exact le_of_mul_le_mul_right h' hsq
  · intro h
    have h' := mul_le_mul_of_nonneg_right h hsq.le
    rw [e1, e2] at h'
    have := le_of_mul_le_mul_left h' hl1
    nlinarith

/-- **Review Exercise 31 (ii), the uniform-pricing equilibrium** (Tirole, p. 469; derived),
exact form. Under a most-favored-nation clause with `0 < l₂ ≤ l₁` and
`9l₁² ≤ 34l₁l₂ + 39l₂²` (i.e. `l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`), firm 0's uniform price
`p₀ = c + tH`, `H = 2l₁l₂/(l₁ + l₂)`, and the local prices `pᵢ = c + t(H + lᵢ)/2` form a Nash
equilibrium (global best responses). Firm 0 earns `tH`, firm `i` earns `t(H + lᵢ)²/8lᵢ`, and
firm 0's share of market `i` is `(3lᵢ − H)/4lᵢ`. The bound is exact:
`review_exercise_31_ii_exists_iff`. -/
theorem review_exercise_31_ii_eqm_exact {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁)
    (h9 : 9 * l₁ ^ 2 ≤ 34 * l₁ * l₂ + 39 * l₂ ^ 2) :
    re31IsUnifNash t c l₁ l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2)
        (c + t * (re31H l₁ l₂ + l₂) / 2) ∧
      linProfit₁ (t * l₁) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) +
          linProfit₁ (t * l₂) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) =
        t * re31H l₁ l₂ ∧
      linProfit₂ (t * l₁) c (c + t * (re31H l₁ l₂ + l₁) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₁) ^ 2 / (8 * l₁) ∧
      linProfit₂ (t * l₂) c (c + t * (re31H l₁ l₂ + l₂) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₂) ^ 2 / (8 * l₂) ∧
      coveredDemand (linCost (t * l₁) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₁) (c + t * (re31H l₁ l₂ + l₁) / 2) 1) =
        (3 * l₁ - re31H l₁ l₂) / (4 * l₁) ∧
      coveredDemand (linCost (t * l₂) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) 1) =
        (3 * l₂ - re31H l₁ l₂) / (4 * l₂) := by
  have hl₁ : 0 < l₁ := by linarith
  have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
  have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
  obtain ⟨hmul, hH2, hH1, -, -⟩ := re31_H_facts hl₂ hl
  obtain ⟨e₁, f₁⟩ := re31_lcg ht hl₁ c
  obtain ⟨e₂, f₂⟩ := re31_lcg ht hl₂ c
  set H := re31H l₁ l₂ with hH
  have hH0 : 0 < H := by linarith
  -- `H ≤ 2 l₂`
  have hH22 : H ≤ 2 * l₂ := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < l₁ + l₂); rw [hmul]; nlinarith
  have tH1 : t * H ≤ t * l₁ := mul_le_mul_of_nonneg_left hH1 ht.le
  have tH2 : t * H ≤ t * (2 * l₂) := mul_le_mul_of_nonneg_left hH22 ht.le
  have tH2' : t * l₂ ≤ t * H := mul_le_mul_of_nonneg_left hH2 ht.le
  have tl : t * l₂ ≤ t * l₁ := mul_le_mul_of_nonneg_left hl ht.le
  -- firm 0's value at the candidate
  have hval : 1 * lcgProfit (t * l₁) (t * l₁) c (c + t * H) (c + t * (H + l₁) / 2) +
      1 * lcgProfit (t * l₂) (t * l₂) c (c + t * H) (c + t * (H + l₂) / 2) = t * H := by
    rw [lcg_mid (K := t * l₁) (c := c) (p := c + t * H) (q := c + t * (H + l₁) / 2) hT₁
      (by linarith) (by linarith),
      lcg_mid (K := t * l₂) (c := c) (p := c + t * H) (q := c + t * (H + l₂) / 2) hT₂
      (by linarith) (by linarith)]
    have hs : l₁ + l₂ ≠ 0 := by linarith
    rw [hH, re31H]; field_simp; ring
  have hfoc : 1 * (c + t * (H + l₁) / 2 + t * l₁ + c - 2 * (c + t * H)) / (2 * (t * l₁)) +
      1 * (c + t * (H + l₂) / 2 + t * l₂ + c - 2 * (c + t * H)) / (2 * (t * l₂)) = 0 := by
    have hs : l₁ + l₂ ≠ 0 := by linarith
    rw [hH, re31H]; field_simp; ring
  have hkey : (H + 3 * l₁) ^ 2 ≤ 32 * H * l₁ := (re31_key hl₂ hl).1 h9
  have hbr0 : ∀ a, 1 * lcgProfit (t * l₁) (t * l₁) c a (c + t * (H + l₁) / 2) +
      1 * lcgProfit (t * l₂) (t * l₂) c a (c + t * (H + l₂) / 2) ≤
      1 * lcgProfit (t * l₁) (t * l₁) c (c + t * H) (c + t * (H + l₁) / 2) +
      1 * lcgProfit (t * l₂) (t * l₂) c (c + t * H) (c + t * (H + l₂) / 2) := by
    refine re_two_br hT₁ hT₂ zero_le_one zero_le_one (by linarith) (by linarith)
      (by linarith) (by linarith) hfoc (by rw [hval]; positivity) (fun p _ => ?_) (fun p hp => ?_)
    · rw [hval, one_mul]
      have hb := lcg_br_interior (T := t * l₁) (K := t * l₁) (c := c)
        (q := c + t * (H + l₁) / 2) hT₁ (by linarith) (by linarith)
      have h := hb.2.1 p
      rw [hb.1] at h
      refine h.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have e : (c + t * (H + l₁) / 2 + t * l₁ - c) ^ 2 = t ^ 2 * (H + 3 * l₁) ^ 2 / 4 := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hkey (sq_nonneg t)]
    · rw [lcg_high (K := t * l₂) (c := c) (p := p) (q := c + t * (H + l₂) / 2) hT₂ (by linarith),
        mul_zero, hval]; positivity
  refine ⟨⟨fun a => ?_, fun b => ?_, fun b => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁, e₂]; simpa only [one_mul] using hbr0 a
  · rw [f₁]
    have hb := lcg_br_interior (T := t * l₁) (K := t * l₁) (c := c) (q := c + t * H) hT₁
      (by linarith) (by linarith)
    have h := hb.2.1 b
    rwa [show (c + t * H + t * l₁ + c) / 2 = c + t * (H + l₁) / 2 by ring] at h
  · rw [f₂]
    have hb := lcg_br_interior (T := t * l₂) (K := t * l₂) (c := c) (q := c + t * H) hT₂
      (by linarith) (by linarith)
    have h := hb.2.1 b
    rwa [show (c + t * H + t * l₂ + c) / 2 = c + t * (H + l₂) / 2 by ring] at h
  · rw [e₁, e₂]; simpa only [one_mul] using hval
  · rw [f₁, lcg_mid (K := t * l₁) (c := c) (p := c + t * (H + l₁) / 2) (q := c + t * H) hT₁
      (by linarith) (by linarith)]
    field_simp; ring
  · rw [f₂, lcg_mid (K := t * l₂) (c := c) (p := c + t * (H + l₂) / 2) (q := c + t * H) hT₂
      (by linarith) (by linarith)]
    field_simp; ring
  · rw [re_cd₁ hT₁, show (c + t * (H + l₁) / 2 + t * l₁ - (c + t * H)) / (2 * (t * l₁)) =
      (3 * l₁ - H) / (4 * l₁) by field_simp; ring]
    exact clamp01_of_mem (div_nonneg (by linarith) (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))
  · rw [re_cd₁ hT₂, show (c + t * (H + l₂) / 2 + t * l₂ - (c + t * H)) / (2 * (t * l₂)) =
      (3 * l₂ - H) / (4 * l₂) by field_simp; ring]
    exact clamp01_of_mem (div_nonneg (by linarith) (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))

/-- **Review Exercise 31 (ii), the uniform-pricing equilibrium** (Tirole, p. 469; derived).
Under a most-favored-nation clause with `0 < l₂ ≤ l₁ ≤ 4l₂`, firm 0's uniform price
`p₀ = c + tH`, `H = 2l₁l₂/(l₁ + l₂)`, and the local prices `pᵢ = c + t(H + lᵢ)/2` form a Nash
equilibrium (global best responses). Firm 0 earns `tH`, firm `i` earns `t(H + lᵢ)²/8lᵢ`, and
firm 0's share of market `i` is `(3lᵢ − H)/4lᵢ`. -/
theorem review_exercise_31_ii_eqm {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁)
    (h4 : l₁ ≤ 4 * l₂) :
    re31IsUnifNash t c l₁ l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2)
        (c + t * (re31H l₁ l₂ + l₂) / 2) ∧
      linProfit₁ (t * l₁) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) +
          linProfit₁ (t * l₂) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) =
        t * re31H l₁ l₂ ∧
      linProfit₂ (t * l₁) c (c + t * (re31H l₁ l₂ + l₁) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₁) ^ 2 / (8 * l₁) ∧
      linProfit₂ (t * l₂) c (c + t * (re31H l₁ l₂ + l₂) / 2) (c + t * re31H l₁ l₂) =
        t * (re31H l₁ l₂ + l₂) ^ 2 / (8 * l₂) ∧
      coveredDemand (linCost (t * l₁) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₁) (c + t * (re31H l₁ l₂ + l₁) / 2) 1) =
        (3 * l₁ - re31H l₁ l₂) / (4 * l₁) ∧
      coveredDemand (linCost (t * l₂) (c + t * re31H l₁ l₂) 0)
          (linCost (t * l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) 1) =
        (3 * l₂ - re31H l₁ l₂) / (4 * l₂) :=
  review_exercise_31_ii_eqm_exact ht hl₂ hl (by nlinarith)

/-- The condition `l₁ ≤ 4l₂` of `review_exercise_31_ii_eqm` cannot be dropped: for `t = 1`,
`c = 0`, `l₁ = 10`, `l₂ = 1` (`H = 20/11`) the candidate `p₀ = 20/11`, `p₁ = 65/11`,
`p₂ = 31/22` is not an equilibrium: firm 0 gains by abandoning market 2 at `p₀ = 175/22`. -/
theorem review_exercise_31_ii_eqm_fails :
    re31H 10 1 = 20 / 11 ∧ 0 + 1 * (re31H 10 1 + 10) / 2 = 65 / 11 ∧
      0 + 1 * (re31H 10 1 + 1) / 2 = 31 / 22 ∧
      ¬ re31IsUnifNash 1 0 10 1 (20 / 11) (65 / 11) (31 / 22) := by
  have hH : re31H 10 1 = 20 / 11 := by unfold re31H; norm_num
  refine ⟨hH, by rw [hH]; norm_num, by rw [hH]; norm_num, fun h => ?_⟩
  have hd := h.1 (175 / 22)
  rw [(re31_lcg (t := 1) (l := 10) one_pos (by norm_num) 0).1,
    (re31_lcg (t := 1) (l := 1) one_pos one_pos 0).1] at hd
  rw [lcg_mid (T := 1 * 10) (K := 1 * 10) (c := 0) (p := 175 / 22) (q := 65 / 11)
      (by norm_num) (by norm_num) (by norm_num),
    lcg_high (T := 1 * 1) (K := 1 * 1) (c := 0) (p := 175 / 22) (q := 31 / 22)
      (by norm_num) (by norm_num),
    lcg_mid (T := 1 * 10) (K := 1 * 10) (c := 0) (p := 20 / 11) (q := 65 / 11)
      (by norm_num) (by norm_num) (by norm_num),
    lcg_mid (T := 1 * 1) (K := 1 * 1) (c := 0) (p := 20 / 11) (q := 31 / 22)
      (by norm_num) (by norm_num) (by norm_num)] at hd
  norm_num at hd

/-- A first-order condition from global optimality: if `G δ ≤ v` for small `δ > 0` while
`G δ ≥ v + δF − κδ²`, then `F ≤ 0`. -/
theorem re31_foc {F κ r v : ℝ} {G : ℝ → ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    (hle : ∀ δ, 0 < δ → δ < r → G δ ≤ v)
    (hlow : ∀ δ, 0 < δ → δ < r → v + δ * F - κ * δ ^ 2 ≤ G δ) : F ≤ 0 := by
  by_contra hF'
  have hF : 0 < F := lt_of_not_ge hF'
  set δ := min (r / 2) (F / (2 * (κ + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδF : δ ≤ F / (2 * (κ + 1)) := min_le_right _ _
  have hκδ : κ * δ < F := by
    have h1 : κ * δ ≤ κ * (F / (2 * (κ + 1))) := mul_le_mul_of_nonneg_left hδF hκ
    have h2 : κ * (F / (2 * (κ + 1))) < F := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have := hlow δ hδ0 hδr
  have := hle δ hδ0 hδr
  nlinarith [mul_pos hδ0 (sub_pos.2 hκδ)]

/-- The local firm's best responses to firm 0's price `p₀ ≥ c` in a market with transport rate
`T`: `(p₀ + T + c)/2` when `p₀ − c < 3T`, and `p₀ − T` (it serves the whole market) when
`p₀ − c ≥ 3T`. -/
theorem re31_local_br {T c p₀ p : ℝ} (hT : 0 < T) (hc : c ≤ p₀)
    (h : ∀ b, lcgProfit T T c b p₀ ≤ lcgProfit T T c p p₀) :
    (p₀ - c < 3 * T → p = (p₀ + T + c) / 2) ∧ (3 * T ≤ p₀ - c → p = p₀ - T) := by
  have hint : p₀ - c ≤ 3 * T → p = (p₀ + T + c) / 2 := fun h3 => by
    have hb := lcg_br_interior (K := T) (c := c) (q := p₀) hT (by linarith) (by linarith)
    by_contra hne
    linarith [hb.2.2 (by linarith) p hne, h ((p₀ + T + c) / 2)]
  refine ⟨fun h3 => hint h3.le, fun h3 => ?_⟩
  rcases eq_or_lt_of_le h3 with he | hlt
  · rw [hint he.ge]; linarith
  · have hb := lcg_br_high (K := T) (c := c) (q := p₀) hT (by linarith)
    by_contra hne
    exact absurd (h (p₀ + T - 2 * T)) (not_le.2 (hb.2 p (by intro h'; apply hne; linarith)))

/-- **Review Exercise 31 (ii), uniqueness** (Tirole, p. 469; derived). Under a
most-favored-nation clause (`0 < l₂ ≤ l₁`), every Nash equilibrium of the uniform-pricing game
is `p₀ = c + tH`, `pᵢ = c + t(H + lᵢ)/2`, `H = 2l₁l₂/(l₁ + l₂)`. No bound on `l₁/l₂` is
needed: when the candidate is not an equilibrium, there is none
(`review_exercise_31_ii_exists_iff`). -/
theorem review_exercise_31_ii_unique {t c l₁ l₂ p₀ p₁ p₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂)
    (hl : l₂ ≤ l₁) (h : re31IsUnifNash t c l₁ l₂ p₀ p₁ p₂) :
    p₀ = c + t * re31H l₁ l₂ ∧ p₁ = c + t * (re31H l₁ l₂ + l₁) / 2 ∧
      p₂ = c + t * (re31H l₁ l₂ + l₂) / 2 := by
  have hl₁ : 0 < l₁ := by linarith
  have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
  have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
  have hT : t * l₂ ≤ t * l₁ := mul_le_mul_of_nonneg_left hl ht.le
  obtain ⟨e₁, f₁⟩ := re31_lcg ht hl₁ c
  obtain ⟨e₂, f₂⟩ := re31_lcg ht hl₂ c
  obtain ⟨h0, h1, h2⟩ := h
  rw [e₁, e₂] at h0
  rw [f₁] at h1
  rw [f₂] at h2
  set T₁ := t * l₁ with hT₁d
  set T₂ := t * l₂ with hT₂d
  set g : ℝ → ℝ := fun a => lcgProfit T₁ T₁ c a p₁ + lcgProfit T₂ T₂ c a p₂ with hg
  have hopt : ∀ a, g a ≤ g p₀ := h0
  -- step 1: firm 0 does not price below cost
  have hc : c ≤ p₀ := by
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have hn0 : 0 ≤ g p₀ := by have := hopt c; simp only [hg, lcg_at_cost] at this; linarith
    have hn1 := re_lcg_nonpos (T := T₁) (K := T₁) (q := p₁) hlt.le
    have hn2 := re_lcg_nonpos (T := T₂) (K := T₂) (q := p₂) hlt.le
    have hz : lcgProfit T₁ T₁ c p₀ p₁ = 0 := by simp only [hg] at hn0; linarith
    have hD : p₁ + T₁ - p₀ ≤ 0 := by
      by_contra hpos'
      have hpos := lt_of_not_ge hpos'
      have : lcgProfit T₁ T₁ c p₀ p₁ < 0 := mul_neg_of_neg_of_pos (by linarith)
        (clamp01_pos (div_pos hpos (by positivity)))
      linarith
    have hloc : 0 ≤ lcgProfit T₁ T₁ c p₁ p₀ := by have := h1 c; rwa [lcg_at_cost] at this
    rw [lcg_low hT₁ (by linarith)] at hloc
    linarith
  -- step 2: the local firms' responses
  obtain ⟨b1i, b1h⟩ := re31_local_br hT₁ hc h1
  obtain ⟨b2i, b2h⟩ := re31_local_br hT₂ hc h2
  rcases lt_or_ge (p₀ - c) (3 * T₂) with hA | hB
  · -- both markets interior: the first-order condition
    have hp₁ := b1i (by linarith)
    have hp₂ := b2i hA
    set F := (p₁ + T₁ + c - 2 * p₀) / (2 * T₁) + (p₂ + T₂ + c - 2 * p₀) / (2 * T₂) with hF
    set κ := 1 / (2 * T₁) + 1 / (2 * T₂) with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hval : ∀ a, (p₀ - T₂ + c) / 2 ≤ a → a ≤ (p₀ + 3 * T₂ + c) / 2 →
        g a = (a - c) * ((p₁ + T₁ - a) / (2 * T₁)) + (a - c) * ((p₂ + T₂ - a) / (2 * T₂)) := by
      intro a ha1 ha2
      simp only [hg]
      rw [lcg_mid hT₁ (by rw [hp₁]; linarith) (by rw [hp₁]; linarith),
        lcg_mid hT₂ (by rw [hp₂]; linarith) (by rw [hp₂]; linarith)]
    have hg0 := hval p₀ (by linarith) (by linarith)
    have hR : F ≤ 0 := by
      refine re31_foc (G := fun δ => g (p₀ + δ)) (κ := κ) (v := g p₀)
        (r := (3 * T₂ + c - p₀) / 2) (by linarith) hκ0 (fun δ _ _ => hopt _) ?_
      intro δ hδ0 hδr
      rw [hval (p₀ + δ) (by linarith) (by linarith), hg0, hF, hκ]
      field_simp; ring_nf; rfl
    have hL : -F ≤ 0 := by
      refine re31_foc (G := fun δ => g (p₀ - δ)) (κ := κ) (v := g p₀)
        (r := T₂ / 2) (by linarith) hκ0 (fun δ _ _ => hopt _) ?_
      intro δ hδ0 hδr
      rw [hval (p₀ - δ) (by linarith) (by linarith), hg0, hF, hκ]
      field_simp; ring_nf; rfl
    have hF0 : F = 0 := by linarith
    rw [hF, hp₁, hp₂] at hF0
    have hp₀ : p₀ = c + t * re31H l₁ l₂ := by
      unfold re31H
      have hs : l₁ + l₂ ≠ 0 := by linarith
      field_simp at hF0 ⊢
      rw [hT₁d, hT₂d] at hF0
      nlinarith [hF0]
    refine ⟨hp₀, ?_, ?_⟩
    · rw [hp₁, hp₀, hT₁d]; ring
    · rw [hp₂, hp₀, hT₂d]; ring
  · -- firm 2 serves its whole market: lowering `p₀` slightly pays
    exfalso
    have hp₂ := b2h hB
    rcases lt_or_ge (p₀ - c) (3 * T₁) with hB1 | hB2
    · have hp₁ := b1i hB1
      set F₁ := (p₁ + T₁ + c - 2 * p₀) / (2 * T₁) with hF₁
      have hval1 : ∀ a, (p₀ - T₁ + c) / 2 ≤ a → a ≤ (p₀ + 3 * T₁ + c) / 2 →
          lcgProfit T₁ T₁ c a p₁ = (a - c) * ((p₁ + T₁ - a) / (2 * T₁)) := fun a ha1 ha2 =>
        lcg_mid hT₁ (by rw [hp₁]; linarith) (by rw [hp₁]; linarith)
      have hz2 : lcgProfit T₂ T₂ c p₀ p₂ = 0 := lcg_high hT₂ (by rw [hp₂]; linarith)
      have hR : F₁ ≤ 0 := by
        refine re31_foc (G := fun δ => g (p₀ + δ)) (κ := 1 / (2 * T₁)) (v := g p₀)
          (r := (3 * T₁ + c - p₀) / 2) (by linarith) (by positivity) (fun δ _ _ => hopt _) ?_
        intro δ hδ0 hδr
        simp only [hg]
        rw [hval1 (p₀ + δ) (by linarith) (by linarith), hval1 p₀ (by linarith) (by linarith),
          hz2, lcg_high hT₂ (by rw [hp₂]; linarith), hF₁]
        field_simp; ring_nf; rfl
      have hL : -F₁ + (p₀ - c) / (2 * T₂) ≤ 0 := by
        refine re31_foc (G := fun δ => g (p₀ - δ)) (κ := 1 / (2 * T₁) + 1 / (2 * T₂))
          (v := g p₀) (r := T₂) (by linarith) (by positivity) (fun δ _ _ => hopt _) ?_
        intro δ hδ0 hδr
        simp only [hg]
        rw [hval1 (p₀ - δ) (by linarith) (by linarith), hval1 p₀ (by linarith) (by linarith),
          hz2, lcg_mid hT₂ (by rw [hp₂]; linarith) (by rw [hp₂]; linarith), hF₁, hp₂]
        field_simp; ring_nf; rfl
      have : 0 < (p₀ - c) / (2 * T₂) := div_pos (by linarith) (by positivity)
      linarith
    · have hp₁ := b1h hB2
      have hz1 : lcgProfit T₁ T₁ c p₀ p₁ = 0 := lcg_high hT₁ (by rw [hp₁]; linarith)
      have hz2 : lcgProfit T₂ T₂ c p₀ p₂ = 0 := lcg_high hT₂ (by rw [hp₂]; linarith)
      have hL : (p₀ - c) / (2 * T₂) ≤ 0 := by
        refine re31_foc (G := fun δ => g (p₀ - δ)) (κ := 1 / (2 * T₂))
          (v := g p₀) (r := T₂) (by linarith) (by positivity) (fun δ _ _ => hopt _) ?_
        intro δ hδ0 hδr
        simp only [hg]
        rw [hz1, hz2, lcg_mid hT₂ (by rw [hp₂]; linarith) (by rw [hp₂]; linarith), hp₂]
        have h1' : 0 ≤ lcgProfit T₁ T₁ c (p₀ - δ) p₁ := by
          unfold lcgProfit
          exact mul_nonneg (by linarith) (clamp01_nonneg _)
        have e : (p₀ - δ - c) * ((p₀ - T₂ + T₂ - (p₀ - δ)) / (2 * T₂)) =
            0 + δ * ((p₀ - c) / (2 * T₂)) - 1 / (2 * T₂) * δ ^ 2 := by
          field_simp; ring
        linarith
      have : 0 < (p₀ - c) / (2 * T₂) := div_pos (by linarith) (by positivity)
      linarith

/-- **Review Exercise 31 (ii), existence** (Tirole, p. 469; derived). With `0 < l₂ ≤ l₁`, the
uniform-pricing game has a Nash equilibrium iff `9l₁² ≤ 34l₁l₂ + 39l₂²`
(`l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`); it is then the unique one (`review_exercise_31_ii_unique`,
`review_exercise_31_ii_eqm_exact`). Beyond the bound firm 0 gains by abandoning market 2 at the
price `c + t(H + 3l₁)/4`, so no uniform-pricing equilibrium exists. -/
theorem review_exercise_31_ii_exists_iff {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂)
    (hl : l₂ ≤ l₁) :
    (∃ p₀ p₁ p₂, re31IsUnifNash t c l₁ l₂ p₀ p₁ p₂) ↔
      9 * l₁ ^ 2 ≤ 34 * l₁ * l₂ + 39 * l₂ ^ 2 := by
  constructor
  · rintro ⟨p₀, p₁, p₂, h⟩
    obtain ⟨e0, e1, e2⟩ := review_exercise_31_ii_unique ht hl₂ hl h
    subst e0 e1 e2
    by_contra h9
    have hk : 32 * re31H l₁ l₂ * l₁ < (re31H l₁ l₂ + 3 * l₁) ^ 2 :=
      not_le.1 (mt (re31_key hl₂ hl).2 h9)
    have hl₁ : 0 < l₁ := by linarith
    have hT₁ : 0 < t * l₁ := mul_pos ht hl₁
    have hT₂ : 0 < t * l₂ := mul_pos ht hl₂
    obtain ⟨hmul, hH2, hH1, -, -⟩ := re31_H_facts hl₂ hl
    have hH22 : re31H l₁ l₂ ≤ 2 * l₂ := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < l₁ + l₂); rw [hmul]; nlinarith
    have h8 : 8 * l₂ ≤ 3 * l₁ := by nlinarith
    have tH1 : t * re31H l₁ l₂ ≤ t * l₁ := mul_le_mul_of_nonneg_left hH1 ht.le
    have tH2 : t * re31H l₁ l₂ ≤ t * (2 * l₂) := mul_le_mul_of_nonneg_left hH22 ht.le
    have tH0 : 0 ≤ t * re31H l₁ l₂ := mul_nonneg ht.le (by linarith)
    have t8 : t * (8 * l₂) ≤ t * (3 * l₁) := mul_le_mul_of_nonneg_left h8 ht.le
    obtain ⟨e₁, -⟩ := re31_lcg ht hl₁ c
    obtain ⟨e₂, -⟩ := re31_lcg ht hl₂ c
    have hd := h.1 (c + t * (re31H l₁ l₂ + 3 * l₁) / 4)
    rw [e₁, e₂] at hd
    rw [lcg_mid (T := t * l₁) (K := t * l₁) (c := c) (p := c + t * (re31H l₁ l₂ + 3 * l₁) / 4)
        (q := c + t * (re31H l₁ l₂ + l₁) / 2) hT₁ (by linarith) (by linarith),
      lcg_high (T := t * l₂) (K := t * l₂) (c := c) (p := c + t * (re31H l₁ l₂ + 3 * l₁) / 4)
        (q := c + t * (re31H l₁ l₂ + l₂) / 2) hT₂ (by linarith),
      lcg_mid (T := t * l₁) (K := t * l₁) (c := c) (p := c + t * re31H l₁ l₂)
        (q := c + t * (re31H l₁ l₂ + l₁) / 2) hT₁ (by linarith) (by linarith),
      lcg_mid (T := t * l₂) (K := t * l₂) (c := c) (p := c + t * re31H l₁ l₂)
        (q := c + t * (re31H l₁ l₂ + l₂) / 2) hT₂ (by linarith) (by linarith)] at hd
    have v1 : (c + t * (re31H l₁ l₂ + 3 * l₁) / 4 - c) *
        ((c + t * (re31H l₁ l₂ + l₁) / 2 + t * l₁ - (c + t * (re31H l₁ l₂ + 3 * l₁) / 4)) /
          (2 * (t * l₁))) = t * (re31H l₁ l₂ + 3 * l₁) ^ 2 / (32 * l₁) := by
      field_simp; ring
    have v0 : (c + t * re31H l₁ l₂ - c) * ((c + t * (re31H l₁ l₂ + l₁) / 2 + t * l₁ -
          (c + t * re31H l₁ l₂)) / (2 * (t * l₁))) +
        (c + t * re31H l₁ l₂ - c) * ((c + t * (re31H l₁ l₂ + l₂) / 2 + t * l₂ -
          (c + t * re31H l₁ l₂)) / (2 * (t * l₂))) = t * re31H l₁ l₂ := by
      have hs : l₁ + l₂ ≠ 0 := by linarith
      unfold re31H; field_simp; ring
    rw [v1, v0, add_zero] at hd
    rw [div_le_iff₀ (by positivity)] at hd
    nlinarith [mul_lt_mul_of_pos_left hk ht]
  · intro h9
    exact ⟨_, _, _, (review_exercise_31_ii_eqm_exact (c := c) ht hl₂ hl h9).1⟩

/-- **Review Exercise 31 (ii a)** (Tirole, p. 469). If `l₁ = l₂ = l`, nothing changes: `H = l`,
the uniform-pricing equilibrium has `p₀ = p₁ = p₂ = c + tl`, the discriminatory prices, and
firm 0 earns `tl = tl/2 + tl/2`, as under discrimination. -/
theorem review_exercise_31_ii_a {t c l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    re31H l l = l ∧ re31IsUnifNash t c l l (c + t * l) (c + t * l) (c + t * l) ∧
      re31IsDiscNash t c l l (c + t * l) (c + t * l) (c + t * l) (c + t * l) ∧
      t * re31H l l = t * l / 2 + t * l / 2 := by
  have hH : re31H l l = l := by unfold re31H; field_simp; ring
  have h := (review_exercise_31_ii_eqm (c := c) ht hl le_rfl (by linarith)).1
  rw [hH, show c + t * (l + l) / 2 = c + t * l by ring] at h
  exact ⟨hH, h, ((review_exercise_31_i (c := c) ht hl le_rfl).1 _ _ _ _).2
    ⟨rfl, rfl, rfl, rfl⟩, by rw [hH]; ring⟩

/-- **Review Exercise 31 (ii b)** (Tirole, p. 469). With `l₁ > l₂` (and `l₁ ≤ 4l₂` for the
equilibrium), uniform pricing lowers both prices in market 1 below `c + tl₁` and raises both in
market 2 above `c + tl₂`. -/
theorem review_exercise_31_ii_b {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ < l₁)
    (h4 : l₁ ≤ 4 * l₂) :
    re31IsUnifNash t c l₁ l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2)
        (c + t * (re31H l₁ l₂ + l₂) / 2) ∧
      c + t * re31H l₁ l₂ < c + t * l₁ ∧ c + t * (re31H l₁ l₂ + l₁) / 2 < c + t * l₁ ∧
      c + t * l₂ < c + t * re31H l₁ l₂ ∧ c + t * l₂ < c + t * (re31H l₁ l₂ + l₂) / 2 := by
  obtain ⟨-, -, -, -, h⟩ := re31_H_facts hl₂ hl.le
  obtain ⟨a, b, -⟩ := h hl
  refine ⟨(review_exercise_31_ii_eqm ht hl₂ hl.le h4).1, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Review Exercise 31 (ii c)** (Tirole, p. 469). Firm 0 loses from the price-protection
policy: its uniform-pricing equilibrium profit `tH` is below its discriminatory profit
`tl₁/2 + tl₂/2` when `l₁ > l₂` (harmonic below arithmetic mean). -/
theorem review_exercise_31_ii_c {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ < l₁)
    (h4 : l₁ ≤ 4 * l₂) :
    linProfit₁ (t * l₁) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) +
        linProfit₁ (t * l₂) c (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) <
      linProfit₁ (t * l₁) c (c + t * l₁) (c + t * l₁) +
        linProfit₁ (t * l₂) c (c + t * l₂) (c + t * l₂) := by
  rw [(review_exercise_31_ii_eqm (c := c) ht hl₂ hl.le h4).2.1,
    (review_exercise_31_i (c := c) ht hl₂ hl.le).2.1,
    (review_exercise_31_i (c := c) ht hl₂ hl.le).2.2.2.1]
  obtain ⟨-, -, -, -, h⟩ := re31_H_facts hl₂ hl.le
  nlinarith [(h hl).2.2]

/-- **Review Exercise 31 (ii d)** (Tirole, p. 469; the hint). With `l₁ + l₂ = S` fixed and
`d = l₁ − l₂`, `H = (S² − d²)/2S`: the uniform price `c + tH` falls as the asymmetry `d`
grows. (The intuition — firm 0 prices for the more competitive market — is verbal.) -/
theorem review_exercise_31_ii_d {S d d' : ℝ} (hS : 0 < S) (hd : 0 ≤ d) (hdd : d < d') :
    re31H ((S + d) / 2) ((S - d) / 2) = (S ^ 2 - d ^ 2) / (2 * S) ∧
      re31H ((S + d') / 2) ((S - d') / 2) < re31H ((S + d) / 2) ((S - d) / 2) := by
  have hH : ∀ e, re31H ((S + e) / 2) ((S - e) / 2) = (S ^ 2 - e ^ 2) / (2 * S) := fun e => by
    unfold re31H
    rw [show (S + e) / 2 + (S - e) / 2 = S by ring]
    field_simp; ring
  refine ⟨hH d, ?_⟩
  rw [hH, hH, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- Total transport cost in a market of length `l` (unit mass of consumers, density `1/l`) when
the consumers on `[0, y]` buy from firm 0 at `0` and those on `[y, l]` from the local firm at
`l`. -/
noncomputable def re31TransportCost (t l y : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..y, t / l * s) + ∫ s in y..l, t / l * (l - s)

theorem re31_transport_eq (t l y : ℝ) :
    re31TransportCost t l y = t / l * (y ^ 2 / 2 + (l - y) ^ 2 / 2) := by
  unfold re31TransportCost
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- **Review Exercise 31 (ii e)** (Tirole, p. 469). Welfare is minus total transport costs
(every consumer buys one unit at cost `c`; prices are transfers). (a) In each market the split
at the midpoint `l/2` — the discriminatory equilibrium's indifferent consumer — uniquely
minimises transport costs; (b) at the uniform-pricing equilibrium of `review_exercise_31_ii_eqm`
the indifferent consumers are at `(3lᵢ − H)/4`, and when `l₁ > l₂` total transport costs are
strictly higher, so a planner who prevents discrimination lowers welfare. -/
theorem review_exercise_31_ii_e {t c l₁ l₂ : ℝ} (ht : 0 < t) (hl₂ : 0 < l₂) (hl : l₂ < l₁) :
    (∀ l y, 0 < l → y ≠ l / 2 → re31TransportCost t l (l / 2) < re31TransportCost t l y) ∧
      re31Cutoff t l₁ (c + t * l₁) (c + t * l₁) = l₁ / 2 ∧
      re31Cutoff t l₂ (c + t * l₂) (c + t * l₂) = l₂ / 2 ∧
      re31Cutoff t l₁ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₁) / 2) =
        (3 * l₁ - re31H l₁ l₂) / 4 ∧
      re31Cutoff t l₂ (c + t * re31H l₁ l₂) (c + t * (re31H l₁ l₂ + l₂) / 2) =
        (3 * l₂ - re31H l₁ l₂) / 4 ∧
      re31TransportCost t l₁ (l₁ / 2) + re31TransportCost t l₂ (l₂ / 2) <
        re31TransportCost t l₁ ((3 * l₁ - re31H l₁ l₂) / 4) +
          re31TransportCost t l₂ ((3 * l₂ - re31H l₁ l₂) / 4) := by
  have hmin : ∀ l y, 0 < l →
      re31TransportCost t l y - re31TransportCost t l (l / 2) = t / l * (y - l / 2) ^ 2 :=
    fun l y _ => by rw [re31_transport_eq, re31_transport_eq]; ring
  obtain ⟨-, -, -, -, h⟩ := re31_H_facts hl₂ hl.le
  obtain ⟨-, hH1, -⟩ := h hl
  have hl₁ : 0 < l₁ := by linarith
  refine ⟨fun l y hl0 hy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hmin l y hl0
    have : 0 < t / l * (y - l / 2) ^ 2 :=
      mul_pos (div_pos ht hl0) (by have := sub_ne_zero.2 hy; positivity)
    linarith
  · unfold re31Cutoff; field_simp; ring
  · unfold re31Cutoff; field_simp; ring
  · unfold re31Cutoff; field_simp; ring
  · unfold re31Cutoff; field_simp; ring
  · have e1 := hmin l₁ ((3 * l₁ - re31H l₁ l₂) / 4) hl₁
    have e2 := hmin l₂ ((3 * l₂ - re31H l₁ l₂) / 4) hl₂
    have p1 : 0 < t / l₁ * ((3 * l₁ - re31H l₁ l₂) / 4 - l₁ / 2) ^ 2 := by
      have : (3 * l₁ - re31H l₁ l₂) / 4 - l₁ / 2 ≠ 0 := by intro h0; linarith
      positivity
    have p2 : 0 ≤ t / l₂ * ((3 * l₂ - re31H l₁ l₂) / 4 - l₂ / 2) ^ 2 :=
      mul_nonneg (div_pos ht hl₂).le (sq_nonneg _)
    linarith

end TIO.ProductDifferentiation

set_option linter.style.longLine false
#print axioms TIO.ProductDifferentiation.IsFreeEntryNumber
#print axioms TIO.ProductDifferentiation.claim_7_0_a
#print axioms TIO.ProductDifferentiation.claim_7_0_a_instance
#print axioms TIO.ProductDifferentiation.linCost
#print axioms TIO.ProductDifferentiation.quadCost
#print axioms TIO.ProductDifferentiation.coveredDemand
#print axioms TIO.ProductDifferentiation.cityDemand
#print axioms TIO.ProductDifferentiation.clamp01
#print axioms TIO.ProductDifferentiation.clamp01_of_mem
#print axioms TIO.ProductDifferentiation.clamp01_nonneg
#print axioms TIO.ProductDifferentiation.clamp01_le_one
#print axioms TIO.ProductDifferentiation.clamp01_of_nonpos
#print axioms TIO.ProductDifferentiation.clamp01_of_one_le
#print axioms TIO.ProductDifferentiation.clamp01_pos
#print axioms TIO.ProductDifferentiation.clamp01_lt_one
#print axioms TIO.ProductDifferentiation.clamp01_one_sub
#print axioms TIO.ProductDifferentiation.continuous_clamp01
#print axioms TIO.ProductDifferentiation.lc_vol_le
#print axioms TIO.ProductDifferentiation.lc_vol_ge
#print axioms TIO.ProductDifferentiation.lc_set_congr
#print axioms TIO.ProductDifferentiation.coveredDemand_le_one
#print axioms TIO.ProductDifferentiation.xq
#print axioms TIO.ProductDifferentiation.lc_quad_pref
#print axioms TIO.ProductDifferentiation.lc_quad_pref'
#print axioms TIO.ProductDifferentiation.lc_demand₁
#print axioms TIO.ProductDifferentiation.lc_demand₂
#print axioms TIO.ProductDifferentiation.lc_one_sub_xq
#print axioms TIO.ProductDifferentiation.lc_demand_sum
#print axioms TIO.ProductDifferentiation.eq_7_5
#print axioms TIO.ProductDifferentiation.eq_7_6
#print axioms TIO.ProductDifferentiation.lc_xq_zero
#print axioms TIO.ProductDifferentiation.claim_7_1_a
#print axioms TIO.ProductDifferentiation.claim_7_1_a_remark
#print axioms TIO.ProductDifferentiation.footnote_7_3
#print axioms TIO.ProductDifferentiation.claim_7_1_a_remark_not_robust
#print axioms TIO.ProductDifferentiation.lcgProfit
#print axioms TIO.ProductDifferentiation.lcg_mid
#print axioms TIO.ProductDifferentiation.lcg_low
#print axioms TIO.ProductDifferentiation.lcg_high
#print axioms TIO.ProductDifferentiation.lcg_at_cost
#print axioms TIO.ProductDifferentiation.lcg_br_interior
#print axioms TIO.ProductDifferentiation.lcg_br_high
#print axioms TIO.ProductDifferentiation.lcg_pos
#print axioms TIO.ProductDifferentiation.lcg_eqm_u_pos
#print axioms TIO.ProductDifferentiation.lcg_eqm_br
#print axioms TIO.ProductDifferentiation.lcg_nash_iff
#print axioms TIO.ProductDifferentiation.quadProfit₁
#print axioms TIO.ProductDifferentiation.quadProfit₂
#print axioms TIO.ProductDifferentiation.lc_quadProfit₁_eq
#print axioms TIO.ProductDifferentiation.lc_quadProfit₂_eq
#print axioms TIO.ProductDifferentiation.linProfit₁
#print axioms TIO.ProductDifferentiation.linProfit₂
#print axioms TIO.ProductDifferentiation.lcIntProfit
#print axioms TIO.ProductDifferentiation.lc_quadProfit₁_zero
#print axioms TIO.ProductDifferentiation.lc_quadProfit₂_zero
#print axioms TIO.ProductDifferentiation.lc_linProfit₁_eq
#print axioms TIO.ProductDifferentiation.lc_linProfit₂_eq
#print axioms TIO.ProductDifferentiation.claim_7_1_b
#print axioms TIO.ProductDifferentiation.claim_7_1_c
#print axioms TIO.ProductDifferentiation.eq_7_1
#print axioms TIO.ProductDifferentiation.eq_7_2
#print axioms TIO.ProductDifferentiation.lc_profit_eq_mwg
#print axioms TIO.ProductDifferentiation.eq_7_1_mwg
#print axioms TIO.ProductDifferentiation.claim_7_1_d
#print axioms TIO.ProductDifferentiation.claim_7_1_d_demand
#print axioms TIO.ProductDifferentiation.lc_const_demand
#print axioms TIO.ProductDifferentiation.eq_7_3
#print axioms TIO.ProductDifferentiation.eq_7_3_printed_false
#print axioms TIO.ProductDifferentiation.eq_7_3_printed_false_instance
#print axioms TIO.ProductDifferentiation.eq_7_4
#print axioms TIO.ProductDifferentiation.claim_7_1_g
#print axioms TIO.ProductDifferentiation.eq_7_7
#print axioms TIO.ProductDifferentiation.eq_7_8
#print axioms TIO.ProductDifferentiation.claim_7_1_g_demands
#print axioms TIO.ProductDifferentiation.sProfit₁
#print axioms TIO.ProductDifferentiation.sProfit₂
#print axioms TIO.ProductDifferentiation.cityDemand_nonneg
#print axioms TIO.ProductDifferentiation.cityDemand_le_covered
#print axioms TIO.ProductDifferentiation.cityDemand_eq_covered
#print axioms TIO.ProductDifferentiation.claim_7_1_g_sbar
#print axioms TIO.ProductDifferentiation.footnote_7_4
#print axioms TIO.ProductDifferentiation.claim_7_1_e
#print axioms TIO.ProductDifferentiation.claim_7_1_e_nonconcave
#print axioms TIO.ProductDifferentiation.claim_7_1_f
#print axioms TIO.ProductDifferentiation.exercise_7_1
#print axioms TIO.ProductDifferentiation.locPrice₁
#print axioms TIO.ProductDifferentiation.locPrice₂
#print axioms TIO.ProductDifferentiation.locProfit₁
#print axioms TIO.ProductDifferentiation.locProfit₂
#print axioms TIO.ProductDifferentiation.redProfit₁
#print axioms TIO.ProductDifferentiation.locR
#print axioms TIO.ProductDifferentiation.loc_xq_eqm
#print axioms TIO.ProductDifferentiation.loc_redProfit₁_eq
#print axioms TIO.ProductDifferentiation.loc_locProfit₁_eq
#print axioms TIO.ProductDifferentiation.loc_locProfit₂_eq
#print axioms TIO.ProductDifferentiation.eq_7_9
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_xq_a
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_xq_p₂
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_xq_p₁
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_price₁
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_price₂
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_locR
#print axioms TIO.ProductDifferentiation.loc_hasDerivAt_redProfit₁
#print axioms TIO.ProductDifferentiation.eq_7_10
#print axioms TIO.ProductDifferentiation.eq_7_11
#print axioms TIO.ProductDifferentiation.claim_7_1_h_envelope
#print axioms TIO.ProductDifferentiation.claim_7_1_h_deriv
#print axioms TIO.ProductDifferentiation.loc_locR_pos
#print axioms TIO.ProductDifferentiation.loc_locR_anti
#print axioms TIO.ProductDifferentiation.loc_locR_le
#print axioms TIO.ProductDifferentiation.loc_profit₁_R
#print axioms TIO.ProductDifferentiation.loc_profit₂_R
#print axioms TIO.ProductDifferentiation.IsLocationEqm
#print axioms TIO.ProductDifferentiation.claim_7_1_h
#print axioms TIO.ProductDifferentiation.fullLocPayoff
#print axioms TIO.ProductDifferentiation.loc_full_lt
#print axioms TIO.ProductDifferentiation.loc_full_gt
#print axioms TIO.ProductDifferentiation.loc_fullPayoff_self
#print axioms TIO.ProductDifferentiation.loc_full_le_one
#print axioms TIO.ProductDifferentiation.loc_full_le_zero
#print axioms TIO.ProductDifferentiation.claim_7_1_h_full
#print axioms TIO.ProductDifferentiation.claim_7_1_i
#print axioms TIO.ProductDifferentiation.transportCost
#print axioms TIO.ProductDifferentiation.loc_integral_sq
#print axioms TIO.ProductDifferentiation.loc_transportCost_symm
#print axioms TIO.ProductDifferentiation.loc_transportCost_ordered
#print axioms TIO.ProductDifferentiation.loc_cost_bound
#print axioms TIO.ProductDifferentiation.claim_7_1_j
#print axioms TIO.ProductDifferentiation.linTransportCost
#print axioms TIO.ProductDifferentiation.loc_integral_abs
#print axioms TIO.ProductDifferentiation.loc_linTransportCost_symm
#print axioms TIO.ProductDifferentiation.loc_linTransportCost_ordered
#print axioms TIO.ProductDifferentiation.claim_7_1_j_linear
#print axioms TIO.ProductDifferentiation.ex72Price
#print axioms TIO.ProductDifferentiation.ex72Profit
#print axioms TIO.ProductDifferentiation.ex72Reaction
#print axioms TIO.ProductDifferentiation.ci_lcg_br_char
#print axioms TIO.ProductDifferentiation.ci_linProfit_lcg
#print axioms TIO.ProductDifferentiation.exercise_7_2_i_reaction
#print axioms TIO.ProductDifferentiation.exercise_7_2_i
#print axioms TIO.ProductDifferentiation.exercise_7_2_ii
#print axioms TIO.ProductDifferentiation.exercise_7_2_iii
#print axioms TIO.ProductDifferentiation.arcDist
#print axioms TIO.ProductDifferentiation.salopDemand
#print axioms TIO.ProductDifferentiation.salopProfit
#print axioms TIO.ProductDifferentiation.linT
#print axioms TIO.ProductDifferentiation.quadT
#print axioms TIO.ProductDifferentiation.arcDist_zero
#print axioms TIO.ProductDifferentiation.arcDist_nonneg
#print axioms TIO.ProductDifferentiation.salopDemand_nonneg
#print axioms TIO.ProductDifferentiation.linT_mono
#print axioms TIO.ProductDifferentiation.quadT_mono
#print axioms TIO.ProductDifferentiation.salop_inv_le_half
#print axioms TIO.ProductDifferentiation.salop_k_bounds
#print axioms TIO.ProductDifferentiation.salop_demand_le
#print axioms TIO.ProductDifferentiation.salop_demand_ge
#print axioms TIO.ProductDifferentiation.salop_demand_eq
#print axioms TIO.ProductDifferentiation.figure_7_1
#print axioms TIO.ProductDifferentiation.figure_7_2
#print axioms TIO.ProductDifferentiation.salop_lin_hup
#print axioms TIO.ProductDifferentiation.claim_7_1_k_demand
#print axioms TIO.ProductDifferentiation.salop_lin_demand_self
#print axioms TIO.ProductDifferentiation.claim_7_1_k
#print axioms TIO.ProductDifferentiation.claim_7_1_k_unique
#print axioms TIO.ProductDifferentiation.salopNc
#print axioms TIO.ProductDifferentiation.salopPc
#print axioms TIO.ProductDifferentiation.salopNc_pos
#print axioms TIO.ProductDifferentiation.salopNc_sq
#print axioms TIO.ProductDifferentiation.salop_t_div_nc
#print axioms TIO.ProductDifferentiation.claim_7_1_l
#print axioms TIO.ProductDifferentiation.claim_7_1_m
#print axioms TIO.ProductDifferentiation.salop_transport_integral
#print axioms TIO.ProductDifferentiation.salopW
#print axioms TIO.ProductDifferentiation.claim_7_1_n
#print axioms TIO.ProductDifferentiation.claim_7_1_p
#print axioms TIO.ProductDifferentiation.claim_7_1_p_uncovered
#print axioms TIO.ProductDifferentiation.salop_quad_hup
#print axioms TIO.ProductDifferentiation.exercise_7_3
#print axioms TIO.ProductDifferentiation.salop_cbrt_cube
#print axioms TIO.ProductDifferentiation.salop_cube_cbrt
#print axioms TIO.ProductDifferentiation.exercise_7_3_free_entry
#print axioms TIO.ProductDifferentiation.salop_quad_integral
#print axioms TIO.ProductDifferentiation.salopWq
#print axioms TIO.ProductDifferentiation.exercise_7_3_planner
#print axioms TIO.ProductDifferentiation.alphaMarkup
#print axioms TIO.ProductDifferentiation.alphaW
#print axioms TIO.ProductDifferentiation.alphaNc
#print axioms TIO.ProductDifferentiation.alphaNstar
#print axioms TIO.ProductDifferentiation.alpha_markup_one
#print axioms TIO.ProductDifferentiation.alpha_markup_two
#print axioms TIO.ProductDifferentiation.salop_amgm
#print axioms TIO.ProductDifferentiation.alpha_gross
#print axioms TIO.ProductDifferentiation.footnote_7_7
#print axioms TIO.ProductDifferentiation.powT
#print axioms TIO.ProductDifferentiation.powT_mono
#print axioms TIO.ProductDifferentiation.alpha_poly_up_one
#print axioms TIO.ProductDifferentiation.alpha_poly_up_two
#print axioms TIO.ProductDifferentiation.alpha_poly_up_three
#print axioms TIO.ProductDifferentiation.alpha_poly_up_four
#print axioms TIO.ProductDifferentiation.alpha_poly_lo_one
#print axioms TIO.ProductDifferentiation.alpha_poly_lo_two
#print axioms TIO.ProductDifferentiation.alpha_poly_lo_three
#print axioms TIO.ProductDifferentiation.alpha_poly_lo_four
#print axioms TIO.ProductDifferentiation.alpha_key_of
#print axioms TIO.ProductDifferentiation.alpha_key
#print axioms TIO.ProductDifferentiation.alpha_markup_half
#print axioms TIO.ProductDifferentiation.footnote_7_7_eqm
#print axioms TIO.ProductDifferentiation.footnote_7_7_fails
#print axioms TIO.ProductDifferentiation.kinkPrice
#print axioms TIO.ProductDifferentiation.exercise_7_4_a
#print axioms TIO.ProductDifferentiation.exercise_7_4_b
#print axioms TIO.ProductDifferentiation.kink_br_ineq
#print axioms TIO.ProductDifferentiation.exercise_7_4_c
#print axioms TIO.ProductDifferentiation.exercise_7_4
#print axioms TIO.ProductDifferentiation.exercise_7_4_instance
#print axioms TIO.ProductDifferentiation.kinkNc
#print axioms TIO.ProductDifferentiation.kinkPc
#print axioms TIO.ProductDifferentiation.exercise_7_4_d
#print axioms TIO.ProductDifferentiation.exercise_7_4_e
#print axioms TIO.ProductDifferentiation.nearShare
#print axioms TIO.ProductDifferentiation.ms_abs_le_left
#print axioms TIO.ProductDifferentiation.ms_abs_le_right
#print axioms TIO.ProductDifferentiation.ms_vol_Icc
#print axioms TIO.ProductDifferentiation.ms_card_alone
#print axioms TIO.ProductDifferentiation.ms_card_all
#print axioms TIO.ProductDifferentiation.ms_share_left
#print axioms TIO.ProductDifferentiation.ms_share_right
#print axioms TIO.ProductDifferentiation.ms_share_mid
#print axioms TIO.ProductDifferentiation.ms_share_all
#print axioms TIO.ProductDifferentiation.hotShare
#print axioms TIO.ProductDifferentiation.ms_hot_lt
#print axioms TIO.ProductDifferentiation.ms_hot_gt
#print axioms TIO.ProductDifferentiation.ms_hot_eq
#print axioms TIO.ProductDifferentiation.claim_7_1_r_demand
#print axioms TIO.ProductDifferentiation.claim_7_1_r_move
#print axioms TIO.ProductDifferentiation.claim_7_1_r_centre
#print axioms TIO.ProductDifferentiation.claim_7_1_r
#print axioms TIO.ProductDifferentiation.claim_7_1_r_social
#print axioms TIO.ProductDifferentiation.ms_dev_left
#print axioms TIO.ProductDifferentiation.ms_dev_right
#print axioms TIO.ProductDifferentiation.ms_dev_all
#print axioms TIO.ProductDifferentiation.ms_exists_ne_fin3
#print axioms TIO.ProductDifferentiation.footnote_7_18
#print axioms TIO.ProductDifferentiation.ms_card_two_third
#print axioms TIO.ProductDifferentiation.footnote_7_18_third
#print axioms TIO.ProductDifferentiation.lcg_eqm_u_pos_wide
#print axioms TIO.ProductDifferentiation.lcg_eqm_br_wide
#print axioms TIO.ProductDifferentiation.lcg_nash_iff_wide
#print axioms TIO.ProductDifferentiation.footnote_7_12_a_price
#print axioms TIO.ProductDifferentiation.ext_lt
#print axioms TIO.ProductDifferentiation.ext_gt
#print axioms TIO.ProductDifferentiation.ext_cubic
#print axioms TIO.ProductDifferentiation.ext_value
#print axioms TIO.ProductDifferentiation.ext_dev_vs_right
#print axioms TIO.ProductDifferentiation.ext_dev_vs_left
#print axioms TIO.ProductDifferentiation.ext_ordered
#print axioms TIO.ProductDifferentiation.footnote_7_12_a
#print axioms TIO.ProductDifferentiation.footnote_7_12_a_not_extremes
#print axioms TIO.ProductDifferentiation.ChamberlinI
#print axioms TIO.ProductDifferentiation.ChamberlinII
#print axioms TIO.ProductDifferentiation.ChamberlinIII
#print axioms TIO.ProductDifferentiation.IsChamberlin
#print axioms TIO.ProductDifferentiation.chamberlin_instance
#print axioms TIO.ProductDifferentiation.salopDemandVec
#print axioms TIO.ProductDifferentiation.mc_salopDemandVec_zero
#print axioms TIO.ProductDifferentiation.claim_7_2_a
#print axioms TIO.ProductDifferentiation.PerfectSymmetry
#print axioms TIO.ProductDifferentiation.footnote_7_19_weaker
#print axioms TIO.ProductDifferentiation.logitDemand
#print axioms TIO.ProductDifferentiation.footnote_7_19
#print axioms TIO.ProductDifferentiation.footnote_7_19_logit_not_iii
#print axioms TIO.ProductDifferentiation.claim_7_2_b_no_mes
#print axioms TIO.ProductDifferentiation.claim_7_2_b
#print axioms TIO.ProductDifferentiation.claim_7_2_b_converse
#print axioms TIO.ProductDifferentiation.claim_7_2_b_instance
#print axioms TIO.ProductDifferentiation.figure_7_3
#print axioms TIO.ProductDifferentiation.figure_7_3_instance
#print axioms TIO.ProductDifferentiation.figure_7_4
#print axioms TIO.ProductDifferentiation.buttersNoAdProb
#print axioms TIO.ProductDifferentiation.buttersAdCost
#print axioms TIO.ProductDifferentiation.buttersCostPerConsumer
#print axioms TIO.ProductDifferentiation.claim_7_3_a_prob
#print axioms TIO.ProductDifferentiation.claim_7_3_a_bound
#print axioms TIO.ProductDifferentiation.claim_7_3_a_tendsto
#print axioms TIO.ProductDifferentiation.claim_7_3_a
#print axioms TIO.ProductDifferentiation.claim_7_3_a_exact
#print axioms TIO.ProductDifferentiation.claim_7_3_a_printed_approx
#print axioms TIO.ProductDifferentiation.buttersAccept
#print axioms TIO.ProductDifferentiation.buttersPhiC
#print axioms TIO.ProductDifferentiation.butters_no_ad_below
#print axioms TIO.ProductDifferentiation.eq_7_12
#print axioms TIO.ProductDifferentiation.claim_7_3_c
#print axioms TIO.ProductDifferentiation.claim_7_3_c_recover
#print axioms TIO.ProductDifferentiation.claim_7_3_d
#print axioms TIO.ProductDifferentiation.buttersWelfare
#print axioms TIO.ProductDifferentiation.claim_7_3_e_foc
#print axioms TIO.ProductDifferentiation.claim_7_3_e
#print axioms TIO.ProductDifferentiation.claim_7_3_e_incentive
#print axioms TIO.ProductDifferentiation.footnote_7_25
#print axioms TIO.ProductDifferentiation.gsTurf
#print axioms TIO.ProductDifferentiation.gsCommon
#print axioms TIO.ProductDifferentiation.gsDemand
#print axioms TIO.ProductDifferentiation.gsProfit
#print axioms TIO.ProductDifferentiation.gs_turf₁
#print axioms TIO.ProductDifferentiation.gs_turf₂
#print axioms TIO.ProductDifferentiation.gs_common₁
#print axioms TIO.ProductDifferentiation.gs_common₂
#print axioms TIO.ProductDifferentiation.gs_demand_eq
#print axioms TIO.ProductDifferentiation.gs_technology
#print axioms TIO.ProductDifferentiation.claim_7_3_g
#print axioms TIO.ProductDifferentiation.gs_half
#print axioms TIO.ProductDifferentiation.gsDemandInt
#print axioms TIO.ProductDifferentiation.claim_7_3_h
#print axioms TIO.ProductDifferentiation.gsProfitInt
#print axioms TIO.ProductDifferentiation.claim_7_3_i
#print axioms TIO.ProductDifferentiation.eq_7_13
#print axioms TIO.ProductDifferentiation.eq_7_14
#print axioms TIO.ProductDifferentiation.gsPhiC
#print axioms TIO.ProductDifferentiation.gsPriceC
#print axioms TIO.ProductDifferentiation.gsProfitC
#print axioms TIO.ProductDifferentiation.gs_sqrt_sq
#print axioms TIO.ProductDifferentiation.gs_sqrt_mul
#print axioms TIO.ProductDifferentiation.eq_7_15
#print axioms TIO.ProductDifferentiation.eq_7_16
#print axioms TIO.ProductDifferentiation.claim_7_3_j
#print axioms TIO.ProductDifferentiation.eq_7_17
#print axioms TIO.ProductDifferentiation.gs_turf_bound
#print axioms TIO.ProductDifferentiation.gs_clamp_min_le
#print axioms TIO.ProductDifferentiation.gs_bestResp
#print axioms TIO.ProductDifferentiation.gs_phiC_mem
#print axioms TIO.ProductDifferentiation.claim_7_3_j_nash
#print axioms TIO.ProductDifferentiation.gs_sqrt_four
#print axioms TIO.ProductDifferentiation.gs_instance_values
#print axioms TIO.ProductDifferentiation.claim_7_3_j_instance
#print axioms TIO.ProductDifferentiation.footnote_7_27
#print axioms TIO.ProductDifferentiation.footnote_7_27_large_sbar
#print axioms TIO.ProductDifferentiation.gs_u_le
#print axioms TIO.ProductDifferentiation.claim_7_3_k_price
#print axioms TIO.ProductDifferentiation.claim_7_3_k_not_as_rapidly
#print axioms TIO.ProductDifferentiation.claim_7_3_k_absolute_false
#print axioms TIO.ProductDifferentiation.claim_7_3_k_adv
#print axioms TIO.ProductDifferentiation.gs_profitC_eq
#print axioms TIO.ProductDifferentiation.claim_7_3_k_profit
#print axioms TIO.ProductDifferentiation.claim_7_3_k_direct
#print axioms TIO.ProductDifferentiation.footnote_7_28
#print axioms TIO.ProductDifferentiation.claim_7_3_m
#print axioms TIO.ProductDifferentiation.gsWelfare
#print axioms TIO.ProductDifferentiation.gsPhiStar
#print axioms TIO.ProductDifferentiation.footnote_7_29_avg
#print axioms TIO.ProductDifferentiation.footnote_7_29
#print axioms TIO.ProductDifferentiation.claim_7_3_l
#print axioms TIO.ProductDifferentiation.claim_7_3_l_instances
#print axioms TIO.ProductDifferentiation.claim_7_3_l_stealing
#print axioms TIO.ProductDifferentiation.vdMeasure
#print axioms TIO.ProductDifferentiation.vdD₁
#print axioms TIO.ProductDifferentiation.vdD₂
#print axioms TIO.ProductDifferentiation.vdProfit₁
#print axioms TIO.ProductDifferentiation.vdProfit₂
#print axioms TIO.ProductDifferentiation.VdAssumption1
#print axioms TIO.ProductDifferentiation.VdAssumption2
#print axioms TIO.ProductDifferentiation.vdP₁
#print axioms TIO.ProductDifferentiation.vdP₂
#print axioms TIO.ProductDifferentiation.vd_assumptions_instance
#print axioms TIO.ProductDifferentiation.vdMeasure_univ
#print axioms TIO.ProductDifferentiation.vd_real_sandwich
#print axioms TIO.ProductDifferentiation.vd_buysHigh_iff
#print axioms TIO.ProductDifferentiation.vd_buysLow_iff
#print axioms TIO.ProductDifferentiation.vdD₂_eq
#print axioms TIO.ProductDifferentiation.vdD₁_eq
#print axioms TIO.ProductDifferentiation.vdD₁_nonneg
#print axioms TIO.ProductDifferentiation.vdD₂_nonneg
#print axioms TIO.ProductDifferentiation.vdD₂_le
#print axioms TIO.ProductDifferentiation.vdD₁_le
#print axioms TIO.ProductDifferentiation.claim_7_5_a
#print axioms TIO.ProductDifferentiation.claim_7_5_b_reaction
#print axioms TIO.ProductDifferentiation.claim_7_5_b_unique
#print axioms TIO.ProductDifferentiation.vdP_delta_forms
#print axioms TIO.ProductDifferentiation.claim_7_5_b
#print axioms TIO.ProductDifferentiation.vd_foc
#print axioms TIO.ProductDifferentiation.vd_D₂_exact
#print axioms TIO.ProductDifferentiation.vd_D₁_exact_low
#print axioms TIO.ProductDifferentiation.vd_D₁_exact_high
#print axioms TIO.ProductDifferentiation.vd_eqm_cost
#print axioms TIO.ProductDifferentiation.vd_guarantee
#print axioms TIO.ProductDifferentiation.vd_eqm_boundary
#print axioms TIO.ProductDifferentiation.vd_eqm_firm1_sells
#print axioms TIO.ProductDifferentiation.vd_eqm_firm2_foc
#print axioms TIO.ProductDifferentiation.vd_eqm_firm1_low
#print axioms TIO.ProductDifferentiation.vd_eqm_firm1_high
#print axioms TIO.ProductDifferentiation.claim_7_5_b_unique_global
#print axioms TIO.ProductDifferentiation.claim_7_5_b_ranking
#print axioms TIO.ProductDifferentiation.claim_7_5_b_bertrand
#print axioms TIO.ProductDifferentiation.footnote_7_35
#print axioms TIO.ProductDifferentiation.vdQualityProfit
#print axioms TIO.ProductDifferentiation.claim_7_5_c_bridge
#print axioms TIO.ProductDifferentiation.vdQualityGame
#print axioms TIO.ProductDifferentiation.vdQualityProfit_nonneg
#print axioms TIO.ProductDifferentiation.vdQualityProfit_high_pos
#print axioms TIO.ProductDifferentiation.claim_7_5_c
#print axioms TIO.ProductDifferentiation.claim_7_5_c_instance
#print axioms TIO.ProductDifferentiation.claim_7_5_c_boundary
#print axioms TIO.ProductDifferentiation.claim_7_5_c_sequential
#print axioms TIO.ProductDifferentiation.claim_7_5_d
#print axioms TIO.ProductDifferentiation.claim_7_5_e
#print axioms TIO.ProductDifferentiation.claim_7_5_e_printed_false
#print axioms TIO.ProductDifferentiation.claim_7_5_e_instance
#print axioms TIO.ProductDifferentiation.footnote_7_37
#print axioms TIO.ProductDifferentiation.footnote_7_37_constant
#print axioms TIO.ProductDifferentiation.ds_L_apply
#print axioms TIO.ProductDifferentiation.ds_concave_rho_le_one
#print axioms TIO.ProductDifferentiation.dsUtility
#print axioms TIO.ProductDifferentiation.eq_7_18
#print axioms TIO.ProductDifferentiation.claim_7_5_h
#print axioms TIO.ProductDifferentiation.claim_7_5_h_elasticity
#print axioms TIO.ProductDifferentiation.eq_7_19
#print axioms TIO.ProductDifferentiation.claim_7_5_i
#print axioms TIO.ProductDifferentiation.claim_7_5_i_substitutability
#print axioms TIO.ProductDifferentiation.eq_7_20
#print axioms TIO.ProductDifferentiation.ds_symmetric_point
#print axioms TIO.ProductDifferentiation.eq_7_21
#print axioms TIO.ProductDifferentiation.dsWelfare
#print axioms TIO.ProductDifferentiation.claim_7_5_k
#print axioms TIO.ProductDifferentiation.claim_7_5_k_quantity
#print axioms TIO.ProductDifferentiation.dsAppropriability
#print axioms TIO.ProductDifferentiation.claim_7_5_l
#print axioms TIO.ProductDifferentiation.footnote_7_40
#print axioms TIO.ProductDifferentiation.re_cd₁
#print axioms TIO.ProductDifferentiation.re_cd₂
#print axioms TIO.ProductDifferentiation.re_lcg_le_lin
#print axioms TIO.ProductDifferentiation.re_lcg_nonpos
#print axioms TIO.ProductDifferentiation.re_two_br
#print axioms TIO.ProductDifferentiation.re_mix_br
#print axioms TIO.ProductDifferentiation.re27DemandA
#print axioms TIO.ProductDifferentiation.re27ProfitA
#print axioms TIO.ProductDifferentiation.re27Ve
#print axioms TIO.ProductDifferentiation.re27Cutoff
#print axioms TIO.ProductDifferentiation.re27BundleDemand
#print axioms TIO.ProductDifferentiation.re27BundleProfit₁
#print axioms TIO.ProductDifferentiation.re27BundleProfit₂
#print axioms TIO.ProductDifferentiation.re27BundleReaction
#print axioms TIO.ProductDifferentiation.re27_profit₁_eq
#print axioms TIO.ProductDifferentiation.re27_profit₂_eq
#print axioms TIO.ProductDifferentiation.review_exercise_27_i
#print axioms TIO.ProductDifferentiation.review_exercise_27_ii_a
#print axioms TIO.ProductDifferentiation.review_exercise_27_ii_b
#print axioms TIO.ProductDifferentiation.review_exercise_27_ii_c
#print axioms TIO.ProductDifferentiation.review_exercise_27_ii_c_eqm
#print axioms TIO.ProductDifferentiation.review_exercise_27_ii_c_eqm_instance
#print axioms TIO.ProductDifferentiation.review_exercise_27_ii_d
#print axioms TIO.ProductDifferentiation.re31H
#print axioms TIO.ProductDifferentiation.re31Cutoff
#print axioms TIO.ProductDifferentiation.re31IsDiscNash
#print axioms TIO.ProductDifferentiation.re31IsUnifNash
#print axioms TIO.ProductDifferentiation.re31_rescale
#print axioms TIO.ProductDifferentiation.re31_lcg
#print axioms TIO.ProductDifferentiation.re31_eq_profit
#print axioms TIO.ProductDifferentiation.review_exercise_31_i
#print axioms TIO.ProductDifferentiation.re31_H_facts
#print axioms TIO.ProductDifferentiation.re31_key
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_eqm_exact
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_eqm
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_eqm_fails
#print axioms TIO.ProductDifferentiation.re31_foc
#print axioms TIO.ProductDifferentiation.re31_local_br
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_unique
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_exists_iff
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_a
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_b
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_c
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_d
#print axioms TIO.ProductDifferentiation.re31TransportCost
#print axioms TIO.ProductDifferentiation.re31_transport_eq
#print axioms TIO.ProductDifferentiation.review_exercise_31_ii_e
