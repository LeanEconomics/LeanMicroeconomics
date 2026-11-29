/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.BertrandParadox
import TIOProductSelection.ProductSpace
import MWGMarketPower.LinearCity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.LeftRightNhds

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
