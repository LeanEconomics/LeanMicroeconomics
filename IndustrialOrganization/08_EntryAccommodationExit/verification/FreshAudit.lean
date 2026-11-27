import TIOMonopoly.Pricing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF
import TIOShortRunPriceCompetition.CapacityExample
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import TIOShortRunPriceCompetition.CournotOligopoly
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Maps.Proper.Basic
import TIOProductDifferentiation.LocationChoice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TIOProductDifferentiation.LinearCity
import MWGMarketPower.BertrandCosts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fixed costs, sunk costs and contestability

Tirole, Chapter 8 introduction and §8.1.1–§8.1.2, pp. 305–311, with the Answers to
Exercises 8.1 and 8.2(i)–(ii), pp. 352–353.

* `fixedCost f c q`: the cost `C(q) = f + cq` for `q > 0`, `C(0) = 0` (`claim_8_1_a`); the
  Weitzman argument that fixed costs are saved by bunching production (`claim_8_1_b`, with the
  printed "f + 2q" corrected to `f + 2cq`, `claim_8_1_b_printed`), and the discrete-time cost of
  a production plan (`claim_8_1_c`).
* `IsFeasibleConfig`, `IsSustainableConfig`, `IsPerfectlyContestable`: Baumol–Panzar–Willig's
  feasible and sustainable industry configurations and perfectly contestable markets
  (`claim_8_1_d` to `claim_8_1_f`).
* `ContestSetting`: the fixed-cost example with demand `D`, the contestable price `pᶜ` (least
  root of `(p − c)D(p) = f`) and a viable price `pᵐ`. `claim_8_1_g_sustainable`,
  `claim_8_1_g_unique`: the unique sustainable configuration has one firm supplying `D(pᶜ)` at
  `pᶜ`; zero profit, average-cost pricing, `pᶜ < pᵐ`, constrained efficiency; the bridge lemmas
  `claim_8_1_g_exists_root`, `claim_8_1_g_least_of_isLeast`, `claim_8_1_g_above_of_concaveOn`
  derive the setting's conditions from continuity and concavity; without the setting's
  condition uniqueness fails (`claim_8_1_g_unique_counterexample`).
* `footnote_8_8_*`: Jensen's inequality and the concavity of profit and welfare.
* `exercise_8_1`: with a U-shaped average cost there is no sustainable allocation;
  `exercise_8_1_counterexample`: without `D(p*) < 2q*` two firms at `p*` are sustainable;
  `claim_8_1_h`: a natural monopoly that is not sustainable.
* `exercise_8_2_i`, `exercise_8_2_ii`: `D(p) = 1 − p`, `c = 0`, `f = 3/16`.

Departures (corrections file): outputs are nonnegative in the definitions; the uniqueness of
the sustainable configuration needs that profit exceeds `f` between `pᶜ` and a viable price
(true under the concavity of footnote 8); Exercise 8.1 needs `D(p*) < 2q*` as the meaning of
"slightly to the right"; the price-then-quantity game is formalised by its payoff bounds.
-/

namespace TIO.EntryAccommodationExit

/-! ## §8.1.1 Fixed costs versus sunk costs -/

/-- The fixed-cost technology `C(q) = f + cq` for `q ≠ 0`, `C(0) = 0` (Tirole, §8.1.1, p. 307). -/
noncomputable def fixedCost (f c q : ℝ) : ℝ := if q = 0 then 0 else f + c * q

theorem fixedCost_zero (f c : ℝ) : fixedCost f c 0 = 0 := by
  simp [fixedCost]

theorem fixedCost_of_ne {f c q : ℝ} (hq : q ≠ 0) : fixedCost f c q = f + c * q := by
  simp [fixedCost, hq]

/-- **Claim** (Tirole, §8.1.1, p. 307). The fixed-cost technology: `C(0) = 0`,
`C(q) = f + cq` for `q > 0`, average cost `c + f/q` strictly decreasing (increasing returns
to scale), and strict subadditivity `C(q₁ + q₂) < C(q₁) + C(q₂)` for `q₁, q₂ > 0`. -/
theorem claim_8_1_a {f c : ℝ} (hf : 0 < f) :
    fixedCost f c 0 = 0 ∧ (∀ q, 0 < q → fixedCost f c q = f + c * q) ∧
    (∀ q₁ q₂, 0 < q₁ → q₁ < q₂ → fixedCost f c q₂ / q₂ < fixedCost f c q₁ / q₁) ∧
    (∀ q₁ q₂, 0 < q₁ → 0 < q₂ →
      fixedCost f c (q₁ + q₂) < fixedCost f c q₁ + fixedCost f c q₂) := by
  refine ⟨fixedCost_zero f c, fun q hq => fixedCost_of_ne hq.ne', ?_, ?_⟩
  · intro q₁ q₂ h₁ h₁₂
    have h₂ : 0 < q₂ := h₁.trans h₁₂
    rw [fixedCost_of_ne h₁.ne', fixedCost_of_ne h₂.ne', div_lt_div_iff₀ h₂ h₁]
    nlinarith
  · intro q₁ q₂ h₁ h₂
    rw [fixedCost_of_ne h₁.ne', fixedCost_of_ne h₂.ne', fixedCost_of_ne (by linarith)]
    linarith

/-- **Claim** (Tirole, §8.1.1, p. 307, Weitzman 1983). Producing `q > 0` in each of two periods
costs `2(f + cq)`; producing `2q` in the first period and nothing in the second costs
`f + 2cq`, saving exactly `f`. -/
theorem claim_8_1_b {f c q : ℝ} (hq : 0 < q) :
    2 * fixedCost f c q = f + 2 * c * q + f ∧
    fixedCost f c (2 * q) + fixedCost f c 0 = f + 2 * c * q ∧
    2 * fixedCost f c q - (fixedCost f c (2 * q) + fixedCost f c 0) = f := by
  rw [fixedCost_of_ne hq.ne', fixedCost_of_ne (by positivity), fixedCost_zero]
  refine ⟨by ring, by ring, by ring⟩

/-- **Claim** (Tirole, §8.1.1, p. 307), the cost "f + 2q" as printed: the bunched cost is
`f + 2cq`, which differs from the printed `f + 2q` whenever `c ≠ 1`, and the printed cost
would not save exactly `f`. -/
theorem claim_8_1_b_printed {f c q : ℝ} (hq : 0 < q) (hc : c ≠ 1) :
    fixedCost f c (2 * q) ≠ f + 2 * q ∧ 2 * fixedCost f c q - (f + 2 * q) ≠ f := by
  rw [fixedCost_of_ne (by positivity : 2 * q ≠ 0), fixedCost_of_ne hq.ne']
  constructor
  · intro h
    exact hc (mul_right_cancel₀ hq.ne' (by linarith))
  · intro h
    exact hc (mul_right_cancel₀ hq.ne' (by linarith))

/-- **Claim** (Tirole, §8.1.1, p. 307), the generalisation: dividing the production period by
`n` and multiplying the production intensity by `n` saves `(n − 1)f`. -/
theorem claim_8_1_b_general {f c q : ℝ} (hq : 0 < q) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * fixedCost f c q - fixedCost f c (n * q) = ((n : ℝ) - 1) * f := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fixedCost_of_ne hq.ne', fixedCost_of_ne (by positivity)]
  ring

/-- **Claim** (Tirole, §8.1.1, p. 308). The discrete-time model: a firm incurs `f + cq_t` in
each period it produces and `0` otherwise, so the cost of a production plan over `T` periods
is `f` times the number of producing periods plus `c` times total output; with `c ≥ 0`, `f ≥ 0`
and nonnegative outputs, producing the total output in a single period is cheapest. -/
theorem claim_8_1_c {f c : ℝ} {T : ℕ} (q : Fin T → ℝ) :
    ∑ t, fixedCost f c (q t) =
      ((Finset.univ.filter (fun t => q t ≠ 0)).card : ℝ) * f + c * ∑ t, q t := by
  have h : ∀ t, fixedCost f c (q t) = (if q t = 0 then 0 else f) + c * q t := by
    intro t
    by_cases ht : q t = 0
    · simp [fixedCost, ht]
    · simp [fixedCost, ht]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul]

/-- **Claim** (Tirole, §8.1.1, pp. 307–308), the extreme conclusion: absent sunk commitments,
bunching all production into one period never costs more than any spread-out plan. -/
theorem claim_8_1_c_bunching {f c : ℝ} (hf : 0 ≤ f) {T : ℕ} (q : Fin T → ℝ)
    (hq : ∀ t, 0 ≤ q t) : fixedCost f c (∑ t, q t) ≤ ∑ t, fixedCost f c (q t) := by
  rw [claim_8_1_c]
  by_cases h0 : ∑ t, q t = 0
  · have hz : ∀ t, q t = 0 := fun t =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hq t)).1 h0 t (Finset.mem_univ t)
    simp [hz, fixedCost]
  · rw [fixedCost_of_ne h0]
    obtain ⟨t, ht⟩ : ∃ t, q t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (by simp [hcon])
    have hcard : (1 : ℝ) ≤ ((Finset.univ.filter (fun t => q t ≠ 0)).card : ℝ) := by
      have : 0 < (Finset.univ.filter (fun t => q t ≠ 0)).card :=
        Finset.card_pos.2 ⟨t, by simp [ht]⟩
      exact_mod_cast this
    nlinarith

/-! ## §8.1.2 Contestability: definitions -/

/-- **Claim** (Tirole, §8.1.2, p. 308), feasibility. An industry configuration of `m`
incumbents with outputs `q` and common price `p` is feasible if the market clears,
`∑ qᵢ = D(p)`, and every incumbent makes a nonnegative profit, `p qᵢ ≥ C(qᵢ)`.
Outputs are nonnegative. -/
def IsFeasibleConfig (D C : ℝ → ℝ) {m : ℕ} (q : Fin m → ℝ) (p : ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = D p ∧ ∀ i, C (q i) ≤ p * q i

/-- **Claim** (Tirole, §8.1.2, p. 308), sustainability. A feasible configuration is
sustainable if no entrant can make a profit taking the incumbents' price as given: there is no
`pᵉ ≤ p` and output `0 ≤ qᵉ ≤ D(pᵉ)` with `pᵉ qᵉ > C(qᵉ)`. -/
def IsSustainableConfig (D C : ℝ → ℝ) {m : ℕ} (q : Fin m → ℝ) (p : ℝ) : Prop :=
  IsFeasibleConfig D C q p ∧ ¬ ∃ pe qe : ℝ, pe ≤ p ∧ 0 ≤ qe ∧ qe ≤ D pe ∧ C qe < pe * qe

/-- **Claim** (Tirole, §8.1.2, p. 308), perfect contestability. A market, with an
equilibrium notion `Eqm` on industry configurations, is perfectly contestable if every
equilibrium industry configuration is sustainable. -/
def IsPerfectlyContestable (D C : ℝ → ℝ) (Eqm : ∀ m : ℕ, (Fin m → ℝ) → ℝ → Prop) : Prop :=
  ∀ (m : ℕ) (q : Fin m → ℝ) (p : ℝ), Eqm m q p → IsSustainableConfig D C q p

/-- The equilibrium notion "is sustainable" makes every market perfectly contestable: the
definition is consistent. -/
theorem isPerfectlyContestable_sustainable (D C : ℝ → ℝ) :
    IsPerfectlyContestable D C (fun _ q p => IsSustainableConfig D C q p) :=
  fun _ _ _ h => h

/-! ## §8.1.2 The fixed-cost example -/

/-- The fixed-cost example of Tirole, §8.1.2, pp. 308–309: demand `D` (nonnegative,
nonincreasing), unit cost `c ≥ 0`, fixed cost `f > 0`; `pc` is the least root of
`(p − c)D(p) = f` (`root`, `least`); `pm` is a viable price, `(pm − c)D(pm) > f` (Tirole's
`Π̃ᵐ > f`); and gross profit exceeds `f` strictly between `pc` and `pm` (`above`, implied by the
concavity of footnote 8, `claim_8_1_g_above_of_concaveOn`). -/
structure ContestSetting where
  /-- Demand. -/
  D : ℝ → ℝ
  /-- Marginal cost. -/
  c : ℝ
  /-- Fixed cost. -/
  f : ℝ
  /-- The contestable price. -/
  pc : ℝ
  /-- A viable (e.g. the monopoly) price. -/
  pm : ℝ
  f_pos : 0 < f
  c_nonneg : 0 ≤ c
  D_nonneg : ∀ p, 0 ≤ D p
  D_anti : Antitone D
  root : (pc - c) * D pc = f
  least : ∀ p, p < pc → (p - c) * D p < f
  viable : f < (pm - c) * D pm
  above : ∀ p, pc < p → p ≤ pm → f < (p - c) * D p

namespace ContestSetting

variable (S : ContestSetting)

theorem D_pc_pos : 0 < S.D S.pc := by
  rcases (S.D_nonneg S.pc).lt_or_eq with h | h
  · exact h
  · have := S.root
    rw [← h, mul_zero] at this
    linarith [S.f_pos]

theorem c_lt_pc : S.c < S.pc := by
  by_contra h
  push Not at h
  have : (S.pc - S.c) * S.D S.pc ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (S.D_nonneg _)
  linarith [S.root, S.f_pos]

theorem pc_lt_pm : S.pc < S.pm := by
  by_contra h
  push Not at h
  rcases h.lt_or_eq with h | h
  · linarith [S.least _ h, S.viable]
  · have hv := S.viable
    rw [h] at hv
    linarith [S.root]

/-- An entrant whose gross profit `(pᵉ − c)D(pᵉ)` exceeds `f` makes a strictly positive profit
supplying the whole demand at `pᵉ`. -/
theorem entrant_profit {pe : ℝ} (h : S.f < (pe - S.c) * S.D pe) :
    fixedCost S.f S.c (S.D pe) < pe * S.D pe := by
  have hD : S.D pe ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    linarith [S.f_pos]
  rw [fixedCost_of_ne hD]
  linarith

/-- No entrant charging `pᵉ ≤ pᶜ` makes a strictly positive profit. -/
theorem no_entry {pe qe : ℝ} (hpe : pe ≤ S.pc) (hqe0 : 0 ≤ qe) (hqe : qe ≤ S.D pe) :
    pe * qe ≤ fixedCost S.f S.c qe := by
  rcases hqe0.lt_or_eq with hpos | hzero
  · rw [fixedCost_of_ne hpos.ne']
    by_cases hc : pe ≤ S.c
    · nlinarith [S.f_pos]
    · push Not at hc
      have h1 : (pe - S.c) * qe ≤ (pe - S.c) * S.D pe :=
        mul_le_mul_of_nonneg_left hqe (by linarith)
      have h2 : (pe - S.c) * S.D pe ≤ S.f := by
        rcases hpe.lt_or_eq with h | h
        · exact (S.least _ h).le
        · rw [h]; exact S.root.le
      nlinarith
  · rw [← hzero, fixedCost_zero, mul_zero]

end ContestSetting

/-- The configuration in which incumbent `i₀` supplies `D(pᶜ)` and the others supply nothing. -/
noncomputable def singleConfig (S : ContestSetting) {m : ℕ} (i₀ : Fin m) : Fin m → ℝ :=
  fun j => if j = i₀ then S.D S.pc else 0

/-- **Claim** (Tirole, §8.1.2, pp. 308–309, Figure 8.1), existence: one incumbent charging
`pᶜ` and supplying `qᶜ = D(pᶜ)`, the others staying out, is a sustainable configuration. -/
theorem claim_8_1_g_sustainable (S : ContestSetting) {m : ℕ} (i₀ : Fin m) :
    IsSustainableConfig S.D (fixedCost S.f S.c) (singleConfig S i₀) S.pc := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    unfold singleConfig
    split_ifs
    · exact S.D_nonneg _
    · exact le_rfl
  · simp [singleConfig]
  · intro j
    unfold singleConfig
    split_ifs
    · rw [fixedCost_of_ne S.D_pc_pos.ne']
      linarith [S.root]
    · rw [fixedCost_zero, mul_zero]
  · rintro ⟨pe, qe, h1, h2, h3, h4⟩
    linarith [S.no_entry h1 h2 h3]

/-- **Claim** (Tirole, §8.1.2, p. 309). A firm that charges `p < pᶜ` and produces a positive
quantity (at most the demand) loses money. -/
theorem claim_8_1_g_below (S : ContestSetting) {p q : ℝ} (hp : p < S.pc) (hq : 0 < q)
    (hqD : q ≤ S.D p) : p * q < fixedCost S.f S.c q := by
  rw [fixedCost_of_ne hq.ne']
  by_cases hc : p ≤ S.c
  · nlinarith [S.f_pos]
  · push Not at hc
    have h1 : (p - S.c) * q ≤ (p - S.c) * S.D p := mul_le_mul_of_nonneg_left hqD (by linarith)
    nlinarith [S.least p hp]

/-- **Claim** (Tirole, §8.1.2, pp. 308–309, Figure 8.1), uniqueness: in every sustainable
configuration (any number of incumbents) the price is `pᶜ` and exactly one incumbent produces,
supplying `D(pᶜ)`. Conclusion (1) of p. 309 (a unique operating firm). -/
theorem claim_8_1_g_unique (S : ContestSetting) {m : ℕ} (q : Fin m → ℝ) (p : ℝ)
    (h : IsSustainableConfig S.D (fixedCost S.f S.c) q p) :
    p = S.pc ∧ ∃ i, q i = S.D S.pc ∧ ∀ j, j ≠ i → q j = 0 := by
  obtain ⟨⟨hnn, hsum, hprof⟩, hno⟩ := h
  have hent : ∀ pe, pe ≤ p → ¬ S.f < (pe - S.c) * S.D pe := by
    intro pe hpe hgt
    exact hno ⟨pe, S.D pe, hpe, S.D_nonneg _, le_rfl, S.entrant_profit hgt⟩
  have hpm : p < S.pm := by
    by_contra hcon
    push Not at hcon
    exact hent S.pm hcon S.viable
  have hle : p ≤ S.pc := by
    by_contra hcon
    push Not at hcon
    exact hent p le_rfl (S.above p hcon hpm.le)
  have hDp : 0 < S.D p := lt_of_lt_of_le S.D_pc_pos (S.D_anti hle)
  obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, q i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
    linarith
  have hqi_le : q i ≤ S.D p := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hpi := hprof i
  rw [fixedCost_of_ne hi.ne'] at hpi
  have hpc : p - S.c > 0 := by nlinarith [S.f_pos]
  have hp : p = S.pc := by
    rcases hle.lt_or_eq with hlt | heq
    · have := S.least p hlt
      have h1 : (p - S.c) * q i ≤ (p - S.c) * S.D p := mul_le_mul_of_nonneg_left hqi_le hpc.le
      nlinarith
    · exact heq
  subst hp
  have hqi_ge : S.D S.pc ≤ q i := by
    have := S.root
    have h2 : (S.pc - S.c) * S.D S.pc ≤ (S.pc - S.c) * q i := by nlinarith
    exact le_of_mul_le_mul_left h2 hpc
  have hqi : q i = S.D S.pc := le_antisymm hqi_le hqi_ge
  refine ⟨rfl, i, hqi, ?_⟩
  intro j hj
  have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
  rw [hsum, hqi] at hsplit
  have hz : ∑ k ∈ Finset.univ.erase i, q k = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).1 hz j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- Counterexample to uniqueness without the setting's `above` condition (Tirole, §8.1.2,
pp. 308–309; corrections, item 3). With `c = 0`, `f = 1` and the nonincreasing demand
`D(p) = 1/max(p, 1)`, gross profit `p D(p)` equals `f` on all of `[1, ∞)`: the least root is
`pᶜ = 1`, yet every price `p ≥ 1` with one firm supplying `D(p)` is sustainable, so the
sustainable configuration is not unique (prices `1` and `2` both work). -/
theorem claim_8_1_g_unique_counterexample :
    Antitone (fun p : ℝ => 1 / max p 1) ∧ (∀ p : ℝ, 0 ≤ 1 / max p 1) ∧
    (∀ p : ℝ, p < 1 → (p - 0) * (1 / max p 1) < 1) ∧ (1 - 0) * (1 / max (1 : ℝ) 1) = 1 ∧
    (∀ p : ℝ, 1 ≤ p → IsSustainableConfig (fun p : ℝ => 1 / max p 1) (fixedCost 1 0)
      (fun _ : Fin 1 => 1 / max p 1) p) := by
  have hpos : ∀ p : ℝ, 0 < max p 1 := fun p => lt_of_lt_of_le one_pos (le_max_right p 1)
  have hgross : ∀ p : ℝ, p * (1 / max p 1) ≤ 1 := by
    intro p
    rw [mul_one_div, div_le_one (hpos p)]
    exact le_max_left p 1
  refine ⟨fun x y hxy => ?_, fun p => (one_div_pos.2 (hpos p)).le, fun p hp => ?_, by norm_num,
    fun p hp => ⟨⟨fun _ => (one_div_pos.2 (hpos p)).le, by simp, fun _ => ?_⟩, ?_⟩⟩
  · exact one_div_le_one_div_of_le (hpos x) (max_le_max hxy le_rfl)
  · rw [max_eq_right hp.le]; linarith
  · rw [fixedCost_of_ne (one_div_pos.2 (hpos p)).ne', max_eq_left hp,
      mul_one_div_cancel (by linarith)]
    norm_num
  · rintro ⟨pe, qe, -, hqe0, hqe, hlt⟩
    rcases hqe0.lt_or_eq with hq | hq
    · rw [fixedCost_of_ne hq.ne'] at hlt
      by_cases hpe : pe ≤ 0
      · nlinarith
      · push Not at hpe
        have := mul_le_mul_of_nonneg_left hqe hpe.le
        linarith [hgross pe]
    · rw [← hq, fixedCost_zero] at hlt
      linarith

/-- **Claim** (Tirole, §8.1.2, p. 309), conclusion (2): the operating firm makes zero
profit. -/
theorem claim_8_1_g_zero_profit (S : ContestSetting) :
    S.pc * S.D S.pc - fixedCost S.f S.c (S.D S.pc) = 0 := by
  rw [fixedCost_of_ne S.D_pc_pos.ne']
  linarith [S.root]

/-- **Claim** (Tirole, §8.1.2, p. 309), conclusion (3), first part: average-cost pricing,
`pᶜ = C(qᶜ)/qᶜ = c + f/qᶜ` with `qᶜ = D(pᶜ)`. -/
theorem claim_8_1_g_avg_cost (S : ContestSetting) :
    S.pc = fixedCost S.f S.c (S.D S.pc) / S.D S.pc ∧ S.pc = S.c + S.f / S.D S.pc := by
  have hD := S.D_pc_pos
  rw [fixedCost_of_ne hD.ne']
  constructor
  · rw [eq_div_iff hD.ne']
    linarith [S.root]
  · have h : S.f / S.D S.pc = S.pc - S.c := by
      rw [div_eq_iff hD.ne']
      linarith [S.root]
    linarith

/-- **Figure 8.1** (Tirole, p. 309). The average-cost curve `c + f/q` lies above `c`, is
strictly decreasing, and meets the demand curve at `(qᶜ, pᶜ) = (D(pᶜ), pᶜ)`. -/
theorem figure_8_1 (S : ContestSetting) :
    (∀ q, 0 < q → S.c < S.c + S.f / q) ∧
    (∀ q₁ q₂, 0 < q₁ → q₁ < q₂ → S.c + S.f / q₂ < S.c + S.f / q₁) ∧
    S.pc = S.c + S.f / S.D S.pc := by
  refine ⟨fun q hq => by have := div_pos S.f_pos hq; linarith, ?_,
    (claim_8_1_g_avg_cost S).2⟩
  intro q₁ q₂ h₁ h₁₂
  have := div_lt_div_of_pos_left S.f_pos h₁ h₁₂
  linarith

/-- **Claim** (Tirole, §8.1.2, p. 309). The contestable price is smaller than the monopoly
price: every monopoly price `pᵐ` (Tirole Ch. 1's `IsMonopolyPrice`, with the fixed-cost
technology) exceeds `pᶜ`. -/
theorem claim_8_1_g_lt_monopoly (S : ContestSetting) {pm' : ℝ}
    (hm : TIO.Monopoly.IsMonopolyPrice S.D (fixedCost S.f S.c) pm') : S.pc < pm' := by
  have hpm0 : 0 < S.pm := by linarith [S.c_lt_pc, S.pc_lt_pm, S.c_nonneg]
  have h1 := hm.2 S.pm hpm0
  unfold TIO.Monopoly.priceProfit at h1
  have hent := S.entrant_profit S.viable
  have hpos : 0 < pm' * S.D pm' - fixedCost S.f S.c (S.D pm') := by linarith
  have hD : S.D pm' ≠ 0 := by
    intro h0
    rw [h0, fixedCost_zero] at hpos
    simp at hpos
  rw [fixedCost_of_ne hD] at hpos
  have hgt : S.f < (pm' - S.c) * S.D pm' := by linarith
  by_contra hcon
  push Not at hcon
  rcases hcon.lt_or_eq with h | h
  · linarith [S.least _ h]
  · rw [h] at hgt
    linarith [S.root]

/-- Social welfare when one firm charges `p`: net consumer surplus `∫ₚᴮ D` (for a choke
price `B`) plus profit `(p − c)D(p) − f` (Tirole, §8.1.2, p. 309). -/
noncomputable def contestWelfare (D : ℝ → ℝ) (c f B p : ℝ) : ℝ :=
  (∫ x in p..B, D x) + ((p - c) * D p - f)

theorem integral_antitone_ge {D : ℝ → ℝ} (hD : Antitone D) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * D b ≤ ∫ x in a..b, D x := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    intervalIntegrable_const (hD.intervalIntegrable) (fun x hx => hD hx.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

theorem integral_antitone_le {D : ℝ → ℝ} (hD : Antitone D) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, D x ≤ (b - a) * D a := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hD.intervalIntegrable) intervalIntegrable_const (fun x hx => hD hx.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

theorem contestWelfare_sub {D : ℝ → ℝ} (hD : Antitone D) (c f B a b : ℝ) :
    contestWelfare D c f B a - contestWelfare D c f B b =
      (∫ x in a..b, D x) + (a - c) * D a - (b - c) * D b := by
  unfold contestWelfare
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
    (hD.intervalIntegrable) (hD.intervalIntegrable)]
  ring

/-- **Claim** (Tirole, §8.1.2, p. 309), conclusion (3), second part: constrained efficiency.
Among all prices at which the single firm breaks even without subsidy, `(p − c)D(p) ≥ f`,
welfare is highest at `pᶜ`. -/
theorem claim_8_1_g_efficient (S : ContestSetting) (B : ℝ) {p : ℝ}
    (hp : S.f ≤ (p - S.c) * S.D p) :
    contestWelfare S.D S.c S.f B p ≤ contestWelfare S.D S.c S.f B S.pc := by
  have hge : S.pc ≤ p := by
    by_contra h
    push Not at h
    linarith [S.least p h]
  have h1 := contestWelfare_sub S.D_anti S.c S.f B S.pc p
  have h2 := integral_antitone_ge S.D_anti hge
  have h3 : S.D p ≤ S.D S.pc := S.D_anti hge
  have h4 := S.c_lt_pc
  nlinarith

/-- **Claim** (Tirole, §8.1.2, p. 309), the first best: for nonincreasing demand, welfare is
maximal at marginal-cost pricing `p = c`, where the firm loses `f`. -/
theorem claim_8_1_g_first_best {D : ℝ → ℝ} (hD : Antitone D) {c f : ℝ} (hf : 0 < f)
    (B p : ℝ) :
    contestWelfare D c f B p ≤ contestWelfare D c f B c ∧ (c - c) * D c - f < 0 := by
  refine ⟨?_, by simp [hf]⟩
  rcases le_total c p with hcp | hpc
  · have h1 := contestWelfare_sub hD c f B c p
    have h2 := integral_antitone_ge hD hcp
    nlinarith
  · have h1 := contestWelfare_sub hD c f B p c
    have h2 := integral_antitone_le hD hpc
    nlinarith

/-- **Claim** (Tirole, §8.1.2, p. 308), perfect contestability in the fixed-cost example:
if the market is perfectly contestable, every equilibrium configuration has price `pᶜ` and a
single active incumbent supplying `D(pᶜ)`. -/
theorem claim_8_1_f (S : ContestSetting) {Eqm : ∀ m : ℕ, (Fin m → ℝ) → ℝ → Prop}
    (hPC : IsPerfectlyContestable S.D (fixedCost S.f S.c) Eqm) {m : ℕ} (q : Fin m → ℝ) (p : ℝ)
    (h : Eqm m q p) : p = S.pc ∧ ∃ i, q i = S.D S.pc ∧ ∀ j, j ≠ i → q j = 0 :=
  claim_8_1_g_unique S q p (hPC m q p h)

/-! ### Bridges: where the setting's conditions come from -/

/-- **Claim** (Tirole, §8.1.2, p. 309), existence of the contestable price: with continuous
nonnegative demand and a viable price (`Π̃ᵐ > f`), the set of roots `p ≥ c` of
`(p − c)D(p) = f` has a least element `pᶜ`. -/
theorem claim_8_1_g_exists_root {D : ℝ → ℝ} {c f pm : ℝ} (hDc : Continuous D)
    (hDn : ∀ p, 0 ≤ D p) (hf : 0 < f) (hv : f < (pm - c) * D pm) :
    ∃ pc, IsLeast {p | c ≤ p ∧ (p - c) * D p = f} pc := by
  have hg : Continuous (fun p => (p - c) * D p) := (continuous_id.sub continuous_const).mul hDc
  have hcpm : c ≤ pm := by
    by_contra h
    push Not at h
    nlinarith [hDn pm]
  have hne : {p | c ≤ p ∧ (p - c) * D p = f}.Nonempty := by
    obtain ⟨x, hx, hxf⟩ := intermediate_value_Icc hcpm hg.continuousOn
      (⟨by simp only [sub_self, zero_mul]; exact hf.le, hv.le⟩ :
        f ∈ Set.Icc ((c - c) * D c) ((pm - c) * D pm))
    exact ⟨x, hx.1, hxf⟩
  have hcl : IsClosed {p | c ≤ p ∧ (p - c) * D p = f} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hg continuous_const)
  have hbdd : BddBelow {p | c ≤ p ∧ (p - c) * D p = f} := ⟨c, fun x hx => hx.1⟩
  exact ⟨sInf {p | c ≤ p ∧ (p - c) * D p = f}, hcl.csInf_mem hne hbdd,
    fun x hx => csInf_le hbdd hx⟩

/-- **Claim** (Tirole, §8.1.2, p. 309), the least root: below the least root `pᶜ ≥ c` of
`(p − c)D(p) = f` gross profit is below `f` (continuous nonnegative demand). -/
theorem claim_8_1_g_least_of_isLeast {D : ℝ → ℝ} {c f pc : ℝ} (hDc : Continuous D)
    (hDn : ∀ p, 0 ≤ D p) (hf : 0 < f) (hpc : IsLeast {p | c ≤ p ∧ (p - c) * D p = f} pc) :
    ∀ p, p < pc → (p - c) * D p < f := by
  intro p hp
  by_contra hge
  push Not at hge
  have hg : Continuous (fun p => (p - c) * D p) := (continuous_id.sub continuous_const).mul hDc
  have hcp : c ≤ p := by
    by_contra h
    push Not at h
    nlinarith [hDn p]
  obtain ⟨x, hx, hxf⟩ := intermediate_value_Icc hcp hg.continuousOn
    (⟨by simp only [sub_self, zero_mul]; exact hf.le, hge⟩ :
      f ∈ Set.Icc ((c - c) * D c) ((p - c) * D p))
  have := hpc.2 ⟨hx.1, hxf⟩
  linarith [hx.2]

/-- **Claim** (Tirole, §8.1.2, p. 309, with footnote 8's concavity), the condition `above`:
if gross profit `(p − c)D(p)` is concave on `[pᶜ, pᵐ]`, equals `f` at `pᶜ` and exceeds `f` at
`pᵐ`, it exceeds `f` on `(pᶜ, pᵐ]`. -/
theorem claim_8_1_g_above_of_concaveOn {g : ℝ → ℝ} {f pc pm : ℝ} (hpcm : pc < pm)
    (hconc : ConcaveOn ℝ (Set.Icc pc pm) g) (hroot : g pc = f) (hv : f < g pm) :
    ∀ p, pc < p → p ≤ pm → f < g p := by
  intro p h1 h2
  set a := (pm - p) / (pm - pc)
  set b := (p - pc) / (pm - pc)
  have hd : 0 < pm - pc := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 < b := div_pos (by linarith) hd
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp
    ring
  have hpt : a • pc + b • pm = p := by
    simp only [a, b, smul_eq_mul]
    field_simp
    ring
  have h := hconc.2 ⟨le_rfl, hpcm.le⟩ ⟨hpcm.le, le_rfl⟩ ha hb.le hab
  rw [hpt, smul_eq_mul, smul_eq_mul, hroot] at h
  have h3 : b * f < b * g pm := mul_lt_mul_of_pos_left hv hb
  have h4 : a * f + b * f = f := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Footnote 8: random prices do not help -/

/-- **Footnote 8** (Tirole, p. 309), Jensen: if welfare `W` is concave, a randomised price
(a finite lottery with weights `w`) gives expected welfare at most the welfare at the expected
price, `E W(p) ≤ W(E p)`. -/
theorem footnote_8_8_jensen {ι : Type*} (t : Finset ι) (w p : ι → ℝ) {W : ℝ → ℝ}
    (hW : ConcaveOn ℝ Set.univ W) (h0 : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) :
    ∑ i ∈ t, w i * W (p i) ≤ W (∑ i ∈ t, w i * p i) := by
  simpa [smul_eq_mul] using hW.le_map_sum h0 h1 (fun i _ => Set.mem_univ (p i))

/-- **Footnote 8** (Tirole, p. 309): if profit is concave, a firm with nonnegative expected
profit under a random price makes nonnegative profit at the expected price,
`Π(E p) ≥ E Π(p) ≥ 0`. -/
theorem footnote_8_8_profit {ι : Type*} (t : Finset ι) (w p : ι → ℝ) {prof : ℝ → ℝ}
    (hprof : ConcaveOn ℝ Set.univ prof) (h0 : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1)
    (hE : 0 ≤ ∑ i ∈ t, w i * prof (p i)) : 0 ≤ prof (∑ i ∈ t, w i * p i) :=
  hE.trans (footnote_8_8_jensen t w p hprof h0 h1)

/-- **Footnote 8** (Tirole, p. 309), the derivatives: with `Π(p) = (p − c)D(p) − f` and
`W = S + Π`, `S' = −D`, one has `Π'' = 2D' + (p − c)D'' < 0` and
`W'' = D' + (p − c)D'' ≤ 0` when `D' < 0` and `D' + (p − c)D'' ≤ 0`, so `Π` and `W` are
concave. -/
theorem footnote_8_8_concave {D D₁ D₂ S : ℝ → ℝ} {c f : ℝ} (hD : ∀ p, HasDerivAt D (D₁ p) p)
    (hD₁ : ∀ p, HasDerivAt D₁ (D₂ p) p) (hS : ∀ p, HasDerivAt S (-D p) p)
    (hneg : ∀ p, D₁ p < 0) (hcond : ∀ p, D₁ p + (p - c) * D₂ p ≤ 0) :
    (∀ p, HasDerivAt (fun x => (x - c) * D x - f) (D p + (p - c) * D₁ p) p) ∧
    (∀ p, HasDerivAt (fun x => D x + (x - c) * D₁ x) (2 * D₁ p + (p - c) * D₂ p) p) ∧
    (∀ p, 2 * D₁ p + (p - c) * D₂ p < 0) ∧
    (∀ p, HasDerivAt (fun x => S x + ((x - c) * D x - f)) ((p - c) * D₁ p) p) ∧
    (∀ p, HasDerivAt (fun x => (x - c) * D₁ x) (D₁ p + (p - c) * D₂ p) p) ∧
    ConcaveOn ℝ Set.univ (fun x => (x - c) * D x - f) ∧
    ConcaveOn ℝ Set.univ (fun x => S x + ((x - c) * D x - f)) := by
  have hP1 : ∀ p, HasDerivAt (fun x => (x - c) * D x - f) (D p + (p - c) * D₁ p) p := by
    intro p
    have h := (((hasDerivAt_id' p).sub_const c).mul (hD p)).sub_const f
    convert h using 1
    ring
  have hP2 : ∀ p, HasDerivAt (fun x => D x + (x - c) * D₁ x) (2 * D₁ p + (p - c) * D₂ p) p := by
    intro p
    have h := (hD p).add (((hasDerivAt_id' p).sub_const c).mul (hD₁ p))
    convert h using 1
    ring
  have hW1 : ∀ p, HasDerivAt (fun x => S x + ((x - c) * D x - f)) ((p - c) * D₁ p) p := by
    intro p
    have h := (hS p).add (hP1 p)
    convert h using 1
    ring
  have hW2 : ∀ p, HasDerivAt (fun x => (x - c) * D₁ x) (D₁ p + (p - c) * D₂ p) p := by
    intro p
    have h := ((hasDerivAt_id' p).sub_const c).mul (hD₁ p)
    convert h using 1
    ring
  have hP2neg : ∀ p, 2 * D₁ p + (p - c) * D₂ p < 0 := fun p => by
    linarith [hneg p, hcond p]
  refine ⟨hP1, hP2, hP2neg, hW1, hW2, ?_, ?_⟩
  · refine concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
      (continuous_iff_continuousAt.2 fun x => (hP1 x).continuousAt).continuousOn
      (fun x _ => by rw [interior_univ]; exact (hP1 x).hasDerivWithinAt)
      (fun x _ => by rw [interior_univ]; exact (hP2 x).hasDerivWithinAt)
      (fun x _ => (hP2neg x).le)
  · refine concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
      (continuous_iff_continuousAt.2 fun x => (hW1 x).continuousAt).continuousOn
      (fun x _ => by rw [interior_univ]; exact (hW1 x).hasDerivWithinAt)
      (fun x _ => by rw [interior_univ]; exact (hW2 x).hasDerivWithinAt)
      (fun x _ => hcond x)

/-- **Footnote 8** (Tirole, p. 309), an example satisfying the hypotheses: linear demand
`D(p) = 1 − p` with `S(p) = (1 − p)²/2` and `c = 0` gives concave profit and welfare. -/
theorem footnote_8_8_linear (f : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => (x - 0) * (1 - x) - f) ∧
    ConcaveOn ℝ Set.univ (fun x : ℝ => (1 - x) ^ 2 / 2 + ((x - 0) * (1 - x) - f)) := by
  have hD : ∀ p : ℝ, HasDerivAt (fun x : ℝ => 1 - x) (-1) p := fun p => by
    simpa using (hasDerivAt_id' p).const_sub 1
  have hD₁ : ∀ p : ℝ, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 p := fun p => hasDerivAt_const p _
  have hS : ∀ p : ℝ, HasDerivAt (fun x : ℝ => (1 - x) ^ 2 / 2) (-(1 - p)) p := fun p => by
    have h := (((hasDerivAt_id' p).const_sub 1).pow 2).div_const 2
    convert h using 1
    norm_num
    ring
  have h := footnote_8_8_concave (c := 0) (f := f) hD hD₁ hS (fun _ => by norm_num)
    (fun _ => by norm_num)
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-! ### Exercise 8.1 and the non-sustainability of natural monopoly -/

/-- **Exercise 8.1** (Tirole, p. 310; answer p. 352, Figure 8.21). One-good industry with
average cost minimised uniquely at the most efficient scale `q* > 0` (`p* = C(q*)/q*`,
`C(q) > p* q` for `q ≠ q*`); demand meets average cost at `(qᶜ, pᶜ)` with `qᶜ > q*`, and
"slightly to the right" in the sense `D(p*) < 2q*`. Then no industry configuration is
sustainable: an entrant charging `pᵉ ∈ (p*, pᶜ)` and producing `q*` profits. -/
theorem exercise_8_1 {D C : ℝ → ℝ} {qs ps qc pc : ℝ} (hqs : 0 < qs) (hps : C qs = ps * qs)
    (hmin : ∀ q, 0 < q → q ≠ qs → ps * q < C q) (hqc : qs < qc) (hDpc : D pc = qc)
    (hCqc : C qc = pc * qc) (hD : Antitone D) (hslight : D ps < 2 * qs) {m : ℕ}
    (q : Fin m → ℝ) (p : ℝ) : ¬ IsSustainableConfig D C q p := by
  rintro ⟨⟨hnn, hsum, hprof⟩, hno⟩
  have hqc0 : 0 < qc := hqs.trans hqc
  have hpspc : ps < pc := by
    have := hmin qc hqc0 hqc.ne'
    rw [hCqc] at this
    exact lt_of_mul_lt_mul_right this hqc0.le
  -- an active firm at a price `p ≤ p*` must produce exactly `q*`, at price `p*`
  have hact : p ≤ ps → ∀ i, 0 < q i → q i = qs ∧ p = ps := by
    intro hp i hi
    have hqi : q i = qs := by
      by_contra hne
      have h1 := hmin (q i) hi hne
      have h2 := hprof i
      nlinarith
    refine ⟨hqi, ?_⟩
    have h2 := hprof i
    rw [hqi, hps] at h2
    have : ps ≤ p := le_of_mul_le_mul_right h2 hqs
    linarith
  have hpgt : ps < p := by
    by_contra hcon
    push Not at hcon
    have hDp : qc ≤ D p := hDpc ▸ hD (hcon.trans hpspc.le)
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra h
      push Not at h
      have : ∑ i, q i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith
    obtain ⟨hqi, hpps⟩ := hact hcon i hi
    have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    obtain ⟨j, hj, hqj⟩ : ∃ j ∈ Finset.univ.erase i, 0 < q j := by
      by_contra h
      push Not at h
      have : ∑ k ∈ Finset.univ.erase i, q k ≤ 0 := Finset.sum_nonpos h
      linarith
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hqj' := (hact hcon j hqj).1
    have hpair : q i + q j ≤ ∑ k, q k := by
      rw [← Finset.sum_pair hji.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => hnn k)
    rw [hpps] at hsum
    linarith
  set pe := (ps + min p pc) / 2
  have hmin1 : ps < min p pc := lt_min hpgt hpspc
  have hpe1 : ps < pe := by simp only [pe]; linarith
  have hpe2 : pe ≤ p := by simp only [pe]; linarith [min_le_left p pc]
  have hpe3 : pe ≤ pc := by simp only [pe]; linarith [min_le_right p pc]
  have hDpe : qs ≤ D pe := by linarith [hD hpe3]
  refine hno ⟨pe, qs, hpe2, hqs.le, hDpe, ?_⟩
  rw [hps]
  nlinarith

/-- The cost function of the Exercise 8.1 example: `C(q) = 1 + q²` for `q ≠ 0`, `C(0) = 0`
(average cost `1/q + q`, U-shaped with minimum `2` at `q = 1`). -/
noncomputable def ex81Cost (q : ℝ) : ℝ := if q = 0 then 0 else 1 + q ^ 2

/-- **Claim** (Tirole, §8.1.2, p. 310). Natural monopolies may not be sustainable: with
`C(q) = 1 + q²` (`q ≠ 0`) and demand `D(p) = 33/10 − p`, demand meets average cost at
`qᶜ = 5/4`, where one firm is cheaper than any two (`C(q₁ + q₂) ≤ C(q₁) + C(q₂)` when
`q₁ + q₂ = 5/4`), yet no industry configuration is sustainable. -/
theorem claim_8_1_h :
    (∀ q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ → q₁ + q₂ = 5 / 4 →
      ex81Cost (q₁ + q₂) ≤ ex81Cost q₁ + ex81Cost q₂) ∧
    ∀ (m : ℕ) (q : Fin m → ℝ) (p : ℝ),
      ¬ IsSustainableConfig (fun p => 33 / 10 - p) ex81Cost q p := by
  have hC : ∀ q : ℝ, 0 < q → ex81Cost q = 1 + q ^ 2 := fun q hq => by
    simp [ex81Cost, hq.ne']
  refine ⟨fun q₁ q₂ h₁ h₂ hs => ?_, fun m q p => ?_⟩
  · rw [hC _ (by linarith), hC _ h₁, hC _ h₂, hs]
    nlinarith [sq_nonneg (q₁ - q₂)]
  · refine exercise_8_1 (qs := 1) (ps := 2) (qc := 5 / 4) (pc := 41 / 20) one_pos ?_ ?_
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) q p
    · rw [hC 1 one_pos]; norm_num
    · intro x hx hne
      rw [hC x hx]
      have : 0 < (x - 1) ^ 2 := by
        have : x - 1 ≠ 0 := sub_ne_zero.2 hne
        positivity
      nlinarith
    · rw [hC _ (by norm_num)]; norm_num
    · intro a b hab
      simp only
      linarith

/-- Counterexample to Exercise 8.1 without "slightly to the right" (Tirole, p. 310 and
p. 352; corrections, item 5). Take `C(q) = 1 + q²` (`q ≠ 0`; most efficient scale `q* = 1`,
`p* = 2`) and demand `D(p) = 18 − 8p`, which meets average cost at `qᶜ = 4/3`, `pᶜ = 25/12`. All
hypotheses of `exercise_8_1` hold except `D(p*) < 2q*`, since `D(2) = 2 = 2q*`; and two firms
each producing `q* = 1` at `p* = 2` form a sustainable configuration. -/
theorem exercise_8_1_counterexample :
    (0 : ℝ) < 1 ∧ ex81Cost 1 = 2 * 1 ∧ (∀ q : ℝ, 0 < q → q ≠ 1 → 2 * q < ex81Cost q) ∧
    (1 : ℝ) < 4 / 3 ∧ (18 - 8 * (25 / 12 : ℝ)) = 4 / 3 ∧
    ex81Cost (4 / 3) = 25 / 12 * (4 / 3) ∧ Antitone (fun p : ℝ => 18 - 8 * p) ∧
    (18 - 8 * (2 : ℝ)) = 2 * 1 ∧
    IsSustainableConfig (fun p : ℝ => 18 - 8 * p) ex81Cost (fun _ : Fin 2 => (1 : ℝ)) 2 := by
  have hC : ∀ q : ℝ, 0 < q → ex81Cost q = 1 + q ^ 2 := fun q hq => by
    simp [ex81Cost, hq.ne']
  refine ⟨one_pos, by rw [hC 1 one_pos]; norm_num, fun q hq hne => ?_, by norm_num,
    by norm_num, by rw [hC _ (by norm_num)]; norm_num, fun a b hab => by simp only; linarith,
    by norm_num, ⟨⟨fun _ => zero_le_one, by norm_num, fun _ => ?_⟩, ?_⟩⟩
  · rw [hC q hq]
    have : 0 < (q - 1) ^ 2 := by
      have : q - 1 ≠ 0 := sub_ne_zero.2 hne
      positivity
    nlinarith
  · rw [hC 1 one_pos]; norm_num
  · rintro ⟨pe, qe, hpe, hqe0, -, hlt⟩
    rcases hqe0.lt_or_eq with hq | hq
    · rw [hC qe hq] at hlt
      nlinarith [sq_nonneg (qe - 1)]
    · rw [← hq] at hlt
      simp [ex81Cost] at hlt

/-! ### The price-then-quantity game and hit-and-run entry -/

/-- **Claim** (Tirole, §8.1.2, p. 310), the price-then-quantity game, payoff content of
"this is clearly an equilibrium": the active firm at `(pᶜ, qᶜ)` and every inactive firm earn
zero, and no firm can earn a positive profit by any price `p' ≤ pᶜ` and output
`0 ≤ q ≤ D(p')`; a firm pricing above `pᶜ` sells nothing when the market is served at `pᶜ`. -/
theorem claim_8_1_i (S : ContestSetting) :
    S.pc * S.D S.pc - fixedCost S.f S.c (S.D S.pc) = 0 ∧
    S.pc * 0 - fixedCost S.f S.c 0 = 0 ∧
    ∀ p' q, p' ≤ S.pc → 0 ≤ q → q ≤ S.D p' → p' * q - fixedCost S.f S.c q ≤ 0 := by
  refine ⟨claim_8_1_g_zero_profit S, by rw [fixedCost_zero]; ring, ?_⟩
  intro p' q h1 h2 h3
  linarith [S.no_entry h1 h2 h3]

/-- **Claim** (Tirole, §8.1.2, p. 310), hit-and-run entry: if the incumbent's (rigid) price
exceeds `pᶜ`, an entrant can undercut it strictly and, serving the whole demand at its price,
make a strictly positive profit; at `pᶜ` no undercutting is profitable. -/
theorem claim_8_1_j (S : ContestSetting) :
    (∀ p, S.pc < p → ∃ pe, pe < p ∧ fixedCost S.f S.c (S.D pe) < pe * S.D pe) ∧
    ∀ pe qe, pe ≤ S.pc → 0 ≤ qe → qe ≤ S.D pe → pe * qe ≤ fixedCost S.f S.c qe := by
  refine ⟨fun p hp => ?_, fun pe qe h1 h2 h3 => S.no_entry h1 h2 h3⟩
  by_cases hpm : p ≤ S.pm
  · refine ⟨(S.pc + p) / 2, by linarith, S.entrant_profit (S.above _ (by linarith) ?_)⟩
    linarith
  · push Not at hpm
    exact ⟨S.pm, hpm, S.entrant_profit S.viable⟩

/-- **Footnote 12** (Tirole, p. 310), the fixed-cost case of Brock–Scheinkman quantity
sustainability: at the allocation `(pᶜ, qᶜ)`, an entrant producing `qᵉ > 0` makes a strictly
negative profit at the market-clearing price `p'` for `qᶜ + qᵉ`. -/
theorem footnote_8_12 (S : ContestSetting) {qe p' : ℝ} (hqe : 0 < qe)
    (hclear : S.D p' = S.D S.pc + qe) : p' * qe - fixedCost S.f S.c qe < 0 := by
  have hp' : p' < S.pc := by
    by_contra h
    push Not at h
    linarith [S.D_anti h]
  linarith [claim_8_1_g_below S hp' hqe (by linarith [S.D_nonneg S.pc])]

/-! ### Exercise 8.2: `D(p) = 1 − p`, `c = 0`, `f = 3/16` -/

/-- The demand of Exercise 8.2, `D(p) = 1 − p` truncated at zero (Tirole, p. 352). -/
noncomputable def ex82Demand (p : ℝ) : ℝ := max (1 - p) 0

theorem ex82Demand_of_le {p : ℝ} (hp : p ≤ 1) : ex82Demand p = 1 - p :=
  max_eq_left (by linarith)

theorem ex82_gross_le (p : ℝ) : p * ex82Demand p ≤ 1 / 4 := by
  by_cases hp : p ≤ 1
  · rw [ex82Demand_of_le hp]
    nlinarith [sq_nonneg (p - 1 / 2)]
  · push Not at hp
    rw [ex82Demand, max_eq_right (by linarith)]
    norm_num

/-- The Exercise 8.2 market as a `ContestSetting`: `pᶜ = 1/4`, `pᵐ = 1/2`. -/
noncomputable def ex82Setting : ContestSetting where
  D := ex82Demand
  c := 0
  f := 3 / 16
  pc := 1 / 4
  pm := 1 / 2
  f_pos := by norm_num
  c_nonneg := le_rfl
  D_nonneg := fun _ => le_max_right _ _
  D_anti := fun _ _ hab => max_le_max (by linarith) le_rfl
  root := by rw [ex82Demand_of_le (by norm_num)]; norm_num
  least := by
    intro p hp
    rw [ex82Demand_of_le (by linarith), sub_zero]
    by_cases h0 : p ≤ 0
    · nlinarith
    · push Not at h0
      nlinarith
  viable := by rw [ex82Demand_of_le (by norm_num)]; norm_num
  above := by
    intro p h1 h2
    rw [ex82Demand_of_le (by linarith), sub_zero]
    nlinarith

/-- **Exercise 8.2(i)** (Tirole; answer p. 352). Two meanings of "natural monopoly" for
`D(p) = 1 − p`, `c = 0`, `f = 3/16`: (a) the socially efficient production pattern has one
firm, since any output split between two active firms costs more; (b) the maximal industry
gross profit is `Π̃ᵐ = max p(1 − p) = 1/4`, so with two active firms selling at a common price
at least one loses money. -/
theorem exercise_8_2_i :
    (∀ q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ →
      fixedCost (3 / 16) 0 (q₁ + q₂) < fixedCost (3 / 16) 0 q₁ + fixedCost (3 / 16) 0 q₂) ∧
    (∀ p, p * ex82Demand p ≤ 1 / 4) ∧ (1 / 2) * ex82Demand (1 / 2) = 1 / 4 ∧
    ∀ p q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ → q₁ + q₂ ≤ ex82Demand p →
      p * q₁ - fixedCost (3 / 16) 0 q₁ < 0 ∨ p * q₂ - fixedCost (3 / 16) 0 q₂ < 0 := by
  refine ⟨fun q₁ q₂ h₁ h₂ => ((claim_8_1_a (c := 0) (by norm_num)).2.2.2 q₁ q₂ h₁ h₂),
    ex82_gross_le, by rw [ex82Demand_of_le (by norm_num)]; norm_num, ?_⟩
  intro p q₁ q₂ h₁ h₂ hD
  rw [fixedCost_of_ne h₁.ne', fixedCost_of_ne h₂.ne']
  have htot : p * (q₁ + q₂) ≤ 1 / 4 := by
    by_cases hp : p ≤ 0
    · nlinarith
    · push Not at hp
      nlinarith [ex82_gross_le p, mul_le_mul_of_nonneg_left hD hp.le]
  by_contra h
  push Not at h
  nlinarith

/-- **Exercise 8.2(ii)** (Tirole; answer p. 353). The contestable outcome: the configuration
with one firm supplying `3/4` at `p = 1/4` is sustainable, every sustainable configuration has
price `1/4 = pᵐ/2` (`pᵐ = 1/2`, a monopoly price) and one active firm; welfare (net consumer
surplus plus profit, choke price `1`) is `wᶜ = (1 − 1/4)²/2 = 9/32`, below the social optimum
`w* = 1/2 − 3/16 = 5/16` at `p = c = 0`. -/
theorem exercise_8_2_ii :
    IsSustainableConfig ex82Demand (fixedCost (3 / 16) 0) (fun _ : Fin 1 => 3 / 4) (1 / 4) ∧
    (∀ (m : ℕ) (q : Fin m → ℝ) (p : ℝ),
      IsSustainableConfig ex82Demand (fixedCost (3 / 16) 0) q p →
        p = 1 / 4 ∧ ∃ i, q i = 3 / 4 ∧ ∀ j, j ≠ i → q j = 0) ∧
    TIO.Monopoly.IsMonopolyPrice ex82Demand (fixedCost (3 / 16) 0) (1 / 2) ∧
    (1 / 4 : ℝ) = (1 / 2) / 2 ∧
    contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 4) = 9 / 32 ∧
    (1 - 1 / 4 : ℝ) ^ 2 / 2 = 9 / 32 ∧
    contestWelfare ex82Demand 0 (3 / 16) 1 0 = 5 / 16 ∧ (9 / 32 : ℝ) < 5 / 16 := by
  have hD34 : ex82Demand (1 / 4) = 3 / 4 := by rw [ex82Demand_of_le (by norm_num)]; norm_num
  have hint : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∫ x in a..1, ex82Demand x = (1 - a) ^ 2 / 2 := by
    intro a ha0 ha1
    have hcongr : Set.EqOn ex82Demand (fun x => 1 - x) (Set.uIcc a 1) := by
      intro x hx
      rw [Set.uIcc_of_le ha1] at hx
      exact ex82Demand_of_le hx.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · have h := claim_8_1_g_sustainable ex82Setting (0 : Fin 1)
    have hq : singleConfig ex82Setting (0 : Fin 1) = fun _ => 3 / 4 := by
      funext j
      simp only [singleConfig, Fin.fin_one_eq_zero j, ite_true]
      exact hD34
    rw [hq] at h
    exact h
  · intro m q p h
    have := claim_8_1_g_unique ex82Setting q p h
    have hD : ex82Setting.D ex82Setting.pc = 3 / 4 := hD34
    rw [hD] at this
    exact this
  · refine ⟨by norm_num, fun p _ => ?_⟩
    unfold TIO.Monopoly.priceProfit
    rw [ex82Demand_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      fixedCost_of_ne (by norm_num : (1 - 1 / 2 : ℝ) ≠ 0)]
    by_cases hD0 : ex82Demand p = 0
    · rw [hD0, fixedCost_zero]
      norm_num
    · rw [fixedCost_of_ne hD0]
      nlinarith [ex82_gross_le p]
  · unfold contestWelfare
    rw [hint _ (by norm_num) (by norm_num), hD34]
    norm_num
  · unfold contestWelfare
    rw [hint _ le_rfl zero_le_one]
    norm_num

/-- **Exercise 8.2(ii)** (Tirole; answer p. 353), continuous time: a constant flow of
instantaneous welfare `w` discounted at rate `r > 0` is worth `W = ∫₀^∞ w e^{−rt} dt = w/r`;
in particular `Wᶜ = wᶜ/r = (9/32)/r`. -/
theorem exercise_8_2_ii_continuous_time {r : ℝ} (hr : 0 < r) (w : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), w * Real.exp (-r * t) = w / r := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp
  field_simp

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The war of attrition

Tirole, §8.1.3, pp. 311–314, with the Answer to Exercise 8.2(iii), pp. 352–353.

* `woaPayoff d m r`: the continuous-time war of attrition with pure strategies "exit at `T`"
  or "never", duopoly flow `d` (Tirole: `−f`), monopoly flow `m = Π̃ᵐ − f`; the closed forms
  are discounted flow integrals (`woaLose_eq_integral`, `woaWin_eq_integral`).
* `woaExpPayoff`, `woaMixedPayoff`: expected payoffs against a rival who exits at constant
  hazard `x`, computed as Lebesgue integrals over `(0, ∞)` (`woaExpPayoff_some`,
  `woaMixedPayoff_eq`). `claim_8_1_m`: exiting at constant hazard `x` is a symmetric
  equilibrium iff `x = r f/(Π̃ᵐ − f)`; at that hazard every strategy is worth `0`
  (`claim_8_1_m_indifferent`, `claim_8_1_m_mixed_deviation`), the marginal form of the
  indifference condition (`claim_8_1_m_marginal`, `claim_8_1_m_indifference`),
  memorylessness, footnote 13 (Mathlib's `expMeasure`).
* `claim_8_1_l` (the survivor stays), `claim_8_1_n` (free reentry), `footnote_8_14`
  (asymmetric equilibria), conclusions (1′)–(3′), `figure_8_2`.
* Welfare: `woaWelfare` and its closed form; rent dissipation (`claim_8_1_o`,
  `footnote_8_15`); welfare above Posner's (`claim_8_1_o_posner`); the comparison with
  contestability holds iff the deadweight loss of contestable pricing is at most `f`
  (`claim_8_1_o_contest`) and fails in general (`claim_8_1_o_contest_counterexample`).
* Whinston's exit biases (`claim_8_1_p`, `claim_8_1_q`, `footnote_8_16`) and tacit collusion
  (`claim_8_1_r`); Ghemawat–Nalebuff (`GNSetting`, `claim_8_1_t`, `footnote_8_18_*`);
  the decreasing static Nash capacity of footnote 20 (`footnote_8_20`).
* `exercise_8_2_iii`: `x = 3r`, `W = (5/28)/r < Wᶜ = (9/32)/r`.

Departures (corrections file): equilibrium is checked against all pure exit dates and all
randomisations (stationarity by memorylessness, not a full continuous-time subgame
formalism); the monopoly flow profit in the first Whinston example is `2v`, not `v`; the
welfare ranking against contestability needs a condition and is false in general;
Ghemawat–Nalebuff is proved as a Nash equilibrium in exit dates.
-/

namespace TIO.EntryAccommodationExit

/-! ## Exponential integrals -/

theorem woa_integrableOn_exp {a : ℝ} (ha : a < 0) (c A : ℝ) :
    MeasureTheory.IntegrableOn (fun t => A * Real.exp (a * t)) (Set.Ioi c) :=
  (integrableOn_exp_mul_Ioi ha c).const_mul A

theorem woa_integrableOn_two_exp {a b : ℝ} (ha : a < 0) (hb : b < 0) (c A B : ℝ) :
    MeasureTheory.IntegrableOn (fun t => A * Real.exp (a * t) + B * Real.exp (b * t))
      (Set.Ioi c) :=
  (woa_integrableOn_exp ha c A).add (woa_integrableOn_exp hb c B)

theorem woa_integral_exp {a : ℝ} (ha : a < 0) (c A : ℝ) :
    ∫ t in Set.Ioi c, A * Real.exp (a * t) = -A * Real.exp (a * c) / a := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi ha]
  ring

theorem woa_integral_two_exp {a b : ℝ} (ha : a < 0) (hb : b < 0) (c A B : ℝ) :
    ∫ t in Set.Ioi c, (A * Real.exp (a * t) + B * Real.exp (b * t)) =
      -A * Real.exp (a * c) / a - B * Real.exp (b * c) / b := by
  rw [MeasureTheory.integral_add (woa_integrableOn_exp ha c A) (woa_integrableOn_exp hb c B),
    woa_integral_exp ha, woa_integral_exp hb]
  ring

/-! ## The model -/

/-- Discounted payoff of the firm that exits at date `T` (if it is still in), while the rival
is still in, earning the duopoly flow profit `d` until `T` and nothing after (Tirole, §8.1.3,
p. 311): `∫₀ᵀ d e^{−rt} dt = d(1 − e^{−rT})/r` (`woaLose_eq_integral`). -/
noncomputable def woaLose (d r T : ℝ) : ℝ := d * (1 - Real.exp (-r * T)) / r

/-- Discounted payoff of the firm whose rival exits first, at date `τ`: the duopoly flow `d`
until `τ`, then the monopoly flow `m = Π̃ᵐ − f` forever (Tirole, §8.1.3, pp. 311–312):
`∫₀^τ d e^{−rt} dt + ∫_τ^∞ m e^{−rt} dt` (`woaWin_eq_integral`). -/
noncomputable def woaWin (d m r τ : ℝ) : ℝ :=
  d * (1 - Real.exp (-r * τ)) / r + m * Real.exp (-r * τ) / r

/-- **Model** (Tirole, §8.1.3, p. 311). The war of attrition between two firms with pure
strategies "exit at date `T` if the rival is still in" (`some T`, `T ≥ 0`) or "never exit"
(`none`). While both are in, each earns the duopoly flow profit `d` (Tirole: `d = −f`, Bertrand
pricing at marginal cost with fixed cost `f`); the survivor earns the monopoly flow profit
`m = Π̃ᵐ − f > 0` forever; a firm that drops out earns 0 and never returns; the interest rate
is `r`. `woaPayoff d m r s₁ s₂` is the discounted payoff of the firm playing `s₁` against
`s₂`. On a tie both firms leave. -/
noncomputable def woaPayoff (d m r : ℝ) : Option ℝ → Option ℝ → ℝ
  | some T, some τ => if τ < T then woaWin d m r τ else woaLose d r T
  | some T, none => woaLose d r T
  | none, some τ => woaWin d m r τ
  | none, none => d / r

theorem woaLose_eq_integral {r : ℝ} (hr : 0 < r) (d T : ℝ) :
    woaLose d r T = ∫ t in (0 : ℝ)..T, d * Real.exp (-r * t) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun t => -d / r * Real.exp (-r * t)) (d * Real.exp (-r * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (-d / r)
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  unfold woaLose
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

theorem woaWin_eq_integral {r : ℝ} (hr : 0 < r) (d m τ : ℝ) :
    woaWin d m r τ = (∫ t in (0 : ℝ)..τ, d * Real.exp (-r * t)) +
      ∫ t in Set.Ioi τ, m * Real.exp (-r * t) := by
  rw [← woaLose_eq_integral hr, woa_integral_exp (by linarith)]
  unfold woaWin woaLose
  field_simp

theorem woaPayoff_never_never_eq_integral {r : ℝ} (hr : 0 < r) (d m : ℝ) :
    woaPayoff d m r none none = ∫ t in Set.Ioi (0 : ℝ), d * Real.exp (-r * t) := by
  rw [woa_integral_exp (by linarith)]
  simp only [woaPayoff, mul_zero, Real.exp_zero]
  field_simp

/-! ## Payoffs against a rival who exits at a constant hazard rate -/

/-- Expected payoff of the pure strategy `s` against a rival whose exit date is exponentially
distributed with hazard `x` (density `x e^{−xτ}` on `τ > 0`; Tirole, §8.1.3, p. 312 and
footnote 13): `E_x[payoff(s, τ)] = ∫_{τ>0} payoff(s, τ) x e^{−xτ} dτ`. -/
noncomputable def woaExpPayoff (d m r x : ℝ) (s : Option ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), woaPayoff d m r s (some τ) * (x * Real.exp (-x * τ))

theorem woaWin_density {r : ℝ} (hr : 0 < r) (d m x τ : ℝ) :
    woaWin d m r τ * (x * Real.exp (-x * τ)) =
      x * d / r * Real.exp (-x * τ) + x * (m - d) / r * Real.exp (-(x + r) * τ) := by
  rw [show -(x + r) * τ = -r * τ + -x * τ by ring, Real.exp_add]
  unfold woaWin
  field_simp
  ring

/-- Against an exponential rival, "never exit" is worth `(d + m x/r)/(x + r)`. -/
theorem woaExpPayoff_never {d m r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    woaExpPayoff d m r x none = (d + m * x / r) / (x + r) := by
  unfold woaExpPayoff
  have h : (fun τ => woaPayoff d m r none (some τ) * (x * Real.exp (-x * τ))) =
      fun τ => x * d / r * Real.exp (-x * τ) + x * (m - d) / r * Real.exp (-(x + r) * τ) := by
    funext τ
    exact woaWin_density hr d m x τ
  rw [h, woa_integral_two_exp (by linarith) (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **Key identity** (Tirole, §8.1.3, p. 312). Against a rival who exits at constant hazard
`x`, the pure strategy "exit at `T ≥ 0`" is worth `(d + m x/r)/(x + r) · (1 − e^{−(x+r)T})`. -/
theorem woaExpPayoff_some {d m r x : ℝ} (hr : 0 < r) (hx : 0 < x) {T : ℝ} (hT : 0 ≤ T) :
    woaExpPayoff d m r x (some T) =
      (d + m * x / r) / (x + r) * (1 - Real.exp (-(x + r) * T)) := by
  unfold woaExpPayoff
  rcases hT.lt_or_eq with hT | hT
  · set F := fun τ => woaPayoff d m r (some T) (some τ) * (x * Real.exp (-x * τ)) with hF
    set G := fun τ => x * d / r * Real.exp (-x * τ) + x * (m - d) / r * Real.exp (-(x + r) * τ)
      with hG
    set H := fun τ => woaLose d r T * x * Real.exp (-x * τ) with hH
    have hFG : Set.EqOn F G (Set.Ioo 0 T) := by
      intro τ hτ
      simp only [hF, hG, woaPayoff, hτ.2, ↓reduceIte]
      exact woaWin_density hr d m x τ
    have hFH : Set.EqOn F H (Set.Ici T) := by
      intro τ hτ
      simp only [hF, hH, woaPayoff, not_lt.mpr (Set.mem_Ici.mp hτ), ↓reduceIte]
      ring
    have hU : Set.Ioo 0 T ∪ Set.Ici T = Set.Ioi 0 := Set.Ioo_union_Ici_eq_Ioi hT
    have hD : Disjoint (Set.Ioo 0 T) (Set.Ici T) :=
      Set.disjoint_left.mpr fun τ h1 h2 => absurd (Set.mem_Ici.mp h2) (not_le.mpr h1.2)
    have hGi : MeasureTheory.IntegrableOn G (Set.Ioi 0) :=
      woa_integrableOn_two_exp (by linarith) (by linarith) 0 _ _
    have hHi : MeasureTheory.IntegrableOn H (Set.Ioi 0) :=
      woa_integrableOn_exp (by linarith) 0 _
    have hsub : Set.Ici T ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hT
    have hFi1 : MeasureTheory.IntegrableOn F (Set.Ioo 0 T) :=
      (hGi.mono_set Set.Ioo_subset_Ioi_self).congr_fun hFG.symm measurableSet_Ioo
    have hFi2 : MeasureTheory.IntegrableOn F (Set.Ici T) :=
      (hHi.mono_set hsub).congr_fun hFH.symm measurableSet_Ici
    have hsplitF := MeasureTheory.setIntegral_union hD measurableSet_Ici hFi1 hFi2
    have hsplitG := MeasureTheory.setIntegral_union hD measurableSet_Ici
      (hGi.mono_set Set.Ioo_subset_Ioi_self) (hGi.mono_set hsub)
    rw [hU] at hsplitF hsplitG
    rw [hsplitF, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hFG,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ici hFH,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hG0 : ∫ τ in Set.Ioi 0, G τ = _ := woa_integral_two_exp (by linarith) (by linarith) 0
      (x * d / r) (x * (m - d) / r)
    have hGT : ∫ τ in Set.Ioi T, G τ = _ := woa_integral_two_exp (by linarith) (by linarith) T
      (x * d / r) (x * (m - d) / r)
    have hHT : ∫ τ in Set.Ioi T, H τ = _ := woa_integral_exp (by linarith) T (woaLose d r T * x)
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hGT] at hsplitG
    rw [hHT, show (∫ τ in Set.Ioo 0 T, G τ) = (∫ τ in Set.Ioi 0, G τ) -
      (-(x * d / r) * Real.exp (-x * T) / -x -
        x * (m - d) / r * Real.exp (-(x + r) * T) / -(x + r)) by linarith, hG0]
    simp only [mul_zero, Real.exp_zero]
    rw [show -(x + r) * T = -r * T + -x * T by ring, Real.exp_add]
    unfold woaLose
    field_simp
    ring
  · subst hT
    have h0 : Set.EqOn (fun τ => woaPayoff d m r (some 0) (some τ) * (x * Real.exp (-x * τ)))
        (fun _ => 0) (Set.Ioi 0) := by
      intro τ hτ
      simp only [woaPayoff, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hτ)), ↓reduceIte, woaLose,
        mul_zero, Real.exp_zero, sub_self, zero_div, zero_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h0]
    simp

/-- The value of the mixed strategy "exit at constant hazard `y`" (exit date `T` with density
`y e^{−yT}`) against a rival who exits at constant hazard `x`, the exit dates being
independent: the iterated expectation `∫_{T>0} E_x[payoff(T, τ)] y e^{−yT} dT`. -/
noncomputable def woaMixedPayoff (d m r x y : ℝ) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), woaExpPayoff d m r x (some T) * (y * Real.exp (-y * T))

theorem woaMixedPayoff_eq {d m r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    woaMixedPayoff d m r x y = (d + m * x / r) / (x + y + r) := by
  unfold woaMixedPayoff
  set K := (d + m * x / r) / (x + r) with hK
  have h : Set.EqOn (fun T => woaExpPayoff d m r x (some T) * (y * Real.exp (-y * T)))
      (fun T => K * y * Real.exp (-y * T) + -(K * y) * Real.exp (-(x + y + r) * T))
      (Set.Ioi 0) := by
    intro T hT
    simp only
    rw [woaExpPayoff_some hr hx (le_of_lt (Set.mem_Ioi.mp hT)),
      show -(x + y + r) * T = -(x + r) * T + -y * T by ring, Real.exp_add]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h,
    woa_integral_two_exp (by linarith) (by linarith)]
  simp only [mul_zero, Real.exp_zero, hK]
  field_simp
  ring

/-- The equilibrium hazard rate `x ≡ −d r/m`; with `d = −f`, `m = Π̃ᵐ − f` it is Tirole's
`x ≡ r f/(Π̃ᵐ − f)` (Tirole, §8.1.3, p. 312). -/
noncomputable def woaHazard (d m r : ℝ) : ℝ := -d * r / m

/-- A symmetric stationary equilibrium of the war of attrition (Tirole, §8.1.3, p. 312): each
firm, while both are in, exits at the constant hazard `x > 0`, and this mixed strategy is a
best reply to itself: no pure strategy (exit at any date `T ≥ 0`, or never) does better.
Mixed deviations are averages of pure ones (`claim_8_1_m_mixed_deviation`). -/
def IsWoaSymmetricEqm (d m r x : ℝ) : Prop :=
  0 < x ∧ (∀ T, 0 ≤ T → woaExpPayoff d m r x (some T) ≤ woaMixedPayoff d m r x x) ∧
    woaExpPayoff d m r x none ≤ woaMixedPayoff d m r x x

/-- The indifference coefficient vanishes exactly at the equilibrium hazard. -/
theorem woa_indiff_iff {d m r x : ℝ} (hm : 0 < m) (hr : 0 < r) :
    d + m * x / r = 0 ↔ x = woaHazard d m r := by
  unfold woaHazard
  constructor
  · intro h
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

theorem woaHazard_pos {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    0 < woaHazard d m r := by
  unfold woaHazard
  apply div_pos _ hm
  nlinarith

/-- **Claim** (Tirole, §8.1.3, p. 312), the indifference condition
`0 = −f dt + (x dt)[(Π̃ᵐ − f)/r] + 0`: with `d = −f` and `m = Π̃ᵐ − f > 0`, the flow cost of
staying `dt` longer equals the probability `x dt` of winning `m/r` exactly when
`x = r f/(Π̃ᵐ − f)`. -/
theorem claim_8_1_m_indifference {f prm r x : ℝ} (hm : 0 < prm - f) (hr : 0 < r) :
    -f + x * ((prm - f) / r) = 0 ↔ x = r * f / (prm - f) := by
  have h := woa_indiff_iff (d := -f) (x := x) hm hr
  unfold woaHazard at h
  rw [show -f + x * ((prm - f) / r) = -f + (prm - f) * x / r by ring,
    show r * f / (prm - f) = - -f * r / (prm - f) by ring]
  exact h

/-- **Claim** (Tirole, §8.1.3, p. 312), the marginal form of the indifference condition: the
derivative in `T > 0` of the value of "exit at `T`" against a rival exiting at hazard `x` is
`(d + x m/r) e^{−(x+r)T}`: staying `dt` longer costs `d dt` and wins `m/r` with probability
`x dt`, weighted by the survival-and-discount factor `e^{−(x+r)T}`. -/
theorem claim_8_1_m_marginal {d m r x : ℝ} (hr : 0 < r) (hx : 0 < x) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => woaExpPayoff d m r x (some T))
      ((d + m * x / r) * Real.exp (-(x + r) * T)) T := by
  have hev : (fun T => woaExpPayoff d m r x (some T)) =ᶠ[nhds T]
      fun T => (d + m * x / r) / (x + r) * (1 - Real.exp (-(x + r) * T)) := by
    filter_upwards [Ioi_mem_nhds hT] with u hu
    exact woaExpPayoff_some hr hx (le_of_lt hu)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h := ((((hasDerivAt_id' T).const_mul (-(x + r))).exp).const_sub 1).const_mul
    ((d + m * x / r) / (x + r))
  convert h using 1
  have : x + r ≠ 0 := by linarith
  field_simp

/-- **Claim** (Tirole, §8.1.3, p. 312). The symmetric equilibrium of the war of attrition.
With duopoly flow loss `d < 0` and monopoly flow profit `m > 0`, exiting at the constant hazard
`x` is a symmetric equilibrium if and only if `x = −d r/m` (Tirole: `x ≡ r f/(Π̃ᵐ − f)`). At
that hazard each firm is indifferent at every date: every pure strategy, including never
exiting, and the equilibrium strategy itself, is worth exactly `0`. -/
theorem claim_8_1_m {d m r x : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaSymmetricEqm d m r x ↔ x = woaHazard d m r := by
  constructor
  · rintro ⟨hx, hT, hN⟩
    rw [woaMixedPayoff_eq hr hx hx] at hT hN
    rw [woaExpPayoff_never hr hx] at hN
    have h0 := hT 0 le_rfl
    rw [woaExpPayoff_some hr hx le_rfl] at h0
    simp only [mul_zero, Real.exp_zero, sub_self, mul_zero] at h0
    rw [← woa_indiff_iff hm hr]
    set K := d + m * x / r
    have h1 : 0 ≤ K := by
      by_contra hneg
      push Not at hneg
      have : K / (x + x + r) < 0 := div_neg_of_neg_of_pos hneg (by linarith)
      linarith
    rcases h1.lt_or_eq with h1 | h1
    · exfalso
      have : K / (x + x + r) < K / (x + r) :=
        div_lt_div_of_pos_left h1 (by linarith) (by linarith)
      linarith
    · exact h1.symm
  · intro hx
    have hxpos : 0 < x := hx ▸ woaHazard_pos hd hm hr
    have hK : d + m * x / r = 0 := (woa_indiff_iff hm hr).mpr hx
    refine ⟨hxpos, fun T hT => ?_, ?_⟩
    · rw [woaMixedPayoff_eq hr hxpos hxpos, woaExpPayoff_some hr hxpos hT, hK]
      simp
    · rw [woaMixedPayoff_eq hr hxpos hxpos, woaExpPayoff_never hr hxpos, hK]
      simp

/-- **Claim** (Tirole, §8.1.3, p. 312), indifference: at the equilibrium hazard every pure
strategy and the equilibrium strategy are worth `0`, the value of dropping out. -/
theorem claim_8_1_m_indifferent {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    (∀ T, 0 ≤ T → woaExpPayoff d m r (woaHazard d m r) (some T) = 0) ∧
    woaExpPayoff d m r (woaHazard d m r) none = 0 ∧
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 := by
  have hx := woaHazard_pos hd hm hr
  have hK : d + m * woaHazard d m r / r = 0 := (woa_indiff_iff hm hr).mpr rfl
  refine ⟨fun T hT => ?_, ?_, ?_⟩
  · rw [woaExpPayoff_some hr hx hT, hK]
    simp
  · rw [woaExpPayoff_never hr hx, hK]
    simp
  · rw [woaMixedPayoff_eq hr hx hx, hK]
    simp

/-- **Claim** (Tirole, §8.1.3, p. 312), mixed deviations: against the equilibrium hazard, any
randomisation `μ` over exit dates `T ≥ 0` (any measure on `ℝ` carried by `[0, ∞)`) is also
worth `0`, so no mixed strategy beats the equilibrium. -/
theorem claim_8_1_m_mixed_deviation {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r)
    (μ : MeasureTheory.Measure ℝ) (hμ : ∀ᵐ T ∂μ, 0 ≤ T) :
    ∫ T, woaExpPayoff d m r (woaHazard d m r) (some T) ∂μ = 0 := by
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [hμ] with T hT
  exact (claim_8_1_m_indifferent hd hm hr).1 T hT

/-- **Footnote 13** (Tirole, p. 312). The cumulative probability that a firm drops out before
`t ≥ 0`, conditional on the other not dropping out, is `1 − e^{−xt}`: Mathlib's exponential
distribution `expMeasure x` has this CDF, and its density on `τ ≥ 0` is the `x e^{−xτ}` used in
`woaExpPayoff`; equivalently `∫_{(0,t]} x e^{−xτ} dτ = 1 − e^{−xt}`. -/
theorem footnote_8_13 {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure x) t = 1 - Real.exp (-x * t) ∧
    (∀ τ, 0 ≤ τ →
      ProbabilityTheory.exponentialPDF x τ = ENNReal.ofReal (x * Real.exp (-x * τ))) ∧
    ∫ τ in Set.Ioc 0 t, x * Real.exp (-x * τ) = 1 - Real.exp (-x * t) := by
  refine ⟨?_, fun τ hτ => ?_, ?_⟩
  · rw [ProbabilityTheory.cdf_expMeasure_eq hx]
    simp only [ht, ↓reduceIte, neg_mul]
  · rw [ProbabilityTheory.exponentialPDF_of_nonneg hτ, neg_mul]
  · rw [← intervalIntegral.integral_of_le ht]
    have hderiv : ∀ u ∈ Set.uIcc 0 t,
        HasDerivAt (fun u => -Real.exp (-x * u)) (x * Real.exp (-x * u)) u := by
      intro u _
      have h := (((hasDerivAt_id' u).const_mul (-x)).exp).neg
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring

/-- The survival function of `expMeasure x`: `P(τ > t) = e^{−xt}` for `t ≥ 0`. -/
theorem woa_expMeasure_Ioi {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure x).real (Set.Ioi t) = Real.exp (-x * t) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hx
  rw [← Set.compl_Iic, MeasureTheory.probReal_compl_eq_one_sub measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hx]
  simp only [ht, ↓reduceIte, neg_mul]
  ring

/-- **Claim** (Tirole, §8.1.3, p. 312), stationarity: the exponential exit date is memoryless,
`P(τ > t + s | τ > t) = P(τ > s)`, so conditional on both firms being in at any date `t` the
continuation game is the game at date 0 and the continuation value is again `0`. -/
theorem claim_8_1_m_memoryless {x : ℝ} (hx : 0 < x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (ProbabilityTheory.expMeasure x).real (Set.Ioi (t + s)) /
        (ProbabilityTheory.expMeasure x).real (Set.Ioi t) =
      (ProbabilityTheory.expMeasure x).real (Set.Ioi s) := by
  rw [woa_expMeasure_Ioi hx (add_nonneg ht hs), woa_expMeasure_Ioi hx ht,
    woa_expMeasure_Ioi hx hs, show -x * (t + s) = -x * t + -x * s by ring, Real.exp_add]
  field_simp

/-- **Claim** (Tirole, §8.1.3, p. 312), the survivor stays forever: a monopolist earning the
flow `m > 0` gets `∫₀ᵀ m e^{−rt} dt < m/r = ∫₀^∞ m e^{−rt} dt` from exiting at any date `T`,
so never exiting is strictly optimal (whether or not costless reentry is allowed). -/
theorem claim_8_1_l {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, m * Real.exp (-r * t) < ∫ t in Set.Ioi (0 : ℝ), m * Real.exp (-r * t) := by
  rw [← woaLose_eq_integral hr, woa_integral_exp (by linarith)]
  unfold woaLose
  simp only [mul_zero, Real.exp_zero]
  have := Real.exp_pos (-r * T)
  rw [neg_mul, mul_one, neg_div_neg_eq]
  exact div_lt_div_of_pos_right (by nlinarith [Real.exp_pos (-(r * T))]) hr

/-- Pure-strategy Nash equilibrium of the war of attrition (`woaPayoff`): no firm gains by
switching to any exit date `T ≥ 0` or to never exiting. -/
def IsWoaPureNash (d m r : ℝ) (s₁ s₂ : Option ℝ) : Prop :=
  (∀ T, 0 ≤ T → woaPayoff d m r (some T) s₂ ≤ woaPayoff d m r s₁ s₂) ∧
    woaPayoff d m r none s₂ ≤ woaPayoff d m r s₁ s₂ ∧
    (∀ T, 0 ≤ T → woaPayoff d m r (some T) s₁ ≤ woaPayoff d m r s₂ s₁) ∧
    woaPayoff d m r none s₁ ≤ woaPayoff d m r s₂ s₁

theorem woaLose_nonpos {d r : ℝ} (hd : d < 0) (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T) :
    woaLose d r T ≤ 0 := by
  unfold woaLose
  have : Real.exp (-r * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  apply div_nonpos_of_nonpos_of_nonneg _ hr.le
  nlinarith

/-- **Footnote 14** (Tirole, p. 312). Asymmetric equilibria: firm 1 never exits and firm 2
exits at once is an equilibrium (firm 1 earns `m/r > 0`, firm 2 earns `0`), and so is the
profile with the names switched. Since the symmetric equilibrium gives both firms `0`
(`claim_8_1_m_indifferent`), the equilibrium is not unique. -/
theorem footnote_8_14 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaPureNash d m r none (some 0) ∧ IsWoaPureNash d m r (some 0) none ∧
    woaPayoff d m r none (some 0) = m / r ∧ woaPayoff d m r (some 0) none = 0 ∧
    woaPayoff d m r none (some 0) ≠
      woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) := by
  have hwin : woaWin d m r 0 = m / r := by
    unfold woaWin
    simp
  have hlose0 : woaLose d r 0 = 0 := by
    unfold woaLose
    simp
  have h1 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) (some 0) ≤ m / r := by
    intro T _
    simp only [woaPayoff]
    split_ifs
    · rw [hwin]
    · have : T = 0 := by linarith
      rw [this, hlose0]
      positivity
  have h2 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) none ≤ 0 := fun T hT =>
    woaLose_nonpos hd hr hT
  have h3 : woaPayoff d m r none none ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd.le hr.le
  have e1 : woaPayoff d m r none (some 0) = m / r := hwin
  have e2 : woaPayoff d m r (some 0) none = 0 := hlose0
  have k1 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) (some 0) ≤ woaPayoff d m r none (some 0) :=
    fun T hT => by rw [e1]; exact h1 T hT
  have k2 : ∀ T, 0 ≤ T → woaPayoff d m r (some T) none ≤ woaPayoff d m r (some 0) none :=
    fun T hT => by rw [e2]; exact h2 T hT
  have k3 : woaPayoff d m r none none ≤ woaPayoff d m r (some 0) none := by rw [e2]; exact h3
  refine ⟨⟨k1, le_rfl, k2, k3⟩, ⟨k2, k3, k1, le_rfl⟩, e1, e2, ?_⟩
  rw [e1, (claim_8_1_m_indifferent hd hm hr).2.2]
  positivity

/-- **Claim** (Tirole, §8.1.3, p. 312), free reentry: in the symmetric equilibrium the value of
being in the market is `0`, the value of being out, and every strategy of a firm facing the
equilibrium hazard is worth `0`; so reentering is never strictly profitable and the
equilibrium is consistent with free (costless) reentry. -/
theorem claim_8_1_n {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    IsWoaSymmetricEqm d m r (woaHazard d m r) ∧
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 ∧
    (∀ T, 0 ≤ T → woaExpPayoff d m r (woaHazard d m r) (some T) ≤ 0) ∧
    woaExpPayoff d m r (woaHazard d m r) none ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := claim_8_1_m_indifferent hd hm hr
  exact ⟨(claim_8_1_m hd hm hr).mpr rfl, h3, fun T hT => (h1 T hT).le, h2.le⟩

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (1′): with independent exponential exit
dates of hazard `x > 0`, both firms are still in at date `t ≥ 0` with probability
`e^{−2xt} > 0` (a random duopoly phase; the first exit is Poisson with parameter `2x`, as in
the Answer to Exercise 8.2(iii)), and this probability tends to `0` (eventually one exits). -/
theorem claim_8_1_n_conclusion_1 {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    ((ProbabilityTheory.expMeasure x).prod (ProbabilityTheory.expMeasure x)).real
        {p : ℝ × ℝ | t < min p.1 p.2} = Real.exp (-(2 * x) * t) ∧
    0 < Real.exp (-(2 * x) * t) ∧
    Filter.Tendsto (fun u => Real.exp (-(2 * x) * u)) Filter.atTop (nhds 0) := by
  have hset : {p : ℝ × ℝ | t < min p.1 p.2} = Set.Ioi t ×ˢ Set.Ioi t := by
    ext p
    simp [lt_min_iff]
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hx
  refine ⟨?_, Real.exp_pos _, ?_⟩
  · rw [hset, MeasureTheory.measureReal_def, MeasureTheory.Measure.prod_prod,
      ENNReal.toReal_mul, ← MeasureTheory.measureReal_def, woa_expMeasure_Ioi hx ht,
      ← Real.exp_add]
    ring_nf
  · exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (2′): no ex ante rents (the equilibrium
value is `0`), but ex post profits: the winner's value at the date of victory is `m/r > 0`,
while the loser's realised payoff from exiting at `T > 0` is negative. -/
theorem claim_8_1_n_conclusion_2 {d m r : ℝ} (hd : d < 0) (hm : 0 < m) (hr : 0 < r) :
    woaMixedPayoff d m r (woaHazard d m r) (woaHazard d m r) = 0 ∧
    woaWin d m r 0 = m / r ∧ 0 < m / r ∧ ∀ T, 0 < T → woaLose d r T < 0 := by
  refine ⟨(claim_8_1_m_indifferent hd hm hr).2.2, by unfold woaWin; simp, by positivity,
    fun T hT => ?_⟩
  unfold woaLose
  have : Real.exp (-r * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  apply div_neg_of_neg_of_pos _ hr
  nlinarith

/-- The price path of the war of attrition (Tirole, §8.1.3, p. 312): marginal cost `c` while
both firms are in (Bertrand), the monopoly price `pᵐ` from the first exit date `τ` on. -/
noncomputable def woaPrice (c pm τ t : ℝ) : ℝ := if t < τ then c else pm

/-- **Figure 8.2** (Tirole, p. 312), price dynamics in natural monopoly: under contestability
the price is constant at `pᶜ`; in the war of attrition it is `c < pᶜ` before the first exit
and jumps to `pᵐ > pᶜ` at the (random) first exit date `τ`. -/
theorem figure_8_2 (S : ContestSetting) (τ : ℝ) :
    (∀ t, t < τ → woaPrice S.c S.pm τ t = S.c ∧ S.c < S.pc) ∧
    (∀ t, τ ≤ t → woaPrice S.c S.pm τ t = S.pm ∧ S.pc < S.pm) := by
  refine ⟨fun t ht => ⟨by simp [woaPrice, ht], S.c_lt_pc⟩,
    fun t ht => ⟨by simp [woaPrice, not_lt.mpr ht], S.pc_lt_pm⟩⟩

/-! ## Welfare -/

/-- Expected discounted welfare of the war of attrition (Tirole, Answer to Exercise 8.2(iii),
p. 353): instantaneous welfare `w₂` while both firms are in (probability `e^{−2xt}`) and `w₁`
once one is left: `W = ∫₀^∞ [e^{−2xt} w₂ + (1 − e^{−2xt}) w₁] e^{−rt} dt`. -/
noncomputable def woaWelfare (x r w₁ w₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (Real.exp (-(2 * x) * t) * w₂ + (1 - Real.exp (-(2 * x) * t)) * w₁) * Real.exp (-r * t)

/-- The integral in closed form: `W = (2x/(2x + r)) w₁/r + (r/(2x + r)) w₂/r` (Tirole,
p. 353), a weighted average of `w₁/r` and `w₂/r`. -/
theorem woaWelfare_eq {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (w₁ w₂ : ℝ) :
    woaWelfare x r w₁ w₂ = 2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r) := by
  unfold woaWelfare
  have h : (fun t => (Real.exp (-(2 * x) * t) * w₂ + (1 - Real.exp (-(2 * x) * t)) * w₁) *
      Real.exp (-r * t)) =
      fun t => w₁ * Real.exp (-r * t) + (w₂ - w₁) * Real.exp (-(2 * x + r) * t) := by
    funext t
    rw [show -(2 * x + r) * t = -(2 * x) * t + -r * t by ring, Real.exp_add]
    ring
  rw [h, woa_integral_two_exp (by linarith) (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  have : 2 * x + r ≠ 0 := by linarith
  field_simp
  ring

theorem woaWelfare_lt_one {x r w₁ w₂ : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hw : w₂ < w₁) :
    woaWelfare x r w₁ w₂ < w₁ / r := by
  rw [woaWelfare_eq hx hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w₁ / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      r / (2 * x + r) * (w₁ / r - w₂ / r) := by linear_combination (-(w₁ / r)) * hAB
  have := mul_pos (div_pos hr h) (sub_pos.mpr (div_lt_div_of_pos_right hw hr))
  linarith

theorem woaWelfare_lt_two {x r w₁ w₂ : ℝ} (hx : 0 < x) (hr : 0 < r) (hw : w₁ < w₂) :
    woaWelfare x r w₁ w₂ < w₂ / r := by
  rw [woaWelfare_eq hx.le hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w₂ / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      2 * x / (2 * x + r) * (w₂ / r - w₁ / r) := by linear_combination (-(w₂ / r)) * hAB
  have := mul_pos (div_pos (by linarith : (0 : ℝ) < 2 * x) h)
    (sub_pos.mpr (div_lt_div_of_pos_right hw hr))
  linarith

theorem woaWelfare_le {x r w₁ w₂ w : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h₁ : w₁ ≤ w)
    (h₂ : w₂ ≤ w) : woaWelfare x r w₁ w₂ ≤ w / r := by
  rw [woaWelfare_eq hx hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      2 * x / (2 * x + r) * (w / r - w₁ / r) + r / (2 * x + r) * (w / r - w₂ / r) := by
    linear_combination (-(w / r)) * hAB
  have := mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) h.le)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right h₁ hr.le))
  have := mul_nonneg (div_nonneg hr.le h.le)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right h₂ hr.le))
  linarith

theorem woaWelfare_lt {x r w₁ w₂ w : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h₁ : w₁ ≤ w)
    (h₂ : w₂ < w) : woaWelfare x r w₁ w₂ < w / r := by
  rw [woaWelfare_eq hx hr]
  have h : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have key : w / r - (2 * x / (2 * x + r) * (w₁ / r) + r / (2 * x + r) * (w₂ / r)) =
      2 * x / (2 * x + r) * (w / r - w₁ / r) + r / (2 * x + r) * (w / r - w₂ / r) := by
    linear_combination (-(w / r)) * hAB
  have := mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) h.le)
    (sub_nonneg.mpr (div_le_div_of_nonneg_right h₁ hr.le))
  have := mul_pos (div_pos hr h) (sub_pos.mpr (div_lt_div_of_pos_right h₂ hr))
  linarith

/-- The war of attrition in the fixed-cost example `S` (Tirole, §8.1.3, pp. 311–313): fixed
cost `f`, Bertrand pricing at `c` in duopoly (`d = −f`), the monopoly price `pᵐ` afterwards
(`m = (pᵐ − c)D(pᵐ) − f`), equilibrium hazard `x = r f/m`; instantaneous welfare (net
consumer surplus with choke price `B`, plus profits) is `w₂ = ∫_c^B D − 2f` with two firms
and `w₁ = ∫_{pᵐ}^B D + (pᵐ − c)D(pᵐ) − f` with one. -/
noncomputable def woaSettingWelfare (S : ContestSetting) (B r : ℝ) : ℝ :=
  woaWelfare (woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r) r
    (contestWelfare S.D S.c S.f B S.pm) (contestWelfare S.D S.c (2 * S.f) B S.c)

theorem woaSetting_m_pos (S : ContestSetting) : 0 < (S.pm - S.c) * S.D S.pm - S.f := by
  linarith [S.viable]

theorem woaSetting_hazard_pos (S : ContestSetting) {r : ℝ} (hr : 0 < r) :
    0 < woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r :=
  woaHazard_pos (by linarith [S.f_pos]) (woaSetting_m_pos S) hr

theorem woa_rent_dissipation_alg {x r m f a b : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxm : x * m = f * r) :
    2 * x / (2 * x + r) * ((a + m) / r) + r / (2 * x + r) * ((b - 2 * f) / r) =
      2 * x / (2 * x + r) * (a / r) + r / (2 * x + r) * (b / r) := by
  have h : 2 * x + r ≠ 0 := by linarith
  field_simp
  linear_combination 2 * hxm

/-- **Claim** (Tirole, §8.1.3, p. 313), welfare versus rent seeking: in the war of attrition
the expected profits are fully dissipated, so expected welfare is the expected discounted
consumer surplus, `W = (2x/(2x + r)) CS(pᵐ)/r + (r/(2x + r)) CS(c)/r`, and it strictly exceeds
Posner's rent-seeking welfare `CS(pᵐ)/r` (monopoly pricing at each instant, the monopoly profit
wasted). -/
theorem claim_8_1_o_posner (S : ContestSetting) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    woaSettingWelfare S B r =
      2 * woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r /
          (2 * woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r + r) *
          ((∫ p in S.pm..B, S.D p) / r) +
        r / (2 * woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r + r) *
          ((∫ p in S.c..B, S.D p) / r) ∧
    (∫ p in S.pm..B, S.D p) / r < woaSettingWelfare S B r := by
  set m := (S.pm - S.c) * S.D S.pm - S.f with hm
  set x := woaHazard (-S.f) m r with hx
  have hxpos : 0 < x := woaSetting_hazard_pos S hr
  have hm0 : 0 < m := woaSetting_m_pos S
  have hxm : x * m = S.f * r := by
    rw [hx]
    unfold woaHazard
    field_simp
  have heq : woaSettingWelfare S B r =
      2 * x / (2 * x + r) * ((∫ p in S.pm..B, S.D p) / r) +
        r / (2 * x + r) * ((∫ p in S.c..B, S.D p) / r) := by
    unfold woaSettingWelfare
    rw [← hm, ← hx, woaWelfare_eq hxpos.le hr]
    unfold contestWelfare
    rw [← hm, sub_self, zero_mul, zero_sub, ← sub_eq_add_neg]
    exact woa_rent_dissipation_alg hr hxpos.le hxm
  refine ⟨heq, ?_⟩
  have hcpm : S.c ≤ S.pm := le_of_lt (lt_trans S.c_lt_pc S.pc_lt_pm)
  have hsplit : (∫ p in S.c..B, S.D p) = (∫ p in S.c..S.pm, S.D p) + ∫ p in S.pm..B, S.D p :=
    (intervalIntegral.integral_add_adjacent_intervals S.D_anti.intervalIntegrable
      S.D_anti.intervalIntegrable).symm
  have hge := integral_antitone_ge S.D_anti hcpm
  have hpos : 0 < ∫ p in S.c..S.pm, S.D p := by linarith [S.viable, S.f_pos]
  rw [heq, hsplit]
  have h2 : 0 < 2 * x + r := by linarith
  have hAB : 2 * x / (2 * x + r) + r / (2 * x + r) = 1 := by field_simp
  have := mul_pos (div_pos hr h2) (div_pos hpos hr)
  have key : 2 * x / (2 * x + r) * ((∫ p in S.pm..B, S.D p) / r) +
      r / (2 * x + r) * (((∫ p in S.c..S.pm, S.D p) + ∫ p in S.pm..B, S.D p) / r) -
      (∫ p in S.pm..B, S.D p) / r =
      r / (2 * x + r) * ((∫ p in S.c..S.pm, S.D p) / r) := by
    linear_combination ((∫ p in S.pm..B, S.D p) / r) * hAB
  linarith

/-- **Claim** (Tirole, §8.1.3, pp. 312–313), welfare versus contestability, corrected. With one
firm the war of attrition's instantaneous welfare `w₁` (monopoly price) never exceeds the
contestable `wᶜ`; with two firms `w₂ ≤ wᶜ` holds exactly when `∫_c^{pᶜ} D ≤ 2f` (the
deadweight loss of contestable pricing is at most `f`). Under that condition the war of
attrition yields `W ≤ Wᶜ = wᶜ/r`, strictly if the inequality is strict. Without it the
printed claim fails (`claim_8_1_o_contest_counterexample`). -/
theorem claim_8_1_o_contest (S : ContestSetting) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    contestWelfare S.D S.c S.f B S.pm ≤ contestWelfare S.D S.c S.f B S.pc ∧
    (contestWelfare S.D S.c (2 * S.f) B S.c ≤ contestWelfare S.D S.c S.f B S.pc ↔
      (∫ p in S.c..S.pc, S.D p) ≤ 2 * S.f) ∧
    ((∫ p in S.c..S.pc, S.D p) ≤ 2 * S.f →
      woaSettingWelfare S B r ≤ contestWelfare S.D S.c S.f B S.pc / r) ∧
    ((∫ p in S.c..S.pc, S.D p) < 2 * S.f →
      woaSettingWelfare S B r < contestWelfare S.D S.c S.f B S.pc / r) := by
  have h1 := claim_8_1_g_efficient S B (p := S.pm) S.viable.le
  have hdiff : contestWelfare S.D S.c (2 * S.f) B S.c - contestWelfare S.D S.c S.f B S.pc =
      (∫ p in S.c..S.pc, S.D p) - 2 * S.f := by
    unfold contestWelfare
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := S.pc)
      S.D_anti.intervalIntegrable S.D_anti.intervalIntegrable, S.root]
    ring
  have hx := woaSetting_hazard_pos S hr
  refine ⟨h1, ⟨fun h => by linarith, fun h => by linarith⟩, fun h => ?_, fun h => ?_⟩
  · exact woaWelfare_le hx.le hr h1 (by linarith)
  · exact woaWelfare_lt hx.le hr h1 (by linarith)

/-! ### A market in which the war of attrition beats contestability -/

/-- A convex-kinked demand with choke price `10` (cost `c = 0`, fixed cost `f = 1`): `4/5` up
to `p = 1`, then `6/5 − 2p/5` to `p = 2`, `3/5 − p/10` to `p = 4`, flat at `1/5` to `p = 10`,
and `0` beyond. -/
noncomputable def woaCxDemand (p : ℝ) : ℝ :=
  if p ≤ 10 then max (min (4 / 5) (max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p))) (1 / 5)
  else 0

theorem woaCxDemand_one {p : ℝ} (hp : p ≤ 1) : woaCxDemand p = 4 / 5 := by
  have h1 : min (4 / 5) (max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p)) = (4 / 5 : ℝ) :=
    min_eq_left (le_max_of_le_left (by linarith))
  simp only [woaCxDemand, show p ≤ 10 by linarith, ↓reduceIte, h1]
  norm_num

theorem woaCxDemand_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    woaCxDemand p = 6 / 5 - 2 / 5 * p := by
  have h1 : max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p) = 6 / 5 - 2 / 5 * p :=
    max_eq_left (by linarith)
  have h2 : min (4 / 5) (6 / 5 - 2 / 5 * p) = 6 / 5 - 2 / 5 * p := min_eq_right (by linarith)
  have h3 : max (6 / 5 - 2 / 5 * p) (1 / 5) = 6 / 5 - 2 / 5 * p := max_eq_left (by linarith)
  simp only [woaCxDemand, show p ≤ 10 by linarith, ↓reduceIte, h1, h2, h3]

theorem woaCxDemand_three {p : ℝ} (hp1 : 2 ≤ p) (hp2 : p ≤ 4) :
    woaCxDemand p = 3 / 5 - 1 / 10 * p := by
  have h1 : max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p :=
    max_eq_right (by linarith)
  have h2 : min (4 / 5) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p := min_eq_right (by linarith)
  have h3 : max (3 / 5 - 1 / 10 * p) (1 / 5) = 3 / 5 - 1 / 10 * p := max_eq_left (by linarith)
  simp only [woaCxDemand, show p ≤ 10 by linarith, ↓reduceIte, h1, h2, h3]

theorem woaCxDemand_four {p : ℝ} (hp1 : 4 ≤ p) (hp2 : p ≤ 10) : woaCxDemand p = 1 / 5 := by
  have h1 : max (6 / 5 - 2 / 5 * p) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p :=
    max_eq_right (by linarith)
  have h2 : min (4 / 5) (3 / 5 - 1 / 10 * p) = 3 / 5 - 1 / 10 * p := min_eq_right (by linarith)
  have h3 : max (3 / 5 - 1 / 10 * p) (1 / 5) = 1 / 5 := max_eq_right (by linarith)
  simp only [woaCxDemand, hp2, ↓reduceIte, h1, h2, h3]

theorem woaCxDemand_anti : Antitone woaCxDemand := by
  intro a b hab
  by_cases hb : b ≤ 10
  · simp only [woaCxDemand, hb, show a ≤ 10 by linarith, ↓reduceIte]
    exact max_le_max (min_le_min le_rfl (max_le_max (by linarith) (by linarith))) le_rfl
  · have hb0 : woaCxDemand b = 0 := by simp [woaCxDemand, hb]
    rw [hb0]
    unfold woaCxDemand
    split_ifs
    · exact le_trans (by norm_num) (le_max_right _ _)
    · exact le_rfl

theorem woaCxDemand_profit_lt {p : ℝ} (hp : p < 5) : (p - 0) * woaCxDemand p < 1 := by
  rw [sub_zero]
  rcases le_total p 1 with h1 | h1
  · rw [woaCxDemand_one h1]
    linarith
  rcases le_total p 2 with h2 | h2
  · rw [woaCxDemand_two h1 h2]
    nlinarith [sq_nonneg (p - 3 / 2)]
  rcases le_total p 4 with h4 | h4
  · rw [woaCxDemand_three h2 h4]
    nlinarith [sq_nonneg (p - 3)]
  · rw [woaCxDemand_four h4 (by linarith)]
    linarith

/-- The counterexample market as a `ContestSetting`: `pᶜ = 5`, `pᵐ = 10` (`Π̃ᵐ = 2`). -/
noncomputable def woaCxSetting : ContestSetting where
  D := woaCxDemand
  c := 0
  f := 1
  pc := 5
  pm := 10
  f_pos := one_pos
  c_nonneg := le_rfl
  D_nonneg := fun p => by
    unfold woaCxDemand
    split_ifs
    · exact le_trans (by norm_num) (le_max_right _ _)
    · exact le_rfl
  D_anti := woaCxDemand_anti
  root := by rw [woaCxDemand_four (by norm_num) (by norm_num)]; norm_num
  least := fun _ hp => woaCxDemand_profit_lt hp
  viable := by rw [woaCxDemand_four (by norm_num) (by norm_num)]; norm_num
  above := by
    intro p h1 h2
    rw [woaCxDemand_four (by linarith) h2]
    linarith

theorem woa_integral_affine {D : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (h : ∀ p, a ≤ p → p ≤ b → D p = α + β * p) :
    ∫ p in a..b, D p = α * (b - a) + β * (b ^ 2 - a ^ 2) / 2 := by
  have hcongr : Set.EqOn D (fun p => α + β * p) (Set.uIcc a b) := by
    intro p hp
    rw [Set.uIcc_of_le hab] at hp
    exact h p hp.1 hp.2
  have hβ : IntervalIntegrable (fun p : ℝ => β * p) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
    intervalIntegrable_const hβ,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

theorem woaCxDemand_integral_zero_ten : ∫ p in (0 : ℝ)..10, woaCxDemand p = 16 / 5 := by
  have hI : ∀ a b : ℝ, IntervalIntegrable woaCxDemand MeasureTheory.volume a b :=
    fun _ _ => woaCxDemand_anti.intervalIntegrable
  have i1 : ∫ p in (0 : ℝ)..1, woaCxDemand p = 4 / 5 := by
    rw [woa_integral_affine (α := 4 / 5) (β := 0) (by norm_num)
      (fun p _ hp => by rw [woaCxDemand_one hp]; ring)]
    norm_num
  have i2 : ∫ p in (1 : ℝ)..2, woaCxDemand p = 3 / 5 := by
    rw [woa_integral_affine (α := 6 / 5) (β := -(2 / 5)) (by norm_num)
      (fun p hp1 hp2 => by rw [woaCxDemand_two hp1 hp2]; ring)]
    norm_num
  have i3 : ∫ p in (2 : ℝ)..4, woaCxDemand p = 3 / 5 := by
    rw [woa_integral_affine (α := 3 / 5) (β := -(1 / 10)) (by norm_num)
      (fun p hp1 hp2 => by rw [woaCxDemand_three hp1 hp2]; ring)]
    norm_num
  have i4 : ∫ p in (4 : ℝ)..10, woaCxDemand p = 6 / 5 := by
    rw [woa_integral_affine (α := 1 / 5) (β := 0) (by norm_num)
      (fun p hp1 hp2 => by rw [woaCxDemand_four hp1 hp2]; ring)]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 4) (hI 4 10),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 2) (hI 2 4),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 1) (hI 1 2), i1, i2, i3, i4]
  norm_num

theorem woaCxDemand_integral_five_ten : ∫ p in (5 : ℝ)..10, woaCxDemand p = 1 := by
  rw [woa_integral_affine (α := 1 / 5) (β := 0) (by norm_num)
    (fun p hp1 hp2 => by rw [woaCxDemand_four (by linarith) hp2]; ring)]
  norm_num

/-- **Claim** (Tirole, §8.1.3, pp. 312–313), counterexample to "welfare is lower than under
contestability". In `woaCxSetting` (`c = 0`, `f = 1`, choke price `10`, `pᶜ = 5`, monopoly
price `pᵐ = 10` with `Π̃ᵐ = 2`) the contestable welfare is `wᶜ = 1`, the war of attrition has
`w₁ = 1`, `w₂ = 6/5` and equilibrium hazard `x = r`, and `W = (16/15)/r > Wᶜ = 1/r`. Here
`∫₀^{pᶜ} D = 16/5 − 1 > 2f`, so the deadweight loss of contestable pricing exceeds `f`. -/
theorem claim_8_1_o_contest_counterexample {r : ℝ} (hr : 0 < r) :
    (∀ p, p * woaCxDemand p ≤ 10 * woaCxDemand 10) ∧
    contestWelfare woaCxDemand 0 1 10 5 = 1 ∧ contestWelfare woaCxDemand 0 1 10 10 = 1 ∧
    contestWelfare woaCxDemand 0 (2 * 1) 10 0 = 6 / 5 ∧
    woaHazard (-1) ((10 - 0) * woaCxDemand 10 - 1) r = r ∧
    woaSettingWelfare woaCxSetting 10 r = 16 / 15 / r ∧
    contestWelfare woaCxDemand 0 1 10 5 / r < woaSettingWelfare woaCxSetting 10 r := by
  have hD10 : woaCxDemand 10 = 1 / 5 := woaCxDemand_four (by norm_num) le_rfl
  have hD5 : woaCxDemand 5 = 1 / 5 := woaCxDemand_four (by norm_num) (by norm_num)
  have hc : contestWelfare woaCxDemand 0 1 10 5 = 1 := by
    unfold contestWelfare
    rw [woaCxDemand_integral_five_ten, hD5]
    norm_num
  have h1 : contestWelfare woaCxDemand 0 1 10 10 = 1 := by
    unfold contestWelfare
    rw [hD10]
    simp only [intervalIntegral.integral_same]
    norm_num
  have h2 : contestWelfare woaCxDemand 0 (2 * 1) 10 0 = 6 / 5 := by
    unfold contestWelfare
    rw [woaCxDemand_integral_zero_ten]
    norm_num
  have hx : woaHazard (-1) ((10 - 0) * woaCxDemand 10 - 1) r = r := by
    unfold woaHazard
    rw [hD10]
    ring
  have hW : woaSettingWelfare woaCxSetting 10 r = 16 / 15 / r := by
    change woaWelfare (woaHazard (-1) ((10 - 0) * woaCxDemand 10 - 1) r) r
      (contestWelfare woaCxDemand 0 1 10 10) (contestWelfare woaCxDemand 0 (2 * 1) 10 0) = _
    rw [hx, h1, h2, woaWelfare_eq hr.le hr]
    field_simp
    ring
  refine ⟨fun p => ?_, hc, h1, h2, hx, hW, ?_⟩
  · rw [hD10]
    by_cases hp : p ≤ 10
    · rcases lt_or_ge p 4 with h4 | h4
      · linarith [woaCxDemand_profit_lt (p := p) (by linarith)]
      · rw [woaCxDemand_four h4 hp]
        linarith
    · simp only [woaCxDemand, hp, ↓reduceIte]
      norm_num
  · rw [hc, hW]
    exact div_lt_div_of_pos_right (by norm_num) hr

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (3′) "welfare is lower than under
contestability", as printed for every fixed-cost market: false (`woaCxSetting`, `r = 1`). -/
theorem claim_8_1_o_contest_printed_false :
    ¬ ∀ (S : ContestSetting) (B r : ℝ), 0 < r →
      woaSettingWelfare S B r ≤ contestWelfare S.D S.c S.f B S.pc / r := by
  intro h
  have h1 := h woaCxSetting 10 1 one_pos
  have h2 := (claim_8_1_o_contest_counterexample (r := 1) one_pos).2.2.2.2.2.2
  exact absurd h1 (not_le.mpr h2)

/-- **Claim** (Tirole, §8.1.3, p. 312), conclusion (3′): the price is first competitive (`c`)
and then the monopoly price, while the contestable price `pᶜ` lies strictly between
(`figure_8_2`); the monopoly phase never beats the contestable allocation
(`w₁ ≤ wᶜ`); the duopoly phase duplicates the fixed cost. -/
theorem claim_8_1_n_conclusion_3 (S : ContestSetting) (B : ℝ) :
    S.c < S.pc ∧ S.pc < S.pm ∧
    contestWelfare S.D S.c S.f B S.pm ≤ contestWelfare S.D S.c S.f B S.pc ∧
    contestWelfare S.D S.c (2 * S.f) B S.c = contestWelfare S.D S.c S.f B S.c - S.f := by
  refine ⟨S.c_lt_pc, S.pc_lt_pm, claim_8_1_g_efficient S B S.viable.le, ?_⟩
  unfold contestWelfare
  ring

theorem woa_ex82_integral {a : ℝ} (ha : a ≤ 1) :
    ∫ p in a..1, ex82Demand p = (1 - a) ^ 2 / 2 := by
  rw [woa_integral_affine (α := 1) (β := -1) ha
    (fun p _ hp => by rw [ex82Demand_of_le hp]; ring)]
  ring

/-- **Exercise 8.2(iii)** (Tirole, p. 312; answer pp. 352–353). For `C(q) = f = 3/16`,
`D(p) = 1 − p`: the monopoly flow profit is `Π̃ᵐ = max p(1 − p) = 1/4`; the symmetric
equilibrium of the war of attrition has exit hazard `x = 3r`, from the indifference
`x(1/4 − 3/16)/r = 3/16`; instantaneous welfare is `w₂ = 1/2 − 2(3/16) = 1/8` with two firms
and `w₁ = 1/8 + (1/4 − 3/16) = 3/16` with one; the duopoly ends at Poisson rate `2x`
(`claim_8_1_n_conclusion_1`), and expected intertemporal welfare is
`W = ∫₀^∞ [e^{−2xt} w₂ + (1 − e^{−2xt}) w₁] e^{−rt} dt = (2x/(2x + r)) w₁/r + (r/(2x + r)) w₂/r
= (5/28)/r < Wᶜ = (9/32)/r` (`exercise_8_2_ii`); indeed `w₁, w₂ < wᶜ = 9/32`. -/
theorem exercise_8_2_iii {r : ℝ} (hr : 0 < r) :
    (∀ p, p * ex82Demand p ≤ 1 / 4) ∧ (1 / 2) * ex82Demand (1 / 2) = 1 / 4 ∧
    (∀ x, IsWoaSymmetricEqm (-(3 / 16)) (1 / 4 - 3 / 16) r x ↔ x = 3 * r) ∧
    3 * r * ((1 / 4 - 3 / 16) / r) = 3 / 16 ∧
    contestWelfare ex82Demand 0 (2 * (3 / 16)) 1 0 = 1 / 8 ∧
    contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 2) = 3 / 16 ∧
    woaWelfare (3 * r) r (3 / 16) (1 / 8) =
      2 * (3 * r) / (2 * (3 * r) + r) * (3 / 16 / r) + r / (2 * (3 * r) + r) * (1 / 8 / r) ∧
    woaWelfare (3 * r) r (3 / 16) (1 / 8) = 5 / 28 / r ∧
    woaSettingWelfare ex82Setting 1 r = 5 / 28 / r ∧
    contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 4) / r = 9 / 32 / r ∧
    5 / 28 / r < 9 / 32 / r ∧ (1 / 8 : ℝ) < 9 / 32 ∧ (3 / 16 : ℝ) < 9 / 32 := by
  have hhalf : ex82Demand (1 / 2) = 1 / 2 := by rw [ex82Demand_of_le (by norm_num)]; norm_num
  have hhaz : woaHazard (-(3 / 16)) (1 / 4 - 3 / 16) r = 3 * r := by
    unfold woaHazard
    ring
  have hw2 : contestWelfare ex82Demand 0 (2 * (3 / 16)) 1 0 = 1 / 8 := by
    unfold contestWelfare
    rw [woa_ex82_integral (by norm_num)]
    norm_num
  have hw1 : contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 2) = 3 / 16 := by
    unfold contestWelfare
    rw [woa_ex82_integral (by norm_num), hhalf]
    norm_num
  have hwc : contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 4) = 9 / 32 := by
    unfold contestWelfare
    rw [woa_ex82_integral (by norm_num), ex82Demand_of_le (by norm_num)]
    norm_num
  have hW : woaWelfare (3 * r) r (3 / 16) (1 / 8) = 5 / 28 / r := by
    rw [woaWelfare_eq (by linarith) hr]
    field_simp
    ring
  refine ⟨ex82_gross_le, by rw [hhalf]; norm_num, fun x => ?_, by field_simp; ring, hw2, hw1,
    woaWelfare_eq (by linarith) hr _ _, hW, ?_, by rw [hwc], ?_, by norm_num, by norm_num⟩
  · rw [claim_8_1_m (by norm_num) (by norm_num) hr, hhaz]
  · change woaWelfare (woaHazard (-(3 / 16)) ((1 / 2 - 0) * ex82Demand (1 / 2) - 3 / 16) r) r
      (contestWelfare ex82Demand 0 (3 / 16) 1 (1 / 2))
      (contestWelfare ex82Demand 0 (2 * (3 / 16)) 1 0) = _
    rw [hhalf, show ((1 / 2 - 0) * (1 / 2) - 3 / 16 : ℝ) = 1 / 4 - 3 / 16 by norm_num, hhaz,
      hw1, hw2, hW]
  · exact div_lt_div_of_pos_right (by norm_num) hr

/-! ## Rent dissipation -/

/-- **Footnote 15** (Tirole, p. 313). In the war of attrition the expenditure on obtaining the
monopoly position is the duopoly losses: with both firms exiting at the equilibrium hazard
`x = r f/m`, the expected discounted industry losses before the first exit,
`∫₀^∞ e^{−2xt}(2f)e^{−rt} dt`, equal the expected discounted value of the prize,
`∫₀^∞ 2x e^{−2xτ} e^{−rτ}(m/r) dτ`; both are `2f/(2x + r)`. -/
theorem footnote_8_15 {f m r x : ℝ} (hf : 0 < f) (hm : 0 < m) (hr : 0 < r)
    (hx : x = woaHazard (-f) m r) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * x) * t) * (2 * f) * Real.exp (-r * t) =
      2 * f / (2 * x + r) ∧
    ∫ τ in Set.Ioi (0 : ℝ), 2 * x * Real.exp (-(2 * x) * τ) * (Real.exp (-r * τ) * (m / r)) =
      2 * f / (2 * x + r) := by
  have hxpos : 0 < x := hx ▸ woaHazard_pos (by linarith) hm hr
  have hxm : x * m = f * r := by
    rw [hx]
    unfold woaHazard
    field_simp
  have e : ∀ t : ℝ, Real.exp (-(2 * x) * t) * Real.exp (-r * t) =
      Real.exp (-(2 * x + r) * t) := by
    intro t
    rw [← Real.exp_add]
    ring_nf
  have h1 : (fun t => Real.exp (-(2 * x) * t) * (2 * f) * Real.exp (-r * t)) =
      fun t => 2 * f * Real.exp (-(2 * x + r) * t) := by
    funext t
    rw [← e t]
    ring
  have h2 : (fun τ => 2 * x * Real.exp (-(2 * x) * τ) * (Real.exp (-r * τ) * (m / r))) =
      fun τ => 2 * x * m / r * Real.exp (-(2 * x + r) * τ) := by
    funext τ
    rw [← e τ]
    ring
  have h3 : 0 < 2 * x + r := by linarith
  rw [h1, h2, woa_integral_exp (by linarith), woa_integral_exp (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  refine ⟨by field_simp, ?_⟩
  field_simp
  linear_combination hxm

/-- **Claim** (Tirole, §8.1.3, p. 313), rent dissipation: both the contestable allocation and
the war-of-attrition equilibrium drive industry profit to zero: the contestable firm earns
`(pᶜ − c)D(pᶜ) − f = 0`, and in the war of attrition each firm's equilibrium value, hence
expected industry profit, is `0`. -/
theorem claim_8_1_o (S : ContestSetting) {r : ℝ} (hr : 0 < r) :
    (S.pc - S.c) * S.D S.pc - S.f = 0 ∧
    2 * woaMixedPayoff (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r
      (woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r)
      (woaHazard (-S.f) ((S.pm - S.c) * S.D S.pm - S.f) r) = 0 := by
  refine ⟨by rw [S.root]; ring, ?_⟩
  rw [(claim_8_1_m_indifferent (by linarith [S.f_pos]) (woaSetting_m_pos S) hr).2.2]
  ring

/-! ## Whinston's exit biases -/

/-- Whinston's example (Tirole, §8.1.3, p. 313): two consumers with unit demands and
valuations `v₁`, `v₂`, marginal cost `c = 0`; the number of buyers at price `p`. -/
noncomputable def whinstonBuyers (v₁ v₂ p : ℝ) : ℝ :=
  (if p ≤ v₁ then 1 else 0) + (if p ≤ v₂ then 1 else 0)

/-- Social welfare per unit of time gross of fixed cost, `w(p)`, in Whinston's example: the
valuations of the consumers who buy at price `p` (`c = 0`; Tirole, p. 313). -/
noncomputable def whinstonWelfare (v₁ v₂ p : ℝ) : ℝ :=
  (if p ≤ v₁ then v₁ else 0) + (if p ≤ v₂ then v₂ else 0)

/-- **Claim** (Tirole, §8.1.3, p. 313), the business-stealing effect. With equal valuations
`v > 0` the monopolist charges `v`, sells to both consumers (flow profit `Π̃ᵐ = 2v`; the book
prints `v`, `claim_8_1_p_printed`) and introduces no distortion: `w(c) − w(pᵐ) = 0 < f`. A
single firm is socially optimal at every date, and the war of attrition, which keeps two firms
for a while, has strictly lower welfare than one firm forever: too little exit. -/
theorem claim_8_1_p {v f r : ℝ} (hv : 0 < v) (hf : 0 < f) (hr : 0 < r) :
    (∀ p, p * whinstonBuyers v v p ≤ v * whinstonBuyers v v v) ∧
    v * whinstonBuyers v v v = 2 * v ∧
    whinstonWelfare v v 0 - whinstonWelfare v v v = 0 ∧
    whinstonWelfare v v 0 - whinstonWelfare v v v < f ∧
    whinstonWelfare v v 0 - 2 * f < whinstonWelfare v v v - f ∧
    ∀ x, 0 ≤ x → woaWelfare x r (whinstonWelfare v v v - f) (whinstonWelfare v v 0 - 2 * f) <
      (whinstonWelfare v v v - f) / r := by
  have hb : whinstonBuyers v v v = 2 := by simp [whinstonBuyers]; norm_num
  have hw0 : whinstonWelfare v v 0 = 2 * v := by simp [whinstonWelfare, hv.le]; ring
  have hwv : whinstonWelfare v v v = 2 * v := by simp [whinstonWelfare]; ring
  refine ⟨fun p => ?_, by rw [hb]; ring, by rw [hw0, hwv]; ring, by rw [hw0, hwv]; linarith,
    by rw [hw0, hwv]; linarith, fun x hx => woaWelfare_lt_one hx hr (by rw [hw0, hwv]; linarith)⟩
  rw [hb]
  by_cases hp : p ≤ v
  · simp only [whinstonBuyers, hp, ↓reduceIte]
    linarith
  · simp only [whinstonBuyers, hp, ↓reduceIte]
    linarith

/-- **Claim** (Tirole, §8.1.3, p. 313), as printed: "the flow monopoly profit is then
`Π̃ᵐ = v`" is false for two unit-demand consumers of valuation `v > 0`: it is `2v`. -/
theorem claim_8_1_p_printed {v : ℝ} (hv : 0 < v) : v * whinstonBuyers v v v ≠ v := by
  simp only [whinstonBuyers, le_refl, ↓reduceIte]
  intro h
  linarith

/-- **Claim** (Tirole, §8.1.3, p. 313), imperfect appropriability of consumer surplus. With
`0 < v₁` and `v₂ > 2v₁` the monopolist charges `v₂` (flow profit `v₂ > 2v₁`, the revenue from
charging `v₁`); `w(c) − w(pᵐ) = (v₁ + v₂) − v₂ = v₁`; if `f < v₁` competition is valuable
(`w(c) − 2f > w(pᵐ) − f`), so there is socially too much exit: keeping both firms forever
beats the war of attrition (a second-best planner prevents any exit). -/
theorem claim_8_1_q {v₁ v₂ f r : ℝ} (hv₁ : 0 < v₁) (h12 : 2 * v₁ < v₂) (hfv : f < v₁)
    (hr : 0 < r) :
    (∀ p, p * whinstonBuyers v₁ v₂ p ≤ v₂ * whinstonBuyers v₁ v₂ v₂) ∧
    v₂ * whinstonBuyers v₁ v₂ v₂ = v₂ ∧ v₁ * whinstonBuyers v₁ v₂ v₁ = 2 * v₁ ∧
    whinstonWelfare v₁ v₂ 0 - whinstonWelfare v₁ v₂ v₂ = v₁ ∧
    whinstonWelfare v₁ v₂ v₂ - f < whinstonWelfare v₁ v₂ 0 - 2 * f ∧
    ∀ x, 0 < x →
      woaWelfare x r (whinstonWelfare v₁ v₂ v₂ - f) (whinstonWelfare v₁ v₂ 0 - 2 * f) <
        (whinstonWelfare v₁ v₂ 0 - 2 * f) / r := by
  have hlt : ¬ v₂ ≤ v₁ := by linarith
  have hb2 : whinstonBuyers v₁ v₂ v₂ = 1 := by simp [whinstonBuyers, hlt]
  have hb1 : whinstonBuyers v₁ v₂ v₁ = 2 := by
    simp [whinstonBuyers, show v₁ ≤ v₂ by linarith]
    norm_num
  have hw0 : whinstonWelfare v₁ v₂ 0 = v₁ + v₂ := by
    simp [whinstonWelfare, hv₁.le, show (0 : ℝ) ≤ v₂ by linarith]
  have hw2 : whinstonWelfare v₁ v₂ v₂ = v₂ := by simp [whinstonWelfare, hlt]
  refine ⟨fun p => ?_, by rw [hb2]; ring, by rw [hb1]; ring, by rw [hw0, hw2]; ring,
    by rw [hw0, hw2]; linarith, fun x hx => woaWelfare_lt_two hx hr (by rw [hw0, hw2]; linarith)⟩
  rw [hb2]
  by_cases hp1 : p ≤ v₁
  · simp only [whinstonBuyers, hp1, show p ≤ v₂ by linarith, ↓reduceIte]
    linarith
  · by_cases hp2 : p ≤ v₂
    · simp only [whinstonBuyers, hp1, hp2, ↓reduceIte]
      linarith
    · simp only [whinstonBuyers, hp1, hp2, ↓reduceIte]
      linarith

/-- **Footnote 16** (Tirole, p. 313). In the second example `Π̃ᵐ = v₂ > 2v₁ > 2f` (using
`f < v₁`); with Bertrand competition the duopoly price is the marginal cost `0`, at which each
active firm makes `−f < 0` whatever it sells, while a monopolist makes `v₂ − f > 0`: `f > 0`
makes the market a natural monopoly. -/
theorem footnote_8_16 {v₁ v₂ f : ℝ} (h12 : 2 * v₁ < v₂) (hf : 0 < f) (hfv : f < v₁) :
    2 * v₁ < v₂ ∧ 2 * f < 2 * v₁ ∧ (∀ q : ℝ, 0 * q - f < 0) ∧ 0 < v₂ - f := by
  refine ⟨h12, by linarith, fun q => by linarith, by linarith⟩

/-- Expected duration of the duopoly phase when both firms exit at hazard `x > 0`:
`∫₀^∞ e^{−2xt} dt = 1/(2x)`. -/
theorem woa_duopoly_duration {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * x) * t) = 1 / (2 * x) := by
  have h := woa_integral_exp (a := -(2 * x)) (by linarith) 0 1
  simp only [one_mul, mul_zero, Real.exp_zero] at h
  rw [h]
  field_simp

/-- **Claim** (Tirole, §8.1.3, p. 313), tacit collusion. If the duopolists collude on `pᵐ`, each
earns `Π̃ᵐ/2 − f < 0` while both are in; the symmetric equilibrium hazard `x'` solves
`(f − Π̃ᵐ/2) = x'(Π̃ᵐ − f)/r`, i.e. `x' = r(f − Π̃ᵐ/2)/(Π̃ᵐ − f) < x = r f/(Π̃ᵐ − f)`: firms exit
more slowly and the duopoly phase, whose expected length is `1/(2x')`, lasts longer — although a
single firm is socially better (the price is `pᵐ` either way and a second firm only
duplicates `f`): too little exit. -/
theorem claim_8_1_r {f prm r : ℝ} (hprm : 0 < prm) (hcol : prm / 2 < f) (hfm : f < prm)
    (hr : 0 < r) :
    (∀ x, IsWoaSymmetricEqm (prm / 2 - f) (prm - f) r x ↔
      x = r * (f - prm / 2) / (prm - f)) ∧
    f - prm / 2 = r * (f - prm / 2) / (prm - f) * (prm - f) / r ∧
    r * (f - prm / 2) / (prm - f) < r * f / (prm - f) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * (r * f / (prm - f))) * t) <
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * (r * (f - prm / 2) / (prm - f))) * t) ∧
    prm - 2 * f < prm - f := by
  have hm : 0 < prm - f := by linarith
  have hx' : 0 < r * (f - prm / 2) / (prm - f) := div_pos (mul_pos hr (by linarith)) hm
  have hlt : r * (f - prm / 2) / (prm - f) < r * f / (prm - f) :=
    div_lt_div_of_pos_right (by nlinarith) hm
  refine ⟨fun x => ?_, by field_simp, hlt, ?_, by linarith⟩
  · rw [claim_8_1_m (by linarith) hm hr]
    unfold woaHazard
    constructor <;> intro h <;> rw [h] <;> ring
  · rw [woa_duopoly_duration (lt_trans hx' hlt), woa_duopoly_duration hx']
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-! ## Ghemawat–Nalebuff: exit in a declining industry (footnote 18) -/

/-- The Ghemawat–Nalebuff model of footnote 18 (Tirole, p. 314): inverse demand `P(K, t)` at
industry capacity `K` and date `t`, strictly decreasing in `K` and in `t` (a declining
industry) and continuous in `t`; maintenance-cum-production cost `c` per unit of capacity;
capacities `K₁ > K₂ > 0`, exit lumpy (capacity jumps to `0`); interest rate `r > 0`. The dates
`t₁`, `t₂` solve `P(Kᵢ, tᵢ*) = c` and `tHat ≥ 0` solves `P(K₁ + K₂, t̂) = c`. -/
structure GNSetting where
  /-- Inverse demand `P(K, t)`. -/
  P : ℝ → ℝ → ℝ
  /-- Unit cost of capacity. -/
  c : ℝ
  /-- Capacity of the big firm. -/
  K₁ : ℝ
  /-- Capacity of the small firm. -/
  K₂ : ℝ
  /-- Interest rate. -/
  r : ℝ
  /-- `t₁*`: the big firm's monopoly break-even date. -/
  t₁ : ℝ
  /-- `t₂*`: the small firm's monopoly break-even date. -/
  t₂ : ℝ
  /-- The duopoly break-even date. -/
  tHat : ℝ
  K₂_pos : 0 < K₂
  K₂_lt_K₁ : K₂ < K₁
  r_pos : 0 < r
  anti_K : ∀ t, StrictAnti fun K => P K t
  anti_t : ∀ K, StrictAnti (P K)
  cont_t : ∀ K, Continuous (P K)
  def_t₁ : P K₁ t₁ = c
  def_t₂ : P K₂ t₂ = c
  def_tHat : P (K₁ + K₂) tHat = c
  tHat_nonneg : 0 ≤ tHat

/-- Discounted payoff of a firm that exits at `s` while its rival exits at `s'`: the duopoly
flow `duo` until the first exit, then the monopoly flow `mono` until its own exit. -/
noncomputable def gnPayoff (duo mono : ℝ → ℝ) (r s s' : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..min s s', duo t * Real.exp (-r * t)) +
    ∫ t in min s s'..s, mono t * Real.exp (-r * t)

/-- An example: `P(K, t) = 10 − K − t`, `c = 0`, `K₁ = 2`, `K₂ = 1`: `t₁* = 8`, `t₂* = 9`,
`t̂ = 7`. -/
noncomputable def gnExample : GNSetting where
  P := fun K t => 10 - K - t
  c := 0
  K₁ := 2
  K₂ := 1
  r := 1
  t₁ := 8
  t₂ := 9
  tHat := 7
  K₂_pos := one_pos
  K₂_lt_K₁ := by norm_num
  r_pos := one_pos
  anti_K := fun t a b hab => by simp only; linarith
  anti_t := fun K a b hab => by simp only; linarith
  cont_t := fun K => by fun_prop
  def_t₁ := by norm_num
  def_t₂ := by norm_num
  def_tHat := by norm_num
  tHat_nonneg := by norm_num

theorem gn_integral_le {g : ℝ → ℝ} (hg : Continuous g) {u a s : ℝ} (hus : u ≤ s)
    (hpos : ∀ t, u ≤ t → t ≤ a → 0 ≤ g t) (hneg : ∀ t, a ≤ t → g t ≤ 0) :
    ∫ t in u..s, g t ≤ ∫ t in u..a, g t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  rcases le_total a s with has | hsa
  · have : ∫ t in a..s, g t ≤ ∫ _ in a..s, (0 : ℝ) :=
      intervalIntegral.integral_mono_on has (hg.intervalIntegrable _ _) intervalIntegrable_const
        (fun t ht => hneg t ht.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at this
    linarith
  · rw [intervalIntegral.integral_symm s a]
    have : 0 ≤ ∫ t in s..a, g t :=
      intervalIntegral.integral_nonneg hsa (fun t ht => hpos t (le_trans hus ht.1) ht.2)
    linarith

namespace GNSetting

variable (S : GNSetting)

theorem K₁_pos : 0 < S.K₁ := lt_trans S.K₂_pos S.K₂_lt_K₁

/-- **Footnote 18** (Tirole, p. 314): if `K₁ > K₂` then `t₁* < t₂*` (the big firm would exit
earlier in a monopoly situation), and the duopoly break-even date comes first, `t̂ < t₁*`. -/
theorem footnote_8_18_order : S.t₁ < S.t₂ ∧ S.tHat < S.t₁ := by
  constructor
  · have h : S.P S.K₁ S.t₂ < S.P S.K₂ S.t₂ := S.anti_K S.t₂ S.K₂_lt_K₁
    rw [S.def_t₂, ← S.def_t₁] at h
    by_contra hc
    push Not at hc
    have := (S.anti_t S.K₁).antitone hc
    linarith
  · have h : S.P (S.K₁ + S.K₂) S.t₁ < S.P S.K₁ S.t₁ :=
      S.anti_K S.t₁ (by linarith [S.K₂_pos])
    rw [S.def_t₁, ← S.def_tHat] at h
    by_contra hc
    push Not at hc
    have := (S.anti_t (S.K₁ + S.K₂)).antitone hc
    linarith

/-- **Footnote 18** (Tirole, p. 314), the hint: after `t₁*` exiting is a dominant strategy for
the big firm: its flow profit `[P(K₁ + K, t) − c]K₁` is negative whatever capacity `K ≥ 0` the
rival keeps. -/
theorem footnote_8_18_dominant {t K : ℝ} (ht : S.t₁ < t) (hK : 0 ≤ K) :
    (S.P (S.K₁ + K) t - S.c) * S.K₁ < 0 := by
  have h1 : S.P (S.K₁ + K) t ≤ S.P S.K₁ t := (S.anti_K t).antitone (by linarith)
  have h2 : S.P S.K₁ t < S.P S.K₁ S.t₁ := S.anti_t S.K₁ ht
  rw [S.def_t₁] at h2
  exact mul_neg_of_neg_of_pos (by linarith) S.K₁_pos

/-- Firm `i`'s duopoly flow profit `[P(K₁ + K₂, t) − c]Kᵢ`. -/
def duoFlow (K : ℝ) (t : ℝ) : ℝ := (S.P (S.K₁ + S.K₂) t - S.c) * K

/-- A firm's monopoly flow profit `[P(K, t) − c]K`. -/
def monoFlow (K : ℝ) (t : ℝ) : ℝ := (S.P K t - S.c) * K

theorem cont_disc (K K' : ℝ) :
    Continuous fun t => (S.P K' t - S.c) * K * Real.exp (-S.r * t) :=
  (((S.cont_t K').sub continuous_const).mul continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- **Claim** (Tirole, §8.1.3, p. 314, and footnote 18), Ghemawat–Nalebuff: the big firm exits
first, at `t̂ < t₁*` where the duopoly flow profit turns negative (`P(K₁ + K₂, t̂) = c`), and the
small firm stays until `t₂*`. This profile of exit dates is a Nash equilibrium in exit dates:
no firm gains by exiting at any other date `s ≥ 0`. No real war of attrition takes place on
the equilibrium path. -/
theorem claim_8_1_t :
    (∀ s, 0 ≤ s → gnPayoff (S.duoFlow S.K₁) (S.monoFlow S.K₁) S.r s S.t₂ ≤
      gnPayoff (S.duoFlow S.K₁) (S.monoFlow S.K₁) S.r S.tHat S.t₂) ∧
    (∀ s, 0 ≤ s → gnPayoff (S.duoFlow S.K₂) (S.monoFlow S.K₂) S.r s S.tHat ≤
      gnPayoff (S.duoFlow S.K₂) (S.monoFlow S.K₂) S.r S.t₂ S.tHat) := by
  obtain ⟨h12, hh1⟩ := S.footnote_8_18_order
  have hexp : ∀ t, 0 < Real.exp (-S.r * t) := fun t => Real.exp_pos _
  -- sign of the duopoly flow
  have duo_pos : ∀ K, 0 < K → ∀ t, t ≤ S.tHat → 0 ≤ S.duoFlow K t * Real.exp (-S.r * t) := by
    intro K hK t ht
    have : S.c ≤ S.P (S.K₁ + S.K₂) t := S.def_tHat ▸ (S.anti_t _).antitone ht
    exact mul_nonneg (mul_nonneg (by linarith) hK.le) (hexp t).le
  have duo_neg : ∀ K, 0 < K → ∀ t, S.tHat ≤ t → S.duoFlow K t * Real.exp (-S.r * t) ≤ 0 := by
    intro K hK t ht
    have : S.P (S.K₁ + S.K₂) t ≤ S.c := S.def_tHat ▸ (S.anti_t _).antitone ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le) (hexp t).le
  have hd1 := S.cont_disc S.K₁ (S.K₁ + S.K₂)
  have hd2 := S.cont_disc S.K₂ (S.K₁ + S.K₂)
  have hm1 := S.cont_disc S.K₁ S.K₁
  have hm2 := S.cont_disc S.K₂ S.K₂
  have hK₁ := S.K₁_pos
  have hK₂ := S.K₂_pos
  constructor
  · intro s hs
    have hR : gnPayoff (S.duoFlow S.K₁) (S.monoFlow S.K₁) S.r S.tHat S.t₂ =
        ∫ t in (0 : ℝ)..S.tHat, S.duoFlow S.K₁ t * Real.exp (-S.r * t) := by
      unfold gnPayoff
      rw [min_eq_left (by linarith), intervalIntegral.integral_same, add_zero]
    rw [hR]
    have key : ∫ t in (0 : ℝ)..min s S.t₂, S.duoFlow S.K₁ t * Real.exp (-S.r * t) ≤
        ∫ t in (0 : ℝ)..S.tHat, S.duoFlow S.K₁ t * Real.exp (-S.r * t) :=
      gn_integral_le hd1 (le_min hs (by linarith [S.tHat_nonneg]))
        (fun t _ ht => duo_pos _ hK₁ t ht) (duo_neg _ hK₁)
    unfold gnPayoff
    rcases le_total s S.t₂ with hst | hst
    · rw [min_eq_left hst, intervalIntegral.integral_same, add_zero]
      rw [min_eq_left hst] at key
      exact key
    · rw [min_eq_right hst]
      have : ∫ t in S.t₂..s, S.monoFlow S.K₁ t * Real.exp (-S.r * t) ≤
          ∫ _ in S.t₂..s, (0 : ℝ) := by
        refine intervalIntegral.integral_mono_on hst (hm1.intervalIntegrable _ _)
          intervalIntegrable_const (fun t ht => ?_)
        have : S.P S.K₁ t ≤ S.c := S.def_t₁ ▸ (S.anti_t _).antitone (by linarith [ht.1])
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK₁.le) (hexp t).le
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at this
      rw [min_eq_right hst] at key
      linarith
  · intro s hs
    have mono_pos : ∀ t, t ≤ S.t₂ → 0 ≤ S.monoFlow S.K₂ t * Real.exp (-S.r * t) := by
      intro t ht
      have : S.c ≤ S.P S.K₂ t := S.def_t₂ ▸ (S.anti_t _).antitone ht
      exact mul_nonneg (mul_nonneg (by linarith) hK₂.le) (hexp t).le
    have mono_neg : ∀ t, S.t₂ ≤ t → S.monoFlow S.K₂ t * Real.exp (-S.r * t) ≤ 0 := by
      intro t ht
      have : S.P S.K₂ t ≤ S.c := S.def_t₂ ▸ (S.anti_t _).antitone ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hK₂.le) (hexp t).le
    unfold gnPayoff
    rw [min_eq_right (show S.tHat ≤ S.t₂ by linarith)]
    rcases le_total s S.tHat with hsh | hsh
    · rw [min_eq_left hsh, intervalIntegral.integral_same, add_zero]
      have k1 : ∫ t in (0 : ℝ)..s, S.duoFlow S.K₂ t * Real.exp (-S.r * t) ≤
          ∫ t in (0 : ℝ)..S.tHat, S.duoFlow S.K₂ t * Real.exp (-S.r * t) :=
        gn_integral_le hd2 hs (fun t _ ht => duo_pos _ hK₂ t ht) (duo_neg _ hK₂)
      have k2 : 0 ≤ ∫ t in S.tHat..S.t₂, S.monoFlow S.K₂ t * Real.exp (-S.r * t) :=
        intervalIntegral.integral_nonneg (by linarith) (fun t ht => mono_pos t ht.2)
      linarith
    · rw [min_eq_right hsh]
      have k : ∫ t in S.tHat..s, S.monoFlow S.K₂ t * Real.exp (-S.r * t) ≤
          ∫ t in S.tHat..S.t₂, S.monoFlow S.K₂ t * Real.exp (-S.r * t) :=
        gn_integral_le hm2 hsh (fun t _ ht => mono_pos t ht) mono_neg
      linarith

end GNSetting

/-- **Footnote 18** (Tirole, p. 314), existence of the big firm's exit date: if the duopoly is
viable at date `0` (`P(K₁ + K₂, 0) ≥ c`) and `P(K₁ + K₂, ·)` is continuous with
`P(K₁ + K₂, t₁*) ≤ c`, `t₁* ≥ 0`, some `t̂ ∈ [0, t₁*]` has `P(K₁ + K₂, t̂) = c`. -/
theorem footnote_8_18_exists {Q : ℝ → ℝ} {c t₁ : ℝ} (hQ : Continuous Q) (h0 : c ≤ Q 0)
    (h1 : Q t₁ ≤ c) (ht₁ : 0 ≤ t₁) : ∃ t ∈ Set.Icc 0 t₁, Q t = c := by
  have := intermediate_value_Icc' ht₁ hQ.continuousOn
  exact this ⟨h1, h0⟩

/-- **Footnote 20** (Tirole, p. 314), the precise step of the heuristic: if the static reaction
function `R(K, t)` is nonincreasing in the rival's capacity (strategic substitutes) and
strictly decreasing in `t`, the symmetric static Nash capacity `K*(t) = R(K*(t), t)` is
strictly decreasing in `t`. -/
theorem footnote_8_20 {R : ℝ → ℝ → ℝ} {Kstar : ℝ → ℝ} (hfix : ∀ t, Kstar t = R (Kstar t) t)
    (hRK : ∀ t, Antitone fun K => R K t) (hRt : ∀ K, StrictAnti (R K)) : StrictAnti Kstar := by
  intro t t' htt'
  by_contra h
  push Not at h
  have h1 : R (Kstar t') t' < R (Kstar t') t := hRt _ htt'
  have h2 : R (Kstar t') t ≤ R (Kstar t) t := hRK t h
  have e1 := hfix t
  have e2 := hfix t'
  linarith

/-- The hypotheses of `footnote_8_20` hold for linear Cournot with declining demand
`P = (a − t) − K`, zero cost: `R(K, t) = (a − t − K)/2`, `K*(t) = (a − t)/3`. -/
theorem footnote_8_20_example (a : ℝ) :
    (∀ t, (a - t) / 3 = (a - t - (a - t) / 3) / 2) ∧
    (∀ t, Antitone fun K : ℝ => (a - t - K) / 2) ∧
    (∀ K : ℝ, StrictAnti fun t : ℝ => (a - t - K) / 2) := by
  refine ⟨fun t => by ring, fun t x y hxy => by simp only; linarith,
    fun K x y hxy => by simp only; linarith⟩

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Stackelberg–Spence–Dixit model

Tirole, §8.2 introduction, §8.2.1 and §8.2.2.1, pp. 314–320, with the Answers to Exercises 8.3
and 8.4, pp. 353–354.

* `IsStackelbergSPE`: subgame perfection in the leader–follower game (follower's strategy a
  global best response to every `K₁`, leader's `K₁` a global optimum against it), with the bridge
  `isStackelbergSPE_iff_isTwoStageSPE` to Ch 5's `IsTwoStageSPE`; capital levels `SDCap`
  (`K ≥ 0`); the reduced form `sdProfit Kᵢ Kⱼ = Kᵢ(1 − Kᵢ − Kⱼ)` (`sd_model_properties`).
* §8.2.1 without entry cost: `claim_8_2_a` (+`_unique`): `R₂(K₁) = (1 − K₁)/2`, unique perfect
  equilibrium `(1/2, 1/4)`, profits `1/8`, `1/16`; `claim_8_2_b`, `footnote_8_26`: the Nash
  equilibria of the simultaneous game; `figure_8_3`; `claim_8_2_c`: firm 1 is off its reaction
  curve ex post and loses by being flexible; `claim_8_2_d`: no deterrence without a fixed cost.
* §8.2.1 with entry cost `f`: `sdEntrant`, `sdKb f = 1 − 2√f`, the reaction curve `sdR2`
  (`claim_8_2_e`, `claim_8_2_f`, `figure_8_5`), the deterrence profit `2√f(1 − 2√f)`
  (`claim_8_2_g`), the exact threshold `sdThr = (3 − 2√2)/32 ≈ 0.00536` (`sd_key`,
  `claim_8_2_g_threshold`, `footnote_8_27`); existence and uniqueness of the subgame-perfect
  equilibria in the accommodated, deterred and blockaded regimes (`sd_spe_*`, `claim_8_2_g_spe`,
  `claim_8_2_h`), including the forced tie-break at `K₁ᵇ`; `footnote_8_22` (local but not
  global optimum, non-concavity), `footnote_8_23`.
* §8.2.2.1, Dixit (1980): costs (`claim_8_2_i`, `figure_8_6`), long- and short-run reactions with
  the exact kinked short-run best response `dxSR` (`claim_8_2_j`), no idle capacity
  (`footnote_8_24`), equilibrium beyond the Nash capacity (`claim_8_2_k`, `claim_8_2_k_gain`,
  `figure_8_7`), the reduced form (`claim_8_2_l`).
* Remark 2: the welfare triangle (`sd_deadweight`), `claim_8_2_n`, `claim_8_2_o`.
* Exercise 8.3 (`exercise_8_3_i` to `_iii`, integer plants) and Exercise 8.4 (`exercise_8_4_i`,
  built on Ch 5's capacity game by rescaling; `exercise_8_4_ii`, `_multiplicity`, `_full`).

Departures (see the corrections file): `K₁ = 1` gives firm 1 zero, not negative, profit; the
"`f` close to `1/16`" threshold is pinned to `f* = (3 − 2√2)/32` (footnote 27's `f ≥ 0.0054` is
sufficient, not necessary, and its "capacity `2√f`" is the price; the capacity is `1 − 2√f`);
the short-run reaction curve has a vertical segment at `K₁`; reaction functions are truncated
at `0`; Exercise 8.4's limited protection raises welfare only at the Cournot equilibrium of the
simultaneous game (at `f = 1/16` there is a second equilibrium with welfare `1/8`).
-/

namespace TIO.EntryAccommodationExit

/-! ## The two-stage leader–follower game -/

/-- Nonnegative capital levels, the strategy set of each firm (Tirole, §8.2.1, p. 315). -/
abbrev SDCap : Type := {x : ℝ // 0 ≤ x}

/-- The reduced-form profit `Πⁱ(Kᵢ, Kⱼ) = Kᵢ(1 − Kᵢ − Kⱼ)` (Tirole, §8.2.1, p. 315). -/
def sdProfit (Ki Kj : ℝ) : ℝ := Ki * (1 - Ki - Kj)

/-- A **subgame-perfect ("perfect") equilibrium of the Stackelberg game** (Tirole, §8.2.1,
p. 315): firm 1 chooses `k₁`, firm 2 observes it and chooses by the strategy `s₂`. Payoffs are
`P₁(K₁, K₂)` and `P₂(K₁, K₂)` (Tirole's `Π¹(K₁, K₂)`, `Π²(K₁, K₂)`). The profile is subgame
perfect iff `s₂(K₁)` is a best response of firm 2 to every `K₁` and `k₁` maximises
`P₁(K₁, s₂(K₁))` over all `K₁`. -/
def IsStackelbergSPE {A : Type*} (P₁ P₂ : A → A → ℝ) (k₁ : A) (s₂ : A → A) : Prop :=
  (∀ k k', P₂ k k' ≤ P₂ k (s₂ k)) ∧ ∀ k, P₁ k (s₂ k) ≤ P₁ k₁ (s₂ k₁)

/-- Bridge to Tirole's two-stage games (Ch 5, `IsTwoStageSPE`, p. 206): the Stackelberg game is
the two-stage game in which firm 1 alone moves in stage 1 and firm 2 alone in stage 2. -/
theorem isStackelbergSPE_iff_isTwoStageSPE {A : Type*} (P₁ P₂ : A → A → ℝ) (k₁ : A)
    (s₂ : A → A) :
    IsStackelbergSPE P₁ P₂ k₁ s₂ ↔
      ShortRunPriceCompetition.IsTwoStageSPE (X₁ := A) (X₂ := Unit) (A₁ := Unit) (A₂ := A)
        (fun h _ a => P₁ h.1 a) (fun h a _ => P₂ h.1 a) k₁ () (fun _ => ())
        (fun h => s₂ h.1) := by
  unfold IsStackelbergSPE ShortRunPriceCompetition.IsTwoStageSPE
    ShortRunPriceCompetition.IsNashPair
  constructor
  · rintro ⟨h2, h1⟩
    exact ⟨fun h => ⟨fun _ => le_rfl, fun b => h2 h.1 b⟩, fun y _ => h1 y,
      fun y t => h2 k₁ (t (k₁, y))⟩
  · rintro ⟨hN, h1, _⟩
    exact ⟨fun k k' => (hN (k, ())).2 k', fun k => h1 k (fun _ => ())⟩

/-- Firm 1's payoff `Π¹(K₁, K₂)` on capital levels. -/
def sdP₁ (k k' : SDCap) : ℝ := sdProfit k.1 k'.1

/-- A concave quadratic is at most its vertex value. -/
theorem sd_quad_le {A b : ℝ} (hb : 0 < b) (q : ℝ) : q * (A - b * q) ≤ A ^ 2 / (4 * b) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * b * q - A)]

/-- The vertex value of `q(A − bq)`. -/
theorem sd_quad_vertex {A b : ℝ} (hb : 0 < b) :
    A / (2 * b) * (A - b * (A / (2 * b))) = A ^ 2 / (4 * b) := by
  field_simp
  ring

/-- The maximiser of `q(A − bq)` over `q ≥ 0` is `max (A/(2b)) 0`. -/
theorem sd_quad_max {A b : ℝ} (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q) :
    q * (A - b * q) ≤ max (A / (2 * b)) 0 * (A - b * max (A / (2 * b)) 0) := by
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left (by positivity), sd_quad_vertex hb]
    exact sd_quad_le hb q
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hA (by positivity))]
    nlinarith [mul_nonneg hq hq]

/-- Uniqueness of the maximiser of `q(A − bq)` over `q ≥ 0`. -/
theorem sd_quad_max_unique {A b : ℝ} (hb : 0 < b) {q : ℝ} (hq : 0 ≤ q)
    (h : max (A / (2 * b)) 0 * (A - b * max (A / (2 * b)) 0) ≤ q * (A - b * q)) :
    q = max (A / (2 * b)) 0 := by
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left (by positivity), sd_quad_vertex hb] at h
    rw [max_eq_left (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    have h0 : (2 * b * q - A) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    field_simp
    linarith
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hA (by positivity))] at h ⊢
    by_contra hne
    have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hne)
    nlinarith [mul_pos hpos hpos]

/-- Firm 2's net profit in the no-fixed-cost game is at most `(1 − K₁)²/4`. -/
theorem sd_follower_le (K₁ K₂ : ℝ) : K₂ * (1 - K₁ - K₂) ≤ (1 - K₁) ^ 2 / 4 := by
  nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))]

/-! ## Entry cost: firm 2's profit, the deterring capital and the reaction curve -/

/-- Firm 2's profit with a fixed entry cost `f` (Tirole, §8.2.1, p. 316):
`Π²(K₁, K₂) = K₂(1 − K₁ − K₂) − f` if `K₂ > 0` and `0` if `K₂ = 0`. -/
noncomputable def sdEntrant (f K₁ K₂ : ℝ) : ℝ := if K₂ = 0 then 0 else K₂ * (1 - K₁ - K₂) - f

theorem sdEntrant_zero (f K₁ : ℝ) : sdEntrant f K₁ 0 = 0 := by simp [sdEntrant]

theorem sdEntrant_of_ne {f K₁ K₂ : ℝ} (h : K₂ ≠ 0) :
    sdEntrant f K₁ K₂ = K₂ * (1 - K₁ - K₂) - f := by simp [sdEntrant, h]

/-- Without an entry cost, firm 2's profit is `Π²(K₁, K₂) = K₂(1 − K₁ − K₂)`. -/
theorem sdEntrant_zero_cost (K₁ K₂ : ℝ) : sdEntrant 0 K₁ K₂ = sdProfit K₂ K₁ := by
  by_cases h : K₂ = 0
  · rw [h, sdEntrant_zero]; simp [sdProfit]
  · rw [sdEntrant_of_ne h, sdProfit]; ring

/-- Firm 2's payoff `Π²(K₁, K₂)` on capital levels, with entry cost `f`. -/
noncomputable def sdP₂ (f : ℝ) (k k' : SDCap) : ℝ := sdEntrant f k.1 k'.1

/-- The entry-deterring capital `K₁ᵇ = 1 − 2√f` (Tirole, §8.2.1, p. 317). -/
noncomputable def sdKb (f : ℝ) : ℝ := 1 - 2 * Real.sqrt f

theorem sdKb_le_one (f : ℝ) : sdKb f ≤ 1 := by
  unfold sdKb; linarith [Real.sqrt_nonneg f]

/-- Firm 2's reaction curve with entry cost `f` (Tirole, §8.2.1, p. 317, figure 8.5):
`(1 − K₁)/2` for `K₁ < K₁ᵇ`, `0` from `K₁ᵇ` on (at `K₁ᵇ` firm 2 is indifferent and stays out). -/
noncomputable def sdR2 (f K₁ : ℝ) : ℝ := if K₁ < sdKb f then (1 - K₁) / 2 else 0

theorem sdR2_of_lt {f K₁ : ℝ} (h : K₁ < sdKb f) : sdR2 f K₁ = (1 - K₁) / 2 := by
  simp [sdR2, h]

theorem sdR2_of_le {f K₁ : ℝ} (h : sdKb f ≤ K₁) : sdR2 f K₁ = 0 := by
  simp [sdR2, not_lt.2 h]

theorem sdR2_nonneg (f K₁ : ℝ) : 0 ≤ sdR2 f K₁ := by
  rcases lt_or_ge K₁ (sdKb f) with h | h
  · rw [sdR2_of_lt h]; linarith [sdKb_le_one f]
  · rw [sdR2_of_le h]

/-- Firm 2's strategy `K₁ ↦ R₂(K₁)` on capital levels. -/
noncomputable def sdFollower (f : ℝ) (k : SDCap) : SDCap := ⟨sdR2 f k.1, sdR2_nonneg f k.1⟩

/-- `R₂` is a global best response of firm 2 to every `K₁`. -/
theorem sd_entrant_br {f : ℝ} (hf : 0 ≤ f) (K₁ : ℝ) {K₂ : ℝ} (hK₂ : 0 ≤ K₂) :
    sdEntrant f K₁ K₂ ≤ sdEntrant f K₁ (sdR2 f K₁) := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf
  rcases lt_or_ge K₁ (sdKb f) with h | h
  · rw [sdR2_of_lt h]
    unfold sdKb at h
    have hpos : 0 < (1 - K₁) / 2 := by linarith
    rw [sdEntrant_of_ne hpos.ne']
    by_cases h0 : K₂ = 0
    · rw [h0, sdEntrant_zero]
      nlinarith [mul_self_le_mul_self hs (show Real.sqrt f ≤ (1 - K₁) / 2 by linarith)]
    · rw [sdEntrant_of_ne h0]
      nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))]
  · rw [sdR2_of_le h, sdEntrant_zero]
    unfold sdKb at h
    by_cases h0 : K₂ = 0
    · rw [h0, sdEntrant_zero]
    · rw [sdEntrant_of_ne h0]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 - K₁ ≤ 2 * Real.sqrt f by linarith) hK₂,
        sq_nonneg (K₂ - Real.sqrt f)]

/-- Below `K₁ᵇ`, entering at `(1 − K₁)/2` is firm 2's unique best response. -/
theorem sd_entrant_br_unique_lt {f K₁ K₂ : ℝ} (hf : 0 ≤ f) (h : K₁ < sdKb f)
    (hbr : sdEntrant f K₁ (sdR2 f K₁) ≤ sdEntrant f K₁ K₂) : K₂ = (1 - K₁) / 2 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf
  rw [sdR2_of_lt h] at hbr
  unfold sdKb at h
  have hpos : 0 < (1 - K₁) / 2 := by linarith
  rw [sdEntrant_of_ne hpos.ne'] at hbr
  by_cases h0 : K₂ = 0
  · rw [h0, sdEntrant_zero] at hbr
    have h1 : Real.sqrt f < (1 - K₁) / 2 := by linarith
    nlinarith [mul_self_lt_mul_self hs h1]
  · rw [sdEntrant_of_ne h0] at hbr
    have h0' : (2 * K₂ - (1 - K₁)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0'
    linarith

/-- Above `K₁ᵇ` (and `f > 0`), staying out is firm 2's unique best response. -/
theorem sd_entrant_br_unique_gt {f K₁ K₂ : ℝ} (hf : 0 < f) (h : sdKb f < K₁) (hK₂ : 0 ≤ K₂)
    (hbr : sdEntrant f K₁ 0 ≤ sdEntrant f K₁ K₂) : K₂ = 0 := by
  by_contra h0
  have hpos : 0 < K₂ := lt_of_le_of_ne hK₂ (Ne.symm h0)
  rw [sdEntrant_zero, sdEntrant_of_ne h0] at hbr
  have hss := Real.mul_self_sqrt hf.le
  unfold sdKb at h
  nlinarith [mul_lt_mul_of_pos_left (show 1 - K₁ < 2 * Real.sqrt f by linarith) hpos,
    sq_nonneg (K₂ - Real.sqrt f)]

/-- Firm 1's payoff along firm 2's reaction curve. -/
theorem sd_leader_value (f K : ℝ) :
    sdProfit K (sdR2 f K) = if K < sdKb f then K * (1 - K) / 2 else K * (1 - K) := by
  unfold sdR2 sdProfit
  split_ifs <;> ring

/-! ## The deterrence threshold -/

/-- The exact threshold `f* = (3 − 2√2)/32 ≈ 0.005362` above which deterrence beats
accommodation (Tirole, §8.2.1, p. 317 and footnote 27, p. 320). -/
noncomputable def sdThr : ℝ := (3 - 2 * Real.sqrt 2) / 32

theorem sd_sqrt_two_bounds : 1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2' := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem sdThr_bounds : 0.00536 < sdThr ∧ sdThr < 0.00537 := by
  have := sd_sqrt_two_bounds
  unfold sdThr
  constructor <;> linarith [this.1, this.2]

theorem sdThr_pos : 0 < sdThr := by linarith [sdThr_bounds.1]

theorem sdThr_lt : sdThr < 1 / 16 := by linarith [sdThr_bounds.2]

/-- `f* = ((2 − √2)/8)²`. -/
theorem sdThr_eq_sq : sdThr = ((2 - Real.sqrt 2) / 8) ^ 2 := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold sdThr
  linear_combination (-1 / 64 : ℝ) * h2

/-- The deterrence profit as a quadratic in `s = √f`:
`K₁ᵇ(1 − K₁ᵇ) − 1/8 = −4(s − (2 − √2)/8)(s − (2 + √2)/8)`. -/
theorem sd_deter_sub (f : ℝ) :
    sdKb f * (1 - sdKb f) - 1 / 8 =
      -4 * (Real.sqrt f - (2 - Real.sqrt 2) / 8) * (Real.sqrt f - (2 + Real.sqrt 2) / 8) := by
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold sdKb
  linear_combination (-1 / 16 : ℝ) * h2

/-- For `0 ≤ f ≤ 1/16`, deterrence is strictly more profitable than accommodation iff
`f > f* = (3 − 2√2)/32`. -/
theorem sd_key {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 16) :
    1 / 8 < sdKb f * (1 - sdKb f) ↔ sdThr < f := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  have h2 := sd_sqrt_two_bounds
  have hid := sd_deter_sub f
  have hthr := sdThr_eq_sq
  have hs4 : Real.sqrt f ≤ 1 / 4 := by nlinarith
  have hr0 : 0 ≤ (2 - Real.sqrt 2) / 8 := by linarith [h2.2]
  have hr2 : Real.sqrt f - (2 + Real.sqrt 2) / 8 < 0 := by linarith [h2.1]
  constructor
  · intro h
    have hp : 0 < Real.sqrt f - (2 - Real.sqrt 2) / 8 := by
      by_contra hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) hr2.le]
    rw [hthr]
    nlinarith [mul_self_lt_mul_self hr0 (show (2 - Real.sqrt 2) / 8 < Real.sqrt f by linarith)]
  · intro h
    have hp : (2 - Real.sqrt 2) / 8 < Real.sqrt f := by
      by_contra hn
      rw [hthr] at h
      nlinarith [mul_self_le_mul_self hs (not_lt.1 hn)]
    nlinarith [mul_neg_of_pos_of_neg (show 0 < Real.sqrt f - (2 - Real.sqrt 2) / 8 by linarith) hr2]

theorem sd_key_le {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 1 / 16) :
    sdKb f * (1 - sdKb f) ≤ 1 / 8 ↔ f ≤ sdThr := by
  rw [← not_lt, ← not_lt, sd_key hf0 hf]

/-- `K₁ᵇ ≥ 1/2` iff `f ≤ 1/16` (for `f ≥ 0`). -/
theorem sdKb_ge_half {f : ℝ} (hf0 : 0 ≤ f) : 1 / 2 ≤ sdKb f ↔ f ≤ 1 / 16 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  unfold sdKb
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem sdKb_gt_half {f : ℝ} (hf0 : 0 ≤ f) : 1 / 2 < sdKb f ↔ f < 1 / 16 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  unfold sdKb
  constructor
  · intro h; nlinarith
  · intro h; nlinarith


/-- `d(f) = K₁ᵇ(1 − K₁ᵇ) < 1/8` when `f < f*`. -/
theorem sd_deter_lt {f : ℝ} (hf0 : 0 ≤ f) (hf : f < sdThr) : sdKb f * (1 - sdKb f) < 1 / 8 := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  have h2 := sd_sqrt_two_bounds
  have hid := sd_deter_sub f
  have hthr := sdThr_eq_sq
  have hr0 : 0 ≤ (2 - Real.sqrt 2) / 8 := by linarith [h2.2]
  have hp : Real.sqrt f < (2 - Real.sqrt 2) / 8 := by
    by_contra hn
    rw [hthr] at hf
    nlinarith [mul_self_le_mul_self hr0 (not_lt.1 hn)]
  nlinarith [mul_pos (show 0 < (2 - Real.sqrt 2) / 8 - Real.sqrt f by linarith)
    (show 0 < (2 + Real.sqrt 2) / 8 - Real.sqrt f by linarith)]

/-- `d(f) ≥ 1/8` when `f* ≤ f ≤ 1/16`. -/
theorem sd_deter_ge {f : ℝ} (hf16 : f ≤ 1 / 16) (hf : sdThr ≤ f) :
    1 / 8 ≤ sdKb f * (1 - sdKb f) := by
  have hf0 : 0 ≤ f := sdThr_pos.le.trans hf
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  have h2 := sd_sqrt_two_bounds
  have hid := sd_deter_sub f
  have hthr := sdThr_eq_sq
  have hs4 : Real.sqrt f ≤ 1 / 4 := by nlinarith
  have hp : (2 - Real.sqrt 2) / 8 ≤ Real.sqrt f := by
    by_contra hn
    rw [hthr] at hf
    nlinarith [mul_self_lt_mul_self hs (not_le.1 hn)]
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt f - (2 - Real.sqrt 2) / 8 by linarith)
    (show 0 ≤ (2 + Real.sqrt 2) / 8 - Real.sqrt f by linarith [h2.1])]

/-! ## Subgame-perfect equilibria of the entry-cost game -/

theorem sd_profit_le_quarter {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) : sdProfit K s ≤ 1 / 4 := by
  unfold sdProfit; nlinarith [sq_nonneg (K - 1 / 2), mul_nonneg hK hs]

/-- Firm 1's profit beyond `K ≥ K' ≥ 1/2` is decreasing: `K(1 − K) ≤ K'(1 − K')`. -/
theorem sd_mono_beyond {K K' : ℝ} (hK' : 1 / 2 ≤ K') (h : K' ≤ K) :
    K * (1 - K) ≤ K' * (1 - K') := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ K + K' - 1 by linarith)]

/-- Accommodation (`K₁ = 1/2`, `K₂ = R₂(K₁)`) is subgame perfect for `0 ≤ f ≤ f*`. -/
theorem sd_spe_accommodate {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ sdThr) :
    IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) := by
  have hf16 : f ≤ 1 / 16 := hf.trans sdThr_lt.le
  have hKb : 1 / 2 < sdKb f := (sdKb_gt_half hf0).2 (lt_of_le_of_lt hf sdThr_lt)
  have hd := (sd_key_le hf0 hf16).2 hf
  refine ⟨fun k k' => sd_entrant_br hf0 k.1 k'.2, fun k => ?_⟩
  change sdProfit k.1 (sdR2 f k.1) ≤ sdProfit (1 / 2) (sdR2 f (1 / 2))
  rw [sd_leader_value, sd_leader_value]
  simp only [hKb, ↓reduceIte]
  split_ifs with h
  · nlinarith [sq_nonneg (k.1 - 1 / 2)]
  · nlinarith [sd_mono_beyond hKb.le (not_lt.1 h)]

/-- Deterrence (`K₁ = K₁ᵇ`, firm 2 out) is subgame perfect for `f* ≤ f ≤ 1/16`. -/
theorem sd_spe_deter {f : ℝ} (hf : sdThr ≤ f) (hf16 : f ≤ 1 / 16) :
    IsStackelbergSPE sdP₁ (sdP₂ f)
      ⟨sdKb f, by linarith [(sdKb_ge_half (sdThr_pos.le.trans hf)).2 hf16]⟩ (sdFollower f) := by
  have hf0 : 0 ≤ f := sdThr_pos.le.trans hf
  have hKb : 1 / 2 ≤ sdKb f := (sdKb_ge_half hf0).2 hf16
  have hd := sd_deter_ge hf16 hf
  refine ⟨fun k k' => sd_entrant_br hf0 k.1 k'.2, fun k => ?_⟩
  change sdProfit k.1 (sdR2 f k.1) ≤ sdProfit (sdKb f) (sdR2 f (sdKb f))
  rw [sd_leader_value, sd_leader_value]
  simp only [lt_irrefl, ↓reduceIte]
  split_ifs with h
  · nlinarith [sq_nonneg (k.1 - 1 / 2)]
  · exact sd_mono_beyond hKb (not_lt.1 h)

/-- Blockade (`K₁ = 1/2`, firm 2 out) is subgame perfect for `f ≥ 1/16`. -/
theorem sd_spe_blockade {f : ℝ} (hf : 1 / 16 ≤ f) :
    IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) := by
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf
  have hKb : sdKb f ≤ 1 / 2 := by
    have hs := Real.sqrt_nonneg f
    have hss := Real.mul_self_sqrt hf0
    unfold sdKb
    nlinarith
  refine ⟨fun k k' => sd_entrant_br hf0 k.1 k'.2, fun k => ?_⟩
  change sdProfit k.1 (sdR2 f k.1) ≤ sdProfit (1 / 2) (sdR2 f (1 / 2))
  rw [sdR2_of_le hKb, show sdProfit (1 / 2) 0 = 1 / 4 by unfold sdProfit; norm_num]
  exact sd_profit_le_quarter k.2 (sdR2_nonneg f k.1)

/-- In any subgame-perfect equilibrium, firm 2 enters at `(1 − K₁)/2` below `K₁ᵇ`. -/
theorem sd_spe_follower_lt {f : ℝ} (hf0 : 0 ≤ f) {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) {k : SDCap} (hk : k.1 < sdKb f) :
    (s₂ k).1 = (1 - k.1) / 2 :=
  sd_entrant_br_unique_lt hf0 hk (h.1 k (sdFollower f k))

/-- In any subgame-perfect equilibrium (`f > 0`), firm 2 stays out above `K₁ᵇ`. -/
theorem sd_spe_follower_gt {f : ℝ} (hf : 0 < f) {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) {k : SDCap} (hk : sdKb f < k.1) :
    (s₂ k).1 = 0 :=
  sd_entrant_br_unique_gt hf hk (s₂ k).2 (h.1 k ⟨0, le_rfl⟩)

/-- Uniqueness of accommodation for `0 ≤ f < f*`: every subgame-perfect equilibrium has
`K₁ = 1/2` and `K₂ = 1/4`. -/
theorem sd_spe_accommodate_unique {f : ℝ} (hf0 : 0 ≤ f) (hf : f < sdThr) {k₁ : SDCap}
    {s₂ : SDCap → SDCap} (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) :
    k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 1 / 4 := by
  have hKb : 1 / 2 < sdKb f := (sdKb_gt_half hf0).2 (hf.trans sdThr_lt)
  have hd := sd_deter_lt hf0 hf
  have hhalf := h.2 ⟨1 / 2, by norm_num⟩
  have hs12 := sd_spe_follower_lt hf0 h (k := ⟨1 / 2, by norm_num⟩) hKb
  change sdProfit (1 / 2) (s₂ ⟨1 / 2, _⟩).1 ≤ sdProfit k₁.1 (s₂ k₁).1 at hhalf
  rw [hs12] at hhalf
  unfold sdProfit at hhalf
  have hk0 := k₁.2
  have hsk0 := (s₂ k₁).2
  rcases lt_or_ge k₁.1 (sdKb f) with hk | hk
  · have hs := sd_spe_follower_lt hf0 h hk
    rw [hs] at hhalf
    have h0 : (k₁.1 - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    refine ⟨by linarith, ?_⟩
    rw [hs]; linarith
  · exfalso
    nlinarith [sd_mono_beyond hKb.le hk, mul_nonneg hk0 hsk0]

/-- Uniqueness of deterrence for `f* < f ≤ 1/16`: every subgame-perfect equilibrium has
`K₁ = K₁ᵇ` and firm 2 out. In particular firm 2 must break its indifference at `K₁ᵇ` by staying
out: otherwise firm 1 has no optimal capital level. -/
theorem sd_spe_deter_unique {f : ℝ} (hf : sdThr < f) (hf16 : f ≤ 1 / 16) {k₁ : SDCap}
    {s₂ : SDCap → SDCap} (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) :
    k₁.1 = sdKb f ∧ (s₂ k₁).1 = 0 := by
  have hf0 : 0 < f := sdThr_pos.trans hf
  have hKb : 1 / 2 ≤ sdKb f := (sdKb_ge_half hf0.le).2 hf16
  have hKb1 := sdKb_le_one f
  have hd := (sd_key hf0.le hf16).2 hf
  have hk0 := k₁.2
  have hsk0 := (s₂ k₁).2
  have hV : sdKb f * (1 - sdKb f) ≤ sdProfit k₁.1 (s₂ k₁).1 := by
    by_contra hlt
    rw [not_le] at hlt
    set g := sdKb f * (1 - sdKb f) - sdProfit k₁.1 (s₂ k₁).1 with hg
    have hgpos : 0 < g := by linarith
    set δ := min (g / 4) 1 with hδ
    have hδpos : 0 < δ := lt_min (by linarith) one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδg : δ ≤ g / 4 := min_le_left _ _
    have hK : (0 : ℝ) ≤ sdKb f + δ := by linarith
    have hsK := sd_spe_follower_gt hf0 h (k := ⟨sdKb f + δ, hK⟩) (by change _ < _ + _; linarith)
    have hle := h.2 ⟨sdKb f + δ, hK⟩
    change sdProfit (sdKb f + δ) (s₂ ⟨_, hK⟩).1 ≤ sdProfit k₁.1 (s₂ k₁).1 at hle
    rw [hsK] at hle
    unfold sdProfit at hle hg
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * sdKb f - 1 + δ ≤ 2 by linarith) hδpos.le]
  rcases lt_trichotomy k₁.1 (sdKb f) with hk | hk | hk
  · exfalso
    have hs := sd_spe_follower_lt hf0.le h hk
    rw [hs] at hV
    unfold sdProfit at hV
    nlinarith [sq_nonneg (k₁.1 - 1 / 2)]
  · refine ⟨hk, ?_⟩
    rw [hk] at hV
    unfold sdProfit at hV
    have hKpos : 0 < sdKb f := by linarith
    nlinarith [mul_nonneg hKpos.le hsk0]
  · exfalso
    have hs := sd_spe_follower_gt hf0 h hk
    rw [hs] at hV
    unfold sdProfit at hV
    nlinarith [mul_pos (show 0 < k₁.1 - sdKb f by linarith)
      (show 0 < k₁.1 + sdKb f - 1 by linarith)]

/-- Uniqueness of blockade for `f > 1/16`: every subgame-perfect equilibrium has `K₁ = 1/2`
(the monopoly level) and firm 2 out. -/
theorem sd_spe_blockade_unique {f : ℝ} (hf : 1 / 16 < f) {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂) : k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 0 := by
  have hf0 : 0 < f := lt_trans (by norm_num) hf
  have hKb : sdKb f < 1 / 2 := not_le.1 fun h' => (not_le.2 hf) ((sdKb_ge_half hf0.le).1 h')
  have hs12 := sd_spe_follower_gt hf0 h (k := ⟨1 / 2, by norm_num⟩) hKb
  have hhalf := h.2 ⟨1 / 2, by norm_num⟩
  change sdProfit (1 / 2) (s₂ ⟨1 / 2, _⟩).1 ≤ sdProfit k₁.1 (s₂ k₁).1 at hhalf
  rw [hs12] at hhalf
  unfold sdProfit at hhalf
  have hk0 := k₁.2
  have hsk0 := (s₂ k₁).2
  have h0 : (k₁.1 - 1 / 2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [mul_nonneg hk0 hsk0]) (sq_nonneg _)
  have hk := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have hk' : k₁.1 = 1 / 2 := by linarith
  refine ⟨hk', ?_⟩
  rw [hk'] at hhalf
  linarith

/-! ## §8.2.1: the Stackelberg game without entry cost -/

theorem sdKb_zero : sdKb 0 = 1 := by simp [sdKb]

/-- Firm 2's payoff without an entry cost is the case `f = 0`. -/
theorem sdP₂_zero : (fun k k' : SDCap => sdProfit k'.1 k.1) = sdP₂ 0 := by
  funext k k'
  simp [sdP₂, sdEntrant_zero_cost]

/-- **Model** (Tirole, §8.2.1, p. 315). Each firm dislikes the other's capital,
`∂Πⁱ/∂Kⱼ = −Kᵢ < 0` for `Kᵢ > 0`, and its marginal profit `∂Πⁱ/∂Kᵢ = 1 − 2Kᵢ − Kⱼ`
decreases in `Kⱼ` (`∂²Πⁱ/∂Kᵢ∂Kⱼ = −1 < 0`): capital levels are strategic substitutes in the sense
of Ch 5 (`StrategicSubstitutes`). -/
theorem sd_model_properties (Ki Kj : ℝ) :
    HasDerivAt (fun x => sdProfit x Kj) (1 - 2 * Ki - Kj) Ki ∧
      HasDerivAt (fun y => sdProfit Ki y) (-Ki) Kj ∧
      HasDerivAt (fun y => 1 - 2 * Ki - y) (-1) Kj ∧
      ShortRunPriceCompetition.StrategicSubstitutes (fun _ _ => (-1 : ℝ)) := by
  refine ⟨?_, ?_, ?_, fun _ _ => by norm_num⟩
  · have := (hasDerivAt_id' Ki).mul (((hasDerivAt_const Ki (1 : ℝ)).sub
      (hasDerivAt_id' Ki)).sub_const Kj)
    convert this using 1
    · funext x; simp only [sdProfit, Pi.mul_apply, Pi.sub_apply]
    · simp only [Pi.sub_apply]; ring
  · have := ((hasDerivAt_const Kj (1 - Ki)).sub (hasDerivAt_id' Kj)).const_mul Ki
    unfold sdProfit
    convert this using 1; ring
  · have := (hasDerivAt_const Kj (1 - 2 * Ki)).sub (hasDerivAt_id' Kj)
    convert this using 1; ring

/-- **Claim** (Tirole, §8.2.1, p. 315). Firm 2's reaction function `R₂(K₁) = (1 − K₁)/2`
(for `0 ≤ K₁ ≤ 1`) is the unique maximiser of `K₂(1 − K₁ − K₂)` over `K₂ ≥ 0`; firm 1's
objective `K₁(1 − K₁ − (1 − K₁)/2)` is uniquely maximised at `K₁ = 1/2`; the perfect
equilibrium is `K₁ = 1/2`, `K₂ = 1/4`, with `Π¹ = 1/8`, `Π² = 1/16`. -/
theorem claim_8_2_a :
    (∀ K₁ : ℝ, K₁ ≤ 1 → ∀ K₂ : ℝ, 0 ≤ K₂ →
      K₂ * (1 - K₁ - K₂) ≤ (1 - K₁) / 2 * (1 - K₁ - (1 - K₁) / 2) ∧
      ((1 - K₁) / 2 * (1 - K₁ - (1 - K₁) / 2) ≤ K₂ * (1 - K₁ - K₂) → K₂ = (1 - K₁) / 2)) ∧
    (∀ K₁ : ℝ, K₁ * (1 - K₁ - (1 - K₁) / 2) ≤ 1 / 8 ∧
      (1 / 8 ≤ K₁ * (1 - K₁ - (1 - K₁) / 2) → K₁ = 1 / 2)) ∧
    IsStackelbergSPE sdP₁ (fun k k' : SDCap => sdProfit k'.1 k.1) ⟨1 / 2, by norm_num⟩
      (sdFollower 0) ∧
    (sdFollower 0 ⟨1 / 2, by norm_num⟩).1 = 1 / 4 ∧ sdProfit (1 / 2) (1 / 4) = 1 / 8 ∧
    sdProfit (1 / 4) (1 / 2) = 1 / 16 := by
  refine ⟨fun K₁ _ K₂ _ => ⟨by nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))], fun h => ?_⟩,
    fun K₁ => ⟨by nlinarith [sq_nonneg (K₁ - 1 / 2)], fun h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h0 : (2 * K₂ - (1 - K₁)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · have h0 : (K₁ - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · rw [sdP₂_zero]; exact sd_spe_accommodate le_rfl sdThr_pos.le
  · change sdR2 0 (1 / 2) = 1 / 4
    rw [sdR2_of_lt (by rw [sdKb_zero]; norm_num)]; norm_num
  · unfold sdProfit; norm_num
  · unfold sdProfit; norm_num

/-- **Claim** (Tirole, §8.2.1, p. 315), uniqueness: every subgame-perfect equilibrium of the
Stackelberg game has `K₁ = 1/2`, `K₂ = 1/4`. -/
theorem claim_8_2_a_unique {k₁ : SDCap} {s₂ : SDCap → SDCap}
    (h : IsStackelbergSPE sdP₁ (fun k k' : SDCap => sdProfit k'.1 k.1) k₁ s₂) :
    k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 1 / 4 := by
  rw [sdP₂_zero] at h
  exact sd_spe_accommodate_unique le_rfl sdThr_pos h

/-- **Footnote 26** (Tirole, p. 320). The simultaneous-move capital game with entry cost
`f ≥ 0`: the pure-strategy Nash equilibria are exactly `K₁ = K₂ = 1/3` (when `f ≤ 1/9`, the
entrant earning `1/9 − f`) and `K₁ = 1/2`, `K₂ = 0` (when `f ≥ 1/16`). In particular for
`f < 1/16` the Cournot outcome `(1/3, 1/3)` is the only one. -/
theorem footnote_8_26 {f : ℝ} (hf : 0 ≤ f) (k₁ k₂ : SDCap) :
    ShortRunPriceCompetition.IsNashPair sdP₁ (fun a b => sdP₂ f b a) k₁ k₂ ↔
      (k₁.1 = 1 / 3 ∧ k₂.1 = 1 / 3 ∧ f ≤ 1 / 9) ∨ (k₁.1 = 1 / 2 ∧ k₂.1 = 0 ∧ 1 / 16 ≤ f) := by
  obtain ⟨x, hx⟩ := k₁
  obtain ⟨y, hy⟩ := k₂
  simp only [ShortRunPriceCompetition.IsNashPair, sdP₁, sdP₂, sdProfit]
  constructor
  · rintro ⟨h1, h2⟩
    have hy0 := h2 ⟨0, le_rfl⟩
    simp only [sdEntrant_zero] at hy0
    by_cases hz : y = 0
    · subst hz
      have h12 := h1 ⟨1 / 2, by norm_num⟩
      simp only at h12
      have h0 : (x - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hx2 : x = 1 / 2 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
      subst hx2
      have h14 := h2 ⟨1 / 4, by norm_num⟩
      simp only at h14
      rw [sdEntrant_of_ne (by norm_num), sdEntrant_zero] at h14
      right; exact ⟨rfl, rfl, by linarith⟩
    · rw [sdEntrant_of_ne hz] at hy0
      have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hz)
      have hxy : 0 ≤ 1 - x - y := by
        by_contra hn
        nlinarith [mul_neg_of_pos_of_neg hypos (not_le.1 hn)]
      have h1' := h1 ⟨(1 - y) / 2, by linarith⟩
      simp only at h1'
      have h0 : (2 * x - (1 - y)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hx' : x = (1 - y) / 2 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
      have hpos : 0 < (1 - x) / 2 := by linarith
      have h2' := h2 ⟨(1 - x) / 2, hpos.le⟩
      simp only at h2'
      rw [sdEntrant_of_ne hpos.ne', sdEntrant_of_ne hz] at h2'
      have h0' : (2 * y - (1 - x)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have hy' : y = (1 - x) / 2 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0'; linarith
      have hx3 : x = 1 / 3 := by linarith
      have hy3 : y = 1 / 3 := by linarith
      subst hx3 hy3
      left; exact ⟨rfl, rfl, by linarith⟩
  · rintro (⟨rfl, rfl, hf9⟩ | ⟨rfl, rfl, hf16⟩)
    · refine ⟨fun ⟨b, hb⟩ => by simp only; nlinarith [sq_nonneg (b - 1 / 3)], fun ⟨b, hb⟩ => ?_⟩
      simp only
      rw [sdEntrant_of_ne (K₂ := (1 / 3 : ℝ)) (by norm_num)]
      by_cases hb0 : b = 0
      · rw [hb0, sdEntrant_zero]; linarith
      · rw [sdEntrant_of_ne hb0]; nlinarith [sq_nonneg (b - 1 / 3)]
    · refine ⟨fun ⟨b, hb⟩ => by simp only; nlinarith [sq_nonneg (b - 1 / 2)], fun ⟨b, hb⟩ => ?_⟩
      simp only
      rw [sdEntrant_zero]
      by_cases hb0 : b = 0
      · rw [hb0, sdEntrant_zero]
      · rw [sdEntrant_of_ne hb0]; nlinarith [sq_nonneg (b - 1 / 4)]

/-- **Claim** (Tirole, §8.2.1, p. 315). With simultaneous choices (no entry cost) the unique
Nash equilibrium is `K₁ = K₂ = 1/3`, with `Π¹ = Π² = 1/9`. The first mover gains:
`1/9 < 1/8`, and the follower loses: `1/16 < 1/9`. -/
theorem claim_8_2_b :
    (∀ k₁ k₂ : SDCap, ShortRunPriceCompetition.IsNashPair sdP₁ sdP₁ k₁ k₂ ↔
      k₁.1 = 1 / 3 ∧ k₂.1 = 1 / 3) ∧
    sdProfit (1 / 3) (1 / 3) = 1 / 9 ∧ (1 / 9 : ℝ) < 1 / 8 ∧ (1 / 16 : ℝ) < 1 / 9 := by
  refine ⟨fun k₁ k₂ => ?_, by unfold sdProfit; norm_num, by norm_num, by norm_num⟩
  have hP : (sdP₁ : SDCap → SDCap → ℝ) = fun a b => sdP₂ 0 b a := by
    funext a b; simp [sdP₁, sdP₂, sdEntrant_zero_cost]
  have hN := footnote_8_26 le_rfl k₁ k₂
  rw [← hP] at hN
  rw [hN]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨_, _, h⟩)
    · exact ⟨h1, h2⟩
    · norm_num at h
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2, by norm_num⟩

/-- **Figure 8.3** (Tirole, p. 316). Firm 1's isoprofit curves are horizontal where they cross
`R₁` (`∂Π¹/∂K₁ = 0` on `K₁ = (1 − K₂)/2`), firm 2's vertical where they cross `R₂`; `N = (1/3,
1/3)` lies on both reaction curves; at `S = (1/2, 1/4)` firm 1's isoprofit curve, of slope
`−(∂Π¹/∂K₁)/(∂Π¹/∂K₂)`, is tangent to `R₂` (slope `−1/2`). -/
theorem figure_8_3 :
    (∀ K₂ : ℝ, 1 - 2 * ((1 - K₂) / 2) - K₂ = 0) ∧ (∀ K₁ : ℝ, 1 - 2 * ((1 - K₁) / 2) - K₁ = 0) ∧
    ((1 : ℝ) / 3 = (1 - 1 / 3) / 2) ∧
    (1 / 4 : ℝ) = (1 - 1 / 2) / 2 ∧
    -((1 - 2 * (1 / 2 : ℝ) - 1 / 4) / (-(1 / 2))) = -1 / 2 := by
  refine ⟨fun _ => by ring, fun _ => by ring, by norm_num, by norm_num, by norm_num⟩

/-- Firm 1's best response to `K₂`, unconstrained by commitment, is `R₁(K₂) = (1 − K₂)/2`. -/
theorem sd_firm1_br (K₂ K : ℝ) : sdProfit K K₂ ≤ sdProfit ((1 - K₂) / 2) K₂ := by
  unfold sdProfit; nlinarith [sq_nonneg (2 * K - (1 - K₂))]

/-- Firm 1's capital when it can reduce its initial capital `K̄` after observing `K₂`:
`min(K̄, max((1 − K₂)/2, 0))`. -/
noncomputable def sdFlex (Kbar K₂ : ℝ) : ℝ := min Kbar (max ((1 - K₂) / 2) 0)

/-- **Claim** (Tirole, §8.2.1, p. 316). Firm 1 is not on its reaction curve ex post:
its best response to `K₂ = 1/4` is uniquely `K₁ = 3/8 < 1/2`, which would earn `9/64 > 1/8`.
If firm 1 could reduce its capital after `K₂` (from `K̄ = 1/2`), it would choose
`min(K̄, R₁(K₂))` (its best response subject to `K₁ ≤ K̄`); anticipating this, firm 2's unique
best response is `K₂ = 1/2 > 1/4`, leaving firm 1 with `1/16 < 1/8`: firm 1 loses by being
flexible. -/
theorem claim_8_2_c :
    (∀ K : ℝ, sdProfit K (1 / 4) ≤ sdProfit (3 / 8) (1 / 4)) ∧
    (∀ K : ℝ, sdProfit (3 / 8) (1 / 4) ≤ sdProfit K (1 / 4) → K = 3 / 8) ∧
    (3 / 8 : ℝ) < 1 / 2 ∧ sdProfit (3 / 8) (1 / 4) = 9 / 64 ∧ sdProfit (1 / 2) (1 / 4) < 9 / 64 ∧
    (∀ Kbar K₂ K : ℝ, 0 ≤ Kbar → 0 ≤ K₂ → 0 ≤ K → K ≤ Kbar →
      sdProfit K K₂ ≤ sdProfit (sdFlex Kbar K₂) K₂) ∧
    (∀ K₂ : ℝ, 0 ≤ K₂ →
      sdProfit K₂ (sdFlex (1 / 2) K₂) ≤ sdProfit (1 / 2) (sdFlex (1 / 2) (1 / 2))) ∧
    (∀ K₂ : ℝ, 0 ≤ K₂ →
      sdProfit (1 / 2) (sdFlex (1 / 2) (1 / 2)) ≤ sdProfit K₂ (sdFlex (1 / 2) K₂) → K₂ = 1 / 2) ∧
    sdFlex (1 / 2) (1 / 2) = 1 / 4 ∧ sdProfit (1 / 4) (1 / 2) = 1 / 16 := by
  have hflex : ∀ K₂, 0 ≤ K₂ → sdFlex (1 / 2) K₂ = max ((1 - K₂) / 2) 0 := fun K₂ h =>
    min_eq_right (max_le (by linarith) (by norm_num))
  have hf12 : sdFlex (1 / 2) (1 / 2) = 1 / 4 := by
    rw [hflex _ (by norm_num), max_eq_left (by norm_num)]; norm_num
  refine ⟨fun K => ?_, fun K h => ?_, by norm_num, by unfold sdProfit; norm_num,
    by unfold sdProfit; norm_num, fun Kbar K₂ K hb h2 hK hKb => ?_, fun K₂ h2 => ?_,
    fun K₂ h2 h => ?_, hf12, by unfold sdProfit; norm_num⟩
  · unfold sdProfit; nlinarith [sq_nonneg (K - 3 / 8)]
  · unfold sdProfit at h
    have h0 : (K - 3 / 8) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · unfold sdFlex sdProfit
    rcases le_total ((1 - K₂) / 2) 0 with hm | hm
    · rw [max_eq_right hm, min_eq_right hb]; nlinarith
    · rw [max_eq_left hm]
      rcases le_total Kbar ((1 - K₂) / 2) with hk | hk
      · rw [min_eq_left hk]
        nlinarith [mul_nonneg (sub_nonneg.2 hKb) (show 0 ≤ 1 - K₂ - Kbar - K by linarith)]
      · rw [min_eq_right hk]; nlinarith [sq_nonneg (2 * K - (1 - K₂))]
  · rw [hf12, hflex K₂ h2]
    unfold sdProfit
    rcases le_total ((1 - K₂) / 2) 0 with hm | hm
    · rw [max_eq_right hm]; nlinarith
    · rw [max_eq_left hm]; nlinarith [sq_nonneg (K₂ - 1 / 2)]
  · rw [hf12, hflex K₂ h2] at h
    unfold sdProfit at h
    rcases le_total ((1 - K₂) / 2) 0 with hm | hm
    · rw [max_eq_right hm] at h; nlinarith
    · rw [max_eq_left hm] at h
      have h0 : (K₂ - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      linarith

/-- **Claim** (Tirole, §8.2.1, p. 316). Without an entry cost firm 1 cannot deter entry:
staying out (`K₂ = 0`) is a best response of firm 2 only if `K₁ ≥ 1`, and then firm 1 earns
`K₁(1 − K₁) ≤ 0` (zero at `K₁ = 1`, negative beyond). Whenever `K₁ < 1`, every small scale
`0 < K₂ < 1 − K₁` gives firm 2 a positive profit. -/
theorem claim_8_2_d :
    (∀ K₁ : ℝ, (∀ K₂ : ℝ, 0 ≤ K₂ → sdProfit K₂ K₁ ≤ sdProfit 0 K₁) ↔ 1 ≤ K₁) ∧
    (∀ K₁ : ℝ, 1 ≤ K₁ → sdProfit K₁ 0 ≤ 0) ∧ (∀ K₁ : ℝ, 1 < K₁ → sdProfit K₁ 0 < 0) ∧
    sdProfit 1 0 = 0 ∧ (∀ K₁ K₂ : ℝ, 0 < K₂ → K₂ < 1 - K₁ → 0 < sdProfit K₂ K₁) := by
  refine ⟨fun K₁ => ⟨fun h => ?_, fun h K₂ hK₂ => ?_⟩, fun K₁ h => ?_, fun K₁ h => ?_,
    by unfold sdProfit; norm_num, fun K₁ K₂ h1 h2 => ?_⟩
  · by_contra hn
    have := h ((1 - K₁) / 2) (by linarith [not_le.1 hn])
    unfold sdProfit at this
    nlinarith [not_le.1 hn]
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith

/-- The printed claim that `K₁ ≥ 1` "would yield negative profits to firm 1" fails at `K₁ = 1`,
where firm 1 earns exactly zero. -/
theorem claim_8_2_d_printed : ¬ (∀ K₁ : ℝ, 1 ≤ K₁ → sdProfit K₁ 0 < 0) := fun h => by
  have := h 1 le_rfl
  unfold sdProfit at this
  norm_num at this

/-- **Model** (Tirole, §8.2.1, p. 316): with entry cost `0 ≤ f < 1/16`, if firm 1 chooses
`K₁ = 1/2` as before, firm 2 enters with `K₂ = 1/4` and earns `1/16 − f > 0`. -/
theorem sd_entry_at_half {f : ℝ} (hf0 : 0 ≤ f) (hf : f < 1 / 16) :
    sdR2 f (1 / 2) = 1 / 4 ∧ sdEntrant f (1 / 2) (1 / 4) = 1 / 16 - f ∧ 0 < 1 / 16 - f := by
  refine ⟨?_, ?_, by linarith⟩
  · rw [sdR2_of_lt ((sdKb_gt_half hf0).2 hf)]; norm_num
  · rw [sdEntrant_of_ne (by norm_num)]; norm_num

/-- **Claim** (Tirole, §8.2.1, p. 317). The deterring capital `K₁ᵇ = 1 − 2√f` is defined by
`max_{K₂} [K₂(1 − K₂ − K₁ᵇ) − f] = 0` (the maximum, attained at `K₂ = √f`, is zero); among
`K₁ ≤ 1` it is the only capital level with this property; and `K₁ᵇ > 1/2` iff `f < 1/16`. -/
theorem claim_8_2_e {f : ℝ} (hf0 : 0 ≤ f) :
    (∀ K₂ : ℝ, 0 ≤ K₂ → K₂ * (1 - K₂ - sdKb f) - f ≤ 0) ∧
    Real.sqrt f * (1 - Real.sqrt f - sdKb f) - f = 0 ∧
    (∀ K₁ : ℝ, K₁ ≤ 1 → (((∀ K₂ : ℝ, 0 ≤ K₂ → K₂ * (1 - K₂ - K₁) - f ≤ 0) ∧
      ∃ K₂ : ℝ, 0 ≤ K₂ ∧ K₂ * (1 - K₂ - K₁) - f = 0) ↔ K₁ = sdKb f)) ∧
    (1 / 2 < sdKb f ↔ f < 1 / 16) := by
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  refine ⟨fun K₂ _ => ?_, ?_, fun K₁ hK₁ => ⟨fun ⟨h1, K₂, _, h2⟩ => ?_, fun h => ?_⟩,
    sdKb_gt_half hf0⟩
  · unfold sdKb; nlinarith [sq_nonneg (K₂ - Real.sqrt f)]
  · unfold sdKb; nlinarith
  · have h3 := h1 ((1 - K₁) / 2) (by linarith)
    have h4 : f = ((1 - K₁) / 2) ^ 2 := by nlinarith [sq_nonneg (2 * K₂ - (1 - K₁))]
    unfold sdKb
    rw [h4, Real.sqrt_sq (by linarith)]
    ring
  · subst h
    refine ⟨fun K₂ _ => ?_, Real.sqrt f, hs, ?_⟩
    · unfold sdKb; nlinarith [sq_nonneg (K₂ - Real.sqrt f)]
    · unfold sdKb; nlinarith

/-- **Claim** (Tirole, §8.2.1, p. 317). Firm 2's reaction curve with an entry cost `f > 0`:
`R₂(K₁) = (1 − K₁)/2` for `K₁ < K₁ᵇ` and `0` for `K₁ ≥ K₁ᵇ` is a best response to every `K₁`;
it is the unique one off `K₁ᵇ`; at `K₁ᵇ` firm 2 is indifferent between staying out and entering
with `√f` (Tirole's implicit tie-breaking: it stays out). -/
theorem claim_8_2_f {f : ℝ} (hf : 0 < f) :
    (∀ K₁ K₂ : ℝ, 0 ≤ K₂ → sdEntrant f K₁ K₂ ≤ sdEntrant f K₁ (sdR2 f K₁)) ∧
    (∀ K₁ K₂ : ℝ, K₁ < sdKb f →
      sdEntrant f K₁ (sdR2 f K₁) ≤ sdEntrant f K₁ K₂ → K₂ = (1 - K₁) / 2) ∧
    (∀ K₁ K₂ : ℝ, sdKb f < K₁ → 0 ≤ K₂ →
      sdEntrant f K₁ (sdR2 f K₁) ≤ sdEntrant f K₁ K₂ → K₂ = 0) ∧
    sdEntrant f (sdKb f) 0 = 0 ∧ sdEntrant f (sdKb f) (Real.sqrt f) = 0 ∧ 0 < Real.sqrt f := by
  have hss := Real.mul_self_sqrt hf.le
  have hsp := Real.sqrt_pos.2 hf
  refine ⟨fun K₁ K₂ h => sd_entrant_br hf.le K₁ h,
    fun K₁ K₂ h hbr => sd_entrant_br_unique_lt hf.le h hbr,
    fun K₁ K₂ h h2 hbr => sd_entrant_br_unique_gt hf h h2 (by rwa [sdR2_of_le h.le] at hbr),
    sdEntrant_zero _ _, ?_, hsp⟩
  rw [sdEntrant_of_ne hsp.ne']
  unfold sdKb; nlinarith

open Filter Topology in
/-- **Figure 8.5** (Tirole, p. 317). Firm 2's reaction curve coincides with that of figure 8.3
below `K₁ᵇ` and drops to the horizontal axis at `K₁ᵇ`: its left limit there is `√f > 0`, its
value `0`, so with `f > 0` it is discontinuous at `K₁ᵇ`. -/
theorem figure_8_5 {f : ℝ} (hf : 0 < f) :
    (∀ K₁, K₁ < sdKb f → sdR2 f K₁ = (1 - K₁) / 2) ∧
    Tendsto (sdR2 f) (𝓝[<] (sdKb f)) (𝓝 (Real.sqrt f)) ∧ sdR2 f (sdKb f) = 0 ∧
    ¬ ContinuousAt (sdR2 f) (sdKb f) := by
  have hT : Tendsto (sdR2 f) (𝓝[<] (sdKb f)) (𝓝 (Real.sqrt f)) := by
    have hc : Tendsto (fun K : ℝ => (1 - K) / 2) (𝓝[<] (sdKb f)) (𝓝 ((1 - sdKb f) / 2)) :=
      ((continuous_const.sub continuous_id).div_const 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hv : (1 - sdKb f) / 2 = Real.sqrt f := by unfold sdKb; ring
    rw [hv] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact (sdR2_of_lt hK).symm
  have h0 : sdR2 f (sdKb f) = 0 := sdR2_of_le le_rfl
  refine ⟨fun K₁ h => sdR2_of_lt h, hT, h0, fun hc => ?_⟩
  have h2 : Tendsto (sdR2 f) (𝓝[<] (sdKb f)) (𝓝 (sdR2 f (sdKb f))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hT h2
  rw [h0] at this
  exact (Real.sqrt_pos.2 hf).ne' this

/-- **Claim** (Tirole, §8.2.1, p. 317). When entry is deterred firm 1 earns
`Π¹ = (1 − 2√f)[1 − (1 − 2√f)] = 2√f(1 − 2√f)`. For `0 ≤ f ≤ 1/16` this exceeds the
accommodation profit `1/8` iff `f > f* = (3 − 2√2)/32 ≈ 0.00536` (Tirole: "if `f` is close to
`1/16`"); at `f = 1/16` it is `1/4`. Accumulating beyond `K₁ᵇ ≥ 1/2` reduces profit. -/
theorem claim_8_2_g {f : ℝ} (hf0 : 0 ≤ f) (hf16 : f ≤ 1 / 16) :
    sdProfit (sdKb f) 0 = 2 * Real.sqrt f * (1 - 2 * Real.sqrt f) ∧
    (1 / 8 < sdProfit (sdKb f) 0 ↔ sdThr < f) ∧ sdProfit (sdKb (1 / 16)) 0 = 1 / 4 ∧
    ∀ K, sdKb f < K → sdProfit K 0 < sdProfit (sdKb f) 0 := by
  have hKb := (sdKb_ge_half hf0).2 hf16
  have h16 : sdKb (1 / 16) = 1 / 2 := by
    unfold sdKb
    rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨by unfold sdProfit sdKb; ring, ?_, by rw [h16]; unfold sdProfit; norm_num,
    fun K hK => ?_⟩
  · have := sd_key hf0 hf16
    unfold sdProfit; rw [← this]; constructor <;> intro h <;> linarith
  · unfold sdProfit
    nlinarith [mul_pos (show 0 < K - sdKb f by linarith) (show 0 < K + sdKb f - 1 by linarith)]

/-- **Claim** (Tirole, §8.2.1, p. 317), the equilibrium: for `f* < f ≤ 1/16` firm 1 deters entry
by choosing exactly `K₁ = K₁ᵇ`; this is the unique subgame-perfect outcome. -/
theorem claim_8_2_g_spe {f : ℝ} (hf : sdThr < f) (hf16 : f ≤ 1 / 16) :
    IsStackelbergSPE sdP₁ (sdP₂ f)
      ⟨sdKb f, by linarith [(sdKb_ge_half (sdThr_pos.le.trans hf.le)).2 hf16]⟩
      (sdFollower f) ∧
    ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
      k₁.1 = sdKb f ∧ (s₂ k₁).1 = 0 :=
  ⟨sd_spe_deter hf.le hf16, fun _ _ h => sd_spe_deter_unique hf hf16 h⟩

/-- The exact threshold (Tirole, §8.2.1, p. 317, pinned down): at `f = f*` both accommodation
and deterrence are subgame perfect and firm 1 earns `1/8` in both. -/
theorem claim_8_2_g_threshold :
    IsStackelbergSPE sdP₁ (sdP₂ sdThr) ⟨1 / 2, by norm_num⟩ (sdFollower sdThr) ∧
    IsStackelbergSPE sdP₁ (sdP₂ sdThr)
      ⟨sdKb sdThr, by linarith [(sdKb_ge_half sdThr_pos.le).2 sdThr_lt.le]⟩
      (sdFollower sdThr) ∧
    sdProfit (sdKb sdThr) 0 = 1 / 8 := by
  refine ⟨sd_spe_accommodate sdThr_pos.le le_rfl, sd_spe_deter le_rfl sdThr_lt.le, ?_⟩
  unfold sdProfit
  have h1 := (sd_key_le sdThr_pos.le sdThr_lt.le).2 le_rfl
  have h2 := sd_deter_ge sdThr_lt.le le_rfl
  linarith

/-- **Claim** (Tirole, §8.2.1, p. 317), Bain's terminology, made precise. (Accommodated) for
`0 ≤ f < f*` every subgame-perfect equilibrium has `K₁ = 1/2` and entry `K₂ = 1/4 > 0`.
(Deterred) for `f* < f < 1/16` every equilibrium has `K₁ = K₁ᵇ > 1/2 = K₁ᵐ` and no entry, although
firm 2 would enter against the monopoly capital `1/2`. (Blockaded) for `f > 1/16` every
equilibrium has the monopoly capital `K₁ = K₁ᵐ = 1/2`, against which firm 2 stays out. Each
regime's equilibrium exists. -/
theorem claim_8_2_h :
    (∀ f : ℝ, 0 ≤ f → f < sdThr →
      IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) ∧
      ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
        k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 1 / 4) ∧
    (∀ f : ℝ, sdThr < f → f < 1 / 16 →
      1 / 2 < sdKb f ∧ sdR2 f (1 / 2) = 1 / 4 ∧
      ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
        k₁.1 = sdKb f ∧ (s₂ k₁).1 = 0) ∧
    (∀ f : ℝ, 1 / 16 < f →
      IsStackelbergSPE sdP₁ (sdP₂ f) ⟨1 / 2, by norm_num⟩ (sdFollower f) ∧ sdR2 f (1 / 2) = 0 ∧
      ∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ f) k₁ s₂ →
        k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 0) := by
  refine ⟨fun f hf0 hf => ⟨sd_spe_accommodate hf0 hf.le,
      fun _ _ h => sd_spe_accommodate_unique hf0 hf h⟩,
    fun f hf hf16 => ⟨(sdKb_gt_half (sdThr_pos.le.trans hf.le)).2 hf16,
      (sd_entry_at_half (sdThr_pos.le.trans hf.le) hf16).1,
      fun _ _ h => sd_spe_deter_unique hf hf16.le h⟩,
    fun f hf => ⟨sd_spe_blockade hf.le, ?_, fun _ _ h => sd_spe_blockade_unique hf h⟩⟩
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf.le
  exact sdR2_of_le (not_lt.1 fun h' => (not_lt.2 hf.le) ((sdKb_gt_half hf0).1 h'))

/-- **Footnote 22** (Tirole, p. 317). For `f* < f < 1/16`: along firm 2's reaction curve, firm 1's
objective `V(K₁) = Π¹(K₁, R₂(K₁))` has a zero derivative and a local maximum at `K₁ = 1/2`, yet
`K₁ = 1/2` is not a global maximum, and `V` is not concave on `K₁ ≥ 0` (because `R₂` is
discontinuous at `K₁ᵇ`). -/
theorem footnote_8_22 {f : ℝ} (hf : sdThr < f) (hf16 : f < 1 / 16) :
    HasDerivAt (fun K => sdProfit K (sdR2 f K)) 0 (1 / 2) ∧
    IsLocalMax (fun K => sdProfit K (sdR2 f K)) (1 / 2) ∧
    sdProfit (1 / 2) (sdR2 f (1 / 2)) < sdProfit (sdKb f) (sdR2 f (sdKb f)) ∧
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun K => sdProfit K (sdR2 f K)) := by
  have hf0 : 0 ≤ f := sdThr_pos.le.trans hf.le
  have hKb : 1 / 2 < sdKb f := (sdKb_gt_half hf0).2 hf16
  have hd := (sd_key hf0 hf16.le).2 hf
  have hev : ∀ᶠ K in nhds (1 / 2 : ℝ), sdProfit K (sdR2 f K) = K * (1 - K) / 2 :=
    Filter.eventually_of_mem (Iio_mem_nhds hKb) fun K hK => by
      rw [sd_leader_value]; simp only [Set.mem_Iio.1 hK, ↓reduceIte]
  have hV : ∀ K, sdProfit K (sdR2 f K) = if K < sdKb f then K * (1 - K) / 2 else K * (1 - K) :=
    sd_leader_value f
  have hhalf : sdProfit (1 / 2) (sdR2 f (1 / 2)) = 1 / 8 := by
    rw [hV]; simp only [hKb, ↓reduceIte]; norm_num
  have hb : sdProfit (sdKb f) (sdR2 f (sdKb f)) = sdKb f * (1 - sdKb f) := by
    rw [hV]; simp only [lt_irrefl, ↓reduceIte]
  refine ⟨?_, ?_, by rw [hhalf, hb]; exact hd, fun hc => ?_⟩
  · have hg : HasDerivAt (fun K : ℝ => K * (1 - K) / 2) 0 (1 / 2) := by
      have := ((hasDerivAt_id' (1 / 2 : ℝ)).mul
        ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2 : ℝ)))).div_const 2
      convert this using 1; norm_num
    exact hg.congr_of_eventuallyEq hev
  · filter_upwards [hev] with K hK
    rw [hK, hhalf]; nlinarith [sq_nonneg (K - 1 / 2)]
  · have hm := hc.2 (show (1 / 2 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.2 (by norm_num))
      (show sdKb f ∈ Set.Ici 0 from Set.mem_Ici.2 (by linarith))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at hm
    rw [hhalf, hb, hV] at hm
    have hlt : 1 / 2 * (1 / 2) + 1 / 2 * sdKb f < sdKb f := by linarith
    simp only [hlt, ↓reduceIte] at hm
    nlinarith [sq_nonneg (1 / 2 * (1 / 2) + 1 / 2 * sdKb f - 1 / 2)]

/-- **Footnote 23** (Tirole, p. 317). With linear demand the accommodating leader's capital equals
the monopoly capital: in the reduced form `Π¹ = K₁(α − b(K₁ + K₂))` with follower reaction
`(α − bK₁)/(2b)`, both the monopoly objective `K(α − bK)` and the leader's objective
`K(α − bK − (α − bK)/2)` are maximised at `K = α/(2b)`. -/
theorem footnote_8_23 {α b : ℝ} (hb : 0 < b) :
    (∀ K, K * (α - b * K) ≤ α / (2 * b) * (α - b * (α / (2 * b)))) ∧
    ∀ K, K * (α - b * K - (α - b * K) / 2) ≤
      α / (2 * b) * (α - b * (α / (2 * b)) - (α - b * (α / (2 * b))) / 2) := by
  refine ⟨fun K => by rw [sd_quad_vertex hb]; exact sd_quad_le hb K, fun K => ?_⟩
  have h1 := sd_quad_le (A := α) hb K
  have h2 := sd_quad_vertex (A := α) hb
  nlinarith

/-! ## §8.2.2.1: Dixit's (1980) model -/

/-- Firm 1's second-period cost in Dixit's model (Tirole, §8.2.2.1, p. 318), its first-period
capacity `K₁` being sunk: `c` per unit of output plus `c₀` per unit of capacity added beyond
`K₁`, i.e. `c q₁ + c₀ max(q₁ − K₁, 0)`. -/
noncomputable def dxCost1 (c c₀ K₁ q₁ : ℝ) : ℝ := c * q₁ + c₀ * max (q₁ - K₁) 0

/-- Firm 1's second-period payoff with linear demand `p = a − b(q₁ + q₂)`. -/
noncomputable def dxPay1 (a b c c₀ K₁ q₁ q₂ : ℝ) : ℝ :=
  q₁ * (a - b * (q₁ + q₂)) - dxCost1 c c₀ K₁ q₁

/-- Firm 2's payoff: it installs `K₂ = q₂` at unit cost `c₀` and produces at `c`. -/
noncomputable def dxPay2 (a b c c₀ q₂ q₁ : ℝ) : ℝ := q₂ * (a - b * (q₁ + q₂)) - (c₀ + c) * q₂

/-- Firm 1's total profit, including the sunk first-period capacity cost `c₀K₁`. -/
noncomputable def dxTotal1 (a b c c₀ K₁ q₁ q₂ : ℝ) : ℝ := dxPay1 a b c c₀ K₁ q₁ q₂ - c₀ * K₁

/-- The long-run reaction function `Rᵢ(qⱼ) = (a − bqⱼ − c₀ − c)/2b` (Tirole, p. 318). -/
noncomputable def dxR (a b c c₀ qj : ℝ) : ℝ := (a - b * qj - c₀ - c) / (2 * b)

/-- The short-run reaction function `R̃₁(q₂) = (a − bq₂ − c)/2b` (Tirole, p. 318). -/
noncomputable def dxRsr (a b c qj : ℝ) : ℝ := (a - b * qj - c) / (2 * b)

/-- Firm 1's exact short-run best response given its capacity `K₁`: `R̃₁(q₂)` (truncated at `0`)
when this is at most `K₁`, `R₁(q₂)` when this is at least `K₁`, and `K₁` in between (the
vertical segment of the kinked curve in figure 8.7). -/
noncomputable def dxSR (a b c c₀ K₁ q₂ : ℝ) : ℝ :=
  if dxRsr a b c q₂ ≤ K₁ then max (dxRsr a b c q₂) 0
  else if K₁ ≤ dxR a b c c₀ q₂ then dxR a b c c₀ q₂ else K₁

/-- The second-period (output) equilibrium given `K₁`: a Nash equilibrium (Ch 5) in nonnegative
outputs of the game with payoffs `dxPay1`, `dxPay2`. -/
def IsDixitStage2Eqm (a b c c₀ K₁ : ℝ) (q₁ q₂ : SDCap) : Prop :=
  ShortRunPriceCompetition.IsNashPair (fun x y : SDCap => dxPay1 a b c c₀ K₁ x.1 y.1)
    (fun y x : SDCap => dxPay2 a b c c₀ y.1 x.1) q₁ q₂

theorem dx_pay1_eq (a b c c₀ K₁ q q₂ : ℝ) :
    dxPay1 a b c c₀ K₁ q q₂ = q * ((a - b * q₂ - c) - b * q) - c₀ * max (q - K₁) 0 := by
  unfold dxPay1 dxCost1; ring

/-- Below the kink: the optimum is `max (A/2b) 0` when `A ≤ 2bK`. -/
theorem dx_g_low {A b c₀ K q : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (h : A ≤ 2 * b * K)
    (hq : 0 ≤ q) :
    q * (A - b * q) - c₀ * max (q - K) 0 ≤
      max (A / (2 * b)) 0 * (A - b * max (A / (2 * b)) 0) -
        c₀ * max (max (A / (2 * b)) 0 - K) 0 := by
  have hm : max (A / (2 * b)) 0 ≤ K :=
    max_le ((div_le_iff₀ (by positivity)).2 (by linarith)) hK
  rw [max_eq_right (by linarith : max (A / (2 * b)) 0 - K ≤ 0)]
  have := sd_quad_max (A := A) hb hq
  nlinarith [mul_nonneg hc₀ (le_max_right (q - K) 0)]

/-- Beyond the kink: the optimum is `(A − c₀)/2b` when `2bK ≤ A − c₀`. -/
theorem dx_g_high {A b c₀ K q : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) (h : 2 * b * K ≤ A - c₀) :
    q * (A - b * q) - c₀ * max (q - K) 0 ≤
      (A - c₀) / (2 * b) * (A - b * ((A - c₀) / (2 * b))) -
        c₀ * max ((A - c₀) / (2 * b) - K) 0 := by
  have hR : K ≤ (A - c₀) / (2 * b) := (le_div_iff₀ (by positivity)).2 (by linarith)
  rw [max_eq_left (by linarith : 0 ≤ (A - c₀) / (2 * b) - K)]
  have h1 := sd_quad_le (A := A - c₀) hb q
  have h2 := sd_quad_vertex (A := A - c₀) hb
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (q - K) 0) hc₀]

/-- On the vertical segment: the optimum is `K` when `A − c₀ ≤ 2bK ≤ A`. -/
theorem dx_g_mid {A b c₀ K q : ℝ} (hb : 0 < b) (h1 : A - c₀ ≤ 2 * b * K)
    (h2 : 2 * b * K ≤ A) :
    q * (A - b * q) - c₀ * max (q - K) 0 ≤ K * (A - b * K) - c₀ * max (K - K) 0 := by
  rw [sub_self, max_self]
  rcases le_total q K with hq | hq
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (show 0 ≤ A - b * (K + q) by nlinarith)]
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (show 0 ≤ b * (K + q) - A + c₀ by nlinarith)]

/-- **Claim** (Tirole, §8.2.2.1, p. 318). Firm 2, facing marginal cost `c₀ + c` in the short and
long run, installs exactly its output (`K₂ = q₂` minimises `c₀K₂` subject to `K₂ ≥ q₂`); firm 1,
with sunk capacity `K₁`, minimises its second-period cost by expanding to `max(K₁, q₁)`, so that
its cost is `dxCost1` (marginal cost `c` up to `K₁`, `c₀ + c` beyond). -/
theorem claim_8_2_i {c c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    (∀ q₂ K₂ : ℝ, q₂ ≤ K₂ → c₀ * q₂ + c * q₂ ≤ c₀ * K₂ + c * q₂) ∧
    (∀ K₁ q₁ K : ℝ, K₁ ≤ K → q₁ ≤ K → dxCost1 c c₀ K₁ q₁ ≤ c₀ * (K - K₁) + c * q₁) ∧
    (∀ K₁ q₁ : ℝ, dxCost1 c c₀ K₁ q₁ = c₀ * (max K₁ q₁ - K₁) + c * q₁) := by
  refine ⟨fun q₂ K₂ h => by nlinarith [mul_le_mul_of_nonneg_left h hc₀],
    fun K₁ q₁ K h1 h2 => ?_, fun K₁ q₁ => ?_⟩
  · unfold dxCost1
    nlinarith [mul_le_mul_of_nonneg_left
      (max_le (by linarith : q₁ - K₁ ≤ K - K₁) (by linarith : (0 : ℝ) ≤ K - K₁)) hc₀]
  · unfold dxCost1
    rcases le_total K₁ q₁ with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- **Figure 8.6** (Tirole, p. 318). Firm 1's short-run marginal cost is `c` below `K₁` and
`c₀ + c` above. -/
theorem figure_8_6 (c c₀ K₁ : ℝ) :
    (∀ q, q < K₁ → HasDerivAt (dxCost1 c c₀ K₁) c q) ∧
    (∀ q, K₁ < q → HasDerivAt (dxCost1 c c₀ K₁) (c₀ + c) q) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have h : HasDerivAt (fun x : ℝ => c * x) c q := by
      simpa using (hasDerivAt_id' q).const_mul c
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hq] with x hx
    unfold dxCost1
    rw [max_eq_right (by linarith [Set.mem_Iio.1 hx])]; ring
  · have h : HasDerivAt (fun x : ℝ => c * x + c₀ * (x - K₁)) (c₀ + c) q := by
      have := ((hasDerivAt_id' q).const_mul c).add (((hasDerivAt_id' q).sub_const K₁).const_mul c₀)
      convert this using 1; ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq] with x hx
    unfold dxCost1
    rw [max_eq_left (by linarith [Set.mem_Ioi.1 hx])]

/-- **Claim** (Tirole, §8.2.2.1, p. 318). (i) With simultaneous choices firm `i` maximises
`qᵢ(a − b(qᵢ + qⱼ) − c₀ − c)`; the maximiser is `Rᵢ(qⱼ) = (a − bqⱼ − c₀ − c)/2b` over all
real `qᵢ`, and `max(Rᵢ(qⱼ), 0)` over `qᵢ ≥ 0`; this is also firm 2's reaction in Dixit's game.
(ii) Firm 1's short-run best response given `K₁` is `dxSR`: it equals `R̃₁(q₂)` when
`0 ≤ R̃₁(q₂) ≤ K₁`, `R₁(q₂)` when `R₁(q₂) ≥ K₁`, and `K₁` when `R₁(q₂) < K₁ < R̃₁(q₂)`; and
`R̃₁ > R₁` when `c₀ > 0`. -/
theorem claim_8_2_j {a b c c₀ : ℝ} (hb : 0 < b) (hc₀ : 0 ≤ c₀) :
    (∀ qi qj : ℝ, qi * (a - b * (qi + qj) - c₀ - c) ≤
      dxR a b c c₀ qj * (a - b * (dxR a b c c₀ qj + qj) - c₀ - c)) ∧
    (∀ qi qj : ℝ, 0 ≤ qi → qi * (a - b * (qi + qj) - c₀ - c) ≤
      max (dxR a b c c₀ qj) 0 * (a - b * (max (dxR a b c c₀ qj) 0 + qj) - c₀ - c)) ∧
    (∀ q₂ q₁ : ℝ, dxPay2 a b c c₀ q₂ q₁ = q₂ * (a - b * (q₂ + q₁) - c₀ - c)) ∧
    (∀ K₁ q₂ q : ℝ, 0 ≤ K₁ → 0 ≤ q →
      dxPay1 a b c c₀ K₁ q q₂ ≤ dxPay1 a b c c₀ K₁ (dxSR a b c c₀ K₁ q₂) q₂) ∧
    (∀ K₁ q₂ : ℝ, 0 ≤ K₁ → 0 ≤ dxSR a b c c₀ K₁ q₂) ∧
    (0 < c₀ → ∀ q₂, dxR a b c c₀ q₂ < dxRsr a b c q₂) ∧
    (∀ K₁ q₂ : ℝ, 0 ≤ dxRsr a b c q₂ → dxRsr a b c q₂ ≤ K₁ →
      dxSR a b c c₀ K₁ q₂ = dxRsr a b c q₂) ∧
    (∀ K₁ q₂ : ℝ, 0 ≤ K₁ → K₁ ≤ dxR a b c c₀ q₂ → dxSR a b c c₀ K₁ q₂ = dxR a b c c₀ q₂) ∧
    (∀ K₁ q₂ : ℝ, dxR a b c c₀ q₂ < K₁ → K₁ < dxRsr a b c q₂ → dxSR a b c c₀ K₁ q₂ = K₁) := by
  have hRle : ∀ q₂, dxR a b c c₀ q₂ ≤ dxRsr a b c q₂ := fun q₂ => by
    unfold dxR dxRsr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hRe : ∀ q₂, dxR a b c c₀ q₂ = ((a - b * q₂ - c) - c₀) / (2 * b) := fun q₂ => by
    unfold dxR; ring_nf
  refine ⟨fun qi qj => ?_, fun qi qj hqi => ?_, fun q₂ q₁ => by unfold dxPay2; ring,
    fun K₁ q₂ q hK hq => ?_, fun K₁ q₂ hK => ?_, fun hc q₂ => ?_, fun K₁ q₂ h0 h => ?_,
    fun K₁ q₂ hK h => ?_, fun K₁ q₂ h1 h2 => ?_⟩
  · have h1 := sd_quad_le (A := a - b * qj - c₀ - c) hb qi
    have h2 := sd_quad_vertex (A := a - b * qj - c₀ - c) hb
    unfold dxR
    nlinarith
  · have := sd_quad_max (A := a - b * qj - c₀ - c) hb hqi
    unfold dxR
    nlinarith
  · rw [dx_pay1_eq, dx_pay1_eq]
    unfold dxSR
    split_ifs with h1 h2
    · exact dx_g_low hb hc₀ hK ((div_le_iff₀ (by positivity)).1 h1 |>.trans_eq (by ring)) hq
    · rw [hRe] at h2 ⊢
      exact dx_g_high hb hc₀ ((le_div_iff₀ (by positivity)).1 h2 |>.trans_eq' (by ring))
    · rw [hRe] at h2
      refine dx_g_mid hb ?_ ?_
      · have := (div_lt_iff₀ (by positivity)).1 (not_le.1 h2); linarith
      · have := (lt_div_iff₀ (by positivity)).1 (not_le.1 h1); linarith
  · unfold dxSR
    split_ifs with h1 h2
    · exact le_max_right _ _
    · exact hK.trans h2
    · exact hK
  · unfold dxR dxRsr
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · unfold dxSR; simp only [h, ↓reduceIte]; exact max_eq_left h0
  · unfold dxSR
    split_ifs with h1
    · have e1 : dxRsr a b c q₂ = K₁ := le_antisymm h1 (h.trans (hRle q₂))
      have e2 : dxR a b c c₀ q₂ = K₁ := le_antisymm ((hRle q₂).trans h1) h
      rw [e1, e2]; exact max_eq_left hK
    · rfl
  · unfold dxSR; simp only [not_le.2 h2, not_le.2 h1, ↓reduceIte]

/-- More installed capacity never lowers firm 1's second-period payoff (`c₀ ≥ 0`). -/
theorem dx_pay1_mono {a b c c₀ K K' q q₂ : ℝ} (hc₀ : 0 ≤ c₀) (h : K' ≤ K) :
    dxPay1 a b c c₀ K' q q₂ ≤ dxPay1 a b c c₀ K q q₂ := by
  unfold dxPay1 dxCost1
  nlinarith [mul_le_mul_of_nonneg_left
    (max_le_max (by linarith : q - K ≤ q - K') (le_refl (0 : ℝ))) hc₀]

/-- **Footnote 24** (Tirole, p. 318). If the second-period equilibrium given `K₁` leaves idle
capacity (`q₁ ≤ K₁`), the same outputs are an equilibrium given the smaller capacity `q₁`,
and firm 1's total profit is then higher by `c₀(K₁ − q₁)`: firm 1 never invests in capacity it
does not use (strictly so when `c₀ > 0` and `q₁ < K₁`). -/
theorem footnote_8_24 {a b c c₀ K₁ : ℝ} (hc₀ : 0 ≤ c₀) {q₁ q₂ : SDCap} (hK : q₁.1 ≤ K₁)
    (h : IsDixitStage2Eqm a b c c₀ K₁ q₁ q₂) :
    IsDixitStage2Eqm a b c c₀ q₁.1 q₁ q₂ ∧
    dxTotal1 a b c c₀ q₁.1 q₁.1 q₂.1 = dxTotal1 a b c c₀ K₁ q₁.1 q₂.1 + c₀ * (K₁ - q₁.1) := by
  have he : dxPay1 a b c c₀ K₁ q₁.1 q₂.1 = dxPay1 a b c c₀ q₁.1 q₁.1 q₂.1 := by
    unfold dxPay1 dxCost1
    rw [max_eq_right (by linarith), sub_self, max_self]
  refine ⟨⟨fun x => (dx_pay1_mono hc₀ hK).trans ((h.1 x).trans he.le), h.2⟩, ?_⟩
  unfold dxTotal1
  rw [← he]; ring

/-- **Claim** (Tirole, §8.2.2.1, pp. 318–319), with `α = a − c₀ − c`. If
`α ≤ 3bK₁ ≤ α + 2c₀` and `2bK₁ ≤ α`, the second-period equilibrium given `K₁` is
`q₁ = K₁` (firm 1 uses its capacity, on the vertical segment of `R̃₁`) and `q₂ = R₂(K₁) =
(α − bK₁)/2b`, and firm 1's total profit is the reduced form `K₁(α − bK₁)/2`. -/
theorem claim_8_2_k {a b c c₀ K₁ : ℝ} (hb : 0 < b)
    (hN : a - c₀ - c ≤ 3 * b * K₁) (hS : 2 * b * K₁ ≤ a - c₀ - c)
    (hcap : 3 * b * K₁ ≤ a - c₀ - c + 2 * c₀) :
    ∃ (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ (a - c₀ - c - b * K₁) / (2 * b)),
      IsDixitStage2Eqm a b c c₀ K₁ ⟨K₁, h₁⟩ ⟨(a - c₀ - c - b * K₁) / (2 * b), h₂⟩ ∧
      dxTotal1 a b c c₀ K₁ K₁ ((a - c₀ - c - b * K₁) / (2 * b)) =
        K₁ * (a - c₀ - c - b * K₁) / 2 := by
  have hK : 0 ≤ K₁ := by nlinarith
  have hq : 0 ≤ (a - c₀ - c - b * K₁) / (2 * b) := div_nonneg (by nlinarith) (by positivity)
  have hq2 : b * ((a - c₀ - c - b * K₁) / (2 * b)) = (a - c₀ - c - b * K₁) / 2 := by
    field_simp
  refine ⟨hK, hq, ⟨fun x => ?_, fun y => ?_⟩, ?_⟩
  · change dxPay1 a b c c₀ K₁ x.1 _ ≤ dxPay1 a b c c₀ K₁ K₁ _
    rw [dx_pay1_eq, dx_pay1_eq]
    exact dx_g_mid hb (by linarith) (by linarith)
  · change dxPay2 a b c c₀ y.1 K₁ ≤ dxPay2 a b c c₀ _ K₁
    have h1 := sd_quad_le (A := a - c₀ - c - b * K₁) hb y.1
    have h2 := sd_quad_vertex (A := a - c₀ - c - b * K₁) hb
    unfold dxPay2
    nlinarith
  · unfold dxTotal1 dxPay1 dxCost1
    rw [sub_self, max_self]
    linear_combination (-K₁) * hq2

/-- **Claim** (Tirole, §8.2.2.1, p. 318): firm 1 gains by investing beyond the Nash capacity
`K₁ᴺ = α/3b`. For `α/3b < K₁ ≤ α/2b` its reduced-form profit `K₁(α − bK₁)/2` strictly exceeds
the Nash profit, and when `c₀ > 0`, `α > 0` there is such a `K₁` at which the second-period
equilibrium is as in `claim_8_2_k`. -/
theorem claim_8_2_k_gain {a b c c₀ : ℝ} (hb : 0 < b) (hα : 0 < a - c₀ - c) (hc₀ : 0 < c₀) :
    (∀ K₁ : ℝ, a - c₀ - c < 3 * b * K₁ → 2 * b * K₁ ≤ a - c₀ - c →
      (a - c₀ - c) / (3 * b) * (a - c₀ - c - b * ((a - c₀ - c) / (3 * b))) / 2 <
        K₁ * (a - c₀ - c - b * K₁) / 2) ∧
    ∃ K₁ : ℝ, a - c₀ - c < 3 * b * K₁ ∧ 2 * b * K₁ ≤ a - c₀ - c ∧
      3 * b * K₁ ≤ a - c₀ - c + 2 * c₀ := by
  refine ⟨fun K₁ h1 h2 => ?_, ?_⟩
  · have hN : b * ((a - c₀ - c) / (3 * b)) = (a - c₀ - c) / 3 := by field_simp
    nlinarith [mul_pos (show 0 < 3 * b * K₁ - (a - c₀ - c) by linarith)
      (show 0 < 2 * (a - c₀ - c) - 3 * b * K₁ by linarith)]
  · set ε := min c₀ ((a - c₀ - c) / 2) with hε
    have hε0 : 0 < ε := lt_min hc₀ (by linarith)
    have hε1 : ε ≤ c₀ := min_le_left _ _
    have hε2 : ε ≤ (a - c₀ - c) / 2 := min_le_right _ _
    have e : b * ((a - c₀ - c + ε) / (3 * b)) = (a - c₀ - c + ε) / 3 := by field_simp
    refine ⟨(a - c₀ - c + ε) / (3 * b), ?_, ?_, ?_⟩ <;> nlinarith [e]

/-- **Figure 8.7** (Tirole, p. 319). For `K₁` above the Nash capacity `K₁ᴺ = α/3b` (within the
range of `claim_8_2_k`), the second-period equilibrium lies on `R₂` to the right of `N`:
`q₁ = K₁ > K₁ᴺ` and `q₂ = R₂(K₁) < K₁ᴺ`; at `K₁ = K₁ᴺ` it is `N` itself. -/
theorem figure_8_7 {a b c c₀ : ℝ} (hb : 0 < b) :
    (∀ K₁ : ℝ, a - c₀ - c < 3 * b * K₁ →
      (a - c₀ - c - b * K₁) / (2 * b) < (a - c₀ - c) / (3 * b)) ∧
    (a - c₀ - c - b * ((a - c₀ - c) / (3 * b))) / (2 * b) = (a - c₀ - c) / (3 * b) := by
  refine ⟨fun K₁ h => ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · field_simp; ring

/-- **Claim** (Tirole, §8.2.2.1, pp. 318–319). When outputs equal capacities (`qᵢ = Kᵢ`), the
reduced-form profits are `Πⁱ(Kᵢ, Kⱼ) = Kᵢ(a − c₀ − c − b(Kᵢ + Kⱼ))`, which is
`Kᵢ(1 − Kᵢ − Kⱼ)` for `a − c₀ − c = 1`, `b = 1`. -/
theorem claim_8_2_l (a b c c₀ : ℝ) :
    (∀ K₁ K₂ : ℝ, dxTotal1 a b c c₀ K₁ K₁ K₂ = K₁ * (a - c₀ - c - b * (K₁ + K₂))) ∧
    (∀ K₁ K₂ : ℝ, dxPay2 a b c c₀ K₂ K₁ = K₂ * (a - c₀ - c - b * (K₂ + K₁))) ∧
    (a - c₀ - c = 1 → ∀ K₁ K₂ : ℝ,
      dxTotal1 a 1 c c₀ K₁ K₁ K₂ = sdProfit K₁ K₂ ∧ dxPay2 a 1 c c₀ K₂ K₁ = sdProfit K₂ K₁) := by
  refine ⟨fun K₁ K₂ => ?_, fun K₁ K₂ => by unfold dxPay2; ring, fun h K₁ K₂ => ⟨?_, ?_⟩⟩
  · unfold dxTotal1 dxPay1 dxCost1; rw [sub_self, max_self]; ring
  · unfold dxTotal1 dxPay1 dxCost1 sdProfit; rw [sub_self, max_self]
    linear_combination K₁ * h
  · unfold dxPay2 sdProfit; linear_combination K₂ * h

/-! ## Remark 2: welfare (pp. 319–320) -/

/-- The welfare loss with demand `p = 1 − K` and zero marginal cost is the triangle
`∫_K^1 (1 − x) dx = p²/2` (Tirole, Remark 2, p. 320). -/
theorem sd_deadweight (K : ℝ) : ∫ x in K..1, (1 - x) = (1 - K) ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- **Claim** (Tirole, Remark 2, p. 320). Without entry cost the simultaneous price is `1/3`
and the sequential price `1/4`, so the welfare loss is `1/18` versus `1/32`: a social planner
would not mind sequential entry. -/
theorem claim_8_2_n :
    1 - (1 / 3 + 1 / 3 : ℝ) = 1 / 3 ∧ 1 - (1 / 2 + 1 / 4 : ℝ) = 1 / 4 ∧
    (1 - (1 / 3 + 1 / 3 : ℝ)) ^ 2 / 2 = 1 / 18 ∧ (1 - (1 / 2 + 1 / 4 : ℝ)) ^ 2 / 2 = 1 / 32 ∧
    (1 / 32 : ℝ) < 1 / 18 := by
  norm_num

/-- **Claim** (Tirole, Remark 2, p. 320). With entry cost `f ≥ 0`: the welfare loss is `f + 1/18`
under simultaneous investment; under deterrence the price is `1 − K₁ᵇ = 2√f` and the loss
`(2√f)²/2 = 2f`; deterrence gives the higher loss iff `f > 1/18`, and both cases occur in the
deterrence region `(f*, 1/16)` since `f* < 1/18 < 1/16`; under accommodation the loss is
`f + 1/32 < f + 1/18`. -/
theorem claim_8_2_o {f : ℝ} (hf0 : 0 ≤ f) :
    f + (1 - (1 / 3 + 1 / 3)) ^ 2 / 2 = f + 1 / 18 ∧
    1 - sdKb f = 2 * Real.sqrt f ∧ (1 - sdKb f) ^ 2 / 2 = 2 * f ∧
    (f + 1 / 18 < 2 * f ↔ 1 / 18 < f) ∧ sdThr < 1 / 18 ∧ (1 / 18 : ℝ) < 1 / 16 ∧
    f + (1 - (1 / 2 + 1 / 4)) ^ 2 / 2 < f + 1 / 18 := by
  have hss := Real.mul_self_sqrt hf0
  refine ⟨by norm_num, by unfold sdKb; ring, ?_, ⟨fun h => by linarith, fun h => by linarith⟩,
    by linarith [sdThr_bounds.2], by norm_num, by norm_num⟩
  unfold sdKb; nlinarith

/-- **Footnote 27** (Tirole, p. 320). For `0 ≤ f ≤ 1/16`, deterrence beats accommodation,
`2√f − 4f > 1/8`, iff `f > f* = (3 − 2√2)/32 ∈ (0.00536, 0.00537)`; so `f ≥ 0.0054` suffices
but is not necessary (`f = 0.00537` already deters); the incumbent's entry-deterring capacity is
`K₁ᵇ = 1 − 2√f`, which differs from the printed `2√f` (the price) unless `f = 1/16`. -/
theorem footnote_8_27 :
    (∀ f : ℝ, 0 ≤ f → f ≤ 1 / 16 → (1 / 8 < 2 * Real.sqrt f - 4 * f ↔ sdThr < f)) ∧
    (0.00536 < sdThr ∧ sdThr < 0.00537) ∧
    (∀ f : ℝ, 0.0054 ≤ f → f ≤ 1 / 16 → 1 / 8 < 2 * Real.sqrt f - 4 * f) ∧
    (1 / 8 < 2 * Real.sqrt 0.00537 - 4 * 0.00537 ∧ (0.00537 : ℝ) < 0.0054) ∧
    (∀ f : ℝ, 0 ≤ f → (sdKb f = 2 * Real.sqrt f ↔ f = 1 / 16)) := by
  have key : ∀ f : ℝ, 0 ≤ f → f ≤ 1 / 16 → (1 / 8 < 2 * Real.sqrt f - 4 * f ↔ sdThr < f) := by
    intro f hf0 hf16
    have hss := Real.mul_self_sqrt hf0
    rw [← sd_key hf0 hf16]
    unfold sdKb
    constructor <;> intro h <;> nlinarith
  have hb := sdThr_bounds
  refine ⟨key, hb, fun f h1 h2 => (key f (by linarith) h2).2 (by linarith),
    ⟨(key _ (by norm_num) (by norm_num)).2 hb.2, by norm_num⟩, fun f hf0 => ?_⟩
  have hs := Real.sqrt_nonneg f
  have hss := Real.mul_self_sqrt hf0
  unfold sdKb
  constructor
  · intro h
    have : Real.sqrt f = 1 / 4 := by linarith
    nlinarith
  · intro h
    have : Real.sqrt f = 1 / 4 := by
      rw [h, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

/-! ## Exercise 8.3: integer plants (pp. 317, 353) -/

/-- Profit of a firm with `k` plants when its rival has `j` (Tirole, Exercise 8.3, p. 317):
price `6 − (k + j)`, each plant producing one unit and costing `3.5`. -/
noncomputable def ex83Profit (k j : ℕ) : ℝ := (6 - ((k : ℝ) + j)) * k - 7 / 2 * k

/-- The best response to `j` plants: one plant if `j ≤ 1`, none otherwise. -/
def ex83R (j : ℕ) : ℕ := if j ≤ 1 then 1 else 0

theorem ex83_cases (n : ℕ) : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega

/-- `ex83R j` is the unique best response to `j`: every other number of plants does strictly
worse. -/
theorem ex83_br_strict (j n : ℕ) (hn : n ≠ ex83R j) : ex83Profit n j < ex83Profit (ex83R j) j := by
  unfold ex83Profit
  rcases ex83_cases j with rfl | rfl | hj
  · simp only [ex83R, zero_le, ↓reduceIte] at hn ⊢
    rcases ex83_cases n with rfl | rfl | hn2
    · norm_num
    · exact absurd rfl hn
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast; nlinarith
  · simp only [ex83R, le_refl, ↓reduceIte] at hn ⊢
    rcases ex83_cases n with rfl | rfl | hn2
    · norm_num
    · exact absurd rfl hn
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      push_cast; nlinarith
  · have hj' : ¬ j ≤ 1 := by omega
    simp only [ex83R, hj', ↓reduceIte] at hn ⊢
    have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    push_cast; nlinarith

theorem ex83_br (j n : ℕ) : ex83Profit n j ≤ ex83Profit (ex83R j) j := by
  by_cases hn : n = ex83R j
  · rw [hn]
  · exact (ex83_br_strict j n hn).le

theorem ex83_br_unique {j m : ℕ} (h : ∀ n, ex83Profit n j ≤ ex83Profit m j) : m = ex83R j := by
  by_contra hm
  exact absurd (h (ex83R j)) (not_le.2 (ex83_br_strict j m hm))

/-- **Exercise 8.3(i)** (Tirole, p. 317; Answer p. 353). A monopolist installs exactly one plant:
profit `1.5` with one plant, `1` with two, and every other number earns strictly less than `1.5`
(three or more plants make losses). -/
theorem exercise_8_3_i :
    (∀ n : ℕ, n ≠ 1 → ex83Profit n 0 < ex83Profit 1 0) ∧ ex83Profit 1 0 = 3 / 2 ∧
    ex83Profit 2 0 = 1 ∧ ∀ n : ℕ, 3 ≤ n → ex83Profit n 0 < 0 := by
  refine ⟨fun n hn => ex83_br_strict 0 n hn, by unfold ex83Profit; norm_num,
    by unfold ex83Profit; norm_num, fun n hn => ?_⟩
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ex83Profit; push_cast; nlinarith

/-- **Exercise 8.3(ii)** (Tirole, p. 317; Answer p. 353). With simultaneous choices, the unique
(Cournot) Nash equilibrium has one plant each, each firm earning `1/2`; a second plant would drive
the price to `3 < 3.5`. -/
theorem exercise_8_3_ii :
    ShortRunPriceCompetition.IsNashPair ex83Profit ex83Profit 1 1 ∧
    (∀ k₁ k₂ : ℕ, ShortRunPriceCompetition.IsNashPair ex83Profit ex83Profit k₁ k₂ →
      k₁ = 1 ∧ k₂ = 1) ∧
    ex83Profit 1 1 = 1 / 2 ∧ (6 : ℝ) - (2 + 1) < 7 / 2 := by
  refine ⟨⟨fun n => ex83_br 1 n, fun n => ex83_br 1 n⟩, fun k₁ k₂ h => ?_,
    by unfold ex83Profit; norm_num, by norm_num⟩
  have h1 := ex83_br_unique h.1
  have h2 := ex83_br_unique h.2
  rcases ex83_cases k₂ with rfl | rfl | hk
  · simp only [ex83R, zero_le, ↓reduceIte] at h1
    subst h1
    simp [ex83R] at h2
  · simp only [ex83R, le_refl, ↓reduceIte] at h1
    exact ⟨h1, rfl⟩
  · have : ¬ k₂ ≤ 1 := by omega
    rcases ex83_cases k₁ with rfl | rfl | hk1
    · simp [ex83R] at h2; omega
    · simp [ex83R] at h2; omega
    · have : ¬ k₁ ≤ 1 := by omega
      simp only [ex83R, this, ↓reduceIte] at h2
      omega

/-- Social welfare in Exercise 8.3: consumer surplus `K²/2` plus both profits. -/
noncomputable def ex83Welfare (k j : ℕ) : ℝ :=
  ((k : ℝ) + j) ^ 2 / 2 + ex83Profit k j + ex83Profit j k

/-- **Exercise 8.3(iii)** (Tirole, p. 317; Answer p. 353). If firm 1 builds first, the unique
subgame-perfect equilibrium has firm 1 build two plants and firm 2 stay out; firm 1 earns `1`,
the Cournot industry profit `2 × 1/2`. Unlike the fixed-cost case, the monopoly outcome yields the
same social welfare as simultaneous-entry duopoly (price `4` in both). -/
theorem exercise_8_3_iii :
    IsStackelbergSPE (fun k k' => ex83Profit k k') (fun k k' => ex83Profit k' k) 2 ex83R ∧
    (∀ (k₁ : ℕ) (s₂ : ℕ → ℕ),
      IsStackelbergSPE (fun k k' => ex83Profit k k') (fun k k' => ex83Profit k' k) k₁ s₂ →
      k₁ = 2 ∧ s₂ k₁ = 0) ∧
    ex83R 2 = 0 ∧ ex83Profit 2 0 = 2 * ex83Profit 1 1 ∧ ex83Welfare 2 0 = ex83Welfare 1 1 := by
  have hV : ∀ k : ℕ, k ≠ 2 → ex83Profit k (ex83R k) < 1 := by
    intro k hk
    unfold ex83Profit
    rcases ex83_cases k with rfl | rfl | h2
    · simp [ex83R]
    · simp [ex83R]; norm_num
    · have h3 : 3 ≤ k := by omega
      have : ¬ k ≤ 1 := by omega
      have h3R : (3 : ℝ) ≤ k := by exact_mod_cast h3
      simp only [ex83R, this, ↓reduceIte]
      push_cast; nlinarith
  have h2 : ex83Profit 2 (ex83R 2) = 1 := by simp [ex83R, ex83Profit]; norm_num
  refine ⟨⟨fun k k' => ex83_br k k', fun k => ?_⟩, fun k₁ s₂ h => ?_, by simp [ex83R],
    by unfold ex83Profit; norm_num, by unfold ex83Welfare ex83Profit; norm_num⟩
  · by_cases hk : k = 2
    · rw [hk]
    · simp only; rw [h2]; exact (hV k hk).le
  · have hs : ∀ k, s₂ k = ex83R k := fun k => ex83_br_unique (h.1 k)
    have hle := h.2 2
    simp only [hs, h2] at hle
    by_contra hne
    have hk : k₁ ≠ 2 := fun h' => hne ⟨h', by rw [hs, h']; simp [ex83R]⟩
    linarith [hV k₁ hk]

/-! ## Exercise 8.4: capacity games and protection (pp. 319, 353–354) -/

/-- Demand `D(p) = max(0, 4 − p)` of Exercise 8.4 (Tirole, p. 319). -/
noncomputable def ex84Demand (p : ℝ) : ℝ := max 0 (4 - p)

theorem ex84Demand_eq (p : ℝ) : ex84Demand p = 4 * MWG.MarketPower.capDemandEx (p / 4) := by
  unfold ex84Demand MWG.MarketPower.capDemandEx
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1 <;> ring

/-- Scaling: the capacity game with demand `4 − p` is the Ch 5 game with demand `1 − p` with
capacities and prices divided by `4`. -/
theorem ex84_capSales (qi qj a b : ℝ) :
    MWG.MarketPower.capSales ex84Demand qi qj a b =
      4 * MWG.MarketPower.capSales MWG.MarketPower.capDemandEx (qi / 4) (qj / 4) (a / 4)
        (b / 4) := by
  have hlt : ∀ x y : ℝ, x / 4 < y / 4 ↔ x < y := fun x y =>
    div_lt_div_iff_of_pos_right (by norm_num)
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  unfold MWG.MarketPower.capSales
  simp only [hlt, ex84Demand_eq]
  split_ifs
  · rw [mul_min_of_nonneg _ _ h4]; congr 1; ring
  · rw [mul_min_of_nonneg _ _ h4, mul_max_of_nonneg _ _ h4]; congr 1
    · ring
    · congr 1 <;> ring
  · rw [mul_min_of_nonneg _ _ h4, mul_max_of_nonneg _ _ h4]; congr 1
    · ring
    · congr 1 <;> ring

theorem ex84_capProfit (qi qj a b : ℝ) :
    MWG.MarketPower.capProfit ex84Demand 0 qi qj a b =
      16 * MWG.MarketPower.capProfit MWG.MarketPower.capDemandEx 0 (qi / 4) (qj / 4) (a / 4)
        (b / 4) := by
  unfold MWG.MarketPower.capProfit
  rw [ex84_capSales]; ring

/-- Sales never exceed capacity or demand. -/
theorem ex84_sales_le {qi qj a b : ℝ} (hj : 0 ≤ qj) :
    MWG.MarketPower.capSales ex84Demand qi qj a b ≤ min qi (ex84Demand a) := by
  rw [ex84_capSales, ex84Demand_eq]
  have := ShortRunPriceCompetition.ce_sales_le (qi := qi / 4) (a := a / 4) (b := b / 4)
    (show 0 ≤ qj / 4 by positivity)
  calc _ ≤ 4 * min (qi / 4) (MWG.MarketPower.capDemandEx (a / 4)) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring

/-- **Exercise 8.4(i)** (Tirole, p. 319). Demand `p = 4 − (q₁ + q₂)`, zero marginal cost up to
capacity, capacity cost `3`, efficient rationing (MWG's capacity game, `capProfit`).
(a) The monopoly solution: `q(4 − q) − 3q ≤ 1/4`, attained at `q = 1/2`. (b) A capacity `Kᵢ > 1`
yields a strictly negative net profit whatever the rival's capacity and the prices, while `Kᵢ = 0`
yields `0`: capacities do not exceed `1`. (c) For `K₁, K₂ ∈ [0, 1]` both firms quoting
`p = 4 − K₁ − K₂` is a Nash equilibrium of the price game, with gross profit `Kᵢ(4 − K₁ − K₂)`
and net profit `Kᵢ(1 − K₁ − K₂)`. -/
theorem exercise_8_4_i :
    (∀ q : ℝ, q * (4 - q) - 3 * q ≤ 1 / 4) ∧ (1 / 2 : ℝ) * (4 - 1 / 2) - 3 * (1 / 2) = 1 / 4 ∧
    (∀ Ki Kj a b : ℝ, 1 < Ki → 0 ≤ Kj →
      MWG.MarketPower.capProfit ex84Demand 0 Ki Kj a b - 3 * Ki < 0) ∧
    (∀ Kj a b : ℝ, 0 ≤ Kj → MWG.MarketPower.capProfit ex84Demand 0 0 Kj a b - 3 * 0 = 0) ∧
    ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → K₁ ≤ 1 → 0 ≤ K₂ → K₂ ≤ 1 →
      ShortRunPriceCompetition.IsNashPair (MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂)
        (MWG.MarketPower.capProfit ex84Demand 0 K₂ K₁) (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) ∧
      MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂ (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) =
        K₁ * (4 - K₁ - K₂) ∧
      MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂ (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) - 3 * K₁ =
        sdProfit K₁ K₂ := by
  have hD : ∀ p, 0 ≤ ex84Demand p := fun p => le_max_left _ _
  have gross : ∀ qi qj : ℝ, 0 ≤ qi → 0 ≤ qj →
      MWG.MarketPower.capProfit ex84Demand 0 qi qj (4 - (qi + qj)) (4 - (qi + qj)) =
        qi * (4 - qi - qj) := by
    intro qi qj hi hj
    rw [ex84_capProfit, show (4 - (qi + qj)) / 4 = 1 - (qi / 4 + qj / 4) by ring,
      ShortRunPriceCompetition.eq_5_2 (by positivity) (by positivity)]
    ring
  have side : ∀ qi qj : ℝ, 0 ≤ qi → qi ≤ 1 → 0 ≤ qj → qj ≤ 1 → ∀ p : ℝ,
      MWG.MarketPower.capProfit ex84Demand 0 qi qj p (4 - (qi + qj)) ≤
        MWG.MarketPower.capProfit ex84Demand 0 qi qj (4 - (qi + qj)) (4 - (qi + qj)) := by
    intro qi qj hi hi1 hj hj1 p
    rw [ex84_capProfit, ex84_capProfit, show (4 - (qi + qj)) / 4 = 1 - (qi / 4 + qj / 4) by ring]
    have := ShortRunPriceCompetition.ce_side (qi := qi / 4) (qj := qj / 4) (by positivity)
      (by positivity) (by linarith) (p / 4)
    linarith
  refine ⟨fun q => by nlinarith [sq_nonneg (q - 1 / 2)], by norm_num,
    fun Ki Kj a b hK hj => ?_, fun Kj a b hj => ?_,
    fun K₁ K₂ h1 h1' h2 h2' => ⟨⟨side K₁ K₂ h1 h1' h2 h2', fun p => ?_⟩, gross K₁ K₂ h1 h2,
      by rw [gross K₁ K₂ h1 h2]; unfold sdProfit; ring⟩⟩
  · unfold MWG.MarketPower.capProfit
    have hs0 : 0 ≤ MWG.MarketPower.capSales ex84Demand Ki Kj a b :=
      MWG.MarketPower.capSales_nonneg hD (by linarith)
    have hsle := ex84_sales_le (qi := Ki) (a := a) (b := b) hj
    set s := MWG.MarketPower.capSales ex84Demand Ki Kj a b
    have hsK : s ≤ Ki := hsle.trans (min_le_left _ _)
    have hsD : s ≤ ex84Demand a := hsle.trans (min_le_right _ _)
    rw [sub_zero]
    rcases le_total a 0 with ha | ha
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hs0]
    rcases le_total 4 a with h4 | h4
    · have : ex84Demand a = 0 := max_eq_left (by linarith)
      have hs : s = 0 := le_antisymm (hsD.trans this.le) hs0
      rw [hs]; linarith
    · have h' : s ≤ 4 - a := hsD.trans_eq (max_eq_right (by linarith))
      have has : a * s ≤ (4 - s) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
      rcases le_total s 1 with hs1 | hs1
      · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ 3 - s by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hs0]
  · unfold MWG.MarketPower.capProfit
    have hs0 : 0 ≤ MWG.MarketPower.capSales ex84Demand 0 Kj a b :=
      MWG.MarketPower.capSales_nonneg hD le_rfl
    have hsle := (ex84_sales_le (qi := 0) (a := a) (b := b) hj).trans (min_le_left _ _)
    rw [le_antisymm hsle hs0]; ring
  · have := side K₂ K₁ h2 h2' h1 h1' p
    rwa [add_comm K₂ K₁] at this

theorem sdKb_sixteenth : sdKb (1 / 16) = 1 / 2 := by
  unfold sdKb
  rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Consumer surplus at total capacity `K` with demand `p = 4 − q`:
`∫₀^K (4 − x) dx − (4 − K)K = K²/2` (Tirole, Answer 8.4(ii), p. 353). -/
theorem ex84_consumer_surplus (K : ℝ) : (∫ x in (0 : ℝ)..K, (4 - x)) - (4 - K) * K = K ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- Welfare in Exercise 8.4(ii): consumer surplus `(K₁ + K₂)²/2` plus the domestic firm's
profit (entry cost `f`). -/
noncomputable def ex84Welfare (f K₁ K₂ : ℝ) : ℝ := (K₁ + K₂) ^ 2 / 2 + sdEntrant f K₁ K₂

/-- **Exercise 8.4(ii)** (Tirole, p. 319; Answer pp. 353–354). By (i) the reduced-form profits
are `Kᵢ(1 − K₁ − K₂)`; the domestic firm (2) has entry cost `f = 1/16`. No protection
(sequential game): `K₁ᵇ = 1/2` is the monopoly capital and the unique subgame-perfect
equilibrium has the foreign firm install `1/2` and the domestic firm stay out (it is indifferent;
it must stay out in equilibrium); welfare `W₁ = 1/8`. Limited protection (simultaneous game):
`K₁ = K₂ = 1/3` is an equilibrium with welfare `W₂ = 2/9 + (1/9 − 1/16) = 13/48 ≈ 0.271 > W₁`;
it raises the domestic profit (`0 → 7/144`) at the foreign firm's expense (`1/4 → 1/9`). -/
theorem exercise_8_4_ii :
    (∀ K₁ K₂ : ℝ, 0 ≤ K₁ → K₁ ≤ 1 → 0 ≤ K₂ → K₂ ≤ 1 →
      MWG.MarketPower.capProfit ex84Demand 0 K₁ K₂ (4 - (K₁ + K₂)) (4 - (K₁ + K₂)) - 3 * K₁ =
        sdProfit K₁ K₂) ∧
    sdKb (1 / 16) = 1 / 2 ∧
    IsStackelbergSPE sdP₁ (sdP₂ (1 / 16)) ⟨1 / 2, by norm_num⟩ (sdFollower (1 / 16)) ∧
    (∀ (k₁ : SDCap) (s₂ : SDCap → SDCap), IsStackelbergSPE sdP₁ (sdP₂ (1 / 16)) k₁ s₂ →
      k₁.1 = 1 / 2 ∧ (s₂ k₁).1 = 0) ∧
    sdEntrant (1 / 16) (1 / 2) 0 = sdEntrant (1 / 16) (1 / 2) (1 / 4) ∧
    ex84Welfare (1 / 16) (1 / 2) 0 = 1 / 8 ∧
    ShortRunPriceCompetition.IsNashPair sdP₁ (fun a b => sdP₂ (1 / 16) b a)
      ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ ∧
    ex84Welfare (1 / 16) (1 / 3) (1 / 3) = 13 / 48 ∧ (1 / 8 : ℝ) < 13 / 48 ∧
    (0.27 : ℝ) < 13 / 48 ∧ (13 / 48 : ℝ) < 0.271 ∧
    sdEntrant (1 / 16) (1 / 3) (1 / 3) = 7 / 144 ∧
    sdProfit (1 / 3) (1 / 3) < sdProfit (1 / 2) 0 := by
  have h3 : sdEntrant (1 / 16) (1 / 3) (1 / 3) = 7 / 144 := by
    rw [sdEntrant_of_ne (by norm_num)]; norm_num
  refine ⟨fun K₁ K₂ h1 h1' h2 h2' => (exercise_8_4_i.2.2.2.2 K₁ K₂ h1 h1' h2 h2').2.2,
    sdKb_sixteenth, sd_spe_blockade le_rfl, fun k₁ s₂ h => ?_,
    by rw [sdEntrant_zero, sdEntrant_of_ne (by norm_num)]; norm_num,
    by unfold ex84Welfare; rw [sdEntrant_zero]; norm_num,
    (footnote_8_26 (by norm_num) _ _).2 (Or.inl ⟨rfl, rfl, by norm_num⟩),
    by unfold ex84Welfare; rw [h3]; norm_num, by norm_num, by norm_num, by norm_num, h3,
    by unfold sdProfit; norm_num⟩
  have := sd_spe_deter_unique (by linarith [sdThr_lt]) le_rfl h
  rwa [sdKb_sixteenth] at this

/-- **Exercise 8.4(ii)**, multiplicity (Tirole, Answer p. 353; footnote 26). At the knife-edge
`f = 1/16` the simultaneous ("limited protection") game has exactly two equilibria,
`(1/3, 1/3)` and `(1/2, 0)`; at the second, welfare is `1/8 = W₁`, so limited protection raises
welfare only at the Cournot equilibrium the Answer selects. -/
theorem exercise_8_4_ii_multiplicity :
    (∀ k₁ k₂ : SDCap,
      ShortRunPriceCompetition.IsNashPair sdP₁ (fun a b => sdP₂ (1 / 16) b a) k₁ k₂ ↔
        (k₁.1 = 1 / 3 ∧ k₂.1 = 1 / 3) ∨ (k₁.1 = 1 / 2 ∧ k₂.1 = 0)) ∧
    ex84Welfare (1 / 16) (1 / 2) 0 = 1 / 8 := by
  refine ⟨fun k₁ k₂ => ?_, by unfold ex84Welfare; rw [sdEntrant_zero]; norm_num⟩
  rw [footnote_8_26 (by norm_num)]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2, by norm_num⟩
    · exact Or.inr ⟨h1, h2, le_rfl⟩

/-- **Exercise 8.4(ii)**, full protection (Tirole, Answer p. 354). A domestic monopoly (entry
cost `1/16`) installs `K₂ = 1/2`, its unique optimum, earning `1/4 − 1/16 = 3/16`; consumer
surplus falls to `1/8 < 2/9` but welfare rises to `W₃ = 5/16 = 0.3125 > 13/48`. -/
theorem exercise_8_4_ii_full :
    (∀ K₂ : ℝ, 0 ≤ K₂ → sdEntrant (1 / 16) 0 K₂ ≤ sdEntrant (1 / 16) 0 (1 / 2)) ∧
    (∀ K₂ : ℝ, 0 ≤ K₂ → sdEntrant (1 / 16) 0 (1 / 2) ≤ sdEntrant (1 / 16) 0 K₂ → K₂ = 1 / 2) ∧
    sdEntrant (1 / 16) 0 (1 / 2) = 3 / 16 ∧ (1 / 2 : ℝ) ^ 2 / 2 < (1 / 3 + 1 / 3) ^ 2 / 2 ∧
    ex84Welfare (1 / 16) 0 (1 / 2) = 5 / 16 ∧ (5 / 16 : ℝ) = 0.3125 ∧ (13 / 48 : ℝ) < 5 / 16 := by
  have hKb : (0 : ℝ) < sdKb (1 / 16) := by rw [sdKb_sixteenth]; norm_num
  have hR : sdR2 (1 / 16) 0 = 1 / 2 := by rw [sdR2_of_lt hKb]; norm_num
  have hv : sdEntrant (1 / 16) 0 (1 / 2) = 3 / 16 := by
    rw [sdEntrant_of_ne (by norm_num)]; norm_num
  refine ⟨fun K₂ h => ?_, fun K₂ _ h => ?_, hv, by norm_num,
    by unfold ex84Welfare; rw [hv]; norm_num, by norm_num, by norm_num⟩
  · have := sd_entrant_br (f := 1 / 16) (by norm_num) 0 h
    rwa [hR] at this
  · have := sd_entrant_br_unique_lt (f := 1 / 16) (K₂ := K₂) (by norm_num) hKb (by rwa [hR])
    rw [this]; norm_num

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Multiple incumbents, buyout, and other forms of capital

Tirole, §8.2.2.2-§8.2.3, pp. 320-323, with the Answers to Exercises 8.5 and 8.6, pp. 354-355.

* §8.2.2.2, the subscription game (`subPay`, `subU`): with money returned when the project is not
  realised, the pure-strategy Nash equilibria are exactly the profiles with both contributions
  `≤ 1/3` (project not implemented, payoff-equivalent to nobody contributing) and the continuum
  `a₁ + a₂ = 1`, `a₁ ∈ [1/3, 2/3]` (`claim_8_2_p`); without a refund the first kind shrinks to
  `(0, 0)` and the continuum is unchanged (`claim_8_2_p_norefund`); `(0, 0)` is an equilibrium
  although the project is socially valuable (`claim_8_2_p_underprovision`).
* Two incumbents and an entrant (`miK3`, `miProfit`, `miPib`, `miU`): conditional on deterrence
  each incumbent wants the highest capital (`claim_8_2_q`), and Exercise 8.5 (Gilbert-Vives): at
  any entry-accommodating Nash equilibrium of the incumbents `Π¹ + Π² ≥ Πᵇ`, for any decreasing
  inverse demand (`exercise_8_5`), with the Answer's implicit hypotheses explicit and a concrete
  example built on the Spence-Dixit entrant of `StackelbergSpenceDixit` (`exercise_8_5_example`).
* §8.2.2.3, buyout: a monopoly owning both firms' assets earns at least the duopoly industry profit
  and a buyout weakly raises the entrant's post-entry payoff (`claim_8_2_r`, `claim_8_2_r_entrant`,
  `claim_8_2_r_example`).
* Exercise 8.6, learning by doing: the monopolist's unique global optimum `qᴬ = qᴮ = d/(2 − λ)`
  for `λ² < 4` (`exercise_8_6_i`), no optimum for `λ ≥ 2` (`exercise_8_6_i_printed`); the Cournot
  formulas (`exercise_8_6_ii`, from Ch 5's `claim_5_4_j`); the unobserved case as a Nash
  equilibrium with `q₁ᴬ = (3 + λ)d/(6 − 2λ²)` for `0 ≤ λ ≤ 1` (`exercise_8_6_ii_a`); the observed
  case as a subgame-perfect equilibrium (Ch 5's `IsTwoStageSPE`) with
  `q₁ᴬ = (9 + 4λ)d/(18 − 8λ²)` for `λ ≥ 0`, `4λ² + 3λ ≤ 6` (`exercise_8_6_ii_b`); the comparison
  (`exercise_8_6_ii_compare`), firm 1's gain from being observed (`exercise_8_6_ii_gain`) and the
  fixed-cost remark (`exercise_8_6_ii_fixed_cost`).

Departures (see the corrections file): the subscription game's qualifier "if the money is given
back" does not create the continuum (it exists either way) but enlarges the no-project
equilibria; the excess over $1 is not refunded; Exercise 8.5 needs `P` decreasing, a common unit
cost for the entrant, `f > 0` and nonnegative net entry profit; Exercise 8.6 holds only on
explicit regions of `λ`. Maskin (1986), Gilbert-Vives' general model, Waldman (1987) and
McLean-Riordan (1985) are cited only.
-/

namespace TIO.EntryAccommodationExit

/-! ## §8.2.2.2 The subscription game (p. 320) -/

/-- **The subscription game** (Tirole, §8.2.2.2, p. 320). Two members contribute `aᵢ ≥ 0`; the
project, costing $1 and worth $2/3 to each, is implemented iff `a₁ + a₂ ≥ 1`. If it is
implemented, member `i` gets `2/3 − aᵢ` (any excess over $1 is not refunded); if not, the money
is returned (`refund = true`, payoff `0`) or kept (`refund = false`, payoff `−aᵢ`). -/
noncomputable def subPay (refund : Bool) (ai aj : ℝ) : ℝ :=
  if 1 ≤ ai + aj then 2 / 3 - ai else if refund then 0 else -ai

/-- The subscription game's payoff on nonnegative contributions `SDCap`. -/
noncomputable def subU (refund : Bool) (a b : SDCap) : ℝ := subPay refund a.1 b.1

theorem subPay_of_le (refund : Bool) {ai aj : ℝ} (h : 1 ≤ ai + aj) :
    subPay refund ai aj = 2 / 3 - ai := by
  unfold subPay; split_ifs; rfl

theorem subPay_of_lt_true {ai aj : ℝ} (h : ai + aj < 1) : subPay true ai aj = 0 := by
  simp [subPay, not_le.mpr h]

theorem subPay_of_lt_false {ai aj : ℝ} (h : ai + aj < 1) : subPay false ai aj = -ai := by
  simp [subPay, not_le.mpr h]

theorem subPay_le_zero_of_lt (refund : Bool) {ai aj : ℝ} (hai : 0 ≤ ai) (h : ai + aj < 1) :
    subPay refund ai aj ≤ 0 := by
  cases refund
  · rw [subPay_of_lt_false h]; linarith
  · rw [subPay_of_lt_true h]

/-- A best response never over-subscribes: if `a₁ + a₂ > 1` the member's contribution is zero. -/
theorem sub_nec_gt (refund : Bool) {a b : ℝ} (ha0 : 0 ≤ a)
    (h : ∀ a', 0 ≤ a' → subPay refund a' b ≤ subPay refund a b) (hab : 1 < a + b) : a = 0 := by
  by_contra ha
  have hv := subPay_of_le refund hab.le
  rcases lt_or_ge b 1 with hb1 | hb1
  · have := h (1 - b) (by linarith)
    rw [subPay_of_le refund (by linarith), hv] at this
    have ha' : a ≤ 1 - b := by linarith
    exact ha (by linarith)
  · have := h 0 le_rfl
    rw [subPay_of_le refund (by linarith), hv] at this
    exact ha (by linarith)

/-- At `a₁ + a₂ = 1` a best response has `aᵢ ≤ 2/3`. -/
theorem sub_nec_eq (refund : Bool) {a b : ℝ}
    (h : ∀ a', 0 ≤ a' → subPay refund a' b ≤ subPay refund a b) (hab : a + b = 1) :
    a ≤ 2 / 3 := by
  by_contra ha
  have := h 0 le_rfl
  rw [subPay_of_le refund hab.ge] at this
  have h0 : subPay refund 0 b ≤ 0 := subPay_le_zero_of_lt refund le_rfl (by linarith)
  cases refund
  · rw [subPay_of_lt_false (by linarith)] at this; linarith
  · rw [subPay_of_lt_true (by linarith)] at this; linarith

/-- With refunds, at `a₁ + a₂ < 1` a best response needs the rival's `aⱼ ≤ 1/3`. -/
theorem sub_nec_lt_true {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ a', 0 ≤ a' → subPay true a' b ≤ subPay true a b) (hab : a + b < 1) : b ≤ 1 / 3 := by
  have := h (1 - b) (by linarith)
  rw [subPay_of_le true (by linarith), subPay_of_lt_true hab] at this
  linarith

/-- Without refunds, at `a₁ + a₂ < 1` a best response is `aᵢ = 0`. -/
theorem sub_nec_lt_false {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ a', 0 ≤ a' → subPay false a' b ≤ subPay false a b) (hab : a + b < 1) : a = 0 := by
  have := h 0 le_rfl
  rw [subPay_of_lt_false (by linarith), subPay_of_lt_false hab] at this
  linarith

/-- Sufficient conditions for a best response in the subscription game. -/
theorem sub_suff (refund : Bool) {a b : ℝ}
    (hc : (a + b = 1 ∧ a ≤ 2 / 3) ∨
      (a + b < 1 ∧ b ≤ 1 / 3 ∧ (refund = false → a = 0))) :
    ∀ a', 0 ≤ a' → subPay refund a' b ≤ subPay refund a b := by
  intro a' ha'
  have hdev : subPay refund a' b ≤ max (b - 1 / 3) 0 := by
    rcases le_or_gt 1 (a' + b) with h1 | h1
    · rw [subPay_of_le refund h1]
      exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (subPay_le_zero_of_lt refund ha' h1)
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [subPay_of_le refund h1.ge]
    have : max (b - 1 / 3) 0 = b - 1 / 3 := max_eq_left (by linarith)
    linarith
  · have hm : max (b - 1 / 3) 0 = 0 := max_eq_right (by linarith)
    cases refund
    · rw [subPay_of_lt_false h1, h3 rfl]; linarith
    · rw [subPay_of_lt_true h1]; linarith

/-- **Claim** (Tirole, §8.2.2.2, p. 320), with refund when the project is not realised. The
pure-strategy Nash equilibria of the subscription game are exactly: both contributions at most
`1/3` (the project is not implemented, and every member gets `0`, as when nobody contributes),
and the continuum `a₁ + a₂ = 1` with `a₁ ∈ [1/3, 2/3]`. -/
theorem claim_8_2_p (a b : SDCap) :
    ShortRunPriceCompetition.IsNashPair (subU true) (subU true) a b ↔
      (a.1 ≤ 1 / 3 ∧ b.1 ≤ 1 / 3) ∨ (a.1 + b.1 = 1 ∧ 1 / 3 ≤ a.1 ∧ a.1 ≤ 2 / 3) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ a', 0 ≤ a' → subPay true a' b ≤ subPay true a b := fun a' h => h1 ⟨a', h⟩
    have h2' : ∀ b', 0 ≤ b' → subPay true b' a ≤ subPay true b a := fun b' h => h2 ⟨b', h⟩
    simp only
    rcases lt_trichotomy (a + b) 1 with hab | hab | hab
    · left
      exact ⟨sub_nec_lt_true hb h2' (by linarith), sub_nec_lt_true ha h1' hab⟩
    · right
      have := sub_nec_eq true h2' (by linarith)
      exact ⟨hab, by linarith, sub_nec_eq true h1' hab⟩
    · exfalso
      have e1 := sub_nec_gt true ha h1' hab
      have e2 := sub_nec_gt true hb h2' (by linarith)
      linarith
  · intro h
    simp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun x => sub_suff true (Or.inr ⟨by linarith, h2, by simp⟩) x.1 x.2,
        fun x => sub_suff true (Or.inr ⟨by linarith, h1, by simp⟩) x.1 x.2⟩
    · refine ⟨fun x => sub_suff true (Or.inl ⟨h1, h3⟩) x.1 x.2,
        fun x => sub_suff true (Or.inl ⟨by linarith, by linarith⟩) x.1 x.2⟩

/-- **Claim** (Tirole, §8.2.2.2, p. 320), without refund. The pure-strategy Nash equilibria are
exactly `(0, 0)` and the same continuum `a₁ + a₂ = 1`, `a₁ ∈ [1/3, 2/3]`: the continuum does not
depend on the refund rule. -/
theorem claim_8_2_p_norefund (a b : SDCap) :
    ShortRunPriceCompetition.IsNashPair (subU false) (subU false) a b ↔
      (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 + b.1 = 1 ∧ 1 / 3 ≤ a.1 ∧ a.1 ≤ 2 / 3) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ a', 0 ≤ a' → subPay false a' b ≤ subPay false a b := fun a' h => h1 ⟨a', h⟩
    have h2' : ∀ b', 0 ≤ b' → subPay false b' a ≤ subPay false b a := fun b' h => h2 ⟨b', h⟩
    simp only
    rcases lt_trichotomy (a + b) 1 with hab | hab | hab
    · left
      exact ⟨sub_nec_lt_false ha h1' hab, sub_nec_lt_false hb h2' (by linarith)⟩
    · right
      have := sub_nec_eq false h2' (by linarith)
      exact ⟨hab, by linarith, sub_nec_eq false h1' hab⟩
    · exfalso
      have e1 := sub_nec_gt false ha h1' hab
      have e2 := sub_nec_gt false hb h2' (by linarith)
      linarith
  · intro h
    simp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · refine ⟨fun x => sub_suff false (Or.inr ⟨by linarith, by linarith, fun _ => h1⟩) x.1 x.2,
        fun x => sub_suff false (Or.inr ⟨by linarith, by linarith, fun _ => h2⟩) x.1 x.2⟩
    · refine ⟨fun x => sub_suff false (Or.inl ⟨h1, h3⟩) x.1 x.2,
        fun x => sub_suff false (Or.inl ⟨by linarith, by linarith⟩) x.1 x.2⟩

/-- **Claim** (Tirole, §8.2.2.2, p. 320): underprovision. The project's social value `4/3`
exceeds its cost `1`, yet nobody contributing is a Nash equilibrium under either refund rule,
and with refunds every equilibrium of the first kind leaves both members with payoff `0`. -/
theorem claim_8_2_p_underprovision (refund : Bool) :
    1 < 2 / 3 + (2 / 3 : ℝ) ∧
      ShortRunPriceCompetition.IsNashPair (subU refund) (subU refund) ⟨0, le_rfl⟩ ⟨0, le_rfl⟩ ∧
      ∀ a b : SDCap, a.1 ≤ 1 / 3 → b.1 ≤ 1 / 3 → subU true a b = 0 ∧ subU true b a = 0 := by
  refine ⟨by norm_num, ?_, fun a b ha hb => ?_⟩
  · cases refund
    · exact (claim_8_2_p_norefund _ _).2 (Or.inl ⟨rfl, rfl⟩)
    · exact (claim_8_2_p _ _).2 (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact ⟨subPay_of_lt_true (by linarith), subPay_of_lt_true (by linarith)⟩

/-! ## §8.2.2.2 Two incumbents, one entrant; Exercise 8.5 (pp. 320-321, 354) -/

/-- The entrant's capacity (Tirole, Exercise 8.5, p. 321): `K₃ = R₃(K₁ + K₂)` if
`K₁ + K₂ < Kᵇ`, and `0` if `K₁ + K₂ ≥ Kᵇ`. -/
noncomputable def miK3 (R₃ : ℝ → ℝ) (Kb S : ℝ) : ℝ := if S < Kb then R₃ S else 0

/-- Incumbent `i`'s profit (Tirole, Exercise 8.5, p. 321):
`Πⁱ = Kᵢ(P(K₁ + K₂ + K₃) − c₀ − c)`, with `c₀` the investment and `c` the ex post variable cost
per unit, the incumbent using its capacity. -/
noncomputable def miProfit (P : ℝ → ℝ) (c₀ c : ℝ) (R₃ : ℝ → ℝ) (Kb Ki Kj : ℝ) : ℝ :=
  Ki * (P (Ki + Kj + miK3 R₃ Kb (Ki + Kj)) - c₀ - c)

/-- The industry profit when the incumbents just deter entry (Tirole, Exercise 8.5, p. 321):
`Πᵇ = Kᵇ(P(Kᵇ) − c₀ − c)`. -/
def miPib (P : ℝ → ℝ) (c₀ c Kb : ℝ) : ℝ := Kb * (P Kb - c₀ - c)

/-- The incumbents' simultaneous capacity game on nonnegative capacities. -/
noncomputable def miU (P : ℝ → ℝ) (c₀ c : ℝ) (R₃ : ℝ → ℝ) (Kb : ℝ) (k k' : SDCap) : ℝ :=
  miProfit P c₀ c R₃ Kb k.1 k'.1

theorem miK3_of_lt {R₃ : ℝ → ℝ} {Kb S : ℝ} (h : S < Kb) : miK3 R₃ Kb S = R₃ S := by
  unfold miK3; split_ifs; rfl

theorem miK3_of_le {R₃ : ℝ → ℝ} {Kb S : ℝ} (h : Kb ≤ S) : miK3 R₃ Kb S = 0 := by
  unfold miK3; split_ifs with h1
  · linarith
  · rfl

/-- **Exercise 8.5** (Tirole, p. 321; Answer p. 354). Two incumbents choose `K₁, K₂ ≥ 0`
simultaneously; the entrant (unit cost `c₀ + c`, fixed entry cost `f > 0`) installs
`K₃ = R₃(K₁ + K₂)` if `K₁ + K₂ < Kᵇ` and stays out otherwise. If the inverse demand `P` is
decreasing and the incumbents' Nash equilibrium allows entry, with the entrant's net profit
`R₃(P(K₁ + K₂ + R₃) − c₀ − c) − f` nonnegative (it chose to enter), then `Π¹ + Π² ≥ Πᵇ`: there is
no underinvestment in entry deterrence. -/
theorem exercise_8_5 {P : ℝ → ℝ} {c₀ c Kb f : ℝ} {R₃ : ℝ → ℝ} (hP : Antitone P) (hf : 0 < f)
    {k₁ k₂ : SDCap}
    (hNE : ShortRunPriceCompetition.IsNashPair (miU P c₀ c R₃ Kb) (miU P c₀ c R₃ Kb) k₁ k₂)
    (hS : k₁.1 + k₂.1 < Kb) (hR : 0 ≤ R₃ (k₁.1 + k₂.1))
    (hprof : f ≤ R₃ (k₁.1 + k₂.1) * (P (k₁.1 + k₂.1 + R₃ (k₁.1 + k₂.1)) - c₀ - c)) :
    miPib P c₀ c Kb ≤ miProfit P c₀ c R₃ Kb k₁.1 k₂.1 + miProfit P c₀ c R₃ Kb k₂.1 k₁.1 := by
  obtain ⟨K₁, h₁⟩ := k₁
  obtain ⟨K₂, h₂⟩ := k₂
  simp only at hS hR hprof ⊢
  set R := R₃ (K₁ + K₂) with hRdef
  have hpr1 : miProfit P c₀ c R₃ Kb K₁ K₂ = K₁ * (P (K₁ + K₂ + R) - c₀ - c) := by
    rw [miProfit, miK3_of_lt hS]
  have hpr2 : miProfit P c₀ c R₃ Kb K₂ K₁ = K₂ * (P (K₁ + K₂ + R) - c₀ - c) := by
    rw [miProfit, add_comm K₂ K₁, miK3_of_lt hS]
  rw [hpr1, hpr2]
  rcases le_or_gt (K₁ + K₂ + R) Kb with hcase | hcase
  · -- firm 1 could raise its capacity to `Kᵇ − K₂` and deter entry
    have hdev := hNE.1 ⟨Kb - K₂, by linarith⟩
    have hv : miU P c₀ c R₃ Kb ⟨Kb - K₂, by linarith⟩ ⟨K₂, h₂⟩ =
        (Kb - K₂) * (P Kb - c₀ - c) := by
      simp only [miU, miProfit]
      rw [miK3_of_le (by linarith), show Kb - K₂ + K₂ + 0 = Kb by ring]
    have hv1 : miU P c₀ c R₃ Kb ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ = K₁ * (P (K₁ + K₂ + R) - c₀ - c) := hpr1
    rw [hv, hv1] at hdev
    have hPm : P Kb ≤ P (K₁ + K₂ + R) := hP hcase
    have : K₂ * (P Kb - c₀ - c) ≤ K₂ * (P (K₁ + K₂ + R) - c₀ - c) :=
      mul_le_mul_of_nonneg_left (by linarith) h₂
    rw [miPib]
    nlinarith
  · -- otherwise firm 1 could take the entrant's place, contradicting equilibrium
    exfalso
    have hdev := hNE.1 ⟨K₁ + R, by linarith⟩
    have hv : miU P c₀ c R₃ Kb ⟨K₁ + R, by linarith⟩ ⟨K₂, h₂⟩ =
        (K₁ + R) * (P (K₁ + K₂ + R) - c₀ - c) := by
      simp only [miU, miProfit]
      rw [miK3_of_le (by linarith), show K₁ + R + K₂ + 0 = K₁ + K₂ + R by ring]
    have hv1 : miU P c₀ c R₃ Kb ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ = K₁ * (P (K₁ + K₂ + R) - c₀ - c) := hpr1
    rw [hv, hv1] at hdev
    nlinarith

/-- **Claim** (Tirole, §8.2.2.2, p. 321, Gilbert and Vives 1986). (i) When entry is just deterred,
`K₁ + K₂ = Kᵇ`, the incumbents' profits `Kᵢ(P(Kᵇ) − c₀ − c)` add up to `Πᵇ`, and since the price
exceeds the total unit cost each incumbent's profit is strictly increasing in its own share of
`Kᵇ`: conditional on deterrence each wants to contribute as much as it can. (ii) Only
overinvestment can occur: at an entry-accommodating Nash equilibrium of the incumbents the
industry profit is not below `Πᵇ` (Exercise 8.5). -/
theorem claim_8_2_q {P : ℝ → ℝ} {c₀ c Kb f : ℝ} {R₃ : ℝ → ℝ} :
    (∀ K₁ K₂ : ℝ, K₁ + K₂ = Kb →
      K₁ * (P Kb - c₀ - c) + K₂ * (P Kb - c₀ - c) = miPib P c₀ c Kb) ∧
    (c₀ + c < P Kb → ∀ K K' : ℝ, K < K' → K * (P Kb - c₀ - c) < K' * (P Kb - c₀ - c)) ∧
    (Antitone P → 0 < f → ∀ k₁ k₂ : SDCap,
      ShortRunPriceCompetition.IsNashPair (miU P c₀ c R₃ Kb) (miU P c₀ c R₃ Kb) k₁ k₂ →
      k₁.1 + k₂.1 < Kb → 0 ≤ R₃ (k₁.1 + k₂.1) →
      f ≤ R₃ (k₁.1 + k₂.1) * (P (k₁.1 + k₂.1 + R₃ (k₁.1 + k₂.1)) - c₀ - c) →
      ¬ miProfit P c₀ c R₃ Kb k₁.1 k₂.1 + miProfit P c₀ c R₃ Kb k₂.1 k₁.1 <
        miPib P c₀ c Kb) := by
  refine ⟨fun K₁ K₂ h => by rw [miPib, ← h]; ring, fun h K K' hK => ?_, ?_⟩
  · exact mul_lt_mul_of_pos_right hK (by linarith)
  · intro hP hf k₁ k₂ hNE hS hR hprof
    exact not_lt.mpr (exercise_8_5 hP hf hNE hS hR hprof)

/-- **Exercise 8.5, a concrete example** (Tirole, p. 321). With `P(Q) = 1 − Q`, `c₀ = c = 0`,
the Spence-Dixit entrant `R₃(S) = (1 − S)/2` and `f = 1/625` (so `Kᵇ = 1 − 2√f = 23/25` and
`K₃` is exactly the entrant's best response `sdR2 f` of `StackelbergSpenceDixit`), all the
hypotheses of `exercise_8_5` hold at the entry-accommodating Nash equilibrium `K₁ = K₂ = 1/3`,
and `Πᵇ = 46/625 < 1/9 = Π¹ + Π²`. -/
theorem exercise_8_5_example :
    Antitone (fun Q : ℝ => 1 - Q) ∧ (0 : ℝ) < 1 / 625 ∧
      (∀ S, miK3 (fun S => (1 - S) / 2) (23 / 25) S = sdR2 (1 / 625) S) ∧
      ShortRunPriceCompetition.IsNashPair
        (miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25))
        (miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25))
        ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ ∧
      (1 / 3 + 1 / 3 : ℝ) < 23 / 25 ∧ (0 : ℝ) ≤ (1 - (1 / 3 + 1 / 3)) / 2 ∧
      (1 / 625 : ℝ) ≤ (1 - (1 / 3 + 1 / 3)) / 2 *
        (1 - (1 / 3 + 1 / 3 + (1 - (1 / 3 + 1 / 3)) / 2) - 0 - 0) ∧
      miPib (fun Q => 1 - Q) 0 0 (23 / 25) = 46 / 625 ∧
      miProfit (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) (1 / 3) (1 / 3) +
        miProfit (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) (1 / 3) (1 / 3) =
          1 / 9 := by
  have hval : miProfit (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) (1 / 3) (1 / 3) =
      1 / 18 := by
    rw [miProfit, miK3_of_lt (by norm_num)]; norm_num
  have hbr : ∀ x : SDCap, miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25) x
      ⟨1 / 3, by norm_num⟩ ≤ miU (fun Q => 1 - Q) 0 0 (fun S => (1 - S) / 2) (23 / 25)
      ⟨1 / 3, by norm_num⟩ ⟨1 / 3, by norm_num⟩ := by
    rintro ⟨b, hb⟩
    simp only [miU]
    rw [hval]
    rcases lt_or_ge (b + 1 / 3) (23 / 25) with h | h
    · rw [miProfit, miK3_of_lt h]
      nlinarith [sq_nonneg (b - 1 / 3)]
    · rw [miProfit, miK3_of_le h]
      nlinarith
  refine ⟨fun x y hxy => by simp only; linarith, by norm_num, fun S => ?_, ⟨hbr, hbr⟩,
    by norm_num, by norm_num, by norm_num, by rw [miPib]; norm_num, by rw [hval]; norm_num⟩
  have hsq : Real.sqrt (1 / 625) = 1 / 25 := by
    rw [show (1 / 625 : ℝ) = (1 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkb : sdKb (1 / 625) = 23 / 25 := by rw [sdKb, hsq]; norm_num
  unfold miK3 sdR2
  rw [hkb]

/-! ## Linear Cournot equilibria (used in §8.2.2.3 and Exercise 8.6) -/

/-- Cournot competition with demand `1 − Q` and unit costs `c₁`, `c₂` (weak inequalities): firm `i`
produces `(1 + cⱼ − 2cᵢ)/3` and earns its square. -/
theorem lbd_cournot {c₁ c₂ : ℝ} (h1 : 0 ≤ 1 + c₂ - 2 * c₁) (h2 : 0 ≤ 1 + c₁ - 2 * c₂) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₁ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) = ((1 + c₂ - 2 * c₁) / 3) ^ 2 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₂ * z)
        ((1 + c₁ - 2 * c₂) / 3) ((1 + c₂ - 2 * c₁) / 3) = ((1 + c₁ - 2 * c₂) / 3) ^ 2 := by
  simp only [ShortRunPriceCompetition.IsCourEqm, ShortRunPriceCompetition.IsCourBR,
    ShortRunPriceCompetition.courProfit]
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨by linarith, fun y _ => ?_⟩⟩, by ring, by ring⟩
  · nlinarith [sq_nonneg (y - (1 + c₂ - 2 * c₁) / 3)]
  · nlinarith [sq_nonneg (y - (1 + c₁ - 2 * c₂) / 3)]

/-- Cournot competition when firm 2's cost is too high to produce: `((1 − c₁)/2, 0)` is a Cournot
equilibrium with firm 1 earning the monopoly profit `((1 − c₁)/2)²`. -/
theorem lbd_cournot_mono {c₁ c₂ : ℝ} (h1 : 0 ≤ 1 - c₁) (h2 : 1 + c₁ - 2 * c₂ ≤ 0) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 - c₁) / 2) 0 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₁ * z)
        ((1 - c₁) / 2) 0 = ((1 - c₁) / 2) ^ 2 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₂ * z) 0 ((1 - c₁) / 2) =
        0 := by
  simp only [ShortRunPriceCompetition.IsCourEqm, ShortRunPriceCompetition.IsCourBR,
    ShortRunPriceCompetition.courProfit]
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨le_rfl, fun y hy => ?_⟩⟩, by ring, by ring⟩
  · nlinarith [sq_nonneg (y - (1 - c₁) / 2)]
  · nlinarith

/-! ## §8.2.2.3 Entry for buyout (p. 321) -/

/-- **Claim** (Tirole, §8.2.2.3, p. 321): "a monopoly can do at least as well as duopolists as
long as it owns the two firms' assets". After entry the firms' (post-entry) actions are
`x₁ ∈ A₁`, `x₂ ∈ A₂` with profits `U₁(x₁, x₂)`, `U₂(x₂, x₁)`; a monopoly owning both firms' assets
chooses both actions. If `(m₁, m₂)` maximises the joint profit, its profit is at least the
industry profit at any duopoly outcome, in particular at every Nash equilibrium. -/
theorem claim_8_2_r {A₁ A₂ : Type*} (U₁ : A₁ → A₂ → ℝ) (U₂ : A₂ → A₁ → ℝ) (m₁ : A₁) (m₂ : A₂)
    (hm : ∀ x₁ x₂, U₁ x₁ x₂ + U₂ x₂ x₁ ≤ U₁ m₁ m₂ + U₂ m₂ m₁) (x₁ : A₁) (x₂ : A₂) :
    U₁ x₁ x₂ + U₂ x₂ x₁ ≤ U₁ m₁ m₂ + U₂ m₂ m₁ :=
  hm x₁ x₂

/-- **Claim** (Tirole, §8.2.2.3, p. 321): the prospect of a buyout encourages entry. If the
entrant obtains its threat-point profit `U₂` plus a share `θ ≥ 0` of the gain from merging, its
post-entry payoff is at least `U₂`, strictly so if `θ > 0` and the gain is positive. -/
theorem claim_8_2_r_entrant {A₁ A₂ : Type*} (U₁ : A₁ → A₂ → ℝ) (U₂ : A₂ → A₁ → ℝ) (m₁ : A₁)
    (m₂ : A₂) (hm : ∀ x₁ x₂, U₁ x₁ x₂ + U₂ x₂ x₁ ≤ U₁ m₁ m₂ + U₂ m₂ m₁) (x₁ : A₁) (x₂ : A₂)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    U₂ x₂ x₁ ≤ U₂ x₂ x₁ + θ * (U₁ m₁ m₂ + U₂ m₂ m₁ - (U₁ x₁ x₂ + U₂ x₂ x₁)) ∧
      (0 < θ → U₁ x₁ x₂ + U₂ x₂ x₁ < U₁ m₁ m₂ + U₂ m₂ m₁ →
        U₂ x₂ x₁ < U₂ x₂ x₁ + θ * (U₁ m₁ m₂ + U₂ m₂ m₁ - (U₁ x₁ x₂ + U₂ x₂ x₁))) := by
  have := hm x₁ x₂
  refine ⟨by nlinarith, fun hθ' hgap => ?_⟩
  have : 0 < θ * (U₁ m₁ m₂ + U₂ m₂ m₁ - (U₁ x₁ x₂ + U₂ x₂ x₁)) :=
    mul_pos hθ' (by linarith)
  linarith

/-- **Claim** (Tirole, §8.2.2.3, p. 321), an example: Cournot duopoly with `P(Q) = 1 − Q` and zero
costs. The Cournot equilibrium `(1/3, 1/3)` gives industry profit `2/9`; a monopoly owning both
plants earns at most, and at `(1/4, 1/4)` exactly, `1/4 > 2/9`. -/
theorem claim_8_2_r_example :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => 0 * z) (fun z => 0 * z)
        (1 / 3) (1 / 3) ∧
      (∀ q₁ q₂ : ℝ, ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) q₁ q₂ +
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) q₂ q₁ ≤ 1 / 4) ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 4) (1 / 4) +
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 4) (1 / 4) =
          1 / 4 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 3) (1 / 3) +
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => 0 * z) (1 / 3) (1 / 3) =
          2 / 9 ∧ (2 / 9 : ℝ) < 1 / 4 := by
  obtain ⟨hE, hp1, -⟩ := lbd_cournot (c₁ := 0) (c₂ := 0) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 0 - 2 * 0) / 3 = 1 / 3 by norm_num] at hE hp1
  refine ⟨hE, fun q₁ q₂ => ?_, ?_, ?_, by norm_num⟩
  · simp only [ShortRunPriceCompetition.courProfit]
    nlinarith [sq_nonneg (q₁ + q₂ - 1 / 2)]
  · simp only [ShortRunPriceCompetition.courProfit]; norm_num
  · rw [hp1]; norm_num

/-! ## §8.2.3 Learning by doing: Exercise 8.6 (pp. 322, 354-355) -/

/-- The monopolist's two-period profit (Tirole, Exercise 8.6(i), p. 322; Answer p. 354): demand
`q = 1 − p` in periods A and B, unit cost `c` in A and `c − λqᴬ` in B, `δ = 1`:
`(1 − qᴬ − c)qᴬ + (1 − qᴮ − (c − λqᴬ))qᴮ`. -/
def lbdMono (c lam qA qB : ℝ) : ℝ := (1 - qA - c) * qA + (1 - qB - (c - lam * qA)) * qB

/-- The quadratic form `x² + y² − λxy` is nonnegative for `λ² ≤ 4`. -/
theorem lbd_form_nonneg {lam : ℝ} (hl : lam ^ 2 ≤ 4) (x y : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 - lam * x * y := by
  have h1 : 0 ≤ (1 - lam ^ 2 / 4) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
  nlinarith [sq_nonneg (x - lam * y / 2)]

/-- The quadratic form `x² + y² − λxy` is positive definite for `λ² < 4`. -/
theorem lbd_form_pos {lam : ℝ} (hl : lam ^ 2 < 4) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 + y ^ 2 - lam * x * y := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    have hx : x ≠ 0 := by tauto
    have := pow_pos (abs_pos.mpr hx) 2
    simp only [sq_abs] at this
    nlinarith
  · have h1 : 0 < (1 - lam ^ 2 / 4) * y ^ 2 :=
      mul_pos (by linarith) (pow_pos (abs_pos.mpr hy) 2 |>.trans_eq (sq_abs y))
    nlinarith [sq_nonneg (x - lam * y / 2)]

/-- **Exercise 8.6(i)** (Tirole, p. 322; Answer p. 354). For `λ² < 4` the monopolist's two-period
profit has the unique global maximum `qᴬ = qᴮ = d/(2 − λ)`, `d = 1 − c`; in particular the
first-period output is `d/(2 − λ)` (nonnegative when `d ≥ 0`, `λ < 2`). -/
theorem exercise_8_6_i {c lam : ℝ} (hl : lam ^ 2 < 4) :
    (∀ a b : ℝ, lbdMono c lam a b ≤
      lbdMono c lam ((1 - c) / (2 - lam)) ((1 - c) / (2 - lam))) ∧
    (∀ a b : ℝ, lbdMono c lam ((1 - c) / (2 - lam)) ((1 - c) / (2 - lam)) ≤ lbdMono c lam a b →
      a = (1 - c) / (2 - lam) ∧ b = (1 - c) / (2 - lam)) ∧
    (0 ≤ 1 - c → 0 ≤ (1 - c) / (2 - lam)) := by
  have hl2 : lam < 2 := by nlinarith
  set q := (1 - c) / (2 - lam) with hq
  have hne : 2 - lam ≠ 0 := (sub_pos.mpr hl2).ne'
  have hfoc : (2 - lam) * q = 1 - c := by rw [hq]; field_simp
  have key : ∀ a b : ℝ, lbdMono c lam q q - lbdMono c lam a b =
      (a - q) ^ 2 + (b - q) ^ 2 - lam * (a - q) * (b - q) := by
    intro a b
    unfold lbdMono
    linear_combination (a - q + (b - q)) * hfoc
  refine ⟨fun a b => ?_, fun a b h => ?_, fun hd => div_nonneg hd (by linarith)⟩
  · have := key a b
    have := lbd_form_nonneg hl.le (a - q) (b - q)
    linarith
  · by_contra hne
    have hne' : a - q ≠ 0 ∨ b - q ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hne ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have := key a b
    have := lbd_form_pos hl hne'
    linarith

/-- **Exercise 8.6(i), the printed claim fails for `λ ≥ 2`** (Tirole, p. 322). With `d = 1 − c > 0`
and `λ ≥ 2` the monopolist's profit is unbounded above (on equal nonnegative outputs), so there
is no optimal first-period output. -/
theorem exercise_8_6_i_printed {c lam : ℝ} (hd : 0 < 1 - c) (hl : 2 ≤ lam) :
    ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < lbdMono c lam t t := by
  intro M
  refine ⟨(|M| + 1) / (2 * (1 - c)), by positivity, ?_⟩
  set t := (|M| + 1) / (2 * (1 - c)) with ht
  have h2t : 2 * (1 - c) * t = |M| + 1 := by rw [ht]; field_simp
  have : lbdMono c lam t t = 2 * (1 - c) * t + (lam - 2) * t ^ 2 := by unfold lbdMono; ring
  rw [this, h2t]
  have : 0 ≤ (lam - 2) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
  linarith [le_abs_self M]

/-- **Exercise 8.6(ii), the second-period Cournot game** (Tirole, p. 322). With unit costs `c₁ᴮ`,
`c₂ᴮ` and `1 + cⱼᴮ − 2cᵢᴮ > 0`, the Cournot equilibrium is unique, with
`qᵢᴮ = (1 + cⱼᴮ − 2cᵢᴮ)/3` and `Πᵢᴮ = (1 + cⱼᴮ − 2cᵢᴮ)²/9` (Ch 5's `claim_5_4_j`). -/
theorem exercise_8_6_ii {c₁ c₂ : ℝ} (h1 : 0 < 1 + c₂ - 2 * c₁) (h2 : 0 < 1 + c₁ - 2 * c₂) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) ∧
      (∀ q₁ q₂, ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z)
        (fun z => c₂ * z) q₁ q₂ → q₁ = (1 + c₂ - 2 * c₁) / 3 ∧ q₂ = (1 + c₁ - 2 * c₂) / 3) ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₁ * z)
        ((1 + c₂ - 2 * c₁) / 3) ((1 + c₁ - 2 * c₂) / 3) = (1 + c₂ - 2 * c₁) ^ 2 / 9 ∧
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c₂ * z)
        ((1 + c₁ - 2 * c₂) / 3) ((1 + c₂ - 2 * c₁) / 3) = (1 + c₁ - 2 * c₂) ^ 2 / 9 := by
  have e1 : 1 + c₂ - 2 * c₁ = 1 - 2 * c₁ + c₂ := by ring
  have e2 : 1 + c₁ - 2 * c₂ = 1 - 2 * c₂ + c₁ := by ring
  rw [e1, e2]
  exact ShortRunPriceCompetition.claim_5_4_j (by linarith) (by linarith)

/-- Firm 1's two-period profit with an entrant in period B (Tirole, Exercise 8.6(ii)):
`(1 − q₁ᴬ − c)q₁ᴬ + q₁ᴮ(1 − q₁ᴮ − q₂ᴮ) − (c − λq₁ᴬ)q₁ᴮ`. -/
def lbdTot (c lam qA q₁ q₂ : ℝ) : ℝ :=
  (1 - qA - c) * qA +
    ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => (c - lam * qA) * z) q₁ q₂

/-- Firm 1's payoff in the unobserved case (a): a plan `(q₁ᴬ, q₁ᴮ)` against firm 2's `q₂ᴮ`.
Since firm 2 does not observe `q₁ᴬ`, the game is strategically simultaneous. -/
def lbdUa1 (c lam : ℝ) (x : SDCap × SDCap) (y : SDCap) : ℝ := lbdTot c lam x.1.1 x.2.1 y.1

/-- Firm 2's payoff in the unobserved case (a). -/
def lbdUa2 (c : ℝ) (y : SDCap) (x : SDCap × SDCap) : ℝ :=
  ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) y.1 x.2.1

/-- The unobserved-case first-period output `(3 + λ)d/(6 − 2λ²)`, `d = 1 − c`. -/
noncomputable def lbdQa (c lam : ℝ) : ℝ := (3 + lam) * (1 - c) / (6 - 2 * lam ^ 2)

/-- The observed-case first-period output `(9 + 4λ)d/(18 − 8λ²)`, `d = 1 − c`. -/
noncomputable def lbdQb (c lam : ℝ) : ℝ := (9 + 4 * lam) * (1 - c) / (18 - 8 * lam ^ 2)

/-- Firm 1's reduced profit in the observed case when the second-period Cournot game is interior:
`(d − q)q + (d + 2λq)²/9`. -/
noncomputable def lbdV (c lam q : ℝ) : ℝ := (1 - c - q) * q + ((1 - c + 2 * lam * q) / 3) ^ 2

theorem lbdQa_foc {c lam : ℝ} (hl : lam ^ 2 < 3) :
    (6 - 2 * lam ^ 2) * lbdQa c lam = (3 + lam) * (1 - c) := by
  have : 6 - 2 * lam ^ 2 ≠ 0 := by nlinarith
  rw [lbdQa]; field_simp

theorem lbdQb_foc {c lam : ℝ} (hl : 4 * lam ^ 2 < 9) :
    (18 - 8 * lam ^ 2) * lbdQb c lam = (9 + 4 * lam) * (1 - c) := by
  have : 18 - 8 * lam ^ 2 ≠ 0 := by nlinarith
  rw [lbdQb]; field_simp

/-- `lbdV` is maximised globally at `lbdQb` when `4λ² < 9`, with the exact quadratic gap. -/
theorem lbdV_gap {c lam : ℝ} (hl : 4 * lam ^ 2 < 9) (q : ℝ) :
    lbdV c lam (lbdQb c lam) - lbdV c lam q = (1 - 4 * lam ^ 2 / 9) * (q - lbdQb c lam) ^ 2 := by
  have hfoc := lbdQb_foc (c := c) hl
  unfold lbdV
  linear_combination ((q - lbdQb c lam) / 9) * hfoc

/-- **Exercise 8.6(ii)(a)** (Tirole, p. 322; Answer p. 354): first-period output not observed by
the entrant. For `d = 1 − c ≥ 0` and `0 ≤ λ ≤ 1`, the plan `q₁ᴬ = (3 + λ)d/(6 − 2λ²)`,
`q₁ᴮ = (d + 2λq₁ᴬ)/3` of firm 1 and `q₂ᴮ = (d − λq₁ᴬ)/3` of firm 2 form a Nash equilibrium (global
best responses over all nonnegative plans). The first-order conditions are the Answer's
`(1 − c − 2q₁ᴬ) + λq₁ᴮ = 0` with `q₁ᴮ = (1 − c + 2λq̄₁ᴬ)/3` at `q̄₁ᴬ = q₁ᴬ`; firm 2's quantity is
the Cournot one at the anticipated cost `c − λq̄₁ᴬ`. For `λ > 1` firm 2's formula would be
negative. -/
theorem exercise_8_6_ii_a {c lam : ℝ} (hd : 0 ≤ 1 - c) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∃ (hA : 0 ≤ lbdQa c lam) (hB : 0 ≤ (1 - c + 2 * lam * lbdQa c lam) / 3)
      (h2 : 0 ≤ (1 - c - lam * lbdQa c lam) / 3),
      ShortRunPriceCompetition.IsNashPair (lbdUa1 c lam) (lbdUa2 c)
        (⟨lbdQa c lam, hA⟩, ⟨(1 - c + 2 * lam * lbdQa c lam) / 3, hB⟩)
        ⟨(1 - c - lam * lbdQa c lam) / 3, h2⟩ ∧
      (1 - c - 2 * lbdQa c lam) + lam * ((1 - c + 2 * lam * lbdQa c lam) / 3) = 0 ∧
      (1 - c - lam * lbdQa c lam) / 3 = (1 + (c - lam * lbdQa c lam) - 2 * c) / 3 := by
  have hl3 : lam ^ 2 < 3 := by nlinarith
  have hden : 0 < 6 - 2 * lam ^ 2 := by nlinarith
  have hfoc := lbdQa_foc (c := c) hl3
  set qa := lbdQa c lam with hqa
  have hA : 0 ≤ qa := by rw [hqa, lbdQa]; positivity
  have hle : lam * qa ≤ 1 - c := by
    have h6 : (6 - 2 * lam ^ 2) * (lam * qa) ≤ (6 - 2 * lam ^ 2) * (1 - c) := by
      have : (6 - 2 * lam ^ 2) * (lam * qa) = lam * (3 + lam) * (1 - c) := by
        linear_combination lam * hfoc
      rw [this]
      have : 0 ≤ (1 - c) * ((1 - lam) * (lam + 2)) := mul_nonneg hd (by nlinarith)
      nlinarith
    exact le_of_mul_le_mul_left h6 hden
  have hB : 0 ≤ (1 - c + 2 * lam * qa) / 3 := by
    have := mul_nonneg hl0 hA; linarith
  have h2 : 0 ≤ (1 - c - lam * qa) / 3 := by linarith
  have hfoc1 : (1 - c - 2 * qa) + lam * ((1 - c + 2 * lam * qa) / 3) = 0 := by
    linear_combination (-1 / 3 : ℝ) * hfoc
  refine ⟨hA, hB, h2, ⟨?_, ?_⟩, hfoc1, by ring⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [lbdUa1, lbdTot, ShortRunPriceCompetition.courProfit]
    have hform := lbd_form_nonneg (lam := lam) (by nlinarith) (a - qa)
      (b - (1 - c + 2 * lam * qa) / 3)
    nlinarith [hfoc1]
  · rintro ⟨y, hy⟩
    simp only [lbdUa2, ShortRunPriceCompetition.courProfit]
    nlinarith [sq_nonneg (y - (1 - c - lam * qa) / 3)]

/-- Firm 1's second-period output in the observed case: Cournot if firm 2 is active
(`λq ≤ d`), monopoly otherwise. -/
noncomputable def lbdS1 (c lam q : ℝ) : ℝ :=
  if lam * q ≤ 1 - c then (1 - c + 2 * lam * q) / 3 else (1 - c + lam * q) / 2

/-- Firm 2's second-period output in the observed case. -/
noncomputable def lbdS2 (c lam q : ℝ) : ℝ :=
  if lam * q ≤ 1 - c then (1 - c - lam * q) / 3 else 0

theorem lbdS1_nonneg {c lam q : ℝ} (hd : 0 ≤ 1 - c) (hl : 0 ≤ lam) (hq : 0 ≤ q) :
    0 ≤ lbdS1 c lam q := by
  have := mul_nonneg hl hq
  unfold lbdS1; split_ifs <;> linarith

theorem lbdS2_nonneg (c lam q : ℝ) : 0 ≤ lbdS2 c lam q := by
  unfold lbdS2; split_ifs with h
  · linarith
  · exact le_rfl

/-- In each second-period subgame of the observed case, `(lbdS1, lbdS2)` is a Cournot equilibrium
and firm 1's total profit is at most `lbdV`, with equality when firm 2 is active. -/
theorem lbd_subgame {c lam q : ℝ} (hd : 0 ≤ 1 - c) (hl : 0 ≤ lam) (hq : 0 ≤ q) :
    ShortRunPriceCompetition.IsCourEqm (fun Q => 1 - Q) (fun z => (c - lam * q) * z)
        (fun z => c * z) (lbdS1 c lam q) (lbdS2 c lam q) ∧
      lbdTot c lam q (lbdS1 c lam q) (lbdS2 c lam q) ≤ lbdV c lam q ∧
      (lam * q ≤ 1 - c → lbdTot c lam q (lbdS1 c lam q) (lbdS2 c lam q) = lbdV c lam q) := by
  have hlq := mul_nonneg hl hq
  rcases le_or_gt (lam * q) (1 - c) with h | h
  · have hs1 : lbdS1 c lam q = (1 + c - 2 * (c - lam * q)) / 3 := by
      simp only [lbdS1, h, ↓reduceIte]; ring
    have hs2 : lbdS2 c lam q = (1 + (c - lam * q) - 2 * c) / 3 := by
      simp only [lbdS2, h, ↓reduceIte]; ring
    obtain ⟨hE, hp, -⟩ := lbd_cournot (c₁ := c - lam * q) (c₂ := c) (by linarith) (by linarith)
    have hv : lbdTot c lam q (lbdS1 c lam q) (lbdS2 c lam q) = lbdV c lam q := by
      rw [lbdTot, hs1, hs2, hp, lbdV]; ring
    exact ⟨hs1 ▸ hs2 ▸ hE, hv.le, fun _ => hv⟩
  · have hs1 : lbdS1 c lam q = (1 - (c - lam * q)) / 2 := by
      unfold lbdS1; split_ifs with h'
      · linarith
      · ring
    have hs2 : lbdS2 c lam q = 0 := by
      unfold lbdS2; split_ifs with h'
      · linarith
      · rfl
    obtain ⟨hE, hp, -⟩ := lbd_cournot_mono (c₁ := c - lam * q) (c₂ := c) (by linarith)
      (by linarith)
    refine ⟨hs1 ▸ hs2 ▸ hE, ?_, fun h' => absurd h' (not_le.mpr h)⟩
    rw [lbdTot, hs1, hs2, hp, lbdV]
    nlinarith

/-- **Exercise 8.6(ii)(b)** (Tirole, p. 322; Answer p. 354): first-period output observed by the
entrant. For `d = 1 − c ≥ 0`, `λ ≥ 0` and `4λ² + 3λ ≤ 6` (so that `4λ² < 9`, firm 1's reduced
profit is concave, and firm 2 is active at the optimum), there is a subgame-perfect equilibrium
of the two-stage game (Ch 5's `IsTwoStageSPE`; firm 2 has no first-stage move) in which every
second-period subgame is played as the Cournot equilibrium and `q₁ᴬ = (9 + 4λ)d/(18 − 8λ²)`; its
first-order condition is the Answer's `(1 − c − 2q₁ᴬ) + (dΠ₁ᴮ/dc₁ᴮ)(dc₁ᴮ/dq₁ᴬ) = 0` with
`dΠ₁ᴮ/dc₁ᴮ = −4(1 + c₂ᴮ − 2c₁ᴮ)/9` and `dc₁ᴮ/dq₁ᴬ = −λ`, i.e.
`(1 − c − 2q₁ᴬ) + (4λ/9)(d + 2λq₁ᴬ) = 0`. -/
theorem exercise_8_6_ii_b {c lam : ℝ} (hd : 0 ≤ 1 - c) (hl0 : 0 ≤ lam)
    (hl : 4 * lam ^ 2 + 3 * lam ≤ 6) :
    ∃ (hq : 0 ≤ lbdQb c lam) (s₁ s₂ : SDCap × Unit → SDCap),
      ShortRunPriceCompetition.IsTwoStageSPE
        (fun h a₁ a₂ => lbdTot c lam h.1.1 a₁.1 a₂.1)
        (fun _ a₂ a₁ => ShortRunPriceCompetition.courProfit (fun Q => 1 - Q)
          (fun z => c * z) a₂.1 a₁.1)
        ⟨lbdQb c lam, hq⟩ () s₁ s₂ ∧
      (∀ h, (s₁ h).1 = lbdS1 c lam h.1.1 ∧ (s₂ h).1 = lbdS2 c lam h.1.1) ∧
      lam * lbdQb c lam ≤ 1 - c ∧
      (1 - c - 2 * lbdQb c lam) + 4 * lam / 9 * (1 - c + 2 * lam * lbdQb c lam) = 0 := by
  have hl9 : 4 * lam ^ 2 < 9 := by nlinarith
  have hden : 0 < 18 - 8 * lam ^ 2 := by nlinarith
  have hfoc := lbdQb_foc (c := c) hl9
  have hq : 0 ≤ lbdQb c lam := by rw [lbdQb]; positivity
  have hle : lam * lbdQb c lam ≤ 1 - c := by
    have h6 : (18 - 8 * lam ^ 2) * (lam * lbdQb c lam) ≤ (18 - 8 * lam ^ 2) * (1 - c) := by
      have : (18 - 8 * lam ^ 2) * (lam * lbdQb c lam) = lam * (9 + 4 * lam) * (1 - c) := by
        linear_combination lam * hfoc
      rw [this]
      have : 0 ≤ (1 - c) * (3 * (6 - 4 * lam ^ 2 - 3 * lam)) := mul_nonneg hd (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h6 hden
  let s₁ : SDCap × Unit → SDCap := fun h => ⟨lbdS1 c lam h.1.1, lbdS1_nonneg hd hl0 h.1.2⟩
  let s₂ : SDCap × Unit → SDCap := fun h => ⟨lbdS2 c lam h.1.1, lbdS2_nonneg c lam h.1.1⟩
  have hsub : ∀ h : SDCap × Unit, ShortRunPriceCompetition.IsNashPair
      (fun a₁ a₂ : SDCap => lbdTot c lam h.1.1 a₁.1 a₂.1)
      (fun a₂ a₁ : SDCap => ShortRunPriceCompetition.courProfit (fun Q => 1 - Q)
        (fun z => c * z) a₂.1 a₁.1) (s₁ h) (s₂ h) := by
    intro h
    obtain ⟨⟨hE1, hE1'⟩, ⟨hE2, hE2'⟩⟩ := (lbd_subgame (c := c) hd hl0 h.1.2).1
    refine ⟨fun b => ?_, fun b => hE2' b.1 b.2⟩
    simp only [lbdTot]
    linarith [hE1' b.1 b.2]
  have hval : lbdTot c lam (lbdQb c lam) (lbdS1 c lam (lbdQb c lam))
      (lbdS2 c lam (lbdQb c lam)) = lbdV c lam (lbdQb c lam) :=
    (lbd_subgame (c := c) hd hl0 hq).2.2 hle
  refine ⟨hq, s₁, s₂, ⟨hsub, fun y t => ?_, fun y t => ?_⟩, fun _ => ⟨rfl, rfl⟩, hle, ?_⟩
  · have h1 := (hsub (y, ())).1 (t (y, ()))
    have h2 := (lbd_subgame (c := c) hd hl0 y.2).2.1
    have h3 := lbdV_gap (c := c) hl9 y.1
    have h4 : 0 ≤ (1 - 4 * lam ^ 2 / 9) * (y.1 - lbdQb c lam) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    simp only at h1 ⊢
    change _ ≤ lbdTot c lam (lbdQb c lam) (lbdS1 c lam (lbdQb c lam))
      (lbdS2 c lam (lbdQb c lam))
    rw [hval]
    change _ ≤ lbdTot c lam y.1 (lbdS1 c lam y.1) (lbdS2 c lam y.1) at h1
    linarith
  · exact (hsub (⟨lbdQb c lam, hq⟩, y)).2 (t (⟨lbdQb c lam, hq⟩, y))
  · linear_combination (-1 / 9 : ℝ) * hfoc

/-- **Exercise 8.6(ii), comparison** (Tirole, p. 322; Answer p. 354): on the common region
`0 < λ`, `4λ² + 3λ ≤ 6`, with `d = 1 − c > 0`, first-period output is strictly higher when it is
observed: `(3 + λ)d/(6 − 2λ²) < (9 + 4λ)d/(18 − 8λ²)`; the difference of the cross products is
`6λ(1 + λ)d`. -/
theorem exercise_8_6_ii_compare {c lam : ℝ} (hd : 0 < 1 - c) (hl0 : 0 < lam)
    (hl : 4 * lam ^ 2 + 3 * lam ≤ 6) : lbdQa c lam < lbdQb c lam := by
  have h1 : 0 < 6 - 2 * lam ^ 2 := by nlinarith
  have h2 : 0 < 18 - 8 * lam ^ 2 := by nlinarith
  rw [lbdQa, lbdQb, div_lt_div_iff₀ h1 h2]
  have : 0 < (1 - c) * (6 * lam * (1 + lam)) := by positivity
  nlinarith

/-- **Exercise 8.6(ii), firm 1 gains when firm 2 observes its first-period output** (Tirole,
Answer p. 355). On the region of `exercise_8_6_ii_compare`, firm 1's equilibrium profit in the
unobserved case equals `lbdV` at the unobserved output `(3 + λ)d/(6 − 2λ²)`, and is strictly
below `lbdV` at the observed output `(9 + 4λ)d/(18 − 8λ²)`, which is its equilibrium profit in
the observed case (`lbd_subgame`, `exercise_8_6_ii_b`). -/
theorem exercise_8_6_ii_gain {c lam : ℝ} (hd : 0 < 1 - c) (hl0 : 0 < lam)
    (hl : 4 * lam ^ 2 + 3 * lam ≤ 6) :
    lbdTot c lam (lbdQa c lam) ((1 - c + 2 * lam * lbdQa c lam) / 3)
        ((1 - c - lam * lbdQa c lam) / 3) = lbdV c lam (lbdQa c lam) ∧
      lbdV c lam (lbdQa c lam) < lbdV c lam (lbdQb c lam) := by
  have hl9 : 4 * lam ^ 2 < 9 := by nlinarith
  refine ⟨by simp only [lbdTot, ShortRunPriceCompetition.courProfit, lbdV]; ring, ?_⟩
  have hgap := lbdV_gap (c := c) hl9 (lbdQa c lam)
  have hlt := exercise_8_6_ii_compare hd hl0 hl
  have : 0 < (1 - 4 * lam ^ 2 / 9) * (lbdQa c lam - lbdQb c lam) ^ 2 :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-- **Exercise 8.6(ii), fixed cost of entry** (Tirole, p. 322; Answer p. 355). In the observed
case firm 2's second-period profit `(d − λq₁ᴬ)²/9` (zero once `λq₁ᴬ ≥ d`) is nonincreasing in
`q₁ᴬ`, an output `q₁ᴬ = d/λ` leaves it zero, so with a fixed entry cost `f > 0` entry can be
deterred; and if entry is profitable at the accommodating output `(9 + 4λ)d/(18 − 8λ²)`, every
entry-deterring output exceeds it: firm 1 must push its output beyond that level to deter. -/
theorem exercise_8_6_ii_fixed_cost {c lam f : ℝ} (hd : 0 ≤ 1 - c) (hl0 : 0 < lam) :
    (∀ q q', 0 ≤ q → q ≤ q' →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q')
          (lbdS1 c lam q') ≤
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
          (lbdS1 c lam q)) ∧
    ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z)
      (lbdS2 c lam ((1 - c) / lam)) (lbdS1 c lam ((1 - c) / lam)) = 0 ∧
    (∀ q, 0 ≤ q →
      f < ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z)
        (lbdS2 c lam (lbdQb c lam)) (lbdS1 c lam (lbdQb c lam)) →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
        (lbdS1 c lam q) - f < 0 → lbdQb c lam < q) := by
  have hpr : ∀ q, 0 ≤ q →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
        (lbdS1 c lam q) = (max (1 - c - lam * q) 0 / 3) ^ 2 := by
    intro q hq
    simp only [ShortRunPriceCompetition.courProfit, lbdS1, lbdS2]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have hmono : ∀ q q', 0 ≤ q → q ≤ q' →
      ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q')
          (lbdS1 c lam q') ≤
        ShortRunPriceCompetition.courProfit (fun Q => 1 - Q) (fun z => c * z) (lbdS2 c lam q)
          (lbdS1 c lam q) := by
    intro q q' hq hqq
    rw [hpr q hq, hpr q' (hq.trans hqq)]
    have hm : max (1 - c - lam * q') 0 ≤ max (1 - c - lam * q) 0 :=
      max_le_max (by nlinarith) le_rfl
    have h0 : 0 ≤ max (1 - c - lam * q') 0 := le_max_right _ _
    have h1 : max (1 - c - lam * q') 0 / 3 ≤ max (1 - c - lam * q) 0 / 3 := by linarith
    exact pow_le_pow_left₀ (by linarith) h1 2
  refine ⟨hmono, ?_, fun q hq hf hdet => ?_⟩
  · rw [hpr _ (div_nonneg hd hl0.le), mul_div_cancel₀ _ hl0.ne']; simp
  · by_contra hc
    have := hmono q (lbdQb c lam) hq (not_lt.mp hc)
    linarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A taxonomy of business strategies

Tirole, §8.3 (pp. 323–328: §8.3.1 deterrence, §8.3.2 accommodation, §8.3.3 inducement of exit)
and the Answer to Exercise 8.7 (p. 355).

* The two-period model: second-stage profits `Π¹(K₁, x₁, x₂)`, `Π²(K₁, x₁, x₂)`, second-stage
  Nash equilibria `x₁*(K₁), x₂*(K₁)` (`TaxSecondStageNash`, built on Ch 5's `IsNashPair`),
  the entrant's and incumbent's reduced profits `taxEntrant`, `taxIncumbent`; deterrence and
  accommodation (`claim_8_3_a`); the stability notion (`IsStableAdjustment`), its exact
  characterisation for linear reaction functions (`tax_affine_stable_iff`), footnote 37
  (`footnote_8_37`, `footnote_8_37_stable`, `footnote_8_37_counterexample`), figure 8.8.
* Deterrence: just deterring (`claim_8_3_b`), footnote 38 (theorem of the maximum via a closed
  graph, `footnote_8_38_continuous`; the blockade argument `footnote_8_38`), the envelope
  decomposition into direct and strategic effects (`claim_8_3_c`), tough/soft and the animal
  taxonomy (`claim_8_3_d`), the open-loop comparison (`footnote_8_40`, `footnote_8_40_deriv`),
  the reaction-curve shift (`footnote_8_42`, `claim_8_3_e`).
* Accommodation: the decomposition (`claim_8_3_f`), the open-loop comparison under strict
  concavity (`footnote_8_44`), the sign rule (`claim_8_3_g`, `footnote_8_45`), the four cases
  (`claim_8_3_h`), figure 8.10 as a total function `taxTable` with `figure_8_10` and its
  derivation from the sign rule `figure_8_10_correct`; inducement of exit (`claim_8_3_i`).
* The modified Spence–Dixit game, linear instances in quantities (`tsdQ₁`, `tsdQ₂`) and in prices
  (`tsdP₁`, `tsdP₂`): global second-stage Nash equilibria, toughness, top dog / puppy dog, and
  Exercise 8.7 (`exercise_8_7`, `exercise_8_7_instance`); the clientele example.
* §8.5 (prices versus quantities) is in `TIOEntryAccommodationExit.PricesVersusQuantities`.

Departures (see the corrections file): footnote 37's condition is the local stability condition
only when the reaction curves slope the same way; footnote 40's informal comparison is pinned to
"entry would occur at the open-loop level"; footnote 38's theorem of the maximum is proved for
compact action spaces via a closed graph.
-/

namespace TIO.EntryAccommodationExit

/-! ## The two-period model (p. 323) -/

/-- The entrant's reduced-form second-period profit `Π²(K₁, x₁*(K₁), x₂*(K₁))` (Tirole, §8.3,
p. 324); `P₂ K x₁ x₂` is `Π²(K₁, x₁, x₂)`, entry cost included. -/
def taxEntrant (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : ℝ := P₂ K (x₁ K) (x₂ K)

/-- The incumbent's reduced-form profit under entry `Π¹(K₁, x₁*(K₁), x₂*(K₁))` (Tirole, §8.3.2,
p. 326). -/
def taxIncumbent (P₁ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : ℝ := P₁ K (x₁ K) (x₂ K)

/-- **Model** (Tirole, §8.3, p. 323): for every first-period choice `K₁`, the post-entry
choices `x₁*(K₁)`, `x₂*(K₁)` form a Nash equilibrium (Ch 5's `IsNashPair`, global best
responses) of the simultaneous second-period game with profits `Π¹(K₁, ·, ·)`, `Π²(K₁, ·, ·)`. -/
def TaxSecondStageNash (P₁ P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∀ K, ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b) (fun b a => P₂ K a b) (x₁ K)
    (x₂ K)

/-- **Model** (Tirole, §8.3, p. 323): the post-entry Nash equilibrium is unique. -/
def TaxUniqueSecondStage (P₁ P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  TaxSecondStageNash P₁ P₂ x₁ x₂ ∧ ∀ K a b,
    ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b) (fun b a => P₂ K a b) a b →
      a = x₁ K ∧ b = x₂ K

/-- Entry is **deterred** by `K₁` (Tirole, §8.3, p. 324): `Π²(K₁, x₁*(K₁), x₂*(K₁)) ≤ 0`. -/
def IsEntryDeterred (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  taxEntrant P₂ x₁ x₂ K ≤ 0

/-- Entry is **accommodated** at `K₁` (Tirole, §8.3, p. 324): `Π²(K₁, x₁*(K₁), x₂*(K₁)) > 0`. -/
def IsEntryAccommodated (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  0 < taxEntrant P₂ x₁ x₂ K

/-- Entry is **blockaded** (Tirole, §8.3, p. 324): some monopoly choice of `K₁` (a global
maximiser of the reduced monopoly profit `M(K₁) = Π¹ᵐ(K₁, x₁ᵐ(K₁))`) deters entry. -/
def IsEntryBlockaded (M : ℝ → ℝ) (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∃ K, (∀ K', M K' ≤ M K) ∧ IsEntryDeterred P₂ x₁ x₂ K

/-- **Claim** (Tirole, §8.3, p. 324): every `K₁` either deters or accommodates entry, never both;
the blockaded case is a case of deterrence. -/
theorem claim_8_3_a (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (M : ℝ → ℝ) :
    (∀ K, IsEntryDeterred P₂ x₁ x₂ K ↔ ¬ IsEntryAccommodated P₂ x₁ x₂ K) ∧
      (IsEntryBlockaded M P₂ x₁ x₂ → ∃ K, IsEntryDeterred P₂ x₁ x₂ K) := by
  refine ⟨fun K => ?_, fun ⟨K, _, hK⟩ => ⟨K, hK⟩⟩
  unfold IsEntryDeterred IsEntryAccommodated
  exact not_lt.symm

/-! ## Stability of the second-period equilibrium (pp. 323–324, footnote 37, figure 8.8) -/

open Filter Topology in
/-- **Stability** (Tirole, §8.3, pp. 323–324). Firm 1 picks an arbitrary `x₁`, firm 2 reacts
with `R₂(x₁)`, firm 1 reacts with `R₁(R₂(x₁))`, and so forth (myopic adjustment, or rational
firms with `δ = 0`). The equilibrium `(a₁, a₂)` is stable if this process converges to it from
any initial position: firm 1's choices `(R₁ ∘ R₂)ⁿ(x₁)` tend to `a₁` and firm 2's replies tend
to `a₂`. -/
def IsStableAdjustment (R₁ R₂ : ℝ → ℝ) (a₁ a₂ : ℝ) : Prop :=
  ∀ x₀ : ℝ, Tendsto (fun n : ℕ => (R₁ ∘ R₂)^[n] x₀) atTop (𝓝 a₁) ∧
    Tendsto (fun n : ℕ => R₂ ((R₁ ∘ R₂)^[n] x₀)) atTop (𝓝 a₂)

/-- A linear reaction function through the equilibrium: `R(x) = a + r (x − b)`, slope `r`. -/
def taxAffine (a b r x : ℝ) : ℝ := a + r * (x - b)

theorem taxAffine_iterate (a₁ a₂ r₁ r₂ x : ℝ) (n : ℕ) :
    (taxAffine a₁ a₂ r₁ ∘ taxAffine a₂ a₁ r₂)^[n] x = a₁ + (r₁ * r₂) ^ n * (x - a₁) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.comp_apply, taxAffine]
    ring

open Filter Topology in
/-- Linear reaction functions with slopes `r₁ = R₁'`, `r₂ = R₂'`: the adjustment process is
stable iff `|r₁ r₂| < 1`. -/
theorem tax_affine_stable_iff (a₁ a₂ r₁ r₂ : ℝ) :
    IsStableAdjustment (taxAffine a₁ a₂ r₁) (taxAffine a₂ a₁ r₂) a₁ a₂ ↔ |r₁ * r₂| < 1 := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have h1 := (h (a₁ + 1)).1
    simp only [taxAffine_iterate, add_sub_cancel_left, mul_one] at h1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 1 one_pos
    have hd := hN N le_rfl
    rw [Real.dist_eq, add_sub_cancel_left, abs_pow] at hd
    linarith [one_le_pow₀ (n := N) hge]
  · intro hlt x₀
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt
    have h1 : Tendsto (fun n : ℕ => a₁ + (r₁ * r₂) ^ n * (x₀ - a₁)) atTop (𝓝 a₁) := by
      simpa using (hp.mul_const (x₀ - a₁)).const_add a₁
    refine ⟨by simpa only [taxAffine_iterate] using h1, ?_⟩
    have h2 : Tendsto (fun n : ℕ => taxAffine a₂ a₁ r₂ (a₁ + (r₁ * r₂) ^ n * (x₀ - a₁))) atTop
        (𝓝 (taxAffine a₂ a₁ r₂ a₁)) :=
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto
        a₁).comp h1
    simpa only [taxAffine_iterate, taxAffine, sub_self, mul_zero, add_zero] using h2

/-- **Footnote 37** (Tirole, §8.3, p. 324). With `Π¹₁₁ < 0` and `Π²₂₂ < 0`, the reaction slopes
are `R₁' = Π¹₁₂/(−Π¹₁₁)` and `R₂' = Π²₁₂/(−Π²₂₂)` (Ch 5's equation (5), `introII_eq_5`), and
Tirole's condition `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂` is exactly `R₁'R₂' < 1` (the slope comparison of the
hint). -/
theorem footnote_8_37 {d₁₁ d₁₂ e₂₂ e₁₂ : ℝ} (h₁ : d₁₁ < 0) (h₂ : e₂₂ < 0) :
    d₁₂ * e₁₂ < d₁₁ * e₂₂ ↔ d₁₂ / -d₁₁ * (e₁₂ / -e₂₂) < 1 := by
  have hp : 0 < -d₁₁ * -e₂₂ := mul_pos (neg_pos.2 h₁) (neg_pos.2 h₂)
  rw [div_mul_div_comm, div_lt_one hp, neg_mul_neg]

/-- **Footnote 37** (Tirole, §8.3, p. 324), local stability. For linear reaction functions that
slope the same way (`r₁ r₂ ≥ 0`, strategic substitutes for both or complements for both), the
adjustment process is stable iff `r₁ r₂ < 1`, i.e. iff `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂`. -/
theorem footnote_8_37_stable (a₁ a₂ : ℝ) {r₁ r₂ : ℝ} (h : 0 ≤ r₁ * r₂) :
    IsStableAdjustment (taxAffine a₁ a₂ r₁) (taxAffine a₂ a₁ r₂) a₁ a₂ ↔ r₁ * r₂ < 1 := by
  rw [tax_affine_stable_iff, abs_of_nonneg h]

/-- **Footnote 37** (Tirole, §8.3, p. 324), counterexample: when the reaction curves slope in
opposite directions the printed condition is not sufficient. With `Π¹₁₁ = Π²₂₂ = −1`,
`Π¹₁₂ = 2`, `Π²₁₂ = −1` (so `R₁' = 2`, `R₂' = −1`) the condition `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂` holds but
the adjustment process is not stable. -/
theorem footnote_8_37_counterexample (a₁ a₂ : ℝ) :
    (2 : ℝ) * (-1) < (-1) * (-1) ∧
      ¬ IsStableAdjustment (taxAffine a₁ a₂ 2) (taxAffine a₂ a₁ (-1)) a₁ a₂ := by
  refine ⟨by norm_num, ?_⟩
  rw [tax_affine_stable_iff]
  norm_num

/-- **Figure 8.8** (Tirole, §8.3, p. 324): stable second-period equilibria with strategic
substitutes (both reaction curves downward sloping, `R₁' = R₂' = −1/2`, `R₁` steeper in the
`(x₁, x₂)` plane) and with strategic complements (`R₁' = R₂' = 1/2`). -/
theorem figure_8_8 (a₁ a₂ : ℝ) :
    IsStableAdjustment (taxAffine a₁ a₂ (-1 / 2)) (taxAffine a₂ a₁ (-1 / 2)) a₁ a₂ ∧
      IsStableAdjustment (taxAffine a₁ a₂ (1 / 2)) (taxAffine a₂ a₁ (1 / 2)) a₁ a₂ := by
  constructor <;> rw [tax_affine_stable_iff] <;> norm_num [abs_of_pos]

/-! ## Partial derivatives in `(K₁, x₁, x₂)` and the envelope theorem -/

/-- The linear form `(k, u, v) ↦ g_K k + g₁ u + g₂ v`: the total derivative of a function of
`(K₁, x₁, x₂)` with partial derivatives `g_K`, `g₁`, `g₂`. -/
noncomputable def taxLin (gK g₁ g₂ : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  gK • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    g₁ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    g₂ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem taxLin_apply (gK g₁ g₂ : ℝ) (v : ℝ × ℝ × ℝ) :
    taxLin gK g₁ g₂ v = gK * v.1 + g₁ * v.2.1 + g₂ * v.2.2 := by
  simp [taxLin]

/-- `F(K₁, x₁, x₂)` is (Fréchet) differentiable at `(K, a, b)` with partial derivatives
`∂F/∂K₁ = g_K`, `∂F/∂x₁ = g₁`, `∂F/∂x₂ = g₂` (Tirole's "these functions are assumed to be
differentiable", p. 323). -/
def HasTaxPartials (F : ℝ → ℝ → ℝ → ℝ) (gK g₁ g₂ K a b : ℝ) : Prop :=
  HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂) (K, a, b)

/-- The chain rule along the equilibrium path `K ↦ (K, y₁(K), y₂(K))`. -/
theorem tax_chain {F : ℝ → ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {K gK g₁ g₂ d₁ d₂ : ℝ}
    (hF : HasTaxPartials F gK g₁ g₂ K (y₁ K) (y₂ K)) (h₁ : HasDerivAt y₁ d₁ K)
    (h₂ : HasDerivAt y₂ d₂ K) :
    HasDerivAt (fun k => F k (y₁ k) (y₂ k)) (gK + g₁ * d₁ + g₂ * d₂) K := by
  have hp : HasDerivAt (fun k => (k, y₁ k, y₂ k)) ((1 : ℝ), d₁, d₂) K :=
    (hasDerivAt_id' K).prodMk (h₁.prodMk h₂)
  have hF' : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂)
      (K, y₁ K, y₂ K) := hF
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun k => (k, y₁ k, y₂ k)) K hF' hp
  rw [taxLin_apply, mul_one] at hc
  exact hc

/-- The partial derivative in `x₁`. -/
theorem tax_partial₁ {F : ℝ → ℝ → ℝ → ℝ} {gK g₁ g₂ K a b : ℝ}
    (hF : HasTaxPartials F gK g₁ g₂ K a b) : HasDerivAt (fun x => F K x b) g₁ a := by
  have hp : HasDerivAt (fun x : ℝ => (K, x, b)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_const a K).prodMk ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
  have hF' : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂)
      (K, a, b) := hF
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (K, x, b)) a hF' hp
  rw [taxLin_apply] at hc
  simp only [mul_zero, mul_one, add_zero, zero_add] at hc
  exact hc

/-- The partial derivative in `x₂`. -/
theorem tax_partial₂ {F : ℝ → ℝ → ℝ → ℝ} {gK g₁ g₂ K a b : ℝ}
    (hF : HasTaxPartials F gK g₁ g₂ K a b) : HasDerivAt (fun x => F K a x) g₂ b := by
  have hp : HasDerivAt (fun x : ℝ => (K, a, x)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b K).prodMk ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
  have hF' : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂)
      (K, a, b) := hF
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (K, a, x)) b hF' hp
  rw [taxLin_apply] at hc
  simp only [mul_zero, mul_one, add_zero, zero_add] at hc
  exact hc

/-! ## §8.3.1 Deterrence of entry (pp. 324–326) -/

/-- The incumbent's optimal deterring choice (Tirole, §8.3.1, p. 324): `K` maximises the reduced
monopoly profit `M(K₁) = Π¹ᵐ(K₁, x₁ᵐ(K₁))` among the choices with `D(K₁) ≤ 0`, where `D` is the
entrant's reduced profit `Π²(K₁, x₁*(K₁), x₂*(K₁))`. -/
def IsOptimalDeterrence (D M : ℝ → ℝ) (K : ℝ) : Prop :=
  D K ≤ 0 ∧ ∀ K', D K' ≤ 0 → M K' ≤ M K

open Topology in
/-- **Footnote 38** (Tirole, §8.3.1, p. 324), the theorem of the maximum. Mathlib has no Berge
maximum theorem; the property needed is proved via closed graphs (`continuous_of_isClosed_graph`).
If the second-period actions lie in a compact Hausdorff space `X`, `Π¹` and `Π²` are jointly
continuous, and for every `K₁` the second-period Nash equilibrium `x*(K₁)` is unique, then
`K₁ ↦ x*(K₁)` is continuous, and hence so is `K₁ ↦ Π²(K₁, x₁*(K₁), x₂*(K₁))`. -/
theorem footnote_8_38_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {P₁ P₂ : ℝ → X → X → ℝ} {x : ℝ → X × X}
    (hP₁ : Continuous fun v : ℝ × X × X => P₁ v.1 v.2.1 v.2.2)
    (hP₂ : Continuous fun v : ℝ × X × X => P₂ v.1 v.2.1 v.2.2)
    (hN : ∀ K, ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b) (fun b a => P₂ K a b)
      (x K).1 (x K).2)
    (hU : ∀ K a b, ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b)
      (fun b a => P₂ K a b) a b → (a, b) = x K) :
    Continuous x ∧ Continuous fun K => P₂ K (x K).1 (x K).2 := by
  have hgraph : Function.graph x = (⋂ b : X, {p : ℝ × X × X | P₁ p.1 b p.2.2 ≤ P₁ p.1 p.2.1 p.2.2})
      ∩ ⋂ b : X, {p : ℝ × X × X | P₂ p.1 p.2.1 b ≤ P₂ p.1 p.2.1 p.2.2} := by
    ext ⟨K, y⟩
    simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      exact ⟨(hN K).1, (hN K).2⟩
    · rintro ⟨h1, h2⟩
      exact (hU K y.1 y.2 ⟨h1, h2⟩).symm
  have hx : Continuous x := by
    refine continuous_of_isClosed_graph ?_
    rw [hgraph]
    refine (isClosed_iInter fun b => isClosed_le ?_ ?_).inter
      (isClosed_iInter fun b => isClosed_le ?_ ?_)
    · exact hP₁.comp (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_snd.comp continuous_snd)))
    · exact hP₁
    · exact hP₂.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        continuous_const))
    · exact hP₂
  exact ⟨hx, hP₂.comp (continuous_id.prodMk hx)⟩

/-- An instance of footnote 38's hypotheses: actions in `[0, 1]`, `Π¹ = −x₁²`, `Π² = −x₂² + K₁`,
with the unique second-period equilibrium `(0, 0)`. -/
theorem footnote_8_38_instance :
    let z : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    (∀ K, ShortRunPriceCompetition.IsNashPair
      (fun a b : Set.Icc (0 : ℝ) 1 => (fun _ (a _ : Set.Icc (0 : ℝ) 1) => -(a : ℝ) ^ 2) K a b)
      (fun b a => (fun K (_ b : Set.Icc (0 : ℝ) 1) => -(b : ℝ) ^ 2 + K) K a b) z z) ∧
    ∀ K a b, ShortRunPriceCompetition.IsNashPair
      (fun a b : Set.Icc (0 : ℝ) 1 => (fun _ (a _ : Set.Icc (0 : ℝ) 1) => -(a : ℝ) ^ 2) K a b)
      (fun b a => (fun K (_ b : Set.Icc (0 : ℝ) 1) => -(b : ℝ) ^ 2 + K) K a b) a b →
      (a, b) = (z, z) := by
  intro z
  refine ⟨fun K => ⟨fun b => ?_, fun b => ?_⟩, fun K a b h => ?_⟩
  · simp only [z]; nlinarith [sq_nonneg (b : ℝ)]
  · simp only [z]; nlinarith [sq_nonneg (b : ℝ)]
  · have h1 := h.1 z
    have h2 := h.2 z
    simp only [z] at h1 h2
    have ha : (a : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ)]
    have hb : (b : ℝ) = 0 := by nlinarith [sq_nonneg (b : ℝ)]
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

open Topology in
/-- **Footnote 38** (Tirole, §8.3.1, p. 324), the blockade argument. If `D` is continuous, the
reduced monopoly profit `M` is concave, and the optimal deterring choice `K` satisfies
`D(K) < 0`, then `K` is a global maximiser of `M`: the monopoly choice deters, entry is
blockaded. -/
theorem footnote_8_38 {D M : ℝ → ℝ} {K : ℝ} (hD : Continuous D)
    (hM : ConcaveOn ℝ Set.univ M) (hopt : IsOptimalDeterrence D M K) (hneg : D K < 0) :
    ∀ K', M K' ≤ M K := by
  have hev : ∀ᶠ y in 𝓝 K, D y < 0 :=
    hD.continuousAt.eventually_lt continuousAt_const hneg
  have hloc : IsLocalMax M K := hev.mono fun y hy => hopt.2 y hy.le
  exact IsMaxOn.of_isLocalMax_of_convex_univ hloc hM

/-- **Claim** (Tirole, §8.3.1, p. 324): ignoring blockade, the incumbent chooses `K₁` so as to
**just** deter entry, `Π²(K₁, x₁*(K₁), x₂*(K₁)) = 0`. Hypotheses: `D` continuous (footnote 38),
`M` concave, and entry not blockaded (every global maximiser of `M` accommodates entry). -/
theorem claim_8_3_b {D M : ℝ → ℝ} {K : ℝ} (hD : Continuous D) (hM : ConcaveOn ℝ Set.univ M)
    (hopt : IsOptimalDeterrence D M K) (hnb : ∀ K', (∀ K'', M K'' ≤ M K') → 0 < D K') :
    D K = 0 := by
  rcases hopt.1.lt_or_eq with hlt | heq
  · exact absurd (hnb K (footnote_8_38 hD hM hopt hlt)) (not_lt.2 hopt.1)
  · exact heq

/-- An instance of `claim_8_3_b`: `M(K) = −K²`, `D(K) = 1 − K`; the monopoly choice `0`
accommodates entry and the optimal deterring choice is `K = 1`, where `D(1) = 0`. -/
theorem claim_8_3_b_instance :
    IsOptimalDeterrence (fun K => 1 - K) (fun K => -K ^ 2) 1 ∧
      (∀ K', (∀ K'', -K'' ^ 2 ≤ -K' ^ 2) → 0 < 1 - K') := by
  refine ⟨⟨by norm_num, fun K' h => by nlinarith⟩, fun K' h => ?_⟩
  have := h 0
  nlinarith

/-- **Claim** (Tirole, §8.3.1, p. 324), the envelope decomposition. At a second-period Nash
equilibrium firm 2's first-order condition `∂Π²/∂x₂ = 0` holds, so the total derivative of the
entrant's reduced profit is the **direct effect** `∂Π²/∂K₁` plus the **strategic effect**
`(∂Π²/∂x₁)(dx₁*/dK₁)`. -/
theorem claim_8_3_c {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K gK g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ gK g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    g₂ = 0 ∧ HasDerivAt (taxEntrant P₂ x₁ x₂) (gK + g₁ * d₁) K := by
  have hg : g₂ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun b => (hN K).2 b)
      (tax_partial₂ hF)
  refine ⟨hg, ?_⟩
  have hc := tax_chain hF h₁ h₂
  rw [hg, zero_mul, add_zero] at hc
  exact hc

/-- **Claim** (Tirole, §8.3.1, p. 324): when `∂Π²/∂K₁ = 0` (`K₁` affects only firm 1's
technology), the total effect of `K₁` on `Π²` is the strategic effect alone. -/
theorem claim_8_3_c_noDirect {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    HasDerivAt (taxEntrant P₂ x₁ x₂) (g₁ * d₁) K := by
  simpa using (claim_8_3_c hN hF h₁ h₂).2

/-- Investment makes firm 1 **tough** at `K₁` (Tirole, §8.3.1, p. 325): `dΠ²/dK₁ < 0`. -/
def IsInvestmentTough (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ d, HasDerivAt (taxEntrant P₂ x₁ x₂) d K ∧ d < 0

/-- Investment makes firm 1 **soft** at `K₁` (Tirole, §8.3.1, p. 325): `dΠ²/dK₁ > 0`. -/
def IsInvestmentSoft (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ d, HasDerivAt (taxEntrant P₂ x₁ x₂) d K ∧ 0 < d

/-- A business strategy (Tirole, §8.3.1, p. 325), recorded as `(big, looksTough)`: whether
firm 1 is big/strong (over-invests) and whether it thereby looks tough/aggressive. -/
abbrev TaxStrategy : Type := Bool × Bool

/-- **Top dog**: be big or strong to look tough or aggressive. -/
def taxTopDog : TaxStrategy := (true, true)

/-- **Puppy dog**: be small or weak to look soft or inoffensive. -/
def taxPuppyDog : TaxStrategy := (false, false)

/-- **Lean and hungry look**: be small or weak to look tough or aggressive. -/
def taxLeanHungry : TaxStrategy := (false, true)

/-- **Fat cat**: be big or strong to look soft or inoffensive. -/
def taxFatCat : TaxStrategy := (true, false)

/-- **Claim** (Tirole, §8.3.1, p. 325). (i) Tough and soft exclude each other. (ii) The four
animals are distinct and exhaust the strategies. (iii) If investment makes firm 1 tough at every
`K₁`, more investment always helps deter (the set of deterring `K₁` is an upper set: "overinvest",
top dog); if it makes firm 1 soft everywhere, less investment helps (a lower set: "stay lean and
hungry"). -/
theorem claim_8_3_d (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) :
    (∀ K, ¬ (IsInvestmentTough P₂ x₁ x₂ K ∧ IsInvestmentSoft P₂ x₁ x₂ K)) ∧
    (taxTopDog ≠ taxPuppyDog ∧ taxTopDog ≠ taxLeanHungry ∧ taxTopDog ≠ taxFatCat ∧
      taxPuppyDog ≠ taxLeanHungry ∧ taxPuppyDog ≠ taxFatCat ∧ taxLeanHungry ≠ taxFatCat ∧
      ∀ s : TaxStrategy, s = taxTopDog ∨ s = taxPuppyDog ∨ s = taxLeanHungry ∨ s = taxFatCat) ∧
    ((∀ K, IsInvestmentTough P₂ x₁ x₂ K) → ∀ K K', K ≤ K' → IsEntryDeterred P₂ x₁ x₂ K →
      IsEntryDeterred P₂ x₁ x₂ K') ∧
    ((∀ K, IsInvestmentSoft P₂ x₁ x₂ K) → ∀ K K', K' ≤ K → IsEntryDeterred P₂ x₁ x₂ K →
      IsEntryDeterred P₂ x₁ x₂ K') := by
  refine ⟨fun K ⟨⟨d, hd, hneg⟩, ⟨d', hd', hpos⟩⟩ => ?_, by decide, fun h K K' hKK' hK => ?_,
    fun h K K' hKK' hK => ?_⟩
  · rw [hd.unique hd'] at hneg
    exact absurd hpos (not_lt.2 hneg.le)
  · have hanti : StrictAnti (taxEntrant P₂ x₁ x₂) := strictAnti_of_deriv_neg fun k => by
      obtain ⟨d, hd, hneg⟩ := h k
      rw [hd.deriv]; exact hneg
    exact (hanti.antitone hKK').trans hK
  · have hmono : StrictMono (taxEntrant P₂ x₁ x₂) := strictMono_of_deriv_pos fun k => by
      obtain ⟨d, hd, hpos⟩ := h k
      rw [hd.deriv]; exact hpos
    exact (hmono.monotone hKK').trans hK

/-- **Footnote 40** (Tirole, §8.3.1, p. 325), pinned down. Compare the entry-deterring level `K_d`
(`D(K_d) ≤ 0`) with the open-loop level `K̄` at which entry would occur (`D(K̄) > 0`, the
non-blockaded case). If investment makes firm 1 tough on a set containing both (`D` strictly
decreasing), then `K_d > K̄` (overinvestment); if soft (`D` strictly increasing), `K_d < K̄`. -/
theorem footnote_8_40 {D : ℝ → ℝ} {S : Set ℝ} {Kd Kb : ℝ} (hKd : Kd ∈ S) (hKb : Kb ∈ S)
    (hdet : D Kd ≤ 0) (hacc : 0 < D Kb) :
    (StrictAntiOn D S → Kb < Kd) ∧ (StrictMonoOn D S → Kd < Kb) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    push Not at hc
    linarith [h.antitoneOn hKd hKb hc]
  · by_contra hc
    push Not at hc
    linarith [h.monotoneOn hKb hKd hc]

/-- **Footnote 40** (Tirole, §8.3.1, p. 325), derivative form: if investment makes firm 1 tough
at every `K₁` (`dΠ²/dK₁ < 0`), the entry-deterring level exceeds any level at which entry occurs,
in particular the open-loop level. -/
theorem footnote_8_40_deriv {P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {Kd Kb : ℝ}
    (htough : ∀ K, IsInvestmentTough P₂ x₁ x₂ K) (hdet : IsEntryDeterred P₂ x₁ x₂ Kd)
    (hacc : IsEntryAccommodated P₂ x₁ x₂ Kb) : Kb < Kd := by
  have hanti : StrictAnti (taxEntrant P₂ x₁ x₂) := strictAnti_of_deriv_neg fun k => by
    obtain ⟨d, hd, hneg⟩ := htough k
    rw [hd.deriv]; exact hneg
  exact (footnote_8_40 (S := Set.univ) (Set.mem_univ Kd) (Set.mem_univ Kb) hdet hacc).1
    (hanti.strictAntiOn _)

/-- **Footnote 42** (Tirole, §8.3.1, p. 325): the reaction curve shifts with marginal cost, by the
same revealed-preference argument as for a monopoly's price (Ch 1, `claim_1_1_1_1_f`). If `q`
maximises `x(P(x + q₂) − c)` and `q'` maximises `x(P(x + q₂) − c')` with `c < c'`, then
`q' ≤ q`: a lower marginal cost (higher `K₁`) moves firm 1's best reply out. -/
theorem footnote_8_42 {P : ℝ → ℝ} {q₂ c c' q q' : ℝ} (hc : c < c')
    (hq : ∀ x, x * (P (x + q₂) - c) ≤ q * (P (q + q₂) - c))
    (hq' : ∀ x, x * (P (x + q₂) - c') ≤ q' * (P (q' + q₂) - c')) : q' ≤ q := by
  have h1 := hq q'
  have h2 := hq' q
  nlinarith

/-- The comparative statics of a stable second-period equilibrium (Tirole, §8.3.1, p. 325, and
the Answer to Exercise 8.7, p. 355). Along the equilibrium path `y₁ = R₁(K, y₂)`,
`y₂ = R₂(y₁)`, if `R₁` shifts at rate `ρ_K` with slope `ρ₁` in `y₂`, `R₂` has slope `ρ₂`, and
`ρ₁ρ₂ < 1` (footnote 37's stability condition), then
`dy₁/dK = ρ_K/(1 − ρ₁ρ₂)` and `dy₂/dK = ρ₂ dy₁/dK`. -/
theorem tax_eqm_shift {R₁ : ℝ → ℝ → ℝ} {R₂ y₁ y₂ : ℝ → ℝ} {K ρK ρ₁ ρ₂ d₁ d₂ : ℝ}
    (he₁ : ∀ k, y₁ k = R₁ k (y₂ k)) (he₂ : ∀ k, y₂ k = R₂ (y₁ k))
    (hR₁ : HasFDerivAt (fun z : ℝ × ℝ => R₁ z.1 z.2)
      (ρK • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (K, y₂ K))
    (hR₂ : HasDerivAt R₂ ρ₂ (y₁ K)) (hy₁ : HasDerivAt y₁ d₁ K) (hy₂ : HasDerivAt y₂ d₂ K)
    (hst : ρ₁ * ρ₂ < 1) : d₁ = ρK / (1 - ρ₁ * ρ₂) ∧ d₂ = ρ₂ * d₁ := by
  have hfy₂ : y₂ = R₂ ∘ y₁ := funext he₂
  have hfy₁ : y₁ = (fun z : ℝ × ℝ => R₁ z.1 z.2) ∘ fun k => (k, y₂ k) := funext he₁
  have h2 : d₂ = ρ₂ * d₁ := by
    have := hR₂.comp K hy₁
    rw [← hfy₂] at this
    rw [hy₂.unique this, mul_comm]
  have h1 : d₁ = ρK + ρ₁ * d₂ := by
    have hp : HasDerivAt (fun k => (k, y₂ k)) ((1 : ℝ), d₂) K := (hasDerivAt_id' K).prodMk hy₂
    have := HasFDerivAt.comp_hasDerivAt (f := fun k => (k, y₂ k)) K hR₁ hp
    rw [← hfy₁] at this
    rw [hy₁.unique this]
    simp
  refine ⟨?_, h2⟩
  have hne : 1 - ρ₁ * ρ₂ ≠ 0 := by linarith
  field_simp
  rw [h2] at h1
  linarith

/-- **Claim** (Tirole, §8.3.1, p. 325), general sign form of the modified Spence–Dixit example:
when `K₁` shifts firm 1's reaction curve out (`ρ_K > 0`), quantities are strategic substitutes for
firm 2 (`R₂' = ρ₂ < 0`), the equilibrium is stable (`ρ₁ρ₂ < 1`), `∂Π²/∂K₁ = 0` and
`∂Π²/∂q₁ < 0`, the new equilibrium has a higher `q₁*` and a lower `q₂*`, and investment makes
firm 1 tough: top dog. -/
theorem claim_8_3_e {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ} {x₁ x₂ R₂ : ℝ → ℝ}
    {K ρK ρ₁ ρ₂ d₁ d₂ g₁ g₂ : ℝ} (hN : TaxSecondStageNash P₁ P₂ x₁ x₂)
    (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K)) (hg₁ : g₁ < 0)
    (he₁ : ∀ k, x₁ k = R₁ k (x₂ k)) (he₂ : ∀ k, x₂ k = R₂ (x₁ k))
    (hR₁ : HasFDerivAt (fun z : ℝ × ℝ => R₁ z.1 z.2)
      (ρK • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (K, x₂ K))
    (hR₂ : HasDerivAt R₂ ρ₂ (x₁ K)) (hy₁ : HasDerivAt x₁ d₁ K) (hy₂ : HasDerivAt x₂ d₂ K)
    (hρK : 0 < ρK) (hρ₂ : ρ₂ < 0) (hst : ρ₁ * ρ₂ < 1) :
    0 < d₁ ∧ d₂ < 0 ∧ IsInvestmentTough P₂ x₁ x₂ K := by
  obtain ⟨h1, h2⟩ := tax_eqm_shift he₁ he₂ hR₁ hR₂ hy₁ hy₂ hst
  have hd₁ : 0 < d₁ := by rw [h1]; exact div_pos hρK (by linarith)
  refine ⟨hd₁, by rw [h2]; exact mul_neg_of_neg_of_pos hρ₂ hd₁, g₁ * d₁,
    claim_8_3_c_noDirect hN hF hy₁ hy₂, mul_neg_of_neg_of_pos hg₁ hd₁⟩

/-- **Exercise 8.7** (Tirole, p. 325; Answer p. 355), general sign form. Second-period price
competition with differentiated substitutes: a lower marginal cost (higher `K₁`) shifts firm 1's
reaction curve to the left (`ρ_K < 0`), prices are strategic complements (`R₂' = ρ₂ > 0`), the
equilibrium is stable (`ρ₁ρ₂ < 1`), `∂Π²/∂K₁ = 0` and `∂Π²/∂p₁ > 0` (substitutes). Then both
equilibrium prices fall and investment makes firm 1 tough. -/
theorem exercise_8_7 {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ} {x₁ x₂ R₂ : ℝ → ℝ}
    {K ρK ρ₁ ρ₂ d₁ d₂ g₁ g₂ : ℝ} (hN : TaxSecondStageNash P₁ P₂ x₁ x₂)
    (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K)) (hg₁ : 0 < g₁)
    (he₁ : ∀ k, x₁ k = R₁ k (x₂ k)) (he₂ : ∀ k, x₂ k = R₂ (x₁ k))
    (hR₁ : HasFDerivAt (fun z : ℝ × ℝ => R₁ z.1 z.2)
      (ρK • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (K, x₂ K))
    (hR₂ : HasDerivAt R₂ ρ₂ (x₁ K)) (hy₁ : HasDerivAt x₁ d₁ K) (hy₂ : HasDerivAt x₂ d₂ K)
    (hρK : ρK < 0) (hρ₂ : 0 < ρ₂) (hst : ρ₁ * ρ₂ < 1) :
    d₁ < 0 ∧ d₂ < 0 ∧ IsInvestmentTough P₂ x₁ x₂ K := by
  obtain ⟨h1, h2⟩ := tax_eqm_shift he₁ he₂ hR₁ hR₂ hy₁ hy₂ hst
  have hd₁ : d₁ < 0 := by rw [h1]; exact div_neg_of_neg_of_pos hρK (by linarith)
  refine ⟨hd₁, by rw [h2]; exact mul_neg_of_pos_of_neg hρ₂ hd₁, g₁ * d₁,
    claim_8_3_c_noDirect hN hF hy₁ hy₂, mul_neg_of_pos_of_neg hg₁ hd₁⟩

/-- **Example** (Tirole, §8.3.1, pp. 325–326), clientele. With a negative direct effect
(`∂Π²/∂K₁ < 0`, a captive clientele shrinks firm 2's market) and a positive strategic effect
(`(∂Π²/∂x₁)(dx₁*/dK₁) > 0`, the fat-cat effect without price discrimination), investment makes
firm 1 tough iff the strategic effect is smaller than the direct effect in absolute value, and soft
iff larger: the overall sign is ambiguous. -/
theorem tax_clientele {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K gK g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ gK g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    (IsInvestmentTough P₂ x₁ x₂ K ↔ g₁ * d₁ < -gK) ∧
      (IsInvestmentSoft P₂ x₁ x₂ K ↔ -gK < g₁ * d₁) := by
  have hd := (claim_8_3_c hN hF h₁ h₂).2
  constructor
  · constructor
    · rintro ⟨d, hd', hneg⟩
      rw [hd'.unique hd] at hneg
      linarith
    · intro h
      exact ⟨_, hd, by linarith⟩
  · constructor
    · rintro ⟨d, hd', hpos⟩
      rw [hd'.unique hd] at hpos
      linarith
    · intro h
      exact ⟨_, hd, by linarith⟩

/-! ## §8.3.2 Accommodation of entry (pp. 326–328) -/

/-- **Claim** (Tirole, §8.3.2, p. 326), the accommodation decomposition. By firm 1's own
first-order condition `∂Π¹/∂x₁ = 0`, `dΠ¹/dK₁` is the **direct** ("cost-minimising") effect
`∂Π¹/∂K₁` plus the **strategic** effect `(∂Π¹/∂x₂)(dx₂*/dK₁)`. -/
theorem claim_8_3_f {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K hK h₁ h₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₁ hK h₁ h₂ K (x₁ K) (x₂ K))
    (hd₁ : HasDerivAt x₁ d₁ K) (hd₂ : HasDerivAt x₂ d₂ K) :
    h₁ = 0 ∧ HasDerivAt (taxIncumbent P₁ x₁ x₂) (hK + h₂ * d₂) K := by
  have hg : h₁ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun b => (hN K).1 b)
      (tax_partial₁ hF)
  refine ⟨hg, ?_⟩
  have hc := tax_chain hF hd₁ hd₂
  rw [hg, zero_mul, add_zero] at hc
  exact hc

/-- For a strictly concave differentiable `V` with global maximiser `K*`, the derivative at `K̄`
has the sign of `K* − K̄`. -/
theorem tax_concave_compare {V : ℝ → ℝ} {Kb Ks v : ℝ} (hV : StrictConcaveOn ℝ Set.univ V)
    (hv : HasDerivAt V v Kb) (hmax : ∀ K, V K ≤ V Ks) :
    (Kb < Ks ↔ 0 < v) ∧ (Ks < Kb ↔ v < 0) := by
  have A : Kb < Ks → 0 < v := fun h => by
    have hs := hV.slope_lt_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hv
    rw [slope_def_field] at hs
    have : 0 ≤ (V Ks - V Kb) / (Ks - Kb) :=
      div_nonneg (by linarith [hmax Kb]) (by linarith)
    linarith
  have B : Ks < Kb → v < 0 := fun h => by
    have hs := hV.lt_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hv
    rw [slope_def_field] at hs
    have : (V Kb - V Ks) / (Kb - Ks) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hmax Kb]) (by linarith)
    linarith
  have C : Ks = Kb → v = 0 := fun h => by
    subst h
    exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hv
  refine ⟨⟨A, fun hv0 => ?_⟩, ⟨B, fun hv0 => ?_⟩⟩
  · rcases lt_trichotomy Kb Ks with h | h | h
    · exact h
    · linarith [C h.symm]
    · linarith [B h]
  · rcases lt_trichotomy Ks Kb with h | h | h
    · exact h
    · linarith [C h]
    · linarith [A h]

/-- **Footnote 44** (Tirole, §8.3.2, p. 326). The open-loop level `K̄` solves
`∂Π¹/∂K₁(K̄, x₁*(K̄), x₂*(K̄)) = 0`. If `Π¹(K₁, x₁*(K₁), x₂*(K₁))` is strictly concave with
maximiser `K*`, then `K* > K̄` iff the strategic effect `(∂Π¹/∂x₂)(dx₂*/dK₁)` at `K̄` is positive,
and `K* < K̄` iff it is negative: firm 1 over-invests (under-invests) to accommodate entry iff the
strategic effect is positive (negative). -/
theorem footnote_8_44 {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {Kb Ks h₁ h₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₁ 0 h₁ h₂ Kb (x₁ Kb) (x₂ Kb))
    (hd₁ : HasDerivAt x₁ d₁ Kb) (hd₂ : HasDerivAt x₂ d₂ Kb)
    (hconc : StrictConcaveOn ℝ Set.univ (taxIncumbent P₁ x₁ x₂))
    (hmax : ∀ K, taxIncumbent P₁ x₁ x₂ K ≤ taxIncumbent P₁ x₁ x₂ Ks) :
    (Kb < Ks ↔ 0 < h₂ * d₂) ∧ (Ks < Kb ↔ h₂ * d₂ < 0) := by
  have hd := (claim_8_3_f hN hF hd₁ hd₂).2
  rw [zero_add] at hd
  exact tax_concave_compare hconc hd hmax

/-- With `Π²(K₁, x₁, x₂) = Q(x₁, x₂) + h(K₁)` (any direct effect enters additively) and a unique
best reply `R₂` of firm 2, the second-period equilibrium satisfies `x₂*(K₁) = R₂(x₁*(K₁))`. -/
theorem tax_x₂_eq_R₂ {P₁ : ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x₁ x₂ R₂ : ℝ → ℝ}
    (hN : TaxSecondStageNash P₁ (fun K a b => Q a b + h K) x₁ x₂)
    (hR : ∀ a b, (∀ b', Q a b' ≤ Q a b) → b = R₂ a) (K : ℝ) : x₂ K = R₂ (x₁ K) :=
  hR _ _ fun b' => by have := (hN K).2 b'; simp only at this; linarith

/-- **Claim** (Tirole, §8.3.2, p. 326), the sign rule. If `x₂* = R₂ ∘ x₁*` (`tax_x₂_eq_R₂`), then
`dx₂*/dK₁ = R₂'(x₁*) dx₁*/dK₁`, and if the second-period actions have the same nature
(`∂Π¹/∂x₂` and `∂Π²/∂x₁` of the same sign), then
`sign((∂Π¹/∂x₂)(dx₂*/dK₁)) = sign((∂Π²/∂x₁)(dx₁*/dK₁)) × sign(R₂')`. -/
theorem claim_8_3_g {x₁ x₂ R₂ : ℝ → ℝ} {K d₁ r g₂₁ g₁₂ : ℝ} (hR : ∀ k, x₂ k = R₂ (x₁ k))
    (hx₁ : HasDerivAt x₁ d₁ K) (hR₂ : HasDerivAt R₂ r (x₁ K))
    (hsame : SignType.sign g₂₁ = SignType.sign g₁₂) :
    HasDerivAt x₂ (r * d₁) K ∧
      SignType.sign (g₂₁ * (r * d₁)) = SignType.sign (g₁₂ * d₁) * SignType.sign r := by
  have hf : x₂ = R₂ ∘ x₁ := funext hR
  refine ⟨by rw [hf]; exact hR₂.comp K hx₁, ?_⟩
  rw [sign_mul, sign_mul, sign_mul, hsame, mul_assoc, mul_comm (SignType.sign r)]

/-- **Footnote 45** (Tirole, §8.3.2, p. 327). When `∂Π²/∂K₁ = 0`, toughness (softness) is the
sign of the strategic effect in the entry-deterrence case: investment makes firm 1 tough iff
`(∂Π²/∂x₁)(dx₁*/dK₁) < 0`, soft iff `> 0`. -/
theorem footnote_8_45 {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    (IsInvestmentTough P₂ x₁ x₂ K ↔ g₁ * d₁ < 0) ∧ (IsInvestmentSoft P₂ x₁ x₂ K ↔ 0 < g₁ * d₁) :=
  by simpa using tax_clientele hN hF h₁ h₂

/-- **Claim** (Tirole, §8.3.2, p. 327), the four cases. Let `T = (∂Π²/∂x₁)(dx₁*/dK₁)` (the
deterrence strategic effect: `T < 0` tough, `T > 0` soft), `r = R₂'`, and `S` the accommodation
strategic effect with `sign S = sign T × sign r` (`claim_8_3_g`). Tough with `R' < 0`: `S > 0`,
over-invest (top dog); tough with `R' > 0`: `S < 0`, under-invest (puppy dog); soft with
`R' < 0`: `S < 0` (lean and hungry); soft with `R' > 0`: `S > 0`, over-invest (fat cat). -/
theorem claim_8_3_h {T r S : ℝ}
    (hsign : SignType.sign S = SignType.sign T * SignType.sign r) :
    (T < 0 → r < 0 → 0 < S) ∧ (T < 0 → 0 < r → S < 0) ∧ (0 < T → r < 0 → S < 0) ∧
      (0 < T → 0 < r → 0 < S) := by
  refine ⟨fun hT hr => ?_, fun hT hr => ?_, fun hT hr => ?_, fun hT hr => ?_⟩
  · rw [sign_neg hT, sign_neg hr] at hsign
    exact sign_eq_one_iff.1 (by rw [hsign]; decide)
  · rw [sign_neg hT, sign_pos hr] at hsign
    exact sign_eq_neg_one_iff.1 (by rw [hsign]; decide)
  · rw [sign_pos hT, sign_neg hr] at hsign
    exact sign_eq_neg_one_iff.1 (by rw [hsign]; decide)
  · rw [sign_pos hT, sign_pos hr] at hsign
    exact sign_eq_one_iff.1 (by rw [hsign]; decide)

/-- **Figure 8.10** as a total function (Tirole, §8.3.2, p. 327). Inputs: whether investment makes
firm 1 tough, whether actions are strategic substitutes (`R' < 0`), and whether firm 1 deters
(`true`, "D", or "D or E" by §8.3.3) or accommodates (`false`, "A"). Output: the strategy
`(big, looksTough)`. Deterrence: over-invest iff tough. Accommodation: over-invest iff the
strategic effect is positive, i.e. iff tough and substitutes, or soft and complements. Firm 1
looks tough iff it over-invests exactly when investment makes it tough. -/
def taxTable (tough subst deter : Bool) : TaxStrategy :=
  ((if deter then tough else decide (tough = subst)),
    decide ((if deter then tough else decide (tough = subst)) = tough))

/-- **Figure 8.10** (Tirole, §8.3.2, p. 327), the table's eight cells. Strategic complements:
tough gives A = puppy dog, D = top dog; soft gives A = fat cat, D = lean and hungry. Strategic
substitutes: tough gives top dog for A and D; soft gives lean and hungry for A and D. -/
theorem figure_8_10 :
    taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog ∧
    taxTable false false false = taxFatCat ∧ taxTable false false true = taxLeanHungry ∧
    taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog ∧
    taxTable false true false = taxLeanHungry ∧ taxTable false true true = taxLeanHungry := by
  decide

/-- **Figure 8.10** (Tirole, §8.3.2, p. 327), correctness from the sign rule. With `T ≠ 0` the
deterrence strategic effect (tough iff `T < 0`), `r = R₂' ≠ 0` and the accommodation strategic
effect `S` related by `sign S = sign T × sign r` (`claim_8_3_g`), the table's investment
prescription is "over-invest iff `S > 0`" under accommodation (footnote 44) and "over-invest iff
tough" under deterrence (footnote 40). -/
theorem figure_8_10_correct {T r S : ℝ} (hT : T ≠ 0) (hr : r ≠ 0)
    (hsign : SignType.sign S = SignType.sign T * SignType.sign r) :
    (taxTable (decide (T < 0)) (decide (r < 0)) false).1 = decide (0 < S) ∧
      (taxTable (decide (T < 0)) (decide (r < 0)) true).1 = decide (T < 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := claim_8_3_h hsign
  refine ⟨?_, by simp [taxTable]⟩
  rcases hT.lt_or_gt with hT' | hT' <;> rcases hr.lt_or_gt with hr' | hr'
  · simp [taxTable, hT', hr', h1 hT' hr']
  · simp [taxTable, hT', not_lt.2 hr'.le, not_lt.2 (h2 hT' hr').le]
  · simp [taxTable, hr', not_lt.2 hT'.le, not_lt.2 (h3 hT' hr').le]
  · simp [taxTable, not_lt.2 hT'.le, not_lt.2 hr'.le, h4 hT' hr']

/-! ## §8.3.3 Inducement of exit (p. 328) -/

/-- **Claim** (Tirole, §8.3.3, p. 328). Firm 2 is in the market and stays iff its second-period
profit `V(K₁)` exceeds its exit value `e`; with `Π² = V − e` (exit costs included), exit is
induced iff `Π² ≤ 0`, the deterrence condition, and `dΠ²/dK₁ = dV/dK₁`, so toughness and
softness, hence the whole taxonomy (`taxTable` with "D or E"), are unchanged. -/
theorem claim_8_3_i {P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} (e K d : ℝ) :
    (IsEntryDeterred (fun K a b => P₂ K a b - e) x₁ x₂ K ↔ taxEntrant P₂ x₁ x₂ K ≤ e) ∧
      (HasDerivAt (taxEntrant (fun K a b => P₂ K a b - e) x₁ x₂) d K ↔
        HasDerivAt (taxEntrant P₂ x₁ x₂) d K) := by
  refine ⟨by simp [IsEntryDeterred, taxEntrant], ?_⟩
  have hf : taxEntrant (fun K a b => P₂ K a b - e) x₁ x₂ = fun k => taxEntrant P₂ x₁ x₂ k - e :=
    rfl
  rw [hf]
  exact hasDerivAt_sub_const_iff e

/-! ## The modified Spence–Dixit game: quantity competition (pp. 325, 327) -/

/-- An affine function `k ↦ α + β k` has derivative `β`. -/
theorem tax_affine_hasDerivAt (α β K : ℝ) : HasDerivAt (fun k => α + β * k) β K := by
  simpa using ((hasDerivAt_id' K).const_mul β).const_add α

/-- A concave quadratic `α x² + β x + γ` with `α < 0` is strictly concave. -/
theorem tax_quad_strictConcave {α : ℝ} (β γ : ℝ) (hα : α < 0) :
    StrictConcaveOn ℝ Set.univ fun x => α * x ^ 2 + β * x + γ := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hxy)))
  have hpos : 0 < -α * a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos (neg_pos.2 hα) ha) hb) hsq
  nlinarith

/-- Firm 1's profit in the quantity game (Tirole, §8.3.1, p. 325): inverse demand `a − Q`,
second-period marginal cost `c₁(K) = c − K` (so `c₁' < 0`), investment cost `gK²/2`. -/
noncomputable def tsdQ₁ (a c g K q₁ q₂ : ℝ) : ℝ := q₁ * (a - q₁ - q₂ - (c - K)) - g * K ^ 2 / 2

/-- The entrant's profit in the quantity game: marginal cost `c`, entry cost `f`. -/
def tsdQ₂ (a c f _K q₁ q₂ : ℝ) : ℝ := q₂ * (a - q₁ - q₂ - c) - f

/-- Firm 1's Cournot output `q₁*(K) = (a − c + 2K)/3`. -/
noncomputable def tsdq₁ (a c K : ℝ) : ℝ := (a - c + 2 * K) / 3

/-- Firm 2's Cournot output `q₂*(K) = (a − c − K)/3`. -/
noncomputable def tsdq₂ (a c K : ℝ) : ℝ := (a - c - K) / 3

/-- Firm 1's reaction function in the quantity game, `R₁(K, q₂) = (a − q₂ − c + K)/2`. -/
noncomputable def tsdR₁q (a c K q₂ : ℝ) : ℝ := (a - q₂ - c + K) / 2

/-- Firm 2's reaction function in the quantity game, `R₂(q₁) = (a − q₁ − c)/2`. -/
noncomputable def tsdR₂q (a c q₁ : ℝ) : ℝ := (a - q₁ - c) / 2

/-- The quantity game's second-period equilibrium: `(q₁*(K), q₂*(K))` is the unique Nash
equilibrium for every `K` (global best responses over all real outputs), and the reaction
functions are the global best replies. -/
theorem tsd_quantity_nash (a c g f : ℝ) :
    TaxUniqueSecondStage (tsdQ₁ a c g) (tsdQ₂ a c f) (tsdq₁ a c) (tsdq₂ a c) ∧
      (∀ K q₂ x, tsdQ₁ a c g K x q₂ ≤ tsdQ₁ a c g K (tsdR₁q a c K q₂) q₂) ∧
      ∀ K q₁ x, tsdQ₂ a c f K q₁ x ≤ tsdQ₂ a c f K q₁ (tsdR₂q a c q₁) := by
  refine ⟨⟨fun K => ⟨fun b => ?_, fun b => ?_⟩, fun K u v h => ?_⟩, fun K q₂ x => ?_,
    fun K q₁ x => ?_⟩
  · simp only [tsdQ₁, tsdq₁, tsdq₂]; nlinarith [sq_nonneg (b - (a - c + 2 * K) / 3)]
  · simp only [tsdQ₂, tsdq₁, tsdq₂]; nlinarith [sq_nonneg (b - (a - c - K) / 3)]
  · have h1 := h.1 ((a - v - c + K) / 2)
    have h2 := h.2 ((a - u - c) / 2)
    simp only [tsdQ₁, tsdQ₂] at h1 h2
    have e1 : (u - (a - v - c + K) / 2) ^ 2 ≤ 0 := by nlinarith
    have e2 : (v - (a - u - c) / 2) ^ 2 ≤ 0 := by nlinarith
    have f1 : u - (a - v - c + K) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm e1 (sq_nonneg _))
    have f2 : v - (a - u - c) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm e2 (sq_nonneg _))
    simp only [tsdq₁, tsdq₂]
    constructor <;> linarith
  · simp only [tsdQ₁, tsdR₁q]; nlinarith [sq_nonneg (x - (a - q₂ - c + K) / 2)]
  · simp only [tsdQ₂, tsdR₂q]; nlinarith [sq_nonneg (x - (a - q₁ - c) / 2)]

/-- Stability of the quantity game's equilibrium: the reaction curves are linear with slopes
`−1/2`, and the adjustment process converges (figure 8.8, strategic substitutes). -/
theorem tsd_quantity_stable (a c K : ℝ) :
    IsStableAdjustment (tsdR₁q a c K) (tsdR₂q a c) (tsdq₁ a c K) (tsdq₂ a c K) := by
  have h1 : tsdR₁q a c K = taxAffine (tsdq₁ a c K) (tsdq₂ a c K) (-1 / 2) := by
    funext x; simp only [tsdR₁q, taxAffine, tsdq₁, tsdq₂]; ring
  have h2 : tsdR₂q a c = taxAffine (tsdq₂ a c K) (tsdq₁ a c K) (-1 / 2) := by
    funext x; simp only [tsdR₂q, taxAffine, tsdq₁, tsdq₂]; ring
  rw [h1, h2, tax_affine_stable_iff]
  norm_num [abs_of_pos]

/-- The partial derivatives of the entrant's quantity-game profit: `∂Π²/∂K = 0`,
`∂Π²/∂q₁ = −q₂`, `∂Π²/∂q₂ = a − q₁ − 2q₂ − c`. -/
theorem tsd_quantity_partials₂ (a c f K q₁ q₂ : ℝ) :
    HasTaxPartials (tsdQ₂ a c f) 0 (-q₂) (a - q₁ - 2 * q₂ - c) K q₁ q₂ := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.snd
  have h := (h2.mul (((h1.const_sub a).sub h2).sub_const c)).sub_const f
  unfold HasTaxPartials tsdQ₂
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp [taxLin_apply]
  ring

/-- The partial derivatives of firm 1's quantity-game profit: `∂Π¹/∂K = q₁ − gK`,
`∂Π¹/∂q₁ = a − 2q₁ − q₂ − c + K`, `∂Π¹/∂q₂ = −q₁`. -/
theorem tsd_quantity_partials₁ (a c g K q₁ q₂ : ℝ) :
    HasTaxPartials (tsdQ₁ a c g) (q₁ - g * K) (a - 2 * q₁ - q₂ - c + K) (-q₁) K q₁ q₂ := by
  have hK : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (K, q₁, q₂) := hasFDerivAt_fst
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.snd
  have h := (h1.mul (((h1.const_sub a).sub h2).sub (hK.const_sub c))).sub
    ((hK.mul hK).const_mul (g / 2))
  unfold HasTaxPartials tsdQ₁
  convert h using 1
  · funext v; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [taxLin_apply]
    ring

theorem tsdq₁_hasDerivAt (a c K : ℝ) : HasDerivAt (tsdq₁ a c) (2 / 3) K := by
  have h : tsdq₁ a c = fun k => (a - c) / 3 + 2 / 3 * k := by
    funext k; simp only [tsdq₁]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

theorem tsdq₂_hasDerivAt (a c K : ℝ) : HasDerivAt (tsdq₂ a c) (-1 / 3) K := by
  have h : tsdq₂ a c = fun k => (a - c) / 3 + -1 / 3 * k := by
    funext k; simp only [tsdq₂]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

/-- The entrant's reduced profit in the quantity game is `q₂*(K)² − f`. -/
theorem tsd_quantity_entrant (a c f K : ℝ) :
    taxEntrant (tsdQ₂ a c f) (tsdq₁ a c) (tsdq₂ a c) K = tsdq₂ a c K ^ 2 - f := by
  simp only [taxEntrant, tsdQ₂, tsdq₁, tsdq₂]; ring

/-- **Claim** (Tirole, §8.3.1, p. 325; figure 8.9), the linear instance: a higher `K₁` (lower
marginal cost `c − K₁`) shifts firm 1's reaction curve out, raises `q₁*` and lowers `q₂*`, and
investment makes firm 1 tough wherever firm 2 is active (`K < a − c`): top dog to deter. Proved by
applying the general `claim_8_3_e`. -/
theorem claim_8_3_e_instance (a c g f K : ℝ) (hK : K < a - c) :
    0 < (2 / 3 : ℝ) ∧ (-1 / 3 : ℝ) < 0 ∧
      IsInvestmentTough (tsdQ₂ a c f) (tsdq₁ a c) (tsdq₂ a c) K := by
  have hR₁ : HasFDerivAt (fun z : ℝ × ℝ => tsdR₁q a c z.1 z.2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (K, tsdq₂ a c K) := by
    have := ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add ((a - c) / 2)
      (x := (K, tsdq₂ a c K))
    convert this using 1
    funext z
    simp only [tsdR₁q]
    simp
    ring
  have hR₂ : HasDerivAt (tsdR₂q a c) (-1 / 2) (tsdq₁ a c K) := by
    have h : tsdR₂q a c = fun k => (a - c) / 2 + -1 / 2 * k := by
      funext k; simp only [tsdR₂q]; ring
    rw [h]; exact tax_affine_hasDerivAt _ _ _
  have hg : -tsdq₂ a c K < 0 := by simp only [tsdq₂]; linarith
  exact claim_8_3_e (tsd_quantity_nash a c g f).1.1 (tsd_quantity_partials₂ a c f K _ _) hg
    (fun k => by simp only [tsdq₁, tsdR₁q, tsdq₂]; ring)
    (fun k => by simp only [tsdq₂, tsdR₂q, tsdq₁]; ring) hR₁ hR₂ (tsdq₁_hasDerivAt a c K)
    (tsdq₂_hasDerivAt a c K) (by norm_num) (by norm_num) (by norm_num)

/-- **Example** (Tirole, §8.3.2, p. 327), the quantity game under accommodation. With
`q₁*, q₂* > 0`: the actions have the same nature (`∂Π¹/∂q₂ = −q₁ < 0`,
`∂Π²/∂q₁ = −q₂ < 0`); firm 1's accommodation strategic effect `(∂Π¹/∂q₂)(dq₂*/dK) = q₁/3` is
positive and `dΠ¹/dK = (q₁ − gK) + q₁/3`; investment makes firm 1 tough; so firm 1 is a top
dog whether it deters or accommodates (figure 8.10, strategic substitutes, tough). -/
theorem tsd_quantity_topDog (a c g f K : ℝ) (h₁ : 0 < tsdq₁ a c K) (h₂ : 0 < tsdq₂ a c K) :
    SignType.sign (-tsdq₁ a c K) = SignType.sign (-tsdq₂ a c K) ∧
      0 < -tsdq₁ a c K * (-1 / 3) ∧
      HasDerivAt (taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c))
        (tsdq₁ a c K - g * K + -tsdq₁ a c K * (-1 / 3)) K ∧
      -tsdq₂ a c K * (2 / 3) < 0 ∧
      taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog := by
  refine ⟨by rw [sign_neg (neg_neg_iff_pos.2 h₁), sign_neg (neg_neg_iff_pos.2 h₂)],
    by nlinarith, ?_, by nlinarith, by decide, by decide⟩
  exact (claim_8_3_f (tsd_quantity_nash a c g f).1.1 (tsd_quantity_partials₁ a c g K _ _)
    (tsdq₁_hasDerivAt a c K) (tsdq₂_hasDerivAt a c K)).2

/-- **Footnote 44** (Tirole, p. 326), the quantity-game instance. For `a > c` and `g > 8/9` the
incumbent's reduced profit `(a − c + 2K)²/9 − gK²/2` is strictly concave, the open-loop level is
`K̄ = (a − c)/(3g − 2)` (`∂Π¹/∂K = q₁* − gK = 0`), the optimum is `K* = 4(a − c)/(9g − 8)`, and
`K̄ < K*`: firm 1 over-invests to accommodate (derived from `footnote_8_44`). -/
theorem tsd_quantity_overinvest {a c g f : ℝ} (hac : c < a) (hg : 8 / 9 < g) :
    StrictConcaveOn ℝ Set.univ (taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c)) ∧
    (∀ K, taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) K ≤
      taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) (4 * (a - c) / (9 * g - 8))) ∧
    tsdq₁ a c ((a - c) / (3 * g - 2)) - g * ((a - c) / (3 * g - 2)) = 0 ∧
    (a - c) / (3 * g - 2) < 4 * (a - c) / (9 * g - 8) := by
  set Kb := (a - c) / (3 * g - 2) with hKb
  set Ks := 4 * (a - c) / (9 * g - 8) with hKs
  have hV : taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) =
      fun K => (4 / 9 - g / 2) * K ^ 2 + 4 * (a - c) / 9 * K + (a - c) ^ 2 / 9 := by
    funext K; simp only [taxIncumbent, tsdQ₁, tsdq₁, tsdq₂]; ring
  have hconc : StrictConcaveOn ℝ Set.univ (taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c)) :=
    by rw [hV]; exact tax_quad_strictConcave _ _ (by linarith)
  have h9 : 9 * g - 8 ≠ 0 := by linarith
  have h3 : 3 * g - 2 ≠ 0 := by linarith
  have hk : 2 * (4 / 9 - g / 2) * Ks + 4 * (a - c) / 9 = 0 := by
    rw [hKs]; field_simp; ring
  have hmax : ∀ K, taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) K ≤
      taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) Ks := by
    intro K
    rw [hV]
    have e : ((4 / 9 - g / 2) * Ks ^ 2 + 4 * (a - c) / 9 * Ks + (a - c) ^ 2 / 9) -
        ((4 / 9 - g / 2) * K ^ 2 + 4 * (a - c) / 9 * K + (a - c) ^ 2 / 9) =
        -(4 / 9 - g / 2) * (K - Ks) ^ 2 := by linear_combination (Ks - K) * hk
    nlinarith [sq_nonneg (K - Ks)]
  have hopen : tsdq₁ a c Kb - g * Kb = 0 := by
    simp only [tsdq₁]; rw [hKb]; field_simp; ring
  have hF : HasTaxPartials (tsdQ₁ a c g) 0 (a - 2 * tsdq₁ a c Kb - tsdq₂ a c Kb - c + Kb)
      (-tsdq₁ a c Kb) Kb (tsdq₁ a c Kb) (tsdq₂ a c Kb) := by
    have := tsd_quantity_partials₁ a c g Kb (tsdq₁ a c Kb) (tsdq₂ a c Kb)
    rwa [hopen] at this
  have h44 := footnote_8_44 (tsd_quantity_nash a c g f).1.1 hF (tsdq₁_hasDerivAt a c Kb)
    (tsdq₂_hasDerivAt a c Kb) hconc hmax
  have hq₁ : 0 < tsdq₁ a c Kb := by
    have hKb0 : 0 < Kb := by rw [hKb]; exact div_pos (by linarith) (by linarith)
    have : tsdq₁ a c Kb = g * Kb := by linarith
    rw [this]; exact mul_pos (by linarith) hKb0
  exact ⟨hconc, hmax, hopen, h44.1.2 (by nlinarith)⟩

/-- The sign rule (`tax_x₂_eq_R₂`, `claim_8_3_g`) in the quantity game. Firm 2's profit is
`Q(q₁, q₂) + h(K)` with `h ≡ −f`, its unique best reply is `R₂(q₁) = (a − q₁ − c)/2`, so
`q₂* = R₂ ∘ q₁*`, `dq₂*/dK = R₂'·dq₁*/dK = −1/3`, and with `q₁*, q₂* > 0` (same nature)
`sign((∂Π¹/∂q₂)(dq₂*/dK)) = sign((∂Π²/∂q₁)(dq₁*/dK)) × sign(R₂') = (−1)(−1) = +1`. -/
theorem tsd_quantity_signRule (a c g f K : ℝ) (h₁ : 0 < tsdq₁ a c K) (h₂ : 0 < tsdq₂ a c K) :
    HasDerivAt (tsdq₂ a c) (-1 / 2 * (2 / 3)) K ∧
      SignType.sign (-tsdq₁ a c K * (-1 / 2 * (2 / 3))) =
        SignType.sign (-tsdq₂ a c K * (2 / 3)) * SignType.sign (-1 / 2 : ℝ) := by
  have hQ : tsdQ₂ a c f = fun _ u v => v * (a - u - v - c) + (fun _ => -f) (0 : ℝ) := by
    funext K u v; simp only [tsdQ₂]; ring
  have hN := (tsd_quantity_nash a c g f).1.1
  rw [hQ] at hN
  have hR : ∀ k, tsdq₂ a c k = tsdR₂q a c (tsdq₁ a c k) :=
    tax_x₂_eq_R₂ (Q := fun u v => v * (a - u - v - c)) (h := fun _ => -f) hN
      (fun u v hv => by
        have := hv ((a - u - c) / 2)
        have e : (v - (a - u - c) / 2) ^ 2 ≤ 0 := by nlinarith
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm e (sq_nonneg _))
        simp only [tsdR₂q]; linarith)
  have hR₂ : HasDerivAt (tsdR₂q a c) (-1 / 2) (tsdq₁ a c K) := by
    have h : tsdR₂q a c = fun k => (a - c) / 2 + -1 / 2 * k := by
      funext k; simp only [tsdR₂q]; ring
    rw [h]; exact tax_affine_hasDerivAt _ _ _
  exact claim_8_3_g hR (tsdq₁_hasDerivAt a c K) hR₂
    (by rw [sign_neg (neg_neg_iff_pos.2 h₁), sign_neg (neg_neg_iff_pos.2 h₂)])

/-! ## The modified Spence–Dixit game: price competition (Exercise 8.7, p. 327 example) -/

/-- Firm 1's profit in the price game (Tirole, Exercise 8.7, p. 325): linear differentiated
demand `D₁ = a − p₁ + d p₂` (substitutes for `d > 0`), marginal cost `c − K`, investment cost
`gK²/2`. -/
noncomputable def tsdP₁ (a d c g K p₁ p₂ : ℝ) : ℝ :=
  (p₁ - (c - K)) * (a - p₁ + d * p₂) - g * K ^ 2 / 2

/-- The entrant's profit in the price game: demand `a − p₂ + d p₁`, marginal cost `c`, entry
cost `f`. -/
def tsdP₂ (a d c f _K p₁ p₂ : ℝ) : ℝ := (p₂ - c) * (a - p₂ + d * p₁) - f

/-- Firm 1's Bertrand price `p₁*(K) = (2(a + c − K) + d(a + c))/(4 − d²)`. -/
noncomputable def tsdp₁ (a d c K : ℝ) : ℝ := (2 * (a + c - K) + d * (a + c)) / (4 - d ^ 2)

/-- Firm 2's Bertrand price `p₂*(K) = (2(a + c) + d(a + c − K))/(4 − d²)`. -/
noncomputable def tsdp₂ (a d c K : ℝ) : ℝ := (2 * (a + c) + d * (a + c - K)) / (4 - d ^ 2)

/-- A firm with profit `(x − c₀)(A − x)` maximises it at `p` with `2p = A + c₀`. -/
theorem tax_linear_br {A c₀ p : ℝ} (h : 2 * p = A + c₀) (x : ℝ) :
    (x - c₀) * (A - x) ≤ (p - c₀) * (A - p) := by
  have e : (p - c₀) * (A - p) - (x - c₀) * (A - x) = (x - p) ^ 2 := by
    linear_combination (x - p) * h
  nlinarith [sq_nonneg (x - p)]

theorem tsdp_foc {a d c : ℝ} (hd : d ^ 2 < 4) (K : ℝ) :
    2 * tsdp₁ a d c K = a + d * tsdp₂ a d c K + (c - K) ∧
      2 * tsdp₂ a d c K = a + d * tsdp₁ a d c K + c := by
  have hne : 4 - d ^ 2 ≠ 0 := by linarith
  constructor <;> (simp only [tsdp₁, tsdp₂]; field_simp; ring)

/-- The price game's second-period equilibrium (`d² < 4`): `(p₁*(K), p₂*(K))` is a Nash
equilibrium for every `K` (global best responses). -/
theorem tsd_price_nash {a d c g f : ℝ} (hd : d ^ 2 < 4) :
    TaxSecondStageNash (tsdP₁ a d c g) (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) := by
  intro K
  obtain ⟨h1, h2⟩ := tsdp_foc (a := a) (c := c) hd K
  refine ⟨fun b => ?_, fun b => ?_⟩
  · simp only [tsdP₁]
    have := tax_linear_br (A := a + d * tsdp₂ a d c K) (c₀ := c - K) (p := tsdp₁ a d c K)
      (by linarith) b
    linarith
  · simp only [tsdP₂]
    have := tax_linear_br (A := a + d * tsdp₁ a d c K) (c₀ := c) (p := tsdp₂ a d c K)
      (by linarith) b
    linarith

/-- The partial derivatives of the entrant's price-game profit: `∂Π²/∂K = 0`,
`∂Π²/∂p₁ = d(p₂ − c)`, `∂Π²/∂p₂ = a − 2p₂ + d p₁ + c`. -/
theorem tsd_price_partials₂ (a d c f K p₁ p₂ : ℝ) :
    HasTaxPartials (tsdP₂ a d c f) 0 ((p₂ - c) * d) (a - 2 * p₂ + d * p₁ + c) K p₁ p₂ := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.snd
  have h := ((h2.sub_const c).mul ((h2.const_sub a).add (h1.const_mul d))).sub_const f
  unfold HasTaxPartials tsdP₂
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp [taxLin_apply]
  ring

/-- The partial derivatives of firm 1's price-game profit: `∂Π¹/∂K = D₁ − gK`,
`∂Π¹/∂p₁ = a − 2p₁ + d p₂ + c − K`, `∂Π¹/∂p₂ = d(p₁ − c + K)`. -/
theorem tsd_price_partials₁ (a d c g K p₁ p₂ : ℝ) :
    HasTaxPartials (tsdP₁ a d c g) (a - p₁ + d * p₂ - g * K) (a - 2 * p₁ + d * p₂ + c - K)
      ((p₁ - c + K) * d) K p₁ p₂ := by
  have hK : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (K, p₁, p₂) := hasFDerivAt_fst
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.snd
  have h := ((h1.sub (hK.const_sub c)).mul ((h1.const_sub a).add (h2.const_mul d))).sub
    ((hK.mul hK).const_mul (g / 2))
  unfold HasTaxPartials tsdP₁
  convert h using 1
  · funext v; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [taxLin_apply]
    ring

theorem tsdp₁_hasDerivAt (a d c K : ℝ) : HasDerivAt (tsdp₁ a d c) (-2 / (4 - d ^ 2)) K := by
  have h : tsdp₁ a d c = fun k => (2 * (a + c) + d * (a + c)) / (4 - d ^ 2) +
      -2 / (4 - d ^ 2) * k := by
    funext k; simp only [tsdp₁]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

theorem tsdp₂_hasDerivAt (a d c K : ℝ) : HasDerivAt (tsdp₂ a d c) (-d / (4 - d ^ 2)) K := by
  have h : tsdp₂ a d c = fun k => (2 * (a + c) + d * (a + c)) / (4 - d ^ 2) +
      -d / (4 - d ^ 2) * k := by
    funext k; simp only [tsdp₂]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

/-- The entrant's reduced profit in the price game is `(p₂*(K) − c)² − f`. -/
theorem tsd_price_entrant {a d c f : ℝ} (hd : d ^ 2 < 4) (K : ℝ) :
    taxEntrant (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) K = (tsdp₂ a d c K - c) ^ 2 - f := by
  have h2 := (tsdp_foc (a := a) (c := c) hd K).2
  simp only [taxEntrant, tsdP₂]
  have : a - tsdp₂ a d c K + d * tsdp₁ a d c K = tsdp₂ a d c K - c := by linarith
  rw [this]; ring

/-- **Exercise 8.7** (Tirole, p. 325; Answer p. 355, figure 8.22), the linear instance. With
`0 < d < 2`: a lower marginal cost shifts `R₁` to the left, both prices fall
(`dp₁*/dK = −2/(4 − d²) < 0`, `dp₂*/dK = −d/(4 − d²) < 0`), investment makes firm 1 tough
wherever firm 2 prices above cost, and the entry-deterring `K_d` exceeds any level `K̄` at which
entry occurs (in particular the open-loop level, when entry is not blockaded there): firm 1
over-invests to deter. Derived from the general `exercise_8_7` and `footnote_8_40`. -/
theorem exercise_8_7_instance {a d c g f : ℝ} (hd0 : 0 < d) (hd2 : d < 2) :
    (∀ K, c < tsdp₂ a d c K → -2 / (4 - d ^ 2) < 0 ∧ -d / (4 - d ^ 2) < 0 ∧
      IsInvestmentTough (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) K) ∧
    ∀ Kd Kb, c < tsdp₂ a d c Kd → c < tsdp₂ a d c Kb →
      IsEntryDeterred (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) Kd →
      IsEntryAccommodated (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) Kb → Kb < Kd := by
  have hd : d ^ 2 < 4 := by nlinarith
  have h4 : 0 < 4 - d ^ 2 := by linarith
  refine ⟨fun K hK => ?_, fun Kd Kb hKd hKb hdet hacc => ?_⟩
  · have hR₁ : HasFDerivAt (fun z : ℝ × ℝ => (a + d * z.2 + (c - z.1)) / 2)
        ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (K, tsdp₂ a d c K) := by
      have := ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add ((a + c) / 2)
        (x := (K, tsdp₂ a d c K))
      convert this using 1
      funext z
      simp
      ring
    have hR₂ : HasDerivAt (fun x => (a + d * x + c) / 2) (d / 2) (tsdp₁ a d c K) := by
      have h : (fun x => (a + d * x + c) / 2) = fun x => (a + c) / 2 + d / 2 * x := by
        funext x; ring
      rw [h]; exact tax_affine_hasDerivAt _ _ _
    have hg : 0 < (tsdp₂ a d c K - c) * d := mul_pos (by linarith) hd0
    have hex := exercise_8_7 (R₁ := fun k p => (a + d * p + (c - k)) / 2)
      (R₂ := fun x => (a + d * x + c) / 2) (tsd_price_nash (g := g) hd)
      (tsd_price_partials₂ a d c f K _ _) hg
      (fun k => by have := (tsdp_foc (a := a) (c := c) hd k).1; linarith)
      (fun k => by have := (tsdp_foc (a := a) (c := c) hd k).2; linarith)
      hR₁ hR₂ (tsdp₁_hasDerivAt a d c K) (tsdp₂_hasDerivAt a d c K) (by norm_num)
      (by linarith) (by nlinarith)
    exact ⟨hex.1, hex.2.1, hex.2.2⟩
  · have hanti : StrictAntiOn (taxEntrant (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c))
        {K | c < tsdp₂ a d c K} := by
      intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq] at hx hy
      rw [tsd_price_entrant hd, tsd_price_entrant hd]
      have hlt : tsdp₂ a d c y < tsdp₂ a d c x := by
        simp only [tsdp₂]
        rw [div_lt_div_iff_of_pos_right h4]
        nlinarith
      nlinarith
    exact (footnote_8_40 (D := taxEntrant (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c))
      (S := {K | c < tsdp₂ a d c K}) hKd hKb hdet hacc).1 hanti

/-- **Example** (Tirole, §8.3.2, p. 327), the price game under accommodation. With
`0 < d < 2` and `p₁* > c − K`: firm 1's strategic effect `(∂Π¹/∂p₂)(dp₂*/dK)
= d(p₁ − c + K)·(−d/(4 − d²))` is negative, so firm 1 under-invests to accommodate (puppy dog),
while deterrence calls for the top dog (tough, strategic complements). -/
theorem tsd_price_puppyDog {a d c g : ℝ} (hd0 : 0 < d) (hd2 : d < 2) (K : ℝ)
    (h₁ : c - K < tsdp₁ a d c K) :
    (tsdp₁ a d c K - c + K) * d * (-d / (4 - d ^ 2)) < 0 ∧
      HasDerivAt (taxIncumbent (tsdP₁ a d c g) (tsdp₁ a d c) (tsdp₂ a d c))
        (a - tsdp₁ a d c K + d * tsdp₂ a d c K - g * K +
          (tsdp₁ a d c K - c + K) * d * (-d / (4 - d ^ 2))) K ∧
      taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog := by
  have hd : d ^ 2 < 4 := by nlinarith
  have h4 : 0 < 4 - d ^ 2 := by linarith
  refine ⟨mul_neg_of_pos_of_neg (mul_pos (by linarith) hd0)
    (div_neg_of_neg_of_pos (by linarith) h4), ?_, by decide, by decide⟩
  exact (claim_8_3_f (tsd_price_nash (f := 0) hd) (tsd_price_partials₁ a d c g K _ _)
    (tsdp₁_hasDerivAt a d c K) (tsdp₂_hasDerivAt a d c K)).2

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Applications of the taxonomy

Tirole, §8.4 (pp. 328–336), Examples 1–7, and the Answers to Exercises 8.8 and 8.9 (p. 355).
Examples 8 (tying) and 9 (compatibility) are in `TIOEntryAccommodationExit.TyingAndCompatibility`.

* The linear differentiated price duopoly `appProfit` (demand `a − pᵢ + d pⱼ`, unit cost `c`),
  bridged to §8.3's `tsdP₁`, `tsdP₂`: reaction function `appR`, Nash price `appNash`, global
  Nash equilibrium (`app_nash_isNash`).
* The leader's first-order gain (`app_leader_gain`): if firm 2's reaction slopes up and firm 1's
  profit rises with `p₂`, raising `p₁` above `p₁*` with firm 2 reacting raises firm 1's profit,
  for all small increases. Stackelberg price leadership (`claim_8_4_d`, `figure_8_11`),
  footnote 53 (`claim_8_4_e`, `claim_8_4_e_instance`).
* Most-favoured-customer clause (Example 4): the modified profit `mfcProfit`, the jump of
  marginal profit (`claim_8_4_f`), the algebra and the kinked reaction (`claim_8_4_g`,
  `claim_8_4_g_reaction`, `figure_8_12`), footnote 54 (`footnote_8_54`), the second-period
  equilibrium and footnote 55 (`claim_8_4_h`, `footnote_8_55`), the profitable unilateral
  deviation (`claim_8_4_f_deviation`) and the rival's larger gain.
* Example 1 and footnote 47 (Gelman–Salop judo economics, linear demand): `footnote_8_47`.
* Example 2 (principle of differentiation, via Ch 7's location game): `claim_8_4_b`,
  `footnote_8_48`. Example 3 (learning by doing, via §8.3's Spence–Dixit instances):
  `lbd_quantity`, `lbd_price`. Example 5 (multimarket oligopoly): `claim_8_4_i`. Example 6
  (export subsidy): `claim_8_4_j`.
* Exercise 8.8 (quota, false: the foreign firm gains): `exercise_8_8`. Exercise 8.9 (price
  floor): `exercise_8_9`, `exercise_8_9_general`, `figure_8_23`.

Departures (see the corrections file): footnote 47's game is solved for linear demand; the
"discontinuous" second-period reaction curve of p. 331 is continuous (kinked) when profit is
concave in own price; Exercise 8.8 assumes that consumers rationed by the quota do not switch.
-/

namespace TIO.EntryAccommodationExit

/-! ## The linear differentiated price duopoly -/

/-- Firm `i`'s profit in the symmetric linear differentiated price duopoly (Tirole, §8.4,
pp. 330–331): demand `Dᵢ(pᵢ, pⱼ) = a − pᵢ + d pⱼ` (substitutes for `d > 0`), unit cost `c`;
own price first. -/
def appProfit (a d c p q : ℝ) : ℝ := (p - c) * (a - p + d * q)

/-- The reaction function `R(q) = (a + c + d q)/2` (prices are strategic complements, `d > 0`). -/
noncomputable def appR (a d c q : ℝ) : ℝ := (a + c + d * q) / 2

/-- The Nash price `p* = (a + c)/(2 − d)`. -/
noncomputable def appNash (a d c : ℝ) : ℝ := (a + c) / (2 - d)

/-- Bridge to §8.3's price game: `appProfit` is `tsdP₁` with `K = 0`, `g = 0`, and firm 2's
`tsdP₂` with `f = 0`. -/
theorem app_bridge (a d c p q K : ℝ) :
    appProfit a d c p q = tsdP₁ a d c 0 0 p q ∧ appProfit a d c q p = tsdP₂ a d c 0 K p q := by
  simp only [appProfit, tsdP₁, tsdP₂]; constructor <;> ring

theorem app_br (a d c q x : ℝ) : appProfit a d c x q ≤ appProfit a d c (appR a d c q) q := by
  have := tax_linear_br (A := a + d * q) (c₀ := c) (p := appR a d c q)
    (by simp only [appR]; ring) x
  simp only [appProfit]; linarith

theorem app_R_nash {a d c : ℝ} (hd : d < 2) : appR a d c (appNash a d c) = appNash a d c := by
  have h : 2 - d ≠ 0 := by linarith
  simp only [appR, appNash]; field_simp; ring

/-- The Nash quantity equals the mark-up: `a − p* + d p* = p* − c`. -/
theorem app_nash_q {a d c : ℝ} (hd : d < 2) :
    a - appNash a d c + d * appNash a d c = appNash a d c - c := by
  have h : 2 - d ≠ 0 := by linarith
  simp only [appNash]; field_simp; ring

/-- `p*` agrees with §8.3's Bertrand price `tsdp₁ a d c 0` (for `d² < 4`). -/
theorem app_nash_eq_tsdp {a d c : ℝ} (hd0 : 0 < d) (hd : d < 2) :
    appNash a d c = tsdp₁ a d c 0 ∧ appNash a d c = tsdp₂ a d c 0 := by
  have h1 : 2 - d ≠ 0 := by linarith
  have h2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  simp only [appNash, tsdp₁, tsdp₂]
  constructor <;> (field_simp; ring)

/-- The simultaneous-move equilibrium: `(p*, p*)` is a Nash equilibrium (Ch 5's `IsNashPair`,
global best responses) with profit `(p* − c)²` each. -/
theorem app_nash_isNash {a d c : ℝ} (hd : d < 2) :
    ShortRunPriceCompetition.IsNashPair (appProfit a d c) (appProfit a d c) (appNash a d c)
      (appNash a d c) ∧ appProfit a d c (appNash a d c) (appNash a d c) =
        (appNash a d c - c) ^ 2 := by
  have hR := app_R_nash (a := a) (c := c) hd
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, ?_⟩
  · have := app_br a d c (appNash a d c) b; rwa [hR] at this
  · have := app_br a d c (appNash a d c) b; rwa [hR] at this
  · simp only [appProfit]; rw [app_nash_q hd]; ring

/-- The partial derivatives of `appProfit`: `∂/∂p = a − 2p + dq + c`, `∂/∂q = d(p − c)`. -/
theorem app_hasFDerivAt (a d c p q : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => appProfit a d c z.1 z.2)
      ((a - 2 * p + d * q + c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p - c) * d) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, q) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (p, q) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (p, q) :=
    hasFDerivAt_snd
  have h := (h1.sub_const c).mul ((h1.const_sub a).add (h2.const_mul d))
  unfold appProfit
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- Firm 1's profit along firm 2's reaction, `p*` plus `ε`: with `q* = p* − c`,
`Π¹(p* + ε, R(p* + ε)) = (q* + ε)(q* − ε + d²ε/2)`. -/
theorem app_leader_eq {a d c : ℝ} (hd : d < 2) (ε : ℝ) :
    appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) =
      (appNash a d c - c + ε) * (appNash a d c - c - ε + d ^ 2 * ε / 2) := by
  have hq := app_nash_q (a := a) (c := c) hd
  have hR := app_R_nash (a := a) (c := c) hd
  have e : appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 := by
    have := hR; simp only [appR] at this ⊢; linarith
  rw [e]; simp only [appProfit]
  have : a - (appNash a d c + ε) + d * (appNash a d c + d * ε / 2) =
      appNash a d c - c - ε + d ^ 2 * ε / 2 := by linarith
  rw [this]; ring

/-! ## The leader's first-order gain (pp. 330–331, p. 355) -/

open Filter Topology in
/-- **The envelope argument** (Tirole, §8.4, pp. 330–331; Answer 8.9, p. 355). Let firm 1's
profit `Π¹` be differentiable at the Nash point `(p₁*, p₂*)` with partials `g₁, g₂`, let `p₁*` be
a best response to `p₂*`, and let firm 2's reaction `R₂` (with `R₂(p₁*) = p₂*`) have slope `r`.
Then `g₁ = 0` (envelope theorem: the direct effect of moving `p₁` is second order), the profit
along firm 2's reaction has derivative `g₂ r` at `p₁*`, and if `g₂ r > 0` (firm 1 gains from a
higher `p₂`, reactions slope up) then for every small `ε > 0`,
`Π¹(p₁* + ε, R₂(p₁* + ε)) > Π¹(p₁*, p₂*)`: the indirect effect is first order. -/
theorem app_leader_gain {P : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {p₁ p₂ g₁ g₂ r : ℝ}
    (hP : HasFDerivAt (fun z : ℝ × ℝ => P z.1 z.2)
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₁, p₂))
    (hmax : ∀ x, P x p₂ ≤ P p₁ p₂) (hR : R₂ p₁ = p₂) (hr : HasDerivAt R₂ r p₁)
    (hpos : 0 < g₂ * r) :
    g₁ = 0 ∧ HasDerivAt (fun x => P x (R₂ x)) (g₂ * r) p₁ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P p₁ p₂ < P (p₁ + ε) (R₂ (p₁ + ε)) := by
  have hx : HasDerivAt (fun x => P x p₂) g₁ p₁ := by
    have h := hP.comp_hasDerivAt p₁ ((hasDerivAt_id p₁).prodMk (hasDerivAt_const p₁ p₂))
    have e : (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), (0 : ℝ)) = g₁ := by simp
    rw [e] at h
    exact h
  have hg : g₁ = 0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) hx
  have hL : HasDerivAt (fun x => P x (R₂ x)) (g₂ * r) p₁ := by
    rw [← hR] at hP
    have h := hP.comp_hasDerivAt p₁ ((hasDerivAt_id p₁).prodMk hr)
    have e : (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 : ℝ), r) = g₂ * r := by simp [hg]
    rw [e] at h
    exact h
  refine ⟨hg, hL, ?_⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ • ((fun x => P x (R₂ x)) (p₁ + t) - (fun x => P x (R₂ x)) p₁) :=
    hL.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u, hu, fun ε hε hεu => ?_⟩
  have h := hsub ⟨hε, hεu⟩
  simp only [Set.mem_ofPred_eq, smul_eq_mul, hR] at h
  have := (mul_pos_iff_of_pos_left (inv_pos.2 hε)).1 h
  linarith

/-- The hypotheses of `app_leader_gain` hold in the linear duopoly (`0 < d < 2`, `p* > c`):
`∂Π¹/∂p₂ = d(p* − c) > 0`, `R' = d/2 > 0`. -/
theorem app_leader_gain_instance {a d c : ℝ} (hd0 : 0 < d) (hd : d < 2) (hq : c < appNash a d c) :
    0 = a - 2 * appNash a d c + d * appNash a d c + c ∧
      HasDerivAt (appR a d c) (d / 2) (appNash a d c) ∧
      0 < (appNash a d c - c) * d * (d / 2) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) := by
  have hr : HasDerivAt (appR a d c) (d / 2) (appNash a d c) := by
    have h := ((hasDerivAt_id (appNash a d c)).const_mul d).const_add (a + c) |>.div_const 2
    convert h using 1
    · funext x; simp [appR]
    · simp
  have hpos : 0 < (appNash a d c - c) * d * (d / 2) := by
    have := mul_pos (sub_pos.2 hq) hd0; positivity
  obtain ⟨hg, -, hε⟩ := app_leader_gain (P := appProfit a d c) (R₂ := appR a d c)
    (app_hasFDerivAt a d c (appNash a d c) (appNash a d c))
    (fun x => (app_nash_isNash (a := a) (c := c) hd).1.1 x) (app_R_nash hd) hr hpos
  exact ⟨hg.symm, hr, hpos, hε⟩

/-- **Claim** (Tirole, §8.4, Example 4, pp. 330–331), Stackelberg price leadership. Under the
hypotheses of `app_leader_gain` (firm 1 differentiable at the Nash point, `p₁*` a best response
to `p₂*`, `R₂(p₁*) = p₂*`, `(∂Π¹/∂p₂)R₂' > 0`): raising `p₁` slightly above `p₁*` costs only
a second-order direct loss (`∂Π¹/∂p₁ = 0`) and yields a first-order gain through firm 2's
price rise, so `p₁*` is not an optimal leader price. -/
theorem claim_8_4_d {P : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {p₁ p₂ g₁ g₂ r : ℝ}
    (hP : HasFDerivAt (fun z : ℝ × ℝ => P z.1 z.2)
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₁, p₂))
    (hmax : ∀ x, P x p₂ ≤ P p₁ p₂) (hR : R₂ p₁ = p₂) (hr : HasDerivAt R₂ r p₁)
    (hpos : 0 < g₂ * r) :
    g₁ = 0 ∧ ¬ ∀ x, P x (R₂ x) ≤ P p₁ (R₂ p₁) := by
  obtain ⟨hg, -, ε₀, hε₀, hε⟩ := app_leader_gain hP hmax hR hr hpos
  refine ⟨hg, fun h => ?_⟩
  have h1 := hε (ε₀ / 2) (by positivity) (by linarith)
  have h2 := h (p₁ + ε₀ / 2)
  rw [hR] at h2
  linarith

/-- **Figure 8.11** (Tirole, p. 330), the linear instance of Stackelberg price leadership
(`0 < d`, `d² < 2`, `p* > c`): both reaction curves slope up (`R' = d/2`), the leader's profit
`L(p) = Π¹(p, R(p))` is maximised at `pᴸ = p* + (p* − c)d²/(4 − 2d²) > p*`, `L` is weakly below
`L(p*)` to the left of `p*`, and every maximiser of `L` exceeds `p*`. -/
theorem figure_8_11 {a d c : ℝ} (hd0 : 0 < d) (hd2 : d ^ 2 < 2) (hq : c < appNash a d c) :
    0 < d / 2 ∧
      (∀ x, appProfit a d c x (appR a d c x) ≤ appProfit a d c
        (appNash a d c + (appNash a d c - c) * d ^ 2 / (4 - 2 * d ^ 2))
        (appR a d c (appNash a d c + (appNash a d c - c) * d ^ 2 / (4 - 2 * d ^ 2)))) ∧
      appNash a d c < appNash a d c + (appNash a d c - c) * d ^ 2 / (4 - 2 * d ^ 2) ∧
      (∀ x ≤ appNash a d c, appProfit a d c x (appR a d c x) ≤
        appProfit a d c (appNash a d c) (appR a d c (appNash a d c))) ∧
      ∀ p, (∀ x, appProfit a d c x (appR a d c x) ≤ appProfit a d c p (appR a d c p)) →
        appNash a d c < p := by
  have hd : d < 2 := by nlinarith
  set q := appNash a d c - c with hqdef
  have hq0 : 0 < q := by linarith
  have h42 : 0 < 4 - 2 * d ^ 2 := by linarith
  have h42' : 4 - 2 * d ^ 2 ≠ 0 := h42.ne'
  have hL : ∀ x, appProfit a d c x (appR a d c x) =
      (q + (x - appNash a d c)) * (q - (x - appNash a d c) + d ^ 2 * (x - appNash a d c) / 2) := by
    intro x
    have := app_leader_eq (a := a) (c := c) hd (x - appNash a d c)
    rw [show appNash a d c + (x - appNash a d c) = x by ring] at this
    rw [this]
  set e := q * d ^ 2 / (4 - 2 * d ^ 2) with he
  have he0 : 0 < e := by have := mul_pos hq0 (pow_pos hd0 2); positivity
  have he' : e * (4 - 2 * d ^ 2) = q * d ^ 2 := by rw [he, div_mul_cancel₀ _ h42']
  have hmax : ∀ x, appProfit a d c x (appR a d c x) ≤
      appProfit a d c (appNash a d c + e) (appR a d c (appNash a d c + e)) := by
    intro x
    rw [hL, hL, show appNash a d c + e - appNash a d c = e by ring]
    set y := x - appNash a d c
    have key : (q + e) * (q - e + d ^ 2 * e / 2) - (q + y) * (q - y + d ^ 2 * y / 2) =
        (1 - d ^ 2 / 2) * (y - e) ^ 2 := by
      linear_combination (-(1 / 2) * (e - y)) * he'
    nlinarith [sq_nonneg (y - e)]
  have hleft : ∀ x ≤ appNash a d c, appProfit a d c x (appR a d c x) ≤
      appProfit a d c (appNash a d c) (appR a d c (appNash a d c)) := by
    intro x hx
    rw [hL, hL, sub_self]
    have hy : x - appNash a d c ≤ 0 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hq0.le (sq_nonneg d)) (neg_nonneg.2 hy),
      mul_nonneg (sq_nonneg (x - appNash a d c)) (show 0 ≤ 1 - d ^ 2 / 2 by linarith)]
  refine ⟨by positivity, hmax, by linarith, hleft, fun p hp => ?_⟩
  by_contra hcon
  have h1 := hleft p (not_lt.1 hcon)
  have h2 := hp (appNash a d c + e)
  have h3 : appProfit a d c (appNash a d c) (appR a d c (appNash a d c)) <
      appProfit a d c (appNash a d c + e) (appR a d c (appNash a d c + e)) := by
    rw [hL, hL, sub_self, show appNash a d c + e - appNash a d c = e by ring]
    have : (q + e) * (q - e + d ^ 2 * e / 2) - (q + 0) * (q - 0 + d ^ 2 * 0 / 2) =
        (1 - d ^ 2 / 2) * e ^ 2 := by
      linear_combination (-(1 / 2) * e) * he'
    nlinarith [mul_pos (show 0 < 1 - d ^ 2 / 2 by linarith) (pow_pos he0 2)]
  linarith

/-- **Footnote 53** (Tirole, p. 331). With symmetric profit functions `Π(own, rival)`, if `R(p̊)`
is the unique best response to `p̊`, `R(p̊) ≠ p̊`, and profit strictly increases with the rival's
price, then `R(p̊) < p̊` gives `Π(R(p̊), p̊) > Π(p̊, p̊) > Π(p̊, R(p̊))`: the follower earns more
than the leader. -/
theorem claim_8_4_e {P : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {p : ℝ} (hbr : ∀ x, P x p ≤ P (R p) p)
    (huniq : ∀ x, P x p = P (R p) p → x = R p) (hlt : R p < p)
    (hinc : ∀ y y', y < y' → P p y < P p y') :
    P p p < P (R p) p ∧ P p (R p) < P p p := by
  exact ⟨lt_of_le_of_ne (hbr p) fun h => hlt.ne' (huniq p h), hinc _ _ hlt⟩

/-- **Footnote 53** (Tirole, p. 331), the linear instance (`0 < d < 2`): `R(p) < p` exactly for
`p > p*`, `R(p)` is the unique best response, profit strictly increases with the rival's price
when `p > c`; hence at any leader price `p̊ > p*` the follower earns more than the leader. -/
theorem claim_8_4_e_instance {a d c p : ℝ} (hd0 : 0 < d) (hd : d < 2) (hc : c < p) :
    (appR a d c p < p ↔ appNash a d c < p) ∧
      (appNash a d c < p → appProfit a d c p p < appProfit a d c (appR a d c p) p ∧
        appProfit a d c p (appR a d c p) < appProfit a d c p p) := by
  have h2 : 0 < 2 - d := by linarith
  have hiff : appR a d c p < p ↔ appNash a d c < p := by
    simp only [appR, appNash]
    rw [div_lt_iff₀ h2]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff, fun hp => claim_8_4_e (P := appProfit a d c) (R := appR a d c)
    (fun x => app_br a d c p x) (fun x hx => ?_) (hiff.2 hp) fun y y' hy => ?_⟩
  · have := tax_linear_br (A := a + d * p) (c₀ := c) (p := appR a d c p)
      (by simp only [appR]; ring) x
    simp only [appProfit, appR] at hx ⊢
    have e : (x - (a + c + d * p) / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e
    linarith
  · simp only [appProfit]
    have := mul_pos (sub_pos.2 hc) (mul_pos hd0 (sub_pos.2 hy))
    nlinarith

/-! ## Example 4: the most-favoured-customer clause (pp. 330–332) -/

/-- Firm 1's second-period profit with price protection at `p̊₁` (Tirole, §8.4, p. 331): with
first-period sales `q̊₁`, `Π̊¹(p₁, p₂) = Π¹(p₁, p₂)` if `p₁ ≥ p̊₁` and
`Π¹(p₁, p₂) − (p̊₁ − p₁)q̊₁` if `p₁ < p̊₁`. -/
noncomputable def mfcProfit (P : ℝ → ℝ → ℝ) (pr q p₁ p₂ : ℝ) : ℝ :=
  if pr ≤ p₁ then P p₁ p₂ else P p₁ p₂ - (pr - p₁) * q

/-- **Claim** (Tirole, §8.4, Example 4, p. 331). Firm 1's marginal profit is discontinuous at
`p₁ = p̊₁`: if `Π¹(·, p₂)` has derivative `g` at `p̊₁`, then `Π̊¹(·, p₂)` has right derivative
`g` and left derivative `g + q̊₁`. If `p̊₁ = R₁(p̊₂)` (a best response to `p̊₂`), then
`Π¹₁(p̊₁, p̊₂) = 0` and the left derivative `Π¹₁(p̊₁, p̊₂) + q̊₁` is positive for `q̊₁ > 0`. -/
theorem claim_8_4_f {P : ℝ → ℝ → ℝ} {pr q p₂ g : ℝ} (hP : HasDerivAt (fun x => P x p₂) g pr) :
    HasDerivWithinAt (fun x => mfcProfit P pr q x p₂) g (Set.Ici pr) pr ∧
      HasDerivWithinAt (fun x => mfcProfit P pr q x p₂) (g + q) (Set.Iic pr) pr ∧
      ((∀ x, P x p₂ ≤ P pr p₂) → 0 < q → g = 0 ∧ 0 < g + q) := by
  refine ⟨hP.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) Set.self_mem_Ici, ?_, fun hmax hq => ?_⟩
  · simp only [mfcProfit, Set.mem_Ici.1 hx, ↓reduceIte]
  · have h : HasDerivAt (fun x => P x p₂ - (pr - x) * q) (g + q) pr := by
      have := hP.sub (((hasDerivAt_const pr pr).sub (hasDerivAt_id' pr)).mul_const q)
      convert this using 1; ring
    refine h.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) Set.self_mem_Iic
    rcases (Set.mem_Iic.1 hx).lt_or_eq with h' | h'
    · simp only [mfcProfit, not_le.2 h', ↓reduceIte]
    · subst h'; simp [mfcProfit]
  · have hg : g = 0 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hP
    exact ⟨hg, by linarith⟩

/-- **Claim** (Tirole, §8.4, Example 4, p. 332), the algebra. With `Π¹ = (p₁ − c)D₁`, for
`p₁ < p̊₁`, `Π̊¹ = (p₁ − c)[D₁(p₁, p₂) + q̊₁] − (p̊₁ − c)q̊₁`: below `p̊₁` firm 1 acts as if it
faced demand `D₁ + q̊₁` (the last term is a constant). -/
theorem claim_8_4_g {D : ℝ → ℝ → ℝ} {c pr q p₁ p₂ : ℝ} (h : p₁ < pr) :
    mfcProfit (fun x y => (x - c) * D x y) pr q p₁ p₂ =
      (p₁ - c) * (D p₁ p₂ + q) - (pr - c) * q := by
  simp only [mfcProfit, not_le.2 h, ↓reduceIte]; ring

/-- Firm 1's second-period reaction with price protection in the linear duopoly:
`R̊₁(p₂) = max(R₁(p₂), min(p̊₁, R₁(p₂) + q̊₁/2))`, where `R₁` is the reaction for demand `D₁`
and `R₁ + q̊₁/2` the reaction for demand `D₁ + q̊₁`. -/
noncomputable def mfcR (a d c pr q p₂ : ℝ) : ℝ :=
  max (appR a d c p₂) (min pr (appR a d c p₂ + q / 2))

/-- **Claim** (Tirole, §8.4, Example 4, p. 332), the kinked reaction, linear instance with global
optimality. For `q̊₁ ≥ 0`, `R̊₁(p₂)` maximises `Π̊¹(·, p₂)` over all prices: it is the reaction for
demand `D₁` when that is at least `p̊₁`, the reaction for demand `D₁ + q̊₁` when that is strictly
below `p̊₁`, and `p̊₁` otherwise. -/
theorem claim_8_4_g_reaction {a d c pr q p₂ : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    mfcProfit (appProfit a d c) pr q x p₂ ≤
      mfcProfit (appProfit a d c) pr q (mfcR a d c pr q p₂) p₂ := by
  set m := appR a d c p₂ with hm
  have hf : ∀ y, appProfit a d c y p₂ = (y - c) * (2 * m - c - y) := by
    intro y; simp only [appProfit, hm, appR]; ring
  have hlo : ∀ y, y < pr → mfcProfit (appProfit a d c) pr q y p₂ =
      (y - c) * (2 * m - c - y) - (pr - y) * q := by
    intro y hy; simp only [mfcProfit, not_le.2 hy, ↓reduceIte, hf]
  have hhi : ∀ y, pr ≤ y → mfcProfit (appProfit a d c) pr q y p₂ = (y - c) * (2 * m - c - y) := by
    intro y hy; simp only [mfcProfit, hy, ↓reduceIte, hf]
  have hle : ∀ y, mfcProfit (appProfit a d c) pr q y p₂ ≤ (y - c) * (2 * m - c - y) := by
    intro y
    rcases lt_or_ge y pr with h | h
    · rw [hlo y h]; nlinarith
    · rw [hhi y h]
  rcases le_or_gt pr m with h1 | h1
  · have hR : mfcR a d c pr q p₂ = m := by
      simp only [mfcR, ← hm]; exact max_eq_left (le_trans (min_le_left _ _) h1)
    rw [hR, hhi m h1]
    nlinarith [hle x, sq_nonneg (x - m)]
  · rcases lt_or_ge (m + q / 2) pr with h2 | h2
    · have hR : mfcR a d c pr q p₂ = m + q / 2 := by
        simp only [mfcR, ← hm, min_eq_right h2.le]; exact max_eq_right (by linarith)
      rw [hR, hlo _ h2]
      rcases lt_or_ge x pr with h | h
      · rw [hlo x h]; nlinarith [sq_nonneg (x - (m + q / 2))]
      · rw [hhi x h]; nlinarith [sq_nonneg (x - (m + q / 2))]
    · have hR : mfcR a d c pr q p₂ = pr := by
        simp only [mfcR, ← hm, min_eq_left h2]; exact max_eq_right h1.le
      rw [hR, hhi pr le_rfl]
      rcases lt_or_ge x pr with h | h
      · rw [hlo x h]
        have : 0 ≤ (pr - x) * (2 * (m + q / 2) - pr - x) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      · rw [hhi x h]
        have : 0 ≤ (x - pr) * (x + pr - 2 * m) := mul_nonneg (by linarith) (by linarith)
        nlinarith

/-- **Figure 8.12** (Tirole, p. 331), linear instance. The reaction `R̊₁` coincides with `R₁`
where `R₁(p₂) ≥ p̊₁`, with the reaction `R₁ + q̊₁/2` for demand `D₁ + q̊₁` where that is below
`p̊₁`, and equals `p̊₁` in between (e.g. at `p̊₂ − ε` just below the `p̊₂` with `R₁(p̊₂) = p̊₁`);
it is continuous in `p₂` (a kinked curve with a vertical segment at `p̊₁`). -/
theorem figure_8_12 {a d c pr q : ℝ} (hq : 0 ≤ q) :
    (∀ p₂, pr ≤ appR a d c p₂ → mfcR a d c pr q p₂ = appR a d c p₂) ∧
      (∀ p₂, appR a d c p₂ + q / 2 < pr → mfcR a d c pr q p₂ = appR a d c p₂ + q / 2) ∧
      (∀ p₂, appR a d c p₂ < pr → pr ≤ appR a d c p₂ + q / 2 → mfcR a d c pr q p₂ = pr) ∧
      Continuous (mfcR a d c pr q) := by
  refine ⟨fun p₂ h => ?_, fun p₂ h => ?_, fun p₂ h h' => ?_, ?_⟩
  · simp only [mfcR]; exact max_eq_left (le_trans (min_le_left _ _) h)
  · simp only [mfcR, min_eq_right h.le]; exact max_eq_right (by linarith)
  · simp only [mfcR, min_eq_left h']; exact max_eq_right h.le
  · have hR : Continuous (appR a d c) := by unfold appR; fun_prop
    exact hR.max (continuous_const.min (hR.add continuous_const))

/-- **Footnote 54** (Tirole, p. 331), linear instance. `Π¹(p̊₁, p₂) = max_{p₁ ≤ p̊₁}[Π¹(p₁, p₂)
− (p̊₁ − p₁)q̊₁]` holds exactly when the reaction for demand `D₁ + q̊₁` is at least `p̊₁`; the
"very low price" `p̊₂'` of the footnote is the boundary `R₁(p̊₂') + q̊₁/2 = p̊₁`, below which firm 1
cuts its price below `p̊₁`. -/
theorem footnote_8_54 {a d c pr q p₂ : ℝ} :
    (∀ x ≤ pr, appProfit a d c x p₂ - (pr - x) * q ≤ appProfit a d c pr p₂) ↔
      pr ≤ appR a d c p₂ + q / 2 := by
  set m := appR a d c p₂ with hm
  have hf : ∀ y, appProfit a d c y p₂ = (y - c) * (2 * m - c - y) := by
    intro y; simp only [appProfit, hm, appR]; ring
  constructor
  · intro h
    by_contra hcon
    have h1 := h (m + q / 2) (by linarith)
    rw [hf, hf] at h1
    nlinarith [sq_nonneg (pr - (m + q / 2))]
  · intro h x hx
    rw [hf, hf]
    have : 0 ≤ (pr - x) * (2 * (m + q / 2) - pr - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- First-period demand at `(p*+ε, p*)` and the period payoffs used in the deviation argument:
`Π¹(p* + ε, p*) = (q* + ε)(q* − ε)`, `Π²(p*, p* + ε) = q*(q* + dε)`,
`Π²(R(p* + ε), p* + ε) = (q* + dε/2)²`, with `q* = p* − c`. -/
theorem app_period_payoffs {a d c : ℝ} (hd : d < 2) (ε : ℝ) :
    a - (appNash a d c + ε) + d * appNash a d c = appNash a d c - c - ε ∧
      appProfit a d c (appNash a d c + ε) (appNash a d c) =
        (appNash a d c - c + ε) * (appNash a d c - c - ε) ∧
      appProfit a d c (appNash a d c) (appNash a d c + ε) =
        (appNash a d c - c) * (appNash a d c - c + d * ε) ∧
      appProfit a d c (appR a d c (appNash a d c + ε)) (appNash a d c + ε) =
        (appNash a d c - c + d * ε / 2) ^ 2 := by
  have hq := app_nash_q (a := a) (c := c) hd
  have hR := app_R_nash (a := a) (c := c) hd
  have e : appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 := by
    have := hR; simp only [appR] at this ⊢; linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · simp only [appProfit]
    rw [show a - (appNash a d c + ε) + d * appNash a d c = appNash a d c - c - ε by linarith]
    ring
  · simp only [appProfit]
    rw [show a - appNash a d c + d * (appNash a d c + ε) = appNash a d c - c + d * ε by linarith]
  · rw [e]; simp only [appProfit]
    rw [show a - (appNash a d c + d * ε / 2) + d * (appNash a d c + ε) =
      appNash a d c - c + d * ε / 2 by linarith]
    ring

/-- **Claim** (Tirole, §8.4, Example 4, p. 332), with footnote 55. In the linear duopoly
(`0 < d < 2`, `p* > c`), let firm 1 protect at `p̊₁ = p* + ε` with `0 < ε ≤ (p* − c)/3`, so
`q̊₁ = D₁(p̊₁, p*) = q* − ε ≥ 0`. Then `(p₁, p₂) = (p̊₁, R₂(p̊₁))` is a second-period Nash
equilibrium of the game with profits `Π̊¹`, `Π²` (global best responses): firm 1 becomes a
Stackelberg leader and pays no rebate on the equilibrium path. -/
theorem claim_8_4_h {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hε : 0 < ε)
    (hε3 : ε ≤ (appNash a d c - c) / 3) :
    ShortRunPriceCompetition.IsNashPair
      (mfcProfit (appProfit a d c) (appNash a d c + ε)
        (a - (appNash a d c + ε) + d * appNash a d c))
      (appProfit a d c) (appNash a d c + ε) (appR a d c (appNash a d c + ε)) := by
  have hR := app_R_nash (a := a) (c := c) hd
  have hRR : appR a d c (appR a d c (appNash a d c + ε)) = appNash a d c + d ^ 2 * ε / 4 := by
    have := hR; simp only [appR] at this ⊢; linear_combination (1 + d / 2) * this
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith
  have hq0 : a - (appNash a d c + ε) + d * appNash a d c = appNash a d c - c - ε :=
    (app_period_payoffs (a := a) (c := c) hd ε).1
  have hqnn : 0 ≤ a - (appNash a d c + ε) + d * appNash a d c := by rw [hq0]; linarith
  refine ⟨fun b => ?_, fun b => app_br a d c _ b⟩
  have hmfc : mfcR a d c (appNash a d c + ε) (a - (appNash a d c + ε) + d * appNash a d c)
      (appR a d c (appNash a d c + ε)) = appNash a d c + ε := by
    refine (figure_8_12 hqnn).2.2.1 _ ?_ ?_
    · rw [hRR]; nlinarith [mul_pos hε hd2]
    · rw [hRR, hq0]; nlinarith [mul_nonneg hε.le (sq_nonneg d)]
  have := claim_8_4_g_reaction (a := a) (d := d) (c := c) (pr := appNash a d c + ε)
    (p₂ := appR a d c (appNash a d c + ε)) hqnn b
  rwa [hmfc] at this

open Filter Topology in
/-- **Footnote 55** (Tirole, p. 332). The horizontal gap between firm 1's reaction curves for
demands `D₁` and `D₁ + q̊₁` is `q̊₁/2 = D₁(p̊₁, p*)/2`, which tends to `(p* − c)/2 > 0` as
`p̊₁ → p*`: the curves stay apart. -/
theorem footnote_8_55 {a d c : ℝ} (hd : d < 2) (hq : c < appNash a d c) :
    (∀ pr p₂, appR a d c p₂ + (a - pr + d * appNash a d c) / 2 - appR a d c p₂ =
      (a - pr + d * appNash a d c) / 2) ∧
      Tendsto (fun pr => (a - pr + d * appNash a d c) / 2) (𝓝 (appNash a d c))
        (𝓝 ((appNash a d c - c) / 2)) ∧ 0 < (appNash a d c - c) / 2 := by
  refine ⟨fun _ _ => by ring, ?_, by linarith⟩
  have h : Continuous (fun pr : ℝ => (a - pr + d * appNash a d c) / 2) := by fun_prop
  have := h.tendsto (appNash a d c)
  rwa [show (a - appNash a d c + d * appNash a d c) / 2 = (appNash a d c - c) / 2 by
    rw [app_nash_q hd]] at this

/-- **Claim** (Tirole, §8.4, Example 4, pp. 331–332). With price protection the previous Nash
equilibrium is no longer an equilibrium: in the linear duopoly (`0 < d < 2`, `p* > c`), firm 1's
unilateral deviation to `p̊₁ = p* + ε` with protection (`0 < ε ≤ q*/3`, `ε < q*d²/4`,
`q* = p* − c`), firm 2 keeping `p*` in period 1 and both playing the second-period equilibrium
`(p̊₁, R₂(p̊₁))` of `claim_8_4_h`, strictly raises firm 1's two-period profit above `2q*²`; the
first-order second-period gain `q*d²ε/2` outweighs the second-order losses. Firm 2 gains more
than firm 1 (as in the Stackelberg price game). -/
theorem claim_8_4_f_deviation {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hq : c < appNash a d c)
    (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 4) :
    2 * appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c + ε) (appNash a d c) +
          appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) ∧
      appProfit a d c (appNash a d c + ε) (appNash a d c) +
          appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) -
          2 * appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c) (appNash a d c + ε) +
          appProfit a d c (appR a d c (appNash a d c + ε)) (appNash a d c + ε) -
          2 * appProfit a d c (appNash a d c) (appNash a d c) := by
  obtain ⟨-, h1, h2, h3⟩ := app_period_payoffs (a := a) (c := c) hd ε
  rw [h1, h3, h2, app_leader_eq hd, (app_nash_isNash (a := a) (c := c) hd).2]
  set q := appNash a d c - c
  have hq0 : 0 < q := by linarith
  have hd2 : d ^ 2 < 4 := by nlinarith
  constructor
  · nlinarith [mul_pos hε hε, mul_pos hε (mul_pos hq0 (pow_pos hd0 2))]
  · nlinarith [mul_pos hε hε, mul_pos hε (mul_pos hq0 hd0), mul_pos (mul_pos hε hq0) hd0]

/-! ## Exercises 8.8 and 8.9 (p. 333; Answers p. 355) -/

/-- The foreign firm's profit under a quota `q̄` in the price game (Tirole, Exercise 8.8): it
sells `min(D_F(p_F, p_D), q̄)`. Consumers it cannot serve are assumed not to switch, so the
domestic firm's demand is `D_D(p_D, p_F)` (`appProfit`). -/
noncomputable def quotaProfit (a d c qbar p₁ p₂ : ℝ) : ℝ := (p₁ - c) * min (a - p₁ + d * p₂) qbar

/-- **Exercise 8.8** (Tirole, p. 333; Answer p. 355): "A foreign firm that competes in prices with
a domestic firm in the domestic market suffers from facing a quota" is **false**. In the linear
duopoly (`0 < d`, `d² < 2`, `p* > c`, `q* = p* − c`), a quota `q̄ = q* − ε` just below the
foreign firm's Nash output (`0 < ε < q*d²/2`) has the Nash equilibrium
`p_F = p* + ε/(1 − d²/2)`, `p_D = R(p_F)` (global best responses; the foreign firm prices so that
its demand equals the quota), in which the foreign firm's profit `(p_F − c)q̄` strictly exceeds
its no-quota profit `q*²`: the quota commits it to a high price (puppy dog). -/
theorem exercise_8_8 {a d c ε : ℝ} (hd0 : 0 < d) (hd2 : d ^ 2 < 2) (hq : c < appNash a d c)
    (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 2) :
    appNash a d c - c - ε < appNash a d c - c ∧
      ShortRunPriceCompetition.IsNashPair (quotaProfit a d c (appNash a d c - c - ε))
        (appProfit a d c) (appNash a d c + ε / (1 - d ^ 2 / 2))
        (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) ∧
      quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) =
        (appNash a d c + ε / (1 - d ^ 2 / 2) - c) * (appNash a d c - c - ε) ∧
      appProfit a d c (appNash a d c) (appNash a d c) <
        quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) := by
  have hd : d < 2 := by nlinarith
  have hβ : 0 < 1 - d ^ 2 / 2 := by linarith
  set β := 1 - d ^ 2 / 2 with hβdef
  set p := appNash a d c with hp
  set q := p - c with hqd
  have hq0 : 0 < q := by linarith
  set t := ε / β with ht
  have htβ : t * β = ε := by rw [ht]; field_simp
  have ht0 : 0 < t := by positivity
  have hR := app_R_nash (a := a) (c := c) hd
  have hQ := app_nash_q (a := a) (c := c) hd
  set qbar := q - ε with hqbar
  have hqbar0 : 0 ≤ qbar := by nlinarith
  -- the foreign firm's demand at `p + t` equals the quota
  have hdem : a - (p + t) + d * appR a d c (p + t) = qbar := by
    have e : appR a d c (p + t) = p + d * t / 2 := by
      have := hR; simp only [appR] at this ⊢; linarith
    rw [e, hqbar, ← htβ, hβdef]
    linear_combination hQ
  have hval : quotaProfit a d c qbar (p + t) (appR a d c (p + t)) = (p + t - c) * qbar := by
    simp only [quotaProfit, hdem, min_self]
  have hnash : appProfit a d c p p = q ^ 2 := (app_nash_isNash (a := a) (c := c) hd).2
  refine ⟨by linarith, ⟨fun x => ?_, fun y => app_br a d c _ y⟩, hval, ?_⟩
  · rw [hval]
    rcases le_or_gt x (p + t) with h | h
    · have hmin : min (a - x + d * appR a d c (p + t)) qbar = qbar := min_eq_right (by linarith)
      simp only [quotaProfit, hmin]
      exact mul_le_mul_of_nonneg_right (by linarith) hqbar0
    · have hmin : min (a - x + d * appR a d c (p + t)) qbar ≤ a - x + d * appR a d c (p + t) :=
        min_le_left _ _
      simp only [quotaProfit]
      have hxc : 0 ≤ x - c := by linarith
      have h1 := mul_le_mul_of_nonneg_left hmin hxc
      have hA : a - x + d * appR a d c (p + t) = qbar - (x - (p + t)) := by linarith
      rw [hA] at h1
      have h2 : 0 ≤ (x - (p + t)) * (x + (p + t) - c - (p + t) - qbar) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
  · rw [hval, hnash]
    have key : β * ((p + t - c) * qbar - q ^ 2) = ε * (q * d ^ 2 / 2 - ε) := by
      rw [hqbar]
      linear_combination (-β * (q - ε)) * hqd + (q - ε) * htβ + (-ε * q) * hβdef
    have : 0 < ε * (q * d ^ 2 / 2 - ε) := mul_pos hε (by linarith)
    rw [← key] at this
    exact sub_pos.1 (pos_of_mul_pos_right this hβ.le)

/-- **Exercise 8.9** (Tirole, p. 333; Answer p. 355), the linear instance. In the linear duopoly
(`0 < d < 2`, so the equilibrium is unique and stable and profits are concave, `p* > c`), a
government floor `p̲₁ = p* + ε` on firm 1's price with `0 < ε < q*d²/2` (`q* = p* − c`) gives
the Nash equilibrium `(p* + ε, R₂(p* + ε))` of the game in which firm 1 is restricted to
`p₁ ≥ p̲₁` (global best responses; the floor binds since `R₁(R₂(p* + ε)) = p* + d²ε/4 < p* + ε`,
stability), and firm 1's profit is strictly higher than at the unregulated equilibrium: for
every small `ε > 0` its profit rises although its choice set has shrunk (puppy dog). -/
theorem exercise_8_9 {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hq : c < appNash a d c)
    (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 2) :
    ShortRunPriceCompetition.IsNashPair
      (fun (x : {x : ℝ // appNash a d c + ε ≤ x}) y => appProfit a d c x.1 y)
      (fun y (x : {x : ℝ // appNash a d c + ε ≤ x}) => appProfit a d c y x.1)
      ⟨appNash a d c + ε, le_rfl⟩ (appR a d c (appNash a d c + ε)) ∧
      appR a d c (appR a d c (appNash a d c + ε)) < appNash a d c + ε ∧
      appProfit a d c (appNash a d c) (appNash a d c) <
        appProfit a d c (appNash a d c + ε) (appR a d c (appNash a d c + ε)) := by
  have hR := app_R_nash (a := a) (c := c) hd
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith
  set p := appNash a d c with hp
  have hRR : appR a d c (appR a d c (p + ε)) = p + d ^ 2 * ε / 4 := by
    have := hR; simp only [appR] at this ⊢; linear_combination (1 + d / 2) * this
  have hbind : appR a d c (appR a d c (p + ε)) < p + ε := by rw [hRR]; nlinarith [mul_pos hε hd2]
  refine ⟨⟨fun x => ?_, fun y => app_br a d c _ y⟩, hbind, ?_⟩
  · set m := appR a d c (appR a d c (p + ε)) with hm
    have hf : ∀ y, appProfit a d c y (appR a d c (p + ε)) = (y - c) * (2 * m - c - y) := by
      intro y; simp only [appProfit, hm, appR]; ring
    change appProfit a d c x.1 _ ≤ appProfit a d c (p + ε) _
    rw [hf, hf]
    have := x.2
    have : 0 ≤ (x.1 - (p + ε)) * (x.1 + (p + ε) - 2 * m) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [app_leader_eq hd, (app_nash_isNash (a := a) (c := c) hd).2]
    set q := p - c
    have hq0 : 0 < q := by linarith
    nlinarith [mul_pos hε (show 0 < q * d ^ 2 / 2 - ε by linarith),
      mul_nonneg (mul_nonneg hε.le hε.le) (sq_nonneg d)]

/-- **Exercise 8.9** (Tirole, p. 355), the general statement behind "`Π¹(p₁* + ε, p₂*)` equals
`Π¹(p₁*, p₂*)` to the second order". Under the hypotheses of `app_leader_gain` (instance:
`app_leader_gain_instance`), for every small `ε > 0` firm 1 strictly prefers
`(p₁* + ε, R₂(p₁* + ε))` to the Nash point; if moreover the floor `p₁* + ε` binds (firm 1's best
price above the floor is the floor) and `R₂` is firm 2's best-reply function, this pair is the
Nash equilibrium of the game with the floor. -/
theorem exercise_8_9_general {P₁ P₂ : ℝ → ℝ → ℝ} {R₂ : ℝ → ℝ} {p₁ p₂ g₁ g₂ r : ℝ}
    (hP : HasFDerivAt (fun z : ℝ × ℝ => P₁ z.1 z.2)
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p₁, p₂))
    (hmax : ∀ x, P₁ x p₂ ≤ P₁ p₁ p₂) (hR : R₂ p₁ = p₂) (hr : HasDerivAt R₂ r p₁)
    (hpos : 0 < g₂ * r) (hbr₂ : ∀ p y, P₂ y p ≤ P₂ (R₂ p) p) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P₁ p₁ p₂ < P₁ (p₁ + ε) (R₂ (p₁ + ε)) ∧
      ((∀ x, p₁ + ε ≤ x → P₁ x (R₂ (p₁ + ε)) ≤ P₁ (p₁ + ε) (R₂ (p₁ + ε))) →
        ShortRunPriceCompetition.IsNashPair
          (fun (x : {x : ℝ // p₁ + ε ≤ x}) y => P₁ x.1 y) (fun y (x : {x : ℝ // p₁ + ε ≤ x}) =>
            P₂ y x.1) ⟨p₁ + ε, le_rfl⟩ (R₂ (p₁ + ε))) := by
  obtain ⟨-, -, ε₀, hε₀, hε⟩ := app_leader_gain hP hmax hR hr hpos
  exact ⟨ε₀, hε₀, fun ε h1 h2 => ⟨hε ε h1 h2, fun hfl =>
    ⟨fun x => hfl x.1 x.2, fun y => hbr₂ _ y⟩⟩⟩

/-- **Figure 8.23** (Tirole, p. 355), linear instance (`0 < d < 2`, `ε > 0`): under the floor
`p* + ε`, firm 2's price `p₂** = R₂(p* + ε) = p* + dε/2` rises above `p₂* = p*`, and firm 1's
unconstrained reaction to it, `p* + d²ε/4`, lies strictly between `p₁*` and the floor. -/
theorem figure_8_23 {a d c ε : ℝ} (hd0 : 0 < d) (hd : d < 2) (hε : 0 < ε) :
    appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 ∧
      appNash a d c < appR a d c (appNash a d c + ε) ∧
      appR a d c (appR a d c (appNash a d c + ε)) = appNash a d c + d ^ 2 * ε / 4 ∧
      appNash a d c < appR a d c (appR a d c (appNash a d c + ε)) ∧
      appR a d c (appR a d c (appNash a d c + ε)) < appNash a d c + ε := by
  have hR := app_R_nash (a := a) (c := c) hd
  have e1 : appR a d c (appNash a d c + ε) = appNash a d c + d * ε / 2 := by
    have := hR; simp only [appR] at this ⊢; linarith
  have e2 : appR a d c (appR a d c (appNash a d c + ε)) = appNash a d c + d ^ 2 * ε / 4 := by
    have := hR; simp only [appR] at this ⊢; linear_combination (1 + d / 2) * this
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith
  refine ⟨e1, by rw [e1]; nlinarith [mul_pos hd0 hε], e2,
    by rw [e2]; nlinarith [mul_pos (pow_pos hd0 2) hε],
    by rw [e2]; nlinarith [mul_pos hε hd2]⟩

/-! ## Example 1: voluntary limitation of capacity; footnote 47 (p. 328) -/

/-- The incumbent's profit in the Gelman–Salop game (Tirole, footnote 47, p. 328), linear demand
`D(p) = 1 − p`, zero cost: the entrant has chosen capacity `K₂` and price `p₂`; the incumbent
(no capacity constraint) undercuts (`p₁ < p₂`, serving the whole market) or serves the efficient
residual demand `max(D(p₁) − K₂, 0)` (ties go to the entrant). -/
noncomputable def gsInc (K p₂ p₁ : ℝ) : ℝ :=
  if p₁ < p₂ then p₁ * (1 - p₁) else p₁ * max (1 - p₁ - K) 0

/-- The entrant's profit: nothing if undercut, otherwise `p₂ min(K₂, D(p₂))`. -/
noncomputable def gsEnt (K p₂ p₁ : ℝ) : ℝ := if p₁ < p₂ then 0 else p₂ * min K (1 - p₂)

theorem gs_residual_le (K x : ℝ) : x * max (1 - x - K) 0 ≤ (1 - K) ^ 2 / 4 := by
  rcases le_total 0 (1 - x - K) with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (x - (1 - K) / 2)]
  · rw [max_eq_right h, mul_zero]; positivity

/-- **Footnote 47** (Tirole, p. 328), Gelman and Salop's judo economics, linear demand, zero
cost, `0 ≤ K₂ ≤ 1`.
(i) Firm 2 never prices above the monopoly price `pᵐ = 1/2`: for `p₂ > 1/2`, `pᵐ` is a best
response of the incumbent and every best response undercuts `p₂`, leaving firm 2 nothing.
(ii) For `0 < p₂ ≤ 1/2` the incumbent has a best response that does not undercut iff the
no-undercutting constraint `max_{p₁}(p₁ − c)[D(p₁) − K₂] = (1 − K₂)²/4 ≥ (p₂ − c)D(p₂)` holds.
(iii) A small entrant earns a positive profit (`K₂ = 1/2`, `p₂ = 1/20`: profit `1/40`), while a
competitive capacity `K₂ = 1` leaves no price `p₂ ∈ (0, 1/2]` immune to undercutting. -/
theorem footnote_8_47 {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    (∀ p₂, 1 / 2 < p₂ → (∀ x, gsInc K p₂ x ≤ gsInc K p₂ (1 / 2)) ∧
      ∀ p₁, (∀ x, gsInc K p₂ x ≤ gsInc K p₂ p₁) → p₁ < p₂ ∧ gsEnt K p₂ p₁ = 0) ∧
    (∀ p₂, 0 < p₂ → p₂ ≤ 1 / 2 →
      ((∃ p₁, p₂ ≤ p₁ ∧ ∀ x, gsInc K p₂ x ≤ gsInc K p₂ p₁) ↔ p₂ * (1 - p₂) ≤ (1 - K) ^ 2 / 4)) ∧
    ((∀ x, gsInc (1 / 2) (1 / 20) x ≤ gsInc (1 / 2) (1 / 20) (1 / 4)) ∧
      gsEnt (1 / 2) (1 / 20) (1 / 4) = 1 / 40) ∧
    ∀ p₂, 0 < p₂ → p₂ ≤ 1 / 2 → ¬ ∃ p₁, p₂ ≤ p₁ ∧ ∀ x, gsInc 1 p₂ x ≤ gsInc 1 p₂ p₁ := by
  -- the incumbent's profit never exceeds the monopoly profit `1/4`
  have hmono : ∀ K' p₂ x, 0 ≤ K' → gsInc K' p₂ x ≤ 1 / 4 := by
    intro K' p₂ x hK'
    simp only [gsInc]
    split_ifs
    · nlinarith [sq_nonneg (x - 1 / 2)]
    · rcases le_total 0 (1 - x - K') with h | h
      · rw [max_eq_left h]
        rcases le_total 0 x with hx | hx
        · nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg hx hK']
        · nlinarith [mul_nonneg (neg_nonneg.2 hx) h]
      · rw [max_eq_right h]; norm_num
  -- the constraint characterisation, for general capacity `K' ∈ [0, 1]`
  have hchar : ∀ K', 0 ≤ K' → K' ≤ 1 → ∀ p₂, 0 < p₂ → p₂ ≤ 1 / 2 →
      ((∃ p₁, p₂ ≤ p₁ ∧ ∀ x, gsInc K' p₂ x ≤ gsInc K' p₂ p₁) ↔
        p₂ * (1 - p₂) ≤ (1 - K') ^ 2 / 4) := by
    intro K' hK0' hK1' p₂ hp0 hp1
    constructor
    · rintro ⟨p₁, hp₁, hbest⟩
      have hB : gsInc K' p₂ p₁ ≤ (1 - K') ^ 2 / 4 := by
        simp only [gsInc, not_lt.2 hp₁, ↓reduceIte]; exact gs_residual_le _ _
      by_contra hcon
      push Not at hcon
      set g := p₂ * (1 - p₂) - (1 - K') ^ 2 / 4 with hg
      have hg0 : 0 < g := by linarith
      set δ := min p₂ g / 2 with hδ
      have hδ0 : 0 < δ := by have := lt_min hp0 hg0; positivity
      have hδ1 : δ ≤ p₂ / 2 := by have := min_le_left p₂ g; linarith
      have hδ2 : δ ≤ g / 2 := by have := min_le_right p₂ g; linarith
      have h1 := hbest (p₂ - δ)
      have he : gsInc K' p₂ (p₂ - δ) = (p₂ - δ) * (1 - (p₂ - δ)) := by
        simp only [gsInc, show p₂ - δ < p₂ by linarith, ↓reduceIte]
      rw [he] at h1
      nlinarith [mul_nonneg hδ0.le (show 0 ≤ 2 * p₂ by linarith),
        mul_le_mul_of_nonneg_left hδ1 hδ0.le]
    · intro h
      have hge : p₂ ≤ (1 - K') / 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine ⟨(1 - K') / 2, hge, fun x => ?_⟩
      have hval : gsInc K' p₂ ((1 - K') / 2) = (1 - K') ^ 2 / 4 := by
        simp only [gsInc, not_lt.2 hge, ↓reduceIte]
        rw [max_eq_left (by linarith)]; ring
      rw [hval]
      simp only [gsInc]
      split_ifs with hx
      · nlinarith
      · exact gs_residual_le _ _
  refine ⟨fun p₂ hp₂ => ?_, hchar K hK0 hK1, ⟨fun x => ?_, ?_⟩, fun p₂ hp0 hp1 h => ?_⟩
  · have hval : gsInc K p₂ (1 / 2) = 1 / 4 := by
      simp only [gsInc, show (1 : ℝ) / 2 < p₂ from hp₂, ↓reduceIte]; norm_num
    refine ⟨fun x => hval ▸ hmono K p₂ x hK0, fun p₁ hbest => ?_⟩
    have hlt : p₁ < p₂ := by
      by_contra hcon
      push Not at hcon
      have h1 := hbest (1 / 2)
      rw [hval] at h1
      simp only [gsInc, not_lt.2 hcon, ↓reduceIte] at h1
      rcases le_total 0 (1 - p₁ - K) with h | h
      · rw [max_eq_left h] at h1; nlinarith [sq_nonneg (p₁ - 1 / 2)]
      · rw [max_eq_right h] at h1; norm_num at h1
    exact ⟨hlt, by simp only [gsEnt, hlt, ↓reduceIte]⟩
  · have hc := (hchar (1 / 2) (by norm_num) (by norm_num) (1 / 20) (by norm_num) (by norm_num)).2
      (by norm_num)
    obtain ⟨p₁, -, hbest⟩ := hc
    have hval : gsInc (1 / 2) (1 / 20) (1 / 4) = 1 / 16 := by
      simp only [gsInc]; norm_num
    rw [hval]
    have := hbest x
    have hle : gsInc (1 / 2) (1 / 20) p₁ ≤ 1 / 16 := by
      simp only [gsInc]
      split_ifs with hp
      · nlinarith
      · have := gs_residual_le (1 / 2) p₁; norm_num at this ⊢; linarith
    linarith
  · simp only [gsEnt]; norm_num
  · have := (hchar 1 (by norm_num) le_rfl p₂ hp0 hp1).1 h
    nlinarith

/-! ## Example 2: the principle of differentiation (p. 329) -/

/-- **Claim** (Tirole, §8.4, Example 2, p. 329), via Ch 7's location game (quadratic transport
costs, firm 1 at `a`, firm 2 at `1 − b`, `a, b ≥ 0`, `a + b < 1`, `a ≤ 1/2`). Holding prices
(in particular the rival's price) fixed at the stage-2 equilibrium, moving toward the centre
raises firm 1's profit (direct effect `(p₁ᶜ − c)∂D₁/∂a > 0`), yet its equilibrium profit falls
(`dΠ¹/da < 0`, the strategic effect dominates), and the unique location equilibrium is maximal
differentiation `a = b = 0`: firms locate farther from the centre than they would if the rival's
price were fixed (puppy dog). -/
theorem claim_8_4_b {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    HasDerivAt (fun x => (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        TIO.ProductDifferentiation.xq t x b (TIO.ProductDifferentiation.locPrice₁ t c a b)
          (TIO.ProductDifferentiation.locPrice₂ t c a b))
      ((TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b)))) a ∧
      0 < (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b))) ∧
      HasDerivAt (fun x => TIO.ProductDifferentiation.locProfit₁ t c x b)
        (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      -(t * (3 + a - b) * (1 + 3 * a + b)) / 18 < 0 ∧
      (TIO.ProductDifferentiation.IsLocationEqm t c a b ↔ a = 0 ∧ b = 0) := by
  obtain ⟨hm, -, -, -, hP, hneg⟩ := TIO.ProductDifferentiation.claim_7_1_h_deriv (c := c) ht ha hb
    hab
  obtain ⟨hD, hDe⟩ := TIO.ProductDifferentiation.eq_7_10 (c := c) ht hab
  have hpos := (TIO.ProductDifferentiation.claim_7_1_i hab).1 ha2
  refine ⟨?_, mul_pos hm hpos, hP, hneg, TIO.ProductDifferentiation.claim_7_1_h ht ha hb hab⟩
  have := (hD (TIO.ProductDifferentiation.locPrice₁ t c a b)
    (TIO.ProductDifferentiation.locPrice₂ t c a b)).const_mul
    (TIO.ProductDifferentiation.locPrice₁ t c a b - c)
  rwa [hDe] at this

/-- **Footnote 48** (Tirole, p. 329), in Ch 7's location game (`a, b ≥ 0`, `a + b < 1`,
`a ≤ 1/2`), with `K₁ = a`. The direct effect on the rival, `∂Π²/∂a = −(p₂ᶜ − c)∂D₁/∂a` at fixed
prices, is negative; the strategic effect `(∂Π²/∂p₁)(∂p₁ᶜ/∂a)` is also negative
(`∂Π²/∂p₁ = (p₂ᶜ − c)/2t(1 − a − b) > 0`, `∂p₁ᶜ/∂a = −2t(1 + a)/3 < 0`), so "toughness" and the
strategic effect can be identified. -/
theorem footnote_8_48 {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hab : a + b < 1) :
    HasDerivAt (fun x => (TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        (1 - TIO.ProductDifferentiation.xq t x b (TIO.ProductDifferentiation.locPrice₁ t c a b)
          (TIO.ProductDifferentiation.locPrice₂ t c a b)))
      (-((TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b))))) a ∧
      -((TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b)))) < 0 ∧
      HasDerivAt (fun p => (TIO.ProductDifferentiation.locPrice₂ t c a b - c) *
        (1 - TIO.ProductDifferentiation.xq t a b p (TIO.ProductDifferentiation.locPrice₂ t c a b)))
        ((TIO.ProductDifferentiation.locPrice₂ t c a b - c) * (1 / (2 * t * (1 - a - b))))
        (TIO.ProductDifferentiation.locPrice₁ t c a b) ∧
      HasDerivAt (fun x => TIO.ProductDifferentiation.locPrice₁ t c x b) (-2 * t * (1 + a) / 3) a ∧
      (TIO.ProductDifferentiation.locPrice₂ t c a b - c) * (1 / (2 * t * (1 - a - b))) *
        (-2 * t * (1 + a) / 3) < 0 := by
  have hL : 0 < 1 - a - b := by linarith
  have hm2 : 0 < TIO.ProductDifferentiation.locPrice₂ t c a b - c := by
    unfold TIO.ProductDifferentiation.locPrice₂
    have : 0 < 1 + (b - a) / 3 := by linarith
    have := mul_pos (mul_pos ht hL) this
    linarith
  obtain ⟨hD, hDe⟩ := TIO.ProductDifferentiation.eq_7_10 (c := c) ht hab
  have hpos := (TIO.ProductDifferentiation.claim_7_1_i hab).1 ha2
  refine ⟨?_, by nlinarith [mul_pos hm2 hpos], ?_,
    TIO.ProductDifferentiation.loc_hasDerivAt_price₁ t c a b, ?_⟩
  · have := ((hD (TIO.ProductDifferentiation.locPrice₁ t c a b)
      (TIO.ProductDifferentiation.locPrice₂ t c a b)).const_sub 1).const_mul
      (TIO.ProductDifferentiation.locPrice₂ t c a b - c)
    rw [hDe] at this
    convert this using 1; ring
  · have := ((TIO.ProductDifferentiation.loc_hasDerivAt_xq_p₁ (t := t) (a := a) (b := b)
      (p₁ := TIO.ProductDifferentiation.locPrice₁ t c a b)
      (p₂ := TIO.ProductDifferentiation.locPrice₂ t c a b)).const_sub 1).const_mul
      (TIO.ProductDifferentiation.locPrice₂ t c a b - c)
    convert this using 1; ring
  · have h1 : 0 < 1 / (2 * t * (1 - a - b)) := by positivity
    have h2 : -2 * t * (1 + a) / 3 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos hm2 h1) h2

/-! ## Example 3: learning by doing (pp. 329–330) -/

/-- **Claim** (Tirole, §8.4, Example 3, p. 329), quantity competition. Specific learning:
firm 1's second-period marginal cost is `c − λx` after first-period output `x` (`λ > 0`), so
the second period is §8.3's Spence–Dixit quantity game with `K = λx`. A higher first-period
output lowers the rival's second-period output (`dq₂*/dx = −λ/3 < 0`) and raises firm 1's;
firm 1's accommodation strategic effect `(∂Π¹/∂q₂)(dq₂*/dx) = λq₁*/3` is positive; so the top
dog strategy is optimal under accommodation and deterrence. -/
theorem lbd_quantity {a c lam x : ℝ} (hlam : 0 < lam) (h₁ : 0 < tsdq₁ a c (lam * x)) :
    HasDerivAt (fun y => tsdq₂ a c (lam * y)) (-lam / 3) x ∧ -lam / 3 < 0 ∧
      HasDerivAt (fun y => tsdq₁ a c (lam * y)) (2 * lam / 3) x ∧
      0 < -tsdq₁ a c (lam * x) * (-lam / 3) ∧
      taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog := by
  have hd2 : HasDerivAt (fun y => tsdq₂ a c (lam * y)) (-lam / 3) x := by
    have := (((hasDerivAt_id x).const_mul lam).const_sub (a - c)).div_const 3
    convert this using 1
    · funext y; simp [tsdq₂]
    · simp
  have hd1 : HasDerivAt (fun y => tsdq₁ a c (lam * y)) (2 * lam / 3) x := by
    have := ((((hasDerivAt_id x).const_mul lam).const_mul 2).const_add (a - c)).div_const 3
    convert this using 1
    · funext y; simp [tsdq₁]
    · simp
  exact ⟨hd2, by linarith, hd1, by nlinarith, by decide, by decide⟩

/-- **Claim** (Tirole, §8.4, Example 3, pp. 329–330), price competition with firm 1 alone at
date 1. First-period price `p⁰` gives output `A − p⁰` and second-period cost reduction
`K = λ(A − p⁰)` in §8.3's Spence–Dixit price game (`0 < d < 2`). A higher first-period price
strictly raises the rival's second-period price (`dp₂*/dp⁰ = λd/(4 − d²) > 0`): for
accommodation the puppy dog (high first-period price) is called for, for deterrence the top
dog (`exercise_8_7_instance`: lower cost lowers the entrant's profit). -/
theorem lbd_price {a d c A lam : ℝ} (hd0 : 0 < d) (hd : d < 2) (hlam : 0 < lam) :
    StrictMono (fun p0 => tsdp₂ a d c (lam * (A - p0))) ∧
      StrictMono (fun p0 => tsdp₁ a d c (lam * (A - p0))) ∧
      taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog := by
  have h4 : 0 < 4 - d ^ 2 := by nlinarith
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, by decide, by decide⟩
  · simp only [tsdp₂]
    rw [div_lt_div_iff_of_pos_right h4]
    nlinarith [mul_pos (mul_pos hd0 hlam) (sub_pos.2 hxy)]
  · simp only [tsdp₁]
    rw [div_lt_div_iff_of_pos_right h4]
    nlinarith [mul_pos hlam (sub_pos.2 hxy)]

/-! ## Example 5: multimarket oligopoly (pp. 332–333) -/

/-- Firm 1's profit in the multimarket example (Tirole, §8.4, Example 5, p. 333), a concrete
model: market 1 has inverse demand `1 − q₁ − q₂` (Cournot with firm 2), market 2 (firm 1's
monopoly) has inverse demand `K − x` (`K` the demand parameter), and firm 1's cost `(q₁ + x)²/2`
depends on its total output (decreasing returns to scale). -/
noncomputable def mmProfit₁ (K q₁ x q₂ : ℝ) : ℝ :=
  q₁ * (1 - q₁ - q₂) + x * (K - x) - (q₁ + x) ^ 2 / 2

/-- Firm 2's profit in market 1 (zero cost), own output first. -/
def mmProfit₂ (q₂ q₁ : ℝ) : ℝ := q₂ * (1 - q₁ - q₂)

/-- Equilibrium market-1 output of firm 1, `(3 − 2K)/13`. -/
noncomputable def mmq₁ (K : ℝ) : ℝ := (3 - 2 * K) / 13

/-- Equilibrium market-2 output of firm 1, `(5K − 1)/13`. -/
noncomputable def mmx (K : ℝ) : ℝ := (5 * K - 1) / 13

/-- Equilibrium output of firm 2, `(5 + K)/13`. -/
noncomputable def mmq₂ (K : ℝ) : ℝ := (5 + K) / 13

/-- **Claim** (Tirole, §8.4, Example 5, p. 333; Bulow, Geanakoplos and Klemperer 1985b), the
concrete instance. For every `K`, `((q₁*, x*), q₂*)` is a Nash equilibrium (global best
responses, firm 1 choosing both outputs); outputs are nonnegative for `1/5 ≤ K ≤ 3/2`. A higher
market-2 demand `K` raises firm 1's total output (its marginal cost), lowers its market-1 output
and raises firm 2's (a strategic disadvantage), and firm 1's equilibrium profit
`(24 − 32K + 67K²)/338` strictly *decreases* in `K` on `[1/5, 16/67]`: higher profitability in
market 2 reduces firm 1's total profit. -/
theorem claim_8_4_i :
    (∀ K, ShortRunPriceCompetition.IsNashPair (fun (s : ℝ × ℝ) q₂ => mmProfit₁ K s.1 s.2 q₂)
      (fun q₂ (s : ℝ × ℝ) => mmProfit₂ q₂ s.1) (mmq₁ K, mmx K) (mmq₂ K)) ∧
    (∀ K, 1 / 5 ≤ K → K ≤ 3 / 2 → 0 ≤ mmq₁ K ∧ 0 ≤ mmx K ∧ 0 < mmq₂ K) ∧
    StrictMono (fun K => mmq₁ K + mmx K) ∧ StrictAnti mmq₁ ∧ StrictMono mmq₂ ∧
    (∀ K, mmProfit₁ K (mmq₁ K) (mmx K) (mmq₂ K) = (24 - 32 * K + 67 * K ^ 2) / 338) ∧
    StrictAntiOn (fun K => mmProfit₁ K (mmq₁ K) (mmx K) (mmq₂ K)) (Set.Icc (1 / 5) (16 / 67)) := by
  have hval : ∀ K, mmProfit₁ K (mmq₁ K) (mmx K) (mmq₂ K) = (24 - 32 * K + 67 * K ^ 2) / 338 := by
    intro K; simp only [mmProfit₁, mmq₁, mmx, mmq₂]; ring
  refine ⟨fun K => ⟨fun s => ?_, fun y => ?_⟩, fun K h1 h2 => ?_, fun x y h => ?_,
    fun x y h => ?_, fun x y h => ?_, hval, fun x hx y hy h => ?_⟩
  · simp only [mmProfit₁, mmq₁, mmx, mmq₂]
    nlinarith [sq_nonneg (s.1 - (3 - 2 * K) / 13), sq_nonneg (s.2 - (5 * K - 1) / 13),
      sq_nonneg (s.1 - (3 - 2 * K) / 13 + (s.2 - (5 * K - 1) / 13))]
  · simp only [mmProfit₂, mmq₁, mmq₂]
    nlinarith [sq_nonneg (y - (5 + K) / 13)]
  · simp only [mmq₁, mmx, mmq₂]
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp only [mmq₁, mmx]; linarith
  · simp only [mmq₁]; linarith
  · simp only [mmq₂]; linarith
  · simp only [hval]
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have : 0 < (y - x) * (32 - 67 * (x + y)) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- **Claim** (Tirole, §8.4, Example 5, p. 333), the unambiguous case ("either with quantity
competition and economies of scale or with price competition and decreasing returns"): when
the direct effect `∂Π¹/∂K ≥ 0` and the strategic effect `(∂Π¹/∂x₂)(dx₂*/dK) > 0`, the envelope
decomposition (`claim_8_3_f`) gives `dΠ¹/dK > 0`. Instance: §8.3's quantity game with `g = 0`
(`claim_8_4_i_general_instance`). -/
theorem claim_8_4_i_general {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K hK h₁ h₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₁ hK h₁ h₂ K (x₁ K) (x₂ K))
    (hd₁ : HasDerivAt x₁ d₁ K) (hd₂ : HasDerivAt x₂ d₂ K) (hdir : 0 ≤ hK) (hstr : 0 < h₂ * d₂) :
    HasDerivAt (taxIncumbent P₁ x₁ x₂) (hK + h₂ * d₂) K ∧ 0 < hK + h₂ * d₂ :=
  ⟨(claim_8_3_f hN hF hd₁ hd₂).2, by linarith⟩

/-- The hypotheses of `claim_8_4_i_general` hold in §8.3's quantity game with `g = 0` where both
firms are active. -/
theorem claim_8_4_i_general_instance {a c f K : ℝ} (h₁ : 0 < tsdq₁ a c K) :
    HasDerivAt (taxIncumbent (tsdQ₁ a c 0) (tsdq₁ a c) (tsdq₂ a c))
      (tsdq₁ a c K - 0 * K + -tsdq₁ a c K * (-1 / 3)) K ∧
      0 < tsdq₁ a c K - 0 * K + -tsdq₁ a c K * (-1 / 3) :=
  claim_8_4_i_general (tsd_quantity_nash a c 0 f).1.1 (tsd_quantity_partials₁ a c 0 K _ _)
    (tsdq₁_hasDerivAt a c K) (tsdq₂_hasDerivAt a c K) (by linarith) (by nlinarith)

/-! ## Example 6: quotas and tariffs (p. 333) -/

/-- **Claim** (Tirole, §8.4, Example 6, p. 333). An export subsidy `s` to the domestic firm
competing in quantities in the foreign market (§8.3's quantity game with `K = s`, `g = 0`:
marginal cost net of subsidy `c − s`, inverse demand `a − Q`) makes it a top dog to its
advantage: for `a > c` and `0 ≤ s < s'`, the foreign firm's output falls, the domestic firm's
rises, and the domestic firm's equilibrium profit (subsidy included) `q₁*(s)²` strictly rises. -/
theorem claim_8_4_j {a c s s' : ℝ} (hac : c < a) (hs : 0 ≤ s) (hss : s < s') :
    tsdq₂ a c s' < tsdq₂ a c s ∧ tsdq₁ a c s < tsdq₁ a c s' ∧
      (∀ k, tsdQ₁ a c 0 k (tsdq₁ a c k) (tsdq₂ a c k) = tsdq₁ a c k ^ 2) ∧
      tsdQ₁ a c 0 s (tsdq₁ a c s) (tsdq₂ a c s) < tsdQ₁ a c 0 s' (tsdq₁ a c s') (tsdq₂ a c s') ∧
      taxTable true true false = taxTopDog := by
  have hv : ∀ k, tsdQ₁ a c 0 k (tsdq₁ a c k) (tsdq₂ a c k) = tsdq₁ a c k ^ 2 := by
    intro k; simp only [tsdQ₁, tsdq₁, tsdq₂]; ring
  refine ⟨by simp only [tsdq₂]; linarith, by simp only [tsdq₁]; linarith, hv, ?_, by decide⟩
  rw [hv, hv]
  have h0 : 0 < tsdq₁ a c s := by simp only [tsdq₁]; linarith
  have h1 : tsdq₁ a c s < tsdq₁ a c s' := by simp only [tsdq₁]; linarith
  nlinarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Tying and compatibility

Tirole, §8.4, Example 8 (tying, Whinston 1987, pp. 333–335) and Example 9 (systems and product
compatibility, Matutes and Regibeau 1986, pp. 335–336).

* Tying: firm 1's bundle and separate-sale profits (`tieBundle`, `tieSeparate`); no gain from
  tying for given `p₂` (`claim_8_4_k`, with the printed inequality needing `v ≥ c`:
  `claim_8_4_k_counterexample`); the fictitious price and the cost-reduction analogy, and the
  westward shift of firm 1's reaction curve (`claim_8_4_l`, `claim_8_4_l_monotone`,
  `claim_8_4_l_instance`); the bundle-then-price game in §8.3's linear price game: bundling hurts
  both firms under accommodation and no bundling is subgame perfect (`claim_8_4_m`,
  `claim_8_4_m_instance`), while bundling deters entry for a range of entry costs
  (`claim_8_4_m_deter`).
* Compatibility on the unit square: generalised prices (`mrSysPrice`, `figure_8_13`),
  separability and the demand regions (`figure_8_14`), compatibility lowers every consumer's best
  generalised price at given prices, strictly in the north-west and south-east (`claim_8_4_n`),
  and a cut in `p₁ˣ` raises firm 2's revenue from `X₁Y₂` buyers under compatibility but never
  under incompatibility (`claim_8_4_n_spillover`). The unit-demand instance: the incompatible
  game (aggregate demand `mrF`, the Lebesgue measure of firm 1's region, `mrF_volume`,
  `mr_incompat_demand_volume`) has the equilibrium `2c + t` with profit `t/2`, the compatible
  game is two of Ch 7's Hotelling lines with equilibrium component prices `c + t` and profit
  `t` (`claim_8_4_n_unitDemand`): firms have a common interest in compatibility; footnote 66's
  welfare comparisons (`footnote_8_66`).

Departures (see the corrections file): `claim_8_4_k`'s displayed inequality needs `v ≥ c`;
Example 9's incompatible demand `mrF` is derived from product Lebesgue measure on the unit
square (`mrF_volume`, `mr_incompat_demand_volume`); the compatible demand is Ch 7's
measure-theoretic Hotelling demand per component, with the reduction of the square to its
marginals stated (`mr_component_cost`), not derived from product measure.
-/

namespace TIO.EntryAccommodationExit

/-! ## Example 8: tying (pp. 333–335) -/

/-- Firm 1's profit from the bundle sold at `P` (Tirole, §8.4, Example 8, p. 334): consumers
value good `A` at `v` (unit mass), so the fictitious price of good `B` is `P − v` and firm 1
sells `D₁(P − v, p₂) ≤ 1` bundles at unit cost `c + c₁`. -/
def tieBundle (D₁ : ℝ → ℝ → ℝ) (c c₁ v P p₂ : ℝ) : ℝ := (P - c₁ - c) * D₁ (P - v) p₂

/-- Firm 1's profit from separate sales at prices `p_A`, `p_B`: all consumers buy `A` iff
`p_A ≤ v`, and `D₁(p_B, p₂)` buy `B`. -/
noncomputable def tieSeparate (D₁ : ℝ → ℝ → ℝ) (c c₁ v pA pB p₂ : ℝ) : ℝ :=
  (if pA ≤ v then pA - c else 0) + (pB - c₁) * D₁ pB p₂

/-- **Claim** (Tirole, §8.4, Example 8, p. 334). For given `p₂`, firm 1 does not gain from tying.
(i) The printed inequality: for `v ≥ c` and `D₁ ≤ 1`, selling separately at `v` and `P − v`
yields `(v − c) + [(P − v) − c₁]D₁ ≥ (P − c − c₁)D₁`, with difference `(v − c)(1 − D₁)`;
strictly when `v > c` and `D₁ < 1`. (ii) Without `v ≥ c`: for every bundle price some separate
prices do at least as well (if `v < c`, firm 1 does not sell `A`); `0 ≤ D₁ ≤ 1` throughout. -/
theorem claim_8_4_k {D₁ : ℝ → ℝ → ℝ} {c c₁ v P p₂ : ℝ} (hD0 : 0 ≤ D₁ (P - v) p₂)
    (hD : D₁ (P - v) p₂ ≤ 1) :
    (c ≤ v → tieSeparate D₁ c c₁ v v (P - v) p₂ - tieBundle D₁ c c₁ v P p₂ =
        (v - c) * (1 - D₁ (P - v) p₂) ∧
      tieBundle D₁ c c₁ v P p₂ ≤ tieSeparate D₁ c c₁ v v (P - v) p₂) ∧
    (c < v → D₁ (P - v) p₂ < 1 →
      tieBundle D₁ c c₁ v P p₂ < tieSeparate D₁ c c₁ v v (P - v) p₂) ∧
    ∃ pA pB, tieBundle D₁ c c₁ v P p₂ ≤ tieSeparate D₁ c c₁ v pA pB p₂ := by
  have hd : tieSeparate D₁ c c₁ v v (P - v) p₂ - tieBundle D₁ c c₁ v P p₂ =
      (v - c) * (1 - D₁ (P - v) p₂) := by
    simp only [tieSeparate, tieBundle, le_rfl, ↓reduceIte]; ring
  refine ⟨fun hv => ⟨hd, by nlinarith⟩, fun hv hD' => by nlinarith, ?_⟩
  rcases le_or_gt c v with hv | hv
  · exact ⟨v, P - v, by nlinarith⟩
  · refine ⟨v + 1, P - v, ?_⟩
    simp only [tieSeparate, tieBundle, show ¬ v + 1 ≤ v by linarith, ↓reduceIte, zero_add]
    nlinarith

/-- **Claim 8.4(k), correction** (Tirole, p. 334). The displayed inequality fails without
`v ≥ c`: with `c = 1`, `v = 0`, `c₁ = 0`, `D₁ ≡ 1/2`, `P = 1`, selling separately at `v` and
`P − v` earns `−1/2` while the bundle earns `0`. -/
theorem claim_8_4_k_counterexample (p₂ : ℝ) :
    tieSeparate (fun _ _ => 1 / 2) 1 0 0 0 1 p₂ < tieBundle (fun _ _ => 1 / 2) 1 0 0 1 p₂ := by
  simp only [tieSeparate, tieBundle, le_rfl, ↓reduceIte]; norm_num

/-- **Claim** (Tirole, §8.4, Example 8, p. 334). Under bundling, with fictitious price
`p̃₁ = P₁ − v`, firm 1's profit is `{p̃₁ − [c₁ − (v − c)]}D₁(p̃₁, p₂)`: bundling acts as a
reduction of firm 1's marginal cost in market `B` by `v − c`; equivalently it is a fixed
investment `v − c` (the revenue forgone in market `A`) in a technology with marginal cost
`c₁ − (v − c)`, which cannot pay absent strategic effects when `D₁ < 1`. -/
theorem claim_8_4_l {D₁ : ℝ → ℝ → ℝ} {c c₁ v P p₂ : ℝ} :
    tieBundle D₁ c c₁ v P p₂ = ((P - v) - (c₁ - (v - c))) * D₁ (P - v) p₂ ∧
      tieBundle D₁ c c₁ v P p₂ =
        ((v - c) + ((P - v) - (c₁ - (v - c))) * D₁ (P - v) p₂) - (v - c) ∧
      (v - c) * D₁ (P - v) p₂ - (v - c) = -((v - c) * (1 - D₁ (P - v) p₂)) := by
  refine ⟨?_, ?_, by ring⟩ <;> (simp only [tieBundle]; ring)

/-- **Claim** (Tirole, §8.4, Example 8, p. 334; Ch 1: the monopoly price increases with
marginal cost), monotone comparative statics. If demand `D` is strictly decreasing, `p`
maximises `(x − m)D(x)` and `p'` maximises `(x − m')D(x)` with `m' < m`, then `p' ≤ p`: the
lower (fictitious) marginal cost under bundling never raises firm 1's reaction. -/
theorem claim_8_4_l_monotone {D : ℝ → ℝ} (hD : StrictAnti D) {m m' p p' : ℝ} (hm : m' < m)
    (hp : ∀ x, (x - m) * D x ≤ (p - m) * D p) (hp' : ∀ x, (x - m') * D x ≤ (p' - m') * D p') :
    p' ≤ p := by
  by_contra h
  push Not at h
  have h1 := hp p'
  have h2 := hp' p
  have h3 := hD h
  nlinarith

/-- **Claim** (Tirole, §8.4, Example 8, p. 334), the linear instance `D₁ = α − p₁ + d p₂`:
without bundling firm 1's reaction is `p₁ = (α + d p₂ + c₁)/2`; under bundling the optimal bundle
price is `P₁* = p̃₁ + v` with `p̃₁ = (α + d p₂ + c₁ − (v − c))/2` (global optima). For every `p₂`,
`p̃₁ < p₁` iff `v > c`: bundling shifts firm 1's reaction curve westward in market `B`. -/
theorem claim_8_4_l_instance {α d c c₁ v p₂ : ℝ} :
    (∀ x, (x - c₁) * (α - x + d * p₂) ≤
      ((α + d * p₂ + c₁) / 2 - c₁) * (α - (α + d * p₂ + c₁) / 2 + d * p₂)) ∧
    (∀ P, tieBundle (fun x y => α - x + d * y) c c₁ v P p₂ ≤
      tieBundle (fun x y => α - x + d * y) c c₁ v ((α + d * p₂ + c₁ - (v - c)) / 2 + v) p₂) ∧
    ((α + d * p₂ + c₁ - (v - c)) / 2 < (α + d * p₂ + c₁) / 2 ↔ c < v) := by
  refine ⟨fun x => ?_, fun P => ?_, by constructor <;> intro h <;> linarith⟩
  · have := tax_linear_br (A := α + d * p₂) (c₀ := c₁) (p := (α + d * p₂ + c₁) / 2) (by ring) x
    convert this using 1 <;> ring
  have := tax_linear_br (A := α + d * p₂) (c₀ := c₁ - (v - c))
    (p := (α + d * p₂ + c₁ - (v - c)) / 2) (by ring) (P - v)
  simp only [tieBundle]
  convert this using 1 <;> ring_nf

/-- Firm 1's equilibrium profit in the market-`B` price game with marginal cost `c₁ − K`
(§8.3's `tsdP₁` with `g = 0`) is the square of its equilibrium demand. -/
theorem tie_eqm_val {α d c₁ : ℝ} (hd : d ^ 2 < 4) (K : ℝ) :
    tsdP₁ α d c₁ 0 K (tsdp₁ α d c₁ K) (tsdp₂ α d c₁ K) = (tsdp₁ α d c₁ K - c₁ + K) ^ 2 ∧
      tsdP₂ α d c₁ 0 K (tsdp₁ α d c₁ K) (tsdp₂ α d c₁ K) = (tsdp₂ α d c₁ K - c₁) ^ 2 := by
  obtain ⟨h1, h2⟩ := tsdp_foc (a := α) (c := c₁) hd K
  constructor
  · simp only [tsdP₁]
    rw [show α - tsdp₁ α d c₁ K + d * tsdp₂ α d c₁ K = tsdp₁ α d c₁ K - c₁ + K by linarith]
    ring
  · simp only [tsdP₂]
    rw [show α - tsdp₂ α d c₁ K + d * tsdp₁ α d c₁ K = tsdp₂ α d c₁ K - c₁ by linarith]
    ring

/-- Firm 1's payoff in the bundle-then-price game (Tirole, §8.4, Example 8, pp. 334–335): with
bundling (`true`) its profit is `tsdP₁` at marginal cost `c₁ − K`, `K = v − c` (fictitious price
`p̃₁`); without bundling it earns `K = v − c` in market `A` plus `tsdP₁` at marginal cost `c₁`.
Firm 2 (cost `c₁`) has no first-stage move (`Unit`). -/
noncomputable def tieU₁ (α d c₁ K : ℝ) (h : Bool × Unit) (p₁ p₂ : ℝ) : ℝ :=
  if h.1 then tsdP₁ α d c₁ 0 K p₁ p₂ else K + tsdP₁ α d c₁ 0 0 p₁ p₂

/-- Firm 2's payoff in the bundle-then-price game (own price first). -/
def tieU₂ (α d c₁ K : ℝ) (h : Bool × Unit) (p₂ p₁ : ℝ) : ℝ :=
  tsdP₂ α d c₁ 0 (if h.1 then K else 0) p₁ p₂

/-- The second-stage price strategies: the Bertrand prices given the bundling decision. -/
noncomputable def tieS₁ (α d c₁ K : ℝ) (h : Bool × Unit) : ℝ :=
  tsdp₁ α d c₁ (if h.1 then K else 0)

noncomputable def tieS₂ (α d c₁ K : ℝ) (h : Bool × Unit) : ℝ :=
  tsdp₂ α d c₁ (if h.1 then K else 0)

/-- **Claim** (Tirole, §8.4, Example 8, pp. 334–335), the bundle-then-price game under
accommodation, in §8.3's linear price game for market `B` (`0 < d < 2`, `K = v − c > 0`,
equilibrium demands of firm 1 in `[0, 1]` as unit demands require, firm 2 active). Bundling
hurts firm 1 (`q₁(K)² < K + q₁(0)²`) and firm 2 (lower price, `(p₂(K) − c₁)² < (p₂(0) − c₁)²`),
and "no bundling, then Bertrand prices" is a subgame-perfect equilibrium (Ch 5's
`IsTwoStageSPE`): the puppy dog (no bundling) is optimal under accommodation. -/
theorem claim_8_4_m {α d c₁ K : ℝ} (hd0 : 0 < d) (hd : d < 2) (hK : 0 < K)
    (h0 : 0 ≤ tsdp₁ α d c₁ 0 - c₁) (h01 : tsdp₁ α d c₁ 0 - c₁ ≤ 1)
    (hK0 : 0 ≤ tsdp₁ α d c₁ K - c₁ + K) (hK1 : tsdp₁ α d c₁ K - c₁ + K ≤ 1)
    (h2 : c₁ < tsdp₂ α d c₁ K) :
    (tsdp₁ α d c₁ K - c₁ + K) ^ 2 < K + (tsdp₁ α d c₁ 0 - c₁) ^ 2 ∧
      (tsdp₂ α d c₁ K - c₁) ^ 2 < (tsdp₂ α d c₁ 0 - c₁) ^ 2 ∧
      ShortRunPriceCompetition.IsTwoStageSPE (tieU₁ α d c₁ K) (tieU₂ α d c₁ K) false ()
        (tieS₁ α d c₁ K) (tieS₂ α d c₁ K) := by
  have hd2 : d ^ 2 < 4 := by nlinarith
  have h4 : 0 < 4 - d ^ 2 := by linarith
  have h4' : 4 - d ^ 2 ≠ 0 := h4.ne'
  -- firm 1's equilibrium demand rises by `Kθ`, `θ = (2 − d²)/(4 − d²) < 1/2`
  set θ := (2 - d ^ 2) / (4 - d ^ 2) with hθ
  have hdiff : tsdp₁ α d c₁ K - c₁ + K - (tsdp₁ α d c₁ 0 - c₁) = K * θ := by
    simp only [tsdp₁, hθ]; field_simp; ring
  have hθ2 : θ < 1 / 2 := by
    rw [hθ, div_lt_iff₀ h4]; nlinarith [pow_pos hd0 2]
  have hkey : (tsdp₁ α d c₁ K - c₁ + K) ^ 2 < K + (tsdp₁ α d c₁ 0 - c₁) ^ 2 := by
    set qK := tsdp₁ α d c₁ K - c₁ + K
    set q0 := tsdp₁ α d c₁ 0 - c₁
    have hsq : qK ^ 2 - q0 ^ 2 = K * (θ * (qK + q0)) := by
      rw [show qK = q0 + K * θ by linarith]; ring
    have hlt : θ * (qK + q0) < 1 := by
      rcases le_or_gt θ 0 with h | h
      · nlinarith
      · nlinarith
    nlinarith
  have hp2 : tsdp₂ α d c₁ K < tsdp₂ α d c₁ 0 := by
    simp only [tsdp₂]; rw [div_lt_div_iff_of_pos_right h4]; nlinarith
  have hfirm2 : (tsdp₂ α d c₁ K - c₁) ^ 2 < (tsdp₂ α d c₁ 0 - c₁) ^ 2 := by nlinarith
  refine ⟨hkey, hfirm2, ?_, ?_, ?_⟩
  · rintro ⟨b, u⟩
    cases b
    · obtain ⟨n1, n2⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 0
      exact ⟨fun x => by simpa [tieU₁, tieS₁, tieS₂] using n1 x,
        fun y => by simpa [tieU₂, tieS₁, tieS₂] using n2 y⟩
    · obtain ⟨n1, n2⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 K
      exact ⟨fun x => by simpa [tieU₁, tieS₁, tieS₂] using n1 x,
        fun y => by simpa [tieU₂, tieS₁, tieS₂] using n2 y⟩
  · intro y t
    obtain ⟨n1, -⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 0
    obtain ⟨m1, -⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 K
    have v0 := (tie_eqm_val (α := α) (c₁ := c₁) hd2 0).1
    have vK := (tie_eqm_val (α := α) (c₁ := c₁) hd2 K).1
    cases y
    · simpa [tieU₁, tieS₁, tieS₂] using n1 (t (false, ()))
    · have := m1 (t (true, ()))
      simp only [tieU₁, tieS₁, tieS₂, ↓reduceIte, Bool.false_eq_true]
      simp only at this
      rw [v0]; rw [vK] at this
      linarith
  · intro y t
    obtain ⟨-, n2⟩ := tsd_price_nash (g := 0) (f := 0) (a := α) (c := c₁) hd2 0
    simpa [tieU₂, tieS₁, tieS₂] using n2 (t (false, y))

/-- The hypotheses of `claim_8_4_m` hold for `α = 1/2`, `d = 1`, `c₁ = 0`, `K = v − c = 3/4`:
equilibrium demands `q₁(0) = 1/2`, `q₁(K) = 3/4`, firm 2's price `1/4`. -/
theorem claim_8_4_m_instance :
    0 ≤ tsdp₁ (1 / 2) 1 0 0 - 0 ∧ tsdp₁ (1 / 2) 1 0 0 - 0 ≤ 1 ∧
      0 ≤ tsdp₁ (1 / 2) 1 0 (3 / 4) - 0 + 3 / 4 ∧ tsdp₁ (1 / 2) 1 0 (3 / 4) - 0 + 3 / 4 ≤ 1 ∧
      (0 : ℝ) < tsdp₂ (1 / 2) 1 0 (3 / 4) := by
  simp only [tsdp₁, tsdp₂]; norm_num

/-- **Claim** (Tirole, §8.4, Example 8, p. 335), deterrence or exit inducement. Bundling makes
firm 1 tough (firm 2's equilibrium price and profit fall) and prices are strategic complements,
so it is the top dog strategy for deterrence (`taxTable`). In the instance `α = 1/2`, `d = 1`,
`c₁ = 0`, `v − c = 3/4`, entry (or exit) cost `f = 1/8`: bundling deters entry (firm 2's profit
`1/16 − 1/8 < 0`) while no bundling accommodates it (`1/4 − 1/8 > 0`). Whether bundling is then
profitable depends on firm 1's monopoly profit in market `B`, which the text does not model. -/
theorem claim_8_4_m_deter :
    IsEntryDeterred (tsdP₂ (1 / 2) 1 0 (1 / 8)) (tsdp₁ (1 / 2) 1 0) (tsdp₂ (1 / 2) 1 0) (3 / 4) ∧
      IsEntryAccommodated (tsdP₂ (1 / 2) 1 0 (1 / 8)) (tsdp₁ (1 / 2) 1 0) (tsdp₂ (1 / 2) 1 0) 0 ∧
      taxTable true false true = taxTopDog ∧ taxTable true false false = taxPuppyDog := by
  have hd : (1 : ℝ) ^ 2 < 4 := by norm_num
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp only [IsEntryDeterred, tsd_price_entrant hd, tsdp₂]; norm_num
  · simp only [IsEntryAccommodated, tsd_price_entrant hd, tsdp₂]; norm_num

/-! ## Example 9: systems and product compatibility (pp. 335–336) -/

/-- Distance of a consumer at coordinate `x ∈ [0, 1]` from firm 1's component (`false`, at `0`)
or firm 2's (`true`, at `1`). -/
def mrDist (i : Bool) (x : ℝ) : ℝ := if i then 1 - x else x

/-- The generalised price paid by the consumer at `(x, y)` for the system made of firm `i`'s `X`
and firm `j`'s `Y` (Tirole, §8.4, Example 9, p. 335): `pᵢˣ + pⱼʸ + t[dist + dist]`. Under
incompatibility only the systems `(false, false)` (`X₁Y₁`) and `(true, true)` (`X₂Y₂`) exist. -/
def mrSysPrice (t pX₁ pX₂ pY₁ pY₂ x y : ℝ) (i j : Bool) : ℝ :=
  (if i then pX₂ else pX₁) + (if j then pY₂ else pY₁) + t * (mrDist i x + mrDist j y)

/-- **Figure 8.13** (Tirole, p. 335). Firm 1 at the origin, firm 2 at `(1, 1)`: firm 1's system
costs `p̃₁ = p₁ + t(x₁ + y₁)` with `p₁ = p₁ˣ + p₁ʸ`, firm 2's `p̃₂ = p₂ + t[(1 − x₁) + (1 − y₁)]`,
and the mixed system `X₁Y₂` costs `p₁ˣ + p₂ʸ + t[x₁ + (1 − y₁)]`. -/
theorem figure_8_13 (t pX₁ pX₂ pY₁ pY₂ x y : ℝ) :
    mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false = (pX₁ + pY₁) + t * (x + y) ∧
      mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true = (pX₂ + pY₂) + t * ((1 - x) + (1 - y)) ∧
      mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true = pX₁ + pY₂ + t * (x + (1 - y)) := by
  simp [mrSysPrice, mrDist]

/-- **Figure 8.14** (Tirole, p. 336), the demand regions. (a) The generalised price of a system
is separable, the cost of its `X` plus the cost of its `Y`, so under compatibility the consumer
chooses each component independently. (b) Incompatibility, equal system prices: the consumer
strictly prefers `X₁Y₁` iff `x + y < 1` (the diagonal split). (c) Compatibility, each component
priced equally by both firms: the system of the nearer firm in each component,
`(x > 1/2, y > 1/2)`, is cheapest among the four (the four quadrants). -/
theorem figure_8_14 {t : ℝ} (ht : 0 < t) (pX₁ pX₂ pY₁ pY₂ x y P π ρ : ℝ) :
    (∀ i j, mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y i j =
      ((if i then pX₂ else pX₁) + t * mrDist i x) + ((if j then pY₂ else pY₁) + t * mrDist j y)) ∧
    (P + t * (x + y) < P + t * ((1 - x) + (1 - y)) ↔ x + y < 1) ∧
    ∀ i j, mrSysPrice t π π ρ ρ x y (decide (1 / 2 < x)) (decide (1 / 2 < y)) ≤
      mrSysPrice t π π ρ ρ x y i j := by
  refine ⟨fun i j => by simp only [mrSysPrice]; ring, ?_, fun i j => ?_⟩
  · constructor <;> intro h <;> nlinarith
  · have hd : ∀ (k : Bool) (z : ℝ), mrDist (decide (1 / 2 < z)) z ≤ mrDist k z := by
      intro k z
      by_cases hz : 1 / 2 < z
      · rw [decide_eq_true hz]
        cases k <;> simp only [mrDist, ↓reduceIte, Bool.false_eq_true] <;> linarith
      · rw [decide_eq_false hz]
        cases k <;> simp only [mrDist, ↓reduceIte, Bool.false_eq_true] <;> linarith
    have h1 := hd i x
    have h2 := hd j y
    simp only [mrSysPrice, ite_self]
    nlinarith

/-- **Claim** (Tirole, §8.4, Example 9, p. 336), (i) compatibility raises demand. At any prices
(firm `k`'s system price being `pₖˣ + pₖʸ`), the cheapest of the four compatible systems costs
no more than the cheapest incompatible one, so demand `a − bp̃` (`b ≥ 0`) is weakly higher for
every consumer. With each component priced equally by both firms, a consumer in the north-west
(`x < 1/2 < y`) strictly gains: `X₁Y₂` is strictly cheaper than both `X₁Y₁` and `X₂Y₂`, and
her demand strictly rises when `b > 0` (symmetrically in the south-east). -/
theorem claim_8_4_n {t a b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (pX₁ pX₂ pY₁ pY₂ x y π ρ : ℝ) :
    (min (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
        (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true))
        (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true false)
          (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true)) ≤
      min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
        (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true) ∧
      a - b * min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
          (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true) ≤
        a - b * min (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false)
          (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true))
          (min (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true false)
            (mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true))) ∧
    (x < 1 / 2 → 1 / 2 < y →
      mrSysPrice t π π ρ ρ x y false true < min (mrSysPrice t π π ρ ρ x y false false)
        (mrSysPrice t π π ρ ρ x y true true) ∧
      (0 < b → a - b * min (mrSysPrice t π π ρ ρ x y false false)
        (mrSysPrice t π π ρ ρ x y true true) < a - b * mrSysPrice t π π ρ ρ x y false true)) := by
  refine ⟨?_, fun hx hy => ?_⟩
  · set A := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false false
    set B := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true
    set C := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true false
    set D := mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y true true
    have h : min (min A B) (min C D) ≤ min A D :=
      le_min (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨h, by nlinarith [mul_le_mul_of_nonneg_left h hb]⟩
  · have hlt : mrSysPrice t π π ρ ρ x y false true < min (mrSysPrice t π π ρ ρ x y false false)
        (mrSysPrice t π π ρ ρ x y true true) := by
      simp only [mrSysPrice, mrDist, ↓reduceIte, Bool.false_eq_true]
      exact lt_min (by nlinarith) (by nlinarith)
    exact ⟨hlt, fun hb0 => by nlinarith⟩

/-- **Claim** (Tirole, §8.4, Example 9, p. 336), (ii) compatibility softens price competition.
Under compatibility, firm 2's revenue `p₂ʸ(a − bp̃)` from a consumer buying `X₁Y₂` strictly
falls as firm 1 raises `p₁ˣ` (`b > 0`, `p₂ʸ > 0`): part of the benefit of a cut in `p₁ˣ`
accrues to firm 2. Under incompatibility firm 2's revenue from any consumer,
`p₂(a − bp̃₂)` if she strictly prefers `X₂Y₂` and `0` otherwise, is nondecreasing in firm 1's
system price `p₁` (when `p₂(a − bp̃₂) ≥ 0`): firm 1's price cut only takes customers away. -/
theorem claim_8_4_n_spillover {t a b pX₂ pY₁ pY₂ x y p₂ : ℝ} (hb : 0 < b) (hp : 0 < pY₂) :
    StrictAnti (fun pX₁ => pY₂ * (a - b * mrSysPrice t pX₁ pX₂ pY₁ pY₂ x y false true)) ∧
      (0 ≤ p₂ * (a - b * (p₂ + t * ((1 - x) + (1 - y)))) →
        Monotone (fun p₁ => if p₂ + t * ((1 - x) + (1 - y)) < p₁ + t * (x + y)
          then p₂ * (a - b * (p₂ + t * ((1 - x) + (1 - y)))) else 0)) := by
  refine ⟨fun u v huv => ?_, fun h u v huv => ?_⟩
  · simp only [mrSysPrice, mrDist, ↓reduceIte, Bool.false_eq_true]
    nlinarith [mul_pos hp (mul_pos hb (sub_pos.2 huv))]
  · dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 (by linarith)) h2
    · exact h
    · exact le_rfl

/-- The area of `{(x, y) ∈ [0, 1]² : x + y < s}`: `0`, `s²/2`, `1 − (2 − s)²/2`, `1` on the four
ranges of `s`. Under incompatibility with unit demands, firm 1's system sells to this area with
`s = 1 + (p₂ − p₁)/2t` (closed form; see `figure_8_14`). -/
noncomputable def mrF (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then s ^ 2 / 2 else if s ≤ 2 then 1 - (2 - s) ^ 2 / 2 else 1

/-- The two firms' unit-demand incompatible demands add up to one: `F(s) + F(2 − s) = 1`. -/
theorem mrF_symm (s : ℝ) : mrF s + mrF (2 - s) = 1 := by
  unfold mrF
  split_ifs <;> first | ring1 | linarith | nlinarith

open MeasureTheory in
/-- The Lebesgue measure of `{y ∈ [0, 1] : y < a}` is `max(0, min(1, a))`. -/
theorem mr_slice_volume (a : ℝ) :
    volume {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = ENNReal.ofReal (max 0 (min 1 a)) := by
  rcases le_or_gt a 0 with ha | ha
  · have : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt, and_imp]
      intro h0 _; linarith
    rw [this, measure_empty, max_eq_left (by simp [ha]), ENNReal.ofReal_zero]
  rcases le_or_gt a 1 with ha1 | ha1
  · have : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = Set.Ico 0 a := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩; exact ⟨⟨h0, by linarith⟩, h⟩
    rw [this, Real.volume_Ico, min_eq_right ha1, max_eq_right ha.le, sub_zero]
  · have : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ y < a} = Set.Icc 0 1 := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro ⟨h0, h1⟩; exact ⟨⟨h0, h1⟩, by linarith⟩
    rw [this, Real.volume_Icc, min_eq_left ha1.le, max_eq_right zero_le_one, sub_zero]

open MeasureTheory in
/-- `∫₀¹ max(0, min(1, s − x)) dx = F(s)`: the slice lengths integrate to `mrF`. -/
theorem mr_integral_clamp (s : ℝ) :
    ∫ x in (0 : ℝ)..1, max 0 (min 1 (s - x)) = mrF s := by
  have hc : Continuous fun x : ℝ => max 0 (min 1 (s - x)) := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => max 0 (min 1 (s - x))) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hlin : ∀ a b : ℝ, ∫ x in a..b, (s - x) = ((s - a) ^ 2 - (s - b) ^ 2) / 2 := by
    intro a b
    rw [intervalIntegral.integral_comp_sub_left (fun x => x) s, integral_id]
  have hz : ∀ x : ℝ, s - x ≤ 0 → max 0 (min 1 (s - x)) = 0 := fun x h =>
    max_eq_left (le_trans (min_le_right _ _) h)
  have hm : ∀ x : ℝ, 0 ≤ s - x → s - x ≤ 1 → max 0 (min 1 (s - x)) = s - x := fun x h h' => by
    rw [min_eq_right h', max_eq_right h]
  have ho : ∀ x : ℝ, 1 ≤ s - x → max 0 (min 1 (s - x)) = 1 := fun x h => by
    rw [min_eq_left h, max_eq_right zero_le_one]
  unfold mrF
  split_ifs with h0 h1 h2
  · have e : ∫ x in (0 : ℝ)..1, max 0 (min 1 (s - x)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hz x (by linarith [hx.1])
    rw [e]; simp
  · push Not at h0
    have e1 : ∫ x in (0 : ℝ)..s, max 0 (min 1 (s - x)) = ∫ x in (0 : ℝ)..s, (s - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h0.le] at hx
      exact hm x (by linarith [hx.2]) (by linarith [hx.1])
    have e2 : ∫ x in s..1, max 0 (min 1 (s - x)) = ∫ _ in s..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le h1] at hx
      exact hz x (by linarith [hx.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s 1), e1, e2, hlin]
    simp
  · push Not at h0 h1
    have e1 : ∫ x in (0 : ℝ)..(s - 1), max 0 (min 1 (s - x)) =
        ∫ _ in (0 : ℝ)..(s - 1), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact ho x (by linarith [hx.2])
    have e2 : ∫ x in (s - 1)..1, max 0 (min 1 (s - x)) = ∫ x in (s - 1)..1, (s - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hm x (by linarith [hx.2]) (by linarith [hx.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s - 1)) (hi (s - 1) 1), e1, e2,
      hlin]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  · push Not at h0 h1 h2
    have e : ∫ x in (0 : ℝ)..1, max 0 (min 1 (s - x)) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact ho x (by linarith [hx.2])
    rw [e]; simp

open MeasureTheory in
/-- `mrF` is the Lebesgue measure of `{(x, y) ∈ [0, 1]² : x + y < s}` (Tirole, §8.4,
Example 9, p. 336, Figure 8.14(b)): the closed-form area is derived from product Lebesgue
measure on the unit square. -/
theorem mrF_volume (s : ℝ) :
    volume {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ p.1 + p.2 < s} =
      ENNReal.ofReal (mrF s) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      p.1 + p.2 < s} :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ
      Set.Icc (0 : ℝ) 1 ∧ p.1 + p.2 < s}) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (max 0 (min 1 (s - x)))) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, ← mr_slice_volume]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, hx, true_and]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, by linarith⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by linarith⟩
    · rw [Set.indicator_of_notMem hx]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h => absurd h.1 hx
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    mr_integral_clamp]
  · exact (by fun_prop : Continuous fun x : ℝ => max 0 (min 1 (s - x))).integrableOn_Icc
  · exact Filter.Eventually.of_forall fun x => le_max_left _ _

open MeasureTheory in
/-- **Claim** (Tirole, §8.4, Example 9, p. 336, Figure 8.14(b)), the incompatible demand from the
uniform distribution of consumers. With unit demands and `t > 0`, the Lebesgue measure of the
set of consumers in the unit square who strictly prefer firm 1's system `X₁Y₁` to firm 2's
`X₂Y₂` is `F(1 + (p₂ − p₁)/2t)`, `pₖ = pₖˣ + pₖʸ`: firm 1's demand in `mrIncProfit`. -/
theorem mr_incompat_demand_volume {t : ℝ} (ht : 0 < t) (pX₁ pX₂ pY₁ pY₂ : ℝ) :
    volume {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      mrSysPrice t pX₁ pX₂ pY₁ pY₂ p.1 p.2 false false <
        mrSysPrice t pX₁ pX₂ pY₁ pY₂ p.1 p.2 true true} =
      ENNReal.ofReal (mrF (1 + ((pX₂ + pY₂) - (pX₁ + pY₁)) / (2 * t))) := by
  rw [← mrF_volume]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, mrSysPrice, mrDist, Bool.false_eq_true, ↓reduceIte]
  refine and_congr_right fun _ => ?_
  have h2t : 0 < 2 * t := by positivity
  constructor
  · intro h
    have h1 : (p.1 + p.2 - 1) * (2 * t) < pX₂ + pY₂ - (pX₁ + pY₁) := by linarith
    linarith [(lt_div_iff₀ h2t).2 h1]
  · intro h
    have h1 : p.1 + p.2 - 1 < (pX₂ + pY₂ - (pX₁ + pY₁)) / (2 * t) := by linarith
    linarith [(lt_div_iff₀ h2t).1 h1]

/-- Firm `i`'s profit in the incompatible game with unit demands, system unit cost `C`, own
system price `p`, rival's `q`: `(p − C)F(1 + (q − p)/2t)`. -/
noncomputable def mrIncProfit (t C p q : ℝ) : ℝ := (p - C) * mrF (1 + (q - p) / (2 * t))

/-- The unit-demand incompatible game: `(C + t, C + t)` is a Nash equilibrium (global best
responses) with profit `t/2` per firm. -/
theorem mr_incompat_nash {t C : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (mrIncProfit t C) (mrIncProfit t C) (C + t) (C + t) ∧
      mrIncProfit t C (C + t) (C + t) = t / 2 := by
  have hval : mrIncProfit t C (C + t) (C + t) = t / 2 := by
    have h1 : 1 + (C + t - (C + t)) / (2 * t) = 1 := by ring
    simp only [mrIncProfit, h1]
    norm_num [mrF]
    ring
  have hb : ∀ p, mrIncProfit t C p (C + t) ≤ t / 2 := by
    intro p
    set s := 1 + (C + t - p) / (2 * t) with hs
    have hp : p - C = t * (3 - 2 * s) := by rw [hs]; field_simp; ring
    simp only [mrIncProfit, ← hs, hp, mrF]
    split_ifs with h1 h2 h3
    · linarith
    · nlinarith [mul_nonneg ht.le (mul_nonneg (sq_nonneg (s - 1)) (show 0 ≤ 2 * s + 1 by linarith))]
    · nlinarith [mul_nonneg ht.le (mul_nonneg (sq_nonneg (1 - s)) (show 0 ≤ 7 - 2 * s by linarith))]
    · nlinarith
  exact ⟨⟨fun p => hval ▸ hb p, fun p => hval ▸ hb p⟩, hval⟩

/-- Firm 1's profit in the compatible game with unit demands: two of Ch 7's Hotelling lines
(linear transport cost, stores at the ends), one per component; strategies are pairs
`(pˣ, pʸ)`. -/
noncomputable def mrCompProfit₁ (t c : ℝ) (s₁ s₂ : ℝ × ℝ) : ℝ :=
  TIO.ProductDifferentiation.linProfit₁ t c s₁.1 s₂.1 +
    TIO.ProductDifferentiation.linProfit₁ t c s₁.2 s₂.2

/-- Firm 2's profit in the compatible game (own prices first). -/
noncomputable def mrCompProfit₂ (t c : ℝ) (s₂ s₁ : ℝ × ℝ) : ℝ :=
  TIO.ProductDifferentiation.linProfit₂ t c s₂.1 s₁.1 +
    TIO.ProductDifferentiation.linProfit₂ t c s₂.2 s₁.2

/-- For a consumer in the unit square, Ch 7's linear generalised costs of the two stores at
the ends of the line are this example's component costs `p + t·dist`: the `X` decision depends
only on `x` (and `X` prices), so the compatible demand for each component is Ch 7's
covered-market demand on the marginal `x ∈ [0, 1]`. -/
theorem mr_component_cost {t p x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    TIO.ProductDifferentiation.linCost t p 0 x = p + t * mrDist false x ∧
      TIO.ProductDifferentiation.linCost t p 1 x = p + t * mrDist true x := by
  simp only [TIO.ProductDifferentiation.linCost, mrDist, Bool.false_eq_true, ↓reduceIte,
    sub_zero, abs_of_nonneg hx0, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
  exact ⟨trivial, by ring⟩

/-- **Claim** (Tirole, §8.4, Example 9, p. 336; Matutes and Regibeau 1986), unit-demand
case (`b = 0`, so only the competition effect (ii) operates), equal unit cost `c` per
component. Incompatible: the system price `2c + t` is an equilibrium with profit `t/2` per
firm. Compatible: component prices `c + t` form an equilibrium (Ch 7's `eq_7_1` on each line)
with profit `t` per firm. Firms have a common interest in compatibility (`t/2 < t`), and
consumers pay `2c + 2t > 2c + t` for a system. -/
theorem claim_8_4_n_unitDemand {t c : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (mrIncProfit t (2 * c)) (mrIncProfit t (2 * c))
        (2 * c + t) (2 * c + t) ∧ mrIncProfit t (2 * c) (2 * c + t) (2 * c + t) = t / 2 ∧
      ShortRunPriceCompetition.IsNashPair (mrCompProfit₁ t c) (mrCompProfit₂ t c)
        (c + t, c + t) (c + t, c + t) ∧
      mrCompProfit₁ t c (c + t, c + t) (c + t, c + t) = t ∧
      mrCompProfit₂ t c (c + t, c + t) (c + t, c + t) = t ∧
      t / 2 < t ∧ 2 * c + t < (c + t) + (c + t) := by
  obtain ⟨hN, hv⟩ := mr_incompat_nash (C := 2 * c) ht
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := TIO.ProductDifferentiation.eq_7_1 (c := c) ht
  obtain ⟨-, -, v1, v2⟩ := TIO.ProductDifferentiation.eq_7_2 (c := c) ht
  refine ⟨hN, hv, ⟨fun s => ?_, fun s => ?_⟩, ?_, ?_, by linarith, by linarith⟩
  · simp only [mrCompProfit₁]; linarith [n1 s.1, n1 s.2]
  · simp only [mrCompProfit₂]; linarith [n2 s.1, n2 s.2]
  · simp only [mrCompProfit₁, v1]; ring
  · simp only [mrCompProfit₂, v2]; ring

/-- **Footnote 66** (Tirole, p. 336), welfare comparisons in the unit-demand equilibria of
`claim_8_4_n_unitDemand`. A consumer at `(x, y) ∈ [0, 1]²` buying `X₁Y₁` in both regimes pays
more under compatibility (`2c + 2t + t(x + y)` against `2c + t + t(x + y)`); every consumer's
best generalised price is weakly higher under compatibility; yet her transport cost is weakly
lower (`min(x, 1 − x) + min(y, 1 − y) ≤ min(x + y, 2 − x − y)`), strictly so in the north-west
(`x < 1/2 < y`), where she buys a better-suited system at a higher price. -/
theorem footnote_8_66 {t c x y : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    (2 * c + t) + t * (x + y) < mrSysPrice t (c + t) (c + t) (c + t) (c + t) x y false false ∧
      min ((2 * c + t) + t * (x + y)) ((2 * c + t) + t * ((1 - x) + (1 - y))) ≤
        (c + t) + (c + t) + t * (min x (1 - x) + min y (1 - y)) ∧
      min x (1 - x) + min y (1 - y) ≤ min (x + y) ((1 - x) + (1 - y)) ∧
      (x < 1 / 2 → 1 / 2 < y →
        min x (1 - x) + min y (1 - y) < min (x + y) ((1 - x) + (1 - y))) := by
  refine ⟨?_, ?_, ?_, fun hx hy => ?_⟩
  · simp only [mrSysPrice, mrDist, Bool.false_eq_true, ↓reduceIte]; nlinarith
  · have h1 : min ((2 * c + t) + t * (x + y)) ((2 * c + t) + t * ((1 - x) + (1 - y))) ≤
        (2 * c + t) + t * 1 := by
      rcases le_total (x + y) 1 with h | h
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    have h2 : 0 ≤ min x (1 - x) := le_min hx0 (by linarith)
    have h3 : 0 ≤ min y (1 - y) := le_min hy0 (by linarith)
    nlinarith
  · exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
      (add_le_add (min_le_right _ _) (min_le_right _ _))
  · rw [min_eq_left (by linarith : x ≤ 1 - x), min_eq_right (by linarith : 1 - y ≤ y)]
    exact lt_min (by linarith) (by linarith)

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prices versus quantities

Tirole, §8.5 (Epilogue: prices versus quantities), pp. 336–337.

* Quantities: the cross-partial `Πⁱᵢⱼ = P' + qᵢP''` (`claim_8_5_a`) and strategic substitutes for
  linear or concave inverse demand (`claim_8_5_a_sign`, with Ch 5's `StrategicSubstitutes`).
* Footnote 70: for `P = Q^{−α}`, `Πⁱᵢⱼ ∝ α − qⱼ/qᵢ` (`footnote_8_70`); a big and a small firm see
  complements and substitutes respectively (`claim_8_5_b`).
* Prices: the cross-partial `∂Dᵢ/∂pⱼ + (pᵢ − Cᵢ')∂²Dᵢ/∂pᵢ∂pⱼ − Cᵢ''(∂Dᵢ/∂pᵢ)(∂Dᵢ/∂pⱼ)`
  (`claim_8_5_c`); linear demand gives `d` (`claim_8_5_d`); the sufficient condition near a price
  equilibrium (`claim_8_5_e`, `claim_8_5_e_nhds`).

Departures (see the corrections file): claim 8.5(e) also needs `Cᵢ'' ≥ 0` (constant marginal cost
suffices); without it the claim fails (`claim_8_5_e_counterexample`: a Nash equilibrium with demand
substitutes, `∂²Dᵢ/∂pᵢ∂pⱼ = 0` and `pᵢ − Cᵢ' > 0` where prices are strategic substitutes).
Footnote 70's statement about the big firm's reaction is proved at the level of the sign of
`Πⁱᵢⱼ`, which by Ch 5's `claim_introII_e` is the sign of the reaction-curve slope.
-/

namespace TIO.EntryAccommodationExit

/-! ## §8.5 Epilogue: prices versus quantities (pp. 336–337) -/

/-- **Claim** (Tirole, §8.5, p. 337), quantities. With `Πⁱ(qᵢ, qⱼ) = qᵢP(qᵢ + qⱼ) − Cᵢ(qᵢ)`:
`Πⁱᵢ = P + qᵢP' − Cᵢ'`, and its derivative in `qⱼ` is the cross-partial
`Πⁱᵢⱼ = P' + qᵢP''`. -/
theorem claim_8_5_a {P P' P'' C C' : ℝ → ℝ} {qi qj : ℝ}
    (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q)
    (hC : ∀ q, HasDerivAt C (C' q) q) :
    HasDerivAt (fun x => x * P (x + qj) - C x) (P (qi + qj) + qi * P' (qi + qj) - C' qi) qi ∧
      HasDerivAt (fun y => P (qi + y) + qi * P' (qi + y) - C' qi)
        (P' (qi + qj) + qi * P'' (qi + qj)) qj := by
  have h1 : HasDerivAt (fun x => P (x + qj)) (P' (qi + qj)) qi := by
    exact ((hP (qi + qj)).comp qi ((hasDerivAt_id' qi).add_const qj)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun y => P (qi + y)) (P' (qi + qj)) qj := by
    exact ((hP (qi + qj)).comp qj ((hasDerivAt_id' qj).const_add qi)).congr_deriv (mul_one _)
  have h3 : HasDerivAt (fun y => P' (qi + y)) (P'' (qi + qj)) qj := by
    exact ((hP' (qi + qj)).comp qj ((hasDerivAt_id' qj).const_add qi)).congr_deriv (mul_one _)
  refine ⟨?_, ?_⟩
  · exact (((hasDerivAt_id' qi).mul h1).sub (hC qi)).congr_deriv (by ring)
  · exact (h2.add (h3.const_mul qi)).sub_const (C' qi)

/-- **Claim** (Tirole, §8.5, p. 337). With `P' < 0` and `P'' ≤ 0` (linear or concave inverse
demand), `Πⁱᵢⱼ = P' + qᵢP'' < 0` at every `qᵢ ≥ 0`: quantities are strategic substitutes. For linear
demand `P = α − βQ`, `β > 0`, the cross-partial is `−β` everywhere (Ch 5's
`StrategicSubstitutes`). -/
theorem claim_8_5_a_sign {P' P'' : ℝ → ℝ} (hP' : ∀ Q, P' Q < 0) (hP'' : ∀ Q, P'' Q ≤ 0) :
    (∀ qi qj, 0 ≤ qi → P' (qi + qj) + qi * P'' (qi + qj) < 0) ∧
      ∀ β : ℝ, 0 < β → ShortRunPriceCompetition.StrategicSubstitutes fun qi _ => -β + qi * 0 := by
  refine ⟨fun qi qj hq => ?_, fun β hβ qi _ => by linarith⟩
  have := mul_nonpos_of_nonneg_of_nonpos hq (hP'' (qi + qj))
  linarith [hP' (qi + qj)]

/-- **Footnote 70** (Tirole, §8.5, p. 337), Bulow, Geanakoplos and Klemperer's example
`P(Q) = Q^{−α}`. At `qᵢ, qⱼ > 0`: `P' = −αQ^{−α−1}`, `P'' = −α(−α − 1)Q^{−α−2}`, and
`Πⁱᵢⱼ = P' + qᵢP'' = αqᵢQ^{−α−2}(α − qⱼ/qᵢ)`, proportional (with a positive factor) to
`α − qⱼ/qᵢ`. -/
theorem footnote_8_70 {α qi qj : ℝ} (hα : 0 < α) (hi : 0 < qi) (hj : 0 < qj) :
    HasDerivAt (fun Q : ℝ => Q ^ (-α)) (-α * (qi + qj) ^ (-α - 1)) (qi + qj) ∧
    HasDerivAt (fun Q : ℝ => -α * Q ^ (-α - 1)) (-α * ((-α - 1) * (qi + qj) ^ (-α - 2)))
      (qi + qj) ∧
    -α * (qi + qj) ^ (-α - 1) + qi * (-α * ((-α - 1) * (qi + qj) ^ (-α - 2))) =
      α * qi * (qi + qj) ^ (-α - 2) * (α - qj / qi) ∧
    0 < α * qi * (qi + qj) ^ (-α - 2) := by
  have hQ : 0 < qi + qj := by linarith
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hQ.ne'), ?_, ?_,
    mul_pos (mul_pos hα hi) (Real.rpow_pos_of_pos hQ _)⟩
  · have h := (Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl hQ.ne')).const_mul (-α)
    have e : -α - 1 - 1 = -α - 2 := by ring
    rw [e] at h
    exact h
  · have e : (qi + qj) ^ (-α - 1) = (qi + qj) ^ (-α - 2) * (qi + qj) := by
      rw [← Real.rpow_add_one hQ.ne']; ring_nf
    rw [e]
    field_simp
    ring

/-- **Claim** (Tirole, §8.5, footnote 70, p. 337). For `P(Q) = Q^{−α}`, `0 < α < 1`, with a big
firm 1 and a small firm 2 (`q₂ < αq₁`), `Π¹₁₂ > 0` (complements for the big firm: by Ch 5's
`claim_introII_e` its reaction curve slopes up, so an increase in the small firm's output raises
the big firm's optimal reaction) and `Π²₂₁ < 0` (substitutes for the small firm). In particular
the strategic-substitutes property fails for this convex `P`. -/
theorem claim_8_5_b {α q₁ q₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (hbig : q₂ < α * q₁) :
    0 < α * q₁ * (q₁ + q₂) ^ (-α - 2) * (α - q₂ / q₁) ∧
      α * q₂ * (q₂ + q₁) ^ (-α - 2) * (α - q₁ / q₂) < 0 := by
  have hX : 0 < (q₁ + q₂) ^ (-α - 2) := Real.rpow_pos_of_pos (by linarith) _
  have hX' : 0 < (q₂ + q₁) ^ (-α - 2) := Real.rpow_pos_of_pos (by linarith) _
  have hlt : q₂ / q₁ < α := by rw [div_lt_iff₀ h₁]; exact hbig
  have hgt : α < q₁ / q₂ := by rw [lt_div_iff₀ h₂]; nlinarith
  exact ⟨mul_pos (mul_pos (mul_pos hα h₁) hX) (by linarith),
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hα h₂) hX') (by linarith)⟩

/-- **Claim** (Tirole, §8.5, p. 337), prices. With `qᵢ = Dᵢ(pᵢ, pⱼ)` and
`Πⁱ(pᵢ, pⱼ) = pᵢDᵢ(pᵢ, pⱼ) − Cᵢ(Dᵢ(pᵢ, pⱼ))`: `Πⁱᵢ = Dᵢ + (pᵢ − Cᵢ')∂Dᵢ/∂pᵢ`, and the
cross-partial is `Πⁱᵢⱼ = ∂Dᵢ/∂pⱼ + (pᵢ − Cᵢ')∂²Dᵢ/∂pᵢ∂pⱼ − Cᵢ''(∂Dᵢ/∂pᵢ)(∂Dᵢ/∂pⱼ)`. -/
theorem claim_8_5_c {D Di Dj Dij : ℝ → ℝ → ℝ} {C C' C'' : ℝ → ℝ} {pi pj : ℝ}
    (hDi : ∀ x y, HasDerivAt (fun u => D u y) (Di x y) x)
    (hDj : ∀ x y, HasDerivAt (fun u => D x u) (Dj x y) y)
    (hDij : ∀ x y, HasDerivAt (fun u => Di x u) (Dij x y) y)
    (hC : ∀ q, HasDerivAt C (C' q) q) (hC' : ∀ q, HasDerivAt C' (C'' q) q) :
    HasDerivAt (fun x => x * D x pj - C (D x pj)) (D pi pj + (pi - C' (D pi pj)) * Di pi pj)
      pi ∧
    HasDerivAt (fun y => D pi y + (pi - C' (D pi y)) * Di pi y)
      (Dj pi pj + (pi - C' (D pi pj)) * Dij pi pj - C'' (D pi pj) * Di pi pj * Dj pi pj) pj := by
  refine ⟨?_, ?_⟩
  · exact (((hasDerivAt_id' pi).mul (hDi pi pj)).sub
      ((hC (D pi pj)).comp pi (hDi pi pj))).congr_deriv (by ring)
  · exact ((hDj pi pj).add (((hasDerivAt_const pj pi).sub
      ((hC' (D pi pj)).comp pj (hDj pi pj))).mul (hDij pi pj))).congr_deriv
      (by simp only [Pi.sub_apply, Function.comp_apply]; ring)

/-- **Claim** (Tirole, §8.5, p. 337), linear demand. For `Dᵢ = a − bpᵢ + dpⱼ` and constant
marginal cost `c` (cost `cq + F`), the cross-partial obtained from `claim_8_5_c` is `Πⁱᵢⱼ = d`:
demand substitutes (`d > 0`) are strategic complements and demand complements (`d < 0`) are
strategic substitutes (Ch 5's definitions). -/
theorem claim_8_5_d (a b d c pi pj : ℝ) :
    HasDerivAt (fun y => (a - b * pi + d * y) + (pi - c) * -b) d pj ∧
      (0 < d → ShortRunPriceCompetition.StrategicComplements fun _ _ => d) ∧
      (d < 0 → ShortRunPriceCompetition.StrategicSubstitutes fun _ _ => d) := by
  refine ⟨?_, fun h _ _ => h, fun h _ _ => h⟩
  have h := (claim_8_5_c (D := fun x y => a - b * x + d * y) (Di := fun _ _ => -b)
    (Dj := fun _ _ => d) (Dij := fun _ _ => 0) (C := fun q => c * q) (C' := fun _ => c)
    (C'' := fun _ => 0) (pi := pi) (pj := pj)
    (fun x y => by simpa using ((hasDerivAt_id' x).const_mul b).const_sub a |>.add_const (d * y))
    (fun x y => by simpa using ((hasDerivAt_id' y).const_mul d).const_add (a - b * x))
    (fun _ y => hasDerivAt_const y (-b))
    (fun q => by simpa using (hasDerivAt_id' q).const_mul c)
    (fun q => hasDerivAt_const q c)).2
  simpa using h

/-- **Claim** (Tirole, §8.5, p. 337), corrected. At a point where the goods are demand substitutes
(`∂Dᵢ/∂pⱼ > 0`), demand is positive and decreasing in the own price, and firm `i`'s first-order
condition `Dᵢ + (pᵢ − Cᵢ')∂Dᵢ/∂pᵢ = 0` holds: `pᵢ − Cᵢ' > 0`, and if `∂²Dᵢ/∂pᵢ∂pⱼ ≥ 0` **and
`Cᵢ'' ≥ 0`** then `Πⁱᵢⱼ > 0`. The hypothesis `Cᵢ'' ≥ 0` (true for constant marginal cost) is
missing from the text and cannot be dropped (`claim_8_5_e_counterexample`). -/
theorem claim_8_5_e {D Di Dj Dij C' C'' p : ℝ} (hDi : Di < 0) (hDj : 0 < Dj) (hD : 0 < D)
    (hfoc : D + (p - C') * Di = 0) (hDij : 0 ≤ Dij) (hC : 0 ≤ C'') :
    0 < p - C' ∧ 0 < Dj + (p - C') * Dij - C'' * Di * Dj := by
  have hm : 0 < p - C' := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h hDi.le]
  refine ⟨hm, ?_⟩
  have h1 : 0 ≤ (p - C') * Dij := mul_nonneg hm.le hDij
  have h2 : 0 ≤ -(C'' * Di * Dj) := by
    have : C'' * Di ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC hDi.le
    nlinarith
  linarith

open Topology in
/-- **Claim** (Tirole, §8.5, p. 337), "in the neighbourhood of a price equilibrium": a
cross-partial `Πⁱᵢⱼ` that is continuous at the equilibrium and positive there is positive on a
neighbourhood of it. -/
theorem claim_8_5_e_nhds {X : ℝ × ℝ → ℝ} {e : ℝ × ℝ} (hX : ContinuousAt X e) (hpos : 0 < X e) :
    ∀ᶠ z in 𝓝 e, 0 < X z :=
  continuousAt_const.eventually_lt hX hpos

/-- The demand of the counterexample to claim 8.5(e): `Dᵢ = 13/2 − pᵢ + pⱼ/2`. -/
noncomputable def ceDemand (pi pj : ℝ) : ℝ := 13 / 2 - pi + pj / 2

/-- The concave cost of the counterexample: `C(q) = 10q − (3/4)q²`. -/
noncomputable def ceCost (q : ℝ) : ℝ := 10 * q - 3 / 4 * q ^ 2

/-- The profit `pᵢDᵢ(pᵢ, pⱼ) − C(Dᵢ(pᵢ, pⱼ))` of the counterexample. -/
noncomputable def ceProfit (pi pj : ℝ) : ℝ := pi * ceDemand pi pj - ceCost (ceDemand pi pj)

/-- **Claim 8.5(e) counterexample** (Tirole, §8.5, p. 337). Demand substitutes `Dᵢ = 13/2 − pᵢ +
pⱼ/2` (`∂²Dᵢ/∂pᵢ∂pⱼ = 0 ≥ 0`) with the concave cost `C(q) = 10q − (3/4)q²`: `(9, 9)` is a Nash
equilibrium (global best responses), where `Dᵢ = 2 > 0`, `C'(2) = 7` and `pᵢ − Cᵢ' = 2 > 0`, yet
the cross-partial is `Πⁱᵢⱼ = 1/2 − C''·(−1)·(1/2) = −1/4 < 0` everywhere: the prices are strategic
substitutes. -/
theorem claim_8_5_e_counterexample :
    ShortRunPriceCompetition.IsNashPair ceProfit ceProfit 9 9 ∧ ceDemand 9 9 = 2 ∧
      9 - (10 - 3 / 2 * ceDemand 9 9) = 2 ∧
      (∀ pi pj, HasDerivAt (fun y => ceDemand pi y + (pi - (10 - 3 / 2 * ceDemand pi y)) * -1)
        (-1 / 4) pj) ∧
      ShortRunPriceCompetition.StrategicSubstitutes fun _ _ => (-1 / 4 : ℝ) := by
  have hnash : ∀ b, ceProfit b 9 ≤ ceProfit 9 9 := fun b => by
    simp only [ceProfit, ceDemand, ceCost]; nlinarith [sq_nonneg (b - 9)]
  refine ⟨⟨hnash, hnash⟩, by norm_num [ceDemand], by norm_num [ceDemand], fun pi pj => ?_,
    fun _ _ => by norm_num⟩
  have h := (claim_8_5_c (D := ceDemand) (Di := fun _ _ => -1) (Dj := fun _ _ => 1 / 2)
    (Dij := fun _ _ => 0) (C := ceCost) (C' := fun q => 10 - 3 / 2 * q) (C'' := fun _ => -3 / 2)
    (pi := pi) (pj := pj)
    (fun x y => by
      have h := ((hasDerivAt_id' x).const_sub (13 / 2)).add_const (y / 2)
      simpa [ceDemand] using h)
    (fun x y => by
      have h := ((hasDerivAt_id' y).div_const 2).const_add (13 / 2 - x)
      exact h)
    (fun _ y => hasDerivAt_const y (-1))
    (fun q => by
      have h := ((hasDerivAt_id' q).const_mul 10).sub ((hasDerivAt_pow 2 q).const_mul (3 / 4))
      convert h using 1
      · funext u; simp only [ceCost, Pi.sub_apply]
      · simp; ring)
    (fun q => by
      have h := ((hasDerivAt_id' q).const_mul (3 / 2)).const_sub 10
      convert h using 1
      ring)).2
  convert h using 1
  ring

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Short-term capital accumulation and contestability

Tirole, §8.6 (Supplementary Section) introduction and §8.6.1.1, pp. 338–341.

* Eaton and Lipsey's wasteful rent dissipation (pp. 338–340): the incumbent's value with units
  installed at `0, H − Δ, 2(H − Δ), …` is (8.1) (`eq_8_1`, with the improper integral and the
  geometric series); the entrant's value from preempting is `V − Π̃ᵐ(1 − e^{−rΔ})/r`
  (`claim_8_6_a`); the deterrence condition (8.2) is equivalent to (8.3) (`eq_8_3`); (8.3) has a
  unique solution `Δ ∈ (0, H)` when `f < Π̃ᵐ` (`elDelta`, `eq_8_2`, `eq_8_2_unique`), and
  `Π̃ᵐ < 2f` gives `Δ < H/2` (`claim_8_6_b`). As `H → 0⁺`: `H/(H − Δ) → Π̃ᵐ/f`
  (`claim_8_6_c`), `Δ/H → 1 − f/Π̃ᵐ` (`eq_8_4`), `Δ/(H − Δ) → (Π̃ᵐ − f)/f` (`claim_8_6_d`) and
  `V → 0` (`eq_8_5`), all as `Filter.Tendsto` statements. Figure 8.15 (`figure_8_15`).
* Footnote 74 (`footnote_8_74`, `footnote_8_74_limit`, `footnote_8_74_sup`): the Poisson
  commitment recursion, its exact solution for each `Δt` and the limit formula.
* Maskin and Tirole's contestability model (pp. 340–341): the entrant's duopoly loss
  (`claim_8_6_e_loss`), the geometric sum behind (8.6) (`eq_8_6`), the limit `δ → 1`
  (`claim_8_6_f`) and a linear-demand instance with `K* → (1 + √(1 − 4f))/2 > Kᵐ`
  (`claim_8_6_f_instance`); the reaction function of Figure 8.16 (`figure_8_16`).
* The dynamics of Cournot competition (pp. 341–343): the Markov perfect equilibrium conditions
  (8.7)–(8.9) (`IsCapMPE`, `eq_8_7` … `eq_8_9`), the revealed-preference inequalities
  (8.10)–(8.12), the double-integral identity behind (8.13) for `C²`-type profits
  (`eq_8_13_identity`, `eq_8_13`) and the monotonicity of Markov reaction curves, both from
  `Π¹₁₂ < 0` (`claim_8_6_g`) and from strictly decreasing differences (`claim_8_6_g_crossDiff`);
  unimprovability implies optimality against every capacity sequence (`capMPE_optimal`). For
  `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`: the linear equilibrium `R(K) = a − bK` with `b ∈ (0, 1/2]` the unique
  root of `δ²b⁴ + 2δb² − 2(1 + δ)b + 1 = 0` (`claim_8_6_h`), the myopic case `δ = 0`
  (`claim_8_6_i`), the steady state `a/(1 + b) = d/(3 − δb)`, its stability and its excess over
  the Cournot level (`claim_8_6_j`), its strict increase in `δ` (`claim_8_6_j_mono`), and
  Figure 8.17 (`figure_8_17`).

The equilibrium claims of the Eaton–Lipsey and Maskin–Tirole models (that the described Markov
strategies form the unique symmetric equilibrium, footnote 77's asymmetric equilibria) are cited
by Tirole and recorded as OPEN in the source map. Footnote 79 (finite-horizon reaction functions
and their limit) and the optimality of the quadratic linear equilibrium are proved in
`CapitalAccumulationFiniteHorizon`. Departures: Markov perfect equilibrium is defined by
(8.7)–(8.9) with capacities in `ℝ`;
(8.13) is proved with `Π¹₁₂ = ∂(∂Π¹/∂K₂)/∂K₁` jointly continuous.
-/

namespace TIO.EntryAccommodationExit

open Filter Topology

/-! ## Wasteful rent dissipation (Eaton–Lipsey), pp. 338–340 -/

/-- The discounted cost `∫₀ᴴ f e^{−rt} dt` of one unit of capital, paid at installation
(Tirole, §8.6.1.1, p. 338). -/
noncomputable def elUnitCost (r f H : ℝ) : ℝ := ∫ t in (0 : ℝ)..H, f * Real.exp (-r * t)

/-- The unit cost in closed form, `f(1 − e^{−rH})/r` (Tirole, §8.6.1.1, p. 338). -/
theorem elUnitCost_eq {r : ℝ} (hr : r ≠ 0) (f H : ℝ) :
    elUnitCost r f H = f / r * (1 - Real.exp (-r * H)) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) H,
      HasDerivAt (fun t => -(f / r) * Real.exp (-r * t)) (f * Real.exp (-r * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (-(f / r))
    refine h.congr_deriv ?_
    field_simp
  have hc : Continuous fun t => f * Real.exp (-r * t) := by fun_prop
  rw [elUnitCost, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- `∫_c^∞ A e^{−rt} dt = A e^{−rc}/r` for `r > 0`. -/
theorem el_integral_Ioi {r : ℝ} (hr : 0 < r) (A c : ℝ) :
    ∫ t in Set.Ioi c, A * Real.exp (-r * t) = A * Real.exp (-r * c) / r := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) c]
  field_simp

/-- `e^{−r n (H − Δ)} = (e^{−r(H − Δ)})ⁿ` and the geometric series
`1 + e^{−r(H−Δ)} + e^{−2r(H−Δ)} + ⋯ = 1/(1 − e^{−r(H−Δ)})`, for `r > 0`, `Δ < H`. -/
theorem el_tsum {r H Δ : ℝ} (hr : 0 < r) (hΔ : Δ < H) :
    ∑' n : ℕ, Real.exp (-r * (n * (H - Δ))) = (1 - Real.exp (-r * (H - Δ)))⁻¹ := by
  have he : ∀ n : ℕ, Real.exp (-r * (n * (H - Δ))) = Real.exp (-r * (H - Δ)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [he]
  refine tsum_geometric_of_lt_one (Real.exp_pos _).le ?_
  rw [Real.exp_lt_one_iff]
  nlinarith

/-- The incumbent's present discounted profit (Tirole, §8.6.1.1, p. 339): the monopoly flow
`Π̃ᵐ` forever, minus the unit cost repeated at dates `0, H − Δ, 2(H − Δ), …`. -/
noncomputable def elV (r f H Δ Pm : ℝ) : ℝ :=
  (∫ t in Set.Ioi 0, Pm * Real.exp (-r * t)) -
    elUnitCost r f H * ∑' n : ℕ, Real.exp (-r * (n * (H - Δ)))

/-- **Equation (8.1)** (Tirole, §8.6.1.1, p. 339). For `r > 0` and `Δ < H`,
`V = Π̃ᵐ/r − (f/r)(1 − e^{−rH})/(1 − e^{−r(H−Δ)})`. -/
theorem eq_8_1 {r f H Δ Pm : ℝ} (hr : 0 < r) (hΔ : Δ < H) :
    elV r f H Δ Pm =
      Pm / r - f / r * ((1 - Real.exp (-r * H)) / (1 - Real.exp (-r * (H - Δ)))) := by
  rw [elV, el_tsum hr hΔ, elUnitCost_eq hr.ne', el_integral_Ioi hr]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- The entrant's value from entering when the incumbent's unit is `H − Δ` old (Tirole,
§8.6.1.1, p. 339): it bears the same capital schedule as an incumbent from its entry date on, but
earns zero gross profit (Bertrand duopoly) during its first `Δ` years and the monopoly flow
afterwards. -/
noncomputable def elEntrant (r f H Δ Pm : ℝ) : ℝ :=
  (∫ t in Set.Ioi Δ, Pm * Real.exp (-r * t)) -
    elUnitCost r f H * ∑' n : ℕ, Real.exp (-r * (n * (H - Δ)))

/-- **Claim** (Tirole, §8.6.1.1, p. 339). The entrant's value is `V` minus the monopoly profit
forgone during its first `Δ` years: `V − ∫₀^Δ Π̃ᵐe^{−rt}dt = V − Π̃ᵐ(1 − e^{−rΔ})/r`. -/
theorem claim_8_6_a {r f H Δ Pm : ℝ} (hr : 0 < r) :
    elEntrant r f H Δ Pm = elV r f H Δ Pm - ∫ t in (0 : ℝ)..Δ, Pm * Real.exp (-r * t) ∧
      elEntrant r f H Δ Pm = elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r := by
  have h1 : ∫ t in (0 : ℝ)..Δ, Pm * Real.exp (-r * t) = Pm * (1 - Real.exp (-r * Δ)) / r := by
    have := elUnitCost_eq hr.ne' Pm Δ
    rw [elUnitCost] at this
    rw [this]
    ring
  have h2 : elEntrant r f H Δ Pm = elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r := by
    rw [elEntrant, elV, el_integral_Ioi hr, el_integral_Ioi hr]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  exact ⟨h2.trans (by rw [h1]), h2⟩

/-- `e^{−r(H − Δ)} = e^{−rH}/e^{−rΔ}`. -/
theorem el_exp_sub (r H Δ : ℝ) :
    Real.exp (-r * (H - Δ)) = Real.exp (-r * H) / Real.exp (-r * Δ) := by
  rw [← Real.exp_sub]
  ring_nf

/-- **Equation (8.3)** (Tirole, §8.6.1.1, p. 339). For `r, f > 0` and `0 ≤ Δ < H`, the
deterrence condition (8.2), `V − Π̃ᵐ(1 − e^{−rΔ})/r = 0`, is equivalent to
`Π̃ᵐ/f = (1 − e^{−rH})/(e^{−rΔ} − e^{−rH})`. -/
theorem eq_8_3 {r f H Δ Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hΔ : Δ < H) :
    elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r = 0 ↔
      Pm / f = (1 - Real.exp (-r * H)) / (Real.exp (-r * Δ) - Real.exp (-r * H)) := by
  rw [eq_8_1 hr hΔ, el_exp_sub]
  set x := Real.exp (-r * Δ) with hx
  set h := Real.exp (-r * H) with hh
  have hx0 : 0 < x := Real.exp_pos _
  have hxh : h < x := Real.exp_lt_exp.mpr (by nlinarith)
  have hxh' : x - h ≠ 0 := by linarith
  have hden : 1 - h / x = (x - h) / x := by field_simp
  have key : Pm / r - f / r * ((1 - h) / (1 - h / x)) - Pm * (1 - x) / r =
      x / r * (Pm - f * (1 - h) / (x - h)) := by
    rw [hden]
    field_simp
    ring
  rw [key, mul_eq_zero, sub_eq_zero]
  have hxr : x / r ≠ 0 := div_ne_zero hx0.ne' hr.ne'
  constructor
  · rintro (h0 | h0)
    · exact absurd h0 hxr
    · rw [h0]
      field_simp
  · intro h0
    right
    rw [div_eq_div_iff hf.ne' hxh'] at h0
    field_simp
    linarith

/-- The solution of (8.3): `Δ = −(1/r) log(e^{−rH} + (f/Π̃ᵐ)(1 − e^{−rH}))`
(Tirole, §8.6.1.1, p. 339). -/
noncomputable def elDelta (r f H Pm : ℝ) : ℝ :=
  -(1 / r) * Real.log (Real.exp (-r * H) + f / Pm * (1 - Real.exp (-r * H)))

/-- `e^{−rΔ} = e^{−rH} + (f/Π̃ᵐ)(1 − e^{−rH})` at `Δ = elDelta`. -/
theorem el_exp_delta {r f H Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) (hH : 0 < H) :
    Real.exp (-r * elDelta r f H Pm) = Real.exp (-r * H) + f / Pm * (1 - Real.exp (-r * H)) := by
  have hpos : 0 < Real.exp (-r * H) + f / Pm * (1 - Real.exp (-r * H)) := by
    have h1 : Real.exp (-r * H) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
    have : 0 < f / Pm := div_pos hf (by linarith)
    nlinarith [Real.exp_pos (-r * H)]
  rw [elDelta, show -r * (-(1 / r) * Real.log (Real.exp (-r * H) + f / Pm *
      (1 - Real.exp (-r * H)))) = Real.log (Real.exp (-r * H) + f / Pm *
      (1 - Real.exp (-r * H))) by field_simp, Real.exp_log hpos]

/-- **Equation (8.2)** (Tirole, §8.6.1.1, p. 339), existence. For `r, H > 0` and
`0 < f < Π̃ᵐ`, `Δ = elDelta` lies in `(0, H)` and satisfies (8.2) and (8.3). -/
theorem eq_8_2 {r f H Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) (hH : 0 < H) :
    0 < elDelta r f H Pm ∧ elDelta r f H Pm < H ∧
      elV r f H (elDelta r f H Pm) Pm -
        Pm * (1 - Real.exp (-r * elDelta r f H Pm)) / r = 0 ∧
      Pm / f = (1 - Real.exp (-r * H)) /
        (Real.exp (-r * elDelta r f H Pm) - Real.exp (-r * H)) := by
  have hx := el_exp_delta hr hf hPm hH
  set Δ := elDelta r f H Pm
  set h := Real.exp (-r * H) with hh
  have h1 : h < 1 := by rw [hh, Real.exp_lt_one_iff]; nlinarith
  have hθ : 0 < f / Pm := div_pos hf (by linarith)
  have hθ1 : f / Pm < 1 := (div_lt_one (by linarith)).mpr hPm
  have hlt1 : Real.exp (-r * Δ) < 1 := by rw [hx]; nlinarith
  have hgt : h < Real.exp (-r * Δ) := by rw [hx]; nlinarith
  have hΔ0 : 0 < Δ := by
    rw [Real.exp_lt_one_iff] at hlt1
    nlinarith
  have hΔH : Δ < H := by
    rw [hh, Real.exp_lt_exp] at hgt
    nlinarith
  have h83 : Pm / f = (1 - h) / (Real.exp (-r * Δ) - h) := by
    rw [hx, show h + f / Pm * (1 - h) - h = f / Pm * (1 - h) by ring]
    have : 1 - h ≠ 0 := by linarith
    field_simp
  exact ⟨hΔ0, hΔH, (eq_8_3 hr hf hΔH).mpr h83, h83⟩

/-- **Equation (8.2)** (Tirole, §8.6.1.1, p. 339), uniqueness: any `Δ < H` satisfying (8.2) is
`elDelta`. -/
theorem eq_8_2_unique {r f H Pm Δ : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) (hH : 0 < H)
    (hΔ : Δ < H) (h82 : elV r f H Δ Pm - Pm * (1 - Real.exp (-r * Δ)) / r = 0) :
    Δ = elDelta r f H Pm := by
  have h83 := (eq_8_3 hr hf hΔ).mp h82
  have hx := el_exp_delta hr hf hPm hH
  have hxh : Real.exp (-r * H) < Real.exp (-r * Δ) := Real.exp_lt_exp.mpr (by nlinarith)
  have h1 : Real.exp (-r * H) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hPm0 : 0 < Pm := by linarith
  have he : Real.exp (-r * Δ) = Real.exp (-r * elDelta r f H Pm) := by
    rw [hx]
    rw [div_eq_div_iff hf.ne' (by linarith)] at h83
    set x := Real.exp (-r * Δ)
    set h := Real.exp (-r * H)
    have : f / Pm * (1 - h) = x - h := by
      rw [div_mul_eq_mul_div, div_eq_iff hPm0.ne']
      linarith
    linarith
  have := Real.exp_injective he
  nlinarith

/-- **Claim** (Tirole, §8.6.1.1, p. 339). Under `f < Π̃ᵐ < 2f`, any `Δ ∈ [0, H)` satisfying (8.3)
satisfies `0 < Δ < H/2`. (`Π̃ᵐ < 2f` gives `e^{−rΔ} > (1 + e^{−rH})/2 ≥ e^{−rH/2}`.) -/
theorem claim_8_6_b {r f H Δ Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm)
    (hPm2 : Pm < 2 * f) (hH : 0 < H) (hΔ : Δ < H)
    (h83 : Pm / f = (1 - Real.exp (-r * H)) / (Real.exp (-r * Δ) - Real.exp (-r * H))) :
    0 < Δ ∧ Δ < H / 2 := by
  set x := Real.exp (-r * Δ) with hx
  set s := Real.exp (-r * (H / 2)) with hs
  have hss : Real.exp (-r * H) = s * s := by rw [hs, ← Real.exp_add]; ring_nf
  rw [hss] at h83
  have hxh : s * s < x := by rw [← hss]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have hs1 : s < 1 := by rw [hs, Real.exp_lt_one_iff]; nlinarith
  have hs0 : 0 < s := Real.exp_pos _
  rw [div_eq_div_iff hf.ne' (by linarith)] at h83
  have hPm0 : 0 < Pm := by linarith
  constructor
  · have hx1 : x < 1 := by nlinarith
    rw [hx, Real.exp_lt_one_iff] at hx1
    nlinarith
  · have hxs : s < x := by nlinarith [sq_nonneg (1 - s)]
    rw [hx, hs, Real.exp_lt_exp] at hxs
    nlinarith

/-- The derivative at `H = 0` of `H ↦ log(e^{−rH} + θ(1 − e^{−rH}))` is `−r(1 − θ)`. -/
theorem el_hasDerivAt_log (r θ : ℝ) :
    HasDerivAt (fun H => Real.log (Real.exp (-r * H) + θ * (1 - Real.exp (-r * H))))
      (-r * (1 - θ)) 0 := by
  have he : HasDerivAt (fun H => Real.exp (-r * H)) (Real.exp (-r * 0) * -r) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-r)).exp).congr_deriv (by simp)
  have hin := he.add ((he.const_sub 1).const_mul θ)
  have hl := hin.log (by simp)
  convert hl using 1
  simp only [mul_zero, Real.exp_zero, Pi.add_apply, sub_self, add_zero, div_one]
  ring

/-- `Δ/H → 1 − f/Π̃ᵐ` as `H → 0⁺` (the content of (8.4)). -/
theorem el_tendsto_ratio {r f Pm : ℝ} (hr : 0 < r) :
    Tendsto (fun H => elDelta r f H Pm / H) (𝓝[>] 0) (𝓝 (1 - f / Pm)) := by
  have h := (el_hasDerivAt_log r (f / Pm)).tendsto_slope_zero_right
  have h2 := h.const_mul (-(1 / r))
  have he : -(1 / r) * (-r * (1 - f / Pm)) = 1 - f / Pm := by field_simp
  rw [he] at h2
  refine h2.congr' (Eventually.of_forall fun H => ?_)
  simp only [zero_add, mul_zero, Real.exp_zero, sub_self, mul_zero, add_zero, Real.log_one,
    sub_zero, smul_eq_mul, elDelta]
  ring

/-- **Equation (8.4)** (Tirole, §8.6.1.1, p. 340). As commitments become short (`H → 0⁺`), the
solution `Δ` of (8.3) satisfies `Δ/H → 1 − f/Π̃ᵐ`. -/
theorem eq_8_4 {r f Pm : ℝ} (hr : 0 < r) :
    Tendsto (fun H => elDelta r f H Pm / H) (𝓝[>] 0) (𝓝 (1 - f / Pm)) :=
  el_tendsto_ratio hr

/-- **Claim** (Tirole, §8.6.1.1, p. 339), the first-order Taylor approximation
`Π̃ᵐ/f ≃ rH/(rH − rΔ) = H/(H − Δ)`, stated as a limit: for `0 < f < Π̃ᵐ`,
`H/(H − Δ) → Π̃ᵐ/f` as `H → 0⁺`, `Δ` the solution of (8.3). -/
theorem claim_8_6_c {r f Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) :
    Tendsto (fun H => H / (H - elDelta r f H Pm)) (𝓝[>] 0) (𝓝 (Pm / f)) := by
  have h := ((el_tendsto_ratio (f := f) (Pm := Pm) hr).const_sub 1).inv₀
    (by rw [sub_sub_cancel]; exact (div_pos hf (by linarith)).ne')
  rw [sub_sub_cancel, inv_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  field_simp

/-- **Claim** (Tirole, §8.6.1.1, p. 340). The incumbent holds two units during a fraction
`Δ/(H − Δ)` of the time (`figure_8_15`), and `Δ/(H − Δ) → (Π̃ᵐ − f)/f` as `H → 0⁺`. -/
theorem claim_8_6_d {r f Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) :
    Tendsto (fun H => elDelta r f H Pm / (H - elDelta r f H Pm)) (𝓝[>] 0)
      (𝓝 ((Pm - f) / f)) := by
  have h := (claim_8_6_c hr hf hPm).sub_const 1
  have he : Pm / f - 1 = (Pm - f) / f := by field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  have h0 : H - elDelta r f H Pm ≠ 0 := by
    have := (eq_8_2 hr hf hPm hH).2.1
    linarith
  field_simp
  ring

/-- `Δ → 0` as `H → 0⁺`. -/
theorem el_delta_tendsto_zero {r f Pm : ℝ} (hr : 0 < r) :
    Tendsto (fun H => elDelta r f H Pm) (𝓝[>] 0) (𝓝 0) := by
  have h := (el_tendsto_ratio (f := f) (Pm := Pm) hr).mul
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := (𝓝 (0 : ℝ)))))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  simp only [id]
  field_simp

/-- **Equation (8.5)** (Tirole, §8.6.1.1, p. 340). For `0 < f < Π̃ᵐ`, the incumbent's value at
the solution of (8.2) tends to zero as `H → 0⁺`: `V ≃ 0`, the monopoly rent is dissipated. -/
theorem eq_8_5 {r f Pm : ℝ} (hr : 0 < r) (hf : 0 < f) (hPm : f < Pm) :
    Tendsto (fun H => elV r f H (elDelta r f H Pm) Pm) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun Δ : ℝ => Pm * (1 - Real.exp (-r * Δ)) / r := by fun_prop
  have h := (hc.tendsto 0).comp (el_delta_tendsto_zero (f := f) (Pm := Pm) hr)
  simp only [mul_zero, Real.exp_zero, sub_self, zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H (hH : 0 < H)
  have := (eq_8_2 hr hf hPm hH).2.2.1
  simp only [Function.comp]
  linarith

/-- **Figure 8.15** (Tirole, §8.6.1.1, p. 339), the incumbent's investment path: unit `n` is
installed at `n(H − Δ)` and lasts `H`. For `0 < Δ < H/2`: at every date `t ≥ 0` some unit is
alive; two alive units are consecutive (at most two units at a time); and units `n`, `n + 1` are
both alive exactly on `[(n + 1)(H − Δ), n(H − Δ) + H)`, an interval of length `Δ` in each cycle
of length `H − Δ`. -/
theorem figure_8_15 {H Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < H / 2) :
    (∀ t : ℝ, 0 ≤ t → ∃ n : ℕ, n * (H - Δ) ≤ t ∧ t < n * (H - Δ) + H) ∧
    (∀ (n m : ℕ) (t : ℝ), n * (H - Δ) ≤ t → t < n * (H - Δ) + H →
      m * (H - Δ) ≤ t → t < m * (H - Δ) + H → n ≤ m + 1 ∧ m ≤ n + 1) ∧
    (∀ (n : ℕ) (t : ℝ), ((n * (H - Δ) ≤ t ∧ t < n * (H - Δ) + H) ∧
      ((n + 1 : ℕ) * (H - Δ) ≤ t ∧ t < (n + 1 : ℕ) * (H - Δ) + H)) ↔
        ((n + 1 : ℕ) * (H - Δ) ≤ t ∧ t < n * (H - Δ) + H)) ∧
    ∀ n : ℕ, (n * (H - Δ) + H) - ((n + 1 : ℕ) * (H - Δ)) = Δ := by
  have hc : 0 < H - Δ := by linarith
  refine ⟨fun t ht => ?_, fun n m t h1 h2 h3 h4 => ?_, fun n t => ?_, fun n => by push_cast; ring⟩
  · refine ⟨⌊t / (H - Δ)⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg ht hc.le)
      rwa [le_div_iff₀ hc] at this
    · have := Nat.lt_floor_add_one (t / (H - Δ))
      rw [div_lt_iff₀ hc] at this
      nlinarith
  · constructor
    · by_contra hlt
      have : (m : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : m + 2 ≤ n)
      nlinarith
    · by_contra hlt
      have : (n : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : n + 2 ≤ m)
      nlinarith
  · push_cast
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by nlinarith, h2⟩, h1, by nlinarith⟩

/-! ## Footnote 74: Poisson commitments, p. 340 -/

/-- The effective discount rate of footnote 74 over an interval `Δt`:
`D(Δt) = (1 − (1 − λΔt)e^{−rΔt})/Δt`. -/
noncomputable def pcRate (lam r dt : ℝ) : ℝ := (1 - (1 - lam * dt) * Real.exp (-r * dt)) / dt

/-- `D(Δt) > 0` for `λ, r, Δt > 0` and `λΔt ≤ 1`. -/
theorem pcRate_pos {lam r dt : ℝ} (hl : 0 < lam) (hr : 0 < r) (hdt : 0 < dt)
    (hldt : lam * dt ≤ 1) : 0 < pcRate lam r dt := by
  have he : Real.exp (-r * dt) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have he0 := Real.exp_pos (-r * dt)
  have : (1 - lam * dt) * Real.exp (-r * dt) < 1 := by nlinarith
  exact div_pos (by linarith) hdt

/-- **Footnote 74** (Tirole, §8.6.1.1, p. 340), the recursion for each `Δt`. Firm 1, renewing
its capital against `K₂`, chooses `K₁ ∈ X`; its flow profit net of the fixed cost is
`A(K₁) = Π¹(K₁, K₂) − f`; the commitment lapses with probability `λΔt`, after which firm 1 earns
`W¹(K₁)`. (i) The printed recursion
`V = max_{K₁}{A(K₁)Δt + λΔt W¹(K₁)e^{−rΔt}} + (1 − λΔt)V e^{−rΔt}` (its last term does not depend
on `K₁`) holds iff `V = max_{K₁}(A(K₁) + λe^{−rΔt}W¹(K₁))/D(Δt)`. (ii) The value `U(K₁)` of staying
locked at `K₁`, `U = AΔt + λΔt W¹e^{−rΔt} + (1 − λΔt)U e^{−rΔt}`, is
`U(K₁) = (A(K₁) + λe^{−rΔt}W¹(K₁))/D(Δt)`; so the printed recursion's `V` is `max_{K₁} U(K₁)`. -/
theorem footnote_8_74 {X : Type*} (A W : X → ℝ) {lam r dt : ℝ} (hl : 0 < lam) (hr : 0 < r)
    (hdt : 0 < dt) (hldt : lam * dt ≤ 1) (V : ℝ) :
    (((∀ K, A K * dt + lam * dt * W K * Real.exp (-r * dt) +
        (1 - lam * dt) * V * Real.exp (-r * dt) ≤ V) ∧
      ∃ K, A K * dt + lam * dt * W K * Real.exp (-r * dt) +
        (1 - lam * dt) * V * Real.exp (-r * dt) = V) ↔
      IsGreatest (Set.range fun K =>
        (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt) V) ∧
    ∀ K U, (U = A K * dt + lam * dt * W K * Real.exp (-r * dt) +
        (1 - lam * dt) * U * Real.exp (-r * dt) ↔
      U = (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt) := by
  have hD := pcRate_pos hl hr hdt hldt
  set e := Real.exp (-r * dt) with he
  have hDdef : pcRate lam r dt * dt = 1 - (1 - lam * dt) * e := by
    rw [pcRate, div_mul_cancel₀ _ hdt.ne']
  have key : ∀ K U, (A K * dt + lam * dt * W K * e + (1 - lam * dt) * U * e ≤ U ↔
      (A K + lam * e * W K) / pcRate lam r dt ≤ U) ∧
      (A K * dt + lam * dt * W K * e + (1 - lam * dt) * U * e = U ↔
      (A K + lam * e * W K) / pcRate lam r dt = U) := by
    intro K U
    rw [div_le_iff₀ hD, div_eq_iff hD.ne']
    have h' : dt * (U * pcRate lam r dt) = U - (1 - lam * dt) * U * e := by
      linear_combination U * hDdef
    constructor
    · constructor
      · intro h
        refine le_of_mul_le_mul_left ?_ hdt
        rw [h']
        linarith
      · intro h
        have := mul_le_mul_of_nonneg_left h hdt.le
        rw [h'] at this
        linarith
    · constructor
      · intro h
        have : dt * (A K + lam * e * W K) = dt * (U * pcRate lam r dt) := by
          linear_combination h - U * hDdef
        exact mul_left_cancel₀ hdt.ne' this
      · intro h
        linear_combination dt * h + U * hDdef
  refine ⟨⟨fun ⟨h1, K, h2⟩ => ⟨⟨K, ((key K V).2.mp h2)⟩, ?_⟩, fun ⟨⟨K, hK⟩, h2⟩ => ⟨?_, K,
    (key K V).2.mpr hK⟩⟩, fun K U => ?_⟩
  · rintro _ ⟨K', rfl⟩
    exact (key K' V).1.mp (h1 K')
  · intro K'
    exact (key K' V).1.mpr (h2 ⟨K', rfl⟩)
  · rw [eq_comm, (key K U).2, eq_comm]

/-- **Footnote 74** (Tirole, §8.6.1.1, p. 340), the limit `Δt → 0⁺`: `D(Δt) → λ + r`, so the
value of a commitment `K₁` tends to `(Π¹(K₁, K₂) − f)/(λ + r) + (λ/(λ + r))W¹(K₁)`, the
discrete sequential-move form with gross profit `Π̂¹ = Π¹/(λ + r)` and discount factor
`δ = λ/(λ + r)`. -/
theorem footnote_8_74_limit {lam r : ℝ} (hl : 0 < lam) (hr : 0 < r) (P1 f w : ℝ) :
    Tendsto (pcRate lam r) (𝓝[>] 0) (𝓝 (lam + r)) ∧
    Tendsto (fun dt => (P1 - f + lam * Real.exp (-r * dt) * w) / pcRate lam r dt) (𝓝[>] 0)
      (𝓝 ((P1 - f) / (lam + r) + lam / (lam + r) * w)) ∧
    (P1 - f) / (lam + r) + lam / (lam + r) * w =
      P1 / (lam + r) - f / (lam + r) + lam / (lam + r) * w := by
  have hφ : HasDerivAt (fun t => (1 - lam * t) * Real.exp (-r * t)) (-lam - r) 0 := by
    have h1 : HasDerivAt (fun t => 1 - lam * t) (-(lam * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul lam).const_sub 1
    have h2 : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * 0) * (-r * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (-r)).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [mul_one, mul_zero, sub_zero, Real.exp_zero, one_mul]
    ring
  have hD : Tendsto (pcRate lam r) (𝓝[>] 0) (𝓝 (lam + r)) := by
    have h := hφ.tendsto_slope_zero_right.neg
    rw [neg_sub', sub_neg_eq_add, neg_neg] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp only [zero_add, mul_zero, sub_zero, Real.exp_zero, mul_one, smul_eq_mul, pcRate]
    ring
  have hL : lam + r ≠ 0 := by linarith
  have he : Tendsto (fun dt => Real.exp (-r * dt)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun dt : ℝ => Real.exp (-r * dt)).tendsto 0)
    simp only [mul_zero, Real.exp_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine ⟨hD, ?_, by ring⟩
  have h := ((tendsto_const_nhds (x := P1 - f)).add
    ((he.const_mul lam).mul_const w)).div hD hL
  convert h using 2
  field_simp

/-- **Footnote 74** (Tirole, §8.6.1.1, p. 340), the maximised value. With `|A|, |W¹| ≤ B` on `X`,
if `V(Δt)` is the supremum over `K₁` of the per-`Δt` values (`footnote_8_74`) and `V₀` the
supremum of the limit values, then `V(Δt) → V₀`:
`V¹(K₂) = max_{K₁}((Π¹(K₁, K₂) − f)/(λ + r) + (λ/(λ + r))W¹(K₁))` in the limit. -/
theorem footnote_8_74_sup {X : Type*} (A W : X → ℝ) {lam r B : ℝ} (hl : 0 < lam) (hr : 0 < r)
    (hA : ∀ K, |A K| ≤ B) (hW : ∀ K, |W K| ≤ B) (V : ℝ → ℝ) (V₀ : ℝ)
    (hV : ∀ dt, 0 < dt → IsLUB (Set.range fun K =>
      (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt) (V dt))
    (hV₀ : IsLUB (Set.range fun K => A K / (lam + r) + lam / (lam + r) * W K) V₀) :
    Tendsto V (𝓝[>] 0) (𝓝 V₀) := by
  set L := lam + r
  have hL : L ≠ 0 := by positivity
  have hD := (footnote_8_74_limit hl hr 0 0 0).1
  have he : Tendsto (fun dt => Real.exp (-r * dt)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun dt : ℝ => Real.exp (-r * dt)).tendsto 0)
    simp only [mul_zero, Real.exp_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  set ε : ℝ → ℝ := fun dt => B * |1 / pcRate lam r dt - 1 / L| +
    lam * B * |Real.exp (-r * dt) / pcRate lam r dt - 1 / L| with hε
  have hε0 : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun dt => 1 / pcRate lam r dt) (𝓝[>] 0) (𝓝 (1 / L)) :=
      (tendsto_const_nhds.div hD hL)
    have h2 : Tendsto (fun dt => Real.exp (-r * dt) / pcRate lam r dt) (𝓝[>] 0)
        (𝓝 (1 / L)) := he.div hD hL
    have := (((h1.sub_const (1 / L)).abs).const_mul B).add
      (((h2.sub_const (1 / L)).abs).const_mul (lam * B))
    simp only [sub_self, abs_zero, mul_zero, add_zero] at this
    exact this
  have hbound : ∀ dt K, |(A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt -
      (A K / L + lam / L * W K)| ≤ ε dt := by
    intro dt K
    have hid : (A K + lam * Real.exp (-r * dt) * W K) / pcRate lam r dt -
        (A K / L + lam / L * W K) = A K * (1 / pcRate lam r dt - 1 / L) +
          lam * W K * (Real.exp (-r * dt) / pcRate lam r dt - 1 / L) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA K) (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos hl]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW K)
        (abs_nonneg (Real.exp (-r * dt) / pcRate lam r dt - 1 / L))) hl.le
      linarith
  have hup : ∀ dt, 0 < dt → V dt ≤ V₀ + ε dt := by
    intro dt hdt
    refine (hV dt hdt).2 ?_
    rintro _ ⟨K, rfl⟩
    have h1 := (abs_le.mp (hbound dt K)).2
    have h2 : A K / L + lam / L * W K ≤ V₀ := hV₀.1 ⟨K, rfl⟩
    linarith
  have hlo : ∀ dt, 0 < dt → V₀ - ε dt ≤ V dt := by
    intro dt hdt
    have : V₀ ≤ V dt + ε dt := by
      refine hV₀.2 ?_
      rintro _ ⟨K, rfl⟩
      have h1 := (abs_le.mp (hbound dt K)).1
      have h2 := (hV dt hdt).1 ⟨K, rfl⟩
      simp only at h2
      linarith
    linarith
  have hu : Tendsto (fun dt => V₀ + ε dt) (𝓝[>] 0) (𝓝 V₀) := by
    simpa using hε0.const_add V₀
  have hlw : Tendsto (fun dt => V₀ - ε dt) (𝓝[>] 0) (𝓝 V₀) := by
    simpa using hε0.const_sub V₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlw hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    exact hlo dt hdt
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    exact hup dt hdt

/-! ## Contestability (Maskin–Tirole), pp. 340–341 -/

/-- Per-period gross profit `Π̃(Kᵢ, Kⱼ) = Kᵢ(P(Kᵢ + Kⱼ) − c − c₀)` of a firm with capacity `Kᵢ`
when its rival has `Kⱼ`, capacities fully used (Tirole, §8.6.1.1, p. 340; `c` the marginal cost
of production, `c₀` of installing capacity). -/
def mtProfit (P : ℝ → ℝ) (c c₀ Ki Kj : ℝ) : ℝ := Ki * (P (Ki + Kj) - c - c₀)

/-- **Claim** (Tirole, §8.6.1.1, p. 341). If `Π̃ᵐ` bounds `K(P(K) − c − c₀)` for every `K` and
`Π̃ᵐ < 2f`, then `2Π̃(K, K) ≤ Π̃ᵐ < 2f` and an entrant facing a rival of equal capacity loses
money: `Π̃(K, K) − f < 0`. -/
theorem claim_8_6_e_loss {P : ℝ → ℝ} {c c₀ f Pm : ℝ}
    (hm : ∀ K, K * (P K - c - c₀) ≤ Pm) (h2 : Pm < 2 * f) (K : ℝ) :
    2 * mtProfit P c c₀ K K ≤ Pm ∧ mtProfit P c c₀ K K - f < 0 := by
  have h := hm (K + K)
  have he : 2 * mtProfit P c c₀ K K = (K + K) * (P (K + K) - c - c₀) := by
    rw [mtProfit]; ring
  exact ⟨he ▸ h, by linarith⟩

/-- The discounted sum `A + δB + δ²B + ⋯ = A + (δ/(1 − δ))B`, for `0 ≤ δ < 1`. -/
theorem mt_tsum {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (A B : ℝ) :
    ∑' s : ℕ, δ ^ s * (if s = 0 then A else B) = A + δ / (1 - δ) * B := by
  have hs : Summable fun s : ℕ => δ ^ (s + 1) * B :=
    ((summable_geometric_of_lt_one h0 h1).mul_left (δ * B)).congr fun s => by ring
  have hs' : Summable fun s : ℕ => δ ^ s * (if s = 0 then A else B) := by
    refine (summable_nat_add_iff 1).mp (hs.congr fun s => ?_)
    simp
  rw [hs'.tsum_eq_zero_add]
  simp only [pow_zero, ↓reduceIte, one_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have : ∑' s : ℕ, δ ^ (s + 1) * B = δ * B * ∑' s : ℕ, δ ^ s := by
    rw [← tsum_mul_left]
    congr 1
    ext s
    ring
  rw [this, tsum_geometric_of_lt_one h0 h1]
  field_simp

/-- **Equation (8.6)** (Tirole, §8.6.1.1, p. 341). An entrant that matches the incumbent's
capacity `K*` earns `Π̃(K*, K*) − f` in its first period, after which the incumbent exits and the
entrant earns `Π̃(K*, 0) − f` forever: `δ[Π̃(K*, 0) − f] + δ²[Π̃(K*, 0) − f] + ⋯ =
δ[Π̃(K*, 0) − f]/(1 − δ)`; the entrant is indifferent iff
`[Π̃(K*, K*) − f] + (δ/(1 − δ))[Π̃(K*, 0) − f] = 0`. -/
theorem eq_8_6 (Pt : ℝ → ℝ → ℝ) {δ f : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (Kst : ℝ) :
    ∑' s : ℕ, δ ^ (s + 1) * (Pt Kst 0 - f) = δ * (Pt Kst 0 - f) / (1 - δ) ∧
    (∑' s : ℕ, δ ^ s * (if s = 0 then Pt Kst Kst - f else Pt Kst 0 - f) = 0 ↔
      (Pt Kst Kst - f) + δ / (1 - δ) * (Pt Kst 0 - f) = 0) := by
  refine ⟨?_, by rw [mt_tsum h0 h1]⟩
  have : ∑' s : ℕ, δ ^ (s + 1) * (Pt Kst 0 - f) = δ * (Pt Kst 0 - f) * ∑' s : ℕ, δ ^ s := by
    rw [← tsum_mul_left]
    congr 1
    ext s
    ring
  rw [this, tsum_geometric_of_lt_one h0 h1]
  field_simp

/-- **Claim** (Tirole, §8.6.1.1, p. 341). Short commitments (`δ → 1⁻`): if `K*(δ)` satisfies
(8.6) for `δ` near 1 and the first-period duopoly loss `Π̃(K*, K*) − f` stays bounded, the
monopolist's per-period profit `Π̃(K*, 0) − f` tends to 0; it is positive whenever
`Π̃(K*, K*) − f < 0` (`claim_8_6_e_loss`). -/
theorem claim_8_6_f (Pt : ℝ → ℝ → ℝ) (Kst : ℝ → ℝ) {f B δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (h86 : ∀ δ, δ₀ < δ → δ < 1 → 0 < δ →
      (Pt (Kst δ) (Kst δ) - f) + δ / (1 - δ) * (Pt (Kst δ) 0 - f) = 0)
    (hB : ∀ δ, δ₀ < δ → δ < 1 → |Pt (Kst δ) (Kst δ) - f| ≤ B) :
    Tendsto (fun δ => Pt (Kst δ) 0 - f) (𝓝[<] 1) (𝓝 0) ∧
    ∀ δ, δ₀ < δ → δ < 1 → 0 < δ → Pt (Kst δ) (Kst δ) - f < 0 → 0 < Pt (Kst δ) 0 - f := by
  have hsol : ∀ δ, δ₀ < δ → δ < 1 → 0 < δ →
      Pt (Kst δ) 0 - f = -((1 - δ) / δ) * (Pt (Kst δ) (Kst δ) - f) := by
    intro δ ha hb hc
    have h := h86 δ ha hb hc
    have h1 : 1 - δ ≠ 0 := by linarith
    field_simp at h ⊢
    linarith
  refine ⟨?_, fun δ ha hb hc hneg => ?_⟩
  · refine squeeze_zero_norm' (a := fun δ => (1 - δ) / δ * B) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (max_lt hδ₀ (by norm_num : (0 : ℝ) < 1))] with δ hδ
      have ha : δ₀ < δ := lt_of_le_of_lt (le_max_left _ _) hδ.1
      have hc : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ.1
      rw [hsol δ ha hδ.2 hc, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith [hδ.2]) hc.le)]
      exact mul_le_mul_of_nonneg_left (hB δ ha hδ.2) (div_nonneg (by linarith [hδ.2]) hc.le)
    · have hc : ContinuousAt (fun δ : ℝ => (1 - δ) / δ * B) 1 :=
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id (by norm_num)).mul
          continuousAt_const
      have := hc.tendsto
      simp only [sub_self, zero_div, zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  · rw [hsol δ ha hb hc]
    have : 0 < (1 - δ) / δ := div_pos (by linarith) hc
    nlinarith

/-- The Markov reaction function of Figure 8.16: `R(Kⱼ) = K*` if `Kⱼ < K*` (enter, or stay, at
`K*`), `R(Kⱼ) = 0` if `Kⱼ ≥ K*` (stay out). -/
noncomputable def mtReaction (Kst Kj : ℝ) : ℝ := if Kj < Kst then Kst else 0

/-- **Figure 8.16** (Tirole, §8.6.1.1, p. 341). For `K* ≥ 0` the reaction function `mtReaction`
equals `K*` below `K*` and `0` from `K*` on, so it is nonincreasing: against `K*` a firm stays
out, against `0` it picks `K*` (the dashed level `Kᵐ` is the monopoly capacity). -/
theorem figure_8_16 {Kst : ℝ} (hK : 0 ≤ Kst) :
    (∀ Kj, Kj < Kst → mtReaction Kst Kj = Kst) ∧ (∀ Kj, Kst ≤ Kj → mtReaction Kst Kj = 0) ∧
    Antitone (mtReaction Kst) ∧ (0 < Kst → mtReaction Kst 0 = Kst) ∧
    mtReaction Kst Kst = 0 := by
  have h1 : ∀ Kj, Kj < Kst → mtReaction Kst Kj = Kst := fun Kj h => by
    simp only [mtReaction, h, ↓reduceIte]
  have h2 : ∀ Kj, Kst ≤ Kj → mtReaction Kst Kj = 0 := fun Kj h => by
    simp only [mtReaction, not_lt.mpr h, ↓reduceIte]
  refine ⟨h1, h2, fun x y hxy => ?_, fun h => h1 0 h, h2 Kst le_rfl⟩
  rcases lt_or_ge y Kst with hy | hy
  · rw [h1 y hy, h1 x (lt_of_le_of_lt hxy hy)]
  · rw [h2 y hy]
    rcases lt_or_ge x Kst with hx | hx
    · rw [h1 x hx]; exact hK
    · rw [h2 x hx]

/-- The entry-deterring capacity in the linear instance `P(Q) = 1 − Q`, `c = c₀ = 0`:
`K*(δ) = (1 + √(1 − 4(2 − δ)f))/(2(2 − δ))`. -/
noncomputable def mtKst (f δ : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * (2 - δ) * f)) / (2 * (2 - δ))

/-- **Claim** (Tirole, §8.6.1.1, p. 341), linear instance `P(Q) = 1 − Q`, `c = c₀ = 0`, so
`Π̃(Kᵢ, Kⱼ) = Kᵢ(1 − Kᵢ − Kⱼ)`, `Π̃ᵐ = 1/4` at `Kᵐ = 1/2`, and `1/8 < f < 1/4` (so
`f < Π̃ᵐ < 2f`). For `δ ∈ [2 − 1/(4f), 1)` (a nonempty interval of positive `δ`) `K*(δ)` solves
(8.6); as `δ → 1⁻`, `K*(δ) → (1 + √(1 − 4f))/2 > Kᵐ` and the monopolist's profit
`Π̃(K*, 0) − f → 0`; and `K*(δ) > Kᵐ` for `δ` near 1. -/
theorem claim_8_6_f_instance {f : ℝ} (hf1 : 1 / 8 < f) (hf2 : f < 1 / 4) :
    (∀ K : ℝ, K * ((1 - K) - 0 - 0) ≤ 1 / 4) ∧ (1 / 2 : ℝ) * ((1 - 1 / 2) - 0 - 0) = 1 / 4 ∧
    0 < 2 - 1 / (4 * f) ∧ 2 - 1 / (4 * f) < 1 ∧
    (∀ δ, 2 - 1 / (4 * f) ≤ δ → δ < 1 →
      (mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) (mtKst f δ) - f) +
        δ / (1 - δ) * (mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) 0 - f) = 0) ∧
    Tendsto (mtKst f) (𝓝[<] 1) (𝓝 ((1 + Real.sqrt (1 - 4 * f)) / 2)) ∧
    1 / 2 < (1 + Real.sqrt (1 - 4 * f)) / 2 ∧
    Tendsto (fun δ => mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) 0 - f) (𝓝[<] 1) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝[<] 1, 1 / 2 < mtKst f δ := by
  have hf0 : 0 < f := by linarith
  have hcont : ContinuousAt (mtKst f) 1 := by
    unfold mtKst
    refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
    exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
  have hlim : Tendsto (mtKst f) (𝓝[<] 1) (𝓝 ((1 + Real.sqrt (1 - 4 * f)) / 2)) := by
    have := hcont.tendsto
    rw [show mtKst f 1 = (1 + Real.sqrt (1 - 4 * f)) / 2 by
      rw [mtKst]; norm_num] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hsq : 0 < Real.sqrt (1 - 4 * f) := Real.sqrt_pos.mpr (by linarith)
  have hgt : 1 / 2 < (1 + Real.sqrt (1 - 4 * f)) / 2 := by linarith
  refine ⟨fun K => by nlinarith [sq_nonneg (2 * K - 1)], by norm_num, ?_, ?_, ?_, hlim, hgt,
    ?_, hlim.eventually (lt_mem_nhds hgt)⟩
  · rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  · have : 1 < 1 / (4 * f) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  · intro δ hδ hδ1
    have h2δ : 0 < 2 - δ := by linarith
    have hD : 0 ≤ 1 - 4 * (2 - δ) * f := by
      have : 2 - 1 / (4 * f) ≤ δ := hδ
      have h4 : (2 - δ) * (4 * f) ≤ 1 := by
        have := (sub_le_comm.mp this)
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      linarith
    have hs := Real.mul_self_sqrt hD
    set s := Real.sqrt (1 - 4 * (2 - δ) * f)
    have hK : (2 - δ) * mtKst f δ ^ 2 - mtKst f δ + f = 0 := by
      have hk : mtKst f δ = (1 + s) / (2 * (2 - δ)) := rfl
      rw [hk]
      field_simp
      linear_combination hs
    have h1 : 1 - δ ≠ 0 := by linarith
    rw [mtProfit, mtProfit]
    field_simp
    linear_combination (-1) * hK
  · have hc2 : ContinuousAt (fun δ => mtProfit (fun Q => 1 - Q) 0 0 (mtKst f δ) 0 - f) 1 := by
      unfold mtProfit
      fun_prop
    have := hc2.tendsto
    have hv : mtProfit (fun Q => 1 - Q) 0 0 (mtKst f 1) 0 - f = 0 := by
      have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - 4 * f by linarith)
      rw [mtProfit, show mtKst f 1 = (1 + Real.sqrt (1 - 4 * f)) / 2 by rw [mtKst]; norm_num]
      linear_combination (-1 / 4) * hs
    rw [hv] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this

/-! ## No fixed cost: the dynamics of Cournot competition (Maskin–Tirole), pp. 341–343 -/

/-- **Markov perfect equilibrium conditions** (Tirole, §8.6.1.1, p. 342, (8.7)–(8.9) and "similarly
for firm 2"). Firm `i`'s per-period profit is `Pᵢ(own capacity, rival capacity)`; `Vᵢ(Kⱼ)` is its
value when it reacts to the rival's locked capacity `Kⱼ`, `Wᵢ(Kᵢ)` its value when locked into
`Kᵢ` while the rival reacts. The reaction `Rᵢ(Kⱼ)` attains `Vᵢ(Kⱼ) = max_K{Pᵢ(K, Kⱼ) + δWᵢ(K)}`
and `Wᵢ(Kᵢ) = Pᵢ(Kᵢ, Rⱼ(Kᵢ)) + δVᵢ(Rⱼ(Kᵢ))`. -/
def IsCapMPE (P₁ P₂ : ℝ → ℝ → ℝ) (δ : ℝ) (R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ) : Prop :=
  (∀ K₂, V₁ K₂ = P₁ (R₁ K₂) K₂ + δ * W₁ (R₁ K₂)) ∧ (∀ K₂ K, P₁ K K₂ + δ * W₁ K ≤ V₁ K₂) ∧
  (∀ K₁, W₁ K₁ = P₁ K₁ (R₂ K₁) + δ * V₁ (R₂ K₁)) ∧
  (∀ K₁, V₂ K₁ = P₂ (R₂ K₁) K₁ + δ * W₂ (R₂ K₁)) ∧ (∀ K₁ K, P₂ K K₁ + δ * W₂ K ≤ V₂ K₁) ∧
  (∀ K₂, W₂ K₂ = P₂ K₂ (R₁ K₂) + δ * V₂ (R₁ K₂))

/-- **Equation (8.7)** (Tirole, §8.6.1.1, p. 342). `V¹(K₂) = max_K{Π¹(K, K₂) + δW¹(K)}`. -/
theorem eq_8_7 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ : ℝ) :
    IsGreatest (Set.range fun K => P₁ K K₂ + δ * W₁ K) (V₁ K₂) :=
  ⟨⟨R₁ K₂, (h.1 K₂).symm⟩, by rintro _ ⟨K, rfl⟩; exact h.2.1 K₂ K⟩

/-- **Equation (8.8)** (Tirole, §8.6.1.1, p. 342). `R₁(K₂)` maximises `Π¹(K, K₂) + δW¹(K)`. -/
theorem eq_8_8 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K : ℝ) :
    P₁ K K₂ + δ * W₁ K ≤ P₁ (R₁ K₂) K₂ + δ * W₁ (R₁ K₂) :=
  (h.1 K₂) ▸ h.2.1 K₂ K

/-- **Equation (8.9)** (Tirole, §8.6.1.1, p. 342), with firm 2's versions of (8.7)–(8.9):
`W¹(K₁) = Π¹(K₁, R₂(K₁)) + δV¹(R₂(K₁))`. -/
theorem eq_8_9 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) :
    (∀ K₁, W₁ K₁ = P₁ K₁ (R₂ K₁) + δ * V₁ (R₂ K₁)) ∧
    (∀ K₁, IsGreatest (Set.range fun K => P₂ K K₁ + δ * W₂ K) (V₂ K₁)) ∧
    (∀ K₁ K, P₂ K K₁ + δ * W₂ K ≤ P₂ (R₂ K₁) K₁ + δ * W₂ (R₂ K₁)) ∧
    ∀ K₂, W₂ K₂ = P₂ K₂ (R₁ K₂) + δ * V₂ (R₁ K₂) :=
  ⟨h.2.2.1, fun K₁ => ⟨⟨R₂ K₁, (h.2.2.2.1 K₁).symm⟩, by
    rintro _ ⟨K, rfl⟩; exact h.2.2.2.2.1 K₁ K⟩,
    fun K₁ K => (h.2.2.2.1 K₁) ▸ h.2.2.2.2.1 K₁ K, h.2.2.2.2.2⟩

/-- **Equations (8.10) and (8.11)** (Tirole, §8.6.1.1, p. 342). `R₁(K₂)` is a better response to
`K₂` than `R₁(K̃₂)`, and `R₁(K̃₂)` a better response to `K̃₂` than `R₁(K₂)`. -/
theorem eq_8_10 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K₂' : ℝ) :
    P₁ (R₁ K₂') K₂ + δ * W₁ (R₁ K₂') ≤ P₁ (R₁ K₂) K₂ + δ * W₁ (R₁ K₂) :=
  eq_8_8 h K₂ (R₁ K₂')

/-- **Equation (8.11)** (Tirole, §8.6.1.1, p. 342). -/
theorem eq_8_11 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K₂' : ℝ) :
    P₁ (R₁ K₂) K₂' + δ * W₁ (R₁ K₂) ≤ P₁ (R₁ K₂') K₂' + δ * W₁ (R₁ K₂') :=
  eq_8_8 h K₂' (R₁ K₂)

/-- **Equation (8.12)** (Tirole, §8.6.1.1, p. 342). Adding (8.10) and (8.11), the `W¹` terms
cancel: `Π¹(R₁(K₂), K₂) − Π¹(R₁(K̃₂), K₂) + Π¹(R₁(K̃₂), K̃₂) − Π¹(R₁(K₂), K̃₂) ≥ 0`. -/
theorem eq_8_12 {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (K₂ K₂' : ℝ) :
    0 ≤ P₁ (R₁ K₂) K₂ - P₁ (R₁ K₂') K₂ + P₁ (R₁ K₂') K₂' - P₁ (R₁ K₂) K₂' := by
  have h1 := eq_8_10 h K₂ K₂'
  have h2 := eq_8_11 h K₂ K₂'
  linarith

/-- **Equation (8.13)** (Tirole, §8.6.1.1, p. 342), the double-integral identity. If `P` has
partial derivative `P₂` in its second argument, `P₂` has partial derivative `P₁₂` in its first,
and `P₁₂` is jointly continuous, then the cross-difference of (8.12) is
`∫_{b'}^{b} ∫_{a'}^{a} P₁₂(x, y) dx dy`. -/
theorem eq_8_13_identity {P P₂ P₁₂ : ℝ → ℝ → ℝ}
    (hP₂ : ∀ x y, HasDerivAt (fun y => P x y) (P₂ x y) y)
    (hP₁₂ : ∀ x y, HasDerivAt (fun x => P₂ x y) (P₁₂ x y) x)
    (hc : Continuous (Function.uncurry P₁₂)) (a a' b b' : ℝ) :
    P a b - P a' b + P a' b' - P a b' = ∫ y in b'..b, ∫ x in a'..a, P₁₂ x y := by
  have hin : ∀ y, ∫ x in a'..a, P₁₂ x y = P₂ a y - P₂ a' y := by
    intro y
    have hcy : Continuous fun x => P₁₂ x y := hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP₁₂ x y)
      (hcy.intervalIntegrable _ _)
  have hcont : Continuous fun y => ∫ x in a'..a, P₁₂ x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => P₁₂ x y) (hc.comp continuous_swap) a' a
  have hd : ∀ y ∈ Set.uIcc b' b, HasDerivAt (fun y => P a y - P a' y)
      (∫ x in a'..a, P₁₂ x y) y := by
    intro y _
    rw [hin y]
    exact (hP₂ a y).sub (hP₂ a' y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  ring

/-- **Equation (8.13)** (Tirole, §8.6.1.1, p. 342). In a Markov perfect equilibrium, under the
hypotheses of `eq_8_13_identity`,
`∫_{K̃₂}^{K₂} ∫_{R₁(K̃₂)}^{R₁(K₂)} Π¹₁₂(x, y) dx dy ≥ 0`. -/
theorem eq_8_13 {P₁ P₂' : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂' δ R₁ R₂ V₁ W₁ V₂ W₂) {P₂ P₁₂ : ℝ → ℝ → ℝ}
    (hP₂ : ∀ x y, HasDerivAt (fun y => P₁ x y) (P₂ x y) y)
    (hP₁₂ : ∀ x y, HasDerivAt (fun x => P₂ x y) (P₁₂ x y) x)
    (hc : Continuous (Function.uncurry P₁₂)) (K₂ K₂' : ℝ) :
    0 ≤ ∫ y in K₂'..K₂, ∫ x in R₁ K₂'..R₁ K₂, P₁₂ x y := by
  rw [← eq_8_13_identity hP₂ hP₁₂ hc]
  exact eq_8_12 h K₂ K₂'

/-- **Claim** (Tirole, §8.6.1.1, p. 342), cross-difference form. If `Π¹` has strictly decreasing
differences (`Π¹(x', y') − Π¹(x, y') < Π¹(x', y) − Π¹(x, y)` for `x < x'`, `y < y'`), every
Markov perfect equilibrium reaction `R₁` is nonincreasing: `K̃₂ < K₂ → R₁(K₂) ≤ R₁(K̃₂)`. -/
theorem claim_8_6_g_crossDiff {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂)
    (hsub : ∀ x x' y y', x < x' → y < y' → P₁ x' y' - P₁ x y' < P₁ x' y - P₁ x y) :
    Antitone R₁ := by
  intro K₂' K₂ hle
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hc
    push Not at hc
    have h12 := eq_8_12 h K₂ K₂'
    have := hsub (R₁ K₂') (R₁ K₂) K₂' K₂ hc hlt
    linarith
  · rw [heq]

/-- **Claim** (Tirole, §8.6.1.1, p. 342). With `Π¹` as in `eq_8_13_identity` and `Π¹₁₂ < 0`,
the double integral (8.13) over a rectangle with `K₂ > K̃₂` and `R₁(K₂) > R₁(K̃₂)` would be
negative; hence Markov reaction curves are downward sloping: `R₁` is nonincreasing. -/
theorem claim_8_6_g {P₁ P₂' : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂' δ R₁ R₂ V₁ W₁ V₂ W₂) {P₂ P₁₂ : ℝ → ℝ → ℝ}
    (hP₂ : ∀ x y, HasDerivAt (fun y => P₁ x y) (P₂ x y) y)
    (hP₁₂ : ∀ x y, HasDerivAt (fun x => P₂ x y) (P₁₂ x y) x)
    (hc : Continuous (Function.uncurry P₁₂)) (hneg : ∀ x y, P₁₂ x y < 0) :
    Antitone R₁ := by
  intro K₂' K₂ hle
  rcases hle.lt_or_eq with hlt | heq
  · by_contra hcon
    push Not at hcon
    have h13 := eq_8_13 h hP₂ hP₁₂ hc K₂ K₂'
    have hin : ∀ y, 0 < -∫ x in R₁ K₂'..R₁ K₂, P₁₂ x y := by
      intro y
      rw [← intervalIntegral.integral_neg]
      have hcy : Continuous fun x => -P₁₂ x y :=
        (hc.comp (continuous_id.prodMk continuous_const)).neg
      exact intervalIntegral.intervalIntegral_pos_of_pos_on (hcy.intervalIntegrable _ _)
        (fun x _ => neg_pos.mpr (hneg x y)) hcon
    have hcont : Continuous fun y => -∫ x in R₁ K₂'..R₁ K₂, P₁₂ x y :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => P₁₂ x y) (hc.comp continuous_swap) _ _).neg
    have hout := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable K₂' K₂) (fun y _ => hin y) hlt
    rw [intervalIntegral.integral_neg] at hout
    linarith
  · rw [heq]

/-- The rival's locked capacity when firm 1 makes its `n`-th move (periods `0, 2, 4, …`), if firm 1
plays the capacity sequence `x` and firm 2 the Markov reaction `R₂`: `K₂` initially, then
`R₂(x(n − 1))`. -/
def capRival (R₂ : ℝ → ℝ) (K₂ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => K₂
  | n + 1 => R₂ (x n)

/-- Firm 1's two-period payoff from its `n`-th move, `Π¹(xₙ, yₙ) + δΠ¹(xₙ, R₂(xₙ))`. -/
def capStage (P₁ : ℝ → ℝ → ℝ) (δ : ℝ) (R₂ : ℝ → ℝ) (K₂ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  P₁ (x n) (capRival R₂ K₂ x n) + δ * P₁ (x n) (R₂ (x n))

/-- Unimprovability (Tirole, §8.6.1.1, p. 342): in a Markov perfect equilibrium, for every
capacity sequence `x` of firm 1 against `R₂`, `V¹(K₂) ≥ Σ_{n<N} δ^{2n}(stage n) + δ^{2N}V¹(y_N)`,
with equality along `xₙ = R₁(yₙ)`. -/
theorem capMPE_telescope {P₁ P₂ : ℝ → ℝ → ℝ} {δ : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (hδ : 0 ≤ δ) (K₂ : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n) +
        δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N) ≤ V₁ K₂ ∧
      ((∀ n, x n = R₁ (capRival R₂ K₂ x n)) →
        (∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n) +
          δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N) = V₁ K₂) := by
  have step : ∀ n, capStage P₁ δ R₂ K₂ x n + δ ^ 2 * V₁ (capRival R₂ K₂ x (n + 1)) ≤
      V₁ (capRival R₂ K₂ x n) ∧ (x n = R₁ (capRival R₂ K₂ x n) →
      capStage P₁ δ R₂ K₂ x n + δ ^ 2 * V₁ (capRival R₂ K₂ x (n + 1)) =
        V₁ (capRival R₂ K₂ x n)) := by
    intro n
    have hW := h.2.2.1 (x n)
    have e : capStage P₁ δ R₂ K₂ x n + δ ^ 2 * V₁ (capRival R₂ K₂ x (n + 1)) =
        P₁ (x n) (capRival R₂ K₂ x n) + δ * W₁ (x n) := by
      rw [capStage, hW, capRival]
      ring
    refine ⟨e ▸ h.2.1 _ _, fun hx => ?_⟩
    rw [e, hx, h.1]
  induction N with
  | zero => simp [capRival]
  | succ N ih =>
    have hp : 0 ≤ δ ^ (2 * N) := pow_nonneg hδ _
    have e2 : δ ^ (2 * (N + 1)) = δ ^ (2 * N) * δ ^ 2 := by ring
    rw [Finset.sum_range_succ, e2]
    refine ⟨?_, fun hx => ?_⟩
    · have := mul_le_mul_of_nonneg_left (step N).1 hp
      nlinarith [ih.1]
    · have := congrArg (fun z => δ ^ (2 * N) * z) ((step N).2 (hx N))
      linarith [ih.2 hx]

/-- Unimprovability implies optimality (Tirole, §8.6.1.1, p. 342). In a Markov perfect equilibrium
with `0 ≤ δ < 1` and `|V¹| ≤ B`, no capacity sequence of firm 1 against `R₂` whose discounted
payoff converges (to `S`) does better than `V¹(K₂)`, and following `R₁` attains `V¹(K₂)`. -/
theorem capMPE_optimal {P₁ P₂ : ℝ → ℝ → ℝ} {δ B : ℝ} {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ}
    (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hB : ∀ K, |V₁ K| ≤ B) (K₂ : ℝ) (x : ℕ → ℝ) :
    (∀ S, Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
      atTop (𝓝 S) → S ≤ V₁ K₂) ∧
    ((∀ n, x n = R₁ (capRival R₂ K₂ x n)) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
        atTop (𝓝 (V₁ K₂))) := by
  have hpow : Tendsto (fun N : ℕ => δ ^ (2 * N)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hδ 2)
      (pow_lt_one₀ hδ hδ1 (by norm_num))
    simpa [pow_mul] using this
  have hrem : Tendsto (fun N : ℕ => δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => δ ^ (2 * N) * B) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _)]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hδ _)
    · simpa using hpow.mul_const B
  refine ⟨fun S hS => ?_, fun hx => ?_⟩
  · have hS' := hS.add hrem
    rw [add_zero] at hS'
    exact le_of_tendsto' hS' fun N => (capMPE_telescope h hδ K₂ x N).1
  · have := (tendsto_const_nhds (x := V₁ K₂)).sub hrem
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    have := (capMPE_telescope h hδ K₂ x N).2 hx
    linarith

/-- An instance of the hypotheses of `capMPE_optimal`: zero profits and value functions. -/
theorem capMPE_zero_instance :
    IsCapMPE (fun _ _ => 0) (fun _ _ => 0) (1 / 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧ ∀ K : ℝ, |(fun _ : ℝ => (0 : ℝ)) K| ≤ 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (intros; norm_num)

/-! ### The quadratic example -/

/-- Quadratic profit `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)` (Tirole, §8.6.1.1, p. 342). -/
def cqProfit (d Ki Kj : ℝ) : ℝ := Ki * (d - Ki - Kj)

/-- The equation `δ²b⁴ + 2δb² − 2(1 + δ)b + 1 = 0`, equivalently `(1 + δb²)² = 2b(1 + δ)`, for
the slope `−b` of the linear Markov reaction function. -/
def cqQuartic (δ b : ℝ) : ℝ := δ ^ 2 * b ^ 4 + 2 * δ * b ^ 2 - 2 * (1 + δ) * b + 1

/-- The intercept `a = bd(1 + δ)/(1 + δb − δ²b²(1 − b))`. -/
noncomputable def cqA (d δ b : ℝ) : ℝ := b * d * (1 + δ) / (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b))

/-- Linear coefficient of `W`. -/
def cqW1 (d δ a b : ℝ) : ℝ := d - a + δ * a * b * (1 - b)

/-- Quadratic coefficient of `W`. -/
noncomputable def cqW2 (δ b : ℝ) : ℝ := -(1 - b) + δ * b ^ 3 / 2

/-- `β = 1 − δ·cqW2`, the curvature of `K ↦ Π¹(K, K₂) + δW(K)`. -/
noncomputable def cqBeta (δ b : ℝ) : ℝ := 1 - δ * cqW2 δ b

/-- Constant term of `W`. -/
noncomputable def cqW0 (δ a b : ℝ) : ℝ := δ * a ^ 2 * (cqBeta δ b - 1 + b / 2) / (1 - δ ^ 2)

/-- Constant term of `V`. -/
noncomputable def cqV0 (δ a b : ℝ) : ℝ := cqBeta δ b * a ^ 2 + δ * cqW0 δ a b

/-- `V(K) = V₀ − aK + (b/2)K²`. -/
noncomputable def cqV (δ a b K : ℝ) : ℝ := cqV0 δ a b - a * K + b / 2 * K ^ 2

/-- `W(K) = W₀ + w₁K + w₂K²`. -/
noncomputable def cqW (d δ a b K : ℝ) : ℝ := cqW0 δ a b + cqW1 d δ a b * K + cqW2 δ b * K ^ 2

/-- The linear Markov reaction function `R(K) = a − bK` together with the quadratic value
functions satisfies (8.7)–(8.9) for both firms, whenever `b > 0` solves the quartic, `a` solves
`a(1 + δb − δ²b²(1 − b)) = bd(1 + δ)` and `0 ≤ δ < 1`. -/
theorem cq_isCapMPE {d δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b)
    (hq : cqQuartic δ b = 0) (ha : a * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ)) :
    IsCapMPE (cqProfit d) (cqProfit d) δ (fun K => a - b * K) (fun K => a - b * K)
      (cqV δ a b) (cqW d δ a b) (cqV δ a b) (cqW d δ a b) := by
  have hβ : 2 * b * cqBeta δ b = 1 := by
    rw [cqBeta, cqW2]; rw [cqQuartic] at hq; linear_combination -hq
  have hab : b * (d + δ * cqW1 d δ a b) = a := by
    rw [cqW1]; linear_combination (-1) * ha
  have ha' : d + δ * cqW1 d δ a b = 2 * cqBeta δ b * a := by
    linear_combination (-(d + δ * cqW1 d δ a b)) * hβ + 2 * cqBeta δ b * hab
  have hβpos : 0 < cqBeta δ b := by nlinarith
  have hd2 : 1 - δ ^ 2 ≠ 0 := by nlinarith
  have hw0 : cqW0 δ a b = δ * (cqV0 δ a b - a ^ 2 + b * a ^ 2 / 2) := by
    rw [cqV0, cqW0]
    field_simp
    ring
  have hV : ∀ K₂, cqV δ a b K₂ = cqProfit d (a - b * K₂) K₂ + δ * cqW d δ a b (a - b * K₂) := by
    intro K₂
    simp only [cqV, cqProfit, cqW, cqV0]
    have e2 : δ * cqW2 δ b = 1 - cqBeta δ b := by rw [cqBeta]; ring
    linear_combination (b * K₂ ^ 2 / 2) * hβ - (a - b * K₂) * ha' - (a - b * K₂) ^ 2 * e2
  have hmax : ∀ K₂ K, cqProfit d K K₂ + δ * cqW d δ a b K ≤ cqV δ a b K₂ := by
    intro K₂ K
    have e2 : δ * cqW2 δ b = 1 - cqBeta δ b := by rw [cqBeta]; ring
    have key : cqV δ a b K₂ - (cqProfit d K K₂ + δ * cqW d δ a b K) =
        cqBeta δ b * (K - a + b * K₂) ^ 2 := by
      simp only [cqV, cqProfit, cqW, cqV0]
      linear_combination (-(b / 2) * K₂ ^ 2 - K * K₂ + a * K₂) * hβ - K * ha' - K ^ 2 * e2
    nlinarith [sq_nonneg (K - a + b * K₂)]
  have hW : ∀ K₁, cqW d δ a b K₁ = cqProfit d K₁ (a - b * K₁) + δ * cqV δ a b (a - b * K₁) := by
    intro K₁
    simp only [cqV, cqProfit, cqW, cqW1, cqW2]
    linear_combination hw0
  exact ⟨hV, hmax, hW, hV, hmax, hW⟩

/-- The quartic is strictly decreasing on `[0, 1/2]` for `0 ≤ δ < 1`. -/
theorem cqQuartic_strictAnti {δ b₁ b₂ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h0 : 0 ≤ b₁)
    (h12 : b₁ < b₂) (h2 : b₂ ≤ 1 / 2) : cqQuartic δ b₂ < cqQuartic δ b₁ := by
  have hfac : cqQuartic δ b₁ - cqQuartic δ b₂ = (b₂ - b₁) * (2 * (1 + δ) -
      δ ^ 2 * ((b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2)) - 2 * δ * (b₁ + b₂)) := by
    unfold cqQuartic; ring
  have hs : b₁ + b₂ ≤ 1 := by linarith
  have hsq : b₁ ^ 2 + b₂ ^ 2 ≤ 1 / 2 := by nlinarith
  have hprod : (b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2) ≤ 1 / 2 := by
    have := mul_le_mul hs hsq (by positivity) zero_le_one
    linarith
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have h3 : δ ^ 2 * ((b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2)) ≤ 1 / 2 := by
    have := mul_le_mul hδ2 hprod (by positivity [h0.trans h12.le]) zero_le_one
    linarith
  have h4 : 2 * δ * (b₁ + b₂) ≤ 2 * δ := by nlinarith
  have : 0 < (b₂ - b₁) * (2 * (1 + δ) - δ ^ 2 * ((b₁ + b₂) * (b₁ ^ 2 + b₂ ^ 2)) -
      2 * δ * (b₁ + b₂)) := mul_pos (by linarith) (by linarith)
  linarith

/-- The slope equation has a unique root `b ∈ (0, 1/2]` for `0 ≤ δ < 1`. -/
theorem cq_root {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃! b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ cqQuartic δ b = 0 := by
  have hc : ContinuousOn (cqQuartic δ) (Set.Icc 0 (1 / 2)) := by
    unfold cqQuartic; fun_prop
  have h0 : cqQuartic δ 0 = 1 := by unfold cqQuartic; ring
  have hh : cqQuartic δ (1 / 2) ≤ 0 := by unfold cqQuartic; nlinarith
  obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc (cqQuartic δ (1 / 2)) (cqQuartic δ 0) by
      rw [h0]; exact ⟨hh, by norm_num⟩)
  have hbpos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hb; norm_num at hb
  refine ⟨b, ⟨hbpos, hb1, hb⟩, fun b' ⟨hb'0, hb'1, hb'⟩ => ?_⟩
  rcases lt_trichotomy b' b with h | h | h
  · have := cqQuartic_strictAnti hδ0 hδ1 hb'0.le h hb1; linarith
  · exact h
  · have := cqQuartic_strictAnti hδ0 hδ1 hbpos.le h hb'1; linarith

/-- The denominator `1 + δb − δ²b²(1 − b)` is positive for `0 ≤ δ < 1`, `0 < b ≤ 1/2`. -/
theorem cq_den_pos {δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) (hb1 : b ≤ 1 / 2) :
    0 < 1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b) := by
  have h1 : δ ^ 2 * b ^ 2 * (1 - b) ≤ 1 / 4 := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have hb2 : b ^ 2 * (1 - b) ≤ 1 / 4 := by nlinarith
    have := mul_le_mul hδ2 hb2 (by nlinarith) zero_le_one
    linarith
  nlinarith

/-- **Claim** (Tirole, §8.6.1.1, p. 342), the linear solution for `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`. For
`0 ≤ δ < 1` let `b` be the unique root in `(0, 1/2]` of `δ²b⁴ + 2δb² − 2(1 + δ)b + 1 = 0` and
`a = bd(1 + δ)/(1 + δb − δ²b²(1 − b))`: then `R₁ = R₂ = R`, `R(K) = a − bK`, with the quadratic
value functions `cqV`, `cqW`, is a Markov perfect equilibrium ((8.7)–(8.9)). The slope `−b` lies in
`[−1/2, 0)` and, for `d > 0`, the intercept `a` in `(0, d]` (footnote 79's class). -/
theorem claim_8_6_h {d δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ b : ℝ, (0 < b ∧ b ≤ 1 / 2 ∧ cqQuartic δ b = 0) ∧
      IsCapMPE (cqProfit d) (cqProfit d) δ (fun K => cqA d δ b - b * K)
        (fun K => cqA d δ b - b * K) (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b)
        (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b) ∧
      -(1 / 2) ≤ -b ∧ -b < 0 ∧ (0 < d → 0 < cqA d δ b ∧ cqA d δ b ≤ d) := by
  obtain ⟨b, ⟨hb0, hb1, hq⟩, -⟩ := cq_root hδ0 hδ1
  have hD := cq_den_pos hδ0 hδ1 hb0 hb1
  have ha : cqA d δ b * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [cqA, div_mul_cancel₀ _ hD.ne']
  refine ⟨b, ⟨hb0, hb1, hq⟩, cq_isCapMPE hδ0 hδ1 hb0 hq ha, by linarith, by linarith,
    fun hd => ⟨div_pos (by positivity) hD, ?_⟩⟩
  rw [cqA, div_le_iff₀ hD]
  have h1 : δ ^ 2 * b ^ 2 * (1 - b) ≤ 1 / 4 := by
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have hb2 : b ^ 2 * (1 - b) ≤ 1 / 4 := by nlinarith
    have := mul_le_mul hδ2 hb2 (by nlinarith) zero_le_one
    linarith
  nlinarith

/-- Iterating `K ↦ a − bK`: `Rⁿ(K₀) − a/(1 + b) = (−b)ⁿ(K₀ − a/(1 + b))`. -/
theorem cq_iterate {a b : ℝ} (hb : 1 + b ≠ 0) (K₀ : ℝ) (n : ℕ) :
    (fun K => a - b * K)^[n] K₀ - a / (1 + b) = (-b) ^ n * (K₀ - a / (1 + b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have e : a - b * (fun K => a - b * K)^[n] K₀ - a / (1 + b) =
        -b * ((fun K => a - b * K)^[n] K₀ - a / (1 + b)) := by
      field_simp
      ring
    rw [e, ih]
    ring

/-- Dynamic stability: for `|b| < 1` the capacities `Rⁿ(K₀)` converge to the steady state
`a/(1 + b)` from any initial capacity. -/
theorem cq_stable {a b : ℝ} (hb : |b| < 1) (K₀ : ℝ) :
    Tendsto (fun n => (fun K => a - b * K)^[n] K₀) atTop (𝓝 (a / (1 + b))) := by
  have hb1 : 1 + b ≠ 0 := by
    intro h
    have : b = -1 := by linarith
    rw [this] at hb
    norm_num at hb
  have hp : Tendsto (fun n : ℕ => (-b) ^ n * (K₀ - a / (1 + b))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := -b) (by rwa [abs_neg])).mul_const
      (K₀ - a / (1 + b))
    simpa using this
  have := hp.const_add (a / (1 + b))
  rw [add_zero] at this
  refine this.congr fun n => ?_
  have := cq_iterate (a := a) hb1 K₀ n
  linarith

/-- **Claim** (Tirole, §8.6.1.1, p. 343), the myopic case `δ = 0`. The slope equation gives
`b = 1/2`, so `a = d/2` and `R(K) = d/2 − K/2`, the static reaction function: it maximises
`K̃(d − K − K̃)` over `K̃` (Ch 5's `IsBestResp`). The tâtonnement `Kₙ₊₁ = R(Kₙ)` converges from
any initial capacity to the steady state `d/3`, the Cournot allocation `C` (a Nash equilibrium,
Ch 5's `IsNashPair`). -/
theorem claim_8_6_i (d : ℝ) :
    (∀ b, cqQuartic 0 b = 0 ↔ b = 1 / 2) ∧ cqA d 0 (1 / 2) = d / 2 ∧
    (∀ K, ShortRunPriceCompetition.IsBestResp (cqProfit d) K (d / 2 - K / 2)) ∧
    (d / 2) / (1 + 1 / 2) = d / 3 ∧
    ShortRunPriceCompetition.IsNashPair (cqProfit d) (cqProfit d) (d / 3) (d / 3) ∧
    ∀ K₀, Tendsto (fun n => (fun K => d / 2 - 1 / 2 * K)^[n] K₀) atTop (𝓝 (d / 3)) := by
  refine ⟨fun b => ⟨fun h => ?_, fun h => ?_⟩, ?_, fun K K' => ?_, by ring, ⟨fun K' => ?_,
    fun K' => ?_⟩, fun K₀ => ?_⟩
  · unfold cqQuartic at h; linarith
  · rw [h]; unfold cqQuartic; ring
  · rw [cqA]; ring
  · unfold cqProfit; nlinarith [sq_nonneg (K' - (d / 2 - K / 2))]
  · unfold cqProfit; nlinarith [sq_nonneg (K' - d / 3)]
  · unfold cqProfit; nlinarith [sq_nonneg (K' - d / 3)]
  · have := cq_stable (a := d / 2) (b := 1 / 2) (by norm_num [abs_of_pos]) K₀
    rwa [show d / 2 / (1 + 1 / 2) = d / 3 by ring] at this

/-- The steady state of the linear equilibrium is `a/(1 + b) = d/(3 − δb)` (using the slope
equation). -/
theorem cq_steady {d δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hq : cqQuartic δ b = 0) : cqA d δ b / (1 + b) = d / (3 - δ * b) := by
  have hD := cq_den_pos hδ0 hδ1 hb hb1
  have h3 : 0 < 3 - δ * b := by nlinarith
  have key : (1 + b) * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * (1 + δ) * (3 - δ * b) := by
    unfold cqQuartic at hq; linear_combination hq
  have ha : cqA d δ b * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [cqA, div_mul_cancel₀ _ hD.ne']
  rw [div_eq_div_iff (by linarith) h3.ne']
  have : b * (1 + δ) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination (1 + b) * ha - cqA d δ b * key

/-- **Claim** (Tirole, §8.6.1.1, p. 343). For the linear Markov perfect equilibrium of
`claim_8_6_h`: the steady state solves `K = a − bK`, i.e. `K = a/(1 + b) = d/(3 − δb)`; the
process is dynamically stable (capacities converge to it from any initial capacity); and for
`d > 0`, `δ > 0` the steady state strictly exceeds the Cournot level `d/3`. -/
theorem claim_8_6_j {d δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (hq : cqQuartic δ b = 0) :
    (∀ K, K = cqA d δ b - b * K ↔ K = cqA d δ b / (1 + b)) ∧
    cqA d δ b / (1 + b) = d / (3 - δ * b) ∧
    (∀ K₀, Tendsto (fun n => (fun K => cqA d δ b - b * K)^[n] K₀) atTop
      (𝓝 (cqA d δ b / (1 + b)))) ∧
    (0 < d → 0 < δ → d / 3 < cqA d δ b / (1 + b)) := by
  refine ⟨fun K => ?_, cq_steady hδ0 hδ1 hb hb1 hq,
    fun K₀ => cq_stable (by rw [abs_of_pos hb]; linarith) K₀, fun hd hδ => ?_⟩
  · rw [eq_div_iff (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [cq_steady hδ0 hδ1 hb hb1 hq]
    have : 0 < δ * b := mul_pos hδ hb
    have h3 : 0 < 3 - δ * b := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num) h3]
    nlinarith

/-- **Claim** (Tirole, §8.6.1.1, p. 343, "it can be shown"). As `δ` increases, the steady-state
symmetric capacity `a/(1 + b)` of the linear Markov perfect equilibrium strictly increases (away
from the Cournot level): for `0 ≤ δ₁ < δ₂ < 1` with roots `b₁, b₂ ∈ (0, 1/2]` of the slope
equation, `a₁/(1 + b₁) < a₂/(1 + b₂)` (`d > 0`). The proof writes the slope equation as
`(1 + ub)² = 2(b + u)`, `u = δb`, and shows `u` strictly increases. -/
theorem claim_8_6_j_mono {d δ₁ δ₂ b₁ b₂ : ℝ} (hd : 0 < d) (hδ0 : 0 ≤ δ₁) (h12 : δ₁ < δ₂)
    (hδ1 : δ₂ < 1) (hb₁ : 0 < b₁) (hb₁' : b₁ ≤ 1 / 2) (hq₁ : cqQuartic δ₁ b₁ = 0)
    (hb₂ : 0 < b₂) (hb₂' : b₂ ≤ 1 / 2) (hq₂ : cqQuartic δ₂ b₂ = 0) :
    cqA d δ₁ b₁ / (1 + b₁) < cqA d δ₂ b₂ / (1 + b₂) := by
  rw [cq_steady hδ0 (h12.trans hδ1) hb₁ hb₁' hq₁,
    cq_steady (hδ0.trans h12.le) hδ1 hb₂ hb₂' hq₂]
  have hu : δ₁ * b₁ < δ₂ * b₂ := by
    by_contra hcon
    push Not at hcon
    have hb21 : b₂ < b₁ := by
      by_contra h'
      push Not at h'
      have : δ₁ * b₁ < δ₂ * b₂ := by nlinarith
      linarith
    set u₁ := δ₁ * b₁ with hu₁
    set u₂ := δ₂ * b₂ with hu₂
    have hφ₁ : (1 + u₁ * b₁) ^ 2 - 2 * (b₁ + u₁) = 0 := by
      rw [hu₁]; unfold cqQuartic at hq₁; linear_combination hq₁
    have hφ₂ : (1 + u₂ * b₂) ^ 2 - 2 * (b₂ + u₂) = 0 := by
      rw [hu₂]; unfold cqQuartic at hq₂; linear_combination hq₂
    have hu₁h : u₁ < 1 / 2 := by rw [hu₁]; nlinarith
    have hu₂0 : 0 < u₂ := by rw [hu₂]; nlinarith
    set p := u₁ - u₂
    set m := b₁ - b₂
    have hp : 0 ≤ p := by linarith
    have hm : 0 < m := by linarith
    have hdiff : u₁ * b₁ - u₂ * b₂ = u₁ * m + b₂ * p := by ring
    have hle : u₁ * b₁ - u₂ * b₂ < m / 2 + p / 2 := by
      rw [hdiff]; nlinarith
    have hnn : 0 ≤ u₁ * b₁ - u₂ * b₂ := by rw [hdiff]; positivity
    have hsum : u₁ * b₁ + u₂ * b₂ ≤ 1 / 2 := by nlinarith
    have hprod : (u₁ * b₁ - u₂ * b₂) * (2 + u₂ * b₂ + u₁ * b₁) ≤
        (m / 2 + p / 2) * (5 / 2) := by
      have := mul_le_mul hle.le (show 2 + u₂ * b₂ + u₁ * b₁ ≤ 5 / 2 by linarith)
        (by positivity) (by positivity)
      linarith
    have : (1 + u₂ * b₂) ^ 2 - 2 * (b₂ + u₂) - ((1 + u₁ * b₁) ^ 2 - 2 * (b₁ + u₁)) =
        -((u₁ * b₁ - u₂ * b₂) * (2 + u₂ * b₂ + u₁ * b₁)) + 2 * m + 2 * p := by ring
    nlinarith
  have h1 : 0 < 3 - δ₂ * b₂ := by nlinarith
  rw [div_lt_div_iff₀ (by nlinarith) h1]
  nlinarith

/-- **Figure 8.17** (Tirole, §8.6.1.1, p. 343). For `0 < δ < 1` and `d > 0` the dynamic reaction
function `R(K) = a − bK` is flatter than the static one `Rˢ(K) = d/2 − K/2` (`0 < b < 1/2`), its
steady state `E` (`K = a/(1 + b)`) lies beyond the Cournot point `C` (`K = d/3`), and at `E` the
dynamic reaction exceeds the static one. -/
theorem figure_8_17 {d δ b : ℝ} (hd : 0 < d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : 0 < b)
    (hb1 : b ≤ 1 / 2) (hq : cqQuartic δ b = 0) :
    b < 1 / 2 ∧ d / 3 < cqA d δ b / (1 + b) ∧
    d / 2 - cqA d δ b / (1 + b) / 2 < cqA d δ b - b * (cqA d δ b / (1 + b)) := by
  have hj := claim_8_6_j (d := d) hδ0.le hδ1 hb hb1 hq
  have hlt : d / 3 < cqA d δ b / (1 + b) := hj.2.2.2 hd hδ0
  refine ⟨?_, hlt, ?_⟩
  · rcases hb1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hq
      unfold cqQuartic at hq
      nlinarith
  · have hfix := (hj.1 (cqA d δ b / (1 + b))).mpr rfl
    rw [← hfix]
    linarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finite-horizon capacity games and optimality of the linear Markov equilibrium

Tirole, §8.6.1.1, p. 342 and footnote 79, for the quadratic profit `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)` of the
alternating-move capacity game (capacities in `ℝ`, as in `IsCapMPE`).

* `IsCapFHEqm`: the backward-induction (subgame-perfect) conditions of the finite-horizon game,
  indexed by the number `n` of periods left: `Vᵢ(n)`, `Wᵢ(n)`, `Rᵢ(n)` as in (8.7)–(8.9), with
  `Vᵢ(0) = Wᵢ(0) = 0`.
* `capFH d δ n`: the explicit backward induction, a linear reaction `Rₙ(K) = aₙ − bₙK` and
  quadratic value functions. `footnote_8_79`: it satisfies `IsCapFHEqm`, each `Rₙ(K₂)` is the
  unique maximiser, and for `n ≥ 1` the slope `−bₙ` lies in `[−1/2, 0)` and the intercept `aₙ`
  in `[0, d]`. `footnote_8_79_unique`: every finite-horizon solution is this one.
  `footnote_8_79_contraction`: the slope recursion `bₙ₊₂ = g(bₙ, bₙ₊₁)` is a contraction on
  `[0, 1/2]²` (Lipschitz constants `1/16` and `5/8`).
* `claim_8_6_h_limit`: as the horizon tends to infinity, `aₙ` and `bₙ` converge to the
  coefficients of the linear Markov perfect equilibrium of `claim_8_6_h`, so every finite-horizon
  reaction function converges pointwise to `R(K) = a − bK`, which satisfies (8.7)–(8.9).
* `capMPE_optimal_of_bddBelow`: unimprovability implies optimality when `V¹` is only bounded
  below (and bounded along the equilibrium path); `claim_8_6_h_optimal` applies it to the
  quadratic linear equilibrium, whose `V` is unbounded above on `ℝ`: no capacity sequence of
  firm 1 against `R` does better than `V(K₂)`, and following `R` attains it.

Departure (corrections file): footnote 79's "contraction mapping in the space of such functions"
is proved on the coefficients: the slope map is a contraction, and the intercept recursion is an
asymptotically contracting linear recursion; convergence is pointwise in `K`.
-/

namespace TIO.EntryAccommodationExit

open Filter Topology

/-! ## The finite-horizon game -/

/-- **Finite-horizon equilibrium conditions** (Tirole, §8.6.1.1, p. 342, footnote 79). With `n`
periods left, `Vᵢ(n)(Kⱼ)` is the value of firm `i` when it moves facing the rival's locked
capacity `Kⱼ`, `Wᵢ(n)(Kᵢ)` its value when it is locked into `Kᵢ` and the rival moves, and
`Rᵢ(n)` the reaction of firm `i` when it moves with `n` periods left. Backward induction:
`Vᵢ(0) = Wᵢ(0) = 0`; `Rᵢ(n + 1)(Kⱼ)` maximises `Πⁱ(K, Kⱼ) + δWᵢ(n)(K)` with value
`Vᵢ(n + 1)(Kⱼ)`; and `Wᵢ(n + 1)(Kᵢ) = Πⁱ(Kᵢ, Rⱼ(n + 1)(Kᵢ)) + δVᵢ(n)(Rⱼ(n + 1)(Kᵢ))`. -/
def IsCapFHEqm (P₁ P₂ : ℝ → ℝ → ℝ) (δ : ℝ) (R₁ R₂ V₁ W₁ V₂ W₂ : ℕ → ℝ → ℝ) : Prop :=
  V₁ 0 = 0 ∧ W₁ 0 = 0 ∧ V₂ 0 = 0 ∧ W₂ 0 = 0 ∧ ∀ n : ℕ,
    (∀ K₂, V₁ (n + 1) K₂ = P₁ (R₁ (n + 1) K₂) K₂ + δ * W₁ n (R₁ (n + 1) K₂)) ∧
    (∀ K₂ K, P₁ K K₂ + δ * W₁ n K ≤ V₁ (n + 1) K₂) ∧
    (∀ K₁, W₁ (n + 1) K₁ = P₁ K₁ (R₂ (n + 1) K₁) + δ * V₁ n (R₂ (n + 1) K₁)) ∧
    (∀ K₁, V₂ (n + 1) K₁ = P₂ (R₂ (n + 1) K₁) K₁ + δ * W₂ n (R₂ (n + 1) K₁)) ∧
    (∀ K₁ K, P₂ K K₁ + δ * W₂ n K ≤ V₂ (n + 1) K₁) ∧
    (∀ K₂, W₂ (n + 1) K₂ = P₂ K₂ (R₁ (n + 1) K₂) + δ * V₂ n (R₁ (n + 1) K₂))

/-- The coefficients of the backward induction with `n` periods left: reaction
`R(K) = a − bK`, `V(K) = v − aK + (b/2)K²`, `W(K) = u + w₁K + w₂K²`. -/
structure CapFHState where
  /-- Intercept of the reaction function. -/
  a : ℝ
  /-- Minus the slope of the reaction function. -/
  b : ℝ
  /-- Constant term of `V`. -/
  v : ℝ
  /-- Constant term of `W`. -/
  u : ℝ
  /-- Linear coefficient of `W`. -/
  w1 : ℝ
  /-- Quadratic coefficient of `W`. -/
  w2 : ℝ

/-- The reaction function `R(K) = a − bK` of a state. -/
def capFHR (s : CapFHState) (K : ℝ) : ℝ := s.a - s.b * K

/-- The mover's value `V(K) = v − aK + (b/2)K²` of a state. -/
noncomputable def capFHV (s : CapFHState) (K : ℝ) : ℝ := s.v - s.a * K + s.b / 2 * K ^ 2

/-- The locked firm's value `W(K) = u + w₁K + w₂K²` of a state. -/
def capFHW (s : CapFHState) (K : ℝ) : ℝ := s.u + s.w1 * K + s.w2 * K ^ 2

/-- The next state given the new reaction coefficients `a'`, `b'`. -/
noncomputable def capFHNext (d δ : ℝ) (s : CapFHState) (a' b' : ℝ) : CapFHState where
  a := a'
  b := b'
  v := (1 - δ * s.w2) * a' ^ 2 + δ * s.u
  u := δ * (s.v - s.a * a' + s.b / 2 * a' ^ 2)
  w1 := d - a' + δ * (s.a * b' - s.b * a' * b')
  w2 := -(1 - b') + δ * s.b * b' ^ 2 / 2

/-- One step of backward induction: from the coefficients with `n` periods left to those with
`n + 1` left. The mover maximises `K(d − K − Kⱼ) + δW(K)`, a concave quadratic when
`1 − δw₂ > 0`, with maximiser `(d + δw₁ − Kⱼ)/(2(1 − δw₂))`. -/
noncomputable def capFHStep (d δ : ℝ) (s : CapFHState) : CapFHState :=
  capFHNext d δ s ((d + δ * s.w1) / (2 * (1 - δ * s.w2))) (1 / (2 * (1 - δ * s.w2)))

/-- The backward induction with `n` periods left, starting from `V = W = 0`. -/
noncomputable def capFH (d δ : ℝ) : ℕ → CapFHState
  | 0 => ⟨0, 0, 0, 0, 0, 0⟩
  | n + 1 => capFHStep d δ (capFH d δ n)

theorem capFH_succ (d δ : ℝ) (n : ℕ) : capFH d δ (n + 1) = capFHStep d δ (capFH d δ n) := rfl

/-- The maximisation step: `V'(Kⱼ) − (Π(K, Kⱼ) + δW(K)) = (1 − δw₂)(K − R'(Kⱼ))²`. -/
theorem capFH_bellman_V {d δ : ℝ} (s : CapFHState) (hβ : 1 - δ * s.w2 ≠ 0) (Kj K : ℝ) :
    capFHV (capFHStep d δ s) Kj - (cqProfit d K Kj + δ * capFHW s K) =
      (1 - δ * s.w2) * (K - capFHR (capFHStep d δ s) Kj) ^ 2 := by
  simp only [capFHV, capFHW, capFHR, cqProfit, capFHStep, capFHNext]
  field_simp
  ring

/-- The locked firm's value: `W'(K) = Π(K, R'(K)) + δV(R'(K))`. -/
theorem capFH_bellman_W {d δ : ℝ} (s : CapFHState) (K : ℝ) :
    capFHW (capFHStep d δ s) K =
      cqProfit d K (capFHR (capFHStep d δ s) K) + δ * capFHV s (capFHR (capFHStep d δ s) K) := by
  simp only [capFHV, capFHW, capFHR, cqProfit, capFHStep, capFHNext]
  ring

/-- The bounds carried by the backward induction: `0 ≤ a ≤ d`, `0 ≤ b ≤ 1/2`, `−1 ≤ w₂ ≤ 0`. -/
def CapFHBounds (d : ℝ) (s : CapFHState) : Prop :=
  0 ≤ s.a ∧ s.a ≤ d ∧ 0 ≤ s.b ∧ s.b ≤ 1 / 2 ∧ -1 ≤ s.w2 ∧ s.w2 ≤ 0

/-- The arithmetic of one backward-induction step on the bounds (with `s`, `t` the coefficients
two and one steps back). -/
theorem capFH_bounds_real {d δ sa sb ta tb : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (sa0 : 0 ≤ sa) (sa1 : sa ≤ d) (sb0 : 0 ≤ sb) (sb1 : sb ≤ 1 / 2) (ta0 : 0 ≤ ta)
    (ta1 : ta ≤ d) (tb0 : 0 ≤ tb) (tb1 : tb ≤ 1 / 2) :
    1 ≤ 1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2) ∧
    1 / 4 ≤ 1 / (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ∧
    1 / (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ≤ 1 / 2 ∧
    0 ≤ (d + δ * (d - ta + δ * (sa * tb - sb * ta * tb))) /
      (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ∧
    (d + δ * (d - ta + δ * (sa * tb - sb * ta * tb))) /
      (2 * (1 - δ * (-(1 - tb) + δ * sb * tb ^ 2 / 2))) ≤ d := by
  have hδ2 : δ * δ ≤ 1 := by nlinarith
  have hstb : sb * tb ≤ 1 / 4 := by nlinarith
  have hw2 : -(1 - tb) + δ * sb * tb ^ 2 / 2 ≤ 0 := by
    have : δ * sb * tb ^ 2 / 2 ≤ 1 / 16 := by
      have hq : tb ^ 2 ≤ 1 / 4 := by nlinarith
      have : δ * sb ≤ 1 / 2 := by nlinarith
      have := mul_le_mul this hq (by positivity) (by norm_num)
      linarith
    linarith
  have hw2' : -1 ≤ -(1 - tb) + δ * sb * tb ^ 2 / 2 := by
    have : 0 ≤ δ * sb * tb ^ 2 / 2 := by positivity
    linarith
  set w2 := -(1 - tb) + δ * sb * tb ^ 2 / 2 with hw2def
  have hβ1 : 1 ≤ 1 - δ * w2 := by nlinarith
  have hβ2 : 1 - δ * w2 ≤ 2 := by nlinarith
  have hβ0 : 0 < 2 * (1 - δ * w2) := by linarith
  have hnum0 : 0 ≤ d + δ * (d - ta + δ * (sa * tb - sb * ta * tb)) := by
    have h1 : sb * ta * tb ≤ d / 4 := by
      have := mul_le_mul hstb ta1 ta0 (by norm_num)
      nlinarith
    have h2 : 0 ≤ sa * tb := mul_nonneg sa0 tb0
    have h3 : δ * δ * (sb * ta * tb) ≤ d / 4 := by
      have := mul_le_mul hδ2 h1 (by positivity) zero_le_one
      linarith
    have h4 : δ * ta ≤ d := by nlinarith
    nlinarith
  have hnum1 : d + δ * (d - ta + δ * (sa * tb - sb * ta * tb)) ≤ 2 * (1 - δ * w2) * d := by
    rw [hw2def]
    have h1 : sa * tb ≤ d * tb := mul_le_mul_of_nonneg_right sa1 tb0
    have h4 : 0 ≤ δ * ta := mul_nonneg hδ0 ta0
    have h6 : δ * δ * (d * (sb * tb ^ 2)) ≤ d / 8 := by
      have hs8 : sb * tb ^ 2 ≤ 1 / 8 := by nlinarith
      have := mul_le_mul hδ2 (show d * (sb * tb ^ 2) ≤ d / 8 by nlinarith) (by positivity)
        zero_le_one
      linarith
    have h7 : 0 ≤ δ * δ * (sb * ta * tb) := by positivity
    have h8 : δ * δ * (sa * tb) ≤ δ * δ * (d * tb) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : δ * δ * (d * tb) ≤ d / 2 := by
      have := mul_le_mul hδ2 (show d * tb ≤ d / 2 by nlinarith) (by positivity) zero_le_one
      linarith
    have h10 : δ * (d * tb) ≤ δ * (d / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ0
    linarith
  refine ⟨hβ1, ?_, ?_, div_nonneg hnum0 hβ0.le, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hβ0]; linarith
  · rw [div_le_div_iff₀ hβ0 (by norm_num)]; linarith
  · rw [div_le_iff₀ hβ0]; linarith

theorem capFH_bounds_step {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {s : CapFHState}
    (hs : CapFHBounds d s) (ht : CapFHBounds d (capFHStep d δ s)) :
    CapFHBounds d (capFHStep d δ (capFHStep d δ s)) ∧
      1 / 4 ≤ (capFHStep d δ (capFHStep d δ s)).b := by
  obtain ⟨sa0, sa1, sb0, sb1, -, -⟩ := hs
  obtain ⟨ta0, ta1, tb0, tb1, -, -⟩ := ht
  have hw2 : (capFHStep d δ s).w2 = -(1 - (capFHStep d δ s).b) +
      δ * s.b * (capFHStep d δ s).b ^ 2 / 2 := rfl
  have hw1 : (capFHStep d δ s).w1 = d - (capFHStep d δ s).a + δ * (s.a * (capFHStep d δ s).b -
      s.b * (capFHStep d δ s).a * (capFHStep d δ s).b) := rfl
  have hb' : (capFHStep d δ (capFHStep d δ s)).b =
      1 / (2 * (1 - δ * (capFHStep d δ s).w2)) := rfl
  have ha' : (capFHStep d δ (capFHStep d δ s)).a =
      (d + δ * (capFHStep d δ s).w1) / (2 * (1 - δ * (capFHStep d δ s).w2)) := rfl
  have hw2' : (capFHStep d δ (capFHStep d δ s)).w2 =
      -(1 - (capFHStep d δ (capFHStep d δ s)).b) +
        δ * (capFHStep d δ s).b * (capFHStep d δ (capFHStep d δ s)).b ^ 2 / 2 := rfl
  rw [hw2] at hb' ha'
  rw [hw1] at ha'
  unfold CapFHBounds
  generalize (capFHStep d δ (capFHStep d δ s)).b = B at hb' hw2' ⊢
  generalize (capFHStep d δ (capFHStep d δ s)).a = A at ha' ⊢
  generalize (capFHStep d δ (capFHStep d δ s)).w2 = W at hw2' ⊢
  generalize (capFHStep d δ s).a = ta at ta0 ta1 hb' ha'
  generalize (capFHStep d δ s).b = tb at tb0 tb1 hb' ha' hw2'
  obtain ⟨-, h1, h2, h3, h4⟩ := capFH_bounds_real hd hδ0 hδ1 sa0 sa1 sb0 sb1 ta0 ta1 tb0 tb1
  rw [← hb'] at h1 h2
  rw [← ha'] at h3 h4
  refine ⟨⟨h3, h4, by linarith, h2, ?_, ?_⟩, h1⟩
  · rw [hw2']
    have : 0 ≤ δ * tb * B ^ 2 / 2 := by positivity
    linarith
  · rw [hw2']
    have : δ * tb * B ^ 2 / 2 ≤ 1 / 16 := by
      have hq : B ^ 2 ≤ 1 / 4 := by nlinarith
      have : δ * tb ≤ 1 / 2 := by nlinarith
      have := mul_le_mul this hq (by positivity) (by norm_num)
      linarith
    linarith

/-- The backward induction stays in the class of footnote 79: for every number of periods left,
`0 ≤ aₙ ≤ d`, `0 ≤ bₙ ≤ 1/2`, `−1 ≤ w₂ ≤ 0`, and `bₙ ≥ 1/4` once `n ≥ 1`. -/
theorem capFH_bounds {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    CapFHBounds d (capFH d δ n) ∧ CapFHBounds d (capFH d δ (n + 1)) ∧
      1 / 4 ≤ (capFH d δ (n + 1)).b := by
  induction n with
  | zero =>
    have h1 : capFH d δ 1 = capFHStep d δ ⟨0, 0, 0, 0, 0, 0⟩ := rfl
    have h0 : capFH d δ 0 = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
    rw [h0]
    refine ⟨⟨le_rfl, hd, le_rfl, by norm_num, by norm_num, le_rfl⟩, ?_, ?_⟩
    · rw [h1]
      simp only [CapFHBounds, capFHStep, capFHNext]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · rw [h1]; simp only [capFHStep, capFHNext]; norm_num
  | succ n ih =>
    obtain ⟨h0, h1, -⟩ := ih
    have := capFH_bounds_step hd hδ0 hδ1 (s := capFH d δ n) h0 h1
    exact ⟨h1, this⟩

/-! ## Footnote 79: the finite-horizon solution -/

/-- **Footnote 79** (Tirole, p. 342). For `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`, `d ≥ 0`, `0 ≤ δ < 1`, the
backward induction `capFH` gives a solution of the finite-horizon game in which both firms use
the linear reaction `Rₙ(K) = aₙ − bₙK` with `n` periods left; `Rₙ(Kⱼ)` is the unique maximiser of
`Π(K, Kⱼ) + δWₙ₋₁(K)`; and for `n ≥ 1` the slope `−bₙ` lies in `[−1/2, 0)` and the intercept
`aₙ` in `[0, d]` ("linear reaction functions with slopes between −1/2 and 0 and intercepts
between 0 and d"). -/
theorem footnote_8_79 {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsCapFHEqm (cqProfit d) (cqProfit d) δ (fun n => capFHR (capFH d δ n))
      (fun n => capFHR (capFH d δ n)) (fun n => capFHV (capFH d δ n))
      (fun n => capFHW (capFH d δ n)) (fun n => capFHV (capFH d δ n))
      (fun n => capFHW (capFH d δ n)) ∧
    (∀ n Kj K, cqProfit d K Kj + δ * capFHW (capFH d δ n) K = capFHV (capFH d δ (n + 1)) Kj →
      K = capFHR (capFH d δ (n + 1)) Kj) ∧
    ∀ n, 1 ≤ n → -(1 / 2) ≤ -(capFH d δ n).b ∧ -(capFH d δ n).b < 0 ∧
      0 ≤ (capFH d δ n).a ∧ (capFH d δ n).a ≤ d := by
  have hβ : ∀ n, 1 ≤ 1 - δ * (capFH d δ n).w2 := fun n => by
    obtain ⟨⟨-, -, -, -, h5, h6⟩, -⟩ := capFH_bounds hd hδ0 hδ1 n
    nlinarith
  have hV0 : capFHV (capFH d δ 0) = 0 := by funext K; simp [capFHV, capFH]
  have hW0 : capFHW (capFH d δ 0) = 0 := by funext K; simp [capFHW, capFH]
  have hE : ∀ n Kj, capFHV (capFH d δ (n + 1)) Kj = cqProfit d (capFHR (capFH d δ (n + 1)) Kj)
      Kj + δ * capFHW (capFH d δ n) (capFHR (capFH d δ (n + 1)) Kj) := by
    intro n Kj
    have := capFH_bellman_V (d := d) (δ := δ) (capFH d δ n) (by linarith [hβ n]) Kj
      (capFHR (capFH d δ (n + 1)) Kj)
    rw [capFH_succ] at this ⊢
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at this
    linarith
  have hM : ∀ n Kj K, cqProfit d K Kj + δ * capFHW (capFH d δ n) K ≤
      capFHV (capFH d δ (n + 1)) Kj := by
    intro n Kj K
    have := capFH_bellman_V (d := d) (δ := δ) (capFH d δ n) (by linarith [hβ n]) Kj K
    rw [capFH_succ]
    nlinarith [hβ n, sq_nonneg (K - capFHR (capFHStep d δ (capFH d δ n)) Kj)]
  have hW : ∀ n K, capFHW (capFH d δ (n + 1)) K = cqProfit d K (capFHR (capFH d δ (n + 1)) K) +
      δ * capFHV (capFH d δ n) (capFHR (capFH d δ (n + 1)) K) := fun n K => by
    rw [capFH_succ]; exact capFH_bellman_W _ K
  refine ⟨⟨hV0, hW0, hV0, hW0, fun n => ⟨hE n, hM n, hW n, hE n, hM n, hW n⟩⟩, ?_, ?_⟩
  · intro n Kj K hK
    have := capFH_bellman_V (d := d) (δ := δ) (capFH d δ n) (by linarith [hβ n]) Kj K
    rw [← capFH_succ, hK, sub_self] at this
    have h0 : (K - capFHR (capFH d δ (n + 1)) Kj) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · linarith [hβ n]
      · exact h
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨-, ⟨a0, a1, -, b1, -, -⟩, b0⟩ := capFH_bounds hd hδ0 hδ1 m
    exact ⟨by linarith, by linarith, a0, a1⟩

/-- One firm's step of the uniqueness argument: if `W' = Wₙ`, a reaction `R'` attaining the
maximum value `V'` equals `Rₙ₊₁`, and `V' = Vₙ₊₁`. -/
theorem capFH_step_unique {d δ : ℝ} {s : CapFHState} (hβ : 0 < 1 - δ * s.w2)
    {R' V' W' : ℝ → ℝ} (hW : W' = capFHW s)
    (hV : ∀ K₂, V' K₂ = cqProfit d (R' K₂) K₂ + δ * W' (R' K₂))
    (hmax : ∀ K₂ K, cqProfit d K K₂ + δ * W' K ≤ V' K₂) :
    R' = capFHR (capFHStep d δ s) ∧ V' = capFHV (capFHStep d δ s) := by
  subst hW
  have key : ∀ K₂, R' K₂ = capFHR (capFHStep d δ s) K₂ ∧ V' K₂ = capFHV (capFHStep d δ s) K₂ := by
    intro K₂
    have h1 := capFH_bellman_V (d := d) (δ := δ) s hβ.ne' K₂ (R' K₂)
    have h2 := capFH_bellman_V (d := d) (δ := δ) s hβ.ne' K₂ (capFHR (capFHStep d δ s) K₂)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h2
    have h3 := hmax K₂ (capFHR (capFHStep d δ s) K₂)
    have h4 := hV K₂
    have hsq : (R' K₂ - capFHR (capFHStep d δ s) K₂) ^ 2 = 0 := by
      have : 0 ≤ (R' K₂ - capFHR (capFHStep d δ s) K₂) ^ 2 := sq_nonneg _
      nlinarith
    have hR := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    refine ⟨by linarith, ?_⟩
    rw [hR] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
    linarith
  exact ⟨funext fun K₂ => (key K₂).1, funext fun K₂ => (key K₂).2⟩

/-- **Footnote 79** (Tirole, p. 342), uniqueness: every solution of the finite-horizon game
(`IsCapFHEqm`) for `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)` is the backward induction `capFH`: both firms' value
functions with `n` periods left are `capFHV`, `capFHW`, and both reactions are `capFHR`. -/
theorem footnote_8_79_unique {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {R₁ R₂ V₁ W₁ V₂ W₂ : ℕ → ℝ → ℝ}
    (h : IsCapFHEqm (cqProfit d) (cqProfit d) δ R₁ R₂ V₁ W₁ V₂ W₂) (n : ℕ) :
    V₁ n = capFHV (capFH d δ n) ∧ W₁ n = capFHW (capFH d δ n) ∧ V₂ n = capFHV (capFH d δ n) ∧
      W₂ n = capFHW (capFH d δ n) ∧ R₁ (n + 1) = capFHR (capFH d δ (n + 1)) ∧
      R₂ (n + 1) = capFHR (capFH d δ (n + 1)) := by
  obtain ⟨hV1, hW1, hV2, hW2, hs⟩ := h
  have hβ : ∀ n, 0 < 1 - δ * (capFH d δ n).w2 := fun n => by
    obtain ⟨⟨-, -, -, -, h5, h6⟩, -⟩ := capFH_bounds hd hδ0 hδ1 n
    nlinarith
  have stepR : ∀ m, W₁ m = capFHW (capFH d δ m) → W₂ m = capFHW (capFH d δ m) →
      R₁ (m + 1) = capFHR (capFH d δ (m + 1)) ∧ V₁ (m + 1) = capFHV (capFH d δ (m + 1)) ∧
      R₂ (m + 1) = capFHR (capFH d δ (m + 1)) ∧ V₂ (m + 1) = capFHV (capFH d δ (m + 1)) := by
    intro m h1 h2
    obtain ⟨e1, m1, -, e2, m2, -⟩ := hs m
    have u1 := capFH_step_unique (hβ m) h1 e1 m1
    have u2 := capFH_step_unique (hβ m) h2 e2 m2
    rw [capFH_succ]
    exact ⟨u1.1, u1.2, u2.1, u2.2⟩
  have main : ∀ m, V₁ m = capFHV (capFH d δ m) ∧ W₁ m = capFHW (capFH d δ m) ∧
      V₂ m = capFHV (capFH d δ m) ∧ W₂ m = capFHW (capFH d δ m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · funext K
          simp [hV1, hW1, hV2, hW2, capFHV, capFHW, capFH]
    | succ m ih =>
      obtain ⟨ihV1, ihW1, ihV2, ihW2⟩ := ih
      obtain ⟨r1, v1, r2, v2⟩ := stepR m ihW1 ihW2
      obtain ⟨-, -, w1, -, -, w2⟩ := hs m
      refine ⟨v1, funext fun K => ?_, v2, funext fun K => ?_⟩
      · rw [w1, r2, ihV1, capFH_succ, capFH_bellman_W]
      · rw [w2, r1, ihV2, capFH_succ, capFH_bellman_W]
  obtain ⟨a1, b1, a2, b2⟩ := main n
  obtain ⟨r1, -, r2, -⟩ := stepR n b1 b2
  exact ⟨a1, b1, a2, b2, r1, r2⟩

/-- The slope map of the backward induction: `bₙ₊₂ = g(bₙ, bₙ₊₁)` with
`g(x, y) = 1/(2(1 − δ(−(1 − y) + δxy²/2)))`. -/
noncomputable def capFHg (δ x y : ℝ) : ℝ := 1 / (2 * (1 - δ * (-(1 - y) + δ * x * y ^ 2 / 2)))

theorem capFH_b_rec (d δ : ℝ) (n : ℕ) :
    (capFH d δ (n + 2)).b = capFHg δ (capFH d δ n).b (capFH d δ (n + 1)).b := rfl

/-- **Footnote 79** (Tirole, p. 342), the contraction: on `[0, 1/2]²` the slope map satisfies
`|g(x, y) − g(x', y')| ≤ (5/8)|y − y'| + (1/16)|x − x'|`, so backward induction contracts the
slopes (factor `11/16`). -/
theorem footnote_8_79_contraction {δ x y x' y' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 2) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hx0' : 0 ≤ x') (hx1' : x' ≤ 1 / 2)
    (hy0' : 0 ≤ y') (hy1' : y' ≤ 1 / 2) :
    |capFHg δ x y - capFHg δ x' y'| ≤ 5 / 8 * |y - y'| + 1 / 16 * |x - x'| := by
  have hD := (capFH_bounds_real (d := 0) (sa := 0) (ta := 0) le_rfl hδ0 hδ1 le_rfl le_rfl hx0
    hx1 le_rfl le_rfl hy0 hy1).1
  have hD' := (capFH_bounds_real (d := 0) (sa := 0) (ta := 0) le_rfl hδ0 hδ1 le_rfl le_rfl hx0'
    hx1' le_rfl le_rfl hy0' hy1').1
  set D := 1 - δ * (-(1 - y) + δ * x * y ^ 2 / 2) with hDdef
  set D' := 1 - δ * (-(1 - y') + δ * x' * y' ^ 2 / 2) with hD'def
  have e1 : capFHg δ x y - capFHg δ x' y' = (D' - D) / (2 * (D * D')) := by
    simp only [capFHg, ← hDdef, ← hD'def]
    field_simp
  have e2 : D' - D = δ * (y - y') + δ ^ 2 / 2 * ((x - x') * y ^ 2 + x' * (y + y') * (y - y')) := by
    rw [hDdef, hD'def]; ring
  have hDD : 2 ≤ 2 * (D * D') := by nlinarith
  have p1 : |δ * (y - y')| ≤ |y - y'| := by
    rw [abs_mul, abs_of_nonneg hδ0]; exact mul_le_of_le_one_left (abs_nonneg _) hδ1.le
  have p2 : |(x - x') * y ^ 2| ≤ |x - x'| / 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    have : y ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [abs_nonneg (x - x')]
  have p3 : |x' * (y + y') * (y - y')| ≤ |y - y'| / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x' * (y + y'))]
    have : x' * (y + y') ≤ 1 / 2 := by nlinarith
    nlinarith [abs_nonneg (y - y')]
  have p4 : |δ ^ 2 / 2 * ((x - x') * y ^ 2 + x' * (y + y') * (y - y'))| ≤
      |(x - x') * y ^ 2 + x' * (y + y') * (y - y')| / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2)]
    have : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg ((x - x') * y ^ 2 + x' * (y + y') * (y - y'))]
  have p5 := abs_add_le ((x - x') * y ^ 2) (x' * (y + y') * (y - y'))
  have p6 := abs_add_le (δ * (y - y')) (δ ^ 2 / 2 * ((x - x') * y ^ 2 + x' * (y + y') * (y - y')))
  have hnum : |D' - D| ≤ 5 / 4 * |y - y'| + 1 / 8 * |x - x'| := by rw [e2]; linarith
  rw [e1, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (D * D'))]
  calc |D' - D| / (2 * (D * D')) ≤ |D' - D| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hDD
    _ ≤ _ := by linarith

/-- A nonnegative sequence with `eₙ₊₂ ≤ (5/8)eₙ₊₁ + (1/4)eₙ + εₙ` and `εₙ → 0` tends to `0`
(the weighted sum `eₙ₊₁ + (3/10)eₙ` contracts by `37/40` up to `εₙ`). -/
theorem capFH_tendsto_zero {e ε : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (hrec : ∀ n, e (n + 2) ≤ 5 / 8 * e (n + 1) + 1 / 4 * e n + ε n)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  set E : ℕ → ℝ := fun n => e (n + 1) + 3 / 10 * e n with hE
  have hE0 : ∀ n, 0 ≤ E n := fun n => by simp only [hE]; linarith [he n, he (n + 1)]
  have hErec : ∀ n, E (n + 1) ≤ 37 / 40 * E n + ε n := fun n => by
    simp only [hE]; linarith [hrec n, he n, he (n + 1)]
  have hEt : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hε) (η / 80) (by positivity)
    have hbound : ∀ k, E (N + k) ≤ η / 3 + (37 / 40) ^ k * E N := by
      intro k
      induction k with
      | zero => simp only [add_zero, pow_zero, one_mul]; linarith
      | succ k ih =>
        have h1 := hErec (N + k)
        have h2 : ε (N + k) < η / 80 := by
          have := hN (N + k) (by omega)
          rw [Real.dist_eq, sub_zero] at this
          exact (abs_lt.1 this).2
        rw [show N + (k + 1) = N + k + 1 by omega, pow_succ]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 37 / 40 by norm_num) k, hE0 N]
    have hgeo : Tendsto (fun k => (37 / 40 : ℝ) ^ k * E N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 37 / 40)
        (by norm_num)).mul_const (E N)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hgeo) (η / 3) (by positivity)
    refine ⟨N + K, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
    have h1 := hbound k
    have h2 := hK k (by omega)
    rw [Real.dist_eq, sub_zero] at h2 ⊢
    rw [abs_of_nonneg (hE0 _)]
    have := (abs_lt.1 h2).2
    linarith
  have : Tendsto (fun n => e (n + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n => he (n + 1)) (fun n => by simp only [hE]; linarith [he n]) hEt
  exact (tendsto_add_atTop_iff_nat 1).1 this

/-- **Claim** (Tirole, §8.6.1.1, p. 342, with footnote 79), the linear solution is the limit of
finite-horizon reaction functions. For `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`, `d ≥ 0`, `0 ≤ δ < 1`: with `b` the
root of `claim_8_6_h` and `a = cqA d δ b`, the finite-horizon slopes `bₙ` and intercepts `aₙ`
converge to `b` and `a`, so `Rₙ(K) → a − bK` for every `K`; the limit `R(K) = a − bK` is the Markov
perfect equilibrium reaction function ((8.7)–(8.9)). -/
theorem claim_8_6_h_limit {d δ : ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ b : ℝ, (0 < b ∧ b ≤ 1 / 2 ∧ cqQuartic δ b = 0) ∧
      Tendsto (fun n => (capFH d δ n).b) atTop (𝓝 b) ∧
      Tendsto (fun n => (capFH d δ n).a) atTop (𝓝 (cqA d δ b)) ∧
      (∀ K, Tendsto (fun n => capFHR (capFH d δ n) K) atTop (𝓝 (cqA d δ b - b * K))) ∧
      IsCapMPE (cqProfit d) (cqProfit d) δ (fun K => cqA d δ b - b * K)
        (fun K => cqA d δ b - b * K) (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b)
        (cqV δ (cqA d δ b) b) (cqW d δ (cqA d δ b) b) := by
  obtain ⟨b, ⟨hb0, hb1, hq⟩, hmpe, -⟩ := claim_8_6_h (d := d) hδ0 hδ1
  have hB : ∀ n, CapFHBounds d (capFH d δ n) := fun n => (capFH_bounds hd hδ0 hδ1 n).1
  have hfix : capFHg δ b b = b := by
    have hD := (capFH_bounds_real (d := 0) (sa := 0) (ta := 0) le_rfl hδ0 hδ1 le_rfl le_rfl
      hb0.le hb1 le_rfl le_rfl hb0.le hb1).1
    rw [capFHg, div_eq_iff (by linarith)]
    rw [cqQuartic] at hq
    linear_combination hq
  -- slopes
  have hbt : Tendsto (fun n => (capFH d δ n).b) atTop (𝓝 b) := by
    have h := capFH_tendsto_zero (e := fun n => |(capFH d δ n).b - b|) (ε := fun _ => 0)
      (fun n => abs_nonneg _) (fun n => ?_) tendsto_const_nhds
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using h
    obtain ⟨-, -, x0, x1, -, -⟩ := hB n
    obtain ⟨-, -, y0, y1, -, -⟩ := hB (n + 1)
    have := footnote_8_79_contraction hδ0 hδ1 x0 x1 y0 y1 hb0.le hb1 hb0.le hb1
    rw [← capFH_b_rec, hfix] at this
    linarith [abs_nonneg ((capFH d δ n).b - b)]
  -- intercepts
  set A := cqA d δ b with hAdef
  have hden := cq_den_pos hδ0 hδ1 hb0 hb1
  have hA : A * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [hAdef, cqA, div_mul_cancel₀ _ hden.ne']
  have hAfix : b * (d + δ * (d - A + δ * (A * b - b * A * b))) = A := by
    linear_combination (-1) * hA
  have ha_rec : ∀ n, (capFH d δ (n + 2)).a = (capFH d δ (n + 2)).b * (d + δ * (d -
      (capFH d δ (n + 1)).a + δ * ((capFH d δ n).a * (capFH d δ (n + 1)).b -
        (capFH d δ n).b * (capFH d δ (n + 1)).a * (capFH d δ (n + 1)).b))) := by
    intro n
    have e1 : (capFH d δ (n + 2)).a =
        (d + δ * (capFH d δ (n + 1)).w1) / (2 * (1 - δ * (capFH d δ (n + 1)).w2)) := rfl
    have e2 : (capFH d δ (n + 2)).b = 1 / (2 * (1 - δ * (capFH d δ (n + 1)).w2)) := rfl
    have e3 : (capFH d δ (n + 1)).w1 = d - (capFH d δ (n + 1)).a + δ * ((capFH d δ n).a *
        (capFH d δ (n + 1)).b - (capFH d δ n).b * (capFH d δ (n + 1)).a *
          (capFH d δ (n + 1)).b) := rfl
    rw [e1, e2, e3]
    ring
  set G : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 * (d + δ * (d - A + δ * (A * p.2.1 - p.1 * A * p.2.1)))
    with hGdef
  have hGc : Continuous G := by rw [hGdef]; fun_prop
  have hb1t : Tendsto (fun n => (capFH d δ (n + 1)).b) atTop (𝓝 b) :=
    hbt.comp (tendsto_add_atTop_nat 1)
  have hb2t : Tendsto (fun n => (capFH d δ (n + 2)).b) atTop (𝓝 b) :=
    hbt.comp (tendsto_add_atTop_nat 2)
  have hGt := (hGc.tendsto (b, b, b)).comp (hbt.prodMk_nhds (hb1t.prodMk_nhds hb2t))
  have hGb : G (b, b, b) = A := by rw [hGdef]; simp only; linear_combination hAfix
  rw [hGb] at hGt
  have hεt : Tendsto (fun n => |G ((capFH d δ n).b, (capFH d δ (n + 1)).b,
      (capFH d δ (n + 2)).b) - A|) atTop (𝓝 0) := by
    have := (hGt.sub_const A).abs
    simpa using this
  have hat : Tendsto (fun n => (capFH d δ n).a) atTop (𝓝 A) := by
    have h := capFH_tendsto_zero (e := fun n => |(capFH d δ n).a - A|)
      (ε := fun n => |G ((capFH d δ n).b, (capFH d δ (n + 1)).b, (capFH d δ (n + 2)).b) - A|)
      (fun n => abs_nonneg _) (fun n => ?_) hεt
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using h
    obtain ⟨-, -, x0, x1, -, -⟩ := hB n
    obtain ⟨-, -, y0, y1, -, -⟩ := hB (n + 1)
    obtain ⟨-, -, z0, z1, -, -⟩ := hB (n + 2)
    rw [ha_rec]
    generalize (capFH d δ n).b = x at x0 x1 ⊢
    generalize (capFH d δ (n + 1)).b = y at y0 y1 ⊢
    generalize (capFH d δ (n + 2)).b = z at z0 z1 ⊢
    generalize (capFH d δ n).a = p
    generalize (capFH d δ (n + 1)).a = q
    have e : z * (d + δ * (d - q + δ * (p * y - x * q * y))) - A =
        (-(z * δ * (1 + δ * x * y)) * (q - A) + z * δ ^ 2 * y * (p - A)) +
          (G (x, y, z) - A) := by
      rw [hGdef]; ring
    have c1 : 0 ≤ z * δ * (1 + δ * x * y) := by positivity
    have c2 : z * δ * (1 + δ * x * y) ≤ 5 / 8 := by
      have h1 : δ * x * y ≤ 1 / 4 := by
        have : x * y ≤ 1 / 4 := by nlinarith
        nlinarith
      have h2 : z * δ ≤ 1 / 2 := by nlinarith
      have := mul_le_mul h2 (show 1 + δ * x * y ≤ 5 / 4 by linarith) (by positivity)
        (by norm_num)
      linarith
    have c3 : 0 ≤ z * δ ^ 2 * y := by positivity
    have c4 : z * δ ^ 2 * y ≤ 1 / 4 := by
      have h1 : δ ^ 2 ≤ 1 := by nlinarith
      have h2 : z * δ ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    rw [e]
    have t1 := abs_add_le (-(z * δ * (1 + δ * x * y)) * (q - A) + z * δ ^ 2 * y * (p - A))
      (G (x, y, z) - A)
    have t2 := abs_add_le (-(z * δ * (1 + δ * x * y)) * (q - A)) (z * δ ^ 2 * y * (p - A))
    have t3 : |-(z * δ * (1 + δ * x * y)) * (q - A)| ≤ 5 / 8 * |q - A| := by
      rw [abs_mul, abs_neg, abs_of_nonneg c1]
      exact mul_le_mul_of_nonneg_right c2 (abs_nonneg _)
    have t4 : |z * δ ^ 2 * y * (p - A)| ≤ 1 / 4 * |p - A| := by
      rw [abs_mul, abs_of_nonneg c3]
      exact mul_le_mul_of_nonneg_right c4 (abs_nonneg _)
    linarith
  refine ⟨b, ⟨hb0, hb1, hq⟩, hbt, hat, fun K => ?_, hmpe⟩
  exact hat.sub (hbt.mul_const K)

/-! ## Optimality of the quadratic linear Markov perfect equilibrium -/

/-- Unimprovability implies optimality with `V¹` only bounded below (Tirole, §8.6.1.1, p. 342):
in a Markov perfect equilibrium with `0 ≤ δ < 1` and `V¹ ≥ m`, no capacity sequence of firm 1
against `R₂` whose discounted payoff converges does better than `V¹(K₂)`; following `R₁` attains
`V¹(K₂)` when `V¹` is bounded along the resulting path. -/
theorem capMPE_optimal_of_bddBelow {P₁ P₂ : ℝ → ℝ → ℝ} {δ m : ℝ}
    {R₁ R₂ V₁ W₁ V₂ W₂ : ℝ → ℝ} (h : IsCapMPE P₁ P₂ δ R₁ R₂ V₁ W₁ V₂ W₂) (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (hm : ∀ K, m ≤ V₁ K) (K₂ : ℝ) (x : ℕ → ℝ) :
    (∀ S, Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
      atTop (𝓝 S) → S ≤ V₁ K₂) ∧
    ((∀ n, x n = R₁ (capRival R₂ K₂ x n)) → (∃ M, ∀ N, |V₁ (capRival R₂ K₂ x N)| ≤ M) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) * capStage P₁ δ R₂ K₂ x n)
        atTop (𝓝 (V₁ K₂))) := by
  have hpow : Tendsto (fun N : ℕ => δ ^ (2 * N)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hδ 2)
      (pow_lt_one₀ hδ hδ1 (by norm_num))
    simpa [pow_mul] using this
  refine ⟨fun S hS => ?_, fun hx ⟨M, hM⟩ => ?_⟩
  · have hS' := hS.add (hpow.mul_const m)
    rw [zero_mul, add_zero] at hS'
    refine le_of_tendsto' hS' fun N => ?_
    have h1 := (capMPE_telescope h hδ K₂ x N).1
    have h2 : δ ^ (2 * N) * m ≤ δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N) :=
      mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hδ _)
    linarith
  · have hrem : Tendsto (fun N : ℕ => δ ^ (2 * N) * V₁ (capRival R₂ K₂ x N)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N => δ ^ (2 * N) * M) (fun N => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ _)]
        exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hδ _)
      · simpa using hpow.mul_const M
    have := (tendsto_const_nhds (x := V₁ K₂)).sub hrem
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    have := (capMPE_telescope h hδ K₂ x N).2 hx
    linarith

/-- **Claim** (Tirole, §8.6.1.1, p. 342), optimality of the quadratic linear Markov perfect
equilibrium (`claim_8_6_h`) against every capacity sequence, a nontrivial instance of
`capMPE_optimal_of_bddBelow` (its `V` is unbounded above on `ℝ`, so `capMPE_optimal` does not
apply). For `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`, `0 ≤ δ < 1`, `b ∈ (0, 1/2]` a root of the quartic and
`a = cqA d δ b`: against `R(K) = a − bK`, no capacity sequence of firm 1 with convergent
discounted payoff earns more than `V(K₂)`, and following `R` earns exactly `V(K₂)`. -/
theorem claim_8_6_h_optimal {d δ b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hb : 0 < b)
    (hb1 : b ≤ 1 / 2) (hq : cqQuartic δ b = 0) (K₂ : ℝ) (x : ℕ → ℝ) :
    (∀ S, Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) *
      capStage (cqProfit d) δ (fun K => cqA d δ b - b * K) K₂ x n) atTop (𝓝 S) →
        S ≤ cqV δ (cqA d δ b) b K₂) ∧
    ((∀ n, x n = cqA d δ b - b * capRival (fun K => cqA d δ b - b * K) K₂ x n) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, δ ^ (2 * n) *
        capStage (cqProfit d) δ (fun K => cqA d δ b - b * K) K₂ x n) atTop
          (𝓝 (cqV δ (cqA d δ b) b K₂))) := by
  set A := cqA d δ b with hAdef
  have hden := cq_den_pos hδ0 hδ1 hb hb1
  have hA : A * (1 + δ * b - δ ^ 2 * b ^ 2 * (1 - b)) = b * d * (1 + δ) := by
    rw [hAdef, cqA, div_mul_cancel₀ _ hden.ne']
  have h := cq_isCapMPE hδ0 hδ1 hb hq hA
  have hlow : ∀ K, cqV0 δ A b - A ^ 2 / (2 * b) ≤ cqV δ A b K := by
    intro K
    have h0 : 0 ≤ (b * K - A) ^ 2 / (2 * b) := by positivity
    have e : (b * K - A) ^ 2 / (2 * b) = b / 2 * K ^ 2 - A * K + A ^ 2 / (2 * b) := by
      field_simp
      ring
    rw [cqV]
    linarith
  have hopt := capMPE_optimal_of_bddBelow h hδ0 hδ1 hlow K₂ x
  refine ⟨hopt.1, fun hx => hopt.2 hx ?_⟩
  set c := A / (1 + b) with hc
  have hRc : ∀ K, A - b * K - c = -b * (K - c) := by
    intro K
    rw [hc]
    field_simp
    ring
  have hpath : ∀ N, |capRival (fun K => A - b * K) K₂ x N - c| ≤ |K₂ - c| := by
    intro N
    induction N with
    | zero => simp [capRival]
    | succ N ih =>
      have e : capRival (fun K => A - b * K) K₂ x (N + 1) - c =
          b ^ 2 * (capRival (fun K => A - b * K) K₂ x N - c) := by
        change A - b * x N - c = _
        rw [hx N, hRc, hRc]
        ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg b)]
      have : b ^ 2 ≤ 1 := by nlinarith
      calc b ^ 2 * |capRival (fun K => A - b * K) K₂ x N - c|
          ≤ 1 * |capRival (fun K => A - b * K) K₂ x N - c| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ ≤ |K₂ - c| := by rw [one_mul]; exact ih
  set M₀ := |c| + |K₂ - c|
  refine ⟨|cqV0 δ A b| + |A| * M₀ + b / 2 * M₀ ^ 2, fun N => ?_⟩
  set y := capRival (fun K => A - b * K) K₂ x N
  have hy : |y| ≤ M₀ := by
    have := abs_sub_abs_le_abs_sub y c
    linarith [hpath N]
  have hy2 : y ^ 2 ≤ M₀ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [cqV]
  have t1 := abs_add_le (cqV0 δ A b - A * y) (b / 2 * y ^ 2)
  have t2 := abs_sub (cqV0 δ A b) (A * y)
  have t3 : |A * y| ≤ |A| * M₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have t4 : |b / 2 * y ^ 2| ≤ b / 2 * M₀ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hy2 (by positivity)
  linarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Long-term capital-accumulation games

Tirole, §8.6.1.2, pp. 343–346 (Spence 1979; Fudenberg and Tirole 1983b).

* Investment paths (`IsInvestPath`): capital starts at 0, never falls, and grows at rate at most
  `Īᵢ`; ramp paths reach any steady-state level (`rampPath`, `rampPath_isInvestPath`).
* The limit `r → 0` (`claim_8_6_k`): if both capital stocks are constant from date `T` on and
  investment has stopped, the time-average payoff `r∫₀^∞[Πⁱ(K₁, K₂) − Iᵢ]e^{−rt}dt` tends to the
  steady-state profit `Πⁱ(K₁ˢˢ, K₂ˢˢ)`.
* Precommitment (open-loop) equilibria (`claim_8_6_l`): with payoff `Πⁱ(K₁ˢˢ, K₂ˢˢ)`, a profile
  of investment paths is a Nash equilibrium iff its steady state is a Nash equilibrium of the
  static game in capitals (Ch 5's `IsNashPair`); for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)` that is the Cournot
  point `C = (1/3, 1/3)` (§8.2's `claim_8_2_b`), reached by many distinct paths.
* Figure 8.18 (`figure_8_18`): steady-state reaction curves, `C`, the Stackelberg points
  `S₁ = (1/2, 1/4)`, `S₂ = (1/4, 1/2)` (§8.2's `claim_8_2_a`) and the investment-growth path.
* Elementary pieces of the Markov perfect equilibrium of Figure 8.19: the head-start condition
  for firm 1 to reach its Stackelberg level before firm 2 reaches its reaction curve when both
  invest at the same maximal rate (`claim_8_6_m_headstart`), and firm 1's preference for the
  status quo at a point past its reaction curve (`claim_8_6_n_status_quo`).

Departures (see the corrections file): investment rates are encoded by paths (monotone,
`Īᵢ`-Lipschitz, starting at 0); the limit game is the `r → 0` limit of `r` times the discounted
payoff for paths that stop investing at a finite date. The closed-loop (Markov) differential game
of Figure 8.19, its bang-bang equilibrium, the multiplicity of equilibria, footnote 82's
early-stopping selection and the Hanig–Reynolds linear-strategy result (claim 8.6(o)) are cited
and recorded as OPEN.
-/

namespace TIO.EntryAccommodationExit

open Filter Topology

/-! ## The model, pp. 343–344 -/

/-- An **investment path** (Tirole, §8.6.1.2, p. 343): `K(0) = 0`, `K` nondecreasing (investment
irreversible, no depreciation) and `K(t) − K(s) ≤ Ī(t − s)` for `s ≤ t` (investment rate
`0 ≤ I ≤ Ī`). -/
def IsInvestPath (Ibar : ℝ) (K : ℝ → ℝ) : Prop :=
  K 0 = 0 ∧ Monotone K ∧ ∀ s t, s ≤ t → K t - K s ≤ Ibar * (t - s)

/-- The ramp path: invest at the maximal rate `Ī` until the level `k` is reached, then stop. -/
noncomputable def rampPath (Ibar k t : ℝ) : ℝ := max 0 (min (Ibar * t) k)

/-- A ramp path to `k ≥ 0` is an investment path, and it reaches `k` at date `k/Ī`. -/
theorem rampPath_isInvestPath {Ibar k : ℝ} (hI : 0 < Ibar) (hk : 0 ≤ k) :
    IsInvestPath Ibar (rampPath Ibar k) ∧ (∀ t, k / Ibar ≤ t → rampPath Ibar k t = k) ∧
      Tendsto (rampPath Ibar k) atTop (𝓝 k) := by
  have hconst : ∀ t, k / Ibar ≤ t → rampPath Ibar k t = k := by
    intro t ht
    rw [div_le_iff₀ hI] at ht
    rw [rampPath, min_eq_right (by linarith), max_eq_right hk]
  refine ⟨⟨by simp [rampPath, hk], fun s t hst => ?_, fun s t hst => ?_⟩, hconst, ?_⟩
  · exact max_le_max le_rfl (min_le_min (by nlinarith) le_rfl)
  · simp only [rampPath, max_def, min_def]
    split_ifs <;> nlinarith
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (k / Ibar)).mono fun t ht =>
      (hconst t ht).symm)

/-- The steady-state level of an investment path is nonnegative. -/
theorem investPath_ss_nonneg {Ibar k : ℝ} {K : ℝ → ℝ} (hK : IsInvestPath Ibar K)
    (hlim : Tendsto K atTop (𝓝 k)) : 0 ≤ k :=
  ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun _ ht => hK.1 ▸ hK.2.1 ht)

/-- **Claim** (Tirole, §8.6.1.2, p. 344), the limit of infinite patience. Suppose that from date
`T ≥ 0` on, both capital stocks are constant (`k₁`, `k₂`) and investment has stopped, and that the
net profit flow `Πⁱ(K₁(t), K₂(t)) − Iᵢ(t)` is integrable and bounded by `B` on `[0, T]`. Then the
time-average payoff `r∫₀^∞[Πⁱ(K₁, K₂) − Iᵢ]e^{−rt}dt` tends to the steady-state profit
`Πⁱ(k₁, k₂)` as `r → 0⁺`: only the steady-state capital levels matter and the private cost of
investment is ignored. -/
theorem claim_8_6_k (P : ℝ → ℝ → ℝ) {K₁ K₂ I : ℝ → ℝ} {k₁ k₂ T B : ℝ} (hT : 0 ≤ T)
    (hK₁ : ∀ t, T ≤ t → K₁ t = k₁) (hK₂ : ∀ t, T ≤ t → K₂ t = k₂) (hI : ∀ t, T ≤ t → I t = 0)
    (hint : IntervalIntegrable (fun t => P (K₁ t) (K₂ t) - I t) MeasureTheory.volume 0 T)
    (hB : ∀ t ∈ Set.Icc 0 T, |P (K₁ t) (K₂ t) - I t| ≤ B) :
    Tendsto (fun r => r * ∫ t in Set.Ioi 0, (P (K₁ t) (K₂ t) - I t) * Real.exp (-r * t))
      (𝓝[>] 0) (𝓝 (P k₁ k₂)) := by
  set g := fun t => P (K₁ t) (K₂ t) - I t with hg
  have hgT : ∀ t, T < t → g t = P k₁ k₂ := by
    intro t ht
    simp only [hg, hK₁ t ht.le, hK₂ t ht.le, hI t ht.le, sub_zero]
  have hsplit : ∀ r, 0 < r → ∫ t in Set.Ioi 0, g t * Real.exp (-r * t) =
      (∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t)) + P k₁ k₂ * Real.exp (-r * T) / r := by
    intro r hr
    have hcont : Continuous fun t => Real.exp (-r * t) := by fun_prop
    have h1 : IntervalIntegrable (fun t => g t * Real.exp (-r * t)) MeasureTheory.volume 0 T :=
      hint.mul_continuousOn hcont.continuousOn
    have hTi : MeasureTheory.IntegrableOn (fun t => P k₁ k₂ * Real.exp (-r * t))
        (Set.Ioi T) := (integrableOn_exp_mul_Ioi (by linarith) T).const_mul _
    have heq : Set.EqOn (fun t => P k₁ k₂ * Real.exp (-r * t))
        (fun t => g t * Real.exp (-r * t)) (Set.Ioi T) := by
      intro t ht
      simp only [hgT t ht]
    have h2 : MeasureTheory.IntegrableOn (fun t => g t * Real.exp (-r * t)) (Set.Ioi T) :=
      hTi.congr_fun heq measurableSet_Ioi
    rw [← intervalIntegral.integral_interval_add_Ioi' h1 h2,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq.symm, el_integral_Ioi hr]
  have hsmall : ∀ r, 0 < r →
      |r * ∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t)| ≤ r * (B * T) := by
    intro r hr
    rw [abs_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := B)
      (f := fun t => g t * Real.exp (-r * t)) (fun t ht => ?_)
    · rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at this
    · rw [Set.uIoc_of_le hT] at ht
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have he : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have := hB t ⟨ht.1.le, ht.2⟩
      nlinarith [abs_nonneg (g t), Real.exp_pos (-r * t)]
  have hlim1 : Tendsto (fun r => r * ∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (a := fun r => r * (B * T)) ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.norm_eq_abs]
      exact hsmall r hr
    · have : Tendsto (fun r : ℝ => r * (B * T)) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (B * T)
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlim2 : Tendsto (fun r => P k₁ k₂ * Real.exp (-r * T)) (𝓝[>] 0) (𝓝 (P k₁ k₂)) := by
    have := ((by fun_prop : Continuous fun r : ℝ => P k₁ k₂ * Real.exp (-r * T)).tendsto 0)
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have := hlim1.add hlim2
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hsplit r hr]
  field_simp

/-! ## Precommitment (open-loop) equilibria, p. 344 -/

/-- A precommitment strategy of a firm with maximal investment rate `Ī`: an investment path
together with its steady-state (limit) capital level. -/
def OLStrat (Ibar : ℝ) : Type :=
  {p : (ℝ → ℝ) × ℝ // IsInvestPath Ibar p.1 ∧ Tendsto p.1 atTop (𝓝 p.2)}

/-- The steady-state capital of a precommitment strategy, a nonnegative capital level. -/
def olSS {Ibar : ℝ} (s : OLStrat Ibar) : SDCap := ⟨s.1.2, investPath_ss_nonneg s.2.1 s.2.2⟩

/-- The ramp strategy reaching `k`. -/
noncomputable def olRamp {Ibar : ℝ} (hI : 0 < Ibar) (k : SDCap) : OLStrat Ibar :=
  ⟨(rampPath Ibar k.1, k.1), (rampPath_isInvestPath hI k.2).1, (rampPath_isInvestPath hI k.2).2.2⟩

/-- **Claim** (Tirole, §8.6.1.2, p. 344), precommitment equilibria are static. In the limit game
firm `i`'s payoff from a profile of precommitted investment paths is `Pᵢ(Kᵢˢˢ, Kⱼˢˢ)`. With
`Īᵢ > 0` every nonnegative steady state is reachable (by a ramp path), and a profile of paths is a
Nash equilibrium iff its steady state is a Nash equilibrium of the static game in capitals:
"Cournot-Nash equilibria with a larger strategy space". -/
theorem claim_8_6_l {Ibar₁ Ibar₂ : ℝ} (hI₁ : 0 < Ibar₁) (hI₂ : 0 < Ibar₂)
    (P₁ P₂ : SDCap → SDCap → ℝ) (s₁ : OLStrat Ibar₁) (s₂ : OLStrat Ibar₂) :
    (∀ k : SDCap, olSS (olRamp hI₁ k) = k ∧ olSS (olRamp hI₂ k) = k) ∧
    (ShortRunPriceCompetition.IsNashPair (fun (a : OLStrat Ibar₁) (b : OLStrat Ibar₂) =>
        P₁ (olSS a) (olSS b)) (fun b a => P₂ (olSS b) (olSS a)) s₁ s₂ ↔
      ShortRunPriceCompetition.IsNashPair P₁ P₂ (olSS s₁) (olSS s₂)) := by
  refine ⟨fun k => ⟨rfl, rfl⟩, ⟨fun ⟨h1, h2⟩ => ⟨fun k => ?_, fun k => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨fun a => h1 _, fun b => h2 _⟩⟩⟩
  · exact h1 (olRamp hI₁ k)
  · exact h2 (olRamp hI₂ k)

/-- **Claim** (Tirole, §8.6.1.2, p. 344), the quadratic instance `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)` of
§8.2. A profile of precommitted paths is an equilibrium iff both steady-state capitals equal the
Cournot level `1/3` (the point `C`, where each firm's marginal productivity of capital
`1 − 2Kᵢ − Kⱼ` is zero given the rival's steady state). Many paths are equilibria: the ramp
paths to `1/3` at rates `Īᵢ` and `Īᵢ/2` are distinct equilibrium strategies. -/
theorem claim_8_6_l_cournot {Ibar₁ Ibar₂ : ℝ} (hI₁ : 0 < Ibar₁) (hI₂ : 0 < Ibar₂)
    (s₁ : OLStrat Ibar₁) (s₂ : OLStrat Ibar₂) :
    (ShortRunPriceCompetition.IsNashPair (fun (a : OLStrat Ibar₁) (b : OLStrat Ibar₂) =>
        sdP₁ (olSS a) (olSS b)) (fun b a => sdP₁ (olSS b) (olSS a)) s₁ s₂ ↔
      s₁.1.2 = 1 / 3 ∧ s₂.1.2 = 1 / 3) ∧
    1 - 2 * (1 / 3 : ℝ) - 1 / 3 = 0 ∧
    rampPath Ibar₁ (1 / 3) ≠ rampPath (Ibar₁ / 2) (1 / 3) := by
  refine ⟨(claim_8_6_l hI₁ hI₂ sdP₁ sdP₁ s₁ s₂).2.trans ((claim_8_2_b).1 _ _), by norm_num,
    fun h => ?_⟩
  have := congrFun h (1 / (3 * Ibar₁))
  simp only [rampPath] at this
  have e1 : Ibar₁ * (1 / (3 * Ibar₁)) = 1 / 3 := by field_simp
  have e2 : Ibar₁ / 2 * (1 / (3 * Ibar₁)) = 1 / 6 := by field_simp; ring
  rw [e1, e2] at this
  norm_num at this

/-- **Figure 8.18** (Tirole, §8.6.1.2, p. 344), for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`. The steady-state
reaction curves are `Rᵢ(Kⱼ) = (1 − Kⱼ)/2` (best responses, §8.2's `claim_8_2_a`); they intersect
at `C = (1/3, 1/3)`, which lies on the investment-growth path `K₁ = K₂` (both firms investing at
the same maximal rate `Ī`, `Kᵢ(t) = Īt`, at `t = 1/(3Ī)`); the Stackelberg points are
`S₁ = (1/2, 1/4)` on `R₂` and
`S₂ = (1/4, 1/2)` on `R₁`, and `S₁` maximises firm 1's profit along `R₂`. -/
theorem figure_8_18 :
    (∀ K₁ K₂ : ℝ, sdProfit K₂ K₁ ≤ sdProfit ((1 - K₁) / 2) K₁) ∧
    (1 - 1 / 3 : ℝ) / 2 = 1 / 3 ∧
    (∀ Ibar : ℝ, 0 < Ibar → Ibar * (1 / (3 * Ibar)) = 1 / 3) ∧
    (1 - 1 / 2 : ℝ) / 2 = 1 / 4 ∧
    (∀ K₁ : ℝ, sdProfit K₁ ((1 - K₁) / 2) ≤ sdProfit (1 / 2) ((1 - 1 / 2) / 2)) ∧
    (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 4 : ℝ) < 1 / 3 := by
  refine ⟨fun K₁ K₂ => ?_, by norm_num, fun Ibar hI => by field_simp, by norm_num, fun K₁ => ?_,
    by norm_num, by norm_num⟩
  · unfold sdProfit; nlinarith [sq_nonneg (K₂ - (1 - K₁) / 2)]
  · unfold sdProfit; nlinarith [sq_nonneg (K₁ - 1 / 2)]

/-! ## Markov perfect equilibria, pp. 344–345 -/

/-- **Claim** (Tirole, §8.6.1.2, pp. 344–345), the head start, for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`.
From an initial state `(K₁⁰, K₂⁰)` with `K₁⁰ ≤ 1/2`, let both firms invest at the same maximal
rate `Ī > 0` (the diagonal motion of Figure 8.19). Firm 1 reaches its Stackelberg level `1/2`
while firm 2 is still strictly below its reaction curve `R₂(K₁) = (1 − K₁)/2` iff
`K₁⁰ − K₂⁰ > 1/4`; in particular from `(0, 0)` firm 2 reaches `R₂` first (at `C`). -/
theorem claim_8_6_m_headstart {Ibar K₁₀ K₂₀ : ℝ} (hI : 0 < Ibar) (h₁ : K₁₀ ≤ 1 / 2) :
    (∀ t, 0 ≤ t → K₁₀ + Ibar * t ≤ 1 / 2 → K₂₀ + Ibar * t < (1 - (K₁₀ + Ibar * t)) / 2) ↔
      1 / 4 < K₁₀ - K₂₀ := by
  constructor
  · intro h
    have ht : 0 ≤ (1 / 2 - K₁₀) / Ibar := div_nonneg (by linarith) hI.le
    have := h _ ht (by rw [mul_div_cancel₀ _ hI.ne']; linarith)
    rw [mul_div_cancel₀ _ hI.ne'] at this
    linarith
  · intro h t ht h2
    nlinarith

/-- **Claim** (Tirole, §8.6.1.2, p. 345), firm 1 at a point past its reaction curve. If firm 1's
profit falls in its own capital beyond its reaction curve and falls in the rival's capital
(`Π¹ⱼ < 0`, at nonnegative own capital), and `R₁` is nonincreasing, then at `A = (a₁, a₂)` with
`a₁ ≥ R₁(a₂)`, `a₁ ≥ 0`, firm 1 weakly prefers the status quo to any state reached by further
investment of either firm. For `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`, `R₁(K₂) = (1 − K₂)/2` these hypotheses
hold (`claim_8_6_n_instance`). -/
theorem claim_8_6_n_status_quo {P : ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ}
    (hown : ∀ K₂ x y, R₁ K₂ ≤ x → x ≤ y → P y K₂ ≤ P x K₂)
    (hriv : ∀ x y y', 0 ≤ x → y ≤ y' → P x y' ≤ P x y) (hR : Antitone R₁)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : R₁ a₂ ≤ a₁) (ha0 : 0 ≤ a₁) (hb₁ : a₁ ≤ b₁) (hb₂ : a₂ ≤ b₂) :
    P b₁ b₂ ≤ P a₁ a₂ :=
  (hown b₂ a₁ b₁ ((hR hb₂).trans ha) hb₁).trans (hriv a₁ a₂ b₂ ha0 hb₂)

/-- The hypotheses of `claim_8_6_n_status_quo` hold for `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)` with
`R₁(K₂) = (1 − K₂)/2`. -/
theorem claim_8_6_n_instance :
    (∀ K₂ x y : ℝ, (1 - K₂) / 2 ≤ x → x ≤ y → sdProfit y K₂ ≤ sdProfit x K₂) ∧
    (∀ x y y' : ℝ, 0 ≤ x → y ≤ y' → sdProfit x y' ≤ sdProfit x y) ∧
    Antitone fun K₂ : ℝ => (1 - K₂) / 2 := by
  refine ⟨fun K₂ x y h1 h2 => ?_, fun x y y' hx hy => ?_, fun a b hab => ?_⟩
  · unfold sdProfit; nlinarith
  · unfold sdProfit; nlinarith
  · simp only; linarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Product proliferation, preemption and the persistence of monopoly

Tirole, §8.6.2, pp. 346–352 (§8.6.2.1 Product Proliferation, §8.6.2.2 Is Spatial Preemption
Credible?, §8.6.2.3 Do Monopolies Persist?), with Exercise 8.10 (p. 350) and its Answer (p. 355).

* The preemption game in the linear city (pp. 347–349): present values `pvFlow`, `pvTail` as
  integrals with closed forms (`pvFlow_eq`, `pvTail_eq`); the leader/follower payoffs `ppL₁`,
  `ppF₁`, `ppL₂`, `ppF₂` (Tirole's `L_i(t₁)`, `F_i(t₁)`, defined by his integrals for `t₁ < T`
  and "in a similar way" for `t₁ ≥ T`) with closed forms; the indifference date `ppT₂`.
  `claim_8_6_q` (unit demands: `Π₀ᵐ = s̄ − t`, `Π₁ᵐ = s̄ − t/2` as global optima of the
  monopoly problems, `Πᵈ = t/2` from Ch 7), `claim_8_6_r` (`L₂` maximal at `T`),
  `claim_8_6_T2` (existence of `T₂` under the correct hypothesis) and the counterexample
  `claim_8_6_T2_printed_false`, `claim_8_6_s`, `claim_8_6_t`, `footnote_8_89`, `figure_8_20`,
  `claim_8_6_u` (the preemption "spiral" as inequalities), `claim_8_6_v` (efficiency effect,
  replication), `claim_8_6_w` and `footnote_8_91` (rent dissipation, social waste).
* §8.6.2.2: the multiproduct price game `mpProfit₁`, `mpProfit₂` (right-end Bertrand, left-store
  residual demand), the stay/exit game `exitPay₁`, `exitPay₂` with MWG's weak dominance;
  `claim_8_6_x`, `footnote_8_92`, `claim_8_6_y`.
* §8.6.2.3: `footnote_8_93` (Cournot example with `P = 10 − Q`), `claim_8_6_z` and
  `footnote_8_95` (simultaneous entry: two pure and one mixed equilibrium), `claim_8_6_aa`
  (incomplete information: the incumbent may let a low-cost entrant in).
* Exercise 8.10: `exercise_8_10_i` to `exercise_8_10_iv` (bridged to Ch 7's quadratic city).

Departures (see the corrections file): `T₂` exists only if `f > Πᵈ(1 + e^{−rT})/r`, which the
printed `2Πᵈ/r > f > Πᵈ/r` does not imply; the continuous-time equilibrium (fn 90) is OPEN and
the preemption result is stated through the leader/follower inequalities; Exercise 8.10(iv)'s
"entry cost ≤ t/2" compares a stock with a flow and is pinned down as `E ≤ t/(2r)`; the
incomplete-information and simultaneous-entry remarks are formalised in simple versions.
-/

namespace TIO.EntryAccommodationExit

/-! ## Present values -/

/-- Present value at date `0` of the flow `P` received on `[a, b]` at interest rate `r`:
`∫ₐᵇ P e^{−rt} dt` (Tirole, §8.6.2.1, p. 347). -/
noncomputable def pvFlow (r a b P : ℝ) : ℝ := ∫ t in a..b, P * Real.exp (-r * t)

/-- Present value at date `0` of the flow `P` received on `(a, ∞)`: `∫ₐ^∞ P e^{−rt} dt`. -/
noncomputable def pvTail (r a P : ℝ) : ℝ := ∫ t in Set.Ioi a, P * Real.exp (-r * t)

theorem pvFlow_eq {r : ℝ} (hr : r ≠ 0) (a b P : ℝ) :
    pvFlow r a b P = P * (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
  unfold pvFlow
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => -(P * Real.exp (-r * t)) / r)
      (P * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -r * t) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    have h2 := ((h1.exp).const_mul P).neg.div_const r
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t => P * Real.exp (-r * t)).intervalIntegrable a b)]
  ring

theorem pvTail_eq {r : ℝ} (hr : 0 < r) (a P : ℝ) :
    pvTail r a P = P * Real.exp (-r * a) / r := by
  unfold pvTail
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -r < 0) a]
  field_simp

theorem pp_exp_lt {r a b : ℝ} (hr : 0 < r) (h : a < b) :
    Real.exp (-r * b) < Real.exp (-r * a) :=
  Real.exp_lt_exp.2 (by nlinarith)

theorem pp_exp_lt_iff {r a b : ℝ} (hr : 0 < r) :
    Real.exp (-r * b) < Real.exp (-r * a) ↔ a < b := by
  rw [Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

/-! ## The preemption game (pp. 347–348) -/

/-- **Firm 1's leader payoff** `L₁(t₁)` (Tirole, §8.6.2.1, p. 347): firm 1 builds the right-end
store at `t₁`; flow `Π₀ᵐ` (`P0`) before, `Π₁ᵐ` (`P1`) after, doubled after `T`; building cost
`f`. For `t₁ < T` this is Tirole's displayed integral; for `t₁ ≥ T` the analogue he leaves to
the reader. -/
noncomputable def ppL₁ (r T f P0 P1 t₁ : ℝ) : ℝ :=
  if t₁ < T then
    pvFlow r 0 t₁ P0 + pvFlow r t₁ T P1 + pvTail r T (2 * P1) - f * Real.exp (-r * t₁)
  else pvFlow r 0 T P0 + pvFlow r T t₁ (2 * P0) + pvTail r t₁ (2 * P1) - f * Real.exp (-r * t₁)

/-- **Firm 1's follower payoff** `F₁(t₁)` (Tirole, p. 347): firm 2 builds at `t₁`; firm 1 earns
`Π₀ᵐ` before and the duopoly flow `Πᵈ` (`Pd`) after, doubled after `T`. -/
noncomputable def ppF₁ (r T P0 Pd t₁ : ℝ) : ℝ :=
  if t₁ < T then pvFlow r 0 t₁ P0 + pvFlow r t₁ T Pd + pvTail r T (2 * Pd)
  else pvFlow r 0 T P0 + pvFlow r T t₁ (2 * P0) + pvTail r t₁ (2 * Pd)

/-- **Firm 2's leader payoff** `L₂(t₁)` (Tirole, p. 347): duopoly flow `Πᵈ` from `t₁` on,
doubled after `T`, minus the building cost. -/
noncomputable def ppL₂ (r T f Pd t₁ : ℝ) : ℝ :=
  if t₁ < T then pvFlow r t₁ T Pd + pvTail r T (2 * Pd) - f * Real.exp (-r * t₁)
  else pvTail r t₁ (2 * Pd) - f * Real.exp (-r * t₁)

/-- **Firm 2's follower payoff** `F₂(t₁) = 0` (Tirole, p. 347). -/
def ppF₂ : ℝ → ℝ := fun _ => 0

/-- **The date `T₂`** (Tirole, p. 348) at which firm 2 is indifferent, `L₂(T₂) = F₂(T₂) = 0`:
`e^{−rT₂} = Πᵈe^{−rT}/(rf − Πᵈ)`. -/
noncomputable def ppT₂ (r T f Pd : ℝ) : ℝ :=
  -(1 / r) * Real.log (Pd * Real.exp (-r * T) / (r * f - Pd))

theorem ppL₂_of_le {r T f Pd t₁ : ℝ} (hr : 0 < r) (h : t₁ ≤ T) :
    ppL₂ r T f Pd t₁ = Real.exp (-r * t₁) * (Pd / r - f) + Pd * Real.exp (-r * T) / r := by
  rcases h.lt_or_eq with h | h
  · simp only [ppL₂, h, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvTail_eq hr]
    field_simp
    ring
  · subst h
    simp only [ppL₂, lt_irrefl, ↓reduceIte]
    rw [pvTail_eq hr]
    field_simp
    ring

theorem ppL₂_of_ge {r T f Pd t₁ : ℝ} (hr : 0 < r) (h : T ≤ t₁) :
    ppL₂ r T f Pd t₁ = Real.exp (-r * t₁) * (2 * Pd / r - f) := by
  simp only [ppL₂, not_lt.2 h, ↓reduceIte]
  rw [pvTail_eq hr]
  ring

theorem ppL₁_of_le {r T f P0 P1 t₁ : ℝ} (hr : 0 < r) (h : t₁ ≤ T) :
    ppL₁ r T f P0 P1 t₁ = (P0 + (P1 - P0) * Real.exp (-r * t₁) + P1 * Real.exp (-r * T)) / r -
      f * Real.exp (-r * t₁) := by
  rcases h.lt_or_eq with h | h
  · simp only [ppL₁, h, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring
  · subst h
    simp only [ppL₁, lt_irrefl, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring

theorem ppL₁_of_ge {r T f P0 P1 t₁ : ℝ} (hr : 0 < r) (h : T ≤ t₁) :
    ppL₁ r T f P0 P1 t₁ = (P0 + P0 * Real.exp (-r * T) + 2 * (P1 - P0) * Real.exp (-r * t₁)) / r -
      f * Real.exp (-r * t₁) := by
  simp only [ppL₁, not_lt.2 h, ↓reduceIte]
  rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
  field_simp
  ring

theorem ppF₁_of_le {r T P0 Pd t₁ : ℝ} (hr : 0 < r) (h : t₁ ≤ T) :
    ppF₁ r T P0 Pd t₁ = (P0 + (Pd - P0) * Real.exp (-r * t₁) + Pd * Real.exp (-r * T)) / r := by
  rcases h.lt_or_eq with h | h
  · simp only [ppF₁, h, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring
  · subst h
    simp only [ppF₁, lt_irrefl, ↓reduceIte]
    rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
    field_simp
    ring

theorem ppF₁_of_ge {r T P0 Pd t₁ : ℝ} (hr : 0 < r) (h : T ≤ t₁) :
    ppF₁ r T P0 Pd t₁ =
      (P0 + P0 * Real.exp (-r * T) + 2 * (Pd - P0) * Real.exp (-r * t₁)) / r := by
  simp only [ppF₁, not_lt.2 h, ↓reduceIte]
  rw [pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr, mul_zero, Real.exp_zero]
  field_simp
  ring


theorem pp_rf {r f Pd : ℝ} (hr : 0 < r) (h : Pd / r < f) : Pd < r * f := by
  rw [div_lt_iff₀ hr] at h; linarith

theorem pp_rf2 {r f Pd : ℝ} (hr : 0 < r) (h : f < 2 * Pd / r) : r * f < 2 * Pd := by
  rw [lt_div_iff₀ hr] at h; linarith

theorem pp_rf0 {r T f Pd : ℝ} (hr : 0 < r) (h : Pd * (1 + Real.exp (-r * T)) / r < f) :
    Pd * (1 + Real.exp (-r * T)) < r * f := by
  rw [div_lt_iff₀ hr] at h; linarith

theorem ppT₂_spec {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf : Pd < r * f) :
    Real.exp (-r * ppT₂ r T f Pd) = Pd * Real.exp (-r * T) / (r * f - Pd) := by
  unfold ppT₂
  have hpos : 0 < Pd * Real.exp (-r * T) / (r * f - Pd) :=
    div_pos (mul_pos hPd (Real.exp_pos _)) (by linarith)
  rw [show -r * (-(1 / r) * Real.log (Pd * Real.exp (-r * T) / (r * f - Pd))) =
    Real.log (Pd * Real.exp (-r * T) / (r * f - Pd)) by field_simp, Real.exp_log hpos]

/-- Before `T`, `L₂(t₁) = (rf − Πᵈ)(e^{−rT₂} − e^{−rt₁})/r`. -/
theorem ppL₂_eq_T₂ {r T f Pd t₁ : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf : Pd < r * f)
    (h : t₁ ≤ T) :
    ppL₂ r T f Pd t₁ =
      (r * f - Pd) * (Real.exp (-r * ppT₂ r T f Pd) - Real.exp (-r * t₁)) / r := by
  rw [ppL₂_of_le hr h, ppT₂_spec hr hPd hf]
  have : r * f - Pd ≠ 0 := by linarith
  field_simp
  ring

theorem ppT₂_lt {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf : Pd < r * f)
    (hf2 : r * f < 2 * Pd) : ppT₂ r T f Pd < T := by
  rw [← pp_exp_lt_iff hr, ppT₂_spec hr hPd hf, lt_div_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-r * T)]

theorem ppT₂_pos {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd)
    (hf0 : Pd * (1 + Real.exp (-r * T)) < r * f) : 0 < ppT₂ r T f Pd := by
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T)]
  rw [← pp_exp_lt_iff hr, ppT₂_spec hr hPd hf, mul_zero, Real.exp_zero,
    div_lt_one (by linarith)]
  linarith

/-- **Claim** (Tirole, §8.6.2.1, p. 348). Under `2Πᵈ/r > f > Πᵈ/r`, absent a preemptive threat
firm 2 wishes to invest exactly at `T`: `L₂` is strictly increasing up to `T` (duopoly profit
does not cover the interest `rf`) and strictly decreasing after (`L₂ = e^{−rt₁}(2Πᵈ/r − f)`), so
`T` is its unique maximiser. -/
theorem claim_8_6_r {r T f Pd : ℝ} (hr : 0 < r) (hf1 : Pd / r < f) (hf2 : f < 2 * Pd / r) :
    StrictMonoOn (ppL₂ r T f Pd) (Set.Iic T) ∧ StrictAntiOn (ppL₂ r T f Pd) (Set.Ici T) ∧
      ∀ t₁, t₁ ≠ T → ppL₂ r T f Pd t₁ < ppL₂ r T f Pd T := by
  have hk : Pd / r - f < 0 := by linarith
  have hk' : 0 < 2 * Pd / r - f := by linarith
  have hmono : StrictMonoOn (ppL₂ r T f Pd) (Set.Iic T) := by
    intro a ha b hb hab
    rw [ppL₂_of_le hr ha, ppL₂_of_le hr hb]
    have := mul_lt_mul_of_neg_right (pp_exp_lt hr hab) hk
    linarith
  have hanti : StrictAntiOn (ppL₂ r T f Pd) (Set.Ici T) := by
    intro a ha b hb hab
    rw [ppL₂_of_ge hr ha, ppL₂_of_ge hr hb]
    exact mul_lt_mul_of_pos_right (pp_exp_lt hr hab) hk'
  refine ⟨hmono, hanti, fun t₁ ht => ?_⟩
  rcases lt_or_gt_of_ne ht with h | h
  · exact hmono (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) h
  · exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h

/-- `L₂ > 0` after `T` (entry after the doubling is profitable). -/
theorem ppL₂_pos_of_ge {r T f Pd t₁ : ℝ} (hr : 0 < r) (hf2 : f < 2 * Pd / r) (h : T ≤ t₁) :
    0 < ppL₂ r T f Pd t₁ := by
  rw [ppL₂_of_ge hr h]
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- **Definition of `T₂`** (Tirole, §8.6.2.1, p. 348), corrected. If
`f > Πᵈ(1 + e^{−rT})/r` (and `f < 2Πᵈ/r`), there is a unique date `T₂` with
`L₂(T₂) = F₂(T₂) = 0`, and `0 < T₂ < T`. -/
theorem claim_8_6_T2 {r T f Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) :
    0 < ppT₂ r T f Pd ∧ ppT₂ r T f Pd < T ∧ ppL₂ r T f Pd (ppT₂ r T f Pd) = 0 ∧
      ppF₂ (ppT₂ r T f Pd) = 0 ∧ ∀ t, ppL₂ r T f Pd t = 0 → t = ppT₂ r T f Pd := by
  have h0 := pp_rf0 hr hf0
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T)]
  have hlt := ppT₂_lt (T := T) hr hPd hf (pp_rf2 hr hf2)
  refine ⟨ppT₂_pos hr hPd h0, hlt, ?_, rfl, fun t ht => ?_⟩
  · rw [ppL₂_eq_T₂ hr hPd hf hlt.le]; simp
  · rcases le_or_gt t T with h | h
    · rw [ppL₂_eq_T₂ hr hPd hf h] at ht
      have hne : r * f - Pd ≠ 0 := by linarith
      have he : Real.exp (-r * ppT₂ r T f Pd) = Real.exp (-r * t) := by
        rcases mul_eq_zero.1 ((div_eq_zero_iff.1 ht).resolve_right hr.ne') with h' | h'
        · exact absurd h' hne
        · linarith
      have := Real.exp_injective he
      have hr' : r ≠ 0 := hr.ne'
      have : -r * (ppT₂ r T f Pd - t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h'' | h''
      · exact absurd (neg_eq_zero.1 h'') hr'
      · linarith
    · exact absurd ht (ppL₂_pos_of_ge hr hf2 h.le).ne'

/-- **The hypothesis behind `T₂` is necessary** (Tirole, p. 348): if `Πᵈ/r < f < 2Πᵈ/r` and
`L₂(T₂) = 0` for some date `T₂ ≥ 0`, then `f ≥ Πᵈ(1 + e^{−rT})/r` (i.e. `L₂(0) ≤ 0`). -/
theorem claim_8_6_T2_necessary {r T f Pd T₂ : ℝ} (hr : 0 < r) (hf1 : Pd / r < f)
    (hf2 : f < 2 * Pd / r) (h0 : 0 ≤ T₂) (hz : ppL₂ r T f Pd T₂ = 0) :
    Pd * (1 + Real.exp (-r * T)) / r ≤ f := by
  have hT₂ : T₂ < T := by
    by_contra h
    exact (ppL₂_pos_of_ge hr hf2 (not_lt.1 h)).ne' hz
  have hmono := (claim_8_6_r (T := T) hr hf1 hf2).1
  have hle : ppL₂ r T f Pd 0 ≤ ppL₂ r T f Pd T₂ :=
    hmono.monotoneOn (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hT₂.le) h0
  rw [hz, ppL₂_of_le hr (by linarith), mul_zero, Real.exp_zero] at hle
  have : Pd * (1 + Real.exp (-r * T)) / r = 1 * (Pd / r - f) + Pd * Real.exp (-r * T) / r + f := by
    field_simp; ring
  linarith

/-- **Counterexample** to the printed sufficiency (Tirole, p. 348): `r = 1`, `T = log 2`,
`Πᵈ = 1`, `f = 6/5` satisfy `2Πᵈ/r > f > Πᵈ/r`, yet `L₂(t₁) > 0` at every date `t₁ ≥ 0`, so no
`T₂ ≥ 0` with `L₂(T₂) = 0` exists (`L₂(0) = 3/2 − 6/5 > 0`). -/
theorem claim_8_6_T2_printed_false :
    (2 : ℝ) * 1 / 1 > 6 / 5 ∧ (6 : ℝ) / 5 > 1 / 1 ∧
      ∀ t₁, 0 ≤ t₁ → 0 < ppL₂ 1 (Real.log 2) (6 / 5) 1 t₁ := by
  refine ⟨by norm_num, by norm_num, fun t₁ ht => ?_⟩
  rcases le_or_gt t₁ (Real.log 2) with h | h
  · rw [ppL₂_of_le one_pos h]
    have h2 : Real.exp (-1 * Real.log 2) = 1 / 2 := by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log two_pos]; norm_num
    have h1 : Real.exp (-1 * t₁) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [h2]
    nlinarith
  · exact ppL₂_pos_of_ge one_pos (by norm_num) h.le

/-- The efficiency effect in present values: `L₁(t₁) − F₁(t₁) > L₂(t₁)` at every date when
`Π₁ᵐ > 2Πᵈ` (Tirole, p. 348, "using `Π₁ᵐ − Πᵈ > Πᵈ`"). -/
theorem pp_L₂_lt_L₁_sub_F₁ {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hP : 2 * Pd < P1) (t₁ : ℝ) :
    ppL₂ r T f Pd t₁ < ppL₁ r T f P0 P1 t₁ - ppF₁ r T P0 Pd t₁ := by
  have hE := Real.exp_pos (-r * t₁)
  have hET := Real.exp_pos (-r * T)
  rcases le_total t₁ T with h | h
  · rw [ppL₂_of_le hr h, ppL₁_of_le hr h, ppF₁_of_le hr h]
    have : (P0 + (P1 - P0) * Real.exp (-r * t₁) + P1 * Real.exp (-r * T)) / r -
        f * Real.exp (-r * t₁) -
        (P0 + (Pd - P0) * Real.exp (-r * t₁) + Pd * Real.exp (-r * T)) / r -
        (Real.exp (-r * t₁) * (Pd / r - f) + Pd * Real.exp (-r * T) / r) =
        (P1 - 2 * Pd) * (Real.exp (-r * t₁) + Real.exp (-r * T)) / r := by
      field_simp; ring
    have : 0 < (P1 - 2 * Pd) * (Real.exp (-r * t₁) + Real.exp (-r * T)) / r :=
      div_pos (mul_pos (by linarith) (by linarith)) hr
    linarith
  · rw [ppL₂_of_ge hr h, ppL₁_of_ge hr h, ppF₁_of_ge hr h]
    have : (P0 + P0 * Real.exp (-r * T) + 2 * (P1 - P0) * Real.exp (-r * t₁)) / r -
        f * Real.exp (-r * t₁) -
        (P0 + P0 * Real.exp (-r * T) + 2 * (Pd - P0) * Real.exp (-r * t₁)) / r -
        Real.exp (-r * t₁) * (2 * Pd / r - f) =
        2 * (P1 - 2 * Pd) * Real.exp (-r * t₁) / r := by
      field_simp; ring
    have : 0 < 2 * (P1 - 2 * Pd) * Real.exp (-r * t₁) / r :=
      div_pos (mul_pos (by linarith) hE) hr
    linarith

/-- **Claim** (Tirole, §8.6.2.1, p. 348). With `T₂` as above: `L₂(t₁) > F₂(t₁)` iff `t₁ > T₂`,
and (using `Π₁ᵐ − Πᵈ > Πᵈ`) `L₁(t₁) > F₁(t₁)` for every `t₁ ≥ T₂`. -/
theorem claim_8_6_s {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * Pd < P1) :
    (∀ t₁, ppF₂ t₁ < ppL₂ r T f Pd t₁ ↔ ppT₂ r T f Pd < t₁) ∧
      ∀ t₁, ppT₂ r T f Pd ≤ t₁ → ppF₁ r T P0 Pd t₁ < ppL₁ r T f P0 P1 t₁ := by
  have h0 := pp_rf0 hr hf0
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T)]
  have hlt := ppT₂_lt (T := T) hr hPd hf (pp_rf2 hr hf2)
  have key : ∀ t₁, 0 < ppL₂ r T f Pd t₁ ↔ ppT₂ r T f Pd < t₁ := fun t₁ => by
    rcases le_or_gt t₁ T with h | h
    · rw [ppL₂_eq_T₂ hr hPd hf h, ← pp_exp_lt_iff hr (a := ppT₂ r T f Pd) (b := t₁)]
      constructor
      · intro hp
        have := (div_pos_iff_of_pos_right hr).1 hp
        nlinarith
      · intro hp
        exact div_pos (mul_pos (by linarith) (by linarith)) hr
    · exact ⟨fun _ => by linarith, fun _ => ppL₂_pos_of_ge hr hf2 h.le⟩
  refine ⟨key, fun t₁ ht => ?_⟩
  have hL2 : 0 ≤ ppL₂ r T f Pd t₁ := by
    rcases ht.lt_or_eq with h | h
    · exact ((key t₁).2 h).le
    · rw [← h, ppL₂_eq_T₂ hr hPd hf hlt.le]; simp
  have := pp_L₂_lt_L₁_sub_F₁ (T := T) (f := f) (P0 := P0) hr hP t₁
  linarith

/-- **Claim** (Tirole, §8.6.2.1, p. 348). If `Π₁ᵐ − Π₀ᵐ < rf`, then absent a threat of entry
the established firm does not invest before `T`: `L₁` is strictly increasing up to `T`. -/
theorem claim_8_6_t {r T f P0 P1 : ℝ} (hr : 0 < r) (h : P1 - P0 < r * f) :
    StrictMonoOn (ppL₁ r T f P0 P1) (Set.Iic T) ∧
      ∀ t₁, t₁ < T → ppL₁ r T f P0 P1 t₁ < ppL₁ r T f P0 P1 T := by
  have hk : (P1 - P0) / r - f < 0 := by
    have : (P1 - P0) / r < f := by rw [div_lt_iff₀ hr]; linarith
    linarith
  have e : ∀ x, x ≤ T → ppL₁ r T f P0 P1 x =
      P0 / r + P1 * Real.exp (-r * T) / r + Real.exp (-r * x) * ((P1 - P0) / r - f) :=
    fun x hx => by rw [ppL₁_of_le hr hx]; field_simp; ring
  have hmono : StrictMonoOn (ppL₁ r T f P0 P1) (Set.Iic T) := by
    intro a ha b hb hab
    rw [e a ha, e b hb]
    have := mul_lt_mul_of_neg_right (pp_exp_lt hr hab) hk
    linarith
  exact ⟨hmono, fun t₁ ht => hmono (Set.mem_Iic.2 ht.le) (Set.mem_Iic.2 le_rfl) ht⟩

/-- **Footnote 89** (Tirole, p. 348). In the unit-demand example `Π₁ᵐ − Π₀ᵐ = t/2 = Πᵈ < rf`. -/
theorem footnote_8_89 {sbar t r f : ℝ} (hr : 0 < r) (hf1 : t / 2 / r < f) :
    (sbar - t / 2) - (sbar - t) = t / 2 ∧ (sbar - t / 2) - (sbar - t) < r * f := by
  refine ⟨by ring, ?_⟩
  have := pp_rf hr hf1
  linarith

/-- **Figure 8.20** (Tirole, p. 348): `L₂` rises to its peak at `T` and falls after, crosses
`F₂ ≡ 0` at `T₂`; `L₁` rises up to `T`, and lies above `F₁` from `T₂` on. -/
theorem figure_8_20 {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * Pd < P1)
    (hP10 : P1 - P0 < r * f) :
    StrictMonoOn (ppL₂ r T f Pd) (Set.Iic T) ∧ StrictAntiOn (ppL₂ r T f Pd) (Set.Ici T) ∧
      (∀ t₁, ppF₂ t₁ = 0) ∧ ppL₂ r T f Pd (ppT₂ r T f Pd) = 0 ∧
      StrictMonoOn (ppL₁ r T f P0 P1) (Set.Iic T) ∧
      ∀ t₁, ppT₂ r T f Pd ≤ t₁ → ppF₁ r T P0 Pd t₁ < ppL₁ r T f P0 P1 t₁ := by
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T), pp_rf0 hr hf0]
  have hf1 : Pd / r < f := by rw [div_lt_iff₀ hr]; linarith
  obtain ⟨h1, h2, -⟩ := claim_8_6_r (T := T) hr hf1 hf2
  exact ⟨h1, h2, fun _ => rfl, (claim_8_6_T2 hr hPd hf2 hf0).2.2.1, (claim_8_6_t hr hP10).1,
    (claim_8_6_s hr hPd hf2 hf0 hP).2⟩

/-- **Claim** (Tirole, §8.6.2.1, p. 348), the preemption "spiral" stated through the
leader/follower payoffs (the continuous-time equilibrium itself is footnote 90, OPEN). Firm 2
prefers preempting to being preempted at every date in `(T₂, T]` and after, and not before
`T₂`; firm 1 prefers preempting to being preempted at every date from `T₂` on, and (as `L₁`
rises) any earlier investment date is worse than `T₂`; and `0 < T₂ < T`: preemption occurs
before the population increase, at the first date the entrant would be willing to enter. -/
theorem claim_8_6_u {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hPd : 0 < Pd) (hf2 : f < 2 * Pd / r)
    (hf0 : Pd * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * Pd < P1)
    (hP10 : P1 - P0 < r * f) :
    0 < ppT₂ r T f Pd ∧ ppT₂ r T f Pd < T ∧
      (∀ t₁, ppT₂ r T f Pd < t₁ → ppF₂ t₁ < ppL₂ r T f Pd t₁) ∧
      (∀ t₁, t₁ < ppT₂ r T f Pd → ppL₂ r T f Pd t₁ < ppF₂ t₁) ∧
      (∀ t₁, ppT₂ r T f Pd ≤ t₁ → ppF₁ r T P0 Pd t₁ < ppL₁ r T f P0 P1 t₁) ∧
      ∀ t₁, t₁ < ppT₂ r T f Pd → ppL₁ r T f P0 P1 t₁ < ppL₁ r T f P0 P1 (ppT₂ r T f Pd) := by
  obtain ⟨hpos, hlt, hz, -, -⟩ := claim_8_6_T2 hr hPd hf2 hf0
  obtain ⟨hs1, hs2⟩ := claim_8_6_s (P0 := P0) hr hPd hf2 hf0 hP
  have hf : Pd < r * f := by nlinarith [Real.exp_pos (-r * T), pp_rf0 hr hf0]
  have hf1 : Pd / r < f := by rw [div_lt_iff₀ hr]; linarith
  have hmono := (claim_8_6_r (T := T) hr hf1 hf2).1
  refine ⟨hpos, hlt, fun t₁ h => (hs1 t₁).2 h, fun t₁ h => ?_, hs2, fun t₁ h => ?_⟩
  · have := hmono (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hlt.le) h
    rw [hz] at this
    exact this
  · exact (claim_8_6_t hr hP10).1 (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hlt.le) h

/-! ## The unit-demand example (p. 347) -/

open MeasureTheory TIO.ProductDifferentiation in
/-- Monopoly profit with one store at the left end, price `p`, unit demands with valuation
`s̄`, linear transport cost `t`, `c = 0` (Tirole, p. 347): consumers with `p + tx ≤ s̄` buy. -/
noncomputable def mono1Profit (sbar t p : ℝ) : ℝ :=
  p * volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 0 x ≤ sbar}

open MeasureTheory TIO.ProductDifferentiation in
/-- Demand of the right-end store at prices `pL` (left) and `pR` (right): consumers strictly
preferring the right store and willing to buy (ties go to the left store). -/
noncomputable def mono2Right (sbar t pL pR : ℝ) : ℝ :=
  volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t pR 1 x < linCost t pL 0 x ∧
    linCost t pR 1 x ≤ sbar}

open TIO.ProductDifferentiation in
/-- Profit of the left store at prices `pL`, `pR` (Ch 7's `cityDemand`, `c = 0`). -/
noncomputable def duoProfitL (sbar t pL pR : ℝ) : ℝ :=
  pL * cityDemand sbar (linCost t pL 0) (linCost t pR 1)

/-- Profit of the right store at prices `pR`, `pL` (`c = 0`). -/
noncomputable def duoProfitR (sbar t pR pL : ℝ) : ℝ := pR * mono2Right sbar t pL pR

/-- Monopoly profit with stores at both ends, prices `pL`, `pR` (Tirole, p. 347, `c = 0`). -/
noncomputable def mono2Profit (sbar t pL pR : ℝ) : ℝ :=
  duoProfitL sbar t pL pR + duoProfitR sbar t pR pL

open MeasureTheory TIO.ProductDifferentiation in
theorem mono1_demand {sbar t p : ℝ} (ht : 0 < t) :
    volume.real {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ linCost t p 0 x ≤ sbar} =
      clamp01 ((sbar - p) / t) := by
  rw [lc_set_congr (Q := fun x => x ≤ (sbar - p) / t), lc_vol_le]
  intro x hx
  rw [linCost, sub_zero, abs_of_nonneg hx.1, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

open MeasureTheory in
theorem pp_vol_le_of_sub {S : Set ℝ} {a b : ℝ} (h : S ⊆ Set.Icc a b) :
    volume.real S ≤ max (b - a) 0 := by
  rw [← Real.volume_real_Icc]
  exact measureReal_mono h measure_Icc_lt_top.ne

open MeasureTheory TIO.ProductDifferentiation in
/-- The two-store bound: with shares `sL`, `sR`, `pL sL + pR sR ≤ s̄ − t/2` when `s̄ > 2t`. -/
theorem mono2_bound {sbar t : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) (pL pR : ℝ) :
    mono2Profit sbar t pL pR ≤ sbar - t / 2 := by
  set m := (pR - pL + t) / (2 * t) with hm
  set sL := cityDemand sbar (linCost t pL 0) (linCost t pR 1) with hsL
  set sR := mono2Right sbar t pL pR with hsR
  have h2t : 0 < 2 * t := by linarith
  have hL1 : sL ≤ max ((sbar - pL) / t - 0) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, -, h2⟩
    rw [linCost, sub_zero, abs_of_nonneg hx.1] at h2
    exact ⟨hx.1, by rw [le_div_iff₀ ht]; linarith⟩
  have hL2 : sL ≤ max (min m 1 - 0) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, h1, -⟩
    rw [linCost, linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])]
      at h1
    exact ⟨hx.1, le_min (by rw [hm, le_div_iff₀ h2t]; linarith) hx.2⟩
  have hR1 : sR ≤ max (1 - (1 - (sbar - pR) / t)) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, -, h2⟩
    rw [linCost, abs_of_nonpos (by linarith [hx.2])] at h2
    refine ⟨?_, hx.2⟩
    have : (sbar - pR) / t ≥ 1 - x := by rw [ge_iff_le, le_div_iff₀ ht]; linarith
    linarith
  have hR2 : sR ≤ max (1 - max m 0) 0 := by
    apply pp_vol_le_of_sub
    rintro x ⟨hx, h1, -⟩
    rw [linCost, linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])]
      at h1
    exact ⟨max_le (by rw [hm, div_le_iff₀ h2t]; linarith) hx.1, hx.2⟩
  rw [sub_zero] at hL1 hL2
  have hL0 : 0 ≤ sL := measureReal_nonneg
  have hR0 : 0 ≤ sR := measureReal_nonneg
  have hsum : sL + sR ≤ 1 := by
    rcases le_total m 0 with h | h
    · rw [min_eq_left (by linarith), max_eq_right h] at hL2
      rw [max_eq_right h] at hR2
      have : sR ≤ 1 := by
        rcases le_max_iff.1 hR2 with h' | h' <;> linarith
      linarith
    rcases le_total m 1 with h' | h'
    · rw [min_eq_left h'] at hL2
      rw [max_eq_left h] at hR2
      have : sL ≤ m := by
        rcases le_max_iff.1 hL2 with h'' | h'' <;> linarith
      have : sR ≤ 1 - m := by
        rcases le_max_iff.1 hR2 with h'' | h'' <;> linarith
      linarith
    · rw [min_eq_right h'] at hL2
      rw [max_eq_left h] at hR2
      have : sL ≤ 1 := by
        rcases le_max_iff.1 hL2 with h'' | h'' <;> linarith
      have : sR ≤ 0 := by
        rcases le_max_iff.1 hR2 with h'' | h'' <;> linarith
      linarith
  have hpL : pL * sL ≤ (sbar - t * sL) * sL := by
    rcases hL0.lt_or_eq with h | h
    · have : sL ≤ (sbar - pL) / t := by
        rcases le_max_iff.1 hL1 with h' | h' <;> linarith
      rw [le_div_iff₀ ht] at this
      exact mul_le_mul_of_nonneg_right (by linarith) hL0
    · rw [← h]; simp
  have hpR : pR * sR ≤ (sbar - t * sR) * sR := by
    rcases hR0.lt_or_eq with h | h
    · have : sR ≤ (sbar - pR) / t := by
        rcases le_max_iff.1 hR1 with h' | h' <;> linarith
      rw [le_div_iff₀ ht] at this
      exact mul_le_mul_of_nonneg_right (by linarith) hR0
    · rw [← h]; simp
  have hfin : (sbar - t * sL) * sL + (sbar - t * sR) * sR ≤ sbar - t / 2 := by
    nlinarith [sq_nonneg (sL - sR), mul_nonneg (by linarith : 0 ≤ 1 - (sL + sR))
      (by nlinarith : 0 ≤ sbar - t * (1 + (sL + sR)) / 2)]
  have e : mono2Profit sbar t pL pR = pL * sL + pR * sR := rfl
  linarith

open MeasureTheory TIO.ProductDifferentiation in
/-- **Claim** (Tirole, §8.6.2.1, p. 347). Unit demands, `s̄ > 2t`, `c = 0`: the one-store
monopoly profit is `Π₀ᵐ = s̄ − t` (global optimum, at `p = s̄ − t`), the two-store monopoly
profit is `Π₁ᵐ = s̄ − t/2` (global optimum over both prices, at `p = s̄ − t/2`), and the duopoly
profit is `Πᵈ = t/2` (Ch 7's (7.1)–(7.2), whose prices `t` cover the market since `s̄ > 3t/2`);
hence `Π₁ᵐ > Π₀ᵐ` and `Π₁ᵐ > 2Πᵈ`. -/
theorem claim_8_6_q {sbar t : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) :
    (∀ p, mono1Profit sbar t p ≤ sbar - t) ∧ mono1Profit sbar t (sbar - t) = sbar - t ∧
      (∀ pL pR, mono2Profit sbar t pL pR ≤ sbar - t / 2) ∧
      mono2Profit sbar t (sbar - t / 2) (sbar - t / 2) = sbar - t / 2 ∧
      ShortRunPriceCompetition.IsNashPair (linProfit₁ t 0) (linProfit₂ t 0) t t ∧
      linProfit₁ t 0 t t = t / 2 ∧ linProfit₂ t 0 t t = t / 2 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, min (linCost t t 0 x) (linCost t t 1 x) ≤ sbar) ∧
      sbar - t < sbar - t / 2 ∧ 2 * (t / 2) < sbar - t / 2 := by
  refine ⟨fun p => ?_, ?_, mono2_bound ht hs, ?_, ?_, ?_, ?_, fun x hx => ?_, by linarith,
    by linarith⟩
  · rw [mono1Profit, mono1_demand ht]
    set m := (sbar - p) / t with hm
    have hp : p = sbar - t * m := by rw [hm]; field_simp; ring
    rcases le_total m 0 with h | h
    · rw [clamp01_of_nonpos h]; linarith
    rcases le_total m 1 with h' | h'
    · rw [clamp01_of_mem h h', hp]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - m) (by nlinarith : 0 ≤ sbar - t * (m + 1))]
    · rw [clamp01_of_one_le h', hp]; nlinarith
  · rw [mono1Profit, mono1_demand ht, show (sbar - (sbar - t)) / t = 1 by field_simp; ring,
      clamp01_of_one_le le_rfl, mul_one]
  · have hL : cityDemand sbar (linCost t (sbar - t / 2) 0) (linCost t (sbar - t / 2) 1) =
        1 / 2 := by
      unfold cityDemand
      rw [lc_set_congr (Q := fun x => x ≤ 1 / 2), lc_vol_le,
        clamp01_of_mem (by norm_num) (by norm_num)]
      intro x hx
      rw [linCost, linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])]
      constructor
      · rintro ⟨h1, -⟩; nlinarith
      · intro h; constructor <;> nlinarith
    have hR : mono2Right sbar t (sbar - t / 2) (sbar - t / 2) = 1 / 2 := by
      unfold mono2Right
      have hset : {x | x ∈ Set.Icc (0 : ℝ) 1 ∧
          linCost t (sbar - t / 2) 1 x < linCost t (sbar - t / 2) 0 x ∧
          linCost t (sbar - t / 2) 1 x ≤ sbar} = Set.Ioc (1 / 2) 1 := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, linCost]
        constructor
        · rintro ⟨⟨h0, h1⟩, h2, -⟩
          rw [sub_zero, abs_of_nonneg h0, abs_of_nonpos (by linarith)] at h2
          exact ⟨by nlinarith, h1⟩
        · rintro ⟨h0, h1⟩
          rw [sub_zero, abs_of_nonneg (a := x) (by linarith),
            abs_of_nonpos (a := x - 1) (by linarith)]
          exact ⟨⟨by linarith, h1⟩, by nlinarith, by nlinarith⟩
      rw [hset, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    rw [mono2Profit, duoProfitL, duoProfitR, hL, hR]
    ring
  · have := (eq_7_1 (c := 0) ht).2.1
    rwa [zero_add] at this
  · have := (eq_7_2 (c := 0) ht).2.2.1
    rwa [zero_add] at this
  · have := (eq_7_2 (c := 0) ht).2.2.2
    rwa [zero_add] at this
  · rcases le_total x (1 / 2) with h | h
    · refine (min_le_left _ _).trans ?_
      rw [linCost, sub_zero, abs_of_nonneg hx.1]; nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [linCost, abs_of_nonpos (by linarith [hx.2])]; nlinarith

/-- **Claim** (Tirole, §8.6.2.1, pp. 348–349), the efficiency effect. A monopolist with both
stores can replicate the competing firms' prices and earns the duopolists' joint profit
(`mono2Profit = duoProfitL + duoProfitR`), so their joint profit at any prices is at most
`Π₁ᵐ = s̄ − t/2`; here `Π₁ᵐ − Πᵈ > Πᵈ`, and in present values the incumbent's loss from entry
exceeds the entrant's gain at every date: `L₁ − F₁ > L₂`. -/
theorem claim_8_6_v {sbar t r T f P0 : ℝ} (ht : 0 < t) (hs : 2 * t < sbar) (hr : 0 < r) :
    (∀ pL pR, mono2Profit sbar t pL pR = duoProfitL sbar t pL pR + duoProfitR sbar t pR pL) ∧
      (∀ pL pR, duoProfitL sbar t pL pR + duoProfitR sbar t pR pL ≤ sbar - t / 2) ∧
      t / 2 < (sbar - t / 2) - t / 2 ∧
      ∀ t₁, ppL₂ r T f (t / 2) t₁ <
        ppL₁ r T f P0 (sbar - t / 2) t₁ - ppF₁ r T P0 (t / 2) t₁ :=
  ⟨fun _ _ => rfl, fun pL pR => mono2_bound ht hs pL pR, by linarith,
    pp_L₂_lt_L₁_sub_F₁ hr (by linarith)⟩

/-! ## Rent dissipation and social waste (p. 349, fn 91) -/

/-- **Footnote 91** (Tirole, p. 349). With the market covered, the average transport cost is
`∫₀¹ tx dx = t/2` with one store and `∫₀¹ t·min(x, 1 − x) dx = t/4` with two, so the flow
welfare gain of the right-end store before `T` is `t/4`, below the flow cost `rf > Πᵈ = t/2`. -/
theorem footnote_8_91 {t r f : ℝ} (ht : 0 < t) (hr : 0 < r) (hf1 : t / 2 / r < f) :
    (∫ x in (0 : ℝ)..1, t * x) = t / 2 ∧ (∫ x in (0 : ℝ)..1, t * min x (1 - x)) = t / 4 ∧
      t / 2 - t / 4 = t / 4 ∧ t / 4 < t / 2 ∧ t / 2 < r * f := by
  refine ⟨?_, ?_, by ring, by linarith, pp_rf hr hf1⟩
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · have hc : Continuous fun x : ℝ => t * min x (1 - x) :=
      continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : ∫ x in (0 : ℝ)..(1 / 2), t * min x (1 - x) = ∫ x in (0 : ℝ)..(1 / 2), t * x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_left (by linarith [hx.2])]
    have h2 : ∫ x in (1 / 2 : ℝ)..1, t * min x (1 - x) = ∫ x in (1 / 2 : ℝ)..1, (t - t * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [min_eq_right (by linarith [hx.1])]
      ring
    rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => t * x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Social value at date `0` of building the right-end store at `s ≤ T` (Tirole, p. 349, fn 91):
the transport saving `t/4` per unit of time until `T`, `2·t/4` after, minus the building cost. -/
noncomputable def ppWelfare (r T f t s : ℝ) : ℝ :=
  pvFlow r s T (t / 4) + pvTail r T (t / 2) - f * Real.exp (-r * s)

/-- **Claim** (Tirole, §8.6.2.1, p. 349). In the unit-demand example (`Πᵈ = t/2`), the
monopolist's rent is dissipated by preempting at `T₂` rather than investing at `T`
(`L₁(T₂) < L₁(T)`), although not fully (`L₁(T₂) > F₁(T₂)`), and the dissipation is socially
wasteful: the social value of the store rises with its date up to `T`, so building at `T₂` is
worse than at `T` (a planner would eliminate the threat of entry). -/
theorem claim_8_6_w {r T f t P0 P1 : ℝ} (hr : 0 < r) (ht : 0 < t) (hf2 : f < 2 * (t / 2) / r)
    (hf0 : t / 2 * (1 + Real.exp (-r * T)) / r < f) (hP : 2 * (t / 2) < P1)
    (hP10 : P1 - P0 < r * f) :
    ppL₁ r T f P0 P1 (ppT₂ r T f (t / 2)) < ppL₁ r T f P0 P1 T ∧
      ppF₁ r T P0 (t / 2) (ppT₂ r T f (t / 2)) < ppL₁ r T f P0 P1 (ppT₂ r T f (t / 2)) ∧
      StrictMonoOn (ppWelfare r T f t) (Set.Iic T) ∧
      ppWelfare r T f t (ppT₂ r T f (t / 2)) < ppWelfare r T f t T := by
  have hPd : 0 < t / 2 := by linarith
  obtain ⟨-, hlt, -, -, -⟩ := claim_8_6_T2 hr hPd hf2 hf0
  have hf : t / 2 < r * f := by nlinarith [Real.exp_pos (-r * T), pp_rf0 hr hf0]
  have hk : t / 4 / r - f < 0 := by
    have : t / 4 / r < f := by rw [div_lt_iff₀ hr]; linarith
    linarith
  have e : ∀ s, ppWelfare r T f t s =
      t / 4 * Real.exp (-r * T) / r + Real.exp (-r * s) * (t / 4 / r - f) := fun s => by
    rw [ppWelfare, pvFlow_eq hr.ne', pvTail_eq hr]; field_simp; ring
  have hmono : StrictMonoOn (ppWelfare r T f t) (Set.Iic T) := by
    intro a _ b _ hab
    rw [e a, e b]
    have := mul_lt_mul_of_neg_right (pp_exp_lt hr hab) hk
    linarith
  exact ⟨(claim_8_6_t hr hP10).2 _ hlt, (claim_8_6_s hr hPd hf2 hf0 hP).2 _ le_rfl, hmono,
    hmono (Set.mem_Iic.2 hlt.le) (Set.mem_Iic.2 le_rfl) hlt⟩

/-! ## Is spatial preemption credible? (§8.6.2.2, pp. 349–350) -/

/-- Share of the right-end demand won by a seller charging `o` against a rival at the same
location charging `o'` (homogeneous Bertrand): all of it if cheaper, half on a tie. -/
noncomputable def mpShare (o o' : ℝ) : ℝ := if o < o' then 1 else if o = o' then 1 / 2 else 0

open TIO.ProductDifferentiation in
/-- Demand of the left store (apples in Exercise 8.10) at price `p` against the lowest
right-end price `q`, covered market: `clamp((q − p + t)/2t)` (Ch 7, `mpLeft_eq`). -/
noncomputable def mpLeft (t p q : ℝ) : ℝ := clamp01 ((q - p + t) / (2 * t))

/-- Firm 1's flow profit with stores at both ends (prices `a = (p, o₁)`), firm 2 at the right
end charging `o₂` (Tirole, p. 349; Exercise 8.10(iii)), unit cost `c`. -/
noncomputable def mpProfit₁ (t c : ℝ) (a : ℝ × ℝ) (o₂ : ℝ) : ℝ :=
  (a.1 - c) * mpLeft t a.1 (min a.2 o₂) +
    (a.2 - c) * mpShare a.2 o₂ * (1 - mpLeft t a.1 (min a.2 o₂))

/-- Firm 2's flow profit at the right end, charging `o₂` against firm 1's prices `a`. -/
noncomputable def mpProfit₂ (t c o₂ : ℝ) (a : ℝ × ℝ) : ℝ :=
  (o₂ - c) * mpShare o₂ a.2 * (1 - mpLeft t a.1 (min a.2 o₂))

open TIO.ProductDifferentiation in
/-- Bridge to Ch 7: the left-store demand is the covered-market demand of the linear city
with stores at the extremes, for quadratic and for linear transport costs. -/
theorem mpLeft_eq {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    mpLeft t p q = coveredDemand (quadCost t p 0) (quadCost t q 1) ∧
      mpLeft t p q = coveredDemand (linCost t p 0) (linCost t q 1) := by
  have h := lc_demand₁ ht (show (0 : ℝ) + 0 < 1 by norm_num) p q
  rw [sub_zero, lc_xq_zero ht] at h
  rw [(claim_7_1_a_remark t p q).1, h]
  exact ⟨rfl, rfl⟩

theorem mp_share_term {c o X : ℝ} (hX : 0 ≤ X) : (o - c) * mpShare o c * X ≤ 0 := by
  unfold mpShare
  split_ifs with h1 h2
  · nlinarith
  · rw [h2]; simp
  · simp

open TIO.ProductDifferentiation in
/-- The right-end Bertrand game with firm 1 present at both ends: `(p₁, o₁) = (c + t/2, c)`,
`o₂ = c` is a Nash equilibrium (global best responses); firm 1 earns `t/8` (at its left store
only), firm 2 earns `0`. -/
theorem mp_nash {t c : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (mpProfit₁ t c) (mpProfit₂ t c) (c + t / 2, c) c ∧
      mpProfit₁ t c (c + t / 2, c) c = t / 8 ∧ mpProfit₂ t c c (c + t / 2, c) = 0 := by
  have hL : mpLeft t (c + t / 2) c = 1 / 4 := by
    rw [mpLeft, show (c - (c + t / 2) + t) / (2 * t) = 1 / 4 by field_simp; ring]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  have hv : mpProfit₁ t c (c + t / 2, c) c = t / 8 := by
    simp only [mpProfit₁, min_self, hL, sub_self, zero_mul]
    ring
  have hv2 : mpProfit₂ t c c (c + t / 2, c) = 0 := by simp [mpProfit₂]
  refine ⟨⟨fun b => ?_, fun o => ?_⟩, hv, hv2⟩
  · obtain ⟨p, o⟩ := b
    rw [hv]
    have hX : 0 ≤ 1 - mpLeft t p (min o c) := by
      have := clamp01_le_one ((min o c - p + t) / (2 * t)); unfold mpLeft; linarith
    have h1 := mp_share_term (c := c) (o := o) hX
    have h2 : (p - c) * mpLeft t p (min o c) ≤ t / 8 := by
      rcases le_or_gt p c with hp | hp
      · have := clamp01_nonneg ((min o c - p + t) / (2 * t))
        unfold mpLeft
        nlinarith
      · have hmono : mpLeft t p (min o c) ≤ mpLeft t p c := by
          unfold mpLeft clamp01
          gcongr
          exact min_le_right _ _
        have hbr := (lcg_br_interior (K := t) (c := c) (q := c) ht (by linarith)
          (by linarith)).2.1 p
        have he : lcgProfit t t c p c = (p - c) * mpLeft t p c := by
          rw [lcgProfit, mpLeft, show c + t - p = c - p + t by ring]
        rw [he, (lcg_br_interior (K := t) (c := c) (q := c) ht (by linarith)
          (by linarith)).1, show (c + t - c) ^ 2 / (8 * t) = t / 8 by field_simp; ring] at hbr
        nlinarith
    change (p - c) * mpLeft t p (min o c) + (o - c) * mpShare o c * (1 - mpLeft t p (min o c))
      ≤ t / 8
    linarith
  · rw [hv2]
    have hX : 0 ≤ 1 - mpLeft t (c + t / 2) (min c o) := by
      have := clamp01_le_one ((min c o - (c + t / 2) + t) / (2 * t)); unfold mpLeft; linarith
    exact mp_share_term hX

/-- Firm 1's payoff in the stay/exit game for the right-end location (`true` = stay; Tirole,
p. 349): `a` if both stay, `d` if it exits and firm 2 stays, `M` if it stays alone, `M₀` if
both exit; an exit recoups `ρ` (`ρ = 0` in the text, `ρ > 0` in fn 92). -/
def exitPay₁ (a d M M₀ ρ : ℝ) (s₁ s₂ : Bool) : ℝ :=
  if s₁ then (if s₂ then a else M) else (if s₂ then d else M₀) + ρ

/-- Firm 2's payoff: `0` if both stay, `d₂` if it stays alone, `ρ` if it exits. -/
def exitPay₂ (d₂ ρ : ℝ) (s₂ s₁ : Bool) : ℝ := if s₂ then (if s₁ then 0 else d₂) else ρ

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- The stay/exit game without recoup: exiting is weakly dominated for firm 2, and the unique
Nash equilibrium in which firm 2 does not play a weakly dominated strategy has firm 1 exit and
firm 2 stay (when `a < d` and `d₂ > 0`, whatever `M`, `M₀`). -/
theorem exit_game {a d M M₀ d₂ : ℝ} (had : a < d) (hd₂ : 0 < d₂) :
    WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 false ∧
      ∀ s₁ s₂, (ShortRunPriceCompetition.IsNashPair (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0) s₁ s₂ ∧
        ¬ WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 s₂) ↔
        s₁ = false ∧ s₂ = true := by
  have hWD : WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 false := by
    rw [bcGame_weaklyDominated_one]
    refine ⟨true, fun r => ?_, false, ?_⟩
    · cases r <;> simp [exitPay₂, hd₂.le]
    · simp [exitPay₂, hd₂]
  have hND : ¬ WeaklyDominated (bcGame Bool (exitPay₁ a d M M₀ 0) (exitPay₂ d₂ 0)) 1 true := by
    rw [bcGame_weaklyDominated_one]
    rintro ⟨s', hall, r, hr⟩
    cases s'
    · have := hall false; simp [exitPay₂] at this; linarith
    · exact lt_irrefl _ hr
  refine ⟨hWD, fun s₁ s₂ => ⟨fun ⟨hN, hW⟩ => ?_, ?_⟩⟩
  · cases s₂
    · exact absurd hWD hW
    · cases s₁
      · exact ⟨rfl, rfl⟩
      · have := hN.1 false; simp [exitPay₁] at this; linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hND⟩
    · cases b <;> simp [exitPay₁, had.le]
    · cases b <;> simp [exitPay₂, hd₂.le]

open MWG.SimultaneousMoveGames MWG.MarketPower TIO.ProductDifferentiation in
/-- **Claim** (Tirole, §8.6.2.2, pp. 349–350), linear transport costs. With firm 1 at both
ends and firm 2 at the right end, Bertrand competition at the right end drives its price to
`c`; firm 1 earns only its left-store profit `t/8 > 0` (firm 2 earns `0`). If firm 1 exits the
right end the duopoly prices are `c + t` and it earns `t/2`, a gain of `3t/8`, while firm 2
gains nothing by exiting. In the stay/exit game exiting is weakly dominated for firm 2, and
the unique equilibrium in undominated strategies has firm 1 exit and firm 2 stay: a duopoly.
(`M`, `M₀`: firm 1's payoffs if firm 2 exits, irrelevant to the conclusion.) -/
theorem claim_8_6_x {t c M M₀ : ℝ} (ht : 0 < t) :
    (∀ p q, mpLeft t p q = coveredDemand (linCost t p 0) (linCost t q 1)) ∧
      ShortRunPriceCompetition.IsNashPair (mpProfit₁ t c) (mpProfit₂ t c) (c + t / 2, c) c ∧
      mpProfit₁ t c (c + t / 2, c) c = t / 8 ∧ 0 < t / 8 ∧ mpProfit₂ t c c (c + t / 2, c) = 0 ∧
      ShortRunPriceCompetition.IsNashPair (linProfit₁ t c) (linProfit₂ t c) (c + t) (c + t) ∧
      linProfit₁ t c (c + t) (c + t) = t / 2 ∧ linProfit₂ t c (c + t) (c + t) = t / 2 ∧
      t / 2 - t / 8 = 3 * t / 8 ∧
      WeaklyDominated (bcGame Bool (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1
        false ∧
      ∀ s₁ s₂, (ShortRunPriceCompetition.IsNashPair (exitPay₁ (t / 8) (t / 2) M M₀ 0)
        (exitPay₂ (t / 2) 0) s₁ s₂ ∧ ¬ WeaklyDominated (bcGame Bool
          (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1 s₂) ↔
        s₁ = false ∧ s₂ = true := by
  obtain ⟨hN, h1, h2⟩ := mp_nash (c := c) ht
  obtain ⟨hWD, hU⟩ := exit_game (M := M) (M₀ := M₀) (by linarith : t / 8 < t / 2)
    (by linarith : 0 < t / 2)
  exact ⟨fun p q => (mpLeft_eq ht p q).2, hN, h1, by positivity, h2, (eq_7_1 ht).2.1,
    (eq_7_2 ht).2.2.1, (eq_7_2 ht).2.2.2, by ring, hWD, hU⟩

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **Footnote 92** (Tirole, p. 350). Firm 2 guarantees itself zero by charging `c`, whatever
firm 1 does. If an exit recoups part `ρ > 0` of the building cost, exiting is no longer weakly
dominated for firm 2, but firm 1 still gains more by exiting than firm 2 (`t/2 + ρ − t/8 > ρ`).
(The mixed-strategy war of attrition that results is OPEN.) -/
theorem footnote_8_92 {t c M M₀ ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    (∀ a, mpProfit₂ t c c a = 0) ∧
      ¬ WeaklyDominated (bcGame Bool (exitPay₁ (t / 8) (t / 2) M M₀ ρ) (exitPay₂ (t / 2) ρ)) 1
        false ∧
      exitPay₂ (t / 2) ρ false true - exitPay₂ (t / 2) ρ true true <
        exitPay₁ (t / 8) (t / 2) M M₀ ρ false true - exitPay₁ (t / 8) (t / 2) M M₀ ρ true true := by
  refine ⟨fun a => by simp [mpProfit₂], ?_, ?_⟩
  · rw [bcGame_weaklyDominated_one]
    rintro ⟨s', hall, r, hr⟩
    cases s'
    · exact lt_irrefl _ hr
    · have := hall true; simp [exitPay₂] at this; linarith
  · simp [exitPay₁, exitPay₂]; linarith

/-- Firm 1's payoff if it builds the right-end store at `t₁ < T`, firm 2 enters there at `T`
and firm 1 then exits immediately (Tirole, p. 350): monopoly flows `Π₀ᵐ`, then `Π₁ᵐ` until `T`,
then the duopoly flow `2Πᵈ` from its left store. -/
noncomputable def ppBuildExit (r T f P0 P1 Pd t₁ : ℝ) : ℝ :=
  pvFlow r 0 t₁ P0 + pvFlow r t₁ T P1 + pvTail r T (2 * Pd) - f * Real.exp (-r * t₁)

/-- **Claim** (Tirole, §8.6.2.2, p. 350). Since firm 2 kicks firm 1 out of the right end
immediately if both are there, firm 1 never builds there: building at any `t₁ < T` and being
entered (and exiting) at `T` is worse than never building (`F₁(T)`), when `Π₁ᵐ − Π₀ᵐ < rf`;
and firm 2's best entry date is `T` (`claim_8_6_r`). No preemption occurs. -/
theorem claim_8_6_y {r T f P0 P1 Pd : ℝ} (hr : 0 < r) (hP : P0 < P1) (hP10 : P1 - P0 < r * f)
    (hf1 : Pd / r < f) (hf2 : f < 2 * Pd / r) :
    (∀ t₁, t₁ < T → ppBuildExit r T f P0 P1 Pd t₁ < ppF₁ r T P0 Pd T) ∧
      ∀ t₁, t₁ ≠ T → ppL₂ r T f Pd t₁ < ppL₂ r T f Pd T := by
  refine ⟨fun t₁ ht => ?_, (claim_8_6_r hr hf1 hf2).2.2⟩
  have hE := Real.exp_pos (-r * t₁)
  have hET := Real.exp_pos (-r * T)
  have key : ppBuildExit r T f P0 P1 Pd t₁ - ppF₁ r T P0 Pd T =
      ((P1 - P0) * (Real.exp (-r * t₁) - Real.exp (-r * T)) - r * f * Real.exp (-r * t₁)) / r := by
    rw [ppBuildExit, ppF₁_of_ge hr le_rfl, pvFlow_eq hr.ne', pvFlow_eq hr.ne', pvTail_eq hr,
      mul_zero, Real.exp_zero]
    field_simp
    ring
  have : (P1 - P0) * (Real.exp (-r * t₁) - Real.exp (-r * T)) - r * f * Real.exp (-r * t₁) < 0 := by
    nlinarith [mul_pos (sub_pos.2 hP) hET, mul_lt_mul_of_pos_right hP10 hE]
  have := div_neg_of_neg_of_pos this hr
  linarith

/-! ## Exercise 8.10 (p. 350; Answer p. 355) -/

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (i)** (Tirole, p. 350), via Ch 7's `claim_7_1_a`. A consumer at `x` prefers
the apple (`s̄ − tx² − p₁`) to the orange (`s̄ − t(1 − x)² − p₂`) iff `p₁ + tx² ≤ p₂ + t(1 − x)²`;
the indifferent consumer is `x = (p₂ − p₁ + t)/2t`, and for `|p₂ − p₁| ≤ t` the (covered-market)
demands are `D₁ = (p₂ − p₁ + t)/2t`, `D₂ = (p₁ − p₂ + t)/2t`. -/
theorem exercise_8_10_i {t p₁ p₂ : ℝ} (ht : 0 < t) :
    (∀ x, p₁ + t * x ^ 2 = p₂ + t * (1 - x) ^ 2 ↔ x = (p₂ - p₁ + t) / (2 * t)) ∧
      (p₂ - p₁ ≤ t → p₁ - p₂ ≤ t →
        coveredDemand (quadCost t p₁ 0) (quadCost t p₂ 1) = (p₂ - p₁ + t) / (2 * t) ∧
          coveredDemand (quadCost t p₂ 1) (quadCost t p₁ 0) = (p₁ - p₂ + t) / (2 * t)) :=
  claim_7_1_a ht

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (ii)** (Tirole, p. 350), via Ch 7's (7.1)–(7.2): the unique Bertrand
equilibrium is `p₁ = p₂ = c + t`, with profits `t/2` each. -/
theorem exercise_8_10_ii {t c : ℝ} (ht : 0 < t) :
    ShortRunPriceCompetition.IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0)
        (c + t) (c + t) ∧
      (∀ p₁ p₂, ShortRunPriceCompetition.IsNashPair (quadProfit₁ t c 0 0) (quadProfit₂ t c 0 0)
        p₁ p₂ → p₁ = c + t ∧ p₂ = c + t) ∧
      quadProfit₁ t c 0 0 (c + t) (c + t) = t / 2 ∧ quadProfit₂ t c 0 0 (c + t) (c + t) = t / 2 :=
  ⟨(eq_7_1 ht).1, fun p₁ p₂ h => (eq_7_1 ht).2.2 p₁ p₂ (Or.inl h), (eq_7_2 ht).1,
    (eq_7_2 ht).2.1⟩

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (iii)** (Tirole, p. 350; Answer p. 355). Firm 1 sells apples and oranges,
firm 2 oranges. In the Bertrand equilibrium the orange price is `c`, the apple price
`p₁ = c + t/2` (global best response to the residual demand `(c + t − p₁)/2t`), and firm 1's
profit is `Π¹ = t/8`, a quarter of the `t/2` of (ii): competition in oranges drives their price
down to cost, which lowers the residual demand for apples. -/
theorem exercise_8_10_iii {t c : ℝ} (ht : 0 < t) :
    (∀ p q, mpLeft t p q = coveredDemand (quadCost t p 0) (quadCost t q 1)) ∧
      ShortRunPriceCompetition.IsNashPair (mpProfit₁ t c) (mpProfit₂ t c) (c + t / 2, c) c ∧
      mpProfit₁ t c (c + t / 2, c) c = t / 8 ∧ mpProfit₂ t c c (c + t / 2, c) = 0 ∧
      quadProfit₁ t c 0 0 (c + t) (c + t) = 4 * mpProfit₁ t c (c + t / 2, c) c := by
  obtain ⟨hN, h1, h2⟩ := mp_nash (c := c) ht
  refine ⟨fun p q => (mpLeft_eq ht p q).1, hN, h1, h2, ?_⟩
  rw [(eq_7_2 ht).1, h1]; ring

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **Exercise 8.10 (iv)** (Tirole, p. 350; Answer p. 355), present values at rate `r`. With
firm 1 in both markets and firm 2 in oranges, firm 1 gains `t/2 − t/8 = 3t/8` per unit of
time (`3t/8r` in present value) by exiting the orange market, firm 2 gains nothing by exiting;
exiting is weakly dominated for firm 2 and in the undominated equilibrium firm 1 exits.
Anticipating this, firm 2 enters the orange market even if firm 1 is in both markets as long
as its (sunk) entry cost `E` does not exceed the present value `t/2r` of its duopoly profit. -/
theorem exercise_8_10_iv {t r M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r) :
    t / 2 - t / 8 = 3 * t / 8 ∧ pvTail r 0 (3 * t / 8) = 3 * t / (8 * r) ∧
      exitPay₂ (t / 2) 0 false true - exitPay₂ (t / 2) 0 true true = 0 ∧
      WeaklyDominated (bcGame Bool (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1
        false ∧
      (∀ s₁ s₂, (ShortRunPriceCompetition.IsNashPair (exitPay₁ (t / 8) (t / 2) M M₀ 0)
        (exitPay₂ (t / 2) 0) s₁ s₂ ∧ ¬ WeaklyDominated (bcGame Bool
          (exitPay₁ (t / 8) (t / 2) M M₀ 0) (exitPay₂ (t / 2) 0)) 1 s₂) ↔
        s₁ = false ∧ s₂ = true) ∧
      ∀ E, 0 ≤ pvTail r 0 (t / 2) - E ↔ E ≤ t / (2 * r) := by
  obtain ⟨hWD, hU⟩ := exit_game (M := M) (M₀ := M₀) (by linarith : t / 8 < t / 2)
    (by linarith : 0 < t / 2)
  have hpv : ∀ P, pvTail r 0 P = P / r := fun P => by
    rw [pvTail_eq hr, mul_zero, Real.exp_zero, mul_one]
  refine ⟨by ring, by rw [hpv]; field_simp, by simp [exitPay₂], hWD, hU, fun E => ?_⟩
  rw [hpv, show t / 2 / r = t / (2 * r) by field_simp]
  constructor <;> intro h <;> linarith

/-- **Exercise 8.10 (iv), printed answer** (Tirole, p. 355): "as long as the entry cost does not
exceed `t/2`" compares the sunk (stock) entry cost with a flow profit. Read literally it is
wrong: with `r = 2`, `t = 1` an entry cost `E = 2/5 ≤ t/2` exceeds the present value `1/4` of
the entrant's duopoly profit. -/
theorem exercise_8_10_iv_printed_false :
    (2 : ℝ) / 5 ≤ 1 / 2 ∧ pvTail 2 0 (1 / 2) - 2 / 5 < 0 := by
  rw [pvTail_eq two_pos, mul_zero, Real.exp_zero]
  norm_num

/-! ## Do monopolies persist? (§8.6.2.3, pp. 350–352) -/

open TIO.ShortRunPriceCompetition in
/-- Linear Cournot duopoly `P = a − Q`, constant unit costs: the equilibrium
`qᵢ = (a − 2cᵢ + cⱼ)/3` (global best responses) with profits `qᵢ²`. -/
theorem pp_cournot_lin {a c₁ c₂ : ℝ} (h1 : 0 ≤ a - 2 * c₁ + c₂) (h2 : 0 ≤ a - 2 * c₂ + c₁) :
    IsCourEqm (fun Q => a - Q) (fun q => c₁ * q) (fun q => c₂ * q)
        ((a - 2 * c₁ + c₂) / 3) ((a - 2 * c₂ + c₁) / 3) ∧
      courProfit (fun Q => a - Q) (fun q => c₁ * q) ((a - 2 * c₁ + c₂) / 3)
        ((a - 2 * c₂ + c₁) / 3) = ((a - 2 * c₁ + c₂) / 3) ^ 2 ∧
      courProfit (fun Q => a - Q) (fun q => c₂ * q) ((a - 2 * c₂ + c₁) / 3)
        ((a - 2 * c₁ + c₂) / 3) = ((a - 2 * c₂ + c₁) / 3) ^ 2 := by
  refine ⟨⟨⟨by linarith, fun y _ => ?_⟩, ⟨by linarith, fun y _ => ?_⟩⟩, ?_, ?_⟩ <;>
    simp only [courProfit]
  · nlinarith [sq_nonneg (y - (a - 2 * c₁ + c₂) / 3)]
  · nlinarith [sq_nonneg (y - (a - 2 * c₂ + c₁) / 3)]
  · ring
  · ring

open TIO.ShortRunPriceCompetition in
/-- **Footnote 93** (Tirole, p. 350), with the demand `P = 10 − Q` (our choice; the book gives
none). Initial Cournot duopoly with unit costs `1` (big firm) and `3` (small firm); a
technology with unit cost `2` would be used only by firm 2. Firm 1's stake in keeping it from
firm 2 (`(11/3)² − (10/3)² = 7/3`) is smaller than firm 2's gain from acquiring it
(`(7/3)² − (5/3)² = 8/3`): the big firm need not preempt. If instead firm 2 starts with a large
cost (`6`: it is inactive, firm 1 is an unconstrained monopolist earning `81/4`), firm 1's stake
`81/4 − 100/9` exceeds firm 2's gain `49/9`, as the monopoly profit exceeds the duopoly
industry profit (efficiency effect). -/
theorem footnote_8_93 :
    IsCourEqm (fun Q => 10 - Q) (fun q => q) (fun q => 3 * q) (11 / 3) (5 / 3) ∧
      IsCourEqm (fun Q => 10 - Q) (fun q => q) (fun q => 2 * q) (10 / 3) (7 / 3) ∧
      min (1 : ℝ) 2 = 1 ∧
      courProfit (fun Q => 10 - Q) (fun q => q) (11 / 3) (5 / 3) -
          courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3) = 7 / 3 ∧
      courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3) (10 / 3) -
          courProfit (fun Q => 10 - Q) (fun q => 3 * q) (5 / 3) (11 / 3) = 8 / 3 ∧
      (7 : ℝ) / 3 < 8 / 3 ∧
      IsCourEqm (fun Q => 10 - Q) (fun q => q) (fun q => 6 * q) (9 / 2) 0 ∧
      courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0 = 81 / 4 ∧
      courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3) (10 / 3) <
        courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0 -
          courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3) ∧
      courProfit (fun Q => 10 - Q) (fun q => q) (10 / 3) (7 / 3) +
          courProfit (fun Q => 10 - Q) (fun q => 2 * q) (7 / 3) (10 / 3) <
        courProfit (fun Q => 10 - Q) (fun q => q) (9 / 2) 0 := by
  have hA := pp_cournot_lin (a := 10) (c₁ := 1) (c₂ := 3) (by norm_num) (by norm_num)
  have hB := pp_cournot_lin (a := 10) (c₁ := 1) (c₂ := 2) (by norm_num) (by norm_num)
  norm_num at hA hB
  refine ⟨hA.1, hB.1, by norm_num, ?_, ?_, by norm_num, ⟨⟨by norm_num, fun y _ => ?_⟩,
    ⟨le_rfl, fun y hy => ?_⟩⟩, ?_, ?_, ?_⟩ <;> simp only [courProfit] <;> norm_num
  · nlinarith [sq_nonneg (y - 9 / 2)]
  · nlinarith

/-- Payoff in a simultaneous entry game (`true` = enter): `A` if entering alone, `B` if
neither enters, `C` if both enter, `D` if only the rival enters. -/
def entryPay (A B C D : ℝ) (e eo : Bool) : ℝ :=
  if e then (if eo then C else A) else (if eo then D else B)

/-- Expected payoff when the firm enters with probability `x` and its rival with
probability `y`. -/
def mixPay (u : Bool → Bool → ℝ) (x y : ℝ) : ℝ :=
  x * y * u true true + x * (1 - y) * u true false + (1 - x) * y * u false true +
    (1 - x) * (1 - y) * u false false

/-- A natural-monopoly entry game (each firm wants to enter iff the rival does not:
`Bᵢ < Aᵢ`, `Cᵢ < Dᵢ`) has exactly two pure-strategy Nash equilibria, one firm entering. -/
theorem entry_pure {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ} (h1 : B₁ < A₁) (h1' : C₁ < D₁) (h2 : B₂ < A₂)
    (h2' : C₂ < D₂) (e₁ e₂ : Bool) :
    ShortRunPriceCompetition.IsNashPair (entryPay A₁ B₁ C₁ D₁) (entryPay A₂ B₂ C₂ D₂) e₁ e₂ ↔
      (e₁ = true ∧ e₂ = false) ∨ (e₁ = false ∧ e₂ = true) := by
  constructor
  · rintro ⟨hn1, hn2⟩
    cases e₁ <;> cases e₂
    · have := hn1 true; simp [entryPay] at this; linarith
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have := hn1 false; simp [entryPay] at this; linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun b => by cases b <;> simp [entryPay, h1.le],
        fun b => by cases b <;> simp [entryPay, h2'.le]⟩
    · exact ⟨fun b => by cases b <;> simp [entryPay, h1'.le],
        fun b => by cases b <;> simp [entryPay, h2.le]⟩

/-- In the same game the mixed strategies `x₁ = (A₂ − B₂)/((A₂ − B₂) + (D₂ − C₂))`,
`x₂ = (A₁ − B₁)/((A₁ − B₁) + (D₁ − C₁))` (entry probabilities in `(0, 1)`) form a Nash
equilibrium: each firm is indifferent between entering and not. -/
theorem entry_mixed {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ} (h1 : B₁ < A₁) (h1' : C₁ < D₁)
    (h2 : B₂ < A₂) (h2' : C₂ < D₂) :
    0 < (A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂)) ∧ (A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂)) < 1 ∧
      0 < (A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)) ∧ (A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)) < 1 ∧
      (∀ y, mixPay (entryPay A₁ B₁ C₁ D₁) y ((A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁))) =
        mixPay (entryPay A₁ B₁ C₁ D₁) ((A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂)))
          ((A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)))) ∧
      ∀ y, mixPay (entryPay A₂ B₂ C₂ D₂) y ((A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂))) =
        mixPay (entryPay A₂ B₂ C₂ D₂) ((A₁ - B₁) / ((A₁ - B₁) + (D₁ - C₁)))
          ((A₂ - B₂) / ((A₂ - B₂) + (D₂ - C₂))) := by
  have k : ∀ A B C D : ℝ, B < A → C < D → ∀ y y',
      mixPay (entryPay A B C D) y ((A - B) / ((A - B) + (D - C))) =
        mixPay (entryPay A B C D) y' ((A - B) / ((A - B) + (D - C))) := by
    intro A B C D h h' y y'
    have hne : (A - B) + (D - C) ≠ 0 := by linarith
    simp only [mixPay, entryPay]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  have u : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a / (a + b) ∧ a / (a + b) < 1 := fun a b ha hb =>
    ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  obtain ⟨u1, u2⟩ := u (A₂ - B₂) (D₂ - C₂) (by linarith) (by linarith)
  obtain ⟨u3, u4⟩ := u (A₁ - B₁) (D₁ - C₁) (by linarith) (by linarith)
  exact ⟨u1, u2, u3, u4, fun y => k _ _ _ _ h1 h1' y _, fun y => k _ _ _ _ h2 h2' y _⟩

/-- **Claim** (Tirole, §8.6.2.3, p. 351), simultaneous entry into the right end of the linear
city (one-shot, stationary flows after the doubling, present values at rate `r`): firm 1 earns
`2Π₁ᵐ/r − f` entering alone, `2Π₀ᵐ/r` if nobody enters, `2(t/8)/r − f` if both enter (Bertrand
at the right end) and `2Πᵈ/r` if only firm 2 enters; firm 2 earns `2Πᵈ/r − f`, `0`, `−f`, `0`.
With `Π₁ᵐ − Π₀ᵐ = Πᵈ = t/2` and `0 < f < 2Πᵈ/r` there are exactly two pure-strategy
equilibria: the incumbent alone builds (monopoly persists), or the entrant alone builds. -/
theorem claim_8_6_z {sbar t r f : ℝ} (hr : 0 < r) (hf : 0 < f) (hf2 : f < 2 * (t / 2) / r)
    (e₁ e₂ : Bool) :
    ShortRunPriceCompetition.IsNashPair
      (entryPay (2 * (sbar - t / 2) / r - f) (2 * (sbar - t) / r) (2 * (t / 8) / r - f)
        (2 * (t / 2) / r))
      (entryPay (2 * (t / 2) / r - f) 0 (-f) 0) e₁ e₂ ↔
      (e₁ = true ∧ e₂ = false) ∨ (e₁ = false ∧ e₂ = true) := by
  have ht : 0 < t := by
    by_contra h
    have : 2 * (t / 2) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith
  apply entry_pure
  · have : 2 * (sbar - t / 2) / r - 2 * (sbar - t) / r = 2 * (t / 2) / r := by field_simp; ring
    linarith
  · have : 2 * (t / 8) / r < 2 * (t / 2) / r := div_lt_div_of_pos_right (by linarith) hr
    linarith
  · linarith
  · linarith

/-- **Footnote 95** (Tirole, p. 351). In the same simultaneous-entry game there is a third,
mixed-strategy equilibrium in which both firms are indifferent between entering and not. -/
theorem footnote_8_95 {sbar t r f : ℝ} (hr : 0 < r) (hf : 0 < f) (hf2 : f < 2 * (t / 2) / r) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 1 ∧ 0 < x₂ ∧ x₂ < 1 ∧
      (∀ y, mixPay (entryPay (2 * (sbar - t / 2) / r - f) (2 * (sbar - t) / r)
        (2 * (t / 8) / r - f) (2 * (t / 2) / r)) y x₂ =
        mixPay (entryPay (2 * (sbar - t / 2) / r - f) (2 * (sbar - t) / r)
          (2 * (t / 8) / r - f) (2 * (t / 2) / r)) x₁ x₂) ∧
      ∀ y, mixPay (entryPay (2 * (t / 2) / r - f) 0 (-f) 0) y x₁ =
        mixPay (entryPay (2 * (t / 2) / r - f) 0 (-f) 0) x₂ x₁ := by
  have ht : 0 < t := by
    by_contra h
    have : 2 * (t / 2) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    linarith
  have h1 : 2 * (sbar - t) / r < 2 * (sbar - t / 2) / r - f := by
    have : 2 * (sbar - t / 2) / r - 2 * (sbar - t) / r = 2 * (t / 2) / r := by field_simp; ring
    linarith
  have h1' : 2 * (t / 8) / r - f < 2 * (t / 2) / r := by
    have : 2 * (t / 8) / r < 2 * (t / 2) / r := div_lt_div_of_pos_right (by linarith) hr
    linarith
  obtain ⟨a, b, c, d, e, g⟩ := entry_mixed h1 h1' (by linarith : (0 : ℝ) < 2 * (t / 2) / r - f)
    (by linarith : -f < 0)
  exact ⟨_, _, a, b, c, d, e, g⟩

/-- **Claim** (Tirole, §8.6.2.3, p. 352), incomplete information, in a two-type version. The
entrant's building cost is `f_L` or `f_H > f_L` (its private information); its indifference
dates satisfy `T₂(f_L) < T₂(f_H) < T`. The incumbent (cost `f`, `Π₁ᵐ − Π₀ᵐ < rf`) either
preempts at `T₂(f_L)` for sure, or waits until `T₂(f_H)`, being preempted at `T₂(f_L)` by a
low-cost entrant (probability `1 − q`). If the probability `q` of a high cost is close enough to
`1` (but below `1`), waiting is strictly better: the monopoly does not persist with
probability `1 − q > 0`. -/
theorem claim_8_6_aa {r T f P0 P1 Pd fL fH : ℝ} (hr : 0 < r) (hPd : 0 < Pd)
    (hfL0 : Pd * (1 + Real.exp (-r * T)) / r < fL) (hLH : fL < fH) (hfH2 : fH < 2 * Pd / r)
    (hP10 : P1 - P0 < r * f) :
    0 < ppT₂ r T fL Pd ∧ ppT₂ r T fL Pd < ppT₂ r T fH Pd ∧ ppT₂ r T fH Pd < T ∧
      ∃ qbar < 1, ∀ q, qbar < q → q ≤ 1 →
        ppL₁ r T f P0 P1 (ppT₂ r T fL Pd) <
          q * ppL₁ r T f P0 P1 (ppT₂ r T fH Pd) +
            (1 - q) * ppF₁ r T P0 Pd (ppT₂ r T fL Pd) := by
  have h0 := pp_rf0 hr hfL0
  have hfL : Pd < r * fL := by nlinarith [Real.exp_pos (-r * T)]
  have hfH : Pd < r * fH := by nlinarith
  have hpos := ppT₂_pos hr hPd h0
  have hHT := ppT₂_lt (T := T) hr hPd hfH (pp_rf2 hr hfH2)
  have hLH' : ppT₂ r T fL Pd < ppT₂ r T fH Pd := by
    rw [← pp_exp_lt_iff hr, ppT₂_spec hr hPd hfH, ppT₂_spec hr hPd hfL]
    exact div_lt_div_of_pos_left (mul_pos hPd (Real.exp_pos _)) (by linarith) (by nlinarith)
  refine ⟨hpos, hLH', hHT, ?_⟩
  set a := ppL₁ r T f P0 P1 (ppT₂ r T fL Pd)
  set b := ppL₁ r T f P0 P1 (ppT₂ r T fH Pd)
  set c := ppF₁ r T P0 Pd (ppT₂ r T fL Pd)
  have hab : a < b := (claim_8_6_t hr hP10).1 (Set.mem_Iic.2 (by linarith))
    (Set.mem_Iic.2 hHT.le) hLH'
  have hden : 0 < |b - c| + 1 := by positivity
  refine ⟨1 - (b - a) / (|b - c| + 1), by linarith [div_pos (by linarith : 0 < b - a) hden],
    fun q hq hq1 => ?_⟩
  set δ := 1 - q
  have hδ0 : 0 ≤ δ := by linarith
  have hδ : δ * (|b - c| + 1) < b - a := by
    have : δ < (b - a) / (|b - c| + 1) := by linarith
    rwa [lt_div_iff₀ hden] at this
  have h1 : δ * (b - c) ≤ δ * |b - c| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ0
  have h2 : q * b + (1 - q) * c = b - δ * (b - c) := by ring
  rw [h2]
  nlinarith

/-- The hypotheses of `claim_8_6_u` (and `claim_8_6_w`) hold together in the unit-demand
example: `s̄ = 3`, `t = 1` (`Π₀ᵐ = 2`, `Π₁ᵐ = 5/2`, `Πᵈ = 1/2`), `r = 1`, `T = log 2`,
`f = 9/10`. -/
theorem claim_8_6_u_instance :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (9 : ℝ) / 10 < 2 * (1 / 2) / 1 ∧
      1 / 2 * (1 + Real.exp (-1 * Real.log 2)) / 1 < (9 : ℝ) / 10 ∧
      2 * (1 / 2 : ℝ) < 3 - 1 / 2 ∧ (3 - 1 / 2) - (3 - 1 : ℝ) < 1 * (9 / 10) := by
  have h2 : Real.exp (-1 * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log two_pos]; norm_num
  rw [h2]
  norm_num

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises for Chapter 8

Tirole, Review Exercises 28, 29, 30, 32, 33 and 34 (pp. 468–469), the review exercises whose
first tag is `[8]`.

* Exercise 28 (three-firm sequential quantity game, `C(q) = 5 + 2q`, `P = 18 − Q`):
  `IsSeqSPE3` (subgame perfection, three movers), the bridge to the Stackelberg game
  (`review_exercise_28_b`, via `IsStackelbergSPE`). If the fixed cost `5` is unavoidable
  (`C(0) = 5`) the subgame-perfect outcome is `(8, 4, 2)` and it is unique
  (`review_exercise_28_a`); if it is avoidable (`C(0) = 0`), firm 1 deters both rivals with
  `q₁ = 16 − 2√5` (`review_exercise_28_a_avoidable`, with indifferent followers staying out).
* Exercise 29: (i) via `figure_8_10`; (ii)(a) via `exercise_8_8` (false); (ii)(c) via
  `tax_clientele` (ambiguous); (ii)(d) via `claim_8_4_b` (true).
* Exercise 30 (`Dᵢ = 1 − 2pᵢ + pⱼ`): (i) in the perfect equilibrium the incumbent does not
  invest; (ii) with unobserved investment, investing is an equilibrium and not investing is not;
  (iii) investment lowers the entrant's profit from `8/25` to `2/9`.
* Exercise 33(ii): the Areeda–Turner test as a predicate, and its average-variable-cost proxy
  disagreeing with it under increasing marginal cost.
* Exercises 29(ii)(b), 33(iv) and 34 are verbal (source map); 30(iii) (timing), 32 and
  33(i), (iii) are made precise in `ReviewExercisesPrecise`.
-/

namespace TIO.EntryAccommodationExit

/-! ## Exercise 28 -/

/-- **Subgame perfection with three sequential movers** (Tirole, Review Exercise 28, p. 468):
firm 1 chooses `q₁`, firm 2 observes it and plays `s₂`, firm 3 observes both and plays `s₃`;
`Pᵢ(q₁, q₂, q₃)` is firm `i`'s payoff. Each strategy is a best response at every history. -/
def IsSeqSPE3 {A : Type*} (P₁ P₂ P₃ : A → A → A → ℝ) (q₁ : A) (s₂ : A → A) (s₃ : A → A → A) :
    Prop :=
  (∀ a b c, P₃ a b c ≤ P₃ a b (s₃ a b)) ∧
    (∀ a b, P₂ a b (s₃ a b) ≤ P₂ a (s₂ a) (s₃ a (s₂ a))) ∧
    ∀ a, P₁ a (s₂ a) (s₃ a (s₂ a)) ≤ P₁ q₁ (s₂ q₁) (s₃ q₁ (s₂ q₁))

/-- **Review Exercise 28 (b)** (Tirole, p. 468): the game extends the Stackelberg duopoly. With
a dummy third firm (payoff `0`, its move irrelevant to the others) subgame perfection in the
three-firm game is exactly `IsStackelbergSPE` (Ch 8, §8.2). -/
theorem review_exercise_28_b {A : Type*} (P₁ P₂ : A → A → ℝ) (x q₁ : A) (s₂ : A → A) :
    IsSeqSPE3 (fun a b _ => P₁ a b) (fun a b _ => P₂ a b) (fun _ _ _ => 0) q₁ s₂
        (fun _ _ => x) ↔ IsStackelbergSPE P₁ P₂ q₁ s₂ := by
  unfold IsSeqSPE3 IsStackelbergSPE
  simp

/-- Fixed cost unavoidable: `C(q) = 5 + 2q` for all `q ≥ 0`. -/
def rxCostA (q : ℝ) : ℝ := 5 + 2 * q

/-- Fixed cost avoidable: `C(0) = 0`, `C(q) = 5 + 2q` for `q > 0`. -/
noncomputable def rxCostB (q : ℝ) : ℝ := if q = 0 then 0 else 5 + 2 * q

/-- Firm 1's profit `q₁(18 − Q) − C(q₁)`. -/
def rxP₁ (C : ℝ → ℝ) (a b c : SDCap) : ℝ := a.1 * (18 - (a.1 + b.1 + c.1)) - C a.1

/-- Firm 2's profit `q₂(18 − Q) − C(q₂)`. -/
def rxP₂ (C : ℝ → ℝ) (a b c : SDCap) : ℝ := b.1 * (18 - (a.1 + b.1 + c.1)) - C b.1

/-- Firm 3's profit `q₃(18 − Q) − C(q₃)`. -/
def rxP₃ (C : ℝ → ℝ) (a b c : SDCap) : ℝ := c.1 * (18 - (a.1 + b.1 + c.1)) - C c.1

/-- Firm 3's best response, unavoidable fixed cost: `max((16 − q₁ − q₂)/2, 0)`. -/
noncomputable def rxs₃A (a b : SDCap) : SDCap :=
  ⟨max ((16 - a.1 - b.1) / 2) 0, le_max_right _ _⟩

/-- Firm 2's strategy, unavoidable fixed cost: `max((16 − q₁)/2, 0)`. -/
noncomputable def rxs₂A (a : SDCap) : SDCap := ⟨max ((16 - a.1) / 2) 0, le_max_right _ _⟩

theorem rx_eq_of_sq {x y : ℝ} (h : (x - y) ^ 2 ≤ 0) : x = y := by
  have := (pow_eq_zero_iff (n := 2) two_ne_zero).1 (le_antisymm h (sq_nonneg _))
  linarith

theorem rx3A_bound (a b c : SDCap) :
    rxP₃ rxCostA a b c ≤ rxP₃ rxCostA a b (rxs₃A a b) - (c.1 - (rxs₃A a b).1) ^ 2 := by
  obtain ⟨c, hc⟩ := c
  have hv : (rxs₃A a b).1 = max ((16 - a.1 - b.1) / 2) 0 := rfl
  simp only [rxP₃, rxCostA]
  rw [hv]
  rcases le_total 0 (16 - a.1 - b.1) with h | h
  · rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; nlinarith [mul_nonneg hc (by linarith : 0 ≤ -(16 - a.1 - b.1))]

theorem rx2A_bound (a b : SDCap) :
    rxP₂ rxCostA a b (rxs₃A a b) ≤
      rxP₂ rxCostA a (rxs₂A a) (rxs₃A a (rxs₂A a)) - (b.1 - (rxs₂A a).1) ^ 2 / 2 := by
  obtain ⟨b, hb⟩ := b
  have hv2 : (rxs₂A a).1 = max ((16 - a.1) / 2) 0 := rfl
  have hv3 : ∀ y : SDCap, (rxs₃A a y).1 = max ((16 - a.1 - y.1) / 2) 0 := fun _ => rfl
  simp only [rxP₂, rxCostA]
  rw [hv3, hv3, hv2]
  dsimp only
  rcases le_total 0 (16 - a.1) with hA | hA
  · rw [max_eq_left (by linarith : 0 ≤ (16 - a.1) / 2),
      max_eq_left (by linarith : 0 ≤ (16 - a.1 - (16 - a.1) / 2) / 2)]
    rcases le_total 0 (16 - a.1 - b) with hR | hR
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]; nlinarith [mul_nonneg hb (by linarith : 0 ≤ -(16 - a.1 - b))]
  · rw [max_eq_right (by linarith : (16 - a.1) / 2 ≤ 0),
      max_eq_right (by linarith : (16 - a.1 - 0) / 2 ≤ 0),
      max_eq_right (by linarith : (16 - a.1 - b) / 2 ≤ 0)]
    nlinarith [mul_nonneg hb (by linarith : 0 ≤ -(16 - a.1))]

theorem rx1A_bound (a : SDCap) :
    rxP₁ rxCostA a (rxs₂A a) (rxs₃A a (rxs₂A a)) ≤ 11 - (a.1 - 8) ^ 2 / 4 := by
  have hv2 : (rxs₂A a).1 = max ((16 - a.1) / 2) 0 := rfl
  have hv3 : (rxs₃A a (rxs₂A a)).1 = max ((16 - a.1 - (rxs₂A a).1) / 2) 0 := rfl
  simp only [rxP₁, rxCostA]
  rw [hv3, hv2]
  rcases le_total 0 (16 - a.1) with hA | hA
  · rw [max_eq_left (by linarith : 0 ≤ (16 - a.1) / 2),
      max_eq_left (by linarith : 0 ≤ (16 - a.1 - (16 - a.1) / 2) / 2)]
    nlinarith
  · rw [max_eq_right (by linarith : (16 - a.1) / 2 ≤ 0),
      max_eq_right (by linarith : (16 - a.1 - 0) / 2 ≤ 0)]
    nlinarith

/-- **Review Exercise 28 (a)** (Tirole, p. 468), fixed cost unavoidable (`C(0) = 5`). The
strategies `s₃ = max((16 − q₁ − q₂)/2, 0)`, `s₂ = max((16 − q₁)/2, 0)`, `q₁ = 8` form a
subgame-perfect equilibrium with outcome `(q₁, q₂, q₃) = (8, 4, 2)`, price `4` and profits
`11`, `3`, `−1`; every subgame-perfect equilibrium has this outcome. -/
theorem review_exercise_28_a :
    IsSeqSPE3 (rxP₁ rxCostA) (rxP₂ rxCostA) (rxP₃ rxCostA) ⟨8, by norm_num⟩ rxs₂A rxs₃A ∧
      (rxs₂A ⟨8, by norm_num⟩).1 = 4 ∧ (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)).1 = 2 ∧
      rxP₁ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
        (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = 11 ∧
      rxP₂ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
        (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = 3 ∧
      rxP₃ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
        (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = -1 ∧
      ∀ q₁ s₂ s₃, IsSeqSPE3 (rxP₁ rxCostA) (rxP₂ rxCostA) (rxP₃ rxCostA) q₁ s₂ s₃ →
        q₁.1 = 8 ∧ (s₂ q₁).1 = 4 ∧ (s₃ q₁ (s₂ q₁)).1 = 2 := by
  have h2 : (rxs₂A ⟨8, by norm_num⟩).1 = 4 := by
    change max ((16 - 8) / 2) 0 = (4 : ℝ); norm_num
  have h3 : (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)).1 = 2 := by
    change max ((16 - 8 - (rxs₂A ⟨8, by norm_num⟩).1) / 2) 0 = (2 : ℝ)
    rw [h2]; norm_num
  have h1v : rxP₁ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
      (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = 11 := by
    simp only [rxP₁, rxCostA]; rw [h2, h3]; norm_num
  have hspe : IsSeqSPE3 (rxP₁ rxCostA) (rxP₂ rxCostA) (rxP₃ rxCostA) ⟨8, by norm_num⟩ rxs₂A
      rxs₃A := by
    refine ⟨fun a b c => ?_, fun a b => ?_, fun a => ?_⟩
    · have := rx3A_bound a b c; nlinarith [sq_nonneg (c.1 - (rxs₃A a b).1)]
    · have := rx2A_bound a b; nlinarith [sq_nonneg (b.1 - (rxs₂A a).1)]
    · have := rx1A_bound a; nlinarith [sq_nonneg (a.1 - 8)]
  refine ⟨hspe, h2, h3, h1v, ?_, ?_, fun q₁ s₂ s₃ h => ?_⟩
  · simp only [rxP₂, rxCostA]; rw [h2, h3]; norm_num
  · simp only [rxP₃, rxCostA]; rw [h2, h3]; norm_num
  have e3 : s₃ = rxs₃A := by
    funext a b
    apply Subtype.ext
    have h' := h.1 a b (rxs₃A a b)
    have hb := rx3A_bound a b (s₃ a b)
    exact rx_eq_of_sq (by linarith)
  subst e3
  have e2 : s₂ = rxs₂A := by
    funext a
    apply Subtype.ext
    have h' := h.2.1 a (rxs₂A a)
    have hb := rx2A_bound a (s₂ a)
    exact rx_eq_of_sq (by nlinarith)
  subst e2
  have h' := h.2.2 ⟨8, by norm_num⟩
  rw [h1v] at h'
  have hb := rx1A_bound q₁
  have hq : q₁.1 = 8 := rx_eq_of_sq (by nlinarith)
  have hq' : q₁ = ⟨8, by norm_num⟩ := Subtype.ext hq
  subst hq'
  exact ⟨rfl, h2, h3⟩

/-- Firm 3's strategy, avoidable fixed cost: it enters with `(16 − q₁ − q₂)/2` iff this earns a
strictly positive profit (`16 − q₁ − q₂ > 2√5`), and stays out when indifferent. -/
noncomputable def rxs₃B (a b : SDCap) : SDCap :=
  ⟨if 2 * Real.sqrt 5 < 16 - a.1 - b.1 then (16 - a.1 - b.1) / 2 else 0, by
    have := Real.sqrt_nonneg 5
    split_ifs <;> linarith⟩

/-- Firm 2's strategy, avoidable fixed cost (`A = 16 − q₁`): stay out if `A ≤ 2√5` (indifferent
at equality), produce the monopoly quantity `A/2` (which keeps firm 3 out) if
`2√5 < A ≤ 4√5`, and the limit quantity `A − 2√5` otherwise. -/
noncomputable def rxs₂B (a : SDCap) : SDCap :=
  ⟨if 16 - a.1 ≤ 2 * Real.sqrt 5 then 0 else if 16 - a.1 ≤ 4 * Real.sqrt 5 then (16 - a.1) / 2
    else 16 - a.1 - 2 * Real.sqrt 5, by
    have := Real.sqrt_nonneg 5
    split_ifs <;> linarith⟩

theorem rx_sqrt5 : Real.sqrt 5 ^ 2 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  exact ⟨h, by nlinarith, by nlinarith⟩

/-- Firm 1's limit output `16 − 2√5`, avoidable fixed cost. -/
noncomputable def rxq₁B : SDCap :=
  ⟨16 - 2 * Real.sqrt 5, by linarith [rx_sqrt5.2.2]⟩

theorem rxCostB_zero : rxCostB 0 = 0 := by simp [rxCostB]

theorem rxP_B_eq (x y : ℝ) (hx : x ≠ 0) : x * y - rxCostB x = x * y - (5 + 2 * x) := by
  simp only [rxCostB, hx, ↓reduceIte]

theorem rx3B_bound (a b c : SDCap) : rxP₃ rxCostB a b c ≤ rxP₃ rxCostB a b (rxs₃B a b) := by
  obtain ⟨hs5, hs2, -⟩ := rx_sqrt5
  set s := Real.sqrt 5 with hs
  set R := 16 - a.1 - b.1 with hR
  have hv : (rxs₃B a b).1 = if 2 * s < R then R / 2 else 0 := rfl
  have e : ∀ y, 18 - (a.1 + b.1 + y) = R + 2 - y := fun y => by rw [hR]; ring
  obtain ⟨c, hc⟩ := c
  simp only [rxP₃, e]
  rw [hv]
  by_cases h1 : 2 * s < R
  · simp only [h1, ↓reduceIte]
    rw [rxP_B_eq (R / 2) _ (by linarith)]
    by_cases hc0 : c = 0
    · rw [hc0, rxCostB_zero]
      nlinarith [mul_pos (by linarith : 0 < R - 2 * s) (by linarith : 0 < R + 2 * s)]
    · rw [rxP_B_eq _ _ hc0]
      nlinarith [sq_nonneg (c - R / 2)]
  · simp only [h1, ↓reduceIte, rxCostB]
    by_cases hc0 : c = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h1) hc, sq_nonneg (c - s)]

theorem rx2B_bound (a b : SDCap) :
    rxP₂ rxCostB a b (rxs₃B a b) ≤ rxP₂ rxCostB a (rxs₂B a) (rxs₃B a (rxs₂B a)) := by
  obtain ⟨hs5, hs2, hs3⟩ := rx_sqrt5
  set s := Real.sqrt 5 with hs
  set A := 16 - a.1 with hA
  have hA16 : A ≤ 16 := by linarith [a.2]
  have hv2 : (rxs₂B a).1 = if A ≤ 2 * s then 0 else if A ≤ 4 * s then A / 2 else A - 2 * s :=
    rfl
  have hv3 : ∀ y : SDCap, (rxs₃B a y).1 = if 2 * s < A - y.1 then (A - y.1) / 2 else 0 :=
    fun _ => rfl
  have e : ∀ y z, 18 - (a.1 + y + z) = A + 2 - y - z := fun y z => by rw [hA]; ring
  -- the deviation payoff
  have hdev : rxP₂ rxCostB a b (rxs₃B a b) ≤
      if b.1 = 0 then 0 else if 2 * s < A - b.1 then b.1 * (A - b.1) / 2 - 5
        else b.1 * (A - b.1) - 5 := by
    simp only [rxP₂, e, hv3]
    by_cases h1 : b.1 = 0
    · simp [h1, rxCostB]
    · rw [rxP_B_eq _ _ h1]
      by_cases h2 : 2 * s < A - b.1
      · simp only [h1, h2, ↓reduceIte]; nlinarith
      · simp only [h1, h2, ↓reduceIte]; nlinarith
  refine hdev.trans ?_
  have hb := b.2
  simp only [rxP₂, e, hv3, hv2]
  by_cases hA1 : A ≤ 2 * s
  · simp only [hA1, ↓reduceIte, rxCostB, zero_mul, sub_zero]
    split_ifs with h1 h2
    · exact le_rfl
    · linarith
    · nlinarith [sq_nonneg (b.1 - A / 2), mul_le_mul_of_nonneg_left hA1 hb, sq_nonneg (b.1 - s)]
  by_cases hA2 : A ≤ 4 * s
  · have hn : ¬ 2 * s < A - A / 2 := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    rw [rxP_B_eq _ _ (by linarith)]
    split_ifs with h1 h2
    · nlinarith
    · nlinarith [sq_nonneg (b.1 - A / 2)]
    · nlinarith [sq_nonneg (b.1 - A / 2)]
  · have hn : ¬ 2 * s < A - (A - 2 * s) := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    rw [rxP_B_eq _ _ (by linarith)]
    split_ifs with h1 h2
    · nlinarith
    · nlinarith [sq_nonneg (b.1 - A / 2), mul_nonneg (by linarith : 0 ≤ A - 4 * s)
        (by linarith : 0 ≤ 16 - A), mul_nonneg (by linarith : 0 ≤ A - 4 * s)
        (by linarith : 0 ≤ 12 * s - 16)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ b.1 - 2 * s)
        (by linarith : 0 ≤ b.1 - (A - 2 * s))]

theorem rx1B_bound (a : SDCap) :
    rxP₁ rxCostB a (rxs₂B a) (rxs₃B a (rxs₂B a)) ≤ 32 * Real.sqrt 5 - 25 := by
  obtain ⟨hs5, hs2, hs3⟩ := rx_sqrt5
  set s := Real.sqrt 5 with hs
  set A := 16 - a.1 with hA
  have ha := a.2
  have hv2 : (rxs₂B a).1 = if A ≤ 2 * s then 0 else if A ≤ 4 * s then A / 2 else A - 2 * s :=
    rfl
  have hv3 : (rxs₃B a (rxs₂B a)).1 =
      if 2 * s < A - (rxs₂B a).1 then (A - (rxs₂B a).1) / 2 else 0 := rfl
  simp only [rxP₁]
  rw [hv3, hv2]
  by_cases ha0 : a.1 = 0
  · rw [ha0, zero_mul, rxCostB_zero]; linarith
  rw [rxP_B_eq _ _ ha0]
  by_cases hA1 : A ≤ 2 * s
  · have hn : ¬ 2 * s < A - 0 := by linarith
    simp only [hA1, hn, ↓reduceIte]
    nlinarith [mul_nonneg (by linarith : 0 ≤ a.1 - (16 - 2 * s)) (by linarith : 0 ≤ a.1 - 2 * s)]
  by_cases hA2 : A ≤ 4 * s
  · have hn : ¬ 2 * s < A - A / 2 := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    nlinarith [sq_nonneg (a.1 - 8)]
  · have hn : ¬ 2 * s < A - (A - 2 * s) := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : a.1 ≤ 16 - 2 * s) (by linarith : 0 ≤ s)]

/-- **Review Exercise 28 (a)** (Tirole, p. 468), fixed cost avoidable (`C(0) = 0`; an entry
chapter's natural reading), with indifferent followers staying out. The strategies `rxs₃B`,
`rxs₂B` and `q₁ = 16 − 2√5` form a subgame-perfect equilibrium with outcome
`(16 − 2√5, 0, 0)`: firm 1 deters both rivals and earns `32√5 − 25 ≈ 46.6`, more than the
`27` it would get by accommodating at `q₁ = 8`. -/
theorem review_exercise_28_a_avoidable :
    IsSeqSPE3 (rxP₁ rxCostB) (rxP₂ rxCostB) (rxP₃ rxCostB) rxq₁B rxs₂B rxs₃B ∧
      rxq₁B.1 = 16 - 2 * Real.sqrt 5 ∧ (rxs₂B rxq₁B).1 = 0 ∧ (rxs₃B rxq₁B (rxs₂B rxq₁B)).1 = 0 ∧
      rxP₁ rxCostB rxq₁B (rxs₂B rxq₁B) (rxs₃B rxq₁B (rxs₂B rxq₁B)) = 32 * Real.sqrt 5 - 25 ∧
      (27 : ℝ) < 32 * Real.sqrt 5 - 25 := by
  obtain ⟨hs5, hs2, hs3⟩ := rx_sqrt5
  have e2 : (rxs₂B rxq₁B).1 = 0 := by
    have h : 16 - (16 - 2 * Real.sqrt 5) ≤ 2 * Real.sqrt 5 := by linarith
    simp only [rxs₂B, rxq₁B, h, ↓reduceIte]
  have e3 : (rxs₃B rxq₁B (rxs₂B rxq₁B)).1 = 0 := by
    have h : ¬ 2 * Real.sqrt 5 < 16 - rxq₁B.1 - (rxs₂B rxq₁B).1 := by
      rw [e2]
      exact not_lt.2 (by simp only [rxq₁B]; linarith)
    simp only [rxs₃B, h, ↓reduceIte]
  have hv : rxP₁ rxCostB rxq₁B (rxs₂B rxq₁B) (rxs₃B rxq₁B (rxs₂B rxq₁B)) =
      32 * Real.sqrt 5 - 25 := by
    simp only [rxP₁, e2, e3]
    rw [rxP_B_eq _ _ (by simp only [rxq₁B]; linarith)]
    simp only [rxq₁B]
    linear_combination (-4) * hs5
  refine ⟨⟨rx3B_bound, rx2B_bound, fun a => ?_⟩, rfl, e2, e3, hv, by linarith⟩
  rw [hv]
  exact rx1B_bound a

/-! ## Exercise 29 -/

/-- **Review Exercise 29 (i)** (Tirole, p. 468), the formal core of the taxonomy of business
strategies (puppy dog, top dog, fat cat, lean and hungry): Figure 8.10. The description asked
for is verbal. -/
theorem review_exercise_29_i :
    taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog ∧
    taxTable false false false = taxFatCat ∧ taxTable false false true = taxLeanHungry ∧
    taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog ∧
    taxTable false true false = taxLeanHungry ∧ taxTable false true true = taxLeanHungry :=
  figure_8_10

/-- **Review Exercise 29 (ii), first item** (Tirole, p. 468), = Exercise 8.8: "a foreign firm
competing in prices suffers from facing a quota" is **false** (`exercise_8_8`). -/
theorem review_exercise_29_ii_a {a d c ε : ℝ} (hd0 : 0 < d) (hd2 : d ^ 2 < 2)
    (hq : c < appNash a d c) (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 2) :
    appNash a d c - c - ε < appNash a d c - c ∧
      ShortRunPriceCompetition.IsNashPair (quotaProfit a d c (appNash a d c - c - ε))
        (appProfit a d c) (appNash a d c + ε / (1 - d ^ 2 / 2))
        (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) ∧
      quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) =
        (appNash a d c + ε / (1 - d ^ 2 / 2) - c) * (appNash a d c - c - ε) ∧
      appProfit a d c (appNash a d c) (appNash a d c) <
        quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) :=
  exercise_8_8 hd0 hd2 hq hε hεd

/-- **Review Exercise 29 (ii), third item** (Tirole, p. 468): "advertising is like capital; an
incumbent should over-invest to deter entry" is not true in general. Advertising that builds a
clientele has a negative direct effect on the rival but a positive strategic effect (fat cat),
so it makes the incumbent tough (over-investment deters) iff the strategic effect is smaller
than the direct effect in absolute value, and soft (under-investment deters) iff larger
(`tax_clientele`, §8.3.1). -/
theorem review_exercise_29_ii_c {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ}
    {K gK g₁ g₂ d₁ d₂ : ℝ} (hN : TaxSecondStageNash P₁ P₂ x₁ x₂)
    (hF : HasTaxPartials P₂ gK g₁ g₂ K (x₁ K) (x₂ K)) (h₁ : HasDerivAt x₁ d₁ K)
    (h₂ : HasDerivAt x₂ d₂ K) :
    (IsInvestmentTough P₂ x₁ x₂ K ↔ g₁ * d₁ < -gK) ∧
      (IsInvestmentSoft P₂ x₁ x₂ K ↔ -gK < g₁ * d₁) :=
  tax_clientele hN hF h₁ h₂

/-- **Review Exercise 29 (ii), fourth item** (Tirole, p. 468): "the principle of differentiation
is an instance of a puppy dog effect" is **true** (Example 2, §8.4, `claim_8_4_b`): moving to
the centre raises firm 1's profit at fixed prices, but lowers its equilibrium profit, and the
firms locate at the extremes. -/
theorem review_exercise_29_ii_d {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hb : 0 ≤ b) (hab : a + b < 1) :
    HasDerivAt (fun x => (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        TIO.ProductDifferentiation.xq t x b (TIO.ProductDifferentiation.locPrice₁ t c a b)
          (TIO.ProductDifferentiation.locPrice₂ t c a b))
      ((TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b)))) a ∧
      0 < (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b))) ∧
      HasDerivAt (fun x => TIO.ProductDifferentiation.locProfit₁ t c x b)
        (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      -(t * (3 + a - b) * (1 + 3 * a + b)) / 18 < 0 ∧
      (TIO.ProductDifferentiation.IsLocationEqm t c a b ↔ a = 0 ∧ b = 0) :=
  claim_8_4_b ht ha ha2 hb hab

/-! ## Exercise 30 -/

/-- Review Exercise 30's profit `(pᵢ − cᵢ)(1 − 2pᵢ + pⱼ)` (Tirole, p. 468). -/
def rx30Profit (c p q : ℝ) : ℝ := (p - c) * (1 - 2 * p + q)

theorem rx30_br (c p q : ℝ) :
    rx30Profit c p q =
      rx30Profit c ((1 + q + 2 * c) / 4) q - 2 * (p - (1 + q + 2 * c) / 4) ^ 2 := by
  unfold rx30Profit; ring

/-- The price game has a unique Nash equilibrium, given by the reaction functions
`pᵢ = (1 + pⱼ + 2cᵢ)/4` (global best responses). -/
theorem rx30_nash_iff (c₁ c₂ p₁ p₂ : ℝ) :
    ShortRunPriceCompetition.IsNashPair (rx30Profit c₁) (rx30Profit c₂) p₁ p₂ ↔
      p₁ = (1 + p₂ + 2 * c₁) / 4 ∧ p₂ = (1 + p₁ + 2 * c₂) / 4 := by
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := h1 ((1 + p₂ + 2 * c₁) / 4)
    have a2 := h2 ((1 + p₁ + 2 * c₂) / 4)
    rw [rx30_br c₁ p₁ p₂] at a1
    rw [rx30_br c₂ p₂ p₁] at a2
    exact ⟨rx_eq_of_sq (by nlinarith), rx_eq_of_sq (by nlinarith)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b => ?_⟩
    · rw [rx30_br c₁ b p₂, h1]; nlinarith [sq_nonneg (b - (1 + p₂ + 2 * c₁) / 4)]
    · rw [rx30_br c₂ b p₁, h2]; nlinarith [sq_nonneg (b - (1 + p₁ + 2 * c₂) / 4)]

/-- Firm 1's marginal cost: `0` after investing (`true`), `1/2` otherwise. -/
noncomputable def rx30Cost (i : Bool) : ℝ := if i then 0 else 1 / 2

/-- The investment outlay `I = 0.205`. -/
noncomputable def rx30I (i : Bool) : ℝ := if i then 41 / 200 else 0

/-- **Perfect equilibrium with observed investment** (Tirole, Review Exercise 30 (i)): prices
`σ(i)` are a Nash equilibrium of the price game after each investment decision `i`, and the
incumbent's decision maximises its profit net of the outlay. -/
def IsRx30PerfectEqm (inv : Bool) (σ : Bool → ℝ × ℝ) : Prop :=
  (∀ i, ShortRunPriceCompetition.IsNashPair (rx30Profit (rx30Cost i)) (rx30Profit 0) (σ i).1
    (σ i).2) ∧
    ∀ i, rx30Profit (rx30Cost i) (σ i).1 (σ i).2 - rx30I i ≤
      rx30Profit (rx30Cost inv) (σ inv).1 (σ inv).2 - rx30I inv

/-- **Review Exercise 30 (i)** (Tirole, p. 468). Without investment the price equilibrium is
`(3/5, 2/5)` and the incumbent earns `1/50 = 0.02`; with it, `(1/3, 1/3)` and `2/9 − 0.205 =
31/1800 ≈ 0.0172`. In every perfect equilibrium the incumbent does not invest, and such an
equilibrium exists. -/
theorem review_exercise_30_i :
    IsRx30PerfectEqm false (fun i => if i then (1 / 3, 1 / 3) else (3 / 5, 2 / 5)) ∧
      (∀ inv σ, IsRx30PerfectEqm inv σ →
        inv = false ∧ σ false = (3 / 5, 2 / 5) ∧ σ true = (1 / 3, 1 / 3)) ∧
      rx30Profit (1 / 2) (3 / 5) (2 / 5) = 1 / 50 ∧
      rx30Profit 0 (1 / 3) (1 / 3) - 41 / 200 = 31 / 1800 := by
  have hp : ∀ σ : Bool → ℝ × ℝ, (∀ i, ShortRunPriceCompetition.IsNashPair
      (rx30Profit (rx30Cost i)) (rx30Profit 0) (σ i).1 (σ i).2) →
      σ false = (3 / 5, 2 / 5) ∧ σ true = (1 / 3, 1 / 3) := by
    intro σ h
    have hf := (rx30_nash_iff _ _ _ _).1 (h false)
    have ht := (rx30_nash_iff _ _ _ _).1 (h true)
    simp only [rx30Cost, Bool.false_eq_true, ↓reduceIte] at hf ht
    exact ⟨Prod.ext (by simp only; linarith) (by simp only; linarith),
      Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun inv σ h => ?_, by norm_num [rx30Profit],
    by norm_num [rx30Profit]⟩
  · rw [rx30_nash_iff]; cases i <;> norm_num [rx30Cost]
  · cases i <;> norm_num [rx30Cost, rx30I, rx30Profit]
  · obtain ⟨h0, h1⟩ := hp σ h.1
    refine ⟨?_, h0, h1⟩
    cases inv
    · rfl
    · have := h.2 false
      simp only [h0, h1, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte] at this
      norm_num [rx30Profit] at this

/-- Firm 1's payoff when its investment is not observed: it chooses `(i, p₁)` simultaneously
with firm 2's price. -/
noncomputable def rx30U₁ (a : Bool × ℝ) (p₂ : ℝ) : ℝ := rx30Profit (rx30Cost a.1) a.2 p₂ - rx30I a.1

/-- Firm 2's payoff when firm 1's investment is not observed. -/
def rx30U₂ (p₂ : ℝ) (a : Bool × ℝ) : ℝ := rx30Profit 0 p₂ a.2

/-- **Review Exercise 30 (ii)** (Tirole, p. 468). If the investment is not observed, investing
(with prices `1/3`, `1/3`) is a Nash equilibrium: not investing against `p₂ = 1/3` would give
only `1/72 < 31/1800`. Not investing is in no equilibrium: against the no-investment prices
`(3/5, 2/5)` a secret investment with price `7/20` earns `1/25 > 1/50`. (Comment: the
observable investment softens the entrant's price, a puppy-dog reason not to invest; when
unobserved it has no strategic effect and is made for its direct cost saving.) -/
theorem review_exercise_30_ii :
    ShortRunPriceCompetition.IsNashPair rx30U₁ rx30U₂ (true, 1 / 3) (1 / 3) ∧
      (∀ p₁ p₂, ¬ ShortRunPriceCompetition.IsNashPair rx30U₁ rx30U₂ (false, p₁) p₂) ∧
      rx30Profit (1 / 2) (7 / 12) (1 / 3) = 1 / 72 ∧ (1 : ℝ) / 72 < 31 / 1800 := by
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, fun p₁ p₂ h => ?_, by norm_num [rx30Profit],
    by norm_num⟩
  · obtain ⟨i, p⟩ := b
    cases i <;> simp only [rx30U₁, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte, rx30Profit]
    · nlinarith [sq_nonneg (p - 7 / 12)]
    · nlinarith [sq_nonneg (p - 1 / 3)]
  · simp only [rx30U₂, rx30Profit]; nlinarith [sq_nonneg (b - 1 / 3)]
  · obtain ⟨h1, h2⟩ := h
    have a1 := h1 (false, (1 + p₂ + 2 * (1 / 2)) / 4)
    simp only [rx30U₁, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte, sub_zero] at a1
    rw [rx30_br (1 / 2) p₁ p₂] at a1
    have e1 := rx_eq_of_sq (x := p₁) (y := (1 + p₂ + 2 * (1 / 2)) / 4) (by nlinarith)
    have a2 := h2 ((1 + p₁ + 2 * 0) / 4)
    simp only [rx30U₂] at a2
    rw [rx30_br 0 p₂ p₁] at a2
    have e2 := rx_eq_of_sq (x := p₂) (y := (1 + p₁ + 2 * 0) / 4) (by nlinarith)
    have hp₁ : p₁ = 3 / 5 := by linarith
    have hp₂ : p₂ = 2 / 5 := by linarith
    have a3 := h1 (true, 7 / 20)
    simp only [rx30U₁, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte, sub_zero, hp₁, hp₂]
      at a3
    norm_num [rx30Profit] at a3

/-- **Review Exercise 30 (iii)** (Tirole, p. 468), the precise piece. The investment lowers the
entrant's duopoly profit from `8/25` to `2/9` (it makes the incumbent tough), so with an entry
cost `E` strictly between them an investment observed before the entry decision deters entry
(top dog); the rest of the question asks for an argument only. -/
theorem review_exercise_30_iii :
    rx30Profit 0 (2 / 5) (3 / 5) = 8 / 25 ∧ rx30Profit 0 (1 / 3) (1 / 3) = 2 / 9 ∧
      (2 : ℝ) / 9 < 8 / 25 ∧
      ∀ E : ℝ, 2 / 9 < E → E < 8 / 25 →
        rx30Profit 0 (1 / 3) (1 / 3) - E < 0 ∧ 0 < rx30Profit 0 (2 / 5) (3 / 5) - E := by
  refine ⟨by norm_num [rx30Profit], by norm_num [rx30Profit], by norm_num, fun E h1 h2 => ?_⟩
  norm_num [rx30Profit]
  constructor <;> linarith

/-! ## Exercise 33 -/

/-- The **Areeda–Turner test** (Tirole, Review Exercise 33 (ii), p. 469): a price is
predatory iff it is below short-run marginal cost. -/
def IsPredatoryAT (p srmc : ℝ) : Prop := p < srmc

/-- **Review Exercise 33 (ii)** (Tirole, p. 469), the precise piece of "evaluate both
components": with increasing marginal cost (variable cost `αq + βq²`, `β > 0`) average variable
cost `α + βq` lies strictly below short-run marginal cost `α + 2βq`, so the proxy is lenient:
the price `α + 3βq/2` is predatory by the marginal-cost test but not by the average-variable-cost
proxy. The rest of the evaluation is verbal. -/
theorem review_exercise_33_ii {α β q : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    (α * q + β * q ^ 2) / q = α + β * q ∧
      HasDerivAt (fun x => α * x + β * x ^ 2) (α + 2 * β * q) q ∧
      α + β * q < α + 2 * β * q ∧ IsPredatoryAT (α + 3 * β * q / 2) (α + 2 * β * q) ∧
      ¬ IsPredatoryAT (α + 3 * β * q / 2) (α + β * q) := by
  refine ⟨by field_simp, ?_, by nlinarith, by unfold IsPredatoryAT; nlinarith, ?_⟩
  · have h1 : HasDerivAt (fun x => α * x) α q := by simpa using (hasDerivAt_id q).const_mul α
    have h2 : HasDerivAt (fun x => β * x ^ 2) (β * (2 * q)) q := by
      simpa using (hasDerivAt_pow 2 q).const_mul β
    convert h1.add h2 using 1
    ring
  · unfold IsPredatoryAT; nlinarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 8.10 (iii) and (iv): the explanation and the conclusion, made precise

Tirole, Exercise 8.10 (p. 350; Answer p. 355), the apples-and-oranges model of
`TIOEntryAccommodationExit.Preemption` (`mpLeft`, `mpProfit₁`, `mpProfit₂`, `exitPay₁`,
`exitPay₂`).

* (iii) "Explain": firm 1's apple profit is the value `(q + t − c)²/8t` of its best reply to the
  orange price `q` (`apple_value`), strictly increasing in `q`. With firm 2 alone selling
  oranges the orange price is `c + t` (value `t/2`); with both selling oranges, homogeneous
  Bertrand competition drives it to `c` (value `t/8`). The factor `4` is the product of two
  halvings: the apple margin falls from `t` to `t/2` and apple sales from `1/2` to `1/4`, and
  firm 1 earns nothing on oranges (`exercise_8_10_iii_explain`).
* (iv) The conclusion: after firm 2 has sunk its entry cost `E` into oranges, firms play the
  stay/exit game with exit costs `x₁`, `x₂ ≥ 0` (present values at rate `r`). Staying is weakly
  dominant for firm 2 (`prolif_stay_dominant`). In every subgame-perfect equilibrium in which
  firm 2 does not play a weakly dominated strategy (`IsProlifSPE`), for `0 < E ≤ t/2r`:
  if `x₁ < 3t/8r` firm 2 enters and firm 1 exits the orange market (proliferation is not
  credible; this covers zero exit costs, `exercise_8_10_iv_zero_exit_cost`); if `x₁ > 3t/8r`
  firm 1 would stay, so firm 2 does not enter (proliferation deters entry)
  (`exercise_8_10_iv_exit_cost`). The threshold `3t/8r` is the present value of firm 1's flow
  gain `t/2 − t/8` from exiting. Firm 1's sunk cost of its orange line enters no payoff
  difference: sunk costs do not commit, exit costs do. If `E > t/2r` entry is blockaded
  whatever `x₁` (`exercise_8_10_iv_blockaded`).
-/

namespace TIO.EntryAccommodationExit

open TIO.ProductDifferentiation in
/-- **Firm 1's apple profit as a function of the orange price** (Exercise 8.10 (iii)). For an
orange price `q` with `c − t ≤ q ≤ c + 3t`, firm 1's apple profit `(p − c)·D₁(p, q)` is at
most `(q + t − c)²/8t`, attained at the apple price `(q + t + c)/2`. -/
theorem apple_value {t c q : ℝ} (ht : 0 < t) (h0 : c - t ≤ q) (h4 : q ≤ c + 3 * t) :
    (∀ p, (p - c) * mpLeft t p q ≤ (q + t - c) ^ 2 / (8 * t)) ∧
      ((q + t + c) / 2 - c) * mpLeft t ((q + t + c) / 2) q = (q + t - c) ^ 2 / (8 * t) := by
  have he : ∀ p, (p - c) * mpLeft t p q = lcgProfit t t c p q := fun p => by
    rw [lcgProfit, mpLeft, show q + t - p = q - p + t by ring]
  obtain ⟨hv, hbr, -⟩ := lcg_br_interior (T := t) (K := t) (c := c) (q := q) ht
    (by linarith) (by linarith)
  refine ⟨fun p => ?_, ?_⟩
  · rw [he, ← hv]; exact hbr p
  · rw [he]; exact hv

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (iii), the explanation** (Tirole, p. 350; Answer p. 355). Firm 1's apple
profit is the value `V(q) = (q + t − c)²/8t` of its best reply to the orange price `q`, and `V`
is strictly increasing on `[c − t, c + 3t]`. In (ii) the orange price is `c + t` and
`V = t/2`; in (iii) the two homogeneous orange sellers drive it to `c` and `V = t/8`. The ratio
`4` decomposes into two halvings: the apple margin falls from `t` to `t/2` and apple sales from
`1/2` to `1/4` (closer competition from a cheaper orange); firm 1 earns nothing on oranges. -/
theorem exercise_8_10_iii_explain {t c : ℝ} (ht : 0 < t) :
    (∀ q₁ q₂, c - t ≤ q₁ → q₁ < q₂ →
      (q₁ + t - c) ^ 2 / (8 * t) < (q₂ + t - c) ^ 2 / (8 * t)) ∧
      ((c + t) + t - c) ^ 2 / (8 * t) = t / 2 ∧ (c + t - c) ^ 2 / (8 * t) = t / 8 ∧
      quadProfit₁ t c 0 0 (c + t) (c + t) = t * mpLeft t (c + t) (c + t) ∧
      mpLeft t (c + t) (c + t) = 1 / 2 ∧
      mpProfit₁ t c (c + t / 2, c) c = (t / 2) * mpLeft t (c + t / 2) c ∧
      mpLeft t (c + t / 2) c = 1 / 4 ∧
      (c - c) * mpShare c c * (1 - mpLeft t (c + t / 2) c) = 0 ∧
      mpProfit₁ t c (c + t / 2, c) c = quadProfit₁ t c 0 0 (c + t) (c + t) / 4 := by
  have h12 : mpLeft t (c + t) (c + t) = 1 / 2 := by
    rw [mpLeft, show (c + t - (c + t) + t) / (2 * t) = 1 / 2 by field_simp; ring]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  have h14 : mpLeft t (c + t / 2) c = 1 / 4 := by
    rw [mpLeft, show (c - (c + t / 2) + t) / (2 * t) = 1 / 4 by field_simp; ring]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  obtain ⟨-, h1, -⟩ := mp_nash (c := c) ht
  have hq := (eq_7_2 (c := c) ht).1
  refine ⟨fun q₁ q₂ hq₁ hlt => ?_, by field_simp; ring, by field_simp; ring, ?_, h12, ?_, h14,
    by ring, ?_⟩
  · apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  · rw [hq, h12]; ring
  · rw [h1, h14]; ring
  · rw [h1, hq]; ring

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **The post-entry stay/exit game with exit costs** (Exercise 8.10 (iv)), present values at
rate `r`: both in oranges, firm 1 earns `t/8r` (its apple store only) and firm 2 `0`; if firm 1
exits the orange market it earns `t/2r` and firm 2 `t/2r`; an exit costs `x₁` (firm 1) or `x₂`
(firm 2). Staying is weakly dominant for firm 2 when `x₂ ≥ 0`: exiting is weakly dominated and
staying is not. -/
theorem prolif_stay_dominant {t r x₁ x₂ M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r) (hx₂ : 0 ≤ x₂) :
    WeaklyDominated (bcGame Bool (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
        (exitPay₂ (t / (2 * r)) (-x₂))) 1 false ∧
      ¬ WeaklyDominated (bcGame Bool (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
        (exitPay₂ (t / (2 * r)) (-x₂))) 1 true := by
  have hd : 0 < t / (2 * r) := by positivity
  constructor
  · rw [bcGame_weaklyDominated_one]
    refine ⟨true, fun s => ?_, false, ?_⟩
    · cases s <;> simp [exitPay₂] <;> linarith
    · simp [exitPay₂]; linarith
  · rw [bcGame_weaklyDominated_one]
    rintro ⟨s', hall, s, hs⟩
    cases s'
    · have := hall false; simp [exitPay₂] at this; linarith
    · exact lt_irrefl _ hs

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **Subgame-perfect equilibrium of the orange-entry game** (Exercise 8.10 (iv)). Firm 1 is
in both markets; firm 2 decides whether to enter oranges (`e`) at the sunk cost `E`; then the
firms play the stay/exit game (`s₁`, `s₂`, `true` = stay) with exit costs `x₁`, `x₂`. The
stay/exit profile is a Nash equilibrium in which firm 2 does not play a weakly dominated
strategy, and firm 2 enters iff its continuation payoff covers `E` (ties: enter). If it does not
enter, firm 1 keeps both monopolies (`M`; `M₀` is its payoff if both exit). -/
def IsProlifSPE (t r x₁ x₂ E M M₀ : ℝ) (e s₁ s₂ : Bool) : Prop :=
  ShortRunPriceCompetition.IsNashPair (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
      (exitPay₂ (t / (2 * r)) (-x₂)) s₁ s₂ ∧
    ¬ WeaklyDominated (bcGame Bool (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
      (exitPay₂ (t / (2 * r)) (-x₂))) 1 s₂ ∧
    (e = true ↔ E ≤ exitPay₂ (t / (2 * r)) (-x₂) s₂ s₁)

/-- **Exercise 8.10 (iv), the conclusion** (Tirole, p. 350; Answer p. 355). Let `0 < E ≤ t/2r`
(firm 2 would enter if firm 1 left the orange market) and `x₂ ≥ 0`. The exact threshold for
firm 1's exit cost is `3t/8r`, the present value of its flow gain `t/2 − t/8` from exiting.
If `x₁ < 3t/8r`, the unique equilibrium has firm 2 enter and firm 1 exit the orange market:
proliferation is not credible. If `x₁ > 3t/8r`, the unique equilibrium has firm 1 committed to
stay, and firm 2, which would then earn `0` in oranges, stays out: proliferation deters entry.
Only the exit cost matters; firm 1's sunk cost of its orange line appears in no comparison. -/
theorem exercise_8_10_iv_exit_cost {t r x₁ x₂ E M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hx₂ : 0 ≤ x₂) (hE0 : 0 < E) (hE : E ≤ t / (2 * r)) :
    t / (2 * r) - t / (8 * r) = 3 * t / (8 * r) ∧
      pvTail r 0 (t / 2 - t / 8) = 3 * t / (8 * r) ∧
      (x₁ < 3 * t / (8 * r) → ∀ e s₁ s₂,
        IsProlifSPE t r x₁ x₂ E M M₀ e s₁ s₂ ↔ e = true ∧ s₁ = false ∧ s₂ = true) ∧
      (3 * t / (8 * r) < x₁ → ∀ e s₁ s₂,
        IsProlifSPE t r x₁ x₂ E M M₀ e s₁ s₂ ↔ e = false ∧ s₁ = true ∧ s₂ = true) := by
  obtain ⟨hWD, hND⟩ := prolif_stay_dominant (x₁ := x₁) (M := M) (M₀ := M₀) ht hr hx₂
  have hd : 0 < t / (2 * r) := by positivity
  have hsplit : t / (2 * r) - t / (8 * r) = 3 * t / (8 * r) := by field_simp; ring
  refine ⟨hsplit, ?_, fun hx e s₁ s₂ => ⟨fun ⟨hN, hU, he⟩ => ?_, ?_⟩,
    fun hx e s₁ s₂ => ⟨fun ⟨hN, hU, he⟩ => ?_, ?_⟩⟩
  · rw [pvTail_eq hr, mul_zero, Real.exp_zero, mul_one]; field_simp; ring
  · cases s₂
    · exact absurd hWD hU
    · cases s₁
      · cases e
        · simp [exitPay₂] at he; linarith
        · exact ⟨rfl, rfl, rfl⟩
      · have := hN.1 false; simp [exitPay₁] at this; linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hND, ?_⟩
    · cases b
      · simp [exitPay₁]
      · simp [exitPay₁]; linarith
    · cases b
      · simp [exitPay₂]; linarith
      · simp [exitPay₂]
    · simp only [exitPay₂, ↓reduceIte, true_iff]; exact hE
  · cases s₂
    · exact absurd hWD hU
    · cases s₁
      · have := hN.1 true; simp [exitPay₁] at this; linarith
      · cases e
        · exact ⟨rfl, rfl, rfl⟩
        · simp [exitPay₂] at he; linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hND, ?_⟩
    · cases b
      · simp [exitPay₁]; linarith
      · simp [exitPay₁]
    · cases b
      · simp [exitPay₂]; linarith
      · simp [exitPay₂]
    · simp only [exitPay₂, ↓reduceIte, Bool.false_eq_true, false_iff, not_le]; exact hE0

/-- **Exercise 8.10 (iv) with no exit costs** (Tirole, p. 350; Answer p. 355): with
`x₁ = x₂ = 0` and `0 < E ≤ t/2r`, the unique equilibrium has firm 2 enter and firm 1 exit the
orange market: entry deterrence by proliferation fails. -/
theorem exercise_8_10_iv_zero_exit_cost {t r E M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hE0 : 0 < E) (hE : E ≤ t / (2 * r)) (e s₁ s₂ : Bool) :
    IsProlifSPE t r 0 0 E M M₀ e s₁ s₂ ↔ e = true ∧ s₁ = false ∧ s₂ = true :=
  (exercise_8_10_iv_exit_cost (x₁ := 0) ht hr le_rfl hE0 hE).2.2.1 (by positivity) e s₁ s₂

/-- **Exercise 8.10 (iv), blockaded entry**: if the entry cost exceeds the present value
`t/2r` of firm 2's best post-entry payoff, firm 2 never enters, whatever the exit costs. -/
theorem exercise_8_10_iv_blockaded {t r x₁ x₂ E M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hx₂ : 0 ≤ x₂) (hE : t / (2 * r) < E) (e s₁ s₂ : Bool)
    (h : IsProlifSPE t r x₁ x₂ E M M₀ e s₁ s₂) : e = false := by
  obtain ⟨hWD, -⟩ := prolif_stay_dominant (x₁ := x₁) (M := M) (M₀ := M₀) ht hr hx₂
  obtain ⟨-, hU, he⟩ := h
  have hd : 0 < t / (2 * r) := by positivity
  cases s₂
  · exact absurd hWD hU
  · cases e
    · rfl
    · have := he.1 rfl
      cases s₁ <;> simp [exitPay₂] at this <;> linarith

end TIO.EntryAccommodationExit

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 30 (iii), 32 and 33 (i), (iii) made precise

Tirole, Review Exercises 30, 32 and 33 (pp. 468–469). The book asks for arguments only; each is
made precise in a small model (choices recorded in the corrections file).

* Exercise 30 (iii): the model of `ReviewExercises` (`rx30Profit`, `rx30Cost`, `rx30I`) with a
  fixed entry cost `f`. Price stages are replaced by their unique equilibrium values
  (`rx30_duo_unique`, `rx30_mono_opt`); without the entrant, its price sits at the choke level
  where its demand vanishes (`rx30Mono`). Two timings: entry before the (observed) investment
  (`IsRx30EntryFirstSPE`, `review_exercise_30_iii_entry_first`) and investment observed before
  entry (`IsRx30InvestFirstSPE`, `review_exercise_30_iii_invest_first`). For
  `2/9 < f ≤ 8/25` the timing decides: entry and no investment in the first, investment and
  deterred entry in the second (`review_exercise_30_iii_timing`).
* Exercise 32 (no demand given): inverse demand `P = 10 − Q`, Cournot after entry; technology
  A (fixed cost `12`, marginal cost `0`) or B (`0`, `2`); entrant marginal cost `2`, fixed cost
  `f₂` (`IsRx32SPE`). (i) The technology depends on `f₂`: B for `f₂ ≤ 4`, A for
  `4 < f₂ ≤ 64/9`, B for `f₂ > 64/9` (`review_exercise_32_i`); (ii) without an entrant firm 1
  chooses B (`review_exercise_32_ii`); (iii) Spence–Dixit: in the deterrence region firm 1
  sinks a higher fixed cost to commit to a lower marginal cost, which it would choose neither as
  an unthreatened monopolist nor when accommodating (`review_exercise_32_iii`).
* Exercise 33 (i): with `P = 1 − Q`, an Areeda–Turner predatory price that drives out an
  inefficient rival raises total surplus, during the price war and after monopoly recoupment
  (`review_exercise_33_i`); with an equally efficient rival recoupment lowers it
  (`review_exercise_33_i_efficient_rival`).
* Exercise 33 (iii): an output increase on entry is neither sufficient (`P = 1 − Q`, Bertrand
  with a less efficient entrant: every post-entry equilibrium raises the incumbent's output, at a
  price not below its marginal cost) nor necessary (an incumbent that maintains its output on
  entry while its price falls below marginal cost, sacrificing profit) for predation under the
  Areeda–Turner test (`review_exercise_33_iii`).
-/

namespace TIO.EntryAccommodationExit

/-! ## Exercise 30 (iii) -/

/-- Review Exercise 30: firm 1's profit `(p − c)(3 − 3p)/2` when the entrant is absent. Its
price is taken at the choke level `(1 + p)/2` at which its demand `1 − 2p₂ + p` vanishes, which
leaves firm 1 the demand `(3 − 3p)/2` (`rx30_mono_eq`). -/
noncomputable def rx30Mono (c p : ℝ) : ℝ := (p - c) * (3 - 3 * p) / 2

/-- Bridge for `rx30Mono`: at firm 2's choke price `(1 + p)/2` firm 2's demand is `0` and firm
1's duopoly profit is its monopoly profit. -/
theorem rx30_mono_eq (c p : ℝ) :
    1 - 2 * ((1 + p) / 2) + p = 0 ∧ rx30Profit c p ((1 + p) / 2) = rx30Mono c p := by
  constructor
  · ring
  · unfold rx30Profit rx30Mono; ring

/-- The monopoly price is `(1 + c)/2`, a global maximum, with profit `3(1 − c)²/8`. -/
theorem rx30_mono_opt (c p : ℝ) :
    rx30Mono c p ≤ rx30Mono c ((1 + c) / 2) ∧ rx30Mono c ((1 + c) / 2) = 3 * (1 - c) ^ 2 / 8 := by
  unfold rx30Mono
  constructor
  · nlinarith [sq_nonneg (p - (1 + c) / 2)]
  · ring

/-- The duopoly price equilibrium after investment decision `i`: `(1/3, 1/3)` if firm 1
invested, `(3/5, 2/5)` otherwise. -/
noncomputable def rx30DuoP (i : Bool) : ℝ × ℝ := if i then (1 / 3, 1 / 3) else (3 / 5, 2 / 5)

/-- The duopoly price game after investment decision `i` has exactly one Nash equilibrium,
`rx30DuoP i`. -/
theorem rx30_duo_unique (i : Bool) (p₁ p₂ : ℝ) :
    ShortRunPriceCompetition.IsNashPair (rx30Profit (rx30Cost i)) (rx30Profit 0) p₁ p₂ ↔
      (p₁, p₂) = rx30DuoP i := by
  rw [rx30_nash_iff]
  cases i <;> simp only [rx30DuoP, rx30Cost, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Firm 1's duopoly profit (gross of the outlay) after investment decision `i`. -/
noncomputable def rx30Duo₁ (i : Bool) : ℝ :=
  rx30Profit (rx30Cost i) (rx30DuoP i).1 (rx30DuoP i).2

/-- The entrant's duopoly profit (gross of the entry cost) after investment decision `i`. -/
noncomputable def rx30Duo₂ (i : Bool) : ℝ := rx30Profit 0 (rx30DuoP i).2 (rx30DuoP i).1

/-- Firm 1's monopoly profit (gross of the outlay) after investment decision `i`. -/
noncomputable def rx30Mon (i : Bool) : ℝ := rx30Mono (rx30Cost i) ((1 + rx30Cost i) / 2)

/-- Firm 1's payoff after investment decision `i` and entry decision `e`, net of the outlay. -/
noncomputable def rx30V₁ (i e : Bool) : ℝ := (if e then rx30Duo₁ i else rx30Mon i) - rx30I i

/-- The continuation values: duopoly `1/50` and `2/9` for firm 1, `8/25` and `2/9` for the
entrant; monopoly `3/32` and `3/8`; net payoffs `1/50`, `31/1800` (duopoly) and `3/32`,
`17/100` (monopoly) without and with the investment. -/
theorem rx30_values :
    rx30Duo₁ false = 1 / 50 ∧ rx30Duo₁ true = 2 / 9 ∧ rx30Duo₂ false = 8 / 25 ∧
      rx30Duo₂ true = 2 / 9 ∧ rx30Mon false = 3 / 32 ∧ rx30Mon true = 3 / 8 ∧
      rx30V₁ false true = 1 / 50 ∧ rx30V₁ true true = 31 / 1800 ∧
      rx30V₁ false false = 3 / 32 ∧ rx30V₁ true false = 17 / 100 := by
  norm_num [rx30V₁, rx30Duo₁, rx30Duo₂, rx30Mon, rx30DuoP, rx30Cost, rx30I, rx30Mono, rx30Profit]

/-- **Entry before the investment** (Review Exercise 30 (iii)): the entrant decides `e`, paying
`f` if it enters; firm 1 observes `e` and chooses its investment `inv e`; prices follow at
their equilibrium values. Firm 1's choice is optimal after each entry decision, and the entrant
enters iff its duopoly profit covers `f` (ties: enter). -/
def IsRx30EntryFirstSPE (f : ℝ) (e : Bool) (inv : Bool → Bool) : Prop :=
  (∀ e' i, rx30V₁ i e' ≤ rx30V₁ (inv e') e') ∧ (e = true ↔ f ≤ rx30Duo₂ (inv true))

/-- **Investment observed before entry** (Review Exercise 30 (iii)): firm 1 chooses `inv`; the
entrant observes it and enters (`ent i`) iff its duopoly profit covers `f` (ties: enter); firm 1
chooses `inv` anticipating `ent`. -/
def IsRx30InvestFirstSPE (f : ℝ) (inv : Bool) (ent : Bool → Bool) : Prop :=
  (∀ i, ent i = true ↔ f ≤ rx30Duo₂ i) ∧ ∀ i, rx30V₁ i (ent i) ≤ rx30V₁ inv (ent inv)

/-- **Review Exercise 30 (iii), entry decided first** (Tirole, p. 468). After entry firm 1 does
not invest (`1/50 > 31/1800`), so the entrant faces the soft incumbent and earns `8/25`;
without entry firm 1 invests (`17/100 > 3/32`). The unique perfect equilibrium has entry iff
`f ≤ 8/25`; the investment cannot deter. -/
theorem review_exercise_30_iii_entry_first (f : ℝ) :
    (f ≤ 8 / 25 → ∀ e inv, IsRx30EntryFirstSPE f e inv ↔
      e = true ∧ inv true = false ∧ inv false = true) ∧
      (8 / 25 < f → ∀ e inv, IsRx30EntryFirstSPE f e inv ↔
        e = false ∧ inv true = false ∧ inv false = true) := by
  obtain ⟨-, -, d1, -, -, -, v1, v2, v3, v4⟩ := rx30_values
  have hopt : ∀ inv : Bool → Bool, (∀ e' i, rx30V₁ i e' ≤ rx30V₁ (inv e') e') ↔
      inv true = false ∧ inv false = true := by
    intro inv
    constructor
    · intro h
      constructor
      · cases hT : inv true
        · rfl
        · have := h true false; rw [hT, v1, v2] at this; norm_num at this
      · cases hF : inv false
        · have := h false true; rw [hF, v3, v4] at this; norm_num at this
        · rfl
    · rintro ⟨hT, hF⟩ e' i
      cases e' <;> cases i <;> simp only [hT, hF, v1, v2, v3, v4] <;> norm_num
  refine ⟨fun hf e inv => ?_, fun hf e inv => ?_⟩
  · rw [IsRx30EntryFirstSPE, hopt]
    constructor
    · rintro ⟨⟨hT, hF⟩, he⟩
      rw [hT, d1] at he
      exact ⟨he.2 hf, hT, hF⟩
    · rintro ⟨rfl, hT, hF⟩
      refine ⟨⟨hT, hF⟩, ?_⟩
      rw [hT, d1]
      exact ⟨fun _ => hf, fun _ => rfl⟩
  · rw [IsRx30EntryFirstSPE, hopt]
    constructor
    · rintro ⟨⟨hT, hF⟩, he⟩
      rw [hT, d1] at he
      refine ⟨?_, hT, hF⟩
      cases e
      · rfl
      · exact absurd (he.1 rfl) (not_le.2 hf)
    · rintro ⟨rfl, hT, hF⟩
      refine ⟨⟨hT, hF⟩, ?_⟩
      rw [hT, d1]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (not_le.2 hf)⟩

/-- **Review Exercise 30 (iii), investment observed before entry** (Tirole, p. 468). The
investment lowers the entrant's profit from `8/25` to `2/9`. The unique perfect equilibrium:
for `f ≤ 2/9` entry occurs anyway and firm 1 does not invest (`1/50 > 31/1800`); for
`2/9 < f ≤ 8/25` firm 1 invests and deters entry (top dog: `17/100 > 1/50`); for `f > 8/25`
entry is blockaded and firm 1 invests (`17/100 > 3/32`). -/
theorem review_exercise_30_iii_invest_first (f : ℝ) :
    (f ≤ 2 / 9 → ∀ inv ent, IsRx30InvestFirstSPE f inv ent ↔
      inv = false ∧ ent true = true ∧ ent false = true) ∧
      (2 / 9 < f → f ≤ 8 / 25 → ∀ inv ent, IsRx30InvestFirstSPE f inv ent ↔
        inv = true ∧ ent true = false ∧ ent false = true) ∧
      (8 / 25 < f → ∀ inv ent, IsRx30InvestFirstSPE f inv ent ↔
        inv = true ∧ ent true = false ∧ ent false = false) := by
  obtain ⟨-, -, d1, d2, -, -, v1, v2, v3, v4⟩ := rx30_values
  have hent : ∀ ent : Bool → Bool, (∀ i, ent i = true ↔ f ≤ rx30Duo₂ i) ↔
      (ent true = true ↔ f ≤ 2 / 9) ∧ (ent false = true ↔ f ≤ 8 / 25) := by
    intro ent
    constructor
    · intro h; rw [← d2, ← d1]; exact ⟨h true, h false⟩
    · rintro ⟨hT, hF⟩ i; cases i
      · rw [d1]; exact hF
      · rw [d2]; exact hT
  have hb : ∀ b : Bool, b = false ↔ ¬ b = true := by intro b; cases b <;> simp
  refine ⟨fun hf inv ent => ?_, fun hf1 hf2 inv ent => ?_, fun hf inv ent => ?_⟩
  · rw [IsRx30InvestFirstSPE, hent]
    have hT : f ≤ 2 / 9 := hf
    have hF : f ≤ 8 / 25 := by linarith
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT := eT.2 hT
      have aF := eF.2 hF
      refine ⟨?_, aT, aF⟩
      cases inv
      · rfl
      · have := h false; rw [aT, aF, v1, v2] at this; norm_num at this
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun _ => hT, fun _ => aT⟩, ⟨fun _ => hF, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aF]
      · rw [aT, aF, v1, v2]; norm_num
  · rw [IsRx30InvestFirstSPE, hent]
    have hF : f ≤ 8 / 25 := hf2
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => absurd (eT.1 h') (not_le.2 hf1)
      have aF := eF.2 hF
      refine ⟨?_, aT, aF⟩
      cases inv
      · have := h true; rw [aT, aF, v1, v4] at this; norm_num at this
      · rfl
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' (not_le.2 hf1)⟩, ⟨fun _ => hF, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aT, aF, v1, v4]; norm_num
      · rw [aT]
  · rw [IsRx30InvestFirstSPE, hent]
    have hT : ¬ f ≤ 2 / 9 := by intro h; linarith
    have hF : ¬ f ≤ 8 / 25 := not_le.2 hf
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => hT (eT.1 h')
      have aF : ent false = false := (hb _).2 fun h' => hF (eF.1 h')
      refine ⟨?_, aT, aF⟩
      cases inv
      · have := h true; rw [aT, aF, v3, v4] at this; norm_num at this
      · rfl
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hT⟩, ⟨fun h' => by rw [aF] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aT, aF, v3, v4]; norm_num
      · rw [aT]

/-- **Review Exercise 30 (iii), the timing matters** (Tirole, p. 468). For a fixed entry cost
`2/9 < f ≤ 8/25`: if entry is decided before the investment, the entrant enters and firm 1 does
not invest (an investment made after entry only softens nothing and costs `I`); if the
investment is observed before entry, firm 1 invests and the entrant stays out. Without a
fixed cost (`f = 0`) entry occurs in both timings and firm 1 does not invest, as in (i). -/
theorem review_exercise_30_iii_timing {f : ℝ} (hf1 : 2 / 9 < f) (hf2 : f ≤ 8 / 25) :
    (∀ e inv, IsRx30EntryFirstSPE f e inv → e = true ∧ inv true = false) ∧
      (∀ inv ent, IsRx30InvestFirstSPE f inv ent → inv = true ∧ ent true = false) ∧
      (∀ e inv, IsRx30EntryFirstSPE 0 e inv → e = true ∧ inv true = false) ∧
      ∀ inv ent, IsRx30InvestFirstSPE 0 inv ent → inv = false ∧ ent false = true := by
  refine ⟨fun e inv h => ?_, fun inv ent h => ?_, fun e inv h => ?_, fun inv ent h => ?_⟩
  · obtain ⟨h1, h2, -⟩ := ((review_exercise_30_iii_entry_first f).1 hf2 e inv).1 h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := ((review_exercise_30_iii_invest_first f).2.1 hf1 hf2 inv ent).1 h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := ((review_exercise_30_iii_entry_first 0).1 (by norm_num) e inv).1 h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, -, h3⟩ := ((review_exercise_30_iii_invest_first 0).1 (by norm_num) inv ent).1 h
    exact ⟨h1, h3⟩

/-! ## Exercise 32 -/

/-- Review Exercise 32: firm 1's marginal cost with technology `i` (`true` = A: `0`;
`false` = B: `2`). -/
noncomputable def rx32c (i : Bool) : ℝ := if i then 0 else 2

/-- Firm 1's fixed cost with technology `i` (A: `12`; B: `0`). -/
noncomputable def rx32F (i : Bool) : ℝ := if i then 12 else 0

/-- Firm 1's Cournot output against the entrant (marginal cost `2`), `P = 10 − Q`. -/
noncomputable def rx32q₁ (i : Bool) : ℝ := (10 - 2 * rx32c i + 2) / 3

/-- The entrant's Cournot output. -/
noncomputable def rx32q₂ (i : Bool) : ℝ := (10 - 2 * 2 + rx32c i) / 3

open TIO.ShortRunPriceCompetition in
/-- Firm 1's Cournot duopoly profit (gross of its fixed cost) with technology `i`. -/
noncomputable def rx32Duo₁ (i : Bool) : ℝ :=
  courProfit (fun Q => 10 - Q) (fun q => rx32c i * q) (rx32q₁ i) (rx32q₂ i)

open TIO.ShortRunPriceCompetition in
/-- The entrant's Cournot duopoly profit (gross of its fixed cost `f₂`). -/
noncomputable def rx32Duo₂ (i : Bool) : ℝ :=
  courProfit (fun Q => 10 - Q) (fun q => 2 * q) (rx32q₂ i) (rx32q₁ i)

open TIO.ShortRunPriceCompetition in
/-- Firm 1's monopoly profit (gross of its fixed cost) with technology `i`, at the output
`(10 − cᵢ)/2`. -/
noncomputable def rx32Mon (i : Bool) : ℝ :=
  courProfit (fun Q => 10 - Q) (fun q => rx32c i * q) ((10 - rx32c i) / 2) 0

/-- Firm 1's payoff with technology `i` and entry decision `e`, net of its fixed cost. -/
noncomputable def rx32V₁ (i e : Bool) : ℝ := (if e then rx32Duo₁ i else rx32Mon i) - rx32F i

open TIO.ShortRunPriceCompetition in
/-- The model's price stages: `(rx32q₁ i, rx32q₂ i)` is a Cournot equilibrium after entry
(`pp_cournot_lin`) and `(10 − cᵢ)/2` is the monopoly output (global maximum) without entry. The
values: duopoly `16`, `64/9` for firm 1 (A, B), `4`, `64/9` for the entrant; monopoly `25`,
`16`; net payoffs `4`, `64/9` (duopoly) and `13`, `16` (monopoly). -/
theorem rx32_values :
    (∀ i, IsCourEqm (fun Q => 10 - Q) (fun q => rx32c i * q) (fun q => 2 * q)
      (rx32q₁ i) (rx32q₂ i)) ∧
      (∀ i q, courProfit (fun Q => 10 - Q) (fun q => rx32c i * q) q 0 ≤ rx32Mon i) ∧
      rx32Duo₁ true = 16 ∧ rx32Duo₁ false = 64 / 9 ∧ rx32Duo₂ true = 4 ∧
      rx32Duo₂ false = 64 / 9 ∧ rx32Mon true = 25 ∧ rx32Mon false = 16 ∧
      rx32V₁ true true = 4 ∧ rx32V₁ false true = 64 / 9 ∧ rx32V₁ true false = 13 ∧
      rx32V₁ false false = 16 := by
  refine ⟨fun i => ?_, fun i q => ?_, ?_⟩
  · have h0 : 0 ≤ rx32c i := by cases i <;> norm_num [rx32c]
    have h2 : rx32c i ≤ 2 := by cases i <;> norm_num [rx32c]
    exact (pp_cournot_lin (a := 10) (c₁ := rx32c i) (c₂ := 2) (by linarith) (by linarith)).1
  · unfold rx32Mon courProfit
    nlinarith [sq_nonneg (q - (10 - rx32c i) / 2)]
  · norm_num [rx32V₁, rx32Duo₁, rx32Duo₂, rx32Mon, rx32q₁, rx32q₂, rx32c, rx32F, courProfit]

/-- **Subgame-perfect equilibrium of Review Exercise 32**: firm 1 chooses technology `τ`; the
entrant observes it and enters (`ent i`) iff its Cournot profit covers `f₂` (ties: enter); firm 1
chooses `τ` anticipating `ent`. -/
def IsRx32SPE (f₂ : ℝ) (τ : Bool) (ent : Bool → Bool) : Prop :=
  (∀ i, ent i = true ↔ f₂ ≤ rx32Duo₂ i) ∧ ∀ i, rx32V₁ i (ent i) ≤ rx32V₁ τ (ent τ)

/-- **Review Exercise 32 (i)** (Tirole, p. 469): the entrant's fixed cost `f₂` determines
firm 1's technology. In the unique subgame-perfect equilibrium: for `f₂ ≤ 4` entry occurs
whatever firm 1 does and it picks B (`64/9 > 4`); for `4 < f₂ ≤ 64/9` technology A deters
entry and firm 1 picks it (`13 > 64/9`); for `f₂ > 64/9` entry is blockaded and firm 1 picks
B (`16 > 13`). -/
theorem review_exercise_32_i (f₂ : ℝ) :
    (f₂ ≤ 4 → ∀ τ ent, IsRx32SPE f₂ τ ent ↔ τ = false ∧ ent true = true ∧ ent false = true) ∧
      (4 < f₂ → f₂ ≤ 64 / 9 → ∀ τ ent, IsRx32SPE f₂ τ ent ↔
        τ = true ∧ ent true = false ∧ ent false = true) ∧
      (64 / 9 < f₂ → ∀ τ ent, IsRx32SPE f₂ τ ent ↔
        τ = false ∧ ent true = false ∧ ent false = false) := by
  obtain ⟨-, -, -, -, d1, d2, -, -, v1, v2, v3, v4⟩ := rx32_values
  have hent : ∀ ent : Bool → Bool, (∀ i, ent i = true ↔ f₂ ≤ rx32Duo₂ i) ↔
      (ent true = true ↔ f₂ ≤ 4) ∧ (ent false = true ↔ f₂ ≤ 64 / 9) := by
    intro ent
    constructor
    · intro h; rw [← d1, ← d2]; exact ⟨h true, h false⟩
    · rintro ⟨hT, hF⟩ i; cases i
      · rw [d2]; exact hF
      · rw [d1]; exact hT
  have hb : ∀ b : Bool, b = false ↔ ¬ b = true := by intro b; cases b <;> simp
  refine ⟨fun hf τ ent => ?_, fun hf1 hf2 τ ent => ?_, fun hf τ ent => ?_⟩
  · rw [IsRx32SPE, hent]
    have hF : f₂ ≤ 64 / 9 := by linarith
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT := eT.2 hf
      have aF := eF.2 hF
      refine ⟨?_, aT, aF⟩
      cases τ
      · rfl
      · have := h false; rw [aT, aF, v1, v2] at this; norm_num at this
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun _ => hf, fun _ => aT⟩, ⟨fun _ => hF, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aF]
      · rw [aT, aF, v1, v2]; norm_num
  · rw [IsRx32SPE, hent]
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => absurd (eT.1 h') (not_le.2 hf1)
      have aF := eF.2 hf2
      refine ⟨?_, aT, aF⟩
      cases τ
      · have := h true; rw [aT, aF, v2, v3] at this; norm_num at this
      · rfl
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' (not_le.2 hf1)⟩, ⟨fun _ => hf2, fun _ => aF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aT, aF, v2, v3]; norm_num
      · rw [aT]
  · rw [IsRx32SPE, hent]
    have hT : ¬ f₂ ≤ 4 := by intro h; linarith
    have hF : ¬ f₂ ≤ 64 / 9 := not_le.2 hf
    constructor
    · rintro ⟨⟨eT, eF⟩, h⟩
      have aT : ent true = false := (hb _).2 fun h' => hT (eT.1 h')
      have aF : ent false = false := (hb _).2 fun h' => hF (eF.1 h')
      refine ⟨?_, aT, aF⟩
      cases τ
      · rfl
      · have := h false; rw [aT, aF, v3, v4] at this; norm_num at this
    · rintro ⟨rfl, aT, aF⟩
      refine ⟨⟨⟨fun h' => by rw [aT] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hT⟩, ⟨fun h' => by rw [aF] at h'; exact absurd h' Bool.false_ne_true,
        fun h' => absurd h' hF⟩⟩, fun i => ?_⟩
      cases i
      · rw [aF]
      · rw [aT, aF, v3, v4]; norm_num

/-- **Review Exercise 32 (ii)** (Tirole, p. 469): not facing entry, firm 1 strictly prefers
technology B (`16 > 13`); with `4 < f₂ ≤ 64/9` it adopts A, a different technology. -/
theorem review_exercise_32_ii :
    (∀ i, rx32V₁ i false ≤ rx32V₁ false false) ∧ rx32V₁ true false < rx32V₁ false false ∧
      ∀ f₂, 4 < f₂ → f₂ ≤ 64 / 9 → ∀ τ ent, IsRx32SPE f₂ τ ent → τ ≠ false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, v3, v4⟩ := rx32_values
  refine ⟨fun i => ?_, by rw [v3, v4]; norm_num, fun f₂ hf1 hf2 τ ent h => ?_⟩
  · cases i
    · exact le_rfl
    · rw [v3, v4]; norm_num
  · rw [((((review_exercise_32_i f₂).2.1 hf1 hf2) τ ent).1 h).1]
    decide

/-- **Review Exercise 32 (iii)** (Tirole, p. 469), relation to Spence and Dixit. In the
deterrence region `4 < f₂ ≤ 64/9` firm 1 adopts A, which has the higher fixed cost and the lower
marginal cost: like Dixit's sunk capacity, the sunk outlay commits it to a low marginal cost and
a high output (`5` rather than `4` as a monopolist), which lowers the entrant's post-entry
profit (`4 < 64/9`: A makes firm 1 tough). The choice is purely strategic: A is worse for an
unthreatened monopolist (`13 < 16`) and worse when entry is accommodated (`4 < 64/9`), and it
pays only because it deters (`13 > 64/9`). -/
theorem review_exercise_32_iii {f₂ : ℝ} (hf1 : 4 < f₂) (hf2 : f₂ ≤ 64 / 9) :
    (∀ τ ent, IsRx32SPE f₂ τ ent → τ = true ∧ ent true = false) ∧
      rx32F false < rx32F true ∧ rx32c true < rx32c false ∧
      (10 - rx32c false) / 2 < (10 - rx32c true) / 2 ∧
      rx32Duo₂ true < f₂ ∧ f₂ ≤ rx32Duo₂ false ∧
      rx32V₁ true false < rx32V₁ false false ∧ rx32V₁ true true < rx32V₁ false true ∧
      rx32V₁ false true < rx32V₁ true false := by
  obtain ⟨-, -, -, -, d1, d2, -, -, v1, v2, v3, v4⟩ := rx32_values
  refine ⟨fun τ ent h => ?_, by norm_num [rx32F], by norm_num [rx32c], by norm_num [rx32c],
    by rw [d1]; exact hf1, by rw [d2]; exact hf2, by rw [v3, v4]; norm_num,
    by rw [v1, v2]; norm_num, by rw [v2, v3]; norm_num⟩
  obtain ⟨h1, h2, -⟩ := (((review_exercise_32_i f₂).2.1 hf1 hf2) τ ent).1 h
  exact ⟨h1, h2⟩

/-! ## Exercise 33 (i) -/

/-- Review Exercise 33: total surplus with inverse demand `P = 1 − Q` when firm 1 (unit cost
`c₁`) produces `q₁` and the rival (unit cost `c₂`) `q₂`: gross consumer value
`Q − Q²/2` of `Q = q₁ + q₂` minus production costs. -/
noncomputable def rx33W (c₁ c₂ q₁ q₂ : ℝ) : ℝ := (q₁ + q₂) - (q₁ + q₂) ^ 2 / 2 - c₁ * q₁ - c₂ * q₂

/-- **Review Exercise 33 (i)** (Tirole, p. 469): predation can raise welfare. Demand `1 − p`;
the near-monopolist has unit cost `1/4`, the small rival unit cost `1/2` and capacity `1/10`.
Accommodating, the near-monopolist's best price above the rival's cost is `23/40` (output
`13/40`, rival `1/10`). It instead charges `1/5`: below its own marginal cost (predatory under
the Areeda–Turner test) and below the rival's cost, so the rival loses money and exits. Total
surplus is higher during the price war (`7/25`) and still higher after the rival has gone and
the incumbent recoups at the monopoly price `5/8` (`27/128`), than under accommodation
(`651/3200`): driving out a less efficient rival saves its production cost. -/
theorem review_exercise_33_i :
    (∀ p : ℝ, 1 / 2 ≤ p →
      (p - 1 / 4) * (1 - p - 1 / 10) ≤ (23 / 40 - 1 / 4) * (1 - 23 / 40 - 1 / 10)) ∧
      (1 : ℝ) / 2 ≤ 23 / 40 ∧ 1 - 23 / 40 - 1 / 10 = (13 : ℝ) / 40 ∧
      IsPredatoryAT (1 / 5) (1 / 4) ∧ (1 / 5 - 1 / 2) * (1 / 10 : ℝ) < 0 ∧
      (∀ p : ℝ, (p - 1 / 4) * (1 - p) ≤ (5 / 8 - 1 / 4) * (1 - 5 / 8 : ℝ)) ∧
      rx33W (1 / 4) (1 / 2) (13 / 40) (1 / 10) = 651 / 3200 ∧
      rx33W (1 / 4) (1 / 2) (4 / 5) 0 = 7 / 25 ∧ rx33W (1 / 4) (1 / 2) (3 / 8) 0 = 27 / 128 ∧
      rx33W (1 / 4) (1 / 2) (13 / 40) (1 / 10) < rx33W (1 / 4) (1 / 2) (4 / 5) 0 ∧
      rx33W (1 / 4) (1 / 2) (13 / 40) (1 / 10) < rx33W (1 / 4) (1 / 2) (3 / 8) 0 := by
  refine ⟨fun p _ => by nlinarith [sq_nonneg (p - 23 / 40)], by norm_num, by norm_num,
    by unfold IsPredatoryAT; norm_num, by norm_num, fun p => by nlinarith [sq_nonneg (p - 5 / 8)],
    by norm_num [rx33W], by norm_num [rx33W], by norm_num [rx33W], by norm_num [rx33W],
    by norm_num [rx33W]⟩

/-- **Review Exercise 33 (i), when welfare falls**: with an equally efficient rival (unit cost
`1/4`), the same accommodation (`13/40` and `1/10` at price `23/40`) has total surplus
`731/3200`, more than the `27/128` after the rival's exit and monopoly recoupment. Predation
raises welfare when it eliminates an inefficient rival, not in general. -/
theorem review_exercise_33_i_efficient_rival :
    rx33W (1 / 4) (1 / 4) (13 / 40) (1 / 10) = 731 / 3200 ∧
      rx33W (1 / 4) (1 / 4) (3 / 8) 0 < rx33W (1 / 4) (1 / 4) (13 / 40) (1 / 10) := by
  constructor <;> norm_num [rx33W]

/-! ## Exercise 33 (iii) -/

open MWG.SimultaneousMoveGames MWG.MarketPower TIO.ShortRunPriceCompetition in
/-- **Review Exercise 33 (iii)** (Tirole, p. 469): "guilty iff output increases on entry" fails
both ways, with predation judged by the Areeda–Turner test.

Output up, no predation: demand `max(0, 1 − p)`, incumbent unit cost `1/4`, monopoly price
`5/8` (output `3/8`). A less efficient entrant (unit cost `1/2`) arrives; in Bertrand
competition with ties to the low-cost firm the equilibria are exactly `p₁ = p₂ ∈ [1/4, 1/2]`
(`exercise_12_C_4a_tieRule`), so in every one the incumbent's output `1 − p₁ ≥ 1/2` exceeds
`3/8` while its price is not below its marginal cost.

Predation, output not up: inverse demand `1 − Q`, incumbent unit cost `1/4` producing its
monopoly output `3/8`; an entrant produces `1/2`. If the incumbent maintains `3/8`, the price
`1/8` is below its marginal cost (predatory), yet its output has not increased; it sacrifices
profit (`−3/64` against `1/64` at its best response `1/8`). -/
theorem review_exercise_33_iii :
    (∀ p, (p - 1 / 4) * bcLinDemand 1 p ≤ (5 / 8 - 1 / 4) * bcLinDemand 1 (5 / 8)) ∧
      bcLinDemand 1 (5 / 8) = 3 / 8 ∧
      (∀ p₁ p₂, IsNashEquilibrium (bcGame ℝ (bcTieProfit₁ (bcLinDemand 1) (1 / 4))
          (bcTieProfit₂ (bcLinDemand 1) (1 / 2))) ![p₁, p₂] ↔
        p₁ = p₂ ∧ 1 / 4 ≤ p₁ ∧ p₁ ≤ 1 / 2) ∧
      (∀ p₁ p₂, IsNashEquilibrium (bcGame ℝ (bcTieProfit₁ (bcLinDemand 1) (1 / 4))
          (bcTieProfit₂ (bcLinDemand 1) (1 / 2))) ![p₁, p₂] →
        bcLinDemand 1 (5 / 8) < bcLinDemand 1 p₁ ∧ ¬ IsPredatoryAT p₁ (1 / 4)) ∧
      (∀ q, courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) q 0 ≤
        courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (3 / 8) 0) ∧
      1 - (3 / 8 + 1 / 2 : ℝ) = 1 / 8 ∧ IsPredatoryAT (1 / 8) (1 / 4) ∧
      ¬ ((3 : ℝ) / 8 < 3 / 8) ∧
      (∀ q, courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) q (1 / 2) ≤
        courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (1 / 8) (1 / 2)) ∧
      courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (3 / 8) (1 / 2) = -3 / 64 ∧
      courProfit (fun Q => 1 - Q) (fun q => 1 / 4 * q) (1 / 8) (1 / 2) = 1 / 64 := by
  have hd : ∀ p, p ≤ 1 → bcLinDemand 1 p = 1 - p := fun p hp => by
    unfold bcLinDemand; exact max_eq_right (by linarith)
  have hmono : StrictMonoOn (fun p => (p - 1 / 4) * bcLinDemand 1 p) (Set.Icc (1 / 4) (5 / 8)) := by
    intro a ha b hb hab
    simp only
    rw [hd a (by linarith [ha.2]), hd b (by linarith [hb.2])]
    nlinarith [mul_pos (sub_pos.2 hab) (show (0 : ℝ) < 5 / 4 - a - b by linarith [ha.2, hb.2])]
  obtain ⟨hchar, -, -⟩ := exercise_12_C_4a_tieRule (bcLinDemand_isBertrand 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1 / 2)
    (by rw [hd _ (by norm_num)]; norm_num) (by norm_num : (1 : ℝ) / 2 < 5 / 8) hmono
  refine ⟨fun p => ?_, by rw [hd _ (by norm_num)]; norm_num, hchar, fun p₁ p₂ h => ?_,
    fun q => ?_, by norm_num, by unfold IsPredatoryAT; norm_num, by norm_num, fun q => ?_,
    by norm_num [courProfit], by norm_num [courProfit]⟩
  · rw [hd (5 / 8) (by norm_num)]
    rcases le_or_gt p 1 with hp | hp
    · rw [hd p hp]; nlinarith [sq_nonneg (p - 5 / 8)]
    · unfold bcLinDemand; rw [max_eq_left (by linarith)]; norm_num
  · obtain ⟨-, h1, h2⟩ := (hchar p₁ p₂).1 h
    rw [hd _ (by norm_num), hd _ (by linarith)]
    unfold IsPredatoryAT
    constructor <;> [linarith; exact not_lt.2 h1]
  · unfold courProfit; nlinarith [sq_nonneg (q - 3 / 8)]
  · unfold courProfit; nlinarith [sq_nonneg (q - 1 / 8)]

end TIO.EntryAccommodationExit

set_option linter.style.longLine false
#print axioms TIO.EntryAccommodationExit.fixedCost
#print axioms TIO.EntryAccommodationExit.fixedCost_zero
#print axioms TIO.EntryAccommodationExit.fixedCost_of_ne
#print axioms TIO.EntryAccommodationExit.claim_8_1_a
#print axioms TIO.EntryAccommodationExit.claim_8_1_b
#print axioms TIO.EntryAccommodationExit.claim_8_1_b_printed
#print axioms TIO.EntryAccommodationExit.claim_8_1_b_general
#print axioms TIO.EntryAccommodationExit.claim_8_1_c
#print axioms TIO.EntryAccommodationExit.claim_8_1_c_bunching
#print axioms TIO.EntryAccommodationExit.IsFeasibleConfig
#print axioms TIO.EntryAccommodationExit.IsSustainableConfig
#print axioms TIO.EntryAccommodationExit.IsPerfectlyContestable
#print axioms TIO.EntryAccommodationExit.isPerfectlyContestable_sustainable
#print axioms TIO.EntryAccommodationExit.ContestSetting
#print axioms TIO.EntryAccommodationExit.ContestSetting.mk
#print axioms TIO.EntryAccommodationExit.ContestSetting.D
#print axioms TIO.EntryAccommodationExit.ContestSetting.c
#print axioms TIO.EntryAccommodationExit.ContestSetting.f
#print axioms TIO.EntryAccommodationExit.ContestSetting.pc
#print axioms TIO.EntryAccommodationExit.ContestSetting.pm
#print axioms TIO.EntryAccommodationExit.ContestSetting.f_pos
#print axioms TIO.EntryAccommodationExit.ContestSetting.c_nonneg
#print axioms TIO.EntryAccommodationExit.ContestSetting.D_nonneg
#print axioms TIO.EntryAccommodationExit.ContestSetting.D_anti
#print axioms TIO.EntryAccommodationExit.ContestSetting.root
#print axioms TIO.EntryAccommodationExit.ContestSetting.least
#print axioms TIO.EntryAccommodationExit.ContestSetting.viable
#print axioms TIO.EntryAccommodationExit.ContestSetting.above
#print axioms TIO.EntryAccommodationExit.ContestSetting.D_pc_pos
#print axioms TIO.EntryAccommodationExit.ContestSetting.c_lt_pc
#print axioms TIO.EntryAccommodationExit.ContestSetting.pc_lt_pm
#print axioms TIO.EntryAccommodationExit.ContestSetting.entrant_profit
#print axioms TIO.EntryAccommodationExit.ContestSetting.no_entry
#print axioms TIO.EntryAccommodationExit.singleConfig
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_sustainable
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_below
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_unique
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_unique_counterexample
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_zero_profit
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_avg_cost
#print axioms TIO.EntryAccommodationExit.figure_8_1
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_lt_monopoly
#print axioms TIO.EntryAccommodationExit.contestWelfare
#print axioms TIO.EntryAccommodationExit.integral_antitone_ge
#print axioms TIO.EntryAccommodationExit.integral_antitone_le
#print axioms TIO.EntryAccommodationExit.contestWelfare_sub
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_efficient
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_first_best
#print axioms TIO.EntryAccommodationExit.claim_8_1_f
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_exists_root
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_least_of_isLeast
#print axioms TIO.EntryAccommodationExit.claim_8_1_g_above_of_concaveOn
#print axioms TIO.EntryAccommodationExit.footnote_8_8_jensen
#print axioms TIO.EntryAccommodationExit.footnote_8_8_profit
#print axioms TIO.EntryAccommodationExit.footnote_8_8_concave
#print axioms TIO.EntryAccommodationExit.footnote_8_8_linear
#print axioms TIO.EntryAccommodationExit.exercise_8_1
#print axioms TIO.EntryAccommodationExit.ex81Cost
#print axioms TIO.EntryAccommodationExit.claim_8_1_h
#print axioms TIO.EntryAccommodationExit.exercise_8_1_counterexample
#print axioms TIO.EntryAccommodationExit.claim_8_1_i
#print axioms TIO.EntryAccommodationExit.claim_8_1_j
#print axioms TIO.EntryAccommodationExit.footnote_8_12
#print axioms TIO.EntryAccommodationExit.ex82Demand
#print axioms TIO.EntryAccommodationExit.ex82Demand_of_le
#print axioms TIO.EntryAccommodationExit.ex82_gross_le
#print axioms TIO.EntryAccommodationExit.ex82Setting
#print axioms TIO.EntryAccommodationExit.exercise_8_2_i
#print axioms TIO.EntryAccommodationExit.exercise_8_2_ii
#print axioms TIO.EntryAccommodationExit.exercise_8_2_ii_continuous_time
#print axioms TIO.EntryAccommodationExit.woa_integrableOn_exp
#print axioms TIO.EntryAccommodationExit.woa_integrableOn_two_exp
#print axioms TIO.EntryAccommodationExit.woa_integral_exp
#print axioms TIO.EntryAccommodationExit.woa_integral_two_exp
#print axioms TIO.EntryAccommodationExit.woaLose
#print axioms TIO.EntryAccommodationExit.woaWin
#print axioms TIO.EntryAccommodationExit.woaPayoff
#print axioms TIO.EntryAccommodationExit.woaLose_eq_integral
#print axioms TIO.EntryAccommodationExit.woaWin_eq_integral
#print axioms TIO.EntryAccommodationExit.woaPayoff_never_never_eq_integral
#print axioms TIO.EntryAccommodationExit.woaExpPayoff
#print axioms TIO.EntryAccommodationExit.woaWin_density
#print axioms TIO.EntryAccommodationExit.woaExpPayoff_never
#print axioms TIO.EntryAccommodationExit.woaExpPayoff_some
#print axioms TIO.EntryAccommodationExit.woaMixedPayoff
#print axioms TIO.EntryAccommodationExit.woaMixedPayoff_eq
#print axioms TIO.EntryAccommodationExit.woaHazard
#print axioms TIO.EntryAccommodationExit.IsWoaSymmetricEqm
#print axioms TIO.EntryAccommodationExit.woa_indiff_iff
#print axioms TIO.EntryAccommodationExit.woaHazard_pos
#print axioms TIO.EntryAccommodationExit.claim_8_1_m_indifference
#print axioms TIO.EntryAccommodationExit.claim_8_1_m_marginal
#print axioms TIO.EntryAccommodationExit.claim_8_1_m
#print axioms TIO.EntryAccommodationExit.claim_8_1_m_indifferent
#print axioms TIO.EntryAccommodationExit.claim_8_1_m_mixed_deviation
#print axioms TIO.EntryAccommodationExit.footnote_8_13
#print axioms TIO.EntryAccommodationExit.woa_expMeasure_Ioi
#print axioms TIO.EntryAccommodationExit.claim_8_1_m_memoryless
#print axioms TIO.EntryAccommodationExit.claim_8_1_l
#print axioms TIO.EntryAccommodationExit.IsWoaPureNash
#print axioms TIO.EntryAccommodationExit.woaLose_nonpos
#print axioms TIO.EntryAccommodationExit.footnote_8_14
#print axioms TIO.EntryAccommodationExit.claim_8_1_n
#print axioms TIO.EntryAccommodationExit.claim_8_1_n_conclusion_1
#print axioms TIO.EntryAccommodationExit.claim_8_1_n_conclusion_2
#print axioms TIO.EntryAccommodationExit.woaPrice
#print axioms TIO.EntryAccommodationExit.figure_8_2
#print axioms TIO.EntryAccommodationExit.woaWelfare
#print axioms TIO.EntryAccommodationExit.woaWelfare_eq
#print axioms TIO.EntryAccommodationExit.woaWelfare_lt_one
#print axioms TIO.EntryAccommodationExit.woaWelfare_lt_two
#print axioms TIO.EntryAccommodationExit.woaWelfare_le
#print axioms TIO.EntryAccommodationExit.woaWelfare_lt
#print axioms TIO.EntryAccommodationExit.woaSettingWelfare
#print axioms TIO.EntryAccommodationExit.woaSetting_m_pos
#print axioms TIO.EntryAccommodationExit.woaSetting_hazard_pos
#print axioms TIO.EntryAccommodationExit.woa_rent_dissipation_alg
#print axioms TIO.EntryAccommodationExit.claim_8_1_o_posner
#print axioms TIO.EntryAccommodationExit.claim_8_1_o_contest
#print axioms TIO.EntryAccommodationExit.woaCxDemand
#print axioms TIO.EntryAccommodationExit.woaCxDemand_one
#print axioms TIO.EntryAccommodationExit.woaCxDemand_two
#print axioms TIO.EntryAccommodationExit.woaCxDemand_three
#print axioms TIO.EntryAccommodationExit.woaCxDemand_four
#print axioms TIO.EntryAccommodationExit.woaCxDemand_anti
#print axioms TIO.EntryAccommodationExit.woaCxDemand_profit_lt
#print axioms TIO.EntryAccommodationExit.woaCxSetting
#print axioms TIO.EntryAccommodationExit.woa_integral_affine
#print axioms TIO.EntryAccommodationExit.woaCxDemand_integral_zero_ten
#print axioms TIO.EntryAccommodationExit.woaCxDemand_integral_five_ten
#print axioms TIO.EntryAccommodationExit.claim_8_1_o_contest_counterexample
#print axioms TIO.EntryAccommodationExit.claim_8_1_o_contest_printed_false
#print axioms TIO.EntryAccommodationExit.claim_8_1_n_conclusion_3
#print axioms TIO.EntryAccommodationExit.woa_ex82_integral
#print axioms TIO.EntryAccommodationExit.exercise_8_2_iii
#print axioms TIO.EntryAccommodationExit.footnote_8_15
#print axioms TIO.EntryAccommodationExit.claim_8_1_o
#print axioms TIO.EntryAccommodationExit.whinstonBuyers
#print axioms TIO.EntryAccommodationExit.whinstonWelfare
#print axioms TIO.EntryAccommodationExit.claim_8_1_p
#print axioms TIO.EntryAccommodationExit.claim_8_1_p_printed
#print axioms TIO.EntryAccommodationExit.claim_8_1_q
#print axioms TIO.EntryAccommodationExit.footnote_8_16
#print axioms TIO.EntryAccommodationExit.woa_duopoly_duration
#print axioms TIO.EntryAccommodationExit.claim_8_1_r
#print axioms TIO.EntryAccommodationExit.GNSetting
#print axioms TIO.EntryAccommodationExit.GNSetting.mk
#print axioms TIO.EntryAccommodationExit.GNSetting.P
#print axioms TIO.EntryAccommodationExit.GNSetting.c
#print axioms TIO.EntryAccommodationExit.GNSetting.K₁
#print axioms TIO.EntryAccommodationExit.GNSetting.K₂
#print axioms TIO.EntryAccommodationExit.GNSetting.r
#print axioms TIO.EntryAccommodationExit.GNSetting.t₁
#print axioms TIO.EntryAccommodationExit.GNSetting.t₂
#print axioms TIO.EntryAccommodationExit.GNSetting.tHat
#print axioms TIO.EntryAccommodationExit.GNSetting.K₂_pos
#print axioms TIO.EntryAccommodationExit.GNSetting.K₂_lt_K₁
#print axioms TIO.EntryAccommodationExit.GNSetting.r_pos
#print axioms TIO.EntryAccommodationExit.GNSetting.anti_K
#print axioms TIO.EntryAccommodationExit.GNSetting.anti_t
#print axioms TIO.EntryAccommodationExit.GNSetting.cont_t
#print axioms TIO.EntryAccommodationExit.GNSetting.def_t₁
#print axioms TIO.EntryAccommodationExit.GNSetting.def_t₂
#print axioms TIO.EntryAccommodationExit.GNSetting.def_tHat
#print axioms TIO.EntryAccommodationExit.GNSetting.tHat_nonneg
#print axioms TIO.EntryAccommodationExit.gnPayoff
#print axioms TIO.EntryAccommodationExit.gnExample
#print axioms TIO.EntryAccommodationExit.gn_integral_le
#print axioms TIO.EntryAccommodationExit.GNSetting.K₁_pos
#print axioms TIO.EntryAccommodationExit.GNSetting.footnote_8_18_order
#print axioms TIO.EntryAccommodationExit.GNSetting.footnote_8_18_dominant
#print axioms TIO.EntryAccommodationExit.GNSetting.duoFlow
#print axioms TIO.EntryAccommodationExit.GNSetting.monoFlow
#print axioms TIO.EntryAccommodationExit.GNSetting.cont_disc
#print axioms TIO.EntryAccommodationExit.GNSetting.claim_8_1_t
#print axioms TIO.EntryAccommodationExit.footnote_8_18_exists
#print axioms TIO.EntryAccommodationExit.footnote_8_20
#print axioms TIO.EntryAccommodationExit.footnote_8_20_example
#print axioms TIO.EntryAccommodationExit.SDCap
#print axioms TIO.EntryAccommodationExit.sdProfit
#print axioms TIO.EntryAccommodationExit.IsStackelbergSPE
#print axioms TIO.EntryAccommodationExit.isStackelbergSPE_iff_isTwoStageSPE
#print axioms TIO.EntryAccommodationExit.sdP₁
#print axioms TIO.EntryAccommodationExit.sd_quad_le
#print axioms TIO.EntryAccommodationExit.sd_quad_vertex
#print axioms TIO.EntryAccommodationExit.sd_quad_max
#print axioms TIO.EntryAccommodationExit.sd_quad_max_unique
#print axioms TIO.EntryAccommodationExit.sd_follower_le
#print axioms TIO.EntryAccommodationExit.sdEntrant
#print axioms TIO.EntryAccommodationExit.sdEntrant_zero
#print axioms TIO.EntryAccommodationExit.sdEntrant_of_ne
#print axioms TIO.EntryAccommodationExit.sdEntrant_zero_cost
#print axioms TIO.EntryAccommodationExit.sdP₂
#print axioms TIO.EntryAccommodationExit.sdKb
#print axioms TIO.EntryAccommodationExit.sdKb_le_one
#print axioms TIO.EntryAccommodationExit.sdR2
#print axioms TIO.EntryAccommodationExit.sdR2_of_lt
#print axioms TIO.EntryAccommodationExit.sdR2_of_le
#print axioms TIO.EntryAccommodationExit.sdR2_nonneg
#print axioms TIO.EntryAccommodationExit.sdFollower
#print axioms TIO.EntryAccommodationExit.sd_entrant_br
#print axioms TIO.EntryAccommodationExit.sd_entrant_br_unique_lt
#print axioms TIO.EntryAccommodationExit.sd_entrant_br_unique_gt
#print axioms TIO.EntryAccommodationExit.sd_leader_value
#print axioms TIO.EntryAccommodationExit.sdThr
#print axioms TIO.EntryAccommodationExit.sd_sqrt_two_bounds
#print axioms TIO.EntryAccommodationExit.sdThr_bounds
#print axioms TIO.EntryAccommodationExit.sdThr_pos
#print axioms TIO.EntryAccommodationExit.sdThr_lt
#print axioms TIO.EntryAccommodationExit.sdThr_eq_sq
#print axioms TIO.EntryAccommodationExit.sd_deter_sub
#print axioms TIO.EntryAccommodationExit.sd_key
#print axioms TIO.EntryAccommodationExit.sd_key_le
#print axioms TIO.EntryAccommodationExit.sdKb_ge_half
#print axioms TIO.EntryAccommodationExit.sdKb_gt_half
#print axioms TIO.EntryAccommodationExit.sd_deter_lt
#print axioms TIO.EntryAccommodationExit.sd_deter_ge
#print axioms TIO.EntryAccommodationExit.sd_profit_le_quarter
#print axioms TIO.EntryAccommodationExit.sd_mono_beyond
#print axioms TIO.EntryAccommodationExit.sd_spe_accommodate
#print axioms TIO.EntryAccommodationExit.sd_spe_deter
#print axioms TIO.EntryAccommodationExit.sd_spe_blockade
#print axioms TIO.EntryAccommodationExit.sd_spe_follower_lt
#print axioms TIO.EntryAccommodationExit.sd_spe_follower_gt
#print axioms TIO.EntryAccommodationExit.sd_spe_accommodate_unique
#print axioms TIO.EntryAccommodationExit.sd_spe_deter_unique
#print axioms TIO.EntryAccommodationExit.sd_spe_blockade_unique
#print axioms TIO.EntryAccommodationExit.sdKb_zero
#print axioms TIO.EntryAccommodationExit.sdP₂_zero
#print axioms TIO.EntryAccommodationExit.sd_model_properties
#print axioms TIO.EntryAccommodationExit.claim_8_2_a
#print axioms TIO.EntryAccommodationExit.claim_8_2_a_unique
#print axioms TIO.EntryAccommodationExit.footnote_8_26
#print axioms TIO.EntryAccommodationExit.claim_8_2_b
#print axioms TIO.EntryAccommodationExit.figure_8_3
#print axioms TIO.EntryAccommodationExit.sd_firm1_br
#print axioms TIO.EntryAccommodationExit.sdFlex
#print axioms TIO.EntryAccommodationExit.claim_8_2_c
#print axioms TIO.EntryAccommodationExit.claim_8_2_d
#print axioms TIO.EntryAccommodationExit.claim_8_2_d_printed
#print axioms TIO.EntryAccommodationExit.sd_entry_at_half
#print axioms TIO.EntryAccommodationExit.claim_8_2_e
#print axioms TIO.EntryAccommodationExit.claim_8_2_f
#print axioms TIO.EntryAccommodationExit.figure_8_5
#print axioms TIO.EntryAccommodationExit.claim_8_2_g
#print axioms TIO.EntryAccommodationExit.claim_8_2_g_spe
#print axioms TIO.EntryAccommodationExit.claim_8_2_g_threshold
#print axioms TIO.EntryAccommodationExit.claim_8_2_h
#print axioms TIO.EntryAccommodationExit.footnote_8_22
#print axioms TIO.EntryAccommodationExit.footnote_8_23
#print axioms TIO.EntryAccommodationExit.dxCost1
#print axioms TIO.EntryAccommodationExit.dxPay1
#print axioms TIO.EntryAccommodationExit.dxPay2
#print axioms TIO.EntryAccommodationExit.dxTotal1
#print axioms TIO.EntryAccommodationExit.dxR
#print axioms TIO.EntryAccommodationExit.dxRsr
#print axioms TIO.EntryAccommodationExit.dxSR
#print axioms TIO.EntryAccommodationExit.IsDixitStage2Eqm
#print axioms TIO.EntryAccommodationExit.dx_pay1_eq
#print axioms TIO.EntryAccommodationExit.dx_g_low
#print axioms TIO.EntryAccommodationExit.dx_g_high
#print axioms TIO.EntryAccommodationExit.dx_g_mid
#print axioms TIO.EntryAccommodationExit.claim_8_2_i
#print axioms TIO.EntryAccommodationExit.figure_8_6
#print axioms TIO.EntryAccommodationExit.claim_8_2_j
#print axioms TIO.EntryAccommodationExit.dx_pay1_mono
#print axioms TIO.EntryAccommodationExit.footnote_8_24
#print axioms TIO.EntryAccommodationExit.claim_8_2_k
#print axioms TIO.EntryAccommodationExit.claim_8_2_k_gain
#print axioms TIO.EntryAccommodationExit.figure_8_7
#print axioms TIO.EntryAccommodationExit.claim_8_2_l
#print axioms TIO.EntryAccommodationExit.sd_deadweight
#print axioms TIO.EntryAccommodationExit.claim_8_2_n
#print axioms TIO.EntryAccommodationExit.claim_8_2_o
#print axioms TIO.EntryAccommodationExit.footnote_8_27
#print axioms TIO.EntryAccommodationExit.ex83Profit
#print axioms TIO.EntryAccommodationExit.ex83R
#print axioms TIO.EntryAccommodationExit.ex83_cases
#print axioms TIO.EntryAccommodationExit.ex83_br_strict
#print axioms TIO.EntryAccommodationExit.ex83_br
#print axioms TIO.EntryAccommodationExit.ex83_br_unique
#print axioms TIO.EntryAccommodationExit.exercise_8_3_i
#print axioms TIO.EntryAccommodationExit.exercise_8_3_ii
#print axioms TIO.EntryAccommodationExit.ex83Welfare
#print axioms TIO.EntryAccommodationExit.exercise_8_3_iii
#print axioms TIO.EntryAccommodationExit.ex84Demand
#print axioms TIO.EntryAccommodationExit.ex84Demand_eq
#print axioms TIO.EntryAccommodationExit.ex84_capSales
#print axioms TIO.EntryAccommodationExit.ex84_capProfit
#print axioms TIO.EntryAccommodationExit.ex84_sales_le
#print axioms TIO.EntryAccommodationExit.exercise_8_4_i
#print axioms TIO.EntryAccommodationExit.sdKb_sixteenth
#print axioms TIO.EntryAccommodationExit.ex84_consumer_surplus
#print axioms TIO.EntryAccommodationExit.ex84Welfare
#print axioms TIO.EntryAccommodationExit.exercise_8_4_ii
#print axioms TIO.EntryAccommodationExit.exercise_8_4_ii_multiplicity
#print axioms TIO.EntryAccommodationExit.exercise_8_4_ii_full
#print axioms TIO.EntryAccommodationExit.subPay
#print axioms TIO.EntryAccommodationExit.subU
#print axioms TIO.EntryAccommodationExit.subPay_of_le
#print axioms TIO.EntryAccommodationExit.subPay_of_lt_true
#print axioms TIO.EntryAccommodationExit.subPay_of_lt_false
#print axioms TIO.EntryAccommodationExit.subPay_le_zero_of_lt
#print axioms TIO.EntryAccommodationExit.sub_nec_gt
#print axioms TIO.EntryAccommodationExit.sub_nec_eq
#print axioms TIO.EntryAccommodationExit.sub_nec_lt_true
#print axioms TIO.EntryAccommodationExit.sub_nec_lt_false
#print axioms TIO.EntryAccommodationExit.sub_suff
#print axioms TIO.EntryAccommodationExit.claim_8_2_p
#print axioms TIO.EntryAccommodationExit.claim_8_2_p_norefund
#print axioms TIO.EntryAccommodationExit.claim_8_2_p_underprovision
#print axioms TIO.EntryAccommodationExit.miK3
#print axioms TIO.EntryAccommodationExit.miProfit
#print axioms TIO.EntryAccommodationExit.miPib
#print axioms TIO.EntryAccommodationExit.miU
#print axioms TIO.EntryAccommodationExit.miK3_of_lt
#print axioms TIO.EntryAccommodationExit.miK3_of_le
#print axioms TIO.EntryAccommodationExit.exercise_8_5
#print axioms TIO.EntryAccommodationExit.claim_8_2_q
#print axioms TIO.EntryAccommodationExit.exercise_8_5_example
#print axioms TIO.EntryAccommodationExit.lbd_cournot
#print axioms TIO.EntryAccommodationExit.lbd_cournot_mono
#print axioms TIO.EntryAccommodationExit.claim_8_2_r
#print axioms TIO.EntryAccommodationExit.claim_8_2_r_entrant
#print axioms TIO.EntryAccommodationExit.claim_8_2_r_example
#print axioms TIO.EntryAccommodationExit.lbdMono
#print axioms TIO.EntryAccommodationExit.lbd_form_nonneg
#print axioms TIO.EntryAccommodationExit.lbd_form_pos
#print axioms TIO.EntryAccommodationExit.exercise_8_6_i
#print axioms TIO.EntryAccommodationExit.exercise_8_6_i_printed
#print axioms TIO.EntryAccommodationExit.exercise_8_6_ii
#print axioms TIO.EntryAccommodationExit.lbdTot
#print axioms TIO.EntryAccommodationExit.lbdUa1
#print axioms TIO.EntryAccommodationExit.lbdUa2
#print axioms TIO.EntryAccommodationExit.lbdQa
#print axioms TIO.EntryAccommodationExit.lbdQb
#print axioms TIO.EntryAccommodationExit.lbdV
#print axioms TIO.EntryAccommodationExit.lbdQa_foc
#print axioms TIO.EntryAccommodationExit.lbdQb_foc
#print axioms TIO.EntryAccommodationExit.lbdV_gap
#print axioms TIO.EntryAccommodationExit.exercise_8_6_ii_a
#print axioms TIO.EntryAccommodationExit.lbdS1
#print axioms TIO.EntryAccommodationExit.lbdS2
#print axioms TIO.EntryAccommodationExit.lbdS1_nonneg
#print axioms TIO.EntryAccommodationExit.lbdS2_nonneg
#print axioms TIO.EntryAccommodationExit.lbd_subgame
#print axioms TIO.EntryAccommodationExit.exercise_8_6_ii_b
#print axioms TIO.EntryAccommodationExit.exercise_8_6_ii_compare
#print axioms TIO.EntryAccommodationExit.exercise_8_6_ii_gain
#print axioms TIO.EntryAccommodationExit.exercise_8_6_ii_fixed_cost
#print axioms TIO.EntryAccommodationExit.taxEntrant
#print axioms TIO.EntryAccommodationExit.taxIncumbent
#print axioms TIO.EntryAccommodationExit.TaxSecondStageNash
#print axioms TIO.EntryAccommodationExit.TaxUniqueSecondStage
#print axioms TIO.EntryAccommodationExit.IsEntryDeterred
#print axioms TIO.EntryAccommodationExit.IsEntryAccommodated
#print axioms TIO.EntryAccommodationExit.IsEntryBlockaded
#print axioms TIO.EntryAccommodationExit.claim_8_3_a
#print axioms TIO.EntryAccommodationExit.IsStableAdjustment
#print axioms TIO.EntryAccommodationExit.taxAffine
#print axioms TIO.EntryAccommodationExit.taxAffine_iterate
#print axioms TIO.EntryAccommodationExit.tax_affine_stable_iff
#print axioms TIO.EntryAccommodationExit.footnote_8_37
#print axioms TIO.EntryAccommodationExit.footnote_8_37_stable
#print axioms TIO.EntryAccommodationExit.footnote_8_37_counterexample
#print axioms TIO.EntryAccommodationExit.figure_8_8
#print axioms TIO.EntryAccommodationExit.taxLin
#print axioms TIO.EntryAccommodationExit.taxLin_apply
#print axioms TIO.EntryAccommodationExit.HasTaxPartials
#print axioms TIO.EntryAccommodationExit.tax_chain
#print axioms TIO.EntryAccommodationExit.tax_partial₁
#print axioms TIO.EntryAccommodationExit.tax_partial₂
#print axioms TIO.EntryAccommodationExit.IsOptimalDeterrence
#print axioms TIO.EntryAccommodationExit.footnote_8_38_continuous
#print axioms TIO.EntryAccommodationExit.footnote_8_38_instance
#print axioms TIO.EntryAccommodationExit.footnote_8_38
#print axioms TIO.EntryAccommodationExit.claim_8_3_b
#print axioms TIO.EntryAccommodationExit.claim_8_3_b_instance
#print axioms TIO.EntryAccommodationExit.claim_8_3_c
#print axioms TIO.EntryAccommodationExit.claim_8_3_c_noDirect
#print axioms TIO.EntryAccommodationExit.IsInvestmentTough
#print axioms TIO.EntryAccommodationExit.IsInvestmentSoft
#print axioms TIO.EntryAccommodationExit.TaxStrategy
#print axioms TIO.EntryAccommodationExit.taxTopDog
#print axioms TIO.EntryAccommodationExit.taxPuppyDog
#print axioms TIO.EntryAccommodationExit.taxLeanHungry
#print axioms TIO.EntryAccommodationExit.taxFatCat
#print axioms TIO.EntryAccommodationExit.claim_8_3_d
#print axioms TIO.EntryAccommodationExit.footnote_8_40
#print axioms TIO.EntryAccommodationExit.footnote_8_40_deriv
#print axioms TIO.EntryAccommodationExit.footnote_8_42
#print axioms TIO.EntryAccommodationExit.tax_eqm_shift
#print axioms TIO.EntryAccommodationExit.claim_8_3_e
#print axioms TIO.EntryAccommodationExit.exercise_8_7
#print axioms TIO.EntryAccommodationExit.tax_clientele
#print axioms TIO.EntryAccommodationExit.claim_8_3_f
#print axioms TIO.EntryAccommodationExit.tax_concave_compare
#print axioms TIO.EntryAccommodationExit.footnote_8_44
#print axioms TIO.EntryAccommodationExit.tax_x₂_eq_R₂
#print axioms TIO.EntryAccommodationExit.claim_8_3_g
#print axioms TIO.EntryAccommodationExit.footnote_8_45
#print axioms TIO.EntryAccommodationExit.claim_8_3_h
#print axioms TIO.EntryAccommodationExit.taxTable
#print axioms TIO.EntryAccommodationExit.figure_8_10
#print axioms TIO.EntryAccommodationExit.figure_8_10_correct
#print axioms TIO.EntryAccommodationExit.claim_8_3_i
#print axioms TIO.EntryAccommodationExit.tax_affine_hasDerivAt
#print axioms TIO.EntryAccommodationExit.tax_quad_strictConcave
#print axioms TIO.EntryAccommodationExit.tsdQ₁
#print axioms TIO.EntryAccommodationExit.tsdQ₂
#print axioms TIO.EntryAccommodationExit.tsdq₁
#print axioms TIO.EntryAccommodationExit.tsdq₂
#print axioms TIO.EntryAccommodationExit.tsdR₁q
#print axioms TIO.EntryAccommodationExit.tsdR₂q
#print axioms TIO.EntryAccommodationExit.tsd_quantity_nash
#print axioms TIO.EntryAccommodationExit.tsd_quantity_stable
#print axioms TIO.EntryAccommodationExit.tsd_quantity_partials₂
#print axioms TIO.EntryAccommodationExit.tsd_quantity_partials₁
#print axioms TIO.EntryAccommodationExit.tsdq₁_hasDerivAt
#print axioms TIO.EntryAccommodationExit.tsdq₂_hasDerivAt
#print axioms TIO.EntryAccommodationExit.tsd_quantity_entrant
#print axioms TIO.EntryAccommodationExit.claim_8_3_e_instance
#print axioms TIO.EntryAccommodationExit.tsd_quantity_topDog
#print axioms TIO.EntryAccommodationExit.tsd_quantity_overinvest
#print axioms TIO.EntryAccommodationExit.tsd_quantity_signRule
#print axioms TIO.EntryAccommodationExit.tsdP₁
#print axioms TIO.EntryAccommodationExit.tsdP₂
#print axioms TIO.EntryAccommodationExit.tsdp₁
#print axioms TIO.EntryAccommodationExit.tsdp₂
#print axioms TIO.EntryAccommodationExit.tax_linear_br
#print axioms TIO.EntryAccommodationExit.tsdp_foc
#print axioms TIO.EntryAccommodationExit.tsd_price_nash
#print axioms TIO.EntryAccommodationExit.tsd_price_partials₂
#print axioms TIO.EntryAccommodationExit.tsd_price_partials₁
#print axioms TIO.EntryAccommodationExit.tsdp₁_hasDerivAt
#print axioms TIO.EntryAccommodationExit.tsdp₂_hasDerivAt
#print axioms TIO.EntryAccommodationExit.tsd_price_entrant
#print axioms TIO.EntryAccommodationExit.exercise_8_7_instance
#print axioms TIO.EntryAccommodationExit.tsd_price_puppyDog
#print axioms TIO.EntryAccommodationExit.appProfit
#print axioms TIO.EntryAccommodationExit.appR
#print axioms TIO.EntryAccommodationExit.appNash
#print axioms TIO.EntryAccommodationExit.app_bridge
#print axioms TIO.EntryAccommodationExit.app_br
#print axioms TIO.EntryAccommodationExit.app_R_nash
#print axioms TIO.EntryAccommodationExit.app_nash_q
#print axioms TIO.EntryAccommodationExit.app_nash_eq_tsdp
#print axioms TIO.EntryAccommodationExit.app_nash_isNash
#print axioms TIO.EntryAccommodationExit.app_hasFDerivAt
#print axioms TIO.EntryAccommodationExit.app_leader_eq
#print axioms TIO.EntryAccommodationExit.app_leader_gain
#print axioms TIO.EntryAccommodationExit.app_leader_gain_instance
#print axioms TIO.EntryAccommodationExit.claim_8_4_d
#print axioms TIO.EntryAccommodationExit.figure_8_11
#print axioms TIO.EntryAccommodationExit.claim_8_4_e
#print axioms TIO.EntryAccommodationExit.claim_8_4_e_instance
#print axioms TIO.EntryAccommodationExit.mfcProfit
#print axioms TIO.EntryAccommodationExit.claim_8_4_f
#print axioms TIO.EntryAccommodationExit.claim_8_4_g
#print axioms TIO.EntryAccommodationExit.mfcR
#print axioms TIO.EntryAccommodationExit.claim_8_4_g_reaction
#print axioms TIO.EntryAccommodationExit.figure_8_12
#print axioms TIO.EntryAccommodationExit.footnote_8_54
#print axioms TIO.EntryAccommodationExit.app_period_payoffs
#print axioms TIO.EntryAccommodationExit.claim_8_4_h
#print axioms TIO.EntryAccommodationExit.footnote_8_55
#print axioms TIO.EntryAccommodationExit.claim_8_4_f_deviation
#print axioms TIO.EntryAccommodationExit.quotaProfit
#print axioms TIO.EntryAccommodationExit.exercise_8_8
#print axioms TIO.EntryAccommodationExit.exercise_8_9
#print axioms TIO.EntryAccommodationExit.exercise_8_9_general
#print axioms TIO.EntryAccommodationExit.figure_8_23
#print axioms TIO.EntryAccommodationExit.gsInc
#print axioms TIO.EntryAccommodationExit.gsEnt
#print axioms TIO.EntryAccommodationExit.gs_residual_le
#print axioms TIO.EntryAccommodationExit.footnote_8_47
#print axioms TIO.EntryAccommodationExit.claim_8_4_b
#print axioms TIO.EntryAccommodationExit.footnote_8_48
#print axioms TIO.EntryAccommodationExit.lbd_quantity
#print axioms TIO.EntryAccommodationExit.lbd_price
#print axioms TIO.EntryAccommodationExit.mmProfit₁
#print axioms TIO.EntryAccommodationExit.mmProfit₂
#print axioms TIO.EntryAccommodationExit.mmq₁
#print axioms TIO.EntryAccommodationExit.mmx
#print axioms TIO.EntryAccommodationExit.mmq₂
#print axioms TIO.EntryAccommodationExit.claim_8_4_i
#print axioms TIO.EntryAccommodationExit.claim_8_4_i_general
#print axioms TIO.EntryAccommodationExit.claim_8_4_i_general_instance
#print axioms TIO.EntryAccommodationExit.claim_8_4_j
#print axioms TIO.EntryAccommodationExit.tieBundle
#print axioms TIO.EntryAccommodationExit.tieSeparate
#print axioms TIO.EntryAccommodationExit.claim_8_4_k
#print axioms TIO.EntryAccommodationExit.claim_8_4_k_counterexample
#print axioms TIO.EntryAccommodationExit.claim_8_4_l
#print axioms TIO.EntryAccommodationExit.claim_8_4_l_monotone
#print axioms TIO.EntryAccommodationExit.claim_8_4_l_instance
#print axioms TIO.EntryAccommodationExit.tie_eqm_val
#print axioms TIO.EntryAccommodationExit.tieU₁
#print axioms TIO.EntryAccommodationExit.tieU₂
#print axioms TIO.EntryAccommodationExit.tieS₁
#print axioms TIO.EntryAccommodationExit.tieS₂
#print axioms TIO.EntryAccommodationExit.claim_8_4_m
#print axioms TIO.EntryAccommodationExit.claim_8_4_m_instance
#print axioms TIO.EntryAccommodationExit.claim_8_4_m_deter
#print axioms TIO.EntryAccommodationExit.mrDist
#print axioms TIO.EntryAccommodationExit.mrSysPrice
#print axioms TIO.EntryAccommodationExit.figure_8_13
#print axioms TIO.EntryAccommodationExit.figure_8_14
#print axioms TIO.EntryAccommodationExit.claim_8_4_n
#print axioms TIO.EntryAccommodationExit.claim_8_4_n_spillover
#print axioms TIO.EntryAccommodationExit.mrF
#print axioms TIO.EntryAccommodationExit.mrF_symm
#print axioms TIO.EntryAccommodationExit.mr_slice_volume
#print axioms TIO.EntryAccommodationExit.mr_integral_clamp
#print axioms TIO.EntryAccommodationExit.mrF_volume
#print axioms TIO.EntryAccommodationExit.mr_incompat_demand_volume
#print axioms TIO.EntryAccommodationExit.mrIncProfit
#print axioms TIO.EntryAccommodationExit.mr_incompat_nash
#print axioms TIO.EntryAccommodationExit.mrCompProfit₁
#print axioms TIO.EntryAccommodationExit.mrCompProfit₂
#print axioms TIO.EntryAccommodationExit.mr_component_cost
#print axioms TIO.EntryAccommodationExit.claim_8_4_n_unitDemand
#print axioms TIO.EntryAccommodationExit.footnote_8_66
#print axioms TIO.EntryAccommodationExit.claim_8_5_a
#print axioms TIO.EntryAccommodationExit.claim_8_5_a_sign
#print axioms TIO.EntryAccommodationExit.footnote_8_70
#print axioms TIO.EntryAccommodationExit.claim_8_5_b
#print axioms TIO.EntryAccommodationExit.claim_8_5_c
#print axioms TIO.EntryAccommodationExit.claim_8_5_d
#print axioms TIO.EntryAccommodationExit.claim_8_5_e
#print axioms TIO.EntryAccommodationExit.claim_8_5_e_nhds
#print axioms TIO.EntryAccommodationExit.ceDemand
#print axioms TIO.EntryAccommodationExit.ceCost
#print axioms TIO.EntryAccommodationExit.ceProfit
#print axioms TIO.EntryAccommodationExit.claim_8_5_e_counterexample
#print axioms TIO.EntryAccommodationExit.elUnitCost
#print axioms TIO.EntryAccommodationExit.elUnitCost_eq
#print axioms TIO.EntryAccommodationExit.el_integral_Ioi
#print axioms TIO.EntryAccommodationExit.el_tsum
#print axioms TIO.EntryAccommodationExit.elV
#print axioms TIO.EntryAccommodationExit.eq_8_1
#print axioms TIO.EntryAccommodationExit.elEntrant
#print axioms TIO.EntryAccommodationExit.claim_8_6_a
#print axioms TIO.EntryAccommodationExit.el_exp_sub
#print axioms TIO.EntryAccommodationExit.eq_8_3
#print axioms TIO.EntryAccommodationExit.elDelta
#print axioms TIO.EntryAccommodationExit.el_exp_delta
#print axioms TIO.EntryAccommodationExit.eq_8_2
#print axioms TIO.EntryAccommodationExit.eq_8_2_unique
#print axioms TIO.EntryAccommodationExit.claim_8_6_b
#print axioms TIO.EntryAccommodationExit.el_hasDerivAt_log
#print axioms TIO.EntryAccommodationExit.el_tendsto_ratio
#print axioms TIO.EntryAccommodationExit.eq_8_4
#print axioms TIO.EntryAccommodationExit.claim_8_6_c
#print axioms TIO.EntryAccommodationExit.claim_8_6_d
#print axioms TIO.EntryAccommodationExit.el_delta_tendsto_zero
#print axioms TIO.EntryAccommodationExit.eq_8_5
#print axioms TIO.EntryAccommodationExit.figure_8_15
#print axioms TIO.EntryAccommodationExit.pcRate
#print axioms TIO.EntryAccommodationExit.pcRate_pos
#print axioms TIO.EntryAccommodationExit.footnote_8_74
#print axioms TIO.EntryAccommodationExit.footnote_8_74_limit
#print axioms TIO.EntryAccommodationExit.footnote_8_74_sup
#print axioms TIO.EntryAccommodationExit.mtProfit
#print axioms TIO.EntryAccommodationExit.claim_8_6_e_loss
#print axioms TIO.EntryAccommodationExit.mt_tsum
#print axioms TIO.EntryAccommodationExit.eq_8_6
#print axioms TIO.EntryAccommodationExit.claim_8_6_f
#print axioms TIO.EntryAccommodationExit.mtReaction
#print axioms TIO.EntryAccommodationExit.figure_8_16
#print axioms TIO.EntryAccommodationExit.mtKst
#print axioms TIO.EntryAccommodationExit.claim_8_6_f_instance
#print axioms TIO.EntryAccommodationExit.IsCapMPE
#print axioms TIO.EntryAccommodationExit.eq_8_7
#print axioms TIO.EntryAccommodationExit.eq_8_8
#print axioms TIO.EntryAccommodationExit.eq_8_9
#print axioms TIO.EntryAccommodationExit.eq_8_10
#print axioms TIO.EntryAccommodationExit.eq_8_11
#print axioms TIO.EntryAccommodationExit.eq_8_12
#print axioms TIO.EntryAccommodationExit.eq_8_13_identity
#print axioms TIO.EntryAccommodationExit.eq_8_13
#print axioms TIO.EntryAccommodationExit.claim_8_6_g_crossDiff
#print axioms TIO.EntryAccommodationExit.claim_8_6_g
#print axioms TIO.EntryAccommodationExit.capRival
#print axioms TIO.EntryAccommodationExit.capStage
#print axioms TIO.EntryAccommodationExit.capMPE_telescope
#print axioms TIO.EntryAccommodationExit.capMPE_optimal
#print axioms TIO.EntryAccommodationExit.capMPE_zero_instance
#print axioms TIO.EntryAccommodationExit.cqProfit
#print axioms TIO.EntryAccommodationExit.cqQuartic
#print axioms TIO.EntryAccommodationExit.cqA
#print axioms TIO.EntryAccommodationExit.cqW1
#print axioms TIO.EntryAccommodationExit.cqW2
#print axioms TIO.EntryAccommodationExit.cqBeta
#print axioms TIO.EntryAccommodationExit.cqW0
#print axioms TIO.EntryAccommodationExit.cqV0
#print axioms TIO.EntryAccommodationExit.cqV
#print axioms TIO.EntryAccommodationExit.cqW
#print axioms TIO.EntryAccommodationExit.cq_isCapMPE
#print axioms TIO.EntryAccommodationExit.cqQuartic_strictAnti
#print axioms TIO.EntryAccommodationExit.cq_root
#print axioms TIO.EntryAccommodationExit.cq_den_pos
#print axioms TIO.EntryAccommodationExit.claim_8_6_h
#print axioms TIO.EntryAccommodationExit.cq_iterate
#print axioms TIO.EntryAccommodationExit.cq_stable
#print axioms TIO.EntryAccommodationExit.claim_8_6_i
#print axioms TIO.EntryAccommodationExit.cq_steady
#print axioms TIO.EntryAccommodationExit.claim_8_6_j
#print axioms TIO.EntryAccommodationExit.claim_8_6_j_mono
#print axioms TIO.EntryAccommodationExit.figure_8_17
#print axioms TIO.EntryAccommodationExit.IsCapFHEqm
#print axioms TIO.EntryAccommodationExit.CapFHState
#print axioms TIO.EntryAccommodationExit.CapFHState.mk
#print axioms TIO.EntryAccommodationExit.CapFHState.a
#print axioms TIO.EntryAccommodationExit.CapFHState.b
#print axioms TIO.EntryAccommodationExit.CapFHState.v
#print axioms TIO.EntryAccommodationExit.CapFHState.u
#print axioms TIO.EntryAccommodationExit.CapFHState.w1
#print axioms TIO.EntryAccommodationExit.CapFHState.w2
#print axioms TIO.EntryAccommodationExit.capFHR
#print axioms TIO.EntryAccommodationExit.capFHV
#print axioms TIO.EntryAccommodationExit.capFHW
#print axioms TIO.EntryAccommodationExit.capFHNext
#print axioms TIO.EntryAccommodationExit.capFHStep
#print axioms TIO.EntryAccommodationExit.capFH
#print axioms TIO.EntryAccommodationExit.capFH_succ
#print axioms TIO.EntryAccommodationExit.capFH_bellman_V
#print axioms TIO.EntryAccommodationExit.capFH_bellman_W
#print axioms TIO.EntryAccommodationExit.CapFHBounds
#print axioms TIO.EntryAccommodationExit.capFH_bounds_real
#print axioms TIO.EntryAccommodationExit.capFH_bounds_step
#print axioms TIO.EntryAccommodationExit.capFH_bounds
#print axioms TIO.EntryAccommodationExit.footnote_8_79
#print axioms TIO.EntryAccommodationExit.capFH_step_unique
#print axioms TIO.EntryAccommodationExit.footnote_8_79_unique
#print axioms TIO.EntryAccommodationExit.capFHg
#print axioms TIO.EntryAccommodationExit.capFH_b_rec
#print axioms TIO.EntryAccommodationExit.footnote_8_79_contraction
#print axioms TIO.EntryAccommodationExit.capFH_tendsto_zero
#print axioms TIO.EntryAccommodationExit.claim_8_6_h_limit
#print axioms TIO.EntryAccommodationExit.capMPE_optimal_of_bddBelow
#print axioms TIO.EntryAccommodationExit.claim_8_6_h_optimal
#print axioms TIO.EntryAccommodationExit.IsInvestPath
#print axioms TIO.EntryAccommodationExit.rampPath
#print axioms TIO.EntryAccommodationExit.rampPath_isInvestPath
#print axioms TIO.EntryAccommodationExit.investPath_ss_nonneg
#print axioms TIO.EntryAccommodationExit.claim_8_6_k
#print axioms TIO.EntryAccommodationExit.OLStrat
#print axioms TIO.EntryAccommodationExit.olSS
#print axioms TIO.EntryAccommodationExit.olRamp
#print axioms TIO.EntryAccommodationExit.claim_8_6_l
#print axioms TIO.EntryAccommodationExit.claim_8_6_l_cournot
#print axioms TIO.EntryAccommodationExit.figure_8_18
#print axioms TIO.EntryAccommodationExit.claim_8_6_m_headstart
#print axioms TIO.EntryAccommodationExit.claim_8_6_n_status_quo
#print axioms TIO.EntryAccommodationExit.claim_8_6_n_instance
#print axioms TIO.EntryAccommodationExit.pvFlow
#print axioms TIO.EntryAccommodationExit.pvTail
#print axioms TIO.EntryAccommodationExit.pvFlow_eq
#print axioms TIO.EntryAccommodationExit.pvTail_eq
#print axioms TIO.EntryAccommodationExit.pp_exp_lt
#print axioms TIO.EntryAccommodationExit.pp_exp_lt_iff
#print axioms TIO.EntryAccommodationExit.ppL₁
#print axioms TIO.EntryAccommodationExit.ppF₁
#print axioms TIO.EntryAccommodationExit.ppL₂
#print axioms TIO.EntryAccommodationExit.ppF₂
#print axioms TIO.EntryAccommodationExit.ppT₂
#print axioms TIO.EntryAccommodationExit.ppL₂_of_le
#print axioms TIO.EntryAccommodationExit.ppL₂_of_ge
#print axioms TIO.EntryAccommodationExit.ppL₁_of_le
#print axioms TIO.EntryAccommodationExit.ppL₁_of_ge
#print axioms TIO.EntryAccommodationExit.ppF₁_of_le
#print axioms TIO.EntryAccommodationExit.ppF₁_of_ge
#print axioms TIO.EntryAccommodationExit.pp_rf
#print axioms TIO.EntryAccommodationExit.pp_rf2
#print axioms TIO.EntryAccommodationExit.pp_rf0
#print axioms TIO.EntryAccommodationExit.ppT₂_spec
#print axioms TIO.EntryAccommodationExit.ppL₂_eq_T₂
#print axioms TIO.EntryAccommodationExit.ppT₂_lt
#print axioms TIO.EntryAccommodationExit.ppT₂_pos
#print axioms TIO.EntryAccommodationExit.claim_8_6_r
#print axioms TIO.EntryAccommodationExit.ppL₂_pos_of_ge
#print axioms TIO.EntryAccommodationExit.claim_8_6_T2
#print axioms TIO.EntryAccommodationExit.claim_8_6_T2_necessary
#print axioms TIO.EntryAccommodationExit.claim_8_6_T2_printed_false
#print axioms TIO.EntryAccommodationExit.pp_L₂_lt_L₁_sub_F₁
#print axioms TIO.EntryAccommodationExit.claim_8_6_s
#print axioms TIO.EntryAccommodationExit.claim_8_6_t
#print axioms TIO.EntryAccommodationExit.footnote_8_89
#print axioms TIO.EntryAccommodationExit.figure_8_20
#print axioms TIO.EntryAccommodationExit.claim_8_6_u
#print axioms TIO.EntryAccommodationExit.mono1Profit
#print axioms TIO.EntryAccommodationExit.mono2Right
#print axioms TIO.EntryAccommodationExit.duoProfitL
#print axioms TIO.EntryAccommodationExit.duoProfitR
#print axioms TIO.EntryAccommodationExit.mono2Profit
#print axioms TIO.EntryAccommodationExit.mono1_demand
#print axioms TIO.EntryAccommodationExit.pp_vol_le_of_sub
#print axioms TIO.EntryAccommodationExit.mono2_bound
#print axioms TIO.EntryAccommodationExit.claim_8_6_q
#print axioms TIO.EntryAccommodationExit.claim_8_6_v
#print axioms TIO.EntryAccommodationExit.footnote_8_91
#print axioms TIO.EntryAccommodationExit.ppWelfare
#print axioms TIO.EntryAccommodationExit.claim_8_6_w
#print axioms TIO.EntryAccommodationExit.mpShare
#print axioms TIO.EntryAccommodationExit.mpLeft
#print axioms TIO.EntryAccommodationExit.mpProfit₁
#print axioms TIO.EntryAccommodationExit.mpProfit₂
#print axioms TIO.EntryAccommodationExit.mpLeft_eq
#print axioms TIO.EntryAccommodationExit.mp_share_term
#print axioms TIO.EntryAccommodationExit.mp_nash
#print axioms TIO.EntryAccommodationExit.exitPay₁
#print axioms TIO.EntryAccommodationExit.exitPay₂
#print axioms TIO.EntryAccommodationExit.exit_game
#print axioms TIO.EntryAccommodationExit.claim_8_6_x
#print axioms TIO.EntryAccommodationExit.footnote_8_92
#print axioms TIO.EntryAccommodationExit.ppBuildExit
#print axioms TIO.EntryAccommodationExit.claim_8_6_y
#print axioms TIO.EntryAccommodationExit.exercise_8_10_i
#print axioms TIO.EntryAccommodationExit.exercise_8_10_ii
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iii
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iv
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iv_printed_false
#print axioms TIO.EntryAccommodationExit.pp_cournot_lin
#print axioms TIO.EntryAccommodationExit.footnote_8_93
#print axioms TIO.EntryAccommodationExit.entryPay
#print axioms TIO.EntryAccommodationExit.mixPay
#print axioms TIO.EntryAccommodationExit.entry_pure
#print axioms TIO.EntryAccommodationExit.entry_mixed
#print axioms TIO.EntryAccommodationExit.claim_8_6_z
#print axioms TIO.EntryAccommodationExit.footnote_8_95
#print axioms TIO.EntryAccommodationExit.claim_8_6_aa
#print axioms TIO.EntryAccommodationExit.claim_8_6_u_instance
#print axioms TIO.EntryAccommodationExit.IsSeqSPE3
#print axioms TIO.EntryAccommodationExit.review_exercise_28_b
#print axioms TIO.EntryAccommodationExit.rxCostA
#print axioms TIO.EntryAccommodationExit.rxCostB
#print axioms TIO.EntryAccommodationExit.rxP₁
#print axioms TIO.EntryAccommodationExit.rxP₂
#print axioms TIO.EntryAccommodationExit.rxP₃
#print axioms TIO.EntryAccommodationExit.rxs₃A
#print axioms TIO.EntryAccommodationExit.rxs₂A
#print axioms TIO.EntryAccommodationExit.rx_eq_of_sq
#print axioms TIO.EntryAccommodationExit.rx3A_bound
#print axioms TIO.EntryAccommodationExit.rx2A_bound
#print axioms TIO.EntryAccommodationExit.rx1A_bound
#print axioms TIO.EntryAccommodationExit.review_exercise_28_a
#print axioms TIO.EntryAccommodationExit.rxs₃B
#print axioms TIO.EntryAccommodationExit.rxs₂B
#print axioms TIO.EntryAccommodationExit.rx_sqrt5
#print axioms TIO.EntryAccommodationExit.rxq₁B
#print axioms TIO.EntryAccommodationExit.rxCostB_zero
#print axioms TIO.EntryAccommodationExit.rxP_B_eq
#print axioms TIO.EntryAccommodationExit.rx3B_bound
#print axioms TIO.EntryAccommodationExit.rx2B_bound
#print axioms TIO.EntryAccommodationExit.rx1B_bound
#print axioms TIO.EntryAccommodationExit.review_exercise_28_a_avoidable
#print axioms TIO.EntryAccommodationExit.review_exercise_29_i
#print axioms TIO.EntryAccommodationExit.review_exercise_29_ii_a
#print axioms TIO.EntryAccommodationExit.review_exercise_29_ii_c
#print axioms TIO.EntryAccommodationExit.review_exercise_29_ii_d
#print axioms TIO.EntryAccommodationExit.rx30Profit
#print axioms TIO.EntryAccommodationExit.rx30_br
#print axioms TIO.EntryAccommodationExit.rx30_nash_iff
#print axioms TIO.EntryAccommodationExit.rx30Cost
#print axioms TIO.EntryAccommodationExit.rx30I
#print axioms TIO.EntryAccommodationExit.IsRx30PerfectEqm
#print axioms TIO.EntryAccommodationExit.review_exercise_30_i
#print axioms TIO.EntryAccommodationExit.rx30U₁
#print axioms TIO.EntryAccommodationExit.rx30U₂
#print axioms TIO.EntryAccommodationExit.review_exercise_30_ii
#print axioms TIO.EntryAccommodationExit.review_exercise_30_iii
#print axioms TIO.EntryAccommodationExit.IsPredatoryAT
#print axioms TIO.EntryAccommodationExit.review_exercise_33_ii
#print axioms TIO.EntryAccommodationExit.apple_value
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iii_explain
#print axioms TIO.EntryAccommodationExit.prolif_stay_dominant
#print axioms TIO.EntryAccommodationExit.IsProlifSPE
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iv_exit_cost
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iv_zero_exit_cost
#print axioms TIO.EntryAccommodationExit.exercise_8_10_iv_blockaded
#print axioms TIO.EntryAccommodationExit.rx30Mono
#print axioms TIO.EntryAccommodationExit.rx30_mono_eq
#print axioms TIO.EntryAccommodationExit.rx30_mono_opt
#print axioms TIO.EntryAccommodationExit.rx30DuoP
#print axioms TIO.EntryAccommodationExit.rx30_duo_unique
#print axioms TIO.EntryAccommodationExit.rx30Duo₁
#print axioms TIO.EntryAccommodationExit.rx30Duo₂
#print axioms TIO.EntryAccommodationExit.rx30Mon
#print axioms TIO.EntryAccommodationExit.rx30V₁
#print axioms TIO.EntryAccommodationExit.rx30_values
#print axioms TIO.EntryAccommodationExit.IsRx30EntryFirstSPE
#print axioms TIO.EntryAccommodationExit.IsRx30InvestFirstSPE
#print axioms TIO.EntryAccommodationExit.review_exercise_30_iii_entry_first
#print axioms TIO.EntryAccommodationExit.review_exercise_30_iii_invest_first
#print axioms TIO.EntryAccommodationExit.review_exercise_30_iii_timing
#print axioms TIO.EntryAccommodationExit.rx32c
#print axioms TIO.EntryAccommodationExit.rx32F
#print axioms TIO.EntryAccommodationExit.rx32q₁
#print axioms TIO.EntryAccommodationExit.rx32q₂
#print axioms TIO.EntryAccommodationExit.rx32Duo₁
#print axioms TIO.EntryAccommodationExit.rx32Duo₂
#print axioms TIO.EntryAccommodationExit.rx32Mon
#print axioms TIO.EntryAccommodationExit.rx32V₁
#print axioms TIO.EntryAccommodationExit.rx32_values
#print axioms TIO.EntryAccommodationExit.IsRx32SPE
#print axioms TIO.EntryAccommodationExit.review_exercise_32_i
#print axioms TIO.EntryAccommodationExit.review_exercise_32_ii
#print axioms TIO.EntryAccommodationExit.review_exercise_32_iii
#print axioms TIO.EntryAccommodationExit.rx33W
#print axioms TIO.EntryAccommodationExit.review_exercise_33_i
#print axioms TIO.EntryAccommodationExit.review_exercise_33_i_efficient_rival
#print axioms TIO.EntryAccommodationExit.review_exercise_33_iii
