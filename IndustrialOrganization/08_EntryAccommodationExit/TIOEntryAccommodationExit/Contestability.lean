/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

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
