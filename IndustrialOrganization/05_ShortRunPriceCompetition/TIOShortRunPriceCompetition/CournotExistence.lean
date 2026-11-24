/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.CournotOligopoly
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Cournot equilibrium: existence and uniqueness

Tirole, *The Theory of Industrial Organization*, §5.7.1.1-§5.7.1.2, pp. 224-226.

Two firms play the exact Cournot game of §5.4 (`courProfit`, `IsCourBR`, `IsCourEqm`).

**Existence, first approach (Szidarovszky–Yakowitz).**
* `footnote_5_20`: `Πⁱᵢᵢ < 0` makes the profit strictly concave in own output, so the reaction
  function is single-valued.
* `claim_5_7_a`: with continuous demand and costs and strictly concave profits, the reaction
  function is continuous; compactness comes from `P(Q) ≤ 0` for `Q ≥ Q̄` and nondecreasing
  costs, which also bound best responses by `Q̄` (generic `ce_argmax_continuousOn`).
* `claim_5_7_b`: `P(0) > Cᵢ'(0)` makes the monopoly output `Rᵢ(0)` positive.
* `figure_5_7`: continuous reaction curves with `Rⱼ⁻¹(0) > Rᵢ(0)` intersect (intermediate value
  theorem); `claim_5_7_c` the resulting existence of a Cournot equilibrium; `claim_5_7_d` the
  linear-demand, constant-marginal-cost instance.
* `footnote_5_21`, `footnote_5_21_mono`, `footnote_5_21_eqm`, `footnote_5_21_instance`: the
  aggregate approach — the responses `qᵢ(Q)` defined by `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0` (or `0`)
  are nonincreasing (strictly while positive), Cournot equilibria of the `n`-firm game (MWG's
  `IsCournotGenNE`) are exactly the profiles of aggregate responses to their own total, and
  `Q = Σᵢ qᵢ(Q)` has exactly one solution.
* `claim_5_7_e`: the large-`n` remark (eventual strict concavity at the relevant outputs).

**Existence, second approach (McManus, Roberts–Sonnenschein).** `claim_5_7_f` (convex costs:
`q + R(q)` is nondecreasing, so the common reaction function jumps only up, bridged from MWG's
Exercise 12.C.8(c)), `figure_5_8` (a downward jump across the diagonal and no fixed point),
`claim_5_7_g` (a symmetric equilibrium exists, from MWG's Exercise 12.C.8(d) plus a bound
argument). `footnote_5_23`: the footnote's own setting implies a contradiction, but only after
adding the first-order conditions; `footnote_5_23_gap` shows the added inequalities alone are
consistent when `P'' ≥ 0`.

**Uniqueness.** `figure_5_9` (a continuum of equilibria, from MWG's Exercise 12.C.8(e)),
`claim_5_7_h` (`|Rᵢ'| = |Πⁱᵢⱼ/Πⁱᵢᵢ|`), `claim_5_7_i` (`R₁` steeper than `R₂` at every
intersection ⇒ at most one intersection), `claim_5_7_j` (`|Πⁱᵢᵢ| > |Πⁱᵢⱼ|` ⇒ `|Rᵢ'| < 1`),
`claim_5_7_k` (`|Rᵢ'| < 1` ⇒ uniqueness), `claim_5_7_l` (linear demand, constant returns),
`footnote_5_24` (`n` firms, row diagonal dominance `Σ_{j≠i} |Πⁱᵢⱼ| < |Πⁱᵢᵢ|`),
`footnote_5_24_printed_false` (the printed `|Σ_{j≠i} Πⁱᵢⱼ| < |Πⁱᵢᵢ|` does not suffice without
perfect substitutes), `footnote_5_24_cournot` (with perfect substitutes the two coincide).

Departures are listed in `docs/corrections.md`.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower Filter Topology

/-! ### Single-valued and continuous reaction functions (p. 224) -/

/-- Two maximizers of a strictly concave function on `[0, ∞)` coincide. -/
theorem ce_max_unique {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ (Set.Ici 0) g) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzm : ∀ y, 0 ≤ y → g y ≤ g z)
    (hwm : ∀ y, 0 ≤ y → g y ≤ g w) : z = w := by
  by_contra hne
  have h := hg.2 (Set.mem_Ici.2 hz) (Set.mem_Ici.2 hw) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h1 := hzm (1 / 2 * z + 1 / 2 * w) (by linarith)
  have h2 := hwm z hz
  have h3 := hzm w hw
  linarith

/-- **Footnote 20** (Tirole, §5.7.1.1, p. 224): if `Πⁱᵢᵢ < 0`, reaction functions are
single-valued. If the own-output profit `g` has second derivative `g'' < 0` on `(0, ∞)`, it is
strictly concave on `[0, ∞)`, and two best responses (maximizers on `[0, ∞)`) coincide. -/
theorem footnote_5_20 {g g' g'' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) (hneg : ∀ y, 0 < y → g'' y < 0) :
    StrictConcaveOn ℝ (Set.Ici 0) g ∧ ∀ z w : ℝ, 0 ≤ z → 0 ≤ w →
      (∀ y, 0 ≤ y → g y ≤ g z) → (∀ y, 0 ≤ y → g y ≤ g w) → z = w := by
  have hd : deriv g = g' := funext fun y => (hg y).deriv
  have hanti : StrictAntiOn g' (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y _ => (hg' y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hg' y).deriv]
    exact hneg y hy
  have hc : StrictConcaveOn ℝ (Set.Ici 0) g := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
      (fun y _ => (hg y).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici, hd]
    exact hanti
  exact ⟨hc, fun z w hz hw hzm hwm => ce_max_unique hc hz hw hzm hwm⟩

/-- A unique maximizer `R(x)` of `f(·, x)` over `[0, ∞)`, lying in `[0, B]`, depends
continuously on `x ≥ 0` when `f` is jointly continuous (a closed-graph argument). -/
theorem ce_argmax_continuousOn {f : ℝ → ℝ → ℝ} (hf : Continuous fun w : ℝ × ℝ => f w.1 w.2)
    {R : ℝ → ℝ} {B : ℝ} (hRB : ∀ x, 0 ≤ x → R x ∈ Set.Icc 0 B)
    (hRmax : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → f y x ≤ f (R x) x)
    (huniq : ∀ x, 0 ≤ x → ∀ z, 0 ≤ z → (∀ y, 0 ≤ y → f y x ≤ f z x) → z = R x) :
    ContinuousOn R (Set.Ici 0) := by
  set S : ℝ → ℝ := fun x => R (max x 0) with hS
  have hSc : Continuous S := by
    rw [continuous_iff_seqContinuous]
    intro u p hu
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have hv : Tendsto (fun n => max (u (ns n)) 0) atTop (𝓝 (max p 0)) :=
      (hu.comp hns).max tendsto_const_nhds
    obtain ⟨z, hz, φ, hφ, hzlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).tendsto_subseq
      (x := fun n => S (u (ns n))) (fun n => hRB _ (le_max_right _ _))
    have hvφ : Tendsto (fun n => max (u (ns (φ n))) 0) atTop (𝓝 (max p 0)) :=
      hv.comp hφ.tendsto_atTop
    have hzmax : ∀ y, 0 ≤ y → f y (max p 0) ≤ f z (max p 0) := by
      intro y hy
      have h1 : Tendsto (fun n => f y (max (u (ns (φ n))) 0)) atTop (𝓝 (f y (max p 0))) :=
        (hf.tendsto (y, max p 0)).comp (tendsto_const_nhds.prodMk_nhds hvφ)
      have h2 : Tendsto (fun n => f (S (u (ns (φ n)))) (max (u (ns (φ n))) 0)) atTop
          (𝓝 (f z (max p 0))) :=
        (hf.tendsto (z, max p 0)).comp (hzlim.prodMk_nhds hvφ)
      exact le_of_tendsto_of_tendsto' h1 h2 fun n => hRmax _ (le_max_right _ _) y hy
    have hzR := huniq _ (le_max_right p 0) z hz.1 hzmax
    refine ⟨φ, ?_⟩
    rw [show S p = z from hzR.symm]
    exact hzlim
  exact hSc.continuousOn.congr fun x hx => by simp [hS, max_eq_left (Set.mem_Ici.1 hx)]

/-- **Claim** (Tirole, §5.7.1.1, p. 224): "with concave profit functions, one can define
continuous reaction functions `Rᵢ(qⱼ)`". If `P` and `C` are continuous, the profit is strictly
concave in own output (footnote 20), `R(qⱼ)` is a best response to every `qⱼ ≥ 0`, and (for
compactness) `P(Q) ≤ 0` for `Q ≥ Q̄` and `C` is nondecreasing, then `R` is continuous on
`[0, ∞)` and `R(qⱼ) ≤ Q̄`. -/
theorem claim_5_7_a {P C R : ℝ → ℝ} {Qbar : ℝ} (hP : Continuous P) (hC : Continuous C)
    (hconc : ∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit P C y qj)
    (hR : ∀ qj, 0 ≤ qj → IsCourBR P C qj (R qj)) (hQ : 0 ≤ Qbar)
    (hPneg : ∀ Q, Qbar ≤ Q → P Q ≤ 0) (hCm : MonotoneOn C (Set.Ici 0)) :
    ContinuousOn R (Set.Ici 0) ∧ ∀ qj, 0 ≤ qj → R qj ≤ Qbar := by
  have huniq : ∀ x, 0 ≤ x → ∀ z, 0 ≤ z → (∀ y, 0 ≤ y → courProfit P C y x ≤
      courProfit P C z x) → z = R x := fun x hx z hz hzm =>
    ce_max_unique (hconc x hx) hz (hR x hx).1 hzm (hR x hx).2
  have hbound : ∀ qj, 0 ≤ qj → R qj ≤ Qbar := by
    intro qj hqj
    by_contra hlt
    push Not at hlt
    have hR0 : 0 ≤ R qj := (hR qj hqj).1
    have hneg : P (R qj + qj) ≤ 0 := hPneg _ (by linarith)
    have hc : C 0 ≤ C (R qj) := hCm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hR0) hR0
    have hle : courProfit P C (R qj) qj ≤ courProfit P C 0 qj := by
      simp only [courProfit, zero_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hR0 hneg]
    have h0 : (0 : ℝ) = R qj := huniq qj hqj 0 le_rfl fun y hy => ((hR qj hqj).2 y hy).trans hle
    linarith
  refine ⟨ce_argmax_continuousOn (f := fun y x => courProfit P C y x) (B := Qbar)
    (by unfold courProfit; fun_prop) (fun x hx => ⟨(hR x hx).1, hbound x hx⟩)
    (fun x hx => (hR x hx).2) huniq, hbound⟩

/-- **Claim** (Tirole, §5.7.1.1, p. 224): if `P(0) > Cᵢ'(0)`, "each firm would like to produce
at least a small quantity if it were a monopoly": every best response to `qⱼ = 0` is positive. -/
theorem claim_5_7_b {P P' C C' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ y, HasDerivAt C (C' y) y) (h0 : C' 0 < P 0) {q : ℝ} (hq : IsCourBR P C 0 q) :
    0 < q := by
  have hd := cour_hasDerivAt_profit hP hC 0 0
  have he : courMarg P P' C' 0 0 = P 0 - C' 0 := by simp [courMarg]
  obtain ⟨y, hy, -, hlt⟩ := cour_exists_right hd (by rw [he]; linarith) one_pos
  have hlt' : courProfit P C 0 0 < courProfit P C y 0 := hlt
  rcases hq.1.lt_or_eq with h | h
  · exact h
  · have := hq.2 y hy.le
    rw [← h] at this
    linarith

/-- **Figure 5.7** (Tirole, §5.7.1.1, p. 225): the reaction curves intersect. If `R₁`, `R₂` are
continuous and nonnegative on `[0, ∞)` and firm 2 produces nothing in reaction to some
`a = R₂⁻¹(0)` exceeding firm 1's monopoly output `R₁(0)`, then there is `(q₁, q₂)` with
`q₁ = R₁(q₂)` and `q₂ = R₂(q₁)`. (Intermediate value theorem for `q₁ ↦ q₁ − R₁(R₂(q₁))` on
`[0, a]`; the symmetric condition `R₁⁻¹(0) > R₂(0)` is not needed for existence.) -/
theorem figure_5_7 {R₁ R₂ : ℝ → ℝ} (h₁ : ContinuousOn R₁ (Set.Ici 0))
    (h₂ : ContinuousOn R₂ (Set.Ici 0)) (h₁0 : ∀ x, 0 ≤ x → 0 ≤ R₁ x)
    (h₂0 : ∀ x, 0 ≤ x → 0 ≤ R₂ x) {a : ℝ} (ha : R₁ 0 < a) (hRa : R₂ a = 0) :
    ∃ q₁ q₂, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ = R₁ q₂ ∧ q₂ = R₂ q₁ := by
  have ha0 : 0 ≤ a := le_trans (h₁0 0 le_rfl) ha.le
  have hmaps : Set.MapsTo R₂ (Set.Icc 0 a) (Set.Ici 0) := fun x hx => Set.mem_Ici.2 (h₂0 x hx.1)
  have hcont : ContinuousOn (fun x => x - R₁ (R₂ x)) (Set.Icc 0 a) :=
    continuousOn_id.sub (h₁.comp (h₂.mono Set.Icc_subset_Ici_self) hmaps)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x => x - R₁ (R₂ x)) 0) ((fun x => x - R₁ (R₂ x)) a) := by
    simp only [Set.mem_Icc, hRa]
    exact ⟨by linarith [h₁0 (R₂ 0) (h₂0 0 le_rfl)], by linarith⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc ha0 hcont hmem
  have hx0' : x - R₁ (R₂ x) = 0 := hx0
  exact ⟨x, R₂ x, hx.1, h₂0 x hx.1, by linarith, rfl⟩

/-- **Claim** (Tirole, §5.7.1.1, pp. 224-225): existence of a pure-strategy Cournot equilibrium
(Szidarovszky–Yakowitz). With continuous demand and costs, profits strictly concave in own output,
reaction functions `Rᵢ`, the compactness conditions of `claim_5_7_a`, and `R₂⁻¹(0) > R₁(0)`
(`R₂(a) = 0` for some `a > R₁(0)`), a Cournot equilibrium exists. -/
theorem claim_5_7_c {P C₁ C₂ R₁ R₂ : ℝ → ℝ} {Qbar a : ℝ} (hP : Continuous P)
    (hC₁ : Continuous C₁) (hC₂ : Continuous C₂)
    (hconc₁ : ∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit P C₁ y qj)
    (hconc₂ : ∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit P C₂ y qj)
    (hR₁ : ∀ qj, 0 ≤ qj → IsCourBR P C₁ qj (R₁ qj))
    (hR₂ : ∀ qj, 0 ≤ qj → IsCourBR P C₂ qj (R₂ qj)) (hQ : 0 ≤ Qbar)
    (hPneg : ∀ Q, Qbar ≤ Q → P Q ≤ 0) (hm₁ : MonotoneOn C₁ (Set.Ici 0))
    (hm₂ : MonotoneOn C₂ (Set.Ici 0)) (ha : R₁ 0 < a) (hRa : R₂ a = 0) :
    ∃ q₁ q₂, IsCourEqm P C₁ C₂ q₁ q₂ := by
  obtain ⟨c₁, -⟩ := claim_5_7_a hP hC₁ hconc₁ hR₁ hQ hPneg hm₁
  obtain ⟨c₂, -⟩ := claim_5_7_a hP hC₂ hconc₂ hR₂ hQ hPneg hm₂
  obtain ⟨q₁, q₂, h1, h2, e1, e2⟩ := figure_5_7 c₁ c₂ (fun x hx => (hR₁ x hx).1)
    (fun x hx => (hR₂ x hx).1) ha hRa
  refine ⟨q₁, q₂, ?_, ?_⟩
  · rw [e1]; exact hR₁ q₂ h2
  · rw [e2]; exact hR₂ q₁ h1

/-- The linear Cournot profit `qᵢ(1 − qᵢ − qⱼ) − cqᵢ` is strictly concave in own output. -/
theorem ce_strictConcave_linear (c qj : ℝ) :
    StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit (fun Q => 1 - Q) (fun z => c * z) y qj := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [courProfit, smul_eq_mul]
  have hxy2 : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hxy)))
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_pos (mul_pos ha hb) hxy2]

/-- **Claim** (Tirole, §5.7.1.1, p. 225): the conditions "are satisfied for linear demand and
constant marginal costs as long as the latter are not too high". For `P(Q) = 1 − Q`,
`Cᵢ(q) = cᵢq` with `0 ≤ cᵢ < 1` (so `P(0) > Cᵢ'(0)`) and `1 − 2c₂ + c₁ > 0`: the profits are
strictly concave in own output, the reaction functions are `Rᵢ(qⱼ) = max{0, (1 − qⱼ − cᵢ)/2}`,
`R₂⁻¹(0) = 1 − c₂ > R₁(0)`, and a Cournot equilibrium exists by `claim_5_7_c`. -/
theorem claim_5_7_d {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₁' : c₁ < 1) (h₂' : c₂ < 1)
    (h : 0 < 1 - 2 * c₂ + c₁) :
    (∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0)
      fun y => courProfit (fun Q => 1 - Q) (fun z => c₁ * z) y qj) ∧
    (∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0)
      fun y => courProfit (fun Q => 1 - Q) (fun z => c₂ * z) y qj) ∧
    (fun Q : ℝ => 1 - Q) 0 > c₁ ∧ (fun Q : ℝ => 1 - Q) 0 > c₂ ∧
    max 0 ((1 - (1 - c₂) - c₂) / 2) = 0 ∧ max 0 ((1 - 0 - c₁) / 2) < 1 - c₂ ∧
    ∃ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) q₁ q₂ := by
  have hRa : max 0 ((1 - (1 - c₂) - c₂) / 2) = (0 : ℝ) := by
    rw [show (1 - (1 - c₂) - c₂) / 2 = (0 : ℝ) by ring, max_self]
  have hR0 : max 0 ((1 - 0 - c₁) / 2) < 1 - c₂ := max_lt (by linarith) (by linarith)
  refine ⟨fun qj _ => ce_strictConcave_linear c₁ qj, fun qj _ => ce_strictConcave_linear c₂ qj,
    show (1 : ℝ) - 0 > c₁ by linarith, show (1 : ℝ) - 0 > c₂ by linarith, hRa, hR0, ?_⟩
  exact claim_5_7_c (R₁ := fun qj => max 0 ((1 - qj - c₁) / 2))
    (R₂ := fun qj => max 0 ((1 - qj - c₂) / 2)) (Qbar := 1) (a := 1 - c₂)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun qj _ => ce_strictConcave_linear c₁ qj) (fun qj _ => ce_strictConcave_linear c₂ qj)
    (fun qj hqj => (claim_5_4_i c₁ hqj).1) (fun qj hqj => (claim_5_4_i c₂ hqj).1) zero_le_one
    (fun Q hQ => show 1 - Q ≤ 0 by linarith)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy h₁)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy h₂) hR0 hRa


/-! ### Footnote 21: the aggregate approach (p. 225) -/

/-- The first-order condition of footnote 21, `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q)`, as a function of total
output `Q` and own output `qᵢ`. -/
def ceAggFOC (P P' C' : ℝ → ℝ) (Q y : ℝ) : ℝ := P Q - C' y + y * P' Q

/-- `y` is firm `i`'s output `qᵢ(Q)` in footnote 21 at total output `Q`: a positive solution of
`P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0`, or `0` when there is none (in the Kuhn–Tucker form
`P(Q) − Cᵢ'(0) ≤ 0`). -/
def IsAggResponse (P P' C' : ℝ → ℝ) (Q y : ℝ) : Prop :=
  (0 < y ∧ ceAggFOC P P' C' Q y = 0) ∨ (y = 0 ∧ ceAggFOC P P' C' Q 0 ≤ 0)

theorem IsAggResponse.nonneg {P P' C' : ℝ → ℝ} {Q y : ℝ} (h : IsAggResponse P P' C' Q y) :
    0 ≤ y := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.le
  · exact h.ge

/-- **Footnote 21** (Tirole, §5.7.1.1, p. 225): "`qᵢ(Q)` is continuous and nonincreasing", and
strictly decreasing where positive. With `P` strictly decreasing, `P' ≤ 0` nonincreasing
(`P'' ≤ 0`) and `Cᵢ'` nondecreasing (`Cᵢ'' ≥ 0`), on `[0, ∞)`: if `Q < Q'` then
`qᵢ(Q') ≤ qᵢ(Q)`, strictly if `qᵢ(Q) > 0`. -/
theorem footnote_5_21_mono {P P' C' : ℝ → ℝ} (hP : StrictAntiOn P (Set.Ici 0))
    (hP'neg : ∀ Q, 0 ≤ Q → P' Q ≤ 0) (hP'anti : AntitoneOn P' (Set.Ici 0))
    (hC' : MonotoneOn C' (Set.Ici 0)) {Q Q' y y' : ℝ} (hQ : 0 ≤ Q) (hQQ : Q < Q')
    (hy : IsAggResponse P P' C' Q y) (hy' : IsAggResponse P P' C' Q' y') :
    y' ≤ y ∧ (0 < y → y' < y) := by
  have hy0 := hy.nonneg
  have hQ' : 0 ≤ Q' := by linarith
  have hPlt : P Q' < P Q := hP (Set.mem_Ici.2 hQ) (Set.mem_Ici.2 hQ') hQQ
  rcases hy' with ⟨hpos', hfoc'⟩ | ⟨h0', -⟩
  · unfold ceAggFOC at hfoc'
    have hneg' := hP'neg Q' hQ'
    rcases hy with ⟨hpos, hfoc⟩ | ⟨h0, hcorner⟩
    · unfold ceAggFOC at hfoc
      have hlt : y' < y := by
        by_contra hle
        push Not at hle
        have h1 : C' y ≤ C' y' := hC' (Set.mem_Ici.2 hy0) (Set.mem_Ici.2 hpos'.le) hle
        have h2 : P' Q' ≤ P' Q := hP'anti (Set.mem_Ici.2 hQ) (Set.mem_Ici.2 hQ') hQQ.le
        have h3 : y' * P' Q' ≤ y' * P' Q := mul_le_mul_of_nonneg_left h2 hpos'.le
        have h4 : y' * P' Q ≤ y * P' Q :=
          mul_le_mul_of_nonpos_right hle (hP'neg Q hQ)
        linarith
      exact ⟨hlt.le, fun _ => hlt⟩
    · exfalso
      unfold ceAggFOC at hcorner
      have h1 : C' 0 ≤ C' y' := hC' (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hpos'.le) hpos'.le
      have h3 : y' * P' Q' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos'.le hneg'
      linarith
  · rw [h0']
    exact ⟨hy0, id⟩

/-- At a given total output the aggregate response is unique when `P'(Q) < 0` and `Cᵢ'` is
nondecreasing. -/
theorem footnote_5_21_response_unique {P P' C' : ℝ → ℝ} (hC' : MonotoneOn C' (Set.Ici 0))
    {Q y y' : ℝ} (hP' : P' Q < 0) (hy : IsAggResponse P P' C' Q y)
    (hy' : IsAggResponse P P' C' Q y') : y = y' := by
  have key : ∀ a b, IsAggResponse P P' C' Q a → IsAggResponse P P' C' Q b → a < b → False := by
    intro a b ha hb hab
    have ha0 := ha.nonneg
    rcases hb with ⟨hb0, hbf⟩ | ⟨hb0, -⟩
    · have h1 : C' a ≤ C' b := hC' (Set.mem_Ici.2 ha0) (Set.mem_Ici.2 hb0.le) hab.le
      have h2 : b * P' Q < a * P' Q := mul_lt_mul_of_neg_right hab hP'
      unfold ceAggFOC at hbf
      rcases ha with ⟨-, haf⟩ | ⟨ha0', hac⟩
      · unfold ceAggFOC at haf; linarith
      · rw [ha0'] at h1 h2
        unfold ceAggFOC at hac
        linarith
    · linarith
  rcases lt_trichotomy y y' with h | h | h
  · exact (key y y' hy hy' h).elim
  · exact h
  · exact (key y' y hy' hy h).elim

/-- **Footnote 21** (Tirole, §5.7.1.1, p. 225): "a pure-strategy Cournot equilibrium is obtained
by finding an aggregate output such that `Q = Σᵢ qᵢ(Q)`". For `n` firms (MWG's
`IsCournotGenNE`, quantities in `[0, ∞)`), with `P` strictly decreasing, `P' ≤ 0` nonincreasing
and each `Cᵢ'` nondecreasing on `[0, ∞)`: `q` is a Cournot equilibrium iff every `qᵢ` is firm
`i`'s aggregate response to the total `Q = Σⱼ qⱼ`. -/
theorem footnote_5_21_eqm {ι : Type*} [Fintype ι] [DecidableEq ι] {P P' : ℝ → ℝ}
    {C C' : ι → ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hC : ∀ k y, HasDerivAt (C k) (C' k y) y)
    (hanti : StrictAntiOn P (Set.Ici 0)) (hP'neg : ∀ Q, 0 ≤ Q → P' Q ≤ 0)
    (hP'anti : AntitoneOn P' (Set.Ici 0)) (hC' : ∀ k, MonotoneOn (C' k) (Set.Ici 0))
    (q : ι → ℝ) :
    IsCournotGenNE P C q ↔ ∀ k, IsAggResponse P P' (C' k) (∑ j, q j) (q k) := by
  -- the profit of firm `k` as a function of its own output
  have hprof : ∀ k y, cournotGenProfit P C (Function.update q k y) k =
      P (y + (∑ j, q j - q k)) * y - C k y := by
    intro k y
    simp only [cournotGenProfit, Function.update_self, sum_update_eq]
  have hderiv : ∀ k R y, HasDerivAt (fun y => P (y + R) * y - C k y)
      (P' (y + R) * y + P (y + R) - C' k y) y := by
    intro k R y
    have h1 : HasDerivAt (fun y => y + R) 1 y := (hasDerivAt_id' y).add_const R
    have h2 := (hP (y + R)).comp y h1
    exact ((h2.mul (hasDerivAt_id' y)).sub (hC k y)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have hown : ∀ k, cournotGenProfit P C q k = P (q k + (∑ j, q j - q k)) * q k - C k (q k) := by
    intro k
    rw [← hprof, Function.update_eq_self]
  constructor
  · intro hq k
    rcases (hq.1 k).lt_or_eq with hk | hk
    · left
      refine ⟨hk, ?_⟩
      have := cc_foc hP hC hq hk
      unfold ceAggFOC
      linarith
    · right
      refine ⟨hk.symm, ?_⟩
      by_contra hpos
      push Not at hpos
      set R := ∑ j, q j - q k with hR
      have hQ : 0 + R = ∑ j, q j := by rw [hR, ← hk]; ring
      have hd := hderiv k R 0
      unfold ceAggFOC at hpos
      rw [← hQ] at hpos
      obtain ⟨y, hy, -, hlt⟩ := cour_exists_right hd (by linarith) one_pos
      have hle := hq.2 k y hy.le
      rw [hprof, hown, ← hR, ← hk] at hle
      linarith
  · intro hresp
    refine ⟨fun k => (hresp k).nonneg, fun k y hy => ?_⟩
    have hq0 : ∀ j, 0 ≤ q j := fun j => (hresp j).nonneg
    set R := ∑ j, q j - q k with hR
    have hR0 : 0 ≤ R := by
      rw [hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [add_sub_cancel_left]
      exact Finset.sum_nonneg fun j _ => hq0 j
    set f : ℝ → ℝ := fun y => P (y + R) * y - C k y with hf
    set g : ℝ → ℝ := fun y => P' (y + R) * y + P (y + R) - C' k y with hg
    have hfd : ∀ y, HasDerivAt f (g y) y := hderiv k R
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hfd y).continuousAt
    have hganti : ∀ a b, 0 ≤ a → a ≤ b → g b ≤ g a := by
      intro a b ha hab
      have hPab : P (b + R) ≤ P (a + R) :=
        hanti.antitoneOn (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
          (by linarith)
      have h1 : P' (b + R) * b ≤ P' (b + R) * a :=
        mul_le_mul_of_nonpos_left hab (hP'neg _ (by linarith))
      have h2 : P' (b + R) * a ≤ P' (a + R) * a :=
        mul_le_mul_of_nonneg_right
          (hP'anti (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)) ha
      have h3 : C' k a ≤ C' k b := hC' k (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith)) hab
      simp only [hg]
      linarith
    have hQ : q k + R = ∑ j, q j := by rw [hR]; ring
    have hgk : g (q k) ≤ 0 ∧ (0 < q k → g (q k) = 0) := by
      rcases hresp k with ⟨hpos, hfoc⟩ | ⟨h0, hcorner⟩
      · unfold ceAggFOC at hfoc
        rw [← hQ] at hfoc
        have : g (q k) = 0 := by simp only [hg]; linarith
        exact ⟨this.le, fun _ => this⟩
      · unfold ceAggFOC at hcorner
        rw [← hQ, h0] at hcorner
        refine ⟨?_, fun h => by rw [h0] at h; exact absurd h (lt_irrefl 0)⟩
        simp only [hg, h0]
        linarith
    have hval : ∀ z, cournotGenProfit P C (Function.update q k z) k = f z := fun z => by
      rw [hprof]
    rw [hval, hown]
    change f y ≤ f (q k)
    rcases lt_trichotomy y (q k) with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f g hlt hfc.continuousOn
        fun x _ => hfd x
      have hpos : 0 < q k := by linarith
      have hgξ : g (q k) ≤ g ξ := hganti ξ (q k) (by linarith [hξ.1]) hξ.2.le
      have hg0 := hgk.2 hpos
      rw [eq_div_iff (by linarith)] at hξe
      nlinarith [mul_le_mul_of_nonneg_right hgξ (sub_nonneg.2 hlt.le)]
    · rw [heq]
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f g hgt hfc.continuousOn
        fun x _ => hfd x
      have hgξ : g ξ ≤ g (q k) := hganti (q k) ξ (hq0 k) hξ.1.le
      rw [eq_div_iff (by linarith)] at hξe
      nlinarith [mul_le_mul_of_nonneg_right (hgξ.trans hgk.1) (sub_nonneg.2 hgt.le)]

/-- **Footnote 21** (Tirole, §5.7.1.1, p. 225): `Q = Σᵢ qᵢ(Q)` has a solution, and only one. If
each `qᵢ(Q)` is continuous on `[0, Q̄]` and nonincreasing on `[0, ∞)`, `Σᵢ qᵢ(0) ≥ 0` and
`Σᵢ qᵢ(Q̄) < Q̄` (Tirole: for `Q̄` with `P(Q̄) = 0`), there is exactly one `Q ≥ 0` with
`Q = Σᵢ qᵢ(Q)`, and it lies in `[0, Q̄]`. The problem is one-dimensional, so the intermediate
value theorem replaces Brouwer's theorem. -/
theorem footnote_5_21 {ι : Type*} [Fintype ι] {qf : ι → ℝ → ℝ} {Qbar : ℝ} (hQbar : 0 ≤ Qbar)
    (hc : ∀ i, ContinuousOn (qf i) (Set.Icc 0 Qbar)) (hanti : ∀ i, AntitoneOn (qf i) (Set.Ici 0))
    (h0 : 0 ≤ ∑ i, qf i 0) (hbar : ∑ i, qf i Qbar < Qbar) :
    ∃ Q ∈ Set.Icc 0 Qbar, Q = ∑ i, qf i Q ∧ ∀ Q', 0 ≤ Q' → Q' = ∑ i, qf i Q' → Q' = Q := by
  have hcont : ContinuousOn (fun Q => Q - ∑ i, qf i Q) (Set.Icc 0 Qbar) :=
    continuousOn_id.sub (continuousOn_finsetSum _ fun i _ => hc i)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun Q => Q - ∑ i, qf i Q) 0)
      ((fun Q => Q - ∑ i, qf i Q) Qbar) := by
    simp only [Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Q, hQ, hQ0⟩ := intermediate_value_Icc hQbar hcont hmem
  have hQ0' : Q - ∑ i, qf i Q = 0 := hQ0
  have hmono : ∀ a b, 0 ≤ a → a < b → ∑ i, qf i b ≤ ∑ i, qf i a := fun a b ha hab =>
    Finset.sum_le_sum fun i _ =>
      hanti i (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith)) hab.le
  refine ⟨Q, hQ, by linarith, fun Q' hQ' hfix => ?_⟩
  rcases lt_trichotomy Q' Q with h | h | h
  · have := hmono Q' Q hQ' h; linarith
  · exact h
  · have := hmono Q Q' hQ.1 h; linarith

/-- **Footnote 21, instance** (Tirole, p. 225). `n` firms, `P(Q) = 1 − Q` and
`Cᵢ(q) = cᵢq + q²/2` with `cᵢ ≥ 0`: `qᵢ(Q) = max{0, (1 − Q − cᵢ)/2}` is the aggregate
response, every hypothesis of `footnote_5_21_mono`, `footnote_5_21_eqm` and `footnote_5_21` holds
(with `Q̄ = 1`), and the unique fixed point gives a Cournot equilibrium. -/
theorem footnote_5_21_instance {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) :
    StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) ∧
    (∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q) ∧
    (∀ k y, HasDerivAt (fun y => c k * y + y ^ 2 / 2) (c k + y) y) ∧
    (∀ i Q, 0 ≤ Q → IsAggResponse (fun Q => 1 - Q) (fun _ => -1) (fun y => c i + y) Q
      (max 0 ((1 - Q - c i) / 2))) ∧
    (∃ Q ∈ Set.Icc (0 : ℝ) 1, Q = ∑ i, max 0 ((1 - Q - c i) / 2) ∧
      ∀ Q', 0 ≤ Q' → Q' = ∑ i, max 0 ((1 - Q' - c i) / 2) → Q' = Q) ∧
    ∃ q : ι → ℝ, IsCournotGenNE (fun Q => 1 - Q) (fun k y => c k * y + y ^ 2 / 2) q := by
  have hP : StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) := fun x _ y _ h =>
    show 1 - y < 1 - x by linarith
  have hPd : ∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q := fun Q => by
    simpa using (hasDerivAt_id' Q).const_sub 1
  have hCd : ∀ k y, HasDerivAt (fun y => c k * y + y ^ 2 / 2) (c k + y) y := fun k y => by
    have := ((hasDerivAt_id' y).const_mul (c k)).add ((hasDerivAt_pow 2 y).div_const 2)
    exact this.congr_deriv (by ring)
  have hresp : ∀ i Q, 0 ≤ Q → IsAggResponse (fun Q => 1 - Q) (fun _ => -1) (fun y => c i + y)
      Q (max 0 ((1 - Q - c i) / 2)) := by
    intro i Q _
    unfold IsAggResponse ceAggFOC
    rcases lt_or_ge 0 ((1 - Q - c i) / 2) with h | h
    · left
      rw [max_eq_right h.le]
      exact ⟨h, by ring⟩
    · right
      rw [max_eq_left h]
      exact ⟨rfl, by linarith⟩
  have hfix := footnote_5_21 (qf := fun i Q => max 0 ((1 - Q - c i) / 2)) zero_le_one
    (fun i => by fun_prop)
    (fun i x _ y _ hxy => max_le_max le_rfl (by linarith))
    (Finset.sum_nonneg fun i _ => le_max_left _ _)
    (by
      have : ∀ i, max 0 ((1 - 1 - c i) / 2) = (0 : ℝ) := fun i =>
        max_eq_left (by linarith [hc0 i])
      simp only [this, Finset.sum_const_zero]
      norm_num)
  refine ⟨hP, hPd, hCd, hresp, hfix, ?_⟩
  obtain ⟨Q, hQ, hQe, -⟩ := hfix
  refine ⟨fun i => max 0 ((1 - Q - c i) / 2), ?_⟩
  rw [footnote_5_21_eqm hPd (fun k y => hCd k y) hP (fun _ _ => by norm_num)
    (fun _ _ _ _ _ => le_rfl) (fun k x _ y _ hxy => show c k + x ≤ c k + y by linarith)]
  intro k
  rw [← hQe]
  exact hresp k Q hQ.1

/-! ### The large-`n` remark (p. 225) -/

/-- **Claim** (Tirole, §5.7.1.1, p. 225, Remark): with many firms the profit is eventually
strictly concave. The second derivative of `Πⁱ` is `qᵢP''(Q) + 2P'(Q) − Cᵢ''(qᵢ)` (`eq_5_7`).
Along a sequence of markets (firms `n → ∞`, demand fixed) with `Cᵢ'' ≥ 0`, `P'(Qₙ)` converging
to a strictly negative constant, `P''(Qₙ)` bounded and `qᵢ,ₙ → 0`, the second derivative is
eventually strictly negative. (Precise form: the sign at the relevant outputs.) -/
theorem claim_5_7_e {q P' P'' C'' : ℕ → ℝ} {L M : ℝ} (hL : L < 0)
    (hP' : Tendsto P' atTop (𝓝 L)) (hq : Tendsto q atTop (𝓝 0))
    (hM : ∀ n, |P'' n| ≤ M) (hC : ∀ n, 0 ≤ C'' n) :
    ∀ᶠ n in atTop, q n * P'' n + 2 * P' n - C'' n < 0 := by
  have hqa : Tendsto (fun n => |q n| * M) atTop (𝓝 0) := by
    simpa using hq.abs.mul_const M
  have h1 : Tendsto (fun n => q n * P'' n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hqa
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
  have h2 : Tendsto (fun n => q n * P'' n + 2 * P' n) atTop (𝓝 (0 + 2 * L)) :=
    h1.add (hP'.const_mul 2)
  have h3 := h2.eventually (gt_mem_nhds (by linarith : 0 + 2 * L < 0))
  filter_upwards [h3] with n hn
  linarith [hC n]

/-- **Claim 5.7.e, instance**: `P'(Qₙ) = −1`, `P''(Qₙ) = 0`, `Cᵢ'' = 0`, `qᵢ,ₙ = 1/(n + 1)`. -/
theorem claim_5_7_e_instance :
    ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) * 0 + 2 * (-1) - 0 < (0 : ℝ) :=
  claim_5_7_e (q := fun n => 1 / ((n : ℝ) + 1)) (P' := fun _ => -1) (P'' := fun _ => 0)
    (C'' := fun _ => 0) (M := 0) (by norm_num) tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by simp) (fun _ => le_rfl)

/-! ### The second approach: symmetric firms, convex costs (pp. 225-226) -/

/-- Bridge to MWG: a best response in the exact Cournot form is MWG's `IsBROn` on `[0, ∞)` with
rivals' aggregate output `qⱼ`. -/
theorem ce_courBR_iff_isBROn (P C : ℝ → ℝ) (qj y : ℝ) :
    IsCourBR P C qj y ↔ IsBROn P C (Set.Ici 0) qj y := by
  have h : ∀ z, courProfit P C z qj = cbrProfit P C qj z := fun z => by
    simp only [courProfit, cbrProfit]; rw [add_comm]; ring
  simp only [IsCourBR, IsBROn, Set.mem_Ici, h]

/-- **Claim** (Tirole, §5.7.1.1, p. 225; McManus, Roberts–Sonnenschein): "the convex-cost
assumption implies that jumps in the reaction function (which is the same for all firms) are
jumps up". If `P` is strictly decreasing and `C` convex on `[0, ∞)`, and `R(q)` is a best
response to every `q ≥ 0`, then `q ↦ q + R(q)` is nondecreasing, and wherever `R` has left and
right limits `L`, `U` at `q₀ > 0`, `L ≤ U`. No assumption on `P''`. From MWG's
Exercise 12.C.8(c). -/
theorem claim_5_7_f {P C R : ℝ → ℝ} (hP : StrictAntiOn P (Set.Ici 0))
    (hC : ConvexOn ℝ (Set.Ici 0) C) (hR : ∀ q, 0 ≤ q → IsCourBR P C q (R q)) :
    MonotoneOn (fun q => R q + q) (Set.Ici 0) ∧
      ∀ q₀ L U : ℝ, 0 < q₀ → Tendsto R (𝓝[<] q₀) (𝓝 L) → Tendsto R (𝓝[>] q₀) (𝓝 U) →
        L ≤ U := by
  have hb : ∀ q, 0 ≤ q → IsBROn P C (Set.Ici 0) q (R q) := fun q hq =>
    (ce_courBR_iff_isBROn P C q (R q)).1 (hR q hq)
  exact ⟨exercise_12_C_8c_monotone hP hC Set.ordConnected_Ici subset_rfl hb,
    fun q₀ L U hq₀ hL hU =>
      exercise_12_C_8c_jump hP hC Set.ordConnected_Ici subset_rfl hb hq₀ hL hU⟩

/-- **Claim 5.7.f, instance**: `P(Q) = 2 − Q`, `C(q) = q²`, `R(q) = max{0, (2 − q)/4}` (MWG's
`cbrSelLinear`). -/
theorem claim_5_7_f_instance :
    StrictAntiOn (fun Q : ℝ => 2 - Q) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun y : ℝ => y ^ 2) ∧
      ∀ q : ℝ, 0 ≤ q → IsCourBR (fun Q => 2 - Q) (fun y => y ^ 2) q (cbrSelLinear q) := by
  obtain ⟨h1, h2, -, h4, -⟩ := exercise_12_C_8c_instance
  exact ⟨h1, h2, fun q hq => (ce_courBR_iff_isBROn _ _ q _).2 (h4 q hq)⟩

/-- A reaction function jumping down across the diagonal (Figure 5.8, left panel). -/
noncomputable def ceJumpDown (q : ℝ) : ℝ := if q < 1 / 2 then 1 - q / 2 else (1 - q) / 2

/-- **Figure 5.8, left panel** (Tirole, §5.7.1.1, p. 226): "jumps down and nonexistence". The
function `R(q) = 1 − q/2` for `q < 1/2`, `(1 − q)/2` for `q ≥ 1/2`, is decreasing, jumps down from
values `≥ 3/4` to values `≤ 1/4` at `q = 1/2`, and crosses the 45° line nowhere: no `q` is an
optimal reaction to itself. (The right panel, "jumps up and existence", is `claim_5_7_g`.) -/
theorem figure_5_8 :
    (∀ q, q < 1 / 2 → 3 / 4 < ceJumpDown q) ∧ (∀ q, 1 / 2 ≤ q → ceJumpDown q ≤ 1 / 4) ∧
      ∀ q, ceJumpDown q ≠ q := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
  · simp only [ceJumpDown, hq, ↓reduceIte]; linarith
  · simp only [ceJumpDown, not_lt.2 hq, ↓reduceIte]; linarith
  · unfold ceJumpDown
    split_ifs with h
    · intro e; linarith
    · intro e; push Not at h; linarith

/-- **Claim** (Tirole, §5.7.1.1, p. 225; McManus, Roberts–Sonnenschein, Vives): existence for
symmetric firms with a convex cost. With `P` continuous and strictly decreasing on `[0, ∞)`,
`P(Q) ≤ 0` for `Q ≥ Q̄`, and `C` continuous, convex and nondecreasing on `[0, ∞)`, the duopoly has
a symmetric pure-strategy Cournot equilibrium `(x, x)` on quantities `[0, ∞)`. Proof: MWG's
fixed-point step for Exercise 12.C.8(d) on `[0, Q̄]` (part (c) plus a supremum argument), and
outputs above `Q̄` earn at most the profit of producing nothing. -/
theorem claim_5_7_g {P C : ℝ → ℝ} {Qbar : ℝ} (hQ : 0 ≤ Qbar) (hPc : Continuous P)
    (hCc : Continuous C) (hP : StrictAntiOn P (Set.Ici 0)) (hC : ConvexOn ℝ (Set.Ici 0) C)
    (hPneg : ∀ Q, Qbar ≤ Q → P Q ≤ 0) (hCm : MonotoneOn C (Set.Ici 0)) :
    ∃ x, 0 ≤ x ∧ IsCourEqm P C C x x := by
  obtain ⟨x, hx, hbr⟩ := cbr_symmetric_fixed_point (m := 1) hQ zero_le_one hPc hCc hP hC
  have hconv : ∀ y, cbrProfit P C (1 * x) y = courProfit P C y x := fun y => by
    simp only [cbrProfit, courProfit]; rw [one_mul, add_comm x y]; ring
  have hbr' : IsCourBR P C x x := by
    refine ⟨hx.1, fun y hy => ?_⟩
    rcases le_or_gt y Qbar with hyQ | hyQ
    · have := hbr.2 y ⟨hy, hyQ⟩
      rwa [hconv, hconv] at this
    · have h0 := hbr.2 0 ⟨le_rfl, hQ⟩
      rw [hconv, hconv] at h0
      have hneg : P (y + x) ≤ 0 := hPneg _ (by linarith [hx.1])
      have hc : C 0 ≤ C y := hCm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
      have : courProfit P C y x ≤ courProfit P C 0 x := by
        simp only [courProfit, zero_mul]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hy hneg]
      linarith
  exact ⟨x, hx.1, hbr', hbr'⟩

/-- **Claim 5.7.g, instance**: `P(Q) = 2 − Q`, `C(q) = q²`, `Q̄ = 2`. -/
theorem claim_5_7_g_instance :
    ∃ x, 0 ≤ x ∧ IsCourEqm (fun Q : ℝ => 2 - Q) (fun y => y ^ 2) (fun y => y ^ 2) x x :=
  claim_5_7_g (Qbar := 2) (by norm_num) (by fun_prop) (by fun_prop)
    (fun x _ y _ h => show 2 - y < 2 - x by linarith) (convexOn_pow 2)
    (fun Q hQ => show 2 - Q ≤ 0 by linarith)
    (fun a ha b _ h => pow_le_pow_left₀ (Set.mem_Ici.1 ha) h 2)

/-! ### Footnote 23 (p. 225) -/

/-- The symmetric difference quotient `(f(x − ε) − f(x + ε))/ε` tends to `−2f'(x)` as
`ε → 0⁺`. -/
theorem ce_symm_quot {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun ε => (f (x - ε) - f (x + ε)) / ε) (𝓝[>] 0) (𝓝 (-2 * d)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 hf
  have h1 : Tendsto (fun t => t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 d) :=
    h.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_neg.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 (ne_of_gt ht)
  have h2 := h.comp hneg
  have h3 := (h2.add h1).const_mul (-1)
  rw [show -1 * (d + d) = -2 * d by ring] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [Function.comp, smul_eq_mul, ← sub_eq_add_neg]
  field_simp
  ring

/-- **Footnote 23** (Tirole, §5.7.1.1, p. 225), in the footnote's own setting: zero costs; for
`q₁ − ε` the optimal reaction is `q₂` and for `q₁ + ε` it is `q₂' < q₂`, for all small `ε > 0`.
This is impossible: there is no jump down. The proof adds the two optimality inequalities and
expands to first order in `ε` (`−q₂P'(q₁ + q₂) ≥ −q₂'P'(q₁ + q₂')`), as in the footnote; it then
needs the first-order conditions `P + qP' = 0` at `q₂` and `q₂'` (which hold in the limit), which
the footnote omits. `P'' ≥ 0` is not used. Assumes `q₂' > 0`. -/
theorem footnote_5_23 {P P' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hanti : StrictAntiOn P (Set.Ici 0)) {q₁ q₂ q₂' ε₀ : ℝ} (hq₁ : 0 < q₁) (hε₀ : 0 < ε₀)
    (h0 : 0 < q₂') (hlt : q₂' < q₂)
    (hopt : ∀ ε, 0 < ε → ε < ε₀ →
      (∀ y, 0 ≤ y → y * P (q₁ - ε + y) ≤ q₂ * P (q₁ - ε + q₂)) ∧
      (∀ y, 0 ≤ y → y * P (q₁ + ε + y) ≤ q₂' * P (q₁ + ε + q₂'))) : False := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun Q => (hP Q).continuousAt
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  -- both are optimal reactions to `q₁` (limit `ε → 0⁺`)
  have hlim : ∀ (s : ℝ) (z : ℝ), (∀ ε, 0 < ε → ε < ε₀ →
      ∀ y, 0 ≤ y → y * P (q₁ + s * ε + y) ≤ z * P (q₁ + s * ε + z)) →
      ∀ y, 0 ≤ y → y * P (q₁ + y) ≤ z * P (q₁ + z) := by
    intro s z hs y hy
    have hc : Continuous fun ε : ℝ => z * P (q₁ + s * ε + z) - y * P (q₁ + s * ε + y) := by
      fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have : 0 ≤ z * P (q₁ + s * 0 + z) - y * P (q₁ + s * 0 + y) := by
      refine ge_of_tendsto ht ?_
      filter_upwards [hev] with ε hε
      have := hs ε hε.1 hε.2 y hy
      linarith
    simp only [mul_zero, add_zero] at this
    linarith
  have hopt₂ := hlim (-1) q₂ fun ε h1 h2 y hy => by
    have := (hopt ε h1 h2).1 y hy
    rwa [show q₁ + -1 * ε = q₁ - ε by ring]
  have hopt₂' := hlim 1 q₂' fun ε h1 h2 y hy => by
    have := (hopt ε h1 h2).2 y hy
    rwa [show q₁ + 1 * ε = q₁ + ε by ring]
  -- first-order conditions at `q₂` and `q₂'`
  have hfoc : ∀ z, 0 < z → (∀ y, 0 ≤ y → y * P (q₁ + y) ≤ z * P (q₁ + z)) →
      P (q₁ + z) + z * P' (q₁ + z) = 0 := by
    intro z hz hmax
    have hd : HasDerivAt (fun y => y * P (q₁ + y)) (P (q₁ + z) + z * P' (q₁ + z)) z := by
      have h1 : HasDerivAt (fun y => q₁ + y) 1 z := (hasDerivAt_id' z).const_add q₁
      exact ((hasDerivAt_id' z).mul ((hP (q₁ + z)).comp z h1)).congr_deriv
        (by simp only [Function.comp_apply]; ring)
    have hloc : IsLocalMax (fun y => y * P (q₁ + y)) z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy => hmax y (le_of_lt hy)
    exact hloc.hasDerivAt_eq_zero hd
  have f₂ := hfoc q₂ (by linarith) hopt₂
  have f₂' := hfoc q₂' h0 hopt₂'
  -- adding the two inequalities and the first-order expansion in `ε`
  have hT := (ce_symm_quot (hP (q₁ + q₂))).const_mul q₂
  have hT' := (ce_symm_quot (hP (q₁ + q₂'))).const_mul q₂'
  have hle : q₂' * (-2 * P' (q₁ + q₂')) ≤ q₂ * (-2 * P' (q₁ + q₂)) := by
    refine le_of_tendsto_of_tendsto hT' hT ?_
    filter_upwards [hev] with ε hε
    have a1 := (hopt ε hε.1 hε.2).1 q₂' h0.le
    have a2 := (hopt ε hε.1 hε.2).2 q₂ (by linarith)
    rw [show q₁ - ε + q₂' = q₁ + q₂' - ε by ring, show q₁ - ε + q₂ = q₁ + q₂ - ε by ring] at a1
    rw [show q₁ + ε + q₂ = q₁ + q₂ + ε by ring, show q₁ + ε + q₂' = q₁ + q₂' + ε by ring] at a2
    have key : q₂' * (P (q₁ + q₂' - ε) - P (q₁ + q₂' + ε)) ≤
        q₂ * (P (q₁ + q₂ - ε) - P (q₁ + q₂ + ε)) := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hε.1).2 key
  have hPlt : P (q₁ + q₂) < P (q₁ + q₂') :=
    hanti (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)
  linarith

/-- **Footnote 23, the gap** (Tirole, p. 225): the two added inequalities alone give no
contradiction when `P'' ≥ 0`. For the linear demand `P(Q) = 1 − Q` (`P'' = 0`), every
`q₂' < q₂` and every `ε`, the sum `q₂[P(q₁ − ε + q₂) − P(q₁ + ε + q₂)] ≥
q₂'[P(q₁ − ε + q₂') − P(q₁ + ε + q₂')]` holds (it reads `2εq₂ ≥ 2εq₂'`), and so does its
first-order form `−q₂P' ≥ −q₂'P'`; the contradiction in `footnote_5_23` comes from the
first-order conditions. -/
theorem footnote_5_23_gap {q₁ q₂ q₂' ε : ℝ} (hlt : q₂' < q₂) (hε : 0 ≤ ε) :
    q₂' * ((1 - (q₁ - ε + q₂')) - (1 - (q₁ + ε + q₂'))) ≤
      q₂ * ((1 - (q₁ - ε + q₂)) - (1 - (q₁ + ε + q₂))) ∧
    -q₂' * (-1 : ℝ) ≤ -q₂ * (-1) := by
  constructor
  · nlinarith
  · linarith

/-- **Footnote 23, instance**: zero costs, `P(Q) = 1 − Q` is differentiable and strictly
decreasing (the hypotheses of `footnote_5_23` other than the optimality family, which the theorem
shows to be contradictory), and with zero cost the reaction function `R(q) = max{0, (1 − q)/2}`
satisfies `claim_5_7_f` (no downward jump). -/
theorem footnote_5_23_instance :
    (∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q) ∧
      StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (fun _ : ℝ => (0 : ℝ))
      ∧ ∀ q : ℝ, 0 ≤ q → IsCourBR (fun Q => 1 - Q) (fun _ => 0) q (max 0 ((1 - q - 0) / 2)) := by
  refine ⟨fun Q => by simpa using (hasDerivAt_id' Q).const_sub 1,
    fun x _ y _ h => show 1 - y < 1 - x by linarith, convexOn_const 0 (convex_Ici 0),
    fun q hq => ?_⟩
  have h := (claim_5_4_i 0 hq).1
  simpa using h


/-! ### Uniqueness (pp. 225-226) -/

/-- **Figure 5.9** (Tirole, §5.7.1.2, p. 226): "even if it exists, a pure-strategy Cournot
equilibrium need not be unique". With MWG's concave, strictly decreasing kinked demand
`P(Q) = 1 + min(2 − Q/2, 9 − 4Q)` (`cbrDemandE`) and costs `C(q) = q`, every `(t, 2 − t)` with
`t ∈ [1/2, 3/2]` is a Cournot equilibrium (from MWG's Exercise 12.C.8(e)). -/
theorem figure_5_9 :
    (∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      IsCourEqm cbrDemandE (fun y => y) (fun y => y) t (2 - t)) ∧
    IsCourEqm cbrDemandE (fun y => y) (fun y => y) 1 1 ∧
    IsCourEqm cbrDemandE (fun y => y) (fun y => y) (1 / 2) (3 / 2) := by
  have h : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      IsCourEqm cbrDemandE (fun y => y) (fun y => y) t (2 - t) := by
    intro t ht
    exact ⟨(ce_courBR_iff_isBROn _ _ _ _).2 (cbrDemandE_br (by linarith [ht.1])
        (by linarith [ht.2]) (by ring)),
      (ce_courBR_iff_isBROn _ _ _ _).2 (cbrDemandE_br (by linarith [ht.2])
        (by linarith [ht.1]) (by ring))⟩
  refine ⟨h, ?_, ?_⟩
  · have := h 1 ⟨by norm_num, by norm_num⟩
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at this
  · have := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rwa [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at this

/-- **Claim** (Tirole, §5.7.1.2, p. 226): differentiating `Πⁱᵢ(Rᵢ(qⱼ), qⱼ) = 0` gives the slope
of the reaction curve, `|Rᵢ'(qⱼ)| = |Πⁱᵢⱼ/Πⁱᵢᵢ|` (from `introII_eq_5`). -/
theorem claim_5_7_h {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' b : ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : HasDerivAt R R' b) (hne : D₁₁ (R b) b ≠ 0) :
    |R'| = |D₁₂ (R b) b / D₁₁ (R b) b| := by
  rw [introII_eq_5 hR4 hD hR hne, div_neg, abs_neg]

/-- Under `h' > 0` at every zero of a continuous `h`, `h` has no two distinct zeros. -/
theorem ce_two_zeros_false {h h' : ℝ → ℝ} (hc : Continuous h)
    (hd : ∀ z, h z = 0 → HasDerivAt h (h' z) z) (hpos : ∀ z, h z = 0 → 0 < h' z)
    {z₁ z₂ : ℝ} (h₁ : h z₁ = 0) (h₂ : h z₂ = 0) (hlt : z₁ < z₂) : False := by
  have hneg : HasDerivAt (fun x => -h x) (-h' z₂) z₂ := (hd z₂ h₂).neg
  obtain ⟨y, hy1, hy2, hyv⟩ :=
    cour_exists_left hneg (by linarith [hpos z₂ h₂]) (sub_pos.2 hlt)
  have hy : h y < 0 := by
    have : -h z₂ < -h y := hyv
    linarith
  set S : Set ℝ := Set.Icc z₁ y ∩ {x | h x = 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_eq hc continuous_const)
  have hSne : S.Nonempty := ⟨z₁, ⟨le_rfl, by linarith⟩, h₁⟩
  have hSb : BddAbove S := ⟨y, fun x hx => hx.1.2⟩
  have hs := hSc.csSup_mem hSne hSb
  have hs0 : h (sSup S) = 0 := hs.2
  have hsy : sSup S < y := lt_of_le_of_ne hs.1.2 fun e => by rw [e] at hs0; linarith
  obtain ⟨x, hx1, hx2, hxv⟩ :=
    cour_exists_right (hd _ hs0) (hpos _ hs0) (sub_pos.2 hsy)
  have hx0 : 0 < h x := by linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' (by linarith : x ≤ y) hc.continuousOn
    (⟨hy.le, hx0.le⟩ : (0 : ℝ) ∈ Set.Icc (h y) (h x))
  have hwS : w ∈ S := ⟨⟨by linarith [hs.1.1, hw.1], hw.2⟩, hw0⟩
  have := le_csSup hSb hwS
  linarith [hw.1]

/-- **Claim** (Tirole, §5.7.1.2, p. 226): "a sufficient condition for reaction curves to
intersect only once is that whenever they intersect, `R₁` is steeper than `R₂`". In the
`(q₁, q₂)` plane the curve `q₁ = R₁(q₂)` has slope `1/R₁'` and `q₂ = R₂(q₁)` slope `R₂'`; for
downward-sloping curves "`R₁` steeper" is `R₁'(q₂)R₂'(q₁) < 1`. If this holds at every
intersection, there is at most one. -/
theorem claim_5_7_i {R₁ R₂ R₁' R₂' : ℝ → ℝ} (hR₁ : ∀ x, HasDerivAt R₁ (R₁' x) x)
    (hR₂ : ∀ x, HasDerivAt R₂ (R₂' x) x)
    (hsteep : ∀ q₁ q₂, q₁ = R₁ q₂ → q₂ = R₂ q₁ → R₁' q₂ * R₂' q₁ < 1)
    {q₁ q₂ q₁' q₂' : ℝ} (e₁ : q₁ = R₁ q₂) (e₂ : q₂ = R₂ q₁) (e₁' : q₁' = R₁ q₂')
    (e₂' : q₂' = R₂ q₁') : q₁ = q₁' ∧ q₂ = q₂' := by
  have hd : ∀ x, HasDerivAt (fun x => x - R₁ (R₂ x)) (1 - R₁' (R₂ x) * R₂' x) x := fun x =>
    (hasDerivAt_id' x).sub ((hR₁ (R₂ x)).comp x (hR₂ x))
  have hc : Continuous fun x => x - R₁ (R₂ x) :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hpos : ∀ z, z - R₁ (R₂ z) = 0 → 0 < 1 - R₁' (R₂ z) * R₂' z := fun z hz => by
    have := hsteep z (R₂ z) (by linarith) rfl
    linarith
  have z₁ : q₁ - R₁ (R₂ q₁) = 0 := by rw [← e₂]; linarith
  have z₂ : q₁' - R₁ (R₂ q₁') = 0 := by rw [← e₂']; linarith
  have heq : q₁ = q₁' := by
    rcases lt_trichotomy q₁ q₁' with h | h | h
    · exact (ce_two_zeros_false hc (fun z _ => hd z) hpos z₁ z₂ h).elim
    · exact h
    · exact (ce_two_zeros_false hc (fun z _ => hd z) hpos z₂ z₁ h).elim
  exact ⟨heq, by rw [e₂, e₂', heq]⟩

/-- **Claim** (Tirole, §5.7.1.2, p. 226): `|Πⁱᵢᵢ| > |Πⁱᵢⱼ|` gives `|Rᵢ'| < 1` (via the slope
formula `claim_5_7_h`). -/
theorem claim_5_7_j {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' b : ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : HasDerivAt R R' b) (hne : D₁₁ (R b) b ≠ 0)
    (hdom : |D₁₂ (R b) b| < |D₁₁ (R b) b|) : |R'| < 1 := by
  rw [claim_5_7_h hR4 hD hR hne, abs_div]
  exact (div_lt_one (abs_pos.2 hne)).2 hdom

/-- **Claim** (Tirole, §5.7.1.2, p. 226): "a sufficient condition for this to hold is that the
derivatives of the reaction functions be less than 1 in absolute value": with `|R₁'| < 1` and
`|R₂'| < 1` everywhere, `R₁'R₂' < 1`, so the reaction curves intersect at most once
(`claim_5_7_i`). -/
theorem claim_5_7_k {R₁ R₂ R₁' R₂' : ℝ → ℝ} (hR₁ : ∀ x, HasDerivAt R₁ (R₁' x) x)
    (hR₂ : ∀ x, HasDerivAt R₂ (R₂' x) x) (h₁ : ∀ x, |R₁' x| < 1) (h₂ : ∀ x, |R₂' x| < 1)
    {q₁ q₂ q₁' q₂' : ℝ} (e₁ : q₁ = R₁ q₂) (e₂ : q₂ = R₂ q₁) (e₁' : q₁' = R₁ q₂')
    (e₂' : q₂' = R₂ q₁') : q₁ = q₁' ∧ q₂ = q₂' := by
  refine claim_5_7_i hR₁ hR₂ (fun a b _ _ => ?_) e₁ e₂ e₁' e₂'
  have := le_abs_self (R₁' b * R₂' a)
  rw [abs_mul] at this
  nlinarith [h₁ b, h₂ a, abs_nonneg (R₁' b), abs_nonneg (R₂' a)]

/-- **Claim** (Tirole, §5.7.1.2, p. 226): "this condition is satisfied for linear demand and
constant returns to scale, for which the slope of the reaction functions is `1/2`". For
`P(Q) = 1 − Q`, `C(q) = cq`: `Πⁱᵢᵢ = −2`, `Πⁱᵢⱼ = −1` (from `cour_hasFDerivAt_marg`), the
interior reaction function `R(b) = (1 − b − c)/2` solves `Πⁱᵢ(R(b), b) = 0`, the slope formula
gives `|R'| = |−1/−2| = 1/2 < 1`, and the two interior reaction curves meet at most once. -/
theorem claim_5_7_l (c c₂ : ℝ) :
    (∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0) ∧
    (∀ q b, HasFDerivAt (fun z : ℝ × ℝ =>
        courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) z.1 z.2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, b)) ∧
    |(-1 / 2 : ℝ)| = |(-1 : ℝ) / -2| ∧ |(-1 : ℝ)| < |(-2 : ℝ)| ∧
    |(-1 / 2 : ℝ)| = 1 / 2 ∧ |(-1 / 2 : ℝ)| < 1 ∧
    ∀ q₁ q₂ q₁' q₂' : ℝ, q₁ = (1 - q₂ - c) / 2 → q₂ = (1 - q₁ - c₂) / 2 →
      q₁' = (1 - q₂' - c) / 2 → q₂' = (1 - q₁' - c₂) / 2 → q₁ = q₁' ∧ q₂ = q₂' := by
  have hR4 : ∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0 :=
    fun b => by simp only [courMarg]; ring
  have hD : ∀ q b, HasFDerivAt (fun z : ℝ × ℝ =>
      courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) z.1 z.2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, b) := by
    intro q b
    have h := cour_hasFDerivAt_marg (P := fun Q => 1 - Q) (P' := fun _ => -1)
      (P'' := fun _ => 0) (C' := fun _ => c) (C'' := fun _ => 0)
      (fun Q => by simpa using (hasDerivAt_id' Q).const_sub 1)
      (fun Q => hasDerivAt_const Q (-1)) (fun y => hasDerivAt_const y c) q b
    beta_reduce at h
    rw [show (2 * (-1 : ℝ) + q * 0 - 0) = -2 by ring, show (-1 + q * 0 : ℝ) = -1 by ring] at h
    exact h
  have hRd : ∀ c' b : ℝ, HasDerivAt (fun b : ℝ => (1 - b - c') / 2) (-1 / 2) b := fun c' b =>
    ((((hasDerivAt_id' b).const_sub 1).sub_const c').div_const 2).congr_deriv (by ring)
  refine ⟨hR4, hD, ?_, by norm_num, by norm_num [abs_of_neg], ?_,
    fun q₁ q₂ q₁' q₂' e₁ e₂ e₁' e₂' => ?_⟩
  · exact claim_5_7_h (D₁₁ := fun _ _ => -2) (D₁₂ := fun _ _ => -1)
      (R := fun b => (1 - b - c) / 2) hR4 (hD _ 0) (hRd c 0) (by norm_num)
  · exact claim_5_7_j (D₁₁ := fun _ _ => -2) (D₁₂ := fun _ _ => -1)
      (R := fun b => (1 - b - c) / 2) hR4 (hD _ 0) (hRd c 0) (by norm_num) (by norm_num)
  · exact claim_5_7_k (R₁' := fun _ => -1 / 2) (R₂' := fun _ => -1 / 2) (hRd c) (hRd c₂)
      (fun _ => by norm_num [abs_of_neg]) (fun _ => by norm_num [abs_of_neg]) e₁ e₂ e₁' e₂'

/-! ### Footnote 24: `n` firms (p. 226) -/

/-- **Footnote 24** (Tirole, §5.7.1.2, p. 226), corrected form. `n` firms with marginal-profit
functions `Fᵢ(q) = Πⁱᵢ(q)` whose partial derivatives `Gᵢⱼ = Πⁱᵢⱼ` (directional derivatives along
lines) satisfy row diagonal dominance `Σ_{j≠i} |Πⁱᵢⱼ| < |Πⁱᵢᵢ|` everywhere: the system
`Πⁱᵢ(q) = 0` (all `i`) has at most one solution, so there is at most one interior equilibrium.
Proof: for two solutions, the mean value theorem along the segment in the row of the largest
`|qᵢ − qᵢ'|`. -/
theorem footnote_5_24 {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → (ι → ℝ) → ℝ}
    {G : ι → ι → (ι → ℝ) → ℝ}
    (hF : ∀ i x d t, HasDerivAt (fun s : ℝ => F i (x + s • d)) (∑ j, G i j (x + t • d) * d j) t)
    (hdom : ∀ i x, ∑ j ∈ Finset.univ.erase i, |G i j x| < |G i i x|)
    {q q' : ι → ℝ} (hq : ∀ i, F i q = 0) (hq' : ∀ i, F i q' = 0) : q = q' := by
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, q j ≠ q' j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  set d : ι → ℝ := q - q' with hd
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |d j|) ⟨j₀, Finset.mem_univ _⟩
  have hdj : 0 < |d j₀| := abs_pos.2 (by simp only [hd, Pi.sub_apply]; exact sub_ne_zero.2 hj₀)
  have hdi : 0 < |d i| := lt_of_lt_of_le hdj (hi j₀ (Finset.mem_univ _))
  have hg1 : F i (q' + (1 : ℝ) • d) = 0 := by
    rw [show q' + (1 : ℝ) • d = q by funext j; simp [hd]]
    exact hq i
  have hg0 : F i (q' + (0 : ℝ) • d) = 0 := by rw [zero_smul, add_zero]; exact hq' i
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => F i (q' + s • d))
    (fun t => ∑ j, G i j (q' + t • d) * d j) zero_lt_one
    (fun s _ => (hF i q' d s).continuousAt.continuousWithinAt) fun s _ => hF i q' d s
  rw [hg1, hg0, sub_zero, zero_div] at ht
  set ξ := q' + t • d
  have hsum : G i i ξ * d i + ∑ j ∈ Finset.univ.erase i, G i j ξ * d j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => G i j ξ * d j) (Finset.mem_univ i)]
    exact ht
  have h1 : |G i i ξ| * |d i| = |∑ j ∈ Finset.univ.erase i, G i j ξ * d j| := by
    rw [← abs_mul, show G i i ξ * d i = -∑ j ∈ Finset.univ.erase i, G i j ξ * d j by linarith,
      abs_neg]
  have h2 : |∑ j ∈ Finset.univ.erase i, G i j ξ * d j| ≤
      ∑ j ∈ Finset.univ.erase i, |G i j ξ| * |d j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  have h3 : ∑ j ∈ Finset.univ.erase i, |G i j ξ| * |d j| ≤
      (∑ j ∈ Finset.univ.erase i, |G i j ξ|) * |d i| := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (abs_nonneg _)
  have h4 := mul_lt_mul_of_pos_right (hdom i ξ) hdi
  linarith

/-- **Footnote 24, perfect substitutes** (Tirole, p. 226): in the exact Cournot form every cross
partial `Πⁱᵢⱼ = P'(Q) + qᵢP''(Q)` (`eq_5_8`) is the same for all `j ≠ i`, so the printed
condition `|Σ_{j≠i} Πⁱᵢⱼ| < |Πⁱᵢᵢ|` and the row-dominance condition of `footnote_5_24` coincide:
`|Σ_{j ∈ s} a| = Σ_{j ∈ s} |a|`. -/
theorem footnote_5_24_cournot {ι : Type*} (s : Finset ι) (a : ℝ) :
    |∑ _j ∈ s, a| = ∑ _j ∈ s, |a| := by
  simp [Finset.sum_const]

/-- The cross-partial matrix `(Πⁱᵢⱼ)` of the three-good counterexample to the printed
footnote 24. -/
def ceG3 : Fin 3 → Fin 3 → ℝ := ![![-1, -1, 1], ![-1, -1, 1], ![0, 0, -1]]

/-- Marginal profit `Πⁱᵢ(x) = 1 + Σⱼ Gᵢⱼxⱼ` in the counterexample. -/
def ceF3 (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := 1 + ∑ j, ceG3 i j * x j

/-- Profit `xᵢpᵢ(x)` with zero costs and the linear inverse demands of differentiated goods
`pᵢ(x) = Πⁱᵢ(x) + xᵢ/2`: `p₀ = 1 − x₀/2 − x₁ + x₂`, `p₁ = 1 − x₀ − x₁/2 + x₂`, `p₂ = 1 − x₂/2`. -/
noncomputable def ceProf3 (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := x i * (ceF3 i x + x i / 2)

/-- A pure-strategy Nash equilibrium of the three-firm quantity game `ceProf3`. -/
def IsCeNE3 (x : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i y, 0 ≤ y → ceProf3 i (Function.update x i y) ≤ ceProf3 i x

/-- **Footnote 24, the printed condition is not sufficient** (Tirole, p. 226). Without perfect
substitutes `|Σ_{j≠i} Πⁱᵢⱼ| < |Πⁱᵢᵢ|` does not give uniqueness. Three differentiated goods,
zero costs, inverse demands `p₀ = 1 − x₀/2 − x₁ + x₂`, `p₁ = 1 − x₀ − x₁/2 + x₂`,
`p₂ = 1 − x₂/2`: firm `i`'s profit along its own output is `−y²/2 + (Πⁱᵢ(x) + xᵢ)y` (so
`Πⁱᵢᵢ = −1`), the marginal profits `Πⁱᵢ = ceF3 i` have partials `Πⁱᵢⱼ = ceG3 i j`, and
`|Σ_{j≠i} Πⁱᵢⱼ| = 0 < 1 = |Πⁱᵢᵢ|` everywhere. Yet `(1, 1, 1)` and `(3/2, 1/2, 1)` are both Nash
equilibria with prices `≥ 0 = Cᵢ'`. Row dominance (`footnote_5_24`) fails: `Σ_{j≠0} |Π⁰₀ⱼ| = 2`. -/
theorem footnote_5_24_printed_false :
    (∀ i, |∑ j ∈ Finset.univ.erase i, ceG3 i j| < |ceG3 i i|) ∧
    (∀ i x d t, HasDerivAt (fun s : ℝ => ceF3 i (x + s • d)) (∑ j, ceG3 i j * d j) t) ∧
    (∀ i x t, HasDerivAt (fun y => ceProf3 i (Function.update x i y)) (ceF3 i x + x i - t) t) ∧
    (∀ i, ceF3 i ![1, 1, 1] = 0) ∧ (∀ i, ceF3 i ![3 / 2, 1 / 2, 1] = 0) ∧
    IsCeNE3 ![1, 1, 1] ∧ IsCeNE3 ![3 / 2, 1 / 2, 1] ∧
    (∀ i, 0 ≤ ceF3 i ![1, 1, 1] + ![1, 1, 1] i / 2) ∧
    (∀ i, 0 ≤ ceF3 i ![3 / 2, 1 / 2, 1] + ![3 / 2, 1 / 2, 1] i / 2) ∧
    (![1, 1, 1] : Fin 3 → ℝ) ≠ ![3 / 2, 1 / 2, 1] ∧
    ¬ ∑ j ∈ Finset.univ.erase 0, |ceG3 0 j| < |ceG3 0 0| := by
  have hprof : ∀ i x, (fun y => ceProf3 i (Function.update x i y)) =
      fun y => -1 / 2 * y ^ 2 + (ceF3 i x + x i) * y := by
    intro i x
    funext y
    fin_cases i <;>
      simp [ceProf3, ceF3, ceG3, Fin.sum_univ_three, Function.update_apply] <;> ring
  refine ⟨fun i => ?_, fun i x d t => ?_, fun i x t => ?_, fun i => ?_, fun i => ?_, ?_, ?_,
    fun i => ?_, fun i => ?_, fun h => ?_, ?_⟩
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> norm_num [ceG3]
  · have e : (fun s : ℝ => ceF3 i (x + s • d)) =
        fun s => ceF3 i x + s * ∑ j, ceG3 i j * d j := by
      funext s
      have hm : ∀ j, ceG3 i j * (s * d j) = s * (ceG3 i j * d j) := fun j => by ring
      simp only [ceF3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, hm]
      ring
    rw [e]
    exact ((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (by ring)
  · rw [hprof]
    have := ((hasDerivAt_pow 2 t).const_mul (-1 / 2)).add
      ((hasDerivAt_id' t).const_mul (ceF3 i x + x i))
    exact this.congr_deriv (by push_cast; ring)
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · refine ⟨fun i => by fin_cases i <;> norm_num, fun i y hy => ?_⟩
    have := congrFun (hprof i ![1, 1, 1]) y
    rw [this, show ceProf3 i ![1, 1, 1] =
      -1 / 2 * (![1, 1, 1] i) ^ 2 + (ceF3 i ![1, 1, 1] + ![1, 1, 1] i) * ![1, 1, 1] i by
        have := congrFun (hprof i ![1, 1, 1]) (![1, 1, 1] i)
        simp only [Function.update_eq_self] at this
        exact this]
    fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three] <;> nlinarith [sq_nonneg (y - 1)]
  · refine ⟨fun i => by fin_cases i <;> norm_num, fun i y hy => ?_⟩
    have := congrFun (hprof i ![3 / 2, 1 / 2, 1]) y
    rw [this, show ceProf3 i ![3 / 2, 1 / 2, 1] =
      -1 / 2 * (![3 / 2, 1 / 2, 1] i) ^ 2 +
        (ceF3 i ![3 / 2, 1 / 2, 1] + ![3 / 2, 1 / 2, 1] i) * ![3 / 2, 1 / 2, 1] i by
        have := congrFun (hprof i ![3 / 2, 1 / 2, 1]) (![3 / 2, 1 / 2, 1] i)
        simp only [Function.update_eq_self] at this
        exact this]
    fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three] <;>
      nlinarith [sq_nonneg (y - 3 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (y - 1)]
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · have := congrFun h 0
    norm_num at this
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three]
    norm_num [ceG3]

/-- The matrix `(Πⁱᵢⱼ)` of the linear duopoly `P(Q) = 1 − Q` with zero costs, whose marginal
profits are `Πⁱᵢ = 1 − 2qᵢ − qⱼ`. -/
def ceG2 : Fin 2 → Fin 2 → ℝ := ![![-2, -1], ![-1, -2]]

/-- Marginal profit `1 + Σⱼ Gᵢⱼqⱼ` of the linear duopoly. -/
def ceF2 (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := 1 + ∑ j, ceG2 i j * x j

/-- **Footnote 24, instance** (Tirole, p. 226): the hypotheses of `footnote_5_24` hold for the
linear duopoly and its first-order conditions have exactly one solution `(1/3, 1/3)`. -/
theorem footnote_5_24_instance :
    (∀ i x d t, HasDerivAt (fun s : ℝ => ceF2 i (x + s • d)) (∑ j, ceG2 i j * d j) t) ∧
    (∀ i, ∑ j ∈ Finset.univ.erase i, |ceG2 i j| < |ceG2 i i|) ∧
    (∀ i, ceF2 i ![1 / 3, 1 / 3] = 0) ∧
    ∀ q : Fin 2 → ℝ, (∀ i, ceF2 i q = 0) → q = ![1 / 3, 1 / 3] := by
  have hF : ∀ i x d t, HasDerivAt (fun s : ℝ => ceF2 i (x + s • d)) (∑ j, ceG2 i j * d j) t := by
    intro i x d t
    have e : (fun s : ℝ => ceF2 i (x + s • d)) =
        fun s => ceF2 i x + s * ∑ j, ceG2 i j * d j := by
      funext s
      have hm : ∀ j, ceG2 i j * (s * d j) = s * (ceG2 i j * d j) := fun j => by ring
      simp only [ceF2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, hm]
      ring
    rw [e]
    exact ((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (by ring)
  have hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |ceG2 i j| < |ceG2 i i| := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
    fin_cases i <;> norm_num [ceG2]
  have hsol : ∀ i, ceF2 i ![1 / 3, 1 / 3] = 0 := by
    intro i
    fin_cases i <;> norm_num [ceF2, ceG2, Fin.sum_univ_two]
  exact ⟨hF, hdom, hsol, fun q hq =>
    footnote_5_24 (G := fun i j _ => ceG2 i j) hF (fun i _ => hdom i) hq hsol⟩

/-- **Footnote 20, instance**: `g(y) = y(1 − y)` (the linear Cournot profit with `qⱼ = c = 0`),
`g' = 1 − 2y`, `g'' = −2 < 0`; `g` is strictly concave on `[0, ∞)`. -/
theorem footnote_5_20_instance :
    (∀ y : ℝ, HasDerivAt (fun y => y * (1 - y)) (1 - 2 * y) y) ∧
    (∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) y) ∧
    StrictConcaveOn ℝ (Set.Ici 0) (fun y : ℝ => y * (1 - y)) := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun y => y * (1 - y)) (1 - 2 * y) y := fun y =>
    ((hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub 1)).congr_deriv (by ring)
  have h2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) y := fun y =>
    (((hasDerivAt_id' y).const_mul 2).const_sub 1).congr_deriv (by ring)
  exact ⟨h1, h2, (footnote_5_20 (g'' := fun _ => -2) h1 h2 fun _ _ => by norm_num).1⟩

/-- **Claim 5.7.b, instance**: `P(Q) = 1 − Q`, `C(q) = cq` with `c < 1`: the monopoly output
`max{0, (1 − c)/2}` is positive. -/
theorem claim_5_7_b_instance {c : ℝ} (hc : c < 1) : 0 < max 0 ((1 - 0 - c) / 2) :=
  claim_5_7_b (P' := fun _ => -1) (C' := fun _ => c)
    (fun Q => by simpa using (hasDerivAt_id' Q).const_sub 1)
    (fun y => by simpa using (hasDerivAt_id' y).const_mul c) (show c < 1 - 0 by linarith)
    (claim_5_4_i c le_rfl).1

end TIO.ShortRunPriceCompetition
