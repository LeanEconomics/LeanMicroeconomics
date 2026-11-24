/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOPriceDiscrimination.PerfectDiscrimination
import Mathlib.Analysis.Convex.Deriv

/-!
# Multimarket (third-degree) price discrimination

Tirole, §3.2.1-§3.2.2, pp. 137-140.

A monopolist sells one good in markets `i` with demands `Dᵢ`, at prices `pᵢ`; his profit is
`∑ pᵢDᵢ(pᵢ) − C(∑ Dᵢ(pᵢ))` (`multimarketProfit`). The net consumer surplus in market `i` is
`Sᵢ(p) = ∫_p^{Mᵢ} Dᵢ` (`consSurplus`, `Mᵢ` a choke price; only differences of `Sᵢ` matter).

* `claim_3_2_1_a`, `claim_3_2_1_b`: the inverse elasticity rule in each market (from the
  imported single-market rule `TIO.Monopoly.eq_1_1`); higher price where demand is less elastic.
* `claim_3_2_2_a`, `claim_3_2_2_b`: the monopolist gains from discrimination; consumers in the
  least elastic market lose and those in the most elastic market gain.
* `claim_3_2_2_c`, `claim_3_2_2_d`, `figure_3_2`: `S' = −D`, `S` convex, `S` above its tangents.
* `eq_3_1`, `eq_3_2`, `claim_3_2_2_e`: the welfare bounds; no output increase, no welfare gain.
* `footnote_3_6_foc`, `footnote_3_6`: the uniform price-cost margin and the in-footnote exercise
  (margin a weighted average of inverse elasticities, between their min and max).
* `claim_3_2_2_1_a` to `claim_3_2_2_1_d`, `footnote_3_8`: linear demands; Robinson (output
  unchanged); Schmalensee (welfare lower, exactly by `½∑bᵢ(pᵢ − p̄)²`).
* `claim_3_2_2_2_a`, `claim_3_2_2_2_b`: uniform pricing "robs Peter to pay Paul"; the caveat
  (a market closed under uniform pricing: discrimination is a Pareto improvement).
* `footnote_3_9`: with full rent dissipation, perfect discrimination is detrimental.

Departures (docs/corrections.md): "consumers in low-elasticity markets lose" is proved for
the markets of extreme elasticity when the uniform margin is the weighted average of footnote 6;
"discrimination reduces welfare if it does not increase output" needs `p̄ ≥ c` and is weak;
the caveat's welfare gain is weak (strict when the second market's margin is positive).
-/

namespace TIO.PriceDiscrimination

open MeasureTheory

/-! ### The model and the inverse elasticity rule (§3.2.1) -/

/-- The multimarket monopolist's profit (Tirole, p. 137): `∑ᵢ pᵢDᵢ(pᵢ) − C(∑ᵢ Dᵢ(pᵢ))`. -/
noncomputable def multimarketProfit {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (C : ℝ → ℝ)
    (p : ι → ℝ) : ℝ := ∑ i, p i * D i (p i) - C (∑ i, D i (p i))

/-- `p` maximises the multimarket profit over positive price vectors. -/
def IsDiscriminatoryOptimum {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (C : ℝ → ℝ)
    (p : ι → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ q : ι → ℝ, (∀ i, 0 < q i) → multimarketProfit D C q ≤ multimarketProfit D C p

/-- A concrete discriminatory optimum: one market, `D(p) = 2 − p`, `C = 0`, `p = 1`. -/
theorem isDiscriminatoryOptimum_example :
    IsDiscriminatoryOptimum (fun (_ : Fin 1) p => 2 - p) (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun q _ => ?_⟩
  simp only [multimarketProfit, Finset.univ_unique, Finset.sum_singleton, sub_zero]
  nlinarith [sq_nonneg (q default - 1)]

/-- Holding the other prices fixed, the multimarket profit as a function of `pᵢ` is a
single-market profit `p Dᵢ(p) − C̃(Dᵢ(p))` with `C̃(x) = C(x + ∑_{j≠i} Dⱼ) − ∑_{j≠i} pⱼDⱼ`. -/
theorem multimarketProfit_update {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → ℝ → ℝ)
    (C : ℝ → ℝ) (p : ι → ℝ) (i : ι) (y : ℝ) :
    multimarketProfit D C (Function.update p i y) =
      Monopoly.priceProfit (D i) (fun x => C (x + ∑ j ∈ Finset.univ.erase i, D j (p j)) -
        ∑ j ∈ Finset.univ.erase i, p j * D j (p j)) y := by
  unfold multimarketProfit Monopoly.priceProfit
  have hs : ∀ g : ι → ℝ → ℝ, ∑ j, g j (Function.update p i y j) =
      g i y + ∑ j ∈ Finset.univ.erase i, g j (p j) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs (fun j x => x * D j x), hs (fun j x => D j x)]
  ring

/-- **Claim** (Tirole, §3.2.1, p. 137), the inverse elasticity rule in each market. At a
discriminatory optimum, with `Dᵢ'(pᵢ) < 0`, `Dᵢ(pᵢ) > 0` and marginal cost `C'` at the total
output `q = ∑ Dⱼ(pⱼ)`: `(pᵢ − C'(q))/pᵢ = 1/εᵢ` with `εᵢ = −Dᵢ'(pᵢ)pᵢ/Dᵢ(pᵢ)`. This is the
single-market rule (1.1) (`TIO.Monopoly.eq_1_1`, imported) applied market by market. -/
theorem claim_3_2_1_a {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {C : ℝ → ℝ} {p : ι → ℝ}
    {D' : ι → ℝ} {C' : ℝ} (hopt : IsDiscriminatoryOptimum D C p)
    (hD : ∀ i, HasDerivAt (D i) (D' i) (p i)) (hC : HasDerivAt C C' (∑ j, D j (p j)))
    (hD' : ∀ i, D' i < 0) (hpos : ∀ i, 0 < D i (p i)) (i : ι) :
    (p i - C') / p i = 1 / Monopoly.elasticity (D' i) (D i (p i)) (p i) := by
  classical
  set rest := ∑ j ∈ Finset.univ.erase i, D j (p j)
  have hsum : ∑ j, D j (p j) = D i (p i) + rest := (Finset.add_sum_erase _ _
    (Finset.mem_univ i)).symm
  have hm : Monopoly.IsMonopolyPrice (D i) (fun x => C (x + rest) -
      ∑ j ∈ Finset.univ.erase i, p j * D j (p j)) (p i) := by
    refine ⟨hopt.1 i, fun y hy => ?_⟩
    rw [← multimarketProfit_update, ← multimarketProfit_update, Function.update_eq_self]
    refine hopt.2 _ (fun j => ?_)
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne hj]; exact hopt.1 j
  have hC' : HasDerivAt (fun x => C (x + rest) - ∑ j ∈ Finset.univ.erase i, p j * D j (p j))
      C' (D i (p i)) := by
    rw [hsum] at hC
    exact (hC.comp_add_const _ _).sub_const _
  exact Monopoly.eq_1_1 hm (hD i) hC' (hD' i) (hpos i)

/-- Two prices obeying the inverse elasticity rule with the same marginal cost `k > 0`: the
price is higher in the market with the lower (positive) elasticity. -/
theorem td_price_lt_of_elasticity_lt {pi pj k ei ej : ℝ} (hpi : 0 < pi) (hpj : 0 < pj)
    (hk : 0 < k) (hei : 0 < ei) (hlt : ei < ej) (hri : (pi - k) / pi = 1 / ei)
    (hrj : (pj - k) / pj = 1 / ej) : pj < pi := by
  have h1 : 1 / ej < 1 / ei := one_div_lt_one_div_of_lt hei hlt
  rw [← hri, ← hrj, sub_div, sub_div, div_self hpi.ne', div_self hpj.ne'] at h1
  have h2 : k / pi < k / pj := by linarith
  exact (div_lt_div_iff_of_pos_left hk hpi hpj).1 h2

/-- **Claim** (Tirole, §3.2.1, p. 137). Optimal pricing implies that the monopolist charges more
in markets with lower elasticity of demand: at a discriminatory optimum with positive marginal
cost, `0 < εᵢ < εⱼ` implies `pⱼ < pᵢ`. -/
theorem claim_3_2_1_b {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {C : ℝ → ℝ} {p : ι → ℝ}
    {D' : ι → ℝ} {C' : ℝ} (hopt : IsDiscriminatoryOptimum D C p)
    (hD : ∀ i, HasDerivAt (D i) (D' i) (p i)) (hC : HasDerivAt C C' (∑ j, D j (p j)))
    (hD' : ∀ i, D' i < 0) (hpos : ∀ i, 0 < D i (p i)) (hC'pos : 0 < C') (i j : ι)
    (hei : 0 < Monopoly.elasticity (D' i) (D i (p i)) (p i))
    (hlt : Monopoly.elasticity (D' i) (D i (p i)) (p i) <
      Monopoly.elasticity (D' j) (D j (p j)) (p j)) :
    p j < p i :=
  td_price_lt_of_elasticity_lt (hopt.1 i) (hopt.1 j) hC'pos hei hlt
    (claim_3_2_1_a hopt hD hC hD' hpos i) (claim_3_2_1_a hopt hD hC hD' hpos j)

/-! ### Welfare aspects (§3.2.2) -/

/-- **Claim** (Tirole, §3.2.2, p. 137). The monopolist is better off under price
discrimination, because at worst he can charge the uniform price in each market. -/
theorem claim_3_2_2_a {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {C : ℝ → ℝ} {p : ι → ℝ}
    (hopt : IsDiscriminatoryOptimum D C p) {pbar : ℝ} (hpbar : 0 < pbar) :
    multimarketProfit D C (fun _ => pbar) ≤ multimarketProfit D C p :=
  hopt.2 _ (fun _ => hpbar)

/-- The net consumer surplus at the price `p` for the demand `D` with choke price `M`:
`S(p) = ∫_p^M D` (Tirole, p. 138). -/
noncomputable def consSurplus (D : ℝ → ℝ) (M p : ℝ) : ℝ := ∫ x in p..M, D x

/-- `S(p) − S(q) = ∫_p^q D`. -/
theorem consSurplus_sub {D : ℝ → ℝ} (hI : ∀ a b, IntervalIntegrable D volume a b) (M p q : ℝ) :
    consSurplus D M p - consSurplus D M q = ∫ x in p..q, D x := by
  unfold consSurplus
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI p q) (hI q M)]
  ring

/-- The surplus is nonincreasing in the price where demand is nonnegative. -/
theorem consSurplus_antitone {D : ℝ → ℝ} (hI : ∀ a b, IntervalIntegrable D volume a b)
    {M p q : ℝ} (hpq : p ≤ q) (hD : ∀ x ∈ Set.Icc p q, 0 ≤ D x) :
    consSurplus D M q ≤ consSurplus D M p := by
  have h := consSurplus_sub hI M p q
  have := intervalIntegral.integral_nonneg (μ := volume) hpq hD
  linarith

/-- **Claim** (Tirole, §3.2.2, p. 138). The derivative of the net surplus with respect to the
price is minus the demand: `S'(p) = −D(p)` (for continuous demand). -/
theorem claim_3_2_2_c {D : ℝ → ℝ} (hD : Continuous D) (M p : ℝ) :
    HasDerivAt (consSurplus D M) (-D p) p :=
  intervalIntegral.integral_hasDerivAt_left (hD.intervalIntegrable p M)
    (hD.stronglyMeasurableAtFilter _ _) hD.continuousAt

/-- **Claim** (Tirole, §3.2.2, p. 138). The net surplus function is convex in the price when
demand is (continuous and) downward sloping. -/
theorem claim_3_2_2_d {D : ℝ → ℝ} (hD : Continuous D) (hanti : Antitone D) (M : ℝ) :
    ConvexOn ℝ Set.univ (consSurplus D M) := by
  have hd : ∀ p, HasDerivAt (consSurplus D M) (-D p) p := claim_3_2_2_c hD M
  refine Monotone.convexOn_univ_of_deriv (fun p => (hd p).differentiableAt) ?_
  intro a b hab
  rw [(hd a).deriv, (hd b).deriv]
  exact neg_le_neg (hanti hab)

/-- **Figure 3.2** (Tirole, p. 138). A convex surplus function lies above its tangents:
`S(p) − S(p₀) ≥ S'(p₀)(p − p₀) = −D(p₀)(p − p₀)`, for demand nonincreasing between `p₀`
and `p`. -/
theorem figure_3_2 {D : ℝ → ℝ} (hI : ∀ a b, IntervalIntegrable D volume a b) {M p p0 : ℝ}
    (hanti : AntitoneOn D (Set.uIcc p p0)) :
    -D p0 * (p - p0) ≤ consSurplus D M p - consSurplus D M p0 := by
  rw [consSurplus_sub hI]
  rcases le_total p p0 with h | h
  · have := pd_const_le_integral (k := D p0) h (hI p p0) (fun x hx =>
      hanti (Set.mem_uIcc.2 (Or.inl hx)) (Set.mem_uIcc.2 (Or.inl ⟨h, le_rfl⟩)) hx.2)
    linarith
  · rw [intervalIntegral.integral_symm]
    have := pd_integral_le_const (k := D p0) h (hI p0 p) (fun x hx =>
      hanti (Set.mem_uIcc.2 (Or.inr ⟨le_rfl, h⟩)) (Set.mem_uIcc.2 (Or.inr hx)) hx.1)
    linarith

/-- Total welfare under constant returns `C(q) = cq` at the prices `p`: consumer surplus plus
profit, `∑ᵢ Sᵢ(pᵢ) + ∑ᵢ (pᵢ − c)Dᵢ(pᵢ)` (Tirole, p. 138). -/
noncomputable def welfareCRS {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (M : ι → ℝ) (c : ℝ)
    (p : ι → ℝ) : ℝ := ∑ i, consSurplus (D i) (M i) (p i) + ∑ i, (p i - c) * D i (p i)

/-- Under constant returns the multimarket profit is `∑ᵢ (pᵢ − c)Dᵢ(pᵢ)`. -/
theorem multimarketProfit_crs {ι : Type*} [Fintype ι] (D : ι → ℝ → ℝ) (c : ℝ) (p : ι → ℝ) :
    multimarketProfit D (fun q => c * q) p = ∑ i, (p i - c) * D i (p i) := by
  unfold multimarketProfit
  change ∑ i, p i * D i (p i) - c * ∑ i, D i (p i) = _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- **Equation (3.1)** (Tirole, p. 138). The welfare change from discrimination at prices `pᵢ`
to the uniform price `p̄` is bounded below: `ΔW ≥ ∑ᵢ (pᵢ − c)Δqᵢ`, `Δqᵢ = Dᵢ(pᵢ) − Dᵢ(p̄)`. -/
theorem eq_3_1 {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {M : ι → ℝ} {c pbar : ℝ} {p : ι → ℝ}
    (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hanti : ∀ i, AntitoneOn (D i) (Set.uIcc (p i) pbar)) :
    ∑ i, (p i - c) * (D i (p i) - D i pbar) ≤
      welfareCRS D M c p - welfareCRS D M c (fun _ => pbar) := by
  unfold welfareCRS
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    figure_3_2 (M := M i) (hI i) (hanti i))
  rw [Finset.sum_sub_distrib] at h
  have e1 : ∑ i, (p i - c) * (D i (p i) - D i pbar) = ∑ i, -D i pbar * (p i - pbar) +
      (∑ i, (p i - c) * D i (p i) - ∑ i, (pbar - c) * D i pbar) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

/-- **Equation (3.2)** (Tirole, p. 138). The welfare change is bounded above:
`ΔW ≤ (p̄ − c) ∑ᵢ Δqᵢ`. -/
theorem eq_3_2 {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {M : ι → ℝ} {c pbar : ℝ} {p : ι → ℝ}
    (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hanti : ∀ i, AntitoneOn (D i) (Set.uIcc (p i) pbar)) :
    welfareCRS D M c p - welfareCRS D M c (fun _ => pbar) ≤
      (pbar - c) * ∑ i, (D i (p i) - D i pbar) := by
  unfold welfareCRS
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    figure_3_2 (M := M i) (hI i) (Set.uIcc_comm (p i) pbar ▸ hanti i))
  rw [Finset.sum_sub_distrib] at h
  have e1 : (pbar - c) * ∑ i, (D i (p i) - D i pbar) = ∑ i, -(-D i (p i) * (pbar - p i)) +
      (∑ i, (p i - c) * D i (p i) - ∑ i, (pbar - c) * D i pbar) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_neg_distrib] at e1
  linarith

/-- **Claim** (Tirole, §3.2.2, p. 138). Price discrimination reduces welfare (weakly) if it does
not increase total output, when the uniform price is at least marginal cost. -/
theorem claim_3_2_2_e {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {M : ι → ℝ} {c pbar : ℝ}
    {p : ι → ℝ} (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hanti : ∀ i, AntitoneOn (D i) (Set.uIcc (p i) pbar)) (hc : c ≤ pbar)
    (hout : ∑ i, (D i (p i) - D i pbar) ≤ 0) :
    welfareCRS D M c p ≤ welfareCRS D M c (fun _ => pbar) := by
  have h := eq_3_2 (M := M) (c := c) hI hanti
  have : (pbar - c) * ∑ i, (D i (p i) - D i pbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hout
  linarith

/-! ### Footnote 6: the uniform price-cost margin -/

/-- **Footnote 6** (Tirole, p. 138). Under a uniform price and constant marginal cost `c`, the
monopolist maximises `(p̄ − c) ∑ᵢ Dᵢ(p̄)`; at an optimum `p̄ > 0` with `∑ Dᵢ'(p̄) < 0` and
`Dᵢ(p̄) > 0`, the price-cost margin is
`(p̄ − c)/p̄ = −(∑ Dᵢ)/(p̄ ∑ Dᵢ') = (∑ Dᵢ)/(∑ Dᵢεᵢ)`. -/
theorem footnote_3_6_foc {ι : Type*} [Fintype ι] {D : ι → ℝ → ℝ} {D' : ι → ℝ} {c pbar : ℝ}
    (hpbar : 0 < pbar)
    (hopt : ∀ p, 0 < p → (p - c) * ∑ i, D i p ≤ (pbar - c) * ∑ i, D i pbar)
    (hD : ∀ i, HasDerivAt (D i) (D' i) pbar) (hD' : ∑ i, D' i < 0)
    (hpos : ∀ i, 0 < D i pbar) :
    (pbar - c) / pbar = -(∑ i, D i pbar) / (pbar * ∑ i, D' i) ∧
      (pbar - c) / pbar =
        (∑ i, D i pbar) / ∑ i, D i pbar * Monopoly.elasticity (D' i) (D i pbar) pbar := by
  have hsumD : HasDerivAt (fun p => ∑ i, D i p) (∑ i, D' i) pbar :=
    HasDerivAt.fun_sum (fun i _ => hD i)
  have hder : HasDerivAt (fun p => (p - c) * ∑ i, D i p)
      (1 * ∑ i, D i pbar + (pbar - c) * ∑ i, D' i) pbar :=
    ((hasDerivAt_id pbar).sub_const c).mul hsumD
  have hmax : IsLocalMax (fun p => (p - c) * ∑ i, D i p) pbar :=
    Filter.eventually_of_mem (Ioi_mem_nhds hpbar) (fun p hp => hopt p hp)
  have h0 := hmax.hasDerivAt_eq_zero hder
  have hel : ∑ i, D i pbar * Monopoly.elasticity (D' i) (D i pbar) pbar =
      -(pbar * ∑ i, D' i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold Monopoly.elasticity
    field_simp [(hpos i).ne']
  have hne : pbar * ∑ i, D' i ≠ 0 := mul_ne_zero hpbar.ne' hD'.ne
  have h1 : (pbar - c) / pbar = -(∑ i, D i pbar) / (pbar * ∑ i, D' i) := by
    rw [div_eq_div_iff hpbar.ne' hne]
    linear_combination pbar * h0
  refine ⟨h1, ?_⟩
  rw [hel, h1, div_neg, neg_div]

/-- **Footnote 6, exercise** (Tirole, p. 138). With quantities `Dᵢ > 0` and elasticities
`εᵢ > 0`, the margin `m = (∑ Dᵢ)/(∑ Dᵢεᵢ)` is the weighted average of the inverse elasticities
`1/εᵢ` with weights `wᵢ = Dᵢεᵢ/∑ⱼ Dⱼεⱼ` (nonnegative, summing to one); hence
`min (1/εᵢ) ≤ m ≤ max (1/εᵢ)`. -/
theorem footnote_3_6 {ι : Type*} [Fintype ι] [Nonempty ι] {q ε : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hε : ∀ i, 0 < ε i) :
    (∑ i, q i) / (∑ i, q i * ε i) =
        ∑ i, (q i * ε i / ∑ j, q j * ε j) * (1 / ε i) ∧
      (∀ i, 0 ≤ q i * ε i / ∑ j, q j * ε j) ∧ ∑ i, q i * ε i / ∑ j, q j * ε j = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i) ≤
        (∑ i, q i) / (∑ i, q i * ε i) ∧
      (∑ i, q i) / (∑ i, q i * ε i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i) := by
  set S := ∑ j, q j * ε j with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => mul_pos (hq i) (hε i)) Finset.univ_nonempty
  have hw : ∀ i, 0 ≤ q i * ε i / S := fun i => div_nonneg (mul_pos (hq i) (hε i)).le hSpos.le
  have hw1 : ∑ i, q i * ε i / S = 1 := by rw [← Finset.sum_div, div_self hSpos.ne']
  have havg : (∑ i, q i) / S = ∑ i, (q i * ε i / S) * (1 / ε i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp [(hε i).ne']
  refine ⟨havg, hw, hw1, ?_, ?_⟩
  · rw [havg]
    calc Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i)
        = ∑ i, (q i * ε i / S) * Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, (q i * ε i / S) * (1 / ε i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ i)) (hw i))
  · rw [havg]
    calc ∑ i, (q i * ε i / S) * (1 / ε i)
        ≤ ∑ i, (q i * ε i / S) * Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun i => 1 / ε i) (Finset.mem_univ i)) (hw i))
      _ = Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i) := by
          rw [← Finset.sum_mul, hw1, one_mul]

/-- With positive marginal cost, a higher price-cost margin means a higher price. -/
theorem td_price_le_of_margin_le {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (h : (q - c) / q ≤ (p - c) / p) : q ≤ p := by
  rw [sub_div, sub_div, div_self hp.ne', div_self hq.ne'] at h
  have : c / p ≤ c / q := by linarith
  exact (div_le_div_iff_of_pos_left hc hp hq).1 this

/-- **Claim** (Tirole, §3.2.2, pp. 137-138). Consumers in low-elasticity markets are adversely
affected by discrimination and would prefer a uniform price; consumers in high-elasticity
markets prefer discrimination. Constant marginal cost `c > 0`; discriminatory prices obey the
inverse elasticity rule `(pᵢ − c)/pᵢ = 1/εᵢ`; the uniform margin lies between the smallest and
largest inverse elasticity (footnote 6: `footnote_3_6`); demands are nonnegative. Then (1) in
any market with `1/εᵢ` at least the uniform margin the price rises and surplus falls; (2) in
any market with `1/εᵢ` at most the uniform margin the price falls and surplus rises; (3) the
lowest-elasticity market is of the first kind and the highest-elasticity market of the
second. -/
theorem claim_3_2_2_b {ι : Type*} [Fintype ι] [Nonempty ι] {D : ι → ℝ → ℝ} {M : ι → ℝ}
    {c pbar : ℝ} {p ε : ι → ℝ} (hI : ∀ i a b, IntervalIntegrable (D i) volume a b)
    (hDnn : ∀ i x, 0 ≤ D i x) (hc : 0 < c) (hp : ∀ i, 0 < p i) (hpbar : 0 < pbar)
    (hrule : ∀ i, (p i - c) / p i = 1 / ε i)
    (hlow : Finset.univ.inf' Finset.univ_nonempty (fun i => 1 / ε i) ≤ (pbar - c) / pbar)
    (hhigh : (pbar - c) / pbar ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => 1 / ε i)) :
    (∀ i, (pbar - c) / pbar ≤ 1 / ε i →
      pbar ≤ p i ∧ consSurplus (D i) (M i) (p i) ≤ consSurplus (D i) (M i) pbar) ∧
    (∀ i, 1 / ε i ≤ (pbar - c) / pbar →
      p i ≤ pbar ∧ consSurplus (D i) (M i) pbar ≤ consSurplus (D i) (M i) (p i)) ∧
    (∃ i₀, (∀ j, 1 / ε j ≤ 1 / ε i₀) ∧ pbar ≤ p i₀ ∧
      consSurplus (D i₀) (M i₀) (p i₀) ≤ consSurplus (D i₀) (M i₀) pbar) ∧
    (∃ i₁, (∀ j, 1 / ε i₁ ≤ 1 / ε j) ∧ p i₁ ≤ pbar ∧
      consSurplus (D i₁) (M i₁) pbar ≤ consSurplus (D i₁) (M i₁) (p i₁)) := by
  have h1 : ∀ i, (pbar - c) / pbar ≤ 1 / ε i →
      pbar ≤ p i ∧ consSurplus (D i) (M i) (p i) ≤ consSurplus (D i) (M i) pbar := by
    intro i h
    have hle := td_price_le_of_margin_le (hp i) hpbar hc (by rw [hrule i]; exact h)
    exact ⟨hle, consSurplus_antitone (hI i) hle (fun x _ => hDnn i x)⟩
  have h2 : ∀ i, 1 / ε i ≤ (pbar - c) / pbar →
      p i ≤ pbar ∧ consSurplus (D i) (M i) pbar ≤ consSurplus (D i) (M i) (p i) := by
    intro i h
    have hle := td_price_le_of_margin_le hpbar (hp i) hc (by rw [hrule i]; exact h)
    exact ⟨hle, consSurplus_antitone (hI i) hle (fun x _ => hDnn i x)⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => 1 / ε i)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => 1 / ε i)
  refine ⟨h1, h2, ⟨i₀, fun j => ?_, h1 i₀ (hi₀ ▸ hhigh)⟩, ⟨i₁, fun j => ?_, h2 i₁ (hi₁ ▸ hlow)⟩⟩
  · rw [← hi₀]; exact Finset.le_sup' (fun i => 1 / ε i) (Finset.mem_univ j)
  · rw [← hi₁]; exact Finset.inf'_le (fun i => 1 / ε i) (Finset.mem_univ j)

/-! ### Linear demand curves (§3.2.2.1) -/

/-- **Claim** (Tirole, §3.2.2.1, p. 139). For the linear demand `q = a − bp` with `b > 0` and
`a > cb`, the price `p = (a + cb)/2b` maximises `(p − c)(a − bp)` over all prices; the output is
`(a − cb)/2 > 0` (the market is served) and `p > c`. -/
theorem claim_3_2_2_1_a {a b c : ℝ} (hb : 0 < b) (hab : c * b < a) :
    (∀ p, (p - c) * (a - b * p) ≤
      ((a + c * b) / (2 * b) - c) * (a - b * ((a + c * b) / (2 * b)))) ∧
    a - b * ((a + c * b) / (2 * b)) = (a - c * b) / 2 ∧ 0 < (a - c * b) / 2 ∧
    c < (a + c * b) / (2 * b) := by
  refine ⟨fun p => ?_, by field_simp; ring, by linarith, ?_⟩
  · have key : ((a + c * b) / (2 * b) - c) * (a - b * ((a + c * b) / (2 * b))) -
        (p - c) * (a - b * p) = b * (p - (a + c * b) / (2 * b)) ^ 2 := by
      field_simp; ring
    nlinarith [mul_nonneg hb.le (sq_nonneg (p - (a + c * b) / (2 * b)))]
  · rw [lt_div_iff₀ (by linarith)]
    linarith

/-- **Claim** (Tirole, §3.2.2.1, p. 139). With all markets served, the uniform price maximising
`(p̄ − c)[∑aᵢ − (∑bᵢ)p̄]` is `p̄ = [∑aᵢ + c∑bᵢ]/2∑bᵢ`, and total output is
`∑ q̄ᵢ = [∑aᵢ − c∑bᵢ]/2`. -/
theorem claim_3_2_2_1_b {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, c * b i < a i) :
    (∀ p, (p - c) * (∑ i, a i - (∑ i, b i) * p) ≤
      ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) - c) *
        (∑ i, a i - (∑ i, b i) * ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)))) ∧
    ∑ i, (a i - b i * ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i))) =
      (∑ i, a i - c * ∑ i, b i) / 2 := by
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hAB : c * ∑ i, b i < ∑ i, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hab i)
  obtain ⟨h1, h2, -⟩ := claim_3_2_2_1_a hB hAB
  refine ⟨h1, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h2]

/-- **Footnote 8** (Tirole, p. 139). All markets are served at the uniform price `p̄` (the
truncated demands `max(aᵢ − bᵢp̄, 0)` coincide with the linear ones) iff `aᵢ − bᵢp̄ ≥ 0` for
all `i`. -/
theorem footnote_3_8 {ι : Type*} (a b : ι → ℝ) (pbar : ℝ) :
    (∀ i, max (a i - b i * pbar) 0 = a i - b i * pbar) ↔ ∀ i, 0 ≤ a i - b i * pbar :=
  forall_congr' (fun _ => max_eq_left_iff)

/-- **Claim** (Robinson 1933; Tirole, §3.2.2.1, p. 139). With linear demands and all markets
served, total output is the same under discrimination and under uniform pricing:
`∑ qᵢ = ∑ q̄ᵢ`, i.e. `∑ Δqᵢ = 0`. -/
theorem claim_3_2_2_1_c {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, c * b i < a i) :
    ∑ i, (a i - b i * ((a i + c * b i) / (2 * b i))) =
      ∑ i, (a i - b i * ((∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i))) := by
  rw [(claim_3_2_2_1_b hb hab).2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => (claim_3_2_2_1_a (hb i) (hab i)).2.1)

/-- The surplus difference for a linear demand: `∫_p^q (a − bx) dx = a(q − p) − b(q² − p²)/2`. -/
theorem consSurplus_linear_sub (a b M p q : ℝ) :
    consSurplus (fun x => a - b * x) M p - consSurplus (fun x => a - b * x) M q =
      a * (q - p) - b * (q ^ 2 - p ^ 2) / 2 := by
  have hc : Continuous (fun x : ℝ => a - b * x) := by fun_prop
  rw [consSurplus_sub (fun x y => hc.intervalIntegrable x y)]
  have hd : ∀ x ∈ Set.uIcc p q, HasDerivAt (fun x : ℝ => a * x - b * x ^ 2 / 2) (a - b * x) x := by
    intro x _
    have h1 := (hasDerivAt_id x).const_mul a
    have h2 := ((hasDerivAt_pow 2 x).const_mul b).div_const 2
    convert h1.sub h2 using 1
    · funext y; simp only [Pi.sub_apply, id]
    · rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable p q)]
  ring

/-- With linear demands `Dᵢ(p) = aᵢ − bᵢp`, the welfare change from the uniform price `p̄` to any
prices `pᵢ` is `ΔW = −½∑bᵢ(pᵢ − p̄)² − (p̄ − c)∑bᵢ(pᵢ − p̄)`. -/
theorem td_linear_welfare_change {ι : Type*} [Fintype ι] (a b M p : ι → ℝ) (c pbar : ℝ) :
    welfareCRS (fun i x => a i - b i * x) M c p -
        welfareCRS (fun i x => a i - b i * x) M c (fun _ => pbar) =
      -(1 / 2) * ∑ i, b i * (p i - pbar) ^ 2 - (pbar - c) * ∑ i, b i * (p i - pbar) := by
  unfold welfareCRS
  have h : ∀ i, consSurplus (fun x => a i - b i * x) (M i) (p i) -
      consSurplus (fun x => a i - b i * x) (M i) pbar =
        a i * (pbar - p i) - b i * (pbar ^ 2 - p i ^ 2) / 2 :=
    fun i => consSurplus_linear_sub (a i) (b i) (M i) (p i) pbar
  have e : ∀ i, consSurplus (fun x => a i - b i * x) (M i) (p i) =
      consSurplus (fun x => a i - b i * x) (M i) pbar +
        (a i * (pbar - p i) - b i * (pbar ^ 2 - p i ^ 2) / 2) := fun i => by linarith [h i]
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ i, (-(1 / 2) * (b i * (p i - pbar) ^ 2) - (pbar - c) * (b i * (p i - pbar))) =
      ∑ i, (a i * (pbar - p i) - b i * (pbar ^ 2 - p i ^ 2) / 2) +
        ∑ i, (p i - c) * (a i - b i * p i) - ∑ i, (pbar - c) * (a i - b i * pbar) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum]
  ring

/-- **Claim** (Schmalensee 1981; Tirole, §3.2.2.1, p. 139). With linear demands and all markets
served, welfare is lower under price discrimination: by (3.2) and Robinson's result,
`ΔW ≤ 0`; in fact `ΔW = −½∑bᵢ(pᵢ − p̄)²`, which is negative unless all discriminatory prices
coincide with `p̄`. (The identity holds for the linear formulas without the service condition
`aᵢ > cbᵢ`, which only guarantees that they are the true, nonnegative demands.) -/
theorem claim_3_2_2_1_d {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (M : ι → ℝ) :
    welfareCRS (fun i x => a i - b i * x) M c (fun i => (a i + c * b i) / (2 * b i)) -
        welfareCRS (fun i x => a i - b i * x) M c
          (fun _ => (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) =
      -(1 / 2) * ∑ i, b i * ((a i + c * b i) / (2 * b i) -
        (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) ^ 2 ∧
    welfareCRS (fun i x => a i - b i * x) M c (fun i => (a i + c * b i) / (2 * b i)) ≤
        welfareCRS (fun i x => a i - b i * x) M c
          (fun _ => (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) ∧
    ((∃ i, (a i + c * b i) / (2 * b i) ≠ (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) →
      welfareCRS (fun i x => a i - b i * x) M c (fun i => (a i + c * b i) / (2 * b i)) <
        welfareCRS (fun i x => a i - b i * x) M c
          (fun _ => (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i))) := by
  set pbar := (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) with hpbar
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hzero : ∑ i, b i * ((a i + c * b i) / (2 * b i) - pbar) = 0 := by
    have h1 : ∀ i, b i * ((a i + c * b i) / (2 * b i) - pbar) =
        (a i + c * b i) / 2 - b i * pbar := fun i => by field_simp [(hb i).ne']
    simp only [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hpbar]
    field_simp
    ring
  have hW := td_linear_welfare_change a b M (fun i => (a i + c * b i) / (2 * b i)) c pbar
  rw [hzero, mul_zero, sub_zero] at hW
  have hnn : 0 ≤ ∑ i, b i * ((a i + c * b i) / (2 * b i) - pbar) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
  refine ⟨hW, by linarith, fun ⟨j, hj⟩ => ?_⟩
  have hpos : 0 < ∑ i, b i * ((a i + c * b i) / (2 * b i) - pbar) ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hb j) (sq_pos_of_ne_zero (sub_ne_zero.2 hj))⟩
  linarith

/-! ### The caveat (§3.2.2.2) -/

/-- **Claim** (Tirole, §3.2.2.2, p. 139). When forced to charge a uniform price the monopolist
"robs Peter to pay Paul". With linear demands (all markets served) the uniform price is the
`bᵢ`-weighted average of the discriminatory prices, `p̄ = ∑bᵢpᵢ/∑bᵢ`, so it is above the lowest
and below the highest discriminatory price; and the discriminatory price is higher exactly where
the elasticity `εᵢ = bᵢpᵢ/qᵢ = (aᵢ + cbᵢ)/(aᵢ − cbᵢ)` at the discriminatory optimum is lower
(`c > 0`). -/
theorem claim_3_2_2_2_a {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hab : ∀ i, c * b i < a i) (hc : 0 < c) :
    (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) =
        (∑ i, b i * ((a i + c * b i) / (2 * b i))) / ∑ i, b i ∧
    (∃ i, (a i + c * b i) / (2 * b i) ≤ (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i)) ∧
    (∃ j, (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) ≤ (a j + c * b j) / (2 * b j)) ∧
    (∀ i, Monopoly.elasticity (-b i) (a i - b i * ((a i + c * b i) / (2 * b i)))
        ((a i + c * b i) / (2 * b i)) = (a i + c * b i) / (a i - c * b i)) ∧
    (∀ i j, (a i + c * b i) / (2 * b i) ≤ (a j + c * b j) / (2 * b j) →
        (a j + c * b j) / (a j - c * b j) ≤ (a i + c * b i) / (a i - c * b i)) := by
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  set pr : ι → ℝ := fun i => (a i + c * b i) / (2 * b i) with hpr
  have hbp : ∀ i, b i * pr i = (a i + c * b i) / 2 := fun i => by
    simp only [hpr]; field_simp [(hb i).ne']
  have havg : (∑ i, a i + c * ∑ i, b i) / (2 * ∑ i, b i) = (∑ i, b i * pr i) / ∑ i, b i := by
    simp only [hbp]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp
  -- the weighted average lies between the extreme prices
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty pr
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty pr
  have hlo : pr i₀ * ∑ i, b i ≤ ∑ i, b i * pr i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hi₀ ▸ Finset.inf'_le pr (Finset.mem_univ i)) (hb i).le
  have hhi : ∑ i, b i * pr i ≤ pr j₀ * ∑ i, b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [mul_comm (pr j₀)]
    exact mul_le_mul_of_nonneg_left (hj₀ ▸ Finset.le_sup' pr (Finset.mem_univ i)) (hb i).le
  refine ⟨havg, ⟨i₀, ?_⟩, ⟨j₀, ?_⟩, fun i => ?_, fun i j hij => ?_⟩
  · rw [havg, le_div_iff₀ hB]; exact hlo
  · rw [havg, div_le_iff₀ hB]; exact hhi
  · have hq := (claim_3_2_2_1_a (hb i) (hab i)).2.1
    rw [hq]
    unfold Monopoly.elasticity
    have h2 : (0 : ℝ) < a i - c * b i := by linarith [hab i]
    field_simp [(hb i).ne', h2.ne']
  · have hi := hab i
    have hj := hab j
    have hbi := hb i
    have hbj := hb j
    have hr : a i * b j ≤ a j * b i := by
      have : (a i + c * b i) / (2 * b i) ≤ (a j + c * b j) / (2 * b j) := hij
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
      nlinarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- **Claim** (Tirole, §3.2.2.2, p. 139), the caveat. Two markets, constant marginal cost
`c > 0`, nonnegative demands, the second nonincreasing. Suppose that under the optimal uniform
price `p̄` the first market is served (`D₁(p̄) > 0`) and the second is not (`D₂(p̄) = 0`), and
let `p₂` be a monopoly price for the second market at which it is served (`D₂(p₂) > 0`). Then:
(1) `p̄` is a monopoly price for the first market (`p̄ = p₁ᵐ`); (2) the discriminatory prices
`(p̄, p₂)` are optimal and the monopolist makes at least as much profit as under uniform
pricing; (3) welfare is at least as high under discrimination, by at least `(p₂ − c)D₂(p₂) ≥ 0`
(from (3.1)); (4) consumers in market 1 are unaffected and consumers in market 2 are better
off — strictly if `D₂ > 0` on `(p₂, p̄)`: a Pareto improvement. -/
theorem claim_3_2_2_2_b {D₁ D₂ : ℝ → ℝ} {M₁ M₂ c pbar p₂ : ℝ}
    (hI₂ : ∀ x y, IntervalIntegrable D₂ volume x y) (hc : 0 < c)
    (hD₁ : ∀ x, 0 ≤ D₁ x) (hD₂ : ∀ x, 0 ≤ D₂ x) (hanti₂ : AntitoneOn D₂ (Set.Ioi 0))
    (hpbar : 0 < pbar)
    (hunif : ∀ p, 0 < p → (p - c) * (D₁ p + D₂ p) ≤ (pbar - c) * (D₁ pbar + D₂ pbar))
    (hserved : 0 < D₁ pbar) (hclosed : D₂ pbar = 0)
    (hp₂ : 0 < p₂) (hmono₂ : ∀ p, 0 < p → (p - c) * D₂ p ≤ (p₂ - c) * D₂ p₂)
    (hserved₂ : 0 < D₂ p₂) :
    (∀ p, 0 < p → (p - c) * D₁ p ≤ (pbar - c) * D₁ pbar) ∧
    (∀ q₁ q₂, 0 < q₁ → 0 < q₂ → (q₁ - c) * D₁ q₁ + (q₂ - c) * D₂ q₂ ≤
      (pbar - c) * D₁ pbar + (p₂ - c) * D₂ p₂) ∧
    (pbar - c) * (D₁ pbar + D₂ pbar) ≤ (pbar - c) * D₁ pbar + (p₂ - c) * D₂ p₂ ∧
    (0 ≤ (p₂ - c) * D₂ p₂ ∧
      (pbar - c) * D₁ pbar + (p₂ - c) * D₂ p₂ +
          (consSurplus D₁ M₁ pbar + consSurplus D₂ M₂ p₂) -
        ((pbar - c) * (D₁ pbar + D₂ pbar) +
          (consSurplus D₁ M₁ pbar + consSurplus D₂ M₂ pbar)) ≥ (p₂ - c) * D₂ p₂) ∧
    (p₂ < pbar ∧ consSurplus D₂ M₂ pbar ≤ consSurplus D₂ M₂ p₂ ∧
      ((∀ x ∈ Set.Ioo p₂ pbar, 0 < D₂ x) →
        consSurplus D₂ M₂ pbar < consSurplus D₂ M₂ p₂)) := by
  have hpc : c ≤ pbar := by
    have h := hunif c hc
    rw [sub_self, zero_mul] at h
    by_contra hlt
    have : (pbar - c) * D₁ pbar < 0 := mul_neg_of_neg_of_pos (by linarith) hserved
    rw [hclosed, add_zero] at h
    linarith
  have hp₂c : c ≤ p₂ := by
    have h := hmono₂ c hc
    rw [sub_self, zero_mul] at h
    by_contra hlt
    have : (p₂ - c) * D₂ p₂ < 0 := mul_neg_of_neg_of_pos (by linarith) hserved₂
    linarith
  have h1 : ∀ p, 0 < p → (p - c) * D₁ p ≤ (pbar - c) * D₁ pbar := by
    intro p hp
    have h := hunif p hp
    rw [hclosed, add_zero] at h
    rcases le_total c p with hcp | hcp
    · have : (p - c) * D₁ p ≤ (p - c) * (D₁ p + D₂ p) :=
        mul_le_mul_of_nonneg_left (by linarith [hD₂ p]) (by linarith)
      linarith
    · have : (p - c) * D₁ p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hD₁ p)
      have : 0 ≤ (pbar - c) * D₁ pbar := mul_nonneg (by linarith) (hD₁ pbar)
      linarith
  have hprof2 : 0 ≤ (p₂ - c) * D₂ p₂ := mul_nonneg (by linarith) (hD₂ p₂)
  have hp₂lt : p₂ < pbar := by
    by_contra hle
    have := hanti₂ (Set.mem_Ioi.2 hpbar) (Set.mem_Ioi.2 hp₂) (not_lt.1 hle)
    linarith
  have hS₂ := consSurplus_sub hI₂ M₂ p₂ pbar
  have hS₂nn : 0 ≤ ∫ x in p₂..pbar, D₂ x :=
    intervalIntegral.integral_nonneg (μ := volume) hp₂lt.le (fun x _ => hD₂ x)
  refine ⟨h1, fun q₁ q₂ hq₁ hq₂ => ?_, ?_, ⟨hprof2, ?_⟩, ⟨hp₂lt, by linarith, fun hpos => ?_⟩⟩
  · linarith [h1 q₁ hq₁, hmono₂ q₂ hq₂]
  · rw [hclosed, add_zero]; linarith
  · rw [hclosed]; linarith
  · have := intervalIntegral.intervalIntegral_pos_of_pos_on (hI₂ p₂ pbar) hpos hp₂lt
    linarith

/-- **Footnote 9** (Posner 1976; Tirole, p. 139). If the monopoly rent is completely dissipated,
welfare is consumer surplus. Under perfect discrimination (the two-part tariff of §3.1) each
consumer is left with zero net surplus, whereas under linear pricing at any output `qᵐ ≥ 0`
with downward-sloping demand consumer surplus `∫₀^{qᵐ}P − P(qᵐ)qᵐ` is nonnegative: perfect
discrimination is then (weakly) detrimental. -/
theorem footnote_3_9 {P C : ℝ → ℝ} {pc qc qm : ℝ} {n : ℕ} (hn : 0 < n)
    (hPi : ∀ a b, IntervalIntegrable P volume a b) (hcomp : IsCompetitiveOutcome P C pc qc)
    (hqc : 0 < qc) (hqm : 0 ≤ qm) (hanti : AntitoneOn P (Set.Icc 0 qm)) :
    indivGross P n (qc / n) - twoPartTariff (netSurplusAt P pc qc / n) pc (qc / n) = 0 ∧
      0 ≤ Monopoly.consumerSurplus P qm := by
  refine ⟨(claim_3_1_d hn hPi hcomp hqc).2.2, ?_⟩
  have h := pd_const_le_integral (k := P qm) hqm (hPi 0 qm) (fun x hx =>
    hanti ⟨hx.1, hx.2⟩ ⟨hqm, le_rfl⟩ hx.2)
  unfold Monopoly.consumerSurplus Monopoly.grossUtility
  linarith

end TIO.PriceDiscrimination
