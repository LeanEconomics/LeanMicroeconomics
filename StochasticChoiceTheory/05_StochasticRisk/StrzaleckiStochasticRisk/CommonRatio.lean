/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiStochasticRisk.AdditiveExpectedUtility
import StrzaleckiStochasticRisk.CaraCrra
import StrzaleckiStochasticRisk.RandomExpectedUtility

/-!
# The common ratio paradox

Strzalecki, *Stochastic Choice Theory*, Examples 4.11 and 4.24 (pp. 51, 58). The lottery `p` pays
4000 with probability `.8`, and `q` pays 3000 for sure; `p' = .25 p + .75 δ₀` and
`q' = .25 q + .75 δ₀`.

* Independence links the two choices, so at least 45 of the 95 subjects of Kahneman and Tversky
  violate it (`example_4_11`, `example_4_11_count`).
* Under random expected utility `ρ(p', q') = ρ(p, q)`. In an i.i.d. AREU the two probabilities are
  on the same side of `1/2`, and the one of the second pair is closer to `1/2`.
* So `ρ(p', q') > ρ(p, q)` holds in an i.i.d. AREU when `E_q v > E_p v`. This needs enough risk
  aversion: since `p` has the larger mean, a strictly concave `v` that is close to linear gives the
  opposite inequality (`example_4_24_printed_false`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

/-! ### Mixing two lotteries with a third one -/

variable {Z : Type u} {ρ : SCF (Lottery Z)}

/-- Linearity for two lotteries. -/
theorem Linearity.binary_mix (h : Linearity ρ) {a : unitInterval} (h0 : 0 < (a : ℝ))
    (h1 : (a : ℝ) < 1) (p q r : Lottery Z) :
    ρ.binary (mix a p r) (mix a q r) = ρ.binary p q := by
  classical
  by_cases hpq : p = q
  · rw [hpq, SCF.binary_self, SCF.binary_self]
  · have h2 := h a h0 h1 {p, q} p (by simp) r
    have e : mixMenus a {p, q} {r} = {mix a p r, mix a q r} := by
      ext s
      simp only [mem_mixMenus, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    rw [e, ← ρ.binary_of_ne hpq, ← ρ.binary_of_ne fun e => hpq (mix_left_injective h0 e)] at h2
    exact h2.symm

/-- **The common ratio effect in an i.i.d. AREU** (Strzalecki, p. 58, Example 4.24): mixing with a
third lottery brings the choice probability closer to `1/2` and leaves it on the same side. -/
theorem claim_4_6_common_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Z → ℝ}
    {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} (h : IIDAREURep P v ε ν ρ) {a : unitInterval}
    (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1) (p q r : Lottery Z) :
    (1 / 2 ≤ ρ.binary (mix a p r) (mix a q r) ↔ 1 / 2 ≤ ρ.binary p q) ∧
      (EU v p < EU v q → ρ.binary p q ≤ ρ.binary (mix a p r) (mix a q r) ∧
        ρ.binary (mix a p r) (mix a q r) < 1 / 2 ∧
        (ν.IsOpenPosMeasure → ρ.binary p q < ρ.binary (mix a p r) (mix a q r))) ∧
      (EU v q < EU v p → ρ.binary (mix a p r) (mix a q r) ≤ ρ.binary p q ∧
        1 / 2 < ρ.binary (mix a p r) (mix a q r) ∧
        (ν.IsOpenPosMeasure → ρ.binary (mix a p r) (mix a q r) < ρ.binary p q)) := by
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  have e : EU v (mix a p r) - EU v (mix a q r) = a * (EU v p - EU v q) := by
    rw [EU_mix, EU_mix]
    ring
  simp only [h.binary_eq, e]
  set d := EU v p - EU v q with hd
  refine ⟨?_, fun h2 => ?_, fun h2 => ?_⟩
  · rw [half_le_gap_iff, half_le_gap_iff]
    exact ⟨fun h => nonneg_of_mul_nonneg_right h h0, fun h => mul_nonneg h0.le h⟩
  · have h3 : d < 0 := sub_neg.2 h2
    have h4 : d < a * d := by nlinarith
    refine ⟨gap_mono ν h4.le, ?_, fun _ => gap_strictMono ν h4⟩
    exact not_le.1 fun h5 =>
      absurd ((half_le_gap_iff ν).1 h5) (not_le.2 (mul_neg_of_pos_of_neg h0 h3))
  · have h3 : 0 < d := sub_pos.2 h2
    have h4 : a * d < d := by nlinarith
    exact ⟨gap_mono ν h4.le, gap_gt_half ν (mul_pos h0 h3), fun _ => gap_strictMono ν h4⟩

/-! ### The lotteries of Figure 4.1 -/

/-- The prizes: amounts of money between 0 and 4000. -/
abbrev Payoff : Type := Set.Icc (0 : ℝ) 4000

/-- The payoff zero. -/
def payoff0 : Payoff := ⟨0, by norm_num⟩

/-- The payoff 3000. -/
def payoff3000 : Payoff := ⟨3000, by norm_num⟩

/-- The payoff 4000. -/
def payoff4000 : Payoff := ⟨4000, by norm_num⟩

/-- The probability `.8`. -/
noncomputable def fourFifths : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩

/-- The probability `.25`. -/
noncomputable def oneQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The lottery `p`: 4000 with probability `.8`, otherwise nothing. -/
noncomputable def ratioP : Lottery Payoff :=
  mix fourFifths (pointMass payoff4000) (pointMass payoff0)

/-- The lottery `q`: 3000 for sure. -/
noncomputable def ratioQ : Lottery Payoff := pointMass payoff3000

/-- The lottery `p' = .25 p + .75 δ₀`. -/
noncomputable def ratioP' : Lottery Payoff := mix oneQuarter ratioP (pointMass payoff0)

/-- The lottery `q' = .25 q + .75 δ₀`. -/
noncomputable def ratioQ' : Lottery Payoff := mix oneQuarter ratioQ (pointMass payoff0)

theorem oneQuarter_mem : 0 < (oneQuarter : ℝ) ∧ (oneQuarter : ℝ) < 1 := by
  change (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1
  norm_num

/-- **Figure 4.1** (Strzalecki, p. 51): `p'` pays 4000 with probability `.2` and `q'` pays 3000 with
probability `.25`, and nothing otherwise. -/
theorem figure_4_1 (u : Payoff → ℝ) :
    EU u ratioP = 0.8 * u payoff4000 + 0.2 * u payoff0 ∧ EU u ratioQ = u payoff3000 ∧
      EU u ratioP' = 0.2 * u payoff4000 + 0.8 * u payoff0 ∧
      EU u ratioQ' = 0.25 * u payoff3000 + 0.75 * u payoff0 := by
  have h1 : (fourFifths : ℝ) = 4 / 5 := rfl
  have h2 : (oneQuarter : ℝ) = 1 / 4 := rfl
  simp only [ratioP, ratioQ, ratioP', ratioQ', EU_mix, EU_pointMass, h1, h2]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> ring

/-- **Example 4.11** (Strzalecki, p. 51): by Independence `q` is preferred to `p` if and only if
`q'` is preferred to `p'`, weakly and strictly. -/
theorem example_4_11 {R : Lottery Payoff → Lottery Payoff → Prop} (h : VNMIndependence R) :
    (R ratioQ ratioP ↔ R ratioQ' ratioP') ∧
      ((R ratioQ ratioP ∧ ¬ R ratioP ratioQ) ↔ (R ratioQ' ratioP' ∧ ¬ R ratioP' ratioQ')) := by
  have h1 := h oneQuarter oneQuarter_mem.1 oneQuarter_mem.2 ratioQ ratioP (pointMass payoff0)
  have h2 := h oneQuarter oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ (pointMass payoff0)
  exact ⟨h1, and_congr h1 (not_congr h2)⟩

open Classical in
/-- **Example 4.11, the experiment** (Strzalecki, p. 51): if 80 of 95 subjects strictly prefer `q`
to `p` and only 35 strictly prefer `q'` to `p'`, then at least 45 subjects violate Independence, so
their preferences have no expected utility representation. -/
theorem example_4_11_count {N : Type*} [Fintype N]
    (R : N → Lottery Payoff → Lottery Payoff → Prop)
    (h1 : (Finset.univ.filter fun i => R i ratioQ ratioP ∧ ¬ R i ratioP ratioQ).card = 80)
    (h2 : (Finset.univ.filter fun i => R i ratioQ' ratioP' ∧ ¬ R i ratioP' ratioQ').card = 35) :
    45 ≤ (Finset.univ.filter fun i => ¬ VNMIndependence (R i)).card ∧
      45 ≤ (Finset.univ.filter fun i => ¬ HasEURep (R i)).card := by
  have h3 : 45 ≤ (Finset.univ.filter fun i => ¬ VNMIndependence (R i)).card := by
    have h4 := Finset.le_card_sdiff
      (Finset.univ.filter fun i => R i ratioQ' ratioP' ∧ ¬ R i ratioP' ratioQ')
      (Finset.univ.filter fun i => R i ratioQ ratioP ∧ ¬ R i ratioP ratioQ)
    rw [h1, h2] at h4
    refine le_trans h4 (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi.2 ((example_4_11 h).2.1 hi.1)
  refine ⟨h3, h3.trans (Finset.card_le_card fun i hi => ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun ⟨u, hu⟩ => hi hu.vnmIndependence

/-! ### Example 4.24 -/

/-- **Example 4.24, random expected utility** (Strzalecki, p. 58): the choice probabilities in the
two pairs are always identical. -/
theorem example_4_24_reu {ρ : SCF (Lottery Payoff)} (h : HasREU ρ) :
    ρ.binary ratioP' ratioQ' = ρ.binary ratioP ratioQ := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.linearity.binary_mix oneQuarter_mem.1 oneQuarter_mem.2 _ _ _

/-- **Example 4.24, i.i.d. AREU** (Strzalecki, p. 58): if `v` prefers `q` to `p` and the shocks have
full support, then `ρ(p', q') > ρ(p, q)`, but both probabilities are below `1/2`. -/
theorem example_4_24_areu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Payoff → ℝ}
    {ε : Ω → Lottery Payoff → ℝ} {ν : Measure ℝ} [ν.IsOpenPosMeasure] {ρ : SCF (Lottery Payoff)}
    (h : IIDAREURep P v ε ν ρ) (hv : EU v ratioP < EU v ratioQ) :
    ρ.binary ratioP ratioQ < ρ.binary ratioP' ratioQ' ∧ ρ.binary ratioP' ratioQ' < 1 / 2 := by
  obtain ⟨-, h1, -⟩ := claim_4_6_common_ratio h oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ
    (pointMass payoff0)
  obtain ⟨-, h2, h3⟩ := h1 hv
  exact ⟨h3 inferInstance, h2⟩

/-- **Neither model explains the paradox** (Strzalecki, p. 58): the observed frequencies
`ρ(p, q) = .16` and `ρ(p', q') = .63` contradict both of them, for every `v` and every distribution
of the shocks. -/
theorem example_4_24_data {ρ : SCF (Lottery Payoff)} (h1 : ρ.binary ratioP ratioQ = 0.16)
    (h2 : ρ.binary ratioP' ratioQ' = 0.63) : ¬ HasREU ρ ∧ ¬ HasIIDAREU ρ := by
  constructor
  · intro h
    have := example_4_24_reu h
    rw [h1, h2] at this
    norm_num at this
  · rintro ⟨Ω, _, P, v, ε, ν, h⟩
    have h3 := (claim_4_6_common_ratio h oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ
      (pointMass payoff0)).1
    change 1 / 2 ≤ ρ.binary ratioP' ratioQ' ↔ _ at h3
    rw [h1, h2] at h3
    norm_num at h3

/-- The Bernoulli utilities `z - z² / k` are strictly increasing and strictly concave on the
payoffs, for `k > 8000`. -/
theorem quadratic_payoff {k : ℝ} (hk : 8000 < k) :
    StrictMono (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / k) ∧
      StrictConcaveOnPrizes (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / k) := by
  have hk0 : 0 < k := by linarith
  constructor
  · intro x y hxy
    have h1 : (x : ℝ) < y := hxy
    have h2 := x.2.2
    have h3 := y.2.2
    have e : (y : ℝ) - (y : ℝ) ^ 2 / k - ((x : ℝ) - (x : ℝ) ^ 2 / k) =
        ((y : ℝ) - x) * (k - (y + x)) / k := by
      field_simp
      ring
    have h4 : 0 < ((y : ℝ) - x) * (k - (y + x)) / k :=
      div_pos (mul_pos (by linarith) (by linarith)) hk0
    simp only
    linarith
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_univ (Set.subset_univ _)
      (u := fun z => z - z ^ 2 / k) (u' := fun z => 1 - 2 * z / k) (fun z _ => ?_)
      fun s _ t _ hst => ?_
    · refine ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const k)).congr_deriv ?_
      simp
    · have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst two_pos) hk0
      linarith

/-- **Example 4.24, an instance** (Strzalecki, p. 58): the risk-averse utility `z - z²/10000`
prefers `q` to `p`, so with full support `ρ(p, q) < ρ(p', q') < 1/2`. -/
theorem example_4_24_instance : ∃ (v : Payoff → ℝ) (ν : Measure ℝ) (ρ : SCF (Lottery Payoff)),
    StrictMono v ∧ StrictConcaveOnPrizes v ∧ ν.IsOpenPosMeasure ∧
      IIDAREURep (Measure.infinitePi fun _ => ν) v (fun e => e) ν ρ ∧
      ρ.binary ratioP ratioQ < ρ.binary ratioP' ratioQ' ∧ ρ.binary ratioP' ratioQ' < 1 / 2 := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5⟩ := quadratic_payoff (k := 10000) (by norm_num)
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / 10000) ν h2
  refine ⟨_, ν, ρ, h4, h5, h3, h, example_4_24_areu h ?_⟩
  rw [(figure_4_1 _).1, (figure_4_1 _).2.1]
  norm_num [payoff0, payoff3000, payoff4000]

/-- **Risk aversion of `v` is not enough in Example 4.24**, against the text on p. 58 of
Strzalecki: the strictly concave and increasing utility `z - z²/1000000` prefers `p`, which has the
larger mean, and then `ρ(p', q') < ρ(p, q)`. -/
theorem example_4_24_printed_false : ∃ (v : Payoff → ℝ) (ν : Measure ℝ) (ρ : SCF (Lottery Payoff)),
    StrictMono v ∧ StrictConcaveOnPrizes v ∧ ν.IsOpenPosMeasure ∧
      IIDAREURep (Measure.infinitePi fun _ => ν) v (fun e => e) ν ρ ∧
      ρ.binary ratioP' ratioQ' < ρ.binary ratioP ratioQ := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5⟩ := quadratic_payoff (k := 1000000) (by norm_num)
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / 1000000) ν h2
  refine ⟨_, ν, ρ, h4, h5, h3, h, ?_⟩
  refine ((claim_4_6_common_ratio h oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ
    (pointMass payoff0)).2.2 ?_).2.2 h3
  rw [(figure_4_1 _).1, (figure_4_1 _).2.1]
  norm_num [payoff0, payoff3000, payoff4000]

end Strzalecki.StochasticRisk
