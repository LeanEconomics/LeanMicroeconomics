/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.BasicModel
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Random participation constraints: Proposition 3.3

Laffont and Martimort, Section 3.5 (pp. 121-123). The reservation utility of the agent is a random
variable with values in `[-e, e]` and distribution function `G`, so that a type with rent `U`
accepts the contract with probability `G(U)`.

* `Noise G e`: distribution functions on `[-e, e]`; `SmallNoise B e`: the explicit meaning given
  here to "`e` small enough". `claim_3_small_noise`: if the second-best output `q̄SB` is positive,
  it holds for all sufficiently small `e`, uniformly in `G`.
* `randomPayoff`: both types may refuse the contract. The book sets `G(U_e) = 1` at once; this is
  proved.
* `proposition_3_3_optimal_iff`: characterisation of the optimal contracts among all contracts that
  satisfy (3.71) and (3.72); `proposition_3_3_exists`; `proposition_3_3`: the constraint (3.71)
  binds, (3.73) holds, and (3.74) holds **if** `U_i < e`. No quasi-concavity is assumed.
* `claim_3_random_limit`: convergence of the output to `q̄SB` as `e → 0`.

Corrections. (3.74) is the first-order condition for an interior rent, and for small `e` the optimum
can be at the corner `U_i = e` where the inefficient type accepts with probability one. With a
uniform distribution this is always so for small `e` (`claim_3_uniform_corner`,
`proposition_3_3_printed_false`). If the density vanishes at `e` the rent is interior
(`claim_3_interior_rent`). The condition at the end of the section for a participation probability
below one has the wrong sign (`claim_3_participation_lt_one`). The first remark after the
proposition should say that, conditionally on trade, an efficient agent is relatively *more* likely
(`claim_3_posterior`). The claim that the rent `U_i` is positive as soon as `S(q̄) - θ̄ q̄ > 0` is
false in general (`claim_3_positive_rent_printed_false`); it holds for small `e` if `G(0) ≤ 1/2`
(`claim_3_positive_rent`). -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **p. 122** (Laffont-Martimort). A continuous distribution function supported on `[-e, e]`. -/
structure Noise (G : ℝ → ℝ) (e : ℝ) : Prop where
  pos : 0 < e
  mono : Monotone G
  cont : Continuous G
  low : ∀ x, x ≤ -e → G x = 0
  high : ∀ x, e ≤ x → G x = 1

theorem Noise.mem {G : ℝ → ℝ} {e : ℝ} (h : Noise G e) (x : ℝ) : 0 ≤ G x ∧ G x ≤ 1 := by
  constructor
  · rw [← h.low (min x (-e)) (min_le_right _ _)]; exact h.mono (min_le_left _ _)
  · rw [← h.high (max x e) (le_max_right _ _)]; exact h.mono (le_max_left _ _)

/-- The expected payoff of the principal when each type accepts with probability `G` of his rent. -/
def randomPayoff (B : BasicModel) (G : ℝ → ℝ) (K : RentContract ℝ) : ℝ :=
  B.ν * (G K.Ue * (B.S K.qe - B.θL * K.qe - K.Ue)) +
    (1 - B.ν) * (G K.Ui * (B.S K.qi - B.θH * K.qi - K.Ui))

/-- Nonnegative outputs and the incentive constraints (3.71), (3.72). -/
def RandomFeasible (B : BasicModel) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ K.Ui + B.Δθ * K.qi ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe ≤ K.Ui

/-- The reduced objective of the program (P), p. 122: the efficient type accepts for sure and his
incentive constraint binds. -/
noncomputable def randomReduced (B : BasicModel) (G : ℝ → ℝ) (U q : ℝ) : ℝ :=
  B.ν * (B.S B.qL - B.θL * B.qL - U - B.Δθ * q) + (1 - B.ν) * (G U * (B.S q - B.θH * q - U))

/-- The virtual surplus of the inefficient type's output at `q̄SB`:
`(1 - ν)(S(q̄SB) - θ̄ q̄SB) - ν Δθ q̄SB`. -/
noncomputable def virtualSB (B : BasicModel) : ℝ :=
  (1 - B.ν) * (B.S B.qSB - B.θH * B.qSB) - B.ν * (B.Δθ * B.qSB)

/-- "`e` is small enough": `2 e/Δθ ≤ q̄*` and
`2 e + (1 - ν)(S - θ̄ ·)(2 e/Δθ) < (1 - ν)(S(q̄SB) - θ̄ q̄SB) - ν Δθ q̄SB`. -/
def SmallNoise (B : BasicModel) (e : ℝ) : Prop :=
  2 * e / B.Δθ ≤ B.qH ∧
    2 * e + (1 - B.ν) * (B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ)) < virtualSB B

variable {B : BasicModel} {G : ℝ → ℝ} {e : ℝ}

/-- The virtual surplus is maximal at `q̄SB`, and only there. -/
theorem virtual_strict {q : ℝ} (hq : 0 ≤ q) (hne : q ≠ B.qSB) :
    (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) < virtualSB B := by
  have hn := B.one_sub_ν_pos
  have h := mul_lt_mul_of_pos_left
    (conc_strict B.surplus.concaveFn B.qSB_spec hq hne) hn
  have e1 : ∀ q, (1 - B.ν) * (B.S q - B.cV * q) =
      (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) := by
    intro q; unfold BasicModel.cV; field_simp; ring
  rw [e1, e1] at h
  exact h

theorem virtual_le {q : ℝ} (hq : 0 ≤ q) :
    (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) ≤ virtualSB B := by
  rcases eq_or_ne q B.qSB with rfl | h
  · exact le_rfl
  · exact (virtual_strict hq h).le

/-- `S(q) - θ̄ q` is increasing up to `q̄*`, hence nonnegative there. -/
theorem high_value_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ B.qH) :
    B.S x - B.θH * x ≤ B.S y - B.θH * y ∧ 0 ≤ B.S x - B.θH * x := by
  have hm := conc_strictMonoOn B.surplus.concaveFn (c := B.θH) (T := B.qH) fun z h0 hz =>
    conc_deriv_gt B.surplus.concaveFn B.qH_spec h0 hz
  refine ⟨hm.monotoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy, ?_⟩
  have := hm.monotoneOn ⟨le_rfl, hx.trans (hxy.trans hy)⟩ ⟨hx, hxy.trans hy⟩ hx
  simpa [B.surplus.zero] using this

/-- **"`e` small enough" makes sense**: if the second-best output is positive, `SmallNoise` holds
for all sufficiently small `e > 0`; the bound does not depend on the distribution `G`. -/
theorem claim_3_small_noise (h : 0 < B.qSB) : 0 < virtualSB B ∧
    ∃ e₀, 0 < e₀ ∧ ∀ e, 0 < e → e < e₀ → SmallNoise B e := by
  have hV : 0 < virtualSB B := by
    have := virtual_strict (B := B) le_rfl h.ne
    simpa [B.surplus.zero] using this
  refine ⟨hV, ?_⟩
  have hD := B.Δθ_pos
  have hq : 0 < B.qH := h.trans_le (conc_anti B.surplus.concaveFn B.θH_lt_cV.le B.qH_spec
    B.qSB_spec)
  have hc : ContinuousWithinAt (fun q => 2 * (B.Δθ * q / 2) + (1 - B.ν) * (B.S q - B.θH * q))
      (Set.Ici 0) 0 := by
    have h1 := B.surplus.concaveFn.cont 0 Set.self_mem_Ici
    exact ContinuousWithinAt.add (by fun_prop) (continuousWithinAt_const.mul (h1.sub (by fun_prop)))
  have h0 : (fun q => 2 * (B.Δθ * q / 2) + (1 - B.ν) * (B.S q - B.θH * q)) 0 < virtualSB B := by
    simpa [B.surplus.zero] using hV
  have hev := hc.eventually (gt_mem_nhds h0)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min (B.Δθ * r / 2) (B.Δθ * B.qH / 2), lt_min (by positivity) (by positivity),
    fun e he hlt => ?_⟩
  have h1 := hlt.trans_le (min_le_left _ _)
  have h2 := hlt.trans_le (min_le_right _ _)
  have hx : 0 < 2 * e / B.Δθ := by positivity
  refine ⟨(div_le_iff₀ hD).2 (by linarith), ?_⟩
  have h3 : 2 * e / B.Δθ ∈ Metric.ball (0 : ℝ) r ∩ Set.Ici 0 := by
    refine ⟨?_, hx.le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx, div_lt_iff₀ hD]
    linarith
  have h4 := hsub h3
  have h5 : 2 * (B.Δθ * (2 * e / B.Δθ) / 2) = 2 * e := by field_simp
  change 2 * (B.Δθ * (2 * e / B.Δθ) / 2) + _ < _ at h4
  rwa [h5] at h4

/-- The first-best payoff with the efficient type is nonnegative. -/
theorem low_value_nonneg : 0 ≤ B.S B.qL - B.θL * B.qL := by
  have := B.qL_spec.2 0 le_rfl
  simpa [B.surplus.zero] using this

/-- An upper bound for the payoff when the inefficient type's output is at most `2 e/Δθ`. -/
theorem small_output_bound (hG : Noise G e) (hs : SmallNoise B e) {U₁ U₂ x y : ℝ} (hx : 0 ≤ x)
    (h1 : -e ≤ U₁) (h2 : -e ≤ U₂) (hy : 0 ≤ y) (hy2 : B.Δθ * y ≤ 2 * e) :
    B.ν * (G U₁ * (B.S x - B.θL * x - U₁)) + (1 - B.ν) * (G U₂ * (B.S y - B.θH * y - U₂)) <
      B.ν * (B.S B.qL - B.θL * B.qL) + virtualSB B - e := by
  have hD := B.Δθ_pos
  have he := hG.pos
  have hy3 : y ≤ 2 * e / B.Δθ := (le_div_iff₀' hD).2 hy2
  obtain ⟨m1, m2⟩ := high_value_mono hy hy3 hs.1
  have p1 := B.qL_spec.2 x hx
  simp only at p1
  have g : ∀ U a b, 0 ≤ b → a ≤ b → G U * a ≤ b := fun U a b hb hab => by
    obtain ⟨g0, g1⟩ := hG.mem U
    calc G U * a ≤ G U * b := mul_le_mul_of_nonneg_left hab g0
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right g1 hb
      _ = b := one_mul b
  have q1 := mul_le_mul_of_nonneg_left (g U₁ (B.S x - B.θL * x - U₁)
    (B.S B.qL - B.θL * B.qL + e) (by linarith [low_value_nonneg (B := B)]) (by linarith)) B.ν_pos.le
  have q2 := mul_le_mul_of_nonneg_left (g U₂ (B.S y - B.θH * y - U₂)
    (B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ) + e) (by linarith) (by linarith))
    B.one_sub_ν_pos.le
  have := hs.2
  linarith

/-- Restricting the reduced objective: rents outside `[-e, e]` and the lower bound given by the
contract with `U_i = e`, `q_i = q̄SB`. -/
theorem reduced_at_e (hG : Noise G e) : randomReduced B G e B.qSB =
    B.ν * (B.S B.qL - B.θL * B.qL) + virtualSB B - e := by
  unfold randomReduced virtualSB
  rw [hG.high e le_rfl]; ring

/-- A maximiser of the reduced objective over rents in `[-e, e]` and outputs `q ≥ 0`. -/
def RandomMax (B : BasicModel) (G : ℝ → ℝ) (e U q : ℝ) : Prop :=
  ((-e ≤ U ∧ U ≤ e) ∧ 0 ≤ q) ∧ ∀ U' q', -e ≤ U' → U' ≤ e → 0 ≤ q' →
    randomReduced B G U' q' ≤ randomReduced B G U q

theorem randomMax_exists (hG : Noise G e) : ∃ U q, RandomMax B G e U q := by
  have hn := B.one_sub_ν_pos
  have hD := B.Δθ_pos
  have hc : ContinuousOn (fun p : ℝ × ℝ => randomReduced B G p.1 p.2)
      (Set.Icc (-e) e ×ˢ Set.Icc 0 B.qH) := by
    unfold randomReduced
    have h1 : ContinuousOn (fun p : ℝ × ℝ => B.S p.2) (Set.Icc (-e) e ×ˢ Set.Icc 0 B.qH) :=
      B.surplus.concaveFn.cont.comp continuousOn_snd fun p hp => hp.2.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => G p.1) (Set.Icc (-e) e ×ˢ Set.Icc 0 B.qH) :=
      (hG.cont.comp continuous_fst).continuousOn
    refine ContinuousOn.add (by fun_prop) (continuousOn_const.mul (h2.mul ((h1.sub ?_).sub ?_)))
    · fun_prop
    · fun_prop
  obtain ⟨⟨U, q⟩, ⟨hU, hq⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(e, 0), ⟨by linarith [hG.pos], le_rfl⟩, le_rfl, B.qH_nonneg⟩ hc
  refine ⟨U, q, ⟨hU, hq.1⟩, fun U' q' h1 h2 h3 => ?_⟩
  have h4 : randomReduced B G U' q' ≤ randomReduced B G U' (min q' B.qH) := by
    rcases le_total q' B.qH with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have a := B.qH_spec.2 q' h3
      simp only at a
      have b := mul_le_mul_of_nonneg_left h (mul_pos B.ν_pos hD).le
      have c := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_right a U') (hG.mem U').1) hn.le
      unfold randomReduced; linarith
  exact h4.trans (hmax (a := (U', min q' B.qH)) ⟨⟨h1, h2⟩, le_min h3 B.qH_nonneg, min_le_right _ _⟩)

/-- Properties of a maximiser for small noise: the efficient type's rent exceeds `e`, the
inefficient type participates with positive probability, produces, and leaves a positive surplus. -/
theorem randomMax_facts (hG : Noise G e) (hs : SmallNoise B e) {U q : ℝ}
    (h : RandomMax B G e U q) : e < U + B.Δθ * q ∧ 0 < q ∧ 0 < G U ∧ -e < U ∧ q ≤ B.qSB ∧
      virtualSB B - e + B.ν * e ≤ (1 - B.ν) * (B.S q - B.θH * q - U) := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have he := hG.pos
  have hv := h4 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  rw [reduced_at_e hG] at hv
  have a1 : e < U + B.Δθ * q := by
    by_contra hc
    rw [not_lt] at hc
    have b := small_output_bound (U₁ := e) hG hs B.qL_nonneg (by linarith) h1 h3 (by linarith)
    rw [hG.high e le_rfl] at b
    have c : randomReduced B G U q ≤ B.ν * (B.S B.qL - B.θL * B.qL - U) +
        (1 - B.ν) * (G U * (B.S q - B.θH * q - U)) := by
      have := mul_nonneg hν.le (mul_nonneg hD.le h3)
      unfold randomReduced; linarith
    obtain ⟨m1, m2⟩ := high_value_mono h3 ((le_div_iff₀' hD).2 (by linarith : B.Δθ * q ≤
      2 * e)) hs.1
    have g : G U * (B.S q - B.θH * q - U) ≤ B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ) + e := by
      obtain ⟨g0, g1⟩ := hG.mem U
      calc _ ≤ G U * (B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ) + e) :=
            mul_le_mul_of_nonneg_left (by linarith) g0
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right g1 (by linarith)
        _ = _ := one_mul _
    have g' := mul_le_mul_of_nonneg_left g hn.le
    have g2 := mul_le_mul_of_nonneg_left h1 hν.le
    have := hs.2
    linarith
  have a2 : 0 < q := by
    by_contra hc
    have : q = 0 := le_antisymm (not_lt.1 hc) h3
    rw [this] at a1; linarith
  have a3 : virtualSB B - e + B.ν * e ≤ (1 - B.ν) * (G U * (B.S q - B.θH * q - U)) := by
    have := mul_le_mul_of_nonneg_left a1.le hν.le
    unfold randomReduced at hv
    linarith
  have hVe : 0 < virtualSB B - e + B.ν * e := by
    have := hs.2
    have := mul_nonneg hn.le (high_value_mono (B := B) (by positivity) le_rfl hs.1).2
    have := mul_pos hν he
    linarith
  have a4 : 0 < G U := by
    refine lt_of_le_of_ne (hG.mem U).1 fun h0 => ?_
    rw [← h0, zero_mul, mul_zero] at a3
    linarith
  have a5 : 0 < B.S q - B.θH * q - U := by
    have := (mul_pos_iff_of_pos_left hn).1 (hVe.trans_le a3)
    exact (mul_pos_iff_of_pos_left a4).1 this
  refine ⟨a1, a2, a4, ?_, ?_, a3.trans (mul_le_mul_of_nonneg_left ?_ hn.le)⟩
  · refine lt_of_le_of_ne h1 fun h0 => ?_
    rw [hG.low U h0.ge] at a4
    exact lt_irrefl _ a4
  · by_contra hc
    rw [not_le] at hc
    have b1 := h4 U B.qSB h1 h2 B.qSB_nonneg
    have b2 := virtual_strict (B := B) h3 hc.ne'
    unfold virtualSB at b2
    unfold randomReduced at b1
    obtain ⟨g0, g1⟩ := hG.mem U
    have b3 := mul_lt_mul_of_pos_left b2 a4
    have b4 := mul_le_mul_of_nonneg_right g1
      (mul_nonneg hν.le (mul_nonneg hD.le (sub_nonneg.2 hc.le)))
    linarith
  · exact mul_le_of_le_one_left a5.le (hG.mem U).2

/-- **Proposition 3.3, complete characterisation** (Laffont-Martimort, pp. 122-123). For small noise
a contract is optimal among all contracts with nonnegative outputs satisfying (3.71) and (3.72) iff
the efficient type's output is first best, his incentive constraint binds, and `(U_i, q_i)`
maximises the reduced objective. Both types' participation decisions are taken into account. -/
theorem proposition_3_3_optimal_iff (hG : Noise G e) (hs : SmallNoise B e) {K : RentContract ℝ} :
    IsBest (RandomFeasible B) (randomPayoff B G) K ↔
      K.qe = B.qL ∧ K.Ue = K.Ui + B.Δθ * K.qi ∧ RandomMax B G e K.Ui K.qi := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have he := hG.pos
  obtain ⟨U, q, hM⟩ := randomMax_exists (B := B) hG
  -- contracts built from a maximiser
  have cand : ∀ U q, RandomMax B G e U q →
      RandomFeasible B ⟨U + B.Δθ * q, B.qL, U, q⟩ ∧
        randomPayoff B G ⟨U + B.Δθ * q, B.qL, U, q⟩ = randomReduced B G U q := by
    intro U q hM
    obtain ⟨a1, a2, -, -, a5, -⟩ := randomMax_facts hG hs hM
    have hql : q ≤ B.qL := a5.trans ((conc_anti B.surplus.concaveFn B.θH_lt_cV.le B.qH_spec
      B.qSB_spec).trans BasicModel.claim_2_firstBest_order.1)
    refine ⟨⟨⟨B.qL_nonneg, a2.le⟩, le_rfl, ?_⟩, ?_⟩
    · simp only; linarith [mul_le_mul_of_nonneg_left hql hD.le]
    · simp only [randomPayoff, randomReduced]
      rw [hG.high _ a1.le]; ring
  have hv : B.ν * (B.S B.qL - B.θL * B.qL) + virtualSB B - e ≤ randomReduced B G U q := by
    rw [← reduced_at_e hG]; exact hM.2 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  -- the payoff of an arbitrary feasible contract
  have key : ∀ K, RandomFeasible B K → randomPayoff B G K ≤ randomReduced B G U q ∧
      (randomReduced B G U q ≤ randomPayoff B G K →
        K.qe = B.qL ∧ K.Ue = K.Ui + B.Δθ * K.qi ∧ RandomMax B G e K.Ui K.qi) := by
    rintro ⟨Ue, x, Ui, y⟩ ⟨⟨h1, h2⟩, h3, -⟩
    simp only at h1 h2 h3
    have hy := mul_nonneg hD.le h2
    simp only [randomPayoff]
    rcases le_or_gt Ue e with hle | hgt
    · -- the efficient type may refuse
      have hlt : B.ν * (G Ue * (B.S x - B.θL * x - Ue)) +
          (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) < randomReduced B G U q := by
        refine lt_of_lt_of_le ?_ hv
        have z : ∀ V, V ≤ -e → G V = 0 := hG.low
        have hb0 := small_output_bound hG hs h1 le_rfl le_rfl le_rfl (by linarith : B.Δθ * 0 ≤
          2 * e)
        rcases le_or_gt Ui (-e) with h5 | h5
        · rw [z Ui h5]
          rcases le_or_gt Ue (-e) with h6 | h6
          · rw [z Ue h6]
            rw [z (-e) le_rfl] at hb0
            simpa using hb0
          · have := small_output_bound (U₂ := -e) hG hs h1 h6.le le_rfl le_rfl
              (by linarith : B.Δθ * 0 ≤ 2 * e)
            rw [z (-e) le_rfl] at this
            simpa using this
        · exact small_output_bound hG hs h1 (by linarith) h5.le h2 (by linarith)
      exact ⟨hlt.le, fun h => absurd h (not_le.2 hlt)⟩
    · rw [hG.high Ue hgt.le, one_mul]
      have p1 := B.qL_spec.2 x h1
      simp only at p1
      have p2 := mul_le_mul_of_nonneg_left p1 hν.le
      have p3 := mul_le_mul_of_nonneg_left h3 hν.le
      have r1 : B.ν * (B.S x - B.θL * x - Ue) + (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) ≤
          randomReduced B G Ui y := by unfold randomReduced; linarith
      have concl : randomReduced B G Ui y ≤ randomReduced B G U q →
          (-e ≤ Ui ∧ Ui ≤ e ∨ randomReduced B G Ui y < randomReduced B G U q) →
          B.ν * (B.S x - B.θL * x - Ue) + (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) ≤
            randomReduced B G U q ∧
          (randomReduced B G U q ≤ B.ν * (B.S x - B.θL * x - Ue) +
            (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) →
            x = B.qL ∧ Ue = Ui + B.Δθ * y ∧ RandomMax B G e Ui y) := by
        intro c1 c2
        refine ⟨r1.trans c1, fun hge => ?_⟩
        rcases c2 with c2 | c2
        · have c3 : randomReduced B G U q ≤ randomReduced B G Ui y := hge.trans r1
          unfold randomReduced at hge c1 c3
          have d1 : x = B.qL := by
            by_contra hne
            have := mul_lt_mul_of_pos_left
              (conc_strict B.surplus.concaveFn B.qL_spec h1 hne) hν
            linarith
          have d2 : Ue = Ui + B.Δθ * y := by
            refine le_antisymm (le_of_mul_le_mul_left ?_ hν) h3
            linarith
          refine ⟨d1, d2, ⟨c2, h2⟩, fun U' q' k1 k2 k3 => (hM.2 U' q' k1 k2 k3).trans ?_⟩
          unfold randomReduced; exact c3
        · linarith
      rcases lt_or_ge Ui (-e) with h5 | h5
      · -- the inefficient type never accepts
        have hlt : B.ν * (B.S x - B.θL * x - Ue) + (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) <
            randomReduced B G U q := by
          refine lt_of_lt_of_le ?_ hv
          have := small_output_bound (U₂ := -e) hG hs h1 (by linarith : -e ≤ e) le_rfl le_rfl
            (by linarith : B.Δθ * 0 ≤ 2 * e)
          rw [hG.low (-e) le_rfl, hG.high e le_rfl] at this
          rw [hG.low Ui h5.le]
          have := mul_lt_mul_of_pos_left hgt hν
          linarith
        exact ⟨hlt.le, fun h => absurd h (not_le.2 hlt)⟩
      · rcases le_or_gt Ui e with h6 | h6
        · exact concl (hM.2 Ui y h5 h6 h2) (Or.inl ⟨h5, h6⟩)
        · have hlt : randomReduced B G Ui y < randomReduced B G U q := by
            refine lt_of_lt_of_le ?_ (hM.2 e y (by linarith) le_rfl h2)
            unfold randomReduced
            rw [hG.high Ui h6.le, hG.high e le_rfl]
            linarith
          exact concl hlt.le (Or.inr hlt)
  constructor
  · intro h
    have := h.2 _ (cand U q hM).1
    rw [(cand U q hM).2] at this
    exact (key K h.1).2 this
  · obtain ⟨Ue, x, Ui, y⟩ := K
    simp only
    rintro ⟨rfl, rfl, h3⟩
    refine ⟨(cand Ui y h3).1, fun K' hK' => ?_⟩
    rw [(cand Ui y h3).2]
    exact (key K' hK').1.trans (h3.2 U q hM.1.1.1 hM.1.1.2 hM.1.2)

/-- For small noise an optimal contract exists. -/
theorem proposition_3_3_exists (hG : Noise G e) (hs : SmallNoise B e) :
    ∃ K, IsBest (RandomFeasible B) (randomPayoff B G) K := by
  obtain ⟨U, q, hM⟩ := randomMax_exists (B := B) hG
  exact ⟨⟨U + B.Δθ * q, B.qL, U, q⟩, (proposition_3_3_optimal_iff hG hs).2 ⟨rfl, rfl, hM⟩⟩

/-- **Proposition 3.3** (Laffont-Martimort, pp. 122-123), corrected. For small noise, at every
optimal contract: the efficient type accepts for sure and his output is first best; (3.71) binds;
(3.73) holds, so that the output is at most `q̄SB`, and below it if the inefficient type
participates with probability less than one; and **if** `U_i < e` and `G` has the density `g > 0` at
`U_i`, then (3.74) holds. -/
theorem proposition_3_3 (hG : Noise G e) (hs : SmallNoise B e) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) :
    (G K.Ue = 1 ∧ K.qe = B.qL) ∧ K.Ue = K.Ui + B.Δθ * K.qi ∧
    (0 < G K.Ui ∧ 0 < K.qi ∧
      B.S' K.qi = B.θH + B.ν * B.Δθ / ((1 - B.ν) * G K.Ui)) ∧
    (K.qi ≤ B.qSB ∧ (G K.Ui < 1 → K.qi < B.qSB)) ∧ (-e < K.Ui ∧ K.Ui ≤ e) ∧
    ∀ g, 0 < g → K.Ui < e → HasDerivAt G g K.Ui →
      B.S K.qi - B.θH * K.qi = K.Ui + (B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * g) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  obtain ⟨h1, h2, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := randomMax_facts hG hs hM
  obtain ⟨Ue, x, U, q⟩ := K
  simp only at *
  have hfoc : OutputMax (fun x => B.S x - (B.θH + B.ν * B.Δθ / ((1 - B.ν) * G U)) * x) q := by
    refine ⟨a2.le, fun y hy => ?_⟩
    have := hM.2 U y hM.1.1.1 hM.1.1.2 hy
    unfold randomReduced at this
    refine le_of_mul_le_mul_left ?_ (mul_pos hn a3)
    have e1 : ∀ z, (1 - B.ν) * G U * (B.S z - (B.θH + B.ν * B.Δθ / ((1 - B.ν) * G U)) * z) =
        (1 - B.ν) * (G U * (B.S z - B.θH * z)) - B.ν * (B.Δθ * z) := by
      intro z; field_simp; ring
    simp only
    rw [e1, e1]; linarith
  refine ⟨⟨hG.high _ (by rw [h2]; exact a1.le), h1⟩, h2,
    ⟨a3, a2, (conc_iff_foc B.surplus.concaveFn a2).1 hfoc⟩, ⟨a5, fun hlt => ?_⟩,
    ⟨a4, hM.1.1.2⟩, fun g hg hlt hd => ?_⟩
  · refine conc_strictAnti B.surplus.concaveFn ?_ B.qSB_spec hfoc (a2.trans_le a5)
    unfold BasicModel.cV
    rw [div_mul_eq_mul_div, add_lt_add_iff_left, div_lt_div_iff_of_pos_left (by positivity) hn
      (by positivity)]
    nlinarith
  · have hl : IsLocalMax (fun V => randomReduced B G V q) U := by
      filter_upwards [Ioo_mem_nhds a4 hlt] with V hV using hM.2 V q hV.1.le hV.2.le a2.le
    have hd1 : HasDerivAt (fun V => randomReduced B G V q)
        (B.ν * -1 + (1 - B.ν) * (g * (B.S q - B.θH * q - U) + G U * -1)) U := by
      have d1 : HasDerivAt (fun V => B.S B.qL - B.θL * B.qL - V - B.Δθ * q) (-1) U :=
        ((hasDerivAt_id' U).const_sub _).sub_const _
      have d2 : HasDerivAt (fun V => B.S q - B.θH * q - V) (-1) U := (hasDerivAt_id' U).const_sub _
      exact (d1.const_mul B.ν).add ((hd.mul d2).const_mul (1 - B.ν))
    have e1 := hl.hasDerivAt_eq_zero hd1
    have : (B.ν + (1 - B.ν) * G U) / ((1 - B.ν) * g) = B.S q - B.θH * q - U := by
      rw [div_eq_iff (by positivity)]; linarith
    rw [this]; ring

/-- **p. 123** (Laffont-Martimort). Conditionally on trade the probability of an efficient agent is
`ν/(ν + (1 - ν) G(U_i))`, which is *larger* than `ν` when `G(U_i) < 1`. The book says "less likely".
-/
theorem claim_3_posterior {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : B.ν < B.ν / (B.ν + (1 - B.ν) * p) :=
  by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hν (mul_pos hn (sub_pos.2 h1))]

/-- **Convergence to the second best** (Laffont-Martimort, p. 123). As the support `[-e, e]` of the
random reservation utility shrinks to 0, the inefficient type's rent and output at every optimal
contract converge to `0` and `q̄SB`, uniformly in the distribution. -/
theorem claim_3_random_limit (hq : 0 < B.qSB) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀, 0 < e₀ ∧ ∀ e, e < e₀ → ∀ G, Noise G e →
      ∀ K, IsBest (RandomFeasible B) (randomPayoff B G) K → |K.qi - B.qSB| < ε ∧ |K.Ui| < ε := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  obtain ⟨-, e₁, he₁, hs⟩ := claim_3_small_noise hq
  obtain ⟨γ, hγ, H⟩ : ∃ γ, 0 < γ ∧ ∀ q, 0 ≤ q → q ≤ B.qSB →
      virtualSB B - γ < (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) → B.qSB - ε < q := by
    by_cases h : B.qSB - ε < 0
    · exact ⟨1, one_pos, fun q h0 _ _ => h.trans_le h0⟩
    · rw [not_lt] at h
      have h1 := virtual_strict (B := B) h (by linarith)
      refine ⟨virtualSB B - ((1 - B.ν) * (B.S (B.qSB - ε) - B.θH * (B.qSB - ε)) -
        B.ν * (B.Δθ * (B.qSB - ε))), sub_pos.2 h1, fun q h0 h2 h3 => ?_⟩
      by_contra hc
      rw [not_lt] at hc
      have hm := conc_strictMonoOn B.surplus.concaveFn (c := B.cV) (T := B.qSB) fun z z0 hz =>
        conc_deriv_gt B.surplus.concaveFn B.qSB_spec z0 hz
      have h4 := mul_le_mul_of_nonneg_left
        (hm.monotoneOn ⟨h0, h2⟩ ⟨h, by linarith⟩ hc) hn.le
      have e1 : ∀ q, (1 - B.ν) * (B.S q - B.cV * q) =
          (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) := by
        intro q; unfold BasicModel.cV; field_simp; ring
      rw [e1, e1] at h4
      linarith
  refine ⟨min e₁ (min (γ / 2) ε), lt_min he₁ (lt_min (half_pos hγ) hε), fun e hlt G hG K hK => ?_⟩
  have he := hG.pos
  have l1 := hlt.trans_le (min_le_left _ _)
  have l2 := (hlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have l3 := (hlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hsm := hs e he l1
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hsm).1 hK
  obtain ⟨-, a2, a3, a4, a5, a6⟩ := randomMax_facts hG hsm hM
  have hv := hM.2 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  rw [reduced_at_e hG] at hv
  have hpos : 0 ≤ B.S K.qi - B.θH * K.qi - K.Ui := by
    have h1 := hsm.2
    have h2 := mul_nonneg hn.le (high_value_mono (B := B) (by positivity) le_rfl hsm.1).2
    have h3 := mul_pos hν he
    exact ((mul_pos_iff_of_pos_left hn).1 (lt_of_lt_of_le (by linarith) a6)).le
  have h5 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpos (hG.mem K.Ui).2) hn.le
  unfold randomReduced at hv
  have h6 := H K.qi a2.le a5 (by linarith)
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, ?_⟩⟩
  exact hM.1.1.2.trans_lt l3

/-- **The corner solution.** If `G` is linear between `-e` and `e` (a uniform distribution) and
`3 e < virtualSB B`, then at every optimal contract the inefficient type gets the rent `e`, accepts
with probability one, and produces `q̄SB`. -/
theorem claim_3_uniform_corner (hG : Noise G e) (hu : ∀ x, -e < x → x < e → G x = (x + e) / (2 * e))
    (hs : SmallNoise B e) (h3 : 3 * e < virtualSB B) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) :
    K.Ui = e ∧ G K.Ui = 1 ∧ K.qi = B.qSB := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, a3, a4, a5, a6⟩ := randomMax_facts hG hs hM
  have hU : K.Ui = e := by
    by_contra hne
    have hlt : K.Ui < e := lt_of_le_of_ne hM.1.1.2 hne
    have hd : HasDerivAt G (1 / (2 * e)) K.Ui := by
      have : HasDerivAt (fun x : ℝ => (x + e) / (2 * e)) (1 / (2 * e)) K.Ui :=
        ((hasDerivAt_id' K.Ui).add_const e).div_const _
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds a4 hlt] with x hx using hu x hx.1 hx.2
    have h := (proposition_3_3 hG hs hK).2.2.2.2.2 _ (by positivity) hlt hd
    have h1 : B.S K.qi - B.θH * K.qi - K.Ui =
        (B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * (1 / (2 * e))) := by linarith
    rw [h1] at a6
    have h2 : (1 - B.ν) * ((B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * (1 / (2 * e)))) =
        2 * e * (B.ν + (1 - B.ν) * G K.Ui) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left (hG.mem K.Ui).2 (mul_pos he hn).le
    have := mul_pos hν he
    rw [h2] at a6
    linarith
  have hG1 : G K.Ui = 1 := by rw [hU]; exact hG.high e le_rfl
  refine ⟨hU, hG1, ?_⟩
  by_contra hne
  have h1 := hM.2 K.Ui B.qSB hM.1.1.1 hM.1.1.2 B.qSB_nonneg
  have h2 := virtual_strict (B := B) a2.le hne
  unfold virtualSB at h2
  unfold randomReduced at h1
  rw [hG1] at h1
  linarith

/-- **When some inefficient agents do not participate** (Laffont-Martimort, p. 123), with the
corrected sign. If `G` has the (left) density `g > 0` at `e` and
`S(q̄SB) - θ̄ q̄SB < e + 1/((1 - ν) g)`, then `U_i < e` at every optimal contract. The book has the
opposite inequality. -/
theorem claim_3_participation_lt_one (hG : Noise G e) (hs : SmallNoise B e) {g : ℝ} (hg : 0 < g)
    (hd : HasDerivWithinAt G g (Set.Iio e) e)
    (h : B.S B.qSB - B.θH * B.qSB < e + 1 / ((1 - B.ν) * g)) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) : K.Ui < e := by
  have hn := B.one_sub_ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, -, -, -, -⟩ := randomMax_facts hG hs hM
  refine lt_of_le_of_ne hM.1.1.2 fun hU => ?_
  have hG1 : G e = 1 := hG.high e le_rfl
  have hq : K.qi = B.qSB := by
    by_contra hne
    have h1 := hM.2 K.Ui B.qSB hM.1.1.1 hM.1.1.2 B.qSB_nonneg
    have h2 := virtual_strict (B := B) a2.le hne
    unfold virtualSB at h2
    unfold randomReduced at h1
    rw [hU, hG1] at h1
    linarith
  have hd1 : HasDerivWithinAt (fun V => randomReduced B G V B.qSB)
      (B.ν * -1 + (1 - B.ν) * (g * (B.S B.qSB - B.θH * B.qSB - e) + G e * -1)) (Set.Iio e) e := by
    have d1 : HasDerivAt (fun V => B.S B.qL - B.θL * B.qL - V - B.Δθ * B.qSB) (-1) e :=
      ((hasDerivAt_id' e).const_sub _).sub_const _
    have d2 : HasDerivAt (fun V => B.S B.qSB - B.θH * B.qSB - V) (-1) e :=
      (hasDerivAt_id' e).const_sub _
    exact (d1.hasDerivWithinAt.const_mul B.ν).add
      ((hd.mul d2.hasDerivWithinAt).const_mul (1 - B.ν))
  have hneg : B.ν * -1 + (1 - B.ν) * (g * (B.S B.qSB - B.θH * B.qSB - e) + G e * -1) < 0 := by
    have h2 : (B.S B.qSB - B.θH * B.qSB - e) * ((1 - B.ν) * g) < 1 := by
      rw [← lt_div_iff₀ (by positivity)]; linarith
    rw [hG1]; linarith
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd1
  rw [Set.sdiff_singleton_eq_self (by simp)] at h1
  obtain ⟨x, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hneg)).and
    (Ioo_mem_nhdsLT (show -e < e by linarith))).exists
  rw [slope_def_field] at h3
  have h5 := hM.2 x B.qSB h4.1.le h4.2.le B.qSB_nonneg
  rw [hU, hq] at h5
  exact absurd h3 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [h4.2])))

/-- If the density of the reservation utility vanishes at the upper end `e` of its support, the rent
`U_i` is interior, `U_i < e`, at every optimal contract. -/
theorem claim_3_interior_rent (hG : Noise G e) (hs : SmallNoise B e) (hd : HasDerivAt G 0 e)
    {K : RentContract ℝ} (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) : K.Ui < e := by
  have hn := B.one_sub_ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  refine lt_of_le_of_ne hM.1.1.2 fun hU => ?_
  have hd1 : HasDerivAt (fun V => randomReduced B G V K.qi)
      (B.ν * -1 + (1 - B.ν) * (0 * (B.S K.qi - B.θH * K.qi - e) + G e * -1)) e := by
    have d1 : HasDerivAt (fun V => B.S B.qL - B.θL * B.qL - V - B.Δθ * K.qi) (-1) e :=
      ((hasDerivAt_id' e).const_sub _).sub_const _
    have d2 : HasDerivAt (fun V => B.S K.qi - B.θH * K.qi - V) (-1) e :=
      (hasDerivAt_id' e).const_sub _
    exact (d1.const_mul B.ν).add ((hd.mul d2).const_mul (1 - B.ν))
  have hneg : B.ν * -1 + (1 - B.ν) * (0 * (B.S K.qi - B.θH * K.qi - e) + G e * -1) < 0 := by
    rw [hG.high e le_rfl]; linarith
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
    (nhdsWithin_mono (s := Set.Iio e) _ fun y hy => ne_of_lt hy)
  obtain ⟨x, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hneg)).and
    (Ioo_mem_nhdsLT (show -e < e by linarith))).exists
  rw [slope_def_field] at h3
  have h5 := hM.2 x K.qi h4.1.le h4.2.le hM.1.2
  rw [hU] at h5
  exact absurd h3 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [h4.2])))

/-- **"A strictly positive rent"** (Laffont-Martimort, p. 123), with sufficient conditions: if
`G(0) ≤ 1/2` and `4 e < virtualSB B`, the inefficient type's rent is positive at every optimal
contract. -/
theorem claim_3_positive_rent (hG : Noise G e) (hs : SmallNoise B e) (h0 : G 0 ≤ 1 / 2)
    (h4 : 4 * e < virtualSB B) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) : 0 < K.Ui := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, -, a4, -, a6⟩ := randomMax_facts hG hs hM
  by_contra hc
  rw [not_lt] at hc
  have hv := hM.2 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  rw [reduced_at_e hG] at hv
  have hp : 0 ≤ B.S K.qi - B.θH * K.qi - K.Ui := by
    refine (mul_nonneg_iff_of_pos_left hn).1 (le_trans ?_ a6)
    have := mul_pos hν he
    linarith
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((hG.mono hc).trans h0) hp) hn.le
  have h2 := virtual_le (B := B) a2.le
  have h3 := mul_nonneg hν.le (mul_nonneg B.Δθ_pos.le a2.le)
  have h5 := mul_lt_mul_of_pos_left a4 hν
  have h6 := mul_lt_mul_of_pos_left a4 hn
  unfold randomReduced at hv
  linarith

/-- The distribution function that is linear between `a` and `b`. -/
noncomputable def rampCdf (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

theorem rampCdf_high {a b x : ℝ} (h2 : a < b) (hx : b ≤ x) : rampCdf a b x = 1 := by
  unfold rampCdf
  rw [min_eq_left ((one_le_div (sub_pos.2 h2)).2 (by linarith)), max_eq_right zero_le_one]

theorem rampCdf_noise {a b e : ℝ} (h1 : -e ≤ a) (h2 : a < b) (h3 : b ≤
  e) : Noise (rampCdf a b) e := by
  have hd : 0 < b - a := sub_pos.2 h2
  refine ⟨by linarith, fun x y hxy => ?_, by unfold rampCdf; fun_prop, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact max_le_max_left _ (min_le_min_left _
      ((div_le_div_iff_of_pos_right hd).2 (sub_le_sub_right hxy a)))
  · exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  · exact rampCdf_high h2 (h3.trans hx)

theorem rampCdf_mid {a b x : ℝ} (h1 : a < x) (h2 : x < b) : rampCdf a b x = (x - a) / (b - a) := by
  have hd : 0 < b - a := by linarith
  unfold rampCdf
  rw [min_eq_right ((div_le_one hd).2 (by linarith)),
    max_eq_right (div_nonneg (by linarith) hd.le)]

/-- The example used below: `S(q) = 2√q`, costs 1 and 2, `ν = 1/2`, `e = 1/100`. -/
theorem random_example : let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    B.qSB = 1 / 9 ∧ virtualSB B = 1 / 6 ∧ SmallNoise B (1 / 100) := by
  intro B
  have hD : B.Δθ = 1 := by norm_num [B, BasicModel.sqrtModel, BasicModel.Δθ]
  have hS : ∀ q, B.S q = 2 * √q := fun _ => rfl
  have hH : B.θH = 2 := rfl
  have hν : B.ν = 1 / 2 := rfl
  have hq : B.qSB = 1 / 9 := by
    refine conc_eq_of_foc B.surplus.concaveFn (by norm_num) ?_
    change 1 / √(1 / 9) = B.cV
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold BasicModel.cV; rw [hD, hH, hν]; norm_num
  have hqH : B.qH = 1 / 4 := by
    refine conc_eq_of_foc B.surplus.concaveFn (by norm_num) ?_
    change 1 / √(1 / 4) = 2
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hV : virtualSB B = 1 / 6 := by
    unfold virtualSB
    rw [hq, hS, hH, hν, hD, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hq, hV, ?_, ?_⟩
  · rw [hD, hqH]; norm_num
  · rw [hV, hD, hS, hH, hν]
    have : √(2 * (1 / 100) / 1) ≤ 3 / 20 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    norm_num at this ⊢
    linarith

/-- **Proposition 3.3 as printed is false** (Laffont-Martimort, p. 123). With `S(q) = 2√q`, costs 1
and 2, `ν = 1/2` and a reservation utility uniform on `[-1/100, 1/100]` (density 50), an optimal
contract exists, and at every optimal contract the inefficient type participates with probability
one although `S(q̄SB) - θ̄ q̄SB = 4/9` exceeds `e + 1/((1 - ν) g) = 1/20`; the left-hand side of
(3.74) is `4/9`, its right-hand side `1/20`. -/
theorem proposition_3_3_printed_false : ∃ (B : BasicModel) (G : ℝ → ℝ), Noise G (1 / 100) ∧
    SmallNoise B (1 / 100) ∧ (∀ x, -(1 / 100) < x → x < 1 / 100 → HasDerivAt G 50 x) ∧
    (∃ K, IsBest (RandomFeasible B) (randomPayoff B G) K) ∧
    ∀ K, IsBest (RandomFeasible B) (randomPayoff B G) K → G K.Ui = 1 ∧
      B.S K.qi - B.θH * K.qi = 4 / 9 ∧
      K.Ui + (B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * 50) = 1 / 20 := by
  let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hq, hV, hs⟩ := random_example
  have hG : Noise (rampCdf (-(1 / 100)) (1 / 100)) (1 / 100) :=
    rampCdf_noise le_rfl (by norm_num) le_rfl
  refine ⟨B, _, hG, hs, fun x h1 h2 => ?_, proposition_3_3_exists hG hs, fun K hK => ?_⟩
  · have : HasDerivAt (fun x : ℝ => (x - -(1 / 100)) / (1 / 100 - -(1 / 100))) 50 x :=
      (((hasDerivAt_id' x).sub_const _).div_const _).congr_deriv (by norm_num)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy using rampCdf_mid hy.1 hy.2
  · obtain ⟨c1, c2, c3⟩ := claim_3_uniform_corner hG
      (fun x h1 h2 => by rw [rampCdf_mid h1 h2]; norm_num) hs (by rw [hV]; norm_num) hK
    refine ⟨c2, ?_, ?_⟩
    · rw [c3, hq]
      change 2 * √(1 / 9) - 2 * (1 / 9) = 4 / 9
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · rw [c2, c1]
      change 1 / 100 + (1 / 2 + (1 - 1 / 2) * 1) / ((1 - 1 / 2) * 50) = (1 / 20 : ℝ)
      norm_num

/-- **"`U_i` is strictly positive when `S(q̄) - θ̄ q̄ > 0`" is false** (Laffont-Martimort, p. 123).
In the same model let the reservation utility be uniform on `[-1/100, -1/200]`, a subset of the
allowed interval. At every optimal contract the surplus is positive and the rent `U_i` is negative.
-/
theorem claim_3_positive_rent_printed_false : ∃ (B : BasicModel) (G : ℝ → ℝ), Noise G (1 / 100) ∧
    SmallNoise B (1 / 100) ∧ (∃ K, IsBest (RandomFeasible B) (randomPayoff B G) K) ∧
    ∀ K, IsBest (RandomFeasible B) (randomPayoff B G) K →
      0 < B.S K.qi - B.θH * K.qi ∧ K.Ui < 0 := by
  let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hq, hV, hs⟩ := random_example
  have hG : Noise (rampCdf (-(1 / 100)) (-(1 / 200))) (1 / 100) :=
    rampCdf_noise le_rfl (by norm_num) (by norm_num)
  refine ⟨B, _, hG, hs, proposition_3_3_exists hG hs, fun K hK => ?_⟩
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, -, a4, -, a6⟩ := randomMax_facts hG hs hM
  have hν : B.ν = 1 / 2 := rfl
  constructor
  · change virtualSB B - 1 / 100 + B.ν * (1 / 100) ≤ (1 - B.ν) * _ at a6
    change virtualSB B = _ at hV
    rw [hV, hν] at a6
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have one : ∀ x : ℝ, -(1 / 200) ≤ x → rampCdf (-(1 / 100)) (-(1 / 200)) x = 1 := fun x hx =>
      rampCdf_high (by norm_num) hx
    have h1 := hM.2 (-(1 / 200)) K.qi (by norm_num) (by norm_num) a2.le
    unfold randomReduced at h1
    rw [one _ le_rfl, one _ (by linarith)] at h1
    linarith

/-- Instance for the interior case: a distribution on `[-e, e]` with a density that is positive on
`(-e, e)` and vanishes at `e`. So Proposition 3.3 with (3.74) is not vacuous. -/
theorem claim_3_interior_instance (he : 0 < e) : ∃ G g : ℝ → ℝ, Noise G e ∧ HasDerivAt G 0 e ∧
    ∀ x, -e < x → x < e → 0 < g x ∧ HasDerivAt G (g x) x := by
  let p : ℝ → ℝ := fun x => (x + e) / (2 * e)
  let f : ℝ → ℝ := fun t => 3 * t ^ 2 - 2 * t ^ 3
  have hp : ∀ x, HasDerivAt p (1 / (2 * e)) x := fun x =>
    ((hasDerivAt_id' x).add_const e).div_const _
  have hf : ∀ t, HasDerivAt f (6 * t * (1 - t)) t := fun t => by
    have := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
    exact this.congr_deriv (by push_cast; ring)
  have hp1 : p e = 1 := by simp only [p]; field_simp; ring
  have hp0 : p (-e) = 0 := by simp only [p]; simp
  let G : ℝ → ℝ := fun x => f (max 0 (min 1 (p x)))
  have hmid : ∀ x, -e < x → x < e → G x = f (p x) := by
    intro x h1 h2
    have a1 : 0 ≤ p x := div_nonneg (by linarith) (by linarith)
    have a2 : p x ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    simp only [G]; rw [min_eq_right a2, max_eq_right a1]
  have hhigh : ∀ x, e ≤ x → G x = 1 := by
    intro x hx
    have : 1 ≤ p x := (one_le_div (by linarith)).2 (by linarith)
    simp only [G]; rw [min_eq_left this, max_eq_right zero_le_one]; simp only [f]; norm_num
  have hlow : ∀ x, x ≤ -e → G x = 0 := by
    intro x hx
    have : p x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [G]; rw [max_eq_left ((min_le_right _ _).trans this)]; simp only [f]; norm_num
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hf t).deriv]
    exact mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨G, fun x => 6 * p x * (1 - p x) * (1 / (2 * e)), ⟨he, fun x y hxy => ?_, ?_, hlow, hhigh⟩,
    ?_, fun x h1 h2 => ⟨?_, ?_⟩⟩
  · have a : p x ≤ p y := (div_le_div_iff_of_pos_right (by linarith)).2 (by linarith)
    exact hmono ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      (max_le_max_left _ (min_le_min_left _ a))
  · simp only [G, f, p]; fun_prop
  · have h1 : HasDerivWithinAt G 0 (Set.Iic e) e := by
      have h2 := (hf (p e)).comp e (hp e)
      rw [hp1] at h2
      have h3 : HasDerivAt (f ∘ p) 0 e := h2.congr_deriv (by ring)
      refine h3.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (show -e < e by linarith))] with x hx hx2
        rcases (show x ≤ e from hx).lt_or_eq with h | h
        · exact hmid x hx2 h
        · rw [h, hhigh e le_rfl, Function.comp_apply, hp1]; simp only [f]; norm_num
      · rw [hhigh e le_rfl, Function.comp_apply, hp1]; simp only [f]; norm_num
    have h4 : HasDerivWithinAt G 0 (Set.Ici e) e :=
      (hasDerivWithinAt_const e _ (1 : ℝ)).congr (fun x hx => hhigh x hx) (hhigh e le_rfl)
    have := h1.union h4
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have a1 : 0 < p x := div_pos (by linarith) (by linarith)
    have a2 : p x < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have a3 : 0 < 1 - p x := sub_pos.2 a2
    positivity
  · refine ((hf (p x)).comp x (hp x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy using hmid y hy.1 hy.2

end Incentives.ParticipationConstraints
