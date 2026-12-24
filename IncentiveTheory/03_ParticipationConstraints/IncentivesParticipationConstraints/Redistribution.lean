/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.RiskAverseAgent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Redistribution under adverse selection: Proposition 3.7

Laffont and Martimort, Section 3.8 (pp. 135-138). A government maximises `ν G(U) + (1 - ν) G(Ū)` for
a strictly increasing and strictly concave `G`, subject to the budget constraint (3.109) with a
fixed spending `g` (footnote 11), and under asymmetric information to (3.112) and (3.113).

* `claim_3_redistribution_firstBest`: (3.110), (3.111); `claim_3_redistribution_violated`: the first
  best violates (3.112).
* `proposition_3_7`: existence and uniqueness of the second best, `q = q*`, `0 < q̄ < q̄*`, both
  (3.109) and (3.112) bind, (3.113) is slack, the wedge `U > Ū`, and (3.119).
* `equation_3_114`: the multipliers (3.114)-(3.118), both positive.
* `equation_3_120`: the approximation for small `Δθ`, as a limit:
  `(S'(q̄) - θ̄)/Δθ² → -ν (G''(U*)/G'(U*)) q̄*` along any sequence of economies with `Δθ → 0`.

`G` has the normalisation `G(0) = 0` of `UtilityFn`, which does not matter. The assumption `q̄* > 0`
is needed for a distortion. Correction: on p. 137, "`Ū > U` is necessary to satisfy (3.112)" should
read `U > Ū`. In (3.120) the output on the right-hand side is replaced by its limit `q̄*`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open scoped Topology

/-- The production surplus net of the fixed spending, the left-hand side of (3.109) minus `g`. -/
def netProduct (B : BasicModel) (g qe qi : ℝ) : ℝ :=
  B.ν * (B.S qe - B.θL * qe) + (1 - B.ν) * (B.S qi - B.θH * qi) - g

/-- Nonnegative outputs and the budget constraint (3.109). -/
def BudgetFeasible (B : BasicModel) (g : ℝ) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ B.ν * K.Ue + (1 - B.ν) * K.Ui ≤ netProduct B g K.qe K.qi

/-- (3.109) together with the incentive constraints (3.112), (3.113). -/
def RedistributionFeasible (B : BasicModel) (g : ℝ) (K : RentContract ℝ) : Prop :=
  BudgetFeasible B g K ∧ B.Δθ * K.qi ≤ K.Ue - K.Ui ∧ -(B.Δθ * K.qe) ≤ K.Ui - K.Ue

/-- The social objective. -/
def socialValue (B : BasicModel) (G : ℝ → ℝ) (K : RentContract ℝ) : ℝ :=
  B.ν * G K.Ue + (1 - B.ν) * G K.Ui

variable {B : BasicModel} {G G' : ℝ → ℝ} {g : ℝ}

/-- (3.108) and (3.109) are the same constraint. -/
theorem equation_3_109 (qe qi te ti : ℝ) :
    B.ν * te + (1 - B.ν) * ti + g ≤ B.ν * B.S qe + (1 - B.ν) * B.S qi ↔
      B.ν * (te - B.θL * qe) + (1 - B.ν) * (ti - B.θH * qi) ≤ netProduct B g qe qi := by
  unfold netProduct
  constructor <;> intro h <;> linarith

theorem netProduct_le {qe qi : ℝ} (h1 : 0 ≤ qe) (h2 : 0 ≤ qi) :
    netProduct B g qe qi ≤ netProduct B g B.qL B.qH ∧
      (netProduct B g qe qi = netProduct B g B.qL B.qH → qe = B.qL ∧ qi = B.qH) := by
  have a := mul_le_mul_of_nonneg_left (B.qL_spec.2 qe h1) B.ν_pos.le
  have b := mul_le_mul_of_nonneg_left (B.qH_spec.2 qi h2) B.one_sub_ν_pos.le
  simp only at a b
  unfold netProduct
  refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
  · by_contra hne
    have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec h1 hne) B.ν_pos
    linarith
  · by_contra hne
    have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec h2 hne)
      B.one_sub_ν_pos
    linarith

/-- **Complete information, (3.110) and (3.111)** (Laffont-Martimort, p. 136). The optimal
redistribution is unique: first-best outputs, and every type gets `U* = E(S(q*) - θ q*) - g`. -/
theorem claim_3_redistribution_firstBest (hG : UtilityFn G G') {K : RentContract ℝ} :
    IsBest (BudgetFeasible B g) (socialValue B G) K ↔
      K = ⟨netProduct B g B.qL B.qH, B.qL, netProduct B g B.qL B.qH, B.qH⟩ := by
  set U := netProduct B g B.qL B.qH with hU
  have hf : BudgetFeasible B g ⟨U, B.qL, U, B.qH⟩ :=
    ⟨⟨B.qL_nonneg, B.qH_nonneg⟩, by simp only; rw [← hU]; linarith⟩
  have hv : socialValue B G ⟨U, B.qL, U, B.qH⟩ = G U := by unfold socialValue; ring
  have bound : ∀ K, BudgetFeasible B g K → socialValue B G K ≤ G U ∧
      (G U ≤ socialValue B G K → K = ⟨U, B.qL, U, B.qH⟩) := by
    rintro ⟨Ue, x, Ui, y⟩ ⟨⟨h1, h2⟩, h3⟩
    simp only at h1 h2 h3
    obtain ⟨n1, n2⟩ := netProduct_le (B := B) (g := g) h1 h2
    have j := hG.jensen B.ν_pos B.ν_lt Ue Ui
    have m := hG.strictMono.monotone (h3.trans n1)
    unfold socialValue
    simp only
    refine ⟨j.1.trans m, fun he => ?_⟩
    have c1 : Ue = Ui := by
      by_contra hne
      exact absurd (he.trans_lt (j.2 hne)) (not_lt.2 m)
    subst c1
    have c2 : U ≤ Ue := hG.strictMono.le_iff_le.1 (by linarith)
    have c3 : netProduct B g x y = U := le_antisymm n1 (by linarith)
    obtain ⟨rfl, rfl⟩ := n2 c3
    have c4 : Ue = U := le_antisymm (by linarith) c2
    rw [c4]
  constructor
  · intro hK
    have := hK.2 _ hf
    rw [hv] at this
    exact (bound K hK.1).2 this
  · rintro rfl
    exact ⟨hf, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩

/-- The first best violates the efficient type's incentive constraint (3.112) if `q̄* > 0`
(Laffont-Martimort, p. 136). -/
theorem claim_3_redistribution_violated (hG : UtilityFn G G') (hH : 0 < B.qH) {K : RentContract ℝ}
    (hK : IsBest (BudgetFeasible B g) (socialValue B G) K) : K.Ue - K.Ui < B.Δθ * K.qi := by
  rw [(claim_3_redistribution_firstBest hG).1 hK]
  simp only
  rw [sub_self]
  exact mul_pos B.Δθ_pos hH

/-- A larger nonnegative spread of utilities with the same mean lowers the objective. -/
theorem spreadUtility_strictAnti (hG : UtilityFn G G') {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) {d e m : ℝ}
    (hd : 0 ≤ d) (hde : d < e) : spreadUtility ν G e m < spreadUtility ν G d m := by
  have hn := sub_pos.2 h1
  have he := sub_pos.2 hde
  have a := mul_lt_mul_of_pos_left (hG.lt_tangent (q := m + (1 - ν) * d) (x := m + (1 - ν) * e)
    (by have := mul_pos hn he; intro h; linarith)) h0
  have b := mul_lt_mul_of_pos_left (hG.lt_tangent (q := m - ν * d) (x := m - ν * e)
    (by have := mul_pos h0 he; intro h; linarith)) hn
  have c : G' (m + (1 - ν) * d) ≤ G' (m - ν * d) := hG.anti.antitone (by linarith)
  have d' := mul_le_mul_of_nonneg_left c (mul_pos (mul_pos h0 hn) he).le
  unfold spreadUtility
  linarith

/-- The value of the inefficient type's output `y` when (3.109) and (3.112) bind and `q = q*`. -/
noncomputable def redistributionValue (B : BasicModel) (G : ℝ → ℝ) (g y : ℝ) : ℝ :=
  spreadUtility B.ν G (B.Δθ * y) (netProduct B g B.qL y)

/-- The contract with `q = q*`, output `y` and binding constraints (3.109), (3.112). -/
noncomputable def redistributionMenu (B : BasicModel) (g y : ℝ) : RentContract ℝ :=
  ⟨netProduct B g B.qL y + (1 - B.ν) * (B.Δθ * y), B.qL,
    netProduct B g B.qL y - B.ν * (B.Δθ * y), y⟩

/-- Every incentive-feasible policy is dominated by the policy with the same `q̄`, `q = q*` and
binding constraints. -/
theorem redistribution_bound (hG : UtilityFn G G') {K : RentContract ℝ}
    (hK : RedistributionFeasible B g K) :
    socialValue B G K ≤ redistributionValue B G g K.qi ∧
      (redistributionValue B G g K.qi ≤ socialValue B G K → K = redistributionMenu B g K.qi) := by
  obtain ⟨Ue, x, Ui, y⟩ := K
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, -⟩ := hK
  simp only at h1 h2 h3 h4
  have hν := B.ν_pos
  have hy := mul_nonneg B.Δθ_pos.le h2
  have e : socialValue B G ⟨Ue, x, Ui, y⟩ =
      spreadUtility B.ν G (Ue - Ui) (B.ν * Ue + (1 - B.ν) * Ui) := by
    unfold socialValue spreadUtility
    rw [show B.ν * Ue + (1 - B.ν) * Ui + (1 - B.ν) * (Ue - Ui) = Ue by ring,
      show B.ν * Ue + (1 - B.ν) * Ui - B.ν * (Ue - Ui) = Ui by ring]
  have hx := mul_le_mul_of_nonneg_left (B.qL_spec.2 x h1) hν.le
  simp only at hx
  have hN : netProduct B g x y ≤ netProduct B g B.qL y := by unfold netProduct; linarith
  have hm := hG.spreadUtility_strictMono hν B.ν_lt
  have s1 : spreadUtility B.ν G (Ue - Ui) (B.ν * Ue + (1 - B.ν) * Ui) ≤
      spreadUtility B.ν G (Ue - Ui) (netProduct B g B.qL y) :=
    (hm _).monotone (h3.trans hN)
  have s2 : spreadUtility B.ν G (Ue - Ui) (netProduct B g B.qL y) ≤
      spreadUtility B.ν G (B.Δθ * y) (netProduct B g B.qL y) := by
    rcases h4.lt_or_eq with h | h
    · exact (spreadUtility_strictAnti hG hν B.ν_lt hy h).le
    · rw [h]
  rw [e]
  unfold redistributionValue
  refine ⟨s1.trans s2, fun he => ?_⟩
  simp only at he
  have c1 : B.Δθ * y = Ue - Ui := by
    by_contra hne
    have := spreadUtility_strictAnti hG hν B.ν_lt hy (lt_of_le_of_ne h4 hne)
      (m := netProduct B g B.qL y)
    linarith
  have c2 : B.ν * Ue + (1 - B.ν) * Ui = netProduct B g B.qL y := by
    by_contra hne
    have := hm (Ue - Ui) (lt_of_le_of_ne (h3.trans hN) hne)
    linarith
  have c3 : x = B.qL := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec h1 hne) hν
    have h5 : netProduct B g x y < netProduct B g B.qL y := by unfold netProduct; linarith
    linarith
  unfold redistributionMenu
  simp only
  rw [← c2, c1, c3]
  congr 1 <;> ring

theorem redistributionMenu_spec {y : ℝ} (hy : 0 ≤ y) (hyH : y ≤ B.qH) :
    RedistributionFeasible B g (redistributionMenu B g y) ∧
      socialValue B G (redistributionMenu B g y) = redistributionValue B G g y := by
  refine ⟨⟨⟨⟨B.qL_nonneg, hy⟩, ?_⟩, ?_, ?_⟩, rfl⟩
  · simp only [redistributionMenu]; linarith
  · simp only [redistributionMenu]; linarith
  · have := mul_le_mul_of_nonneg_left
      (hyH.trans (BasicModel.claim_2_firstBest_order (M := B)).1) B.Δθ_pos.le
    simp only [redistributionMenu]; linarith

/-- Outputs above `q̄*` are worse than `q̄*`. -/
theorem redistributionValue_cut (hG : UtilityFn G G') {y : ℝ} (hy : B.qH < y) :
    redistributionValue B G g y < redistributionValue B G g B.qH := by
  have hν := B.ν_pos
  have a := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec
    (B.qH_nonneg.trans hy.le) hy.ne') B.one_sub_ν_pos
  have h1 : netProduct B g B.qL y < netProduct B g B.qL B.qH := by unfold netProduct; linarith
  exact (spreadUtility_strictAnti hG hν B.ν_lt (mul_nonneg B.Δθ_pos.le B.qH_nonneg)
    (mul_lt_mul_of_pos_left hy B.Δθ_pos)).trans
      (hG.spreadUtility_strictMono hν B.ν_lt _ h1)

/-- The derivative of the reduced objective. -/
theorem redistributionValue_deriv (hG : UtilityFn G G') {y : ℝ} (hy : 0 < y) :
    HasDerivAt (redistributionValue B G g) ((1 - B.ν) * ((B.S' y - B.θH) *
      (B.ν * G' (redistributionMenu B g y).Ue + (1 - B.ν) * G' (redistributionMenu B g y).Ui) -
        B.ν * B.Δθ * (G' (redistributionMenu B g y).Ui - G' (redistributionMenu B g y).Ue))) y := by
  have d0 : HasDerivAt (fun y => netProduct B g B.qL y) ((1 - B.ν) * (B.S' y - B.θH)) y :=
    ((((B.surplus.concaveFn.sub_linear B.θH).deriv y hy).const_mul (1 - B.ν)).const_add
      _).sub_const g
  have d1 : HasDerivAt (fun y => B.Δθ * y) B.Δθ y := by
    simpa using (hasDerivAt_id' y).const_mul B.Δθ
  have d2 := (hG.deriv _).comp y (d0.add (d1.const_mul (1 - B.ν)))
  have d3 := (hG.deriv _).comp y (d0.sub (d1.const_mul B.ν))
  refine ((d2.const_mul B.ν).add (d3.const_mul (1 - B.ν))).congr_deriv ?_
  change B.ν * (G' (redistributionMenu B g y).Ue * _) +
    (1 - B.ν) * (G' (redistributionMenu B g y).Ui * _) = _
  ring

/-- If `q̄* > 0`, shutting down the inefficient type is not optimal. -/
theorem redistributionValue_pos (hG : UtilityFn G G') (hH : 0 < B.qH) :
    ∃ y, 0 < y ∧ y < B.qH ∧ redistributionValue B G g 0 < redistributionValue B G g y := by
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have hD := B.Δθ_pos
  set κ := (B.S B.qH - B.θH * B.qH) / B.qH with hκ
  have hW : 0 < B.S B.qH - B.θH * B.qH := by
    have := conc_strict B.surplus.concaveFn B.qH_spec le_rfl hH.ne
    simpa [B.surplus.zero] using this
  have k0 : 0 < κ := div_pos hW hH
  set m := netProduct B g B.qL 0 with hm
  let H : ℝ → ℝ := fun y => B.ν * G (m + (1 - B.ν) * (κ + B.Δθ) * y) +
    (1 - B.ν) * G (m + ((1 - B.ν) * κ - B.ν * B.Δθ) * y)
  have hH0 : H 0 = redistributionValue B G g 0 := by
    simp only [H, redistributionValue, spreadUtility, mul_zero, add_zero, sub_zero]; rw [hm]
  have hd : HasDerivAt H ((1 - B.ν) * κ * G' m) 0 := by
    have a : ∀ k : ℝ, HasDerivAt (fun y => G (m + k * y)) (G' m * k) 0 := fun k => by
      have h1 : HasDerivAt (fun y : ℝ => m + k * y) k 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul k).const_add m
      have h2 := (hG.deriv (m + k * 0)).comp 0 h1
      rw [mul_zero, add_zero] at h2
      exact h2
    refine (((a _).const_mul B.ν).add ((a _).const_mul (1 - B.ν))).congr_deriv ?_
    ring
  have hpos : 0 < (1 - B.ν) * κ * G' m := mul_pos (mul_pos hn k0) (hG.pos m)
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
  obtain ⟨y, h3, h4⟩ := ((h1.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hH)).exists
  rw [slope_def_field, sub_zero] at h3
  have h5 : H 0 < H y := sub_pos.1 ((div_pos_iff_of_pos_right h4.1).1 h3)
  refine ⟨y, h4.1, h4.2, ?_⟩
  rw [← hH0]
  refine h5.trans_le ?_
  -- concavity: the net surplus at `y` is at least `κ y`
  have h6 : κ * y ≤ B.S y - B.θH * y := by
    have a3 := (B.surplus.concaveFn.sub_linear B.θH).strictConcaveOn.concaveOn.2 hH.le
      (Set.self_mem_Ici (a := (0 : ℝ))) (show 0 ≤ y / B.qH from div_nonneg h4.1.le hH.le)
      (sub_nonneg.2 ((div_le_one hH).2 h4.2.le)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, B.surplus.zero, sub_zero] at a3
    rw [div_mul_cancel₀ _ hH.ne'] at a3
    calc κ * y = y / B.qH * (B.S B.qH - B.θH * B.qH) := by rw [hκ]; ring
      _ ≤ _ := a3
  have h7 : m + (1 - B.ν) * (κ * y) ≤ netProduct B g B.qL y := by
    have := mul_le_mul_of_nonneg_left h6 hn.le
    rw [hm]; unfold netProduct; rw [B.surplus.zero]; linarith
  refine le_trans (le_of_eq ?_)
    ((hG.spreadUtility_strictMono hν B.ν_lt (B.Δθ * y)).monotone h7)
  simp only [H, spreadUtility]
  congr 3 <;> ring

/-- Two different optimal policies would have a better average, by strict concavity of `S` and `G`.
-/
theorem redistribution_unique (hG : UtilityFn G G') {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hmy : ∀ x, 0 ≤ x → redistributionValue B G g x ≤ redistributionValue B G g y)
    (he : redistributionValue B G g z = redistributionValue B G g y) : y = z := by
  by_contra hne
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have h1 := (B.surplus.concaveFn.sub_linear B.θH).strictConcaveOn.2 hy hz hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  set w := 1 / 2 * y + 1 / 2 * z with hw
  have hw0 : 0 ≤ w := by positivity
  have h2 : 1 / 2 * netProduct B g B.qL y + 1 / 2 * netProduct B g B.qL z <
      netProduct B g B.qL w := by
    have := mul_lt_mul_of_pos_left h1 hn
    unfold netProduct; linarith
  have h3 := hG.spreadUtility_strictMono hν B.ν_lt (B.Δθ * w) h2
  have hc := hG.strictConcaveOn.concaveOn
  have mid : ∀ a b, 1 / 2 * G a + 1 / 2 * G b ≤ G (1 / 2 * a + 1 / 2 * b) := fun a b => by
    have := hc.2 (Set.mem_univ a) (Set.mem_univ b) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simpa only [smul_eq_mul] using this
  have m1 := mul_le_mul_of_nonneg_left (mid (netProduct B g B.qL y + (1 - B.ν) * (B.Δθ * y))
    (netProduct B g B.qL z + (1 - B.ν) * (B.Δθ * z))) hν.le
  have m2 := mul_le_mul_of_nonneg_left (mid (netProduct B g B.qL y - B.ν * (B.Δθ * y))
    (netProduct B g B.qL z - B.ν * (B.Δθ * z))) hn.le
  have h4 : 1 / 2 * redistributionValue B G g y + 1 / 2 * redistributionValue B G g z ≤
      spreadUtility B.ν G (B.Δθ * w) (1 / 2 * netProduct B g B.qL y +
        1 / 2 * netProduct B g B.qL z) := by
    unfold redistributionValue spreadUtility
    rw [show 1 / 2 * netProduct B g B.qL y + 1 / 2 * netProduct B g B.qL z +
        (1 - B.ν) * (B.Δθ * w) = 1 / 2 * (netProduct B g B.qL y + (1 - B.ν) * (B.Δθ * y)) +
          1 / 2 * (netProduct B g B.qL z + (1 - B.ν) * (B.Δθ * z)) by rw [hw]; ring,
      show 1 / 2 * netProduct B g B.qL y + 1 / 2 * netProduct B g B.qL z -
        B.ν * (B.Δθ * w) = 1 / 2 * (netProduct B g B.qL y - B.ν * (B.Δθ * y)) +
          1 / 2 * (netProduct B g B.qL z - B.ν * (B.Δθ * z)) by rw [hw]; ring]
    linarith
  have h5 := hmy w hw0
  have h6 : spreadUtility B.ν G (B.Δθ * w) (netProduct B g B.qL w) =
    redistributionValue B G g w := rfl
  rw [h6] at h3
  linarith

/-- **Proposition 3.7, with (3.119)** (Laffont-Martimort, p. 137). If `q̄* > 0`, the optimal
redistributive policy under asymmetric information exists and is unique. It has `q = q*`, a downward
distortion `0 < q̄ < q̄*` given by (3.119), and a positive wedge `U > Ū`; the budget constraint and
(3.112) bind, and the inefficient type's incentive constraint (3.113) is slack. -/
theorem proposition_3_7 (hG : UtilityFn G G') (hH : 0 < B.qH) :
    ∃ K, (∀ K', IsBest (RedistributionFeasible B g) (socialValue B G) K' ↔ K' = K) ∧
      (K.qe = B.qL ∧ 0 < K.qi ∧ K.qi < B.qH) ∧ K.Ui < K.Ue ∧
      B.S' K.qi = B.θH + B.ν * ((G' K.Ui - G' K.Ue) /
        (B.ν * G' K.Ue + (1 - B.ν) * G' K.Ui)) * B.Δθ ∧
      (B.ν * K.Ue + (1 - B.ν) * K.Ui = netProduct B g K.qe K.qi ∧ K.Ue - K.Ui = B.Δθ * K.qi) ∧
      -(B.Δθ * K.qe) < K.Ui - K.Ue := by
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have hD := B.Δθ_pos
  have hcont : ContinuousOn (redistributionValue B G g) (Set.Icc 0 B.qH) := by
    have h1 : ContinuousOn (fun y => netProduct B g B.qL y) (Set.Icc 0 B.qH) := by
      unfold netProduct
      exact (continuousOn_const.add (continuousOn_const.mul
        ((B.surplus.concaveFn.cont.mono fun x hx => hx.1).sub (by fun_prop)))).sub
          continuousOn_const
    unfold redistributionValue spreadUtility
    exact (continuousOn_const.mul (hG.continuous.comp_continuousOn (h1.add (by fun_prop)))).add
      (continuousOn_const.mul (hG.continuous.comp_continuousOn (h1.sub (by fun_prop))))
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, B.qH_nonneg⟩ hcont
  have hglob : ∀ x, 0 ≤ x → redistributionValue B G g x ≤ redistributionValue B G g y := by
    intro x hx
    rcases le_or_gt x B.qH with h | h
    · exact hmax (a := x) ⟨hx, h⟩
    · exact (redistributionValue_cut hG h).le.trans (hmax (a := B.qH) ⟨B.qH_nonneg, le_rfl⟩)
  have hy0 : 0 < y := by
    refine lt_of_le_of_ne hy.1 fun h => ?_
    obtain ⟨z, z0, -, hz⟩ := redistributionValue_pos (g := g) hG hH
    rw [h] at hz
    exact absurd (hglob z z0.le) (not_le.2 hz)
  have hwedge : (redistributionMenu B g y).Ui < (redistributionMenu B g y).Ue := by
    have := mul_pos hD hy0
    simp only [redistributionMenu]; linarith
  have hfoc : (B.S' y - B.θH) * (B.ν * G' (redistributionMenu B g y).Ue +
      (1 - B.ν) * G' (redistributionMenu B g y).Ui) =
        B.ν * B.Δθ * (G' (redistributionMenu B g y).Ui - G' (redistributionMenu B g y).Ue) := by
    have hl : IsLocalMax (redistributionValue B G g) y := by
      filter_upwards [Ioi_mem_nhds hy0] with x hx using hglob x (le_of_lt hx)
    have := hl.hasDerivAt_eq_zero (redistributionValue_deriv hG hy0)
    have := (mul_eq_zero.1 this).resolve_left hn.ne'
    linarith
  have hden : 0 < B.ν * G' (redistributionMenu B g y).Ue +
      (1 - B.ν) * G' (redistributionMenu B g y).Ui :=
    add_pos (mul_pos hν (hG.pos _)) (mul_pos hn (hG.pos _))
  have hdif := sub_pos.2 (hG.anti hwedge)
  have h119 : B.S' y = B.θH + B.ν * ((G' (redistributionMenu B g y).Ui -
      G' (redistributionMenu B g y).Ue) / (B.ν * G' (redistributionMenu B g y).Ue +
        (1 - B.ν) * G' (redistributionMenu B g y).Ui)) * B.Δθ := by
    have : B.S' y - B.θH = B.ν * B.Δθ * (G' (redistributionMenu B g y).Ui -
        G' (redistributionMenu B g y).Ue) / (B.ν * G' (redistributionMenu B g y).Ue +
          (1 - B.ν) * G' (redistributionMenu B g y).Ui) := (eq_div_iff hden.ne').2 hfoc
    rw [show B.S' y = B.S' y - B.θH + B.θH by ring, this]; ring
  have hyH : y < B.qH := by
    refine conc_strictAnti B.surplus.concaveFn ?_ B.qH_spec
      ((conc_iff_foc B.surplus.concaveFn hy0).2 rfl) hH
    rw [h119]
    have := mul_pos (mul_pos hν (div_pos hdif hden)) hD
    linarith
  obtain ⟨hf, hv⟩ := redistributionMenu_spec (G := G) (g := g) hy0.le hyH.le
  refine ⟨redistributionMenu B g y, fun K' => ⟨fun hK' => ?_, ?_⟩, ⟨rfl, hy0, hyH⟩, hwedge, h119,
    ⟨?_, ?_⟩, ?_⟩
  · have h1 := hK'.2 _ hf
    rw [hv] at h1
    obtain ⟨b1, b2⟩ := redistribution_bound hG hK'.1
    have h2 := hglob K'.qi hK'.1.1.1.2
    have h4 := redistribution_unique hG hy0.le hK'.1.1.1.2 hglob
      (le_antisymm h2 (h1.trans b1))
    rw [b2 (h2.trans h1), ← h4]
  · rintro rfl
    refine ⟨hf, fun K'' hK'' => ?_⟩
    rw [hv]
    exact (redistribution_bound hG hK'').1.trans (hglob _ hK''.1.1.2)
  · simp only [redistributionMenu]; ring
  · simp only [redistributionMenu]; ring
  · have := mul_lt_mul_of_pos_left
      (hyH.trans_le (BasicModel.claim_2_firstBest_order (M := B)).1) hD
    simp only [redistributionMenu]; linarith

/-- **The multipliers, (3.114)-(3.118)** (Laffont-Martimort, p. 137). At the optimal policy the
numbers `μ` of (3.116) and `l` of (3.117) satisfy the first-order conditions (3.114), (3.115), both
are positive, and (3.118) holds. -/
theorem equation_3_114 (hG : UtilityFn G G') (hH : 0 < B.qH) {K : RentContract ℝ}
    (hK : IsBest (RedistributionFeasible B g) (socialValue B G) K) :
    ∃ μ l, 0 < μ ∧ 0 < l ∧ B.ν * G' K.Ue = μ * B.ν - l ∧ (1 - B.ν) * G' K.Ui = μ * (1 - B.ν) + l ∧
      μ = B.ν * G' K.Ue + (1 - B.ν) * G' K.Ui ∧ l = B.ν * (1 - B.ν) * (G' K.Ui - G' K.Ue) ∧
      B.S' K.qi = B.θH + l / ((1 - B.ν) * μ) * B.Δθ := by
  obtain ⟨K₀, h1, -, h3, h4, -⟩ := proposition_3_7 (B := B) (g := g) hG hH
  obtain rfl := (h1 K).1 hK
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have hden : 0 < B.ν * G' K.Ue + (1 - B.ν) * G' K.Ui :=
    add_pos (mul_pos hν (hG.pos _)) (mul_pos hn (hG.pos _))
  refine ⟨_, _, hden, mul_pos (mul_pos hν hn) (sub_pos.2 (hG.anti h3)), by ring, by ring, rfl, rfl,
    ?_⟩
  rw [h4]; field_simp

/-- **(3.120)** (Laffont-Martimort, p. 138), as a limit theorem. Let `B n` be economies with the
same surplus `S`, probability `ν` and cost `θ̄` and with `Δθ_n → 0`, let `K n` be the optimal
policies, and let `G'` be strictly differentiable with derivative `G₂` at `U* = S(q̄*) - θ̄ q̄* - g`
(for instance, let `G` be twice continuously differentiable). Then `q̄_n → q̄*` and
`(S'(q̄_n) - θ̄)/Δθ_n² → -ν (G₂/G'(U*)) q̄*`. -/
theorem equation_3_120 (hG : UtilityFn G G') {S S' : ℝ → ℝ} {θ ν q G₂ : ℝ} {A : ℕ → BasicModel}
    (hS : ∀ n, (A n).S = S ∧ (A n).S' = S') (hθ : ∀ n, (A n).θH = θ ∧ (A n).ν = ν)
    (hq : OutputMax (fun x => S x - θ * x) q) (hq0 : 0 < q)
    (hD : Filter.Tendsto (fun n => (A n).Δθ) Filter.atTop (𝓝 0))
    (hG₂ : HasStrictDerivAt G' G₂ (S q - θ * q - g)) {K : ℕ → RentContract ℝ}
    (hK : ∀ n, IsBest (RedistributionFeasible (A n) g) (socialValue (A n) G) (K n)) :
    Filter.Tendsto (fun n => (K n).qi) Filter.atTop (𝓝 q) ∧
    Filter.Tendsto (fun n => (S' (K n).qi - θ) / (A n).Δθ ^ 2) Filter.atTop
      (𝓝 (-ν * (G₂ / G' (S q - θ * q - g)) * q)) := by
  have hc : ConcaveFn S S' := by have := (A 0).surplus.concaveFn; rwa [(hS 0).1, (hS 0).2] at this
  have hν0 : 0 < ν := by rw [← (hθ 0).2]; exact (A 0).ν_pos
  have hν1 : 0 < 1 - ν := by rw [← (hθ 0).2]; exact (A 0).one_sub_ν_pos
  have hqH : ∀ n, (A n).qH = q := fun n => by
    refine conc_eq (A n).surplus.concaveFn ?_
    rw [(hS n).1, (hθ n).1]; exact hq
  have P : ∀ n, (K n).qe = (A n).qL ∧ (0 < (K n).qi ∧ (K n).qi < q) ∧ (K n).Ui < (K n).Ue ∧
      S' (K n).qi = θ + ν * ((G' (K n).Ui - G' (K n).Ue) /
        (ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui)) * (A n).Δθ ∧
      ν * (K n).Ue + (1 - ν) * (K n).Ui = netProduct (A n) g (K n).qe (K n).qi ∧
        (K n).Ue - (K n).Ui = (A n).Δθ * (K n).qi := by
    intro n
    obtain ⟨K₀, h1, ⟨h2, h3, h4⟩, h5, h6, h7, -⟩ := proposition_3_7 (B := A n) (g := g) hG
      (by rw [hqH n]; exact hq0)
    obtain rfl := (h1 (K n)).1 (hK n)
    rw [(hS n).2, (hθ n).1, (hθ n).2] at h6
    rw [(hθ n).2] at h7
    rw [hqH n] at h4
    exact ⟨h2, ⟨h3, h4⟩, h5, h6, h7⟩
  have hDp : ∀ n, 0 < (A n).Δθ := fun n => (A n).Δθ_pos
  -- the marginal surplus tends to `θ`, hence the outputs tend to `q`
  have hS' : ∀ n, θ < S' (K n).qi ∧ S' (K n).qi ≤ θ + ν / (1 - ν) * (A n).Δθ := by
    intro n
    obtain ⟨-, ⟨h1, h2⟩, h3, h4, -⟩ := P n
    refine ⟨conc_deriv_gt hc hq h1 h2, ?_⟩
    rw [h4]
    have g1 := hG.pos (K n).Ue
    have g2 := hG.pos (K n).Ui
    have : (G' (K n).Ui - G' (K n).Ue) / (ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui) ≤
        1 / (1 - ν) := by
      rw [div_le_div_iff₀ (by positivity) hν1]
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hν0.le) (hDp n).le
    rw [mul_one_div] at this
    linarith
  have hlimS : Filter.Tendsto (fun n => S' (K n).qi) Filter.atTop (𝓝 θ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hS' n).1.le)
      fun n => (hS' n).2
    simpa using (hD.const_mul (ν / (1 - ν))).const_add θ
  have hlimq : Filter.Tendsto (fun n => (K n).qi) Filter.atTop (𝓝 q) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Filter.Eventually.of_forall fun n =>
      (P n).2.1.2.trans ha⟩
    rcases le_or_gt a 0 with h | h
    · exact Filter.Eventually.of_forall fun n => h.trans_lt (P n).2.1.1
    · filter_upwards [hlimS.eventually (gt_mem_nhds (conc_deriv_gt hc hq h ha))] with n hn
      exact (hc.anti.lt_iff_gt (P n).2.1.1 h).1 hn
  refine ⟨hlimq, ?_⟩
  -- the mean utility tends to `U*`
  have hW : ∀ n, S q - θ * q ≤ (A n).S (A n).qL - (A n).θL * (A n).qL ∧
      (A n).S (A n).qL - (A n).θL * (A n).qL ≤ S q - θ * q + (A n).Δθ * (A n).qL := by
    intro n
    have h1 := (A n).qL_spec.2 q hq.1
    have h2 := hq.2 (A n).qL (A n).qL_nonneg
    simp only at h1 h2
    have h3 : (A n).θL = θ - (A n).Δθ := by rw [← (hθ n).1]; unfold BasicModel.Δθ; ring
    rw [(hS n).1] at h1 ⊢
    rw [h3] at h1 ⊢
    have := mul_nonneg (hDp n).le hq.1
    constructor <;> linarith
  have hWlim : Filter.Tendsto (fun n => (A n).S (A n).qL - (A n).θL * (A n).qL) Filter.atTop
      (𝓝 (S q - θ * q)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n => S q - θ * q +
      (A n).Δθ * (A 0).qL) tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n => (hW n).1) ?_
    · simpa using (hD.mul_const (A 0).qL).const_add (S q - θ * q)
    · filter_upwards [hD.eventually (gt_mem_nhds (hDp 0))] with n hn
      refine (hW n).2.trans ?_
      have h1 : (A n).qL ≤ (A 0).qL := by
        have a1 := (A n).qL_spec
        have a2 := (A 0).qL_spec
        rw [(hS n).1] at a1
        rw [(hS 0).1] at a2
        refine conc_anti hc ?_ a2 a1
        unfold BasicModel.Δθ at hn
        rw [(hθ n).1, (hθ 0).1] at hn
        linarith
      have := mul_le_mul_of_nonneg_left h1 (hDp n).le
      linarith
  have hSq : Filter.Tendsto (fun n => S (K n).qi) Filter.atTop (𝓝 (S q)) :=
    (hc.deriv q hq0).continuousAt.tendsto.comp hlimq
  have hmean : Filter.Tendsto (fun n => ν * (K n).Ue + (1 - ν) * (K n).Ui) Filter.atTop
      (𝓝 (S q - θ * q - g)) := by
    have h1 : Filter.Tendsto (fun n => ν * ((A n).S (A n).qL - (A n).θL * (A n).qL) +
        (1 - ν) * (S (K n).qi - θ * (K n).qi) - g) Filter.atTop
        (𝓝 (ν * (S q - θ * q) + (1 - ν) * (S q - θ * q) - g)) :=
      ((hWlim.const_mul ν).add ((hSq.sub (hlimq.const_mul θ)).const_mul (1 - ν))).sub_const g
    rw [show ν * (S q - θ * q) + (1 - ν) * (S q - θ * q) - g = S q - θ * q - g by ring] at h1
    refine h1.congr fun n => ?_
    obtain ⟨h2, -, -, -, h5, -⟩ := P n
    rw [h5, h2]
    unfold netProduct
    rw [(hθ n).2, (hθ n).1, (hS n).1]
  have hgap : Filter.Tendsto (fun n => (K n).Ue - (K n).Ui) Filter.atTop (𝓝 0) := by
    have := hD.mul hlimq
    rw [zero_mul] at this
    exact this.congr fun n => (P n).2.2.2.2.2.symm
  set U := S q - θ * q - g with hU
  have hUe : Filter.Tendsto (fun n => (K n).Ue) Filter.atTop (𝓝 U) := by
    have := hmean.add (hgap.const_mul (1 - ν))
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by ring
  have hUi : Filter.Tendsto (fun n => (K n).Ui) Filter.atTop (𝓝 U) := by
    have := hmean.sub (hgap.const_mul ν)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun n => by ring
  have hslope : Filter.Tendsto (fun n => (G' (K n).Ui - G' (K n).Ue) / ((K n).Ui - (K n).Ue))
      Filter.atTop (𝓝 G₂) := by
    have h1 := hG₂.hasStrictFDerivAt.isLittleO.tendsto_div_nhds_zero.comp
      (show Filter.Tendsto (fun n => ((K n).Ui, (K n).Ue)) Filter.atTop (𝓝 (U, U)) from
        hUi.prodMk_nhds hUe)
    have h2 := h1.add_const G₂
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    have h3 : (K n).Ui - (K n).Ue ≠ 0 := (sub_neg.2 (P n).2.2.1).ne
    simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp
    ring
  have hGc : ContinuousAt G' U := hG₂.hasDerivAt.continuousAt
  have hden : Filter.Tendsto (fun n => ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui) Filter.atTop
      (𝓝 (G' U)) := by
    have := ((hGc.tendsto.comp hUe).const_mul ν).add ((hGc.tendsto.comp hUi).const_mul (1 - ν))
    rwa [show ν * G' U + (1 - ν) * G' U = G' U by ring] at this
  have hfin := ((hslope.mul hlimq.neg).const_mul ν).div hden (hG.pos U).ne'
  rw [show ν * (G₂ * -q) / G' U = -ν * (G₂ / G' U) * q by ring] at hfin
  refine hfin.congr fun n => ?_
  obtain ⟨-, ⟨h1, -⟩, h3, h4, -, h6⟩ := P n
  have h7 : (K n).Ui - (K n).Ue = -((A n).Δθ * (K n).qi) := by linarith
  have h8 : ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui ≠ 0 :=
    (add_pos (mul_pos hν0 (hG.pos _)) (mul_pos hν1 (hG.pos _))).ne'
  have h9 := (hDp n).ne'
  simp only [Pi.div_apply]
  rw [h4, h7]
  field_simp
  ring

/-- Concrete instance for Proposition 3.7 and (3.120): `S(q) = 100 q/(1 + q)`, `θ̄ = 4`, `ν = 1/2`,
`θ_n = 4 - 1/(n + 1)`, `G(x) = 1 - e^{-x}` and no spending. Then `q̄* = 4`, and the limit in (3.120)
is `2`, as the degree of inequality aversion is 1. -/
theorem equation_3_120_instance : ∃ (A : ℕ → BasicModel) (K : ℕ → RentContract ℝ),
    (∀ n, IsBest (RedistributionFeasible (A n) 0)
      (socialValue (A n) fun x => (1 - Real.exp (-1 * x)) / 1) (K n)) ∧
    (∀ n, (A n).qH = 4 ∧ (K n).qi < 4 ∧ (K n).Ui < (K n).Ue) ∧
    Filter.Tendsto (fun n => ((A n).S' (K n).qi - 4) / (A n).Δθ ^ 2) Filter.atTop (𝓝 2) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let A : ℕ → BasicModel := fun n => BasicModel.satModel (4 - 1 / ((n : ℝ) + 1)) 4 (1 / 2)
    (by linarith [(hpos n).2]) (by linarith [(hpos n).1]) (by norm_num) (by norm_num)
  have hG := caraUtility (one_pos : (0 : ℝ) < 1)
  have hq : ∀ n, OutputMax (fun x => (A n).S x - 4 * x) 4 := fun n =>
    (conc_iff_foc (A n).surplus.concaveFn (by norm_num)).2 (by
      change 100 / (1 + 4) ^ 2 = (4 : ℝ); norm_num)
  have hqH : ∀ n, (A n).qH = 4 := fun n => conc_eq (A n).surplus.concaveFn (hq n)
  choose K hK using fun n => proposition_3_7 (B := A n) (g := 0) hG (by rw [hqH n]; norm_num)
  have hb := fun n => ((hK n).1 (K n)).2 rfl
  refine ⟨A, K, hb, fun n => ⟨hqH n, by rw [← hqH n]; exact (hK n).2.1.2.2, (hK n).2.2.1⟩, ?_⟩
  have hD : Filter.Tendsto (fun n => (A n).Δθ) Filter.atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    change _ = 4 - (4 - 1 / ((n : ℝ) + 1)); ring
  have hd : HasStrictDerivAt (fun x : ℝ => Real.exp (-1 * x))
      (Real.exp (-1 * ((A 0).S 4 - 4 * 4 - 0)) * -1) ((A 0).S 4 - 4 * 4 - 0) := by
    have h1 : HasStrictDerivAt (fun x : ℝ => -1 * x) (-1) ((A 0).S 4 - 4 * 4 - 0) := by
      simpa using (hasStrictDerivAt_id ((A 0).S 4 - 4 * 4 - 0)).const_mul (-1 : ℝ)
    exact h1.exp
  have h := (equation_3_120 (A := A) (S := (A 0).S) (S' := (A 0).S') (θ := 4) (ν := 1 / 2) hG
    (fun n => ⟨rfl, rfl⟩) (fun n => ⟨rfl, rfl⟩) (hq 0) (by norm_num) hD hd hb).2
  have e : -(1 / 2 : ℝ) * (Real.exp (-1 * ((A 0).S 4 - 4 * 4 - 0)) * -1 /
      Real.exp (-1 * ((A 0).S 4 - 4 * 4 - 0))) * 4 = 2 := by
    have := Real.exp_pos (-1 * ((A 0).S 4 - 4 * 4 - 0))
    field_simp; norm_num
  rw [e] at h
  exact h

end Incentives.ParticipationConstraints
