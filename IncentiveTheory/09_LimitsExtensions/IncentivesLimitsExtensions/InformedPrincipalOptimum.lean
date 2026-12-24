/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.InformedPrincipal

/-!
# The informed principal: Proposition 9.1 (Section 9.2)

Laffont and Martimort, pp. 326-330. The optimal contract among all contracts that satisfy the
principal's incentive constraints (9.1), (9.2) and the agent's participation constraint (9.5).

* `InformedModel.proposition_9_1`: the properties of every optimal contract under (9.7), with
  `InformedModel.proposition_9_1_exists` (existence), `InformedModel.proposition_9_1_unique`
  (uniqueness when `Φ` is concave) and `InformedModel.proposition_9_1_no_conflict` (without (9.7)
  the first best is optimal).
* `InformedModel.equation_9_8_13`: the first-order conditions.
* `InformedModel.proposition_9_1_printed_false`: the proposition needs (9.7).

Departures: the proposition needs (9.7), which the text assumes before it. Condition (9.14), which
the book leaves to be checked ex post, follows from (9.7).
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

namespace InformedModel

variable (M : InformedModel) {u u' : ℝ → ℝ}

/-- The relaxed program has a solution under (9.7). -/
theorem relaxed_exists (hu : UtilityFn u u') (h7 : M.FirstBestFails) :
    ∃ q y a b, M.Relaxed u q y a b ∧ ∀ q' y' a' b', M.Relaxed u q' y' a' b' →
      M.relaxedValue q' y' a' b' ≤ M.relaxedValue q y a b := by
  obtain ⟨q0, hq0, hv0, hiff, -⟩ := M.equation_9_20 h7
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hqL := h7.qL_pos
  have h7' : M.WH M.qH < M.mimic M.qL := h7
  set Dm := M.mimic M.qL - M.WH M.qH with hDm
  set box : Set (ℝ × ℝ × ℝ) := Set.Icc M.qL q0 ×ˢ (Set.Icc 0 Dm ×ˢ Set.Icc (-Dm) 0) with hbox
  set F : Set (ℝ × ℝ × ℝ) := {p | p ∈ box ∧ M.mimic p.1 - M.WH M.qH ≤ p.2.1 - p.2.2 ∧
    0 ≤ M.ν * u p.2.1 + (1 - M.ν) * u p.2.2} with hF
  have hbc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : ∀ p ∈ box, p.1 ∈ Set.Ici (0 : ℝ) := fun p hp =>
    Set.mem_Ici.2 (hqL.le.trans hp.1.1)
  have hmc : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.mimic p.1) box :=
    M.mimic_concave.cont.comp continuousOn_fst hsub
  have hWc : ContinuousOn (fun p : ℝ × ℝ × ℝ => M.WL p.1) box :=
    M.WL_concave.cont.comp continuousOn_fst hsub
  have huc := hu.continuous
  have hFc : IsCompact F := by
    have h1 : IsClosed {p | p ∈ box ∧ M.mimic p.1 - M.WH M.qH ≤ p.2.1 - p.2.2} :=
      hbc.isClosed.isClosed_le (f := fun p => M.mimic p.1 - M.WH M.qH)
        (g := fun p => p.2.1 - p.2.2) (hmc.sub continuousOn_const) (by fun_prop)
    have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ M.ν * u p.2.1 + (1 - M.ν) * u p.2.2} :=
      isClosed_le continuous_const (by fun_prop)
    have h3 : F = box ∩ ({p | p ∈ box ∧ M.mimic p.1 - M.WH M.qH ≤ p.2.1 - p.2.2} ∩
        {p : ℝ × ℝ × ℝ | 0 ≤ M.ν * u p.2.1 + (1 - M.ν) * u p.2.2}) := by
      ext p
      simp only [hF, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [h3]
    exact hbc.inter_right (h1.inter h2)
  have hne : F.Nonempty := by
    refine ⟨(q0, 0, 0), ⟨⟨⟨hq0.le, le_rfl⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩, ?_, ?_⟩⟩
    · simp only; linarith
    · simp only [hu.zero, mul_zero, add_zero, le_refl]
  obtain ⟨p, hp, hmax⟩ := hFc.exists_isMaxOn hne
    (f := fun p => M.relaxedValue p.1 M.qH p.2.1 p.2.2) (by
      unfold relaxedValue
      have := hWc.mono (fun p (hp : p ∈ F) => hp.1)
      fun_prop)
  refine ⟨p.1, M.qH, p.2.1, p.2.2, ⟨hsub p hp.1, M.qH_spec.1, hp.2.1, hp.2.2⟩, ?_⟩
  -- every feasible point is dominated by one of `F`
  have hdom : ∀ q' a' b', M.qL ≤ q' → q' ≤ q0 → M.mimic q' - M.WH M.qH ≤ a' - b' →
      0 ≤ M.ν * u a' + (1 - M.ν) * u b' →
      M.relaxedValue q' M.qH a' b' ≤ M.relaxedValue p.1 M.qH p.2.1 p.2.2 := by
    intro q' a' b' h1 h2 h3 h4
    have hD0 : 0 ≤ M.mimic q' - M.WH M.qH := by
      rcases h2.eq_or_lt with e | e
      · rw [e, hv0, sub_self]
      · have := (M.footnote_9_4 hqL h1 e).2
        linarith
    have hDm' : M.mimic q' - M.WH M.qH ≤ Dm := by
      rcases h1.eq_or_lt with e | e
      · rw [← e]
      · have := (M.footnote_9_4 hqL le_rfl e).2
        linarith
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := M.relaxed_lottery hu hD0
    have h5 := hb4 a' b' h3 h4
    have h6 : M.relaxedValue q' M.qH (b + (M.mimic q' - M.WH M.qH)) b ≤
        M.relaxedValue p.1 M.qH p.2.1 p.2.2 :=
      hmax (a := (q', b + (M.mimic q' - M.WH M.qH), b))
        ⟨⟨⟨h1, h2⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
          ⟨by simp only; linarith, hb2⟩⟩, by simp only; linarith, hb3.ge⟩
    unfold relaxedValue at h6 ⊢
    linarith
  intro q' y' a' b' ⟨h1, h2, h3, h4⟩
  have hy := M.qH_spec.2 y' h2
  have hstep : M.relaxedValue q' y' a' b' ≤ M.relaxedValue q' M.qH a' b' := by
    unfold relaxedValue
    nlinarith [mul_le_mul_of_nonneg_left hy hν'.le]
  refine hstep.trans ?_
  rcases le_or_gt M.qL q' with h5 | h5
  · rcases le_or_gt q' q0 with h6 | h6
    · exact hdom q' a' b' h5 h6 (by linarith) h4
    · have h7 := (M.pc_cost hu h4).1
      have h8 := M.WL_concave.lt_of_max_lt M.qL_spec hq0.le h6
      refine le_trans ?_ (hdom q0 0 0 hq0.le le_rfl (by linarith) (by simp [hu.zero]))
      unfold relaxedValue
      nlinarith [mul_lt_mul_of_pos_left h8 hν]
  · set δ := max 0 (M.mimic M.qL - M.mimic q') with hδ
    have hΦ := M.Φ_strictMonoOn (Set.mem_Ici.2 h1) (Set.mem_Ici.2 hqL.le) h5
    have hW := M.WL_concave.max_strict M.qL_spec h1 h5.ne
    have hδlt : δ < M.WL M.qL - M.WL q' :=
      max_lt (by linarith) (by rw [M.mimic_eq, M.mimic_eq]; linarith)
    have hδ0 : 0 ≤ δ := le_max_left _ _
    have hδ1 : M.mimic M.qL - M.mimic q' ≤ δ := le_max_right _ _
    refine le_trans ?_ (hdom M.qL (a' + δ) b' le_rfl hq0.le (by linarith) (by
      have := hu.strictMono.monotone (by linarith : a' ≤ a' + δ)
      nlinarith [mul_le_mul_of_nonneg_left this hν.le]))
    unfold relaxedValue
    nlinarith [mul_lt_mul_of_pos_left hδlt hν]

/-- Under (9.7) the solutions of program (P) are those of the relaxed program: the constraint (9.1)
that the book drops holds. -/
theorem optimal_iff_relaxed (hu : UtilityFn u u') (h7 : M.FirstBestFails) (K : RentPair) :
    M.Optimal u K ↔ M.Relaxed u K.qL K.qH (M.moneyL K) (M.moneyH K) ∧
      ∀ q y a b, M.Relaxed u q y a b →
        M.relaxedValue q y a b ≤ M.relaxedValue K.qL K.qH (M.moneyL K) (M.moneyH K) := by
  have hback : ∀ K : RentPair, M.Relaxed u K.qL K.qH (M.moneyL K) (M.moneyH K) →
      (∀ q y a b, M.Relaxed u q y a b →
        M.relaxedValue q y a b ≤ M.relaxedValue K.qL K.qH (M.moneyL K) (M.moneyH K)) →
      M.Feasible u K := by
    intro K h1 h2
    have h3 := M.relaxed_opt hu h7 h1 h2
    refine (M.feasible_iff u K).2 ⟨h1, ?_⟩
    rw [h3.2.2.1, M.mimic_eq]
    have h4 : K.qH ≤ K.qL := by rw [h3.2.1]; exact M.claim_9_firstBest_order.1.trans h3.2.2.2.1
    have := M.Φ_strictMonoOn.monotoneOn (Set.mem_Ici.2 h1.2.1) (Set.mem_Ici.2 h1.1) h4
    linarith
  constructor
  · intro h
    have h1 := (M.feasible_iff u K).1 h.1
    refine ⟨h1.1, ?_⟩
    obtain ⟨q0, y0, a0, b0, h2, h3⟩ := M.relaxed_exists hu h7
    set K0 : RentPair := ⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩ with hK0
    have e1 : M.moneyL K0 = a0 := by simp only [moneyL, hK0]; ring
    have e2 : M.moneyH K0 = b0 := by simp only [moneyH, hK0]; ring
    have h4 : M.Feasible u K0 := hback K0 (by rw [e1, e2]; exact h2) (by rw [e1, e2]; exact h3)
    have h5 := h.2 K0 h4
    rw [M.value_eq, M.value_eq, e1, e2] at h5
    exact fun q y a b hr => (h3 q y a b hr).trans h5
  · rintro ⟨h1, h2⟩
    refine ⟨hback K h1 h2, fun K' hK' => ?_⟩
    rw [M.value_eq, M.value_eq]
    exact h2 _ _ _ _ ((M.feasible_iff u K').1 hK').1

/-- **Existence for Proposition 9.1** (Laffont-Martimort, p. 328): under (9.7) program (P) has an
optimal contract. -/
theorem proposition_9_1_exists (hu : UtilityFn u u') (h7 : M.FirstBestFails) :
    ∃ K, M.Optimal u K := by
  obtain ⟨q0, y0, a0, b0, h2, h3⟩ := M.relaxed_exists hu h7
  refine ⟨⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩, (M.optimal_iff_relaxed hu h7 _).2 ?_⟩
  have e1 : M.moneyL ⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩ = a0 := by simp only [moneyL]; ring
  have e2 : M.moneyH ⟨M.WL q0 - a0, q0, M.WH y0 - b0, y0⟩ = b0 := by simp only [moneyH]; ring
  rw [e1, e2]
  exact ⟨h2, h3⟩

/-- **Proposition 9.1** (Laffont-Martimort, p. 328). Let the agent be strictly risk averse and let
the first-best allocation violate the principal's incentive constraint, (9.7). In every optimal
contract, among all contracts that satisfy (9.1), (9.2) and (9.5):

* (9.2) and (9.5) bind;
* the output at the high cost is the first-best one;
* the output at the low cost is above the first best;
* `Ū < 0 < U̲`, so that the multiplier (9.11) is positive;
* **(9.14)** holds. It need not be checked ex post, since it follows from (9.7). -/
theorem proposition_9_1 (hu : UtilityFn u u') (h7 : M.FirstBestFails) {K : RentPair}
    (hK : M.Optimal u K) :
    (K.VH = K.VL - M.Φ K.qL ∧ M.ν * u (M.moneyL K) + (1 - M.ν) * u (M.moneyH K) = 0) ∧
      K.qH = M.qH ∧ M.qL < K.qL ∧ (M.moneyH K < 0 ∧ 0 < M.moneyL K) ∧
      0 < M.multiplier (u' (M.moneyL K)) (u' (M.moneyH K)) ∧
      M.SH K.qL - M.θL * K.qL > M.SH M.qH - M.θH * M.qH := by
  obtain ⟨h1, h2⟩ := (M.optimal_iff_relaxed hu h7 K).1 hK
  obtain ⟨h3, h4, h5, h6, h8, h9⟩ := M.relaxed_opt hu h7 h1 h2
  have hq : 0 < K.qL := h7.qL_pos.trans_le h6
  have hfoc := M.relaxed_foc hu hq h1 h3 h5 h2
  have hlam : 0 < M.multiplier (u' (M.moneyL K)) (u' (M.moneyH K)) := by
    unfold multiplier
    have ha := hu.pos (M.moneyL K)
    have hb := hu.pos (M.moneyH K)
    have := hu.anti (h8.trans h9)
    exact div_pos (mul_pos (mul_pos M.ν_pos M.one_sub_ν_pos) (by linarith))
      (add_pos (mul_pos M.ν_pos ha) (mul_pos M.one_sub_ν_pos hb))
  refine ⟨⟨?_, h3⟩, h4, ?_, ⟨h8, h9⟩, hlam, ?_⟩
  · have : M.WL K.qL - K.VL - (M.WH K.qH - K.VH) = M.mimic K.qL - M.WH K.qH := h5
    rw [M.mimic_eq] at this
    linarith
  · rcases h6.eq_or_lt with e | e
    · exfalso
      rw [← e, M.foc_qL h7.qL_pos, sub_self, mul_zero] at hfoc
      have hg := (M.footnote_9_4 h7.qL_pos le_rfl (lt_add_one _)).1
      exact (mul_neg_of_pos_of_neg hlam hg).ne hfoc.symm
    · exact e
  · have : M.moneyL K - M.moneyH K = M.mimic K.qL - M.WH K.qH := h5
    rw [h4] at this
    have h10 : M.mimic K.qL = M.SH K.qL - M.θL * K.qL := rfl
    have h11 : M.WH M.qH = M.SH M.qH - M.θH * M.qH := rfl
    linarith

/-- **(9.8)-(9.13)** (Laffont-Martimort, pp. 327-328), derived at every optimal contract. With
`x = u'(U̲)` and `y = u'(Ū)` the multipliers `λ` of (9.11) and `μ = 1/(ν x + (1 - ν) y) > 0` solve
(9.8) and (9.9), `λ > 0` iff `Ū < U̲`, and the output at the low cost satisfies (9.12) and
(9.13), where the draft misplaces a parenthesis. -/
theorem equation_9_8_13 (hu : UtilityFn u u') (h7 : M.FirstBestFails) {K : RentPair}
    (hK : M.Optimal u K) :
    let x := u' (M.moneyL K)
    let y := u' (M.moneyH K)
    let μ := 1 / (M.ν * x + (1 - M.ν) * y)
    (M.ν - M.multiplier x y - μ * M.ν * x = 0 ∧
        1 - M.ν + M.multiplier x y - μ * (1 - M.ν) * y = 0) ∧ 0 < μ ∧
      (0 < M.multiplier x y ↔ M.moneyH K < M.moneyL K) ∧
      M.SL' K.qL = M.θL - M.multiplier x y * (M.SL' K.qL - M.SH' K.qL) / (M.ν * μ * x) ∧
      M.SL' K.qL = M.θL - (1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL) / x := by
  intro x y μ
  obtain ⟨h1, h2⟩ := (M.optimal_iff_relaxed hu h7 K).1 hK
  obtain ⟨h3, h4, h5, h6, h8, h9⟩ := M.relaxed_opt hu h7 h1 h2
  have hq : 0 < K.qL := h7.qL_pos.trans_le h6
  have hfoc := M.relaxed_foc hu hq h1 h3 h5 h2
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hx : 0 < x := hu.pos _
  have hy : 0 < y := hu.pos _
  have hD : 0 < M.ν * x + (1 - M.ν) * y := add_pos (mul_pos hν hx) (mul_pos hν' hy)
  have hμ : 0 < μ := one_div_pos.2 hD
  have hlam : M.multiplier x y = μ * (M.ν * (1 - M.ν) * (y - x)) := by
    simp only [multiplier, μ]; ring
  have hμD : μ * (M.ν * x + (1 - M.ν) * y) = 1 := by
    simp only [μ]; field_simp
  have h11 : M.SL' K.qL = M.θL - (1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL) / x := by
    have h12 : M.ν * (M.SL' K.qL - M.θL) =
        μ * (M.ν * (1 - M.ν) * (y - x)) * (M.SH' K.qL - M.θL) := by rw [← hlam]; exact hfoc
    have h13 : (M.SL' K.qL - M.θL) * x = -((1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL)) := by
      have h14 : μ * (M.ν * ((M.SL' K.qL - M.θL) * x +
          (1 - M.ν) * (y - x) * (M.SL' K.qL - M.SH' K.qL))) = 0 := by
        linear_combination h12 + M.ν * (M.SL' K.qL - M.θL) * hμD
      have h15 := (mul_eq_zero.1 h14).resolve_left hμ.ne'
      have h16 := (mul_eq_zero.1 h15).resolve_left hν.ne'
      linarith
    field_simp
    linarith
  refine ⟨⟨?_, ?_⟩, hμ, ?_, ?_, h11⟩
  · rw [hlam]; linear_combination M.ν * (-hμD)
  · rw [hlam]; linear_combination (1 - M.ν) * (-hμD)
  · rw [hlam]
    constructor
    · intro _
      exact h8.trans h9
    · intro h
      have := hu.anti h
      exact mul_pos hμ (mul_pos (mul_pos hν hν') (by simp only [x, y]; linarith))
  · rw [hlam]
    refine h11.trans ?_
    congr 1
    field_simp

/-- **Uniqueness for Proposition 9.1** (Laffont-Martimort, p. 328): if `Φ` is concave the feasible
set is convex in the rents and the outputs, and the optimal contract is unique. The book speaks of
"the" optimal contract without this condition. -/
theorem proposition_9_1_unique (hu : UtilityFn u u') (h7 : M.FirstBestFails)
    (hΦ : ConcaveOn ℝ (Set.Ici 0) M.Φ) : ∃! K, M.Optimal u K := by
  obtain ⟨K, hK⟩ := M.proposition_9_1_exists hu h7
  refine ⟨K, hK, fun K' hK' => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := M.proposition_9_1 hu h7 hK
  obtain ⟨⟨h1', h2'⟩, h3', h4', -⟩ := M.proposition_9_1 hu h7 hK'
  have hq := h7.qL_pos.trans h4
  have hq' := h7.qL_pos.trans h4'
  have hval : M.value K = M.value K' := le_antisymm (hK'.2 K hK.1) (hK.2 K' hK'.1)
  -- the midpoint is feasible
  set Km : RentPair :=
    ⟨(K.VL + K'.VL) / 2, (K.qL + K'.qL) / 2, (K.VH + K'.VH) / 2, M.qH⟩ with hKm
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmid : ∀ {f : ℝ → ℝ}, ConcaveOn ℝ (Set.Ici 0) f →
      (f K.qL + f K'.qL) / 2 ≤ f ((K.qL + K'.qL) / 2) := by
    intro f hf
    have := hf.2 (Set.mem_Ici.2 hq.le) (Set.mem_Ici.2 hq'.le) hhalf hhalf (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * K.qL + 1 / 2 * K'.qL = (K.qL + K'.qL) / 2 by ring] at this
    linarith
  have hm1 : (M.moneyL K + M.moneyL K') / 2 ≤ M.moneyL Km := by
    have := hmid M.WL_concave.strictConcaveOn.concaveOn
    simp only [moneyL, hKm]
    linarith
  have hm2 : M.moneyH Km = (M.moneyH K + M.moneyH K') / 2 := by
    simp only [moneyH, hKm, h3, h3']; ring
  have hrel : M.Relaxed u Km.qL Km.qH (M.moneyL Km) (M.moneyH Km) := by
    refine ⟨by simp only [hKm]; linarith, M.qH_spec.1, ?_, ?_⟩
    · have := hmid hΦ
      simp only [moneyL, moneyH, mimic_eq, hKm]
      linarith
    · have e1 := (hu.strictMono.monotone hm1)
      have e2 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyL K)
        (M.moneyL K')).1
      have e3 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyH K)
        (M.moneyH K')).1
      rw [show 1 / 2 * M.moneyL K + (1 - 1 / 2) * M.moneyL K' = (M.moneyL K + M.moneyL K') / 2 by
        ring] at e2
      rw [show 1 / 2 * M.moneyH K + (1 - 1 / 2) * M.moneyH K' = (M.moneyH K + M.moneyH K') / 2 by
        ring, ← hm2] at e3
      nlinarith [mul_le_mul_of_nonneg_left (e2.trans e1) M.ν_pos.le,
        mul_le_mul_of_nonneg_left e3 M.one_sub_ν_pos.le]
  have hKrel := (M.optimal_iff_relaxed hu h7 K).1 hK
  have hvm : M.value Km = M.value K := by
    have : M.value Km = (M.value K + M.value K') / 2 := by simp only [value, hKm]; ring
    rw [this, ← hval]; ring
  have hKmo : M.Optimal u Km := by
    refine (M.optimal_iff_relaxed hu h7 Km).2 ⟨hrel, fun q y a b hr => ?_⟩
    rw [← M.value_eq, hvm, M.value_eq]
    exact hKrel.2 q y a b hr
  obtain ⟨⟨-, h2m⟩, -⟩ := M.proposition_9_1 hu h7 hKmo
  -- participation binds at the midpoint, so nothing is lost by averaging
  have hLeq : M.moneyL K = M.moneyL K' := by
    by_contra hne
    have e1 := (hu.strictMono.monotone hm1)
    have e2 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyL K)
      (M.moneyL K')).2 hne
    have e3 := (hu.jensen (ν := 1 / 2) (by norm_num) (by norm_num) (M.moneyH K)
      (M.moneyH K')).1
    rw [show 1 / 2 * M.moneyL K + (1 - 1 / 2) * M.moneyL K' = (M.moneyL K + M.moneyL K') / 2 by
      ring] at e2
    rw [show 1 / 2 * M.moneyH K + (1 - 1 / 2) * M.moneyH K' = (M.moneyH K + M.moneyH K') / 2 by
      ring, ← hm2] at e3
    nlinarith [mul_lt_mul_of_pos_left (e2.trans_le e1) M.ν_pos,
      mul_le_mul_of_nonneg_left e3 M.one_sub_ν_pos.le]
  have hHeq : M.moneyH K = M.moneyH K' := by
    have h5 : u (M.moneyH K) = u (M.moneyH K') := by
      rw [hLeq] at h2
      have := M.one_sub_ν_pos
      exact mul_left_cancel₀ this.ne' (by linarith)
    exact hu.strictMono.injective h5
  have hqeq : K.qL = K'.qL := by
    by_contra hne
    have e1 := M.WL_concave.strictConcaveOn.2 (Set.mem_Ici.2 hq.le) (Set.mem_Ici.2 hq'.le) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at e1
    rw [show 1 / 2 * K.qL + 1 / 2 * K'.qL = (K.qL + K'.qL) / 2 by ring] at e1
    have e2 : M.moneyL K < M.moneyL Km := by
      have : (M.moneyL K + M.moneyL K') / 2 < M.moneyL Km := by
        simp only [moneyL, hKm]; linarith
      linarith
    have e3 := hu.strictMono e2
    rw [hm2, ← hHeq, show (M.moneyH K + M.moneyH K) / 2 = M.moneyH K by ring] at h2m
    nlinarith [mul_lt_mul_of_pos_left e3 M.ν_pos]
  have hVL : K.VL = K'.VL := by simp only [moneyL, hqeq] at hLeq; linarith
  have hVH : K.VH = K'.VH := by simp only [moneyH, h3, h3'] at hHeq; linarith
  have hqH : K.qH = K'.qH := by rw [h3, h3']
  cases K; cases K'
  simp_all

/-- **Without (9.7) there is no distortion** (Laffont-Martimort, p. 326). If the first-best
allocation satisfies (9.2), the first-best contract (9.6) is the only optimal one. So the statement
of Proposition 9.1 needs (9.7). -/
theorem proposition_9_1_no_conflict (hu : UtilityFn u u') (h7 : ¬ M.FirstBestFails)
    (K : RentPair) : M.Optimal u K ↔ K = M.firstBest := by
  have e1 : M.moneyL M.firstBest = 0 := by simp [moneyL, firstBest]
  have e2 : M.moneyH M.firstBest = 0 := by simp [moneyH, firstBest]
  have hf : M.Feasible u M.firstBest := by
    refine (M.feasible_iff u _).2 ⟨?_, ?_⟩
    · rw [e1, e2]; exact (M.relaxed_firstBest_iff hu).2 h7
    · rw [e1, e2]
      have h1 := M.qL_spec.2 M.qH M.qH_spec.1
      have h2 : M.WL M.qH = M.WH M.qH + M.Φ M.qH + (M.θH - M.θL) * M.qH := by
        simp only [WL, WH, Φ]; ring
      have h3 := mul_nonneg (sub_pos.2 M.θ_lt).le M.qH_spec.1
      simp only [firstBest]
      linarith
  have hv : M.value M.firstBest = M.ν * M.WL M.qL + (1 - M.ν) * M.WH M.qH := rfl
  constructor
  · intro h
    have h1 := h.2 _ hf
    rw [hv, M.value_eq] at h1
    obtain ⟨h2, h3, h4, h5⟩ :=
      (M.relaxed_le_firstBest hu ((M.feasible_iff u K).1 h.1).1).2 h1
    cases K
    simp only [moneyL, moneyH] at h2 h3 h4 h5
    subst h2 h3
    simp only [firstBest, RentPair.mk.injEq, true_and, and_true]
    constructor <;> linarith
  · rintro rfl
    refine ⟨hf, fun K' hK' => ?_⟩
    rw [hv, M.value_eq]
    exact (M.relaxed_le_firstBest hu ((M.feasible_iff u K').1 hK').1).1

/-- An instance: `S(q, θL) = 2A√q`, `S(q, θH) = 2B√q` with `A > B > 0`, costs `1` and `2`. -/
noncomputable def sqrtInformed (A B ν : ℝ) (hB : 0 < B) (hAB : B < A) (h0 : 0 < ν)
    (h1 : ν < 1) : InformedModel where
  SL := fun q => A * (2 * √q)
  SL' := fun q => A * (1 / √q)
  SH := fun q => B * (2 * √q)
  SH' := fun q => B * (1 / √q)
  θL := 1
  θH := 2
  ν := ν
  concaveL := sqrtSurplus.1.concaveFn.const_mul (hB.trans hAB)
  concaveH := sqrtSurplus.1.concaveFn.const_mul hB
  spence := fun q hq =>
    mul_lt_mul_of_pos_right hAB (one_div_pos.2 (Real.sqrt_pos.2 hq))
  θ_lt := by norm_num
  ν_pos := h0
  ν_lt := h1
  attain := by
    have hA : 0 < A := hB.trans hAB
    refine ⟨(2 * A) ^ 2, by positivity, ?_⟩
    rw [Real.sqrt_sq (by positivity)]
    field_simp
    norm_num

/-- In the instance `q̲* = A²`, `q̄* = B²/4`, and (9.7) holds iff `2A² - 4AB + B² < 0`. -/
theorem sqrtInformed_values {A B ν : ℝ} (hB : 0 < B) (hAB : B < A) (h0 : 0 < ν) (h1 : ν < 1) :
    (sqrtInformed A B ν hB hAB h0 h1).qL = A ^ 2 ∧
      (sqrtInformed A B ν hB hAB h0 h1).qH = B ^ 2 / 4 ∧
      ((sqrtInformed A B ν hB hAB h0 h1).FirstBestFails ↔ 2 * A ^ 2 - 4 * A * B + B ^ 2 < 0) := by
  have hA : 0 < A := hB.trans hAB
  set N := sqrtInformed A B ν hB hAB h0 h1 with hN
  have e1 : N.qL = A ^ 2 := by
    refine N.WL_concave.max_unique N.qL_spec (N.WL_concave.max_of_foc (by positivity) ?_)
    simp only [hN, sqrtInformed]
    rw [Real.sqrt_sq hA.le]
    field_simp
    ring
  have e2 : N.qH = B ^ 2 / 4 := by
    refine N.WH_concave.max_unique N.qH_spec (N.WH_concave.max_of_foc (by positivity) ?_)
    simp only [hN, sqrtInformed]
    rw [show B ^ 2 / 4 = (B / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  refine ⟨e1, e2, ?_⟩
  unfold FirstBestFails
  rw [e1, e2]
  simp only [WH, mimic, hN, sqrtInformed]
  rw [Real.sqrt_sq hA.le, show B ^ 2 / 4 = (B / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **The model of Proposition 9.1 is not vacuous, and (9.7) is needed in it.** For `A = 3`, `B = 2`
condition (9.7) holds and the distortion occurs; for `A = 4`, `B = 1` it fails, and in the optimal
contract neither output is distorted although the agent is strictly risk averse. -/
theorem proposition_9_1_printed_false :
    (∃ M : InformedModel, M.FirstBestFails ∧ ConcaveOn ℝ (Set.Ici 0) M.Φ) ∧
      ∃ M : InformedModel, 0 < M.qH ∧ ∀ u u' : ℝ → ℝ, UtilityFn u u' →
        ∃ K, M.Optimal u K ∧ K.qL = M.qL := by
  constructor
  · refine ⟨sqrtInformed 3 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      (sqrtInformed_values _ _ _ _).2.2.2 (by norm_num), ?_⟩
    refine sqrtSurplus.1.concaveFn.strictConcaveOn.concaveOn.congr fun q _ => ?_
    simp only [Φ, sqrtInformed]
    ring
  · refine ⟨sqrtInformed 4 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ?_, fun u u' hu => ⟨_, (InformedModel.proposition_9_1_no_conflict _ hu ?_ _).2 rfl, rfl⟩⟩
    · rw [(sqrtInformed_values _ _ _ _).2.1]; norm_num
    · rw [(sqrtInformed_values _ _ _ _).2.2]; norm_num

end InformedModel

end Incentives.LimitsExtensions
