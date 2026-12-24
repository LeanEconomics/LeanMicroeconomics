/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.TremblingHand

/-!
# Trembling-hand behaviour with uniform errors (Section 9.8.1)

Laffont and Martimort, pp. 359-360. For uniform errors on `[-b, b]` the slack has a closed form. It
shows which parts of the printed Proposition 9.8 need further conditions.

* `uniformError`: the uniform law satisfies all assumptions of the section.
* `claim_9_uniform_slack`: `ε̂ = min b ((D - b)/2)`, where `D` is the left-hand side of (9.85).
* `proposition_9_8_printed_false`: large errors; the slack is negative, and (9.85) as printed fails.
* `claim_9_trembling_printed_false`: small errors; `G(ε̂) = 1` and `q̄^BR = q̄^SB`, so that mistakes
  do not reduce the distortion.
* `proposition_9_8_instance`: a case in which all inequalities of the text hold.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- The uniform distribution on `[-b, b]`. -/
noncomputable def uniformError (b : ℝ) (hb : 0 < b) : ErrorLaw where
  G := fun x => max 0 (min 1 ((x + b) / (2 * b)))
  g := fun _ => 1 / (2 * b)
  b := b
  b_pos := hb
  cont := by fun_prop
  below := fun x hx => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  above := fun x hx => by
    have : 1 ≤ (x + b) / (2 * b) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [min_eq_left this]
    exact max_eq_right zero_le_one
  deriv := fun x h1 h2 => by
    have hd : HasDerivAt (fun x => (x + b) / (2 * b)) (1 / (2 * b)) x :=
      ((hasDerivAt_id' x).add_const b).div_const (2 * b)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    have h3 : (y + b) / (2 * b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hy.2]
    have h4 : 0 ≤ (y + b) / (2 * b) := div_nonneg (by linarith [hy.1]) (by linarith)
    rw [min_eq_right h3, max_eq_right h4]
  dens_pos := fun _ _ _ => by positivity
  hazard := fun x y _ hxy _ => by
    have h2 : (x + b) / (2 * b) ≤ (y + b) / (2 * b) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact div_le_div_of_nonneg_right (max_le_max le_rfl (min_le_min le_rfl h2)) (by positivity)

/-- `G/g = x + b`, which is strictly increasing. -/
theorem uniformError_hazard {b : ℝ} (hb : 0 < b) {x : ℝ} (h1 : -b ≤ x) (h2 : x ≤ b) :
    (uniformError b hb).G x = (x + b) / (2 * b) ∧
      (uniformError b hb).G x / (uniformError b hb).g x = x + b := by
  have h3 : (x + b) / (2 * b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 : 0 ≤ (x + b) / (2 * b) := div_nonneg (by linarith) (by linarith)
  have h5 : (uniformError b hb).G x = (x + b) / (2 * b) := by
    change max 0 (min 1 ((x + b) / (2 * b))) = _
    rw [min_eq_right h3, max_eq_right h4]
  refine ⟨h5, ?_⟩
  rw [h5]
  change (x + b) / (2 * b) / (1 / (2 * b)) = x + b
  field_simp

/-- **The slack for uniform errors**: `ε̂ = min b ((D - b)/2)`, where `D` is the left-hand side of
(9.85). So `ε̂ > 0` iff `D > b`, and `G(ε̂) < 1` iff `D < 3 b`: the claims of p. 360 hold only for
errors of an intermediate size, `D/3 < b < D`. -/
theorem claim_9_uniform_slack {M : BasicModel} {b : ℝ} (hb : 0 < b) {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M (uniformError b hb)) K) :
    slack M K = min b ((mistakeLoss M K.qi - b) / 2) ∧
      (0 < slack M K ↔ b < mistakeLoss M K.qi) ∧
      ((uniformError b hb).G (slack M K) < 1 ↔ mistakeLoss M K.qi < 3 * b) := by
  obtain ⟨-, -, -, -, -, -, -, h0, hle⟩ := proposition_9_8 h
  change -b < slack M K at h0
  change slack M K ≤ b at hle
  have e : slack M K = min b ((mistakeLoss M K.qi - b) / 2) := by
    rcases hle.eq_or_lt with h1 | h1
    · have h2 := (claim_9_trembling_corner h).1 h1
      have h3 : 3 * b ≤ mistakeLoss M K.qi := by
        by_contra hc
        push Not at hc
        obtain ⟨x, hx1, hx2⟩ := exists_between
          (max_lt (by linarith : -b < b) (by linarith : (mistakeLoss M K.qi - b) / 2 < b))
        have hx3 := (le_max_left _ _).trans_lt hx1
        have hx4 := (le_max_right _ _).trans_lt hx1
        have h4 := h2 x hx3 hx2
        rw [(uniformError_hazard hb hx3.le hx2.le).2] at h4
        linarith
      rw [h1, min_eq_left (by linarith)]
    · have h2 := equation_9_85 h h1
      rw [(uniformError_hazard hb h0.le h1.le).2] at h2
      have h3 : mistakeLoss M K.qi = slack M K + (slack M K + b) := h2
      rw [min_eq_right (by linarith)]
      linarith
  refine ⟨e, ?_, ?_⟩
  · rw [e, lt_min_iff]
    constructor
    · rintro ⟨-, h1⟩; linarith
    · intro h1; exact ⟨hb, by linarith⟩
  · rw [(uniformError b hb).lt_one_iff]
    change slack M K < b ↔ _
    rw [e, min_lt_iff]
    constructor
    · rintro (h1 | h1) <;> linarith
    · intro h1; right; linarith

/-- The model with `S(q) = 2√q`, costs 1 and 2 and `ν = 1/2`: the left-hand side of (9.85) is
between `1/4` and `4/9` at every optimal contract, for every distribution of errors. -/
theorem sqrtTremble_bounds {E : ErrorLaw} {K : RentContract ℝ}
    (h : IsBest TrembleFeasible
      (trembleValue (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) E) K) :
    1 / 4 < mistakeLoss (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) K.qi ∧
      mistakeLoss (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) K.qi ≤ 4 / 9 ∧
      1 / 9 ≤ K.qi ∧ (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)).qSB = 1 / 9 := by
  set M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num) with hM
  have out : ∀ c : ℝ, 0 < c → output M.S c = 1 / c ^ 2 := fun c hc =>
    M.surplus.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have eL : M.qL = 1 := (out 1 one_pos).trans (by norm_num)
  have eH : M.qH = 1 / 4 := (out 2 two_pos).trans (by norm_num)
  have ecV : M.cV = 3 := by
    change (2 : ℝ) + 1 / 2 / (1 - 1 / 2) * (2 - 1) = 3
    norm_num
  have eSB : M.qSB = 1 / 9 := by
    have : M.qSB = output M.S M.cV := rfl
    rw [this, ecV, out 3 (by norm_num)]
    norm_num
  have hu : K.qi < 1 / 4 := by
    rw [← eH]; exact (proposition_9_8 h).2.2.2.2.2.2.1 (by rw [eH]; norm_num)
  have hl : 1 / 9 ≤ K.qi := by rw [← eSB]; exact (claim_9_trembling_distortion h).1
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ K.qi)
  have hs0 := Real.sqrt_nonneg K.qi
  have e : mistakeLoss M K.qi = (1 - √K.qi) ^ 2 := by
    unfold mistakeLoss
    rw [eL]
    change 2 * √1 - 1 * 1 - (2 * √K.qi - 1 * K.qi) = _
    rw [Real.sqrt_one]
    linarith
  have h1 : √K.qi < 1 / 2 := by nlinarith
  have h2 : 1 / 3 ≤ √K.qi := by nlinarith
  rw [e]
  refine ⟨by nlinarith, by nlinarith, hl, eSB⟩

/-- **Proposition 9.8 as printed is false** (Laffont-Martimort, p. 360): the slack need not be
positive, and (9.85) as printed is wrong. With `S(q) = 2√q`, costs 1 and 2, `ν = 1/2` and uniform
errors on `[-1, 1]`, at every optimal contract, and there is one, the slack is negative although it
is interior, and the printed equation `D = ε̂ + D G(ε̂)/g(ε̂)` fails. -/
theorem proposition_9_8_printed_false :
    let M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let E := uniformError 1 one_pos
    (∃ K, IsBest TrembleFeasible (trembleValue M E) K) ∧
      ∀ K, IsBest TrembleFeasible (trembleValue M E) K →
        slack M K < 0 ∧ E.G (slack M K) < 1 ∧
          mistakeLoss M K.qi ≠
            slack M K + mistakeLoss M K.qi * (E.G (slack M K) / E.g (slack M K)) := by
  intro M E
  refine ⟨proposition_9_8_exists M E, fun K h => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := sqrtTremble_bounds h
  obtain ⟨e, -, h3⟩ := claim_9_uniform_slack one_pos h
  rw [min_eq_right (by linarith)] at e
  have hG : E.G (slack M K) / E.g (slack M K) = slack M K + 1 :=
    (uniformError_hazard one_pos (by linarith) (by linarith)).2
  refine ⟨by linarith, h3.2 (by linarith), fun hc => ?_⟩
  rw [hG, e] at hc
  have h4 : mistakeLoss M K.qi ^ 2 = 1 := by linarith
  nlinarith

/-- **Mistakes need not reduce the distortion** (Laffont-Martimort, p. 360, which states `G(ε̂) < 1`
and `q̄^BR > q̄^SB`). In the same model with uniform errors on `[-1/12, 1/12]` every optimal
contract has `ε̂ = ε̄`, `G(ε̂) = 1` and `q̄^BR = q̄^SB`: the principal pays the efficient type
enough to exclude mistakes. -/
theorem claim_9_trembling_printed_false :
    let M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let E := uniformError (1 / 12) (by norm_num)
    (∃ K, IsBest TrembleFeasible (trembleValue M E) K) ∧
      ∀ K, IsBest TrembleFeasible (trembleValue M E) K →
        slack M K = E.b ∧ E.G (slack M K) = 1 ∧ K.qi = M.qSB := by
  intro M E
  refine ⟨proposition_9_8_exists M E, fun K h => ?_⟩
  obtain ⟨h1, h2, h5, h6⟩ := sqrtTremble_bounds h
  obtain ⟨e, -, h3⟩ := claim_9_uniform_slack (by norm_num) h
  rw [min_eq_left (by linarith)] at e
  have hG : ¬E.G (slack M K) < 1 := fun hc => by linarith [h3.1 hc]
  have hq := claim_9_trembling_distortion h
  refine ⟨e, le_antisymm (E.mem_unit _).2 (not_lt.1 hG), ?_⟩
  by_contra hne
  exact hG ((hq.2.1 (by linarith)).1 (lt_of_le_of_ne hq.1 (Ne.symm hne)))

/-- **A case in which the text is right.** In the same model with uniform errors on `[-1/5, 1/5]`
every optimal contract has `0 < ε̂ < ε̄`, `G(ε̂) < 1` and `q̄^SB < q̄^BR < q̄*`. -/
theorem proposition_9_8_instance :
    let M := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let E := uniformError (1 / 5) (by norm_num)
    (∃ K, IsBest TrembleFeasible (trembleValue M E) K) ∧
      ∀ K, IsBest TrembleFeasible (trembleValue M E) K →
        0 < slack M K ∧ slack M K < E.b ∧ E.G (slack M K) < 1 ∧ M.qSB < K.qi ∧ K.qi < M.qH := by
  intro M E
  refine ⟨proposition_9_8_exists M E, fun K h => ?_⟩
  obtain ⟨h1, h2, h5, h6⟩ := sqrtTremble_bounds h
  obtain ⟨-, e, h3⟩ := claim_9_uniform_slack (by norm_num) h
  have hG := h3.2 (by linarith)
  have hq := claim_9_trembling_distortion h
  have h7 := (hq.2.1 (by linarith)).2 hG
  have h8 := proposition_9_8 h
  refine ⟨e.2 (by linarith), (E.lt_one_iff _).1 hG, hG, h7, h8.2.2.2.2.2.2.1 ?_⟩
  exact (by linarith : 0 < K.qi).trans_le h8.2.2.2.2.2.1

end Incentives.LimitsExtensions
