/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.BasicModel

/-!
# Trembling-hand behaviour (Section 9.8.1, Proposition 9.8)

Laffont and Martimort, pp. 358-360. In the basic model of Chapter 2 the efficient type takes his own
contract iff `U̲ ≥ Ū + Δθ q̄ + ε` (9.82), where the error `ε` has the distribution function `G` on
`[-ε̄, ε̄]`.

* `ErrorLaw`, `TrembleFeasible`, `trembleValue`: the errors and the program (P) of p. 360.
* `trembleValue_eq`: the program (P') in the slack `ε̂`.
* `proposition_9_8_exists`: an optimal contract exists.
* `proposition_9_8`: every optimal contract has `q̲ = q̲*`, `Ū = 0`, and the output (9.84).
* `equation_9_85`: the corrected condition for the slack; `claim_9_trembling_corner`,
  `claim_9_trembling_interior`: when the slack is `ε̄` or smaller.
* `claim_9_trembling_distortion`: `q̄^SB ≤ q̄^BR`, strictly iff `G(ε̂) < 1`.
* `claim_9_slack_sign`: the sign of the slack.
* `claim_9_inefficient_no_error`, `footnote_9_25`: the constraints that the program omits.

The counterexamples to the printed statement are in `TremblingUniform`.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- **The distribution of errors** (Laffont-Martimort, p. 359): `G` is a continuous distribution
function on `[-b, b]` with the density `g > 0` in the interior and `G/g` nondecreasing (the book
assumes a positive derivative of `G/g`). -/
structure ErrorLaw where
  /-- The distribution function. -/
  G : ℝ → ℝ
  /-- The density. -/
  g : ℝ → ℝ
  /-- The largest error `ε̄`. -/
  b : ℝ
  b_pos : 0 < b
  cont : Continuous G
  below : ∀ x, x ≤ -b → G x = 0
  above : ∀ x, b ≤ x → G x = 1
  deriv : ∀ x, -b < x → x < b → HasDerivAt G (g x) x
  dens_pos : ∀ x, -b < x → x < b → 0 < g x
  hazard : ∀ x y, -b < x → x ≤ y → y < b → G x / g x ≤ G y / g y

namespace ErrorLaw

variable (E : ErrorLaw)

theorem strictMonoOn : StrictMonoOn E.G (Set.Icc (-E.b) E.b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) E.cont.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(E.deriv x hx.1 hx.2).deriv]
  exact E.dens_pos x hx.1 hx.2

theorem mem_unit (x : ℝ) : 0 ≤ E.G x ∧ E.G x ≤ 1 := by
  have hb := E.b_pos
  rcases le_total x (-E.b) with h | h
  · rw [E.below x h]; norm_num
  · rcases le_total E.b x with h2 | h2
    · rw [E.above x h2]; norm_num
    · have hx : x ∈ Set.Icc (-E.b) E.b := ⟨h, h2⟩
      have h3 := E.strictMonoOn.monotoneOn (Set.left_mem_Icc.2 (by linarith)) hx h
      have h4 := E.strictMonoOn.monotoneOn hx (Set.right_mem_Icc.2 (by linarith)) h2
      rw [E.below _ le_rfl] at h3
      rw [E.above _ le_rfl] at h4
      exact ⟨h3, h4⟩

theorem pos_iff (x : ℝ) : 0 < E.G x ↔ -E.b < x := by
  have hb := E.b_pos
  constructor
  · intro h
    by_contra hc
    rw [E.below x (not_lt.1 hc)] at h
    exact lt_irrefl _ h
  · intro h
    rcases le_total E.b x with h2 | h2
    · rw [E.above x h2]; norm_num
    · have := E.strictMonoOn (Set.left_mem_Icc.2 (by linarith)) ⟨h.le, h2⟩ h
      rwa [E.below _ le_rfl] at this

theorem lt_one_iff (x : ℝ) : E.G x < 1 ↔ x < E.b := by
  have hb := E.b_pos
  constructor
  · intro h
    by_contra hc
    rw [E.above x (not_lt.1 hc)] at h
    exact lt_irrefl _ h
  · intro h
    rcases le_total x (-E.b) with h2 | h2
    · rw [E.below x h2]; norm_num
    · have := E.strictMonoOn ⟨h2, h.le⟩ (Set.right_mem_Icc.2 (by linarith)) h
      rwa [E.above _ le_rfl] at this

end ErrorLaw

variable (M : BasicModel) (E : ErrorLaw)

/-- The slack `ε̂ = U̲ - Ū - Δθ q̄` in the efficient type's incentive constraint. -/
def slack (K : RentContract ℝ) : ℝ := K.Ue - K.Ui - M.Δθ * K.qi

/-- The constraints of the program (P), p. 360: nonnegative outputs and **(9.83)**. -/
structure TrembleFeasible (K : RentContract ℝ) : Prop where
  qe_nonneg : 0 ≤ K.qe
  qi_nonneg : 0 ≤ K.qi
  equation_9_83 : 0 ≤ K.Ui

/-- The principal's payoff in the program (P), p. 360: with probability `1 - G(ε̂)` the efficient
type takes the contract of the inefficient type. -/
noncomputable def trembleValue (K : RentContract ℝ) : ℝ :=
  M.ν * E.G (slack M K) * (M.S K.qe - M.θL * K.qe - K.Ue) +
    (1 - M.ν * E.G (slack M K)) * (M.S K.qi - M.θH * K.qi - K.Ui)

/-- The left-hand side of (9.85): the loss of surplus when the efficient type produces `q`. -/
noncomputable def mistakeLoss (q : ℝ) : ℝ :=
  M.S M.qL - M.θL * M.qL - (M.S q - M.θL * q)

/-- The payoff in the slack and the output `q̄`. -/
noncomputable def reducedValue (s q : ℝ) : ℝ :=
  M.S q - M.θH * q + M.ν * E.G s * (mistakeLoss M q - s)

/-- **The choice (9.82)** (Laffont-Martimort, p. 359): the efficient type takes his contract iff the
error is at most the slack. -/
theorem equation_9_82 (K : RentContract ℝ) (ε : ℝ) :
    K.Ue ≥ K.Ui + M.Δθ * K.qi + ε ↔ ε ≤ slack M K := by
  unfold slack
  constructor <;> intro h <;> linarith

/-- **The program (P')** (Laffont-Martimort, p. 360): the payoff is the reduced payoff minus the
loss from a distorted `q̲` and minus the rent `Ū`. -/
theorem trembleValue_eq (K : RentContract ℝ) : trembleValue M E K =
    reducedValue M E (slack M K) K.qi -
      M.ν * E.G (slack M K) * (M.S M.qL - M.θL * M.qL - (M.S K.qe - M.θL * K.qe)) - K.Ui := by
  have h : K.Ue = slack M K + K.Ui + M.Δθ * K.qi := by unfold slack; ring
  unfold trembleValue reducedValue mistakeLoss
  generalize E.G (slack M K) = G
  rw [h]
  unfold BasicModel.Δθ
  ring

/-- The contract with the slack `s`, the output `q` and no other rent. -/
noncomputable def trembleContract (s q : ℝ) : RentContract ℝ := ⟨s + M.Δθ * q, M.qL, 0, q⟩

theorem trembleContract_facts {s q : ℝ} (hq : 0 ≤ q) :
    TrembleFeasible (trembleContract M s q) ∧
      trembleValue M E (trembleContract M s q) = reducedValue M E s q := by
  have h : slack M (trembleContract M s q) = s := by
    simp only [slack, trembleContract]; ring
  refine ⟨⟨M.qL_nonneg, hq, le_rfl⟩, ?_⟩
  rw [trembleValue_eq, h]
  simp only [trembleContract]
  ring

theorem mistakeLoss_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ mistakeLoss M q :=
  sub_nonneg.2 (M.qL_spec.2 q hq)

/-- `Because q̄ < q̲*, the left-hand side of (9.85) is strictly positive` (p. 360). -/
theorem claim_9_mistakeLoss_pos {q : ℝ} (hq : 0 ≤ q) (h : q < M.qL) : 0 < mistakeLoss M q :=
  sub_pos.2 ((M.surplus.net M.θL).max_strict M.qL_spec hq h.ne)

theorem trembleValue_le {K : RentContract ℝ} (h : TrembleFeasible K) :
    trembleValue M E K ≤ reducedValue M E (slack M K) K.qi := by
  rw [trembleValue_eq]
  have h1 := mul_nonneg (mul_nonneg M.ν_pos.le (E.mem_unit (slack M K)).1)
    (sub_nonneg.2 (M.qL_spec.2 K.qe h.qe_nonneg))
  simp only at h1
  linarith [h.equation_9_83]

/-- The virtual cost of the inefficient type when the probability of the efficient type's contract
is `ν G(s)`. -/
noncomputable def trembleCost (s : ℝ) : ℝ :=
  M.θH + M.ν * E.G s / (1 - M.ν * E.G s) * M.Δθ

theorem weight_mem (s : ℝ) : 0 ≤ M.ν * E.G s ∧ M.ν * E.G s ≤ M.ν ∧ 0 < 1 - M.ν * E.G s := by
  have h := E.mem_unit s
  have h1 := mul_nonneg M.ν_pos.le h.1
  have h2 := mul_le_mul_of_nonneg_left h.2 M.ν_pos.le
  rw [mul_one] at h2
  exact ⟨h1, h2, by linarith [M.ν_lt]⟩

theorem reducedValue_eq (s q : ℝ) : reducedValue M E s q =
    (1 - M.ν * E.G s) * (M.S q - trembleCost M E s * q) +
      M.ν * E.G s * (M.S M.qL - M.θL * M.qL - s) := by
  have h := (weight_mem M E s).2.2.ne'
  have e : (1 - M.ν * E.G s) * trembleCost M E s =
      (1 - M.ν * E.G s) * M.θH + M.ν * E.G s * M.Δθ := by
    unfold trembleCost
    field_simp
  have e2 : (1 - M.ν * E.G s) * (M.S q - trembleCost M E s * q) =
      (1 - M.ν * E.G s) * M.S q - ((1 - M.ν * E.G s) * trembleCost M E s) * q := by ring
  rw [e2, e]
  unfold reducedValue mistakeLoss BasicModel.Δθ
  ring

/-- **An optimal contract exists** (Laffont-Martimort, p. 360), for every distribution of errors. -/
theorem proposition_9_8_exists :
    ∃ K, IsBest TrembleFeasible (trembleValue M E) K := by
  have hb := E.b_pos
  have hν := M.ν_pos
  have hqH := M.qH_spec.1
  have hcont : ContinuousOn (fun x : ℝ × ℝ => reducedValue M E x.1 x.2)
      (Set.Icc (-E.b) E.b ×ˢ Set.Icc 0 M.qH) := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => M.S x.2)
        (Set.Icc (-E.b) E.b ×ˢ Set.Icc 0 M.qH) :=
      M.surplus.cont.comp continuousOn_snd fun x hx => Set.mem_Ici.2 hx.2.1
    have h2 : Continuous fun x : ℝ × ℝ => E.G x.1 := E.cont.comp continuous_fst
    have h3 : Continuous fun x : ℝ × ℝ => M.θH * x.2 := by fun_prop
    have h4 : Continuous fun x : ℝ × ℝ => M.θL * x.2 := by fun_prop
    exact (h1.sub h3.continuousOn).add ((continuous_const.mul h2).continuousOn.mul
      ((continuousOn_const.sub (h1.sub h4.continuousOn)).sub continuousOn_fst))
  obtain ⟨⟨s, q⟩, hx, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨by linarith, by linarith⟩, le_rfl, hqH⟩ hcont
  have hq0 : 0 ≤ q := hx.2.1
  obtain ⟨hf, hv⟩ := trembleContract_facts M E (s := s) hq0
  refine ⟨_, hf, fun K hK => ?_⟩
  rw [hv]
  refine (trembleValue_le M E hK).trans ?_
  generalize slack M K = s'
  -- reduce the slack to `[-b, b]`
  have h1 : ∃ s'' ∈ Set.Icc (-E.b) E.b, reducedValue M E s' K.qi ≤ reducedValue M E s'' K.qi := by
    rcases le_total s' (-E.b) with h | h
    · refine ⟨-E.b, ⟨le_rfl, by linarith⟩, ?_⟩
      unfold reducedValue
      rw [E.below _ h, E.below _ le_rfl]
      simp
    · rcases le_total E.b s' with h2 | h2
      · refine ⟨E.b, ⟨by linarith, le_rfl⟩, ?_⟩
        unfold reducedValue
        rw [E.above _ h2, E.above _ le_rfl]
        linarith [mul_le_mul_of_nonneg_left h2 hν.le]
      · exact ⟨s', ⟨h, h2⟩, le_rfl⟩
  obtain ⟨s'', hs'', h2⟩ := h1
  refine h2.trans ?_
  -- reduce the output to `[0, qH]`
  rcases le_total K.qi M.qH with h3 | h3
  · exact hmax (show (s'', K.qi) ∈ _ from ⟨hs'', hK.qi_nonneg, h3⟩)
  · refine le_trans ?_ (hmax (show (s'', M.qH) ∈ _ from ⟨hs'', hqH, le_rfl⟩))
    have h4 := M.qH_spec.2 K.qi hK.qi_nonneg
    simp only at h4
    obtain ⟨w1, w2, w3⟩ := weight_mem M E s''
    have h5 := mul_le_mul_of_nonneg_left h4 w3.le
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 M.Δθ_pos.le) w1
    simp only [reducedValue, mistakeLoss]
    unfold BasicModel.Δθ at h6
    linarith

variable {M E}

/-- The slack of an optimal contract maximises `G(s) (D - s)`, and the output maximises the reduced
payoff. -/
theorem tremble_optimal {K : RentContract ℝ} (h : IsBest TrembleFeasible (trembleValue M E) K) :
    0 < E.G (slack M K) ∧ K.Ui = 0 ∧ K.qe = M.qL ∧
      (∀ s, E.G s * (mistakeLoss M K.qi - s) ≤
        E.G (slack M K) * (mistakeLoss M K.qi - slack M K)) ∧
      ∀ q, 0 ≤ q → reducedValue M E (slack M K) q ≤ reducedValue M E (slack M K) K.qi := by
  have hν := M.ν_pos
  have hb := E.b_pos
  have hle := trembleValue_le M E h.1
  have hD := mistakeLoss_nonneg M h.1.qi_nonneg
  have hall : ∀ s q, 0 ≤ q → reducedValue M E s q ≤ trembleValue M E K := by
    intro s q hq
    obtain ⟨h1, h2⟩ := trembleContract_facts M E (s := s) hq
    rw [← h2]
    exact h.2 _ h1
  have hs : ∀ s, E.G s * (mistakeLoss M K.qi - s) ≤
      E.G (slack M K) * (mistakeLoss M K.qi - slack M K) := by
    intro s
    have h1 := (hall s K.qi h.1.qi_nonneg).trans hle
    unfold reducedValue at h1
    refine le_of_mul_le_mul_left ?_ hν
    linarith
  have hG : 0 < E.G (slack M K) := by
    refine lt_of_le_of_ne (E.mem_unit _).1 fun h0 => ?_
    have h1 := hs (-E.b / 2)
    rw [← h0, zero_mul] at h1
    have h2 := mul_pos ((E.pos_iff (-E.b / 2)).2 (by linarith))
      (by linarith : 0 < mistakeLoss M K.qi - -E.b / 2)
    linarith
  have h1 := hall (slack M K) K.qi h.1.qi_nonneg
  rw [trembleValue_eq] at h1
  have h2 := mul_pos hν hG
  have h3 := M.qL_spec.2 _ h.1.qe_nonneg
  simp only at h3
  have h4 := mul_nonneg h2.le (sub_nonneg.2 h3)
  have h5 := h.1.equation_9_83
  refine ⟨hG, by linarith, ?_, hs, fun q hq => (hall _ q hq).trans hle⟩
  by_contra hne
  have h6 := (M.surplus.net M.θL).max_strict M.qL_spec h.1.qe_nonneg hne
  linarith [mul_pos h2 (sub_pos.2 h6)]

/-- **Proposition 9.8** (Laffont-Martimort, p. 360), the part that is true for every distribution of
errors. In every optimal contract of the program (P): the efficient type produces `q̲*`; the
constraint (9.83) binds; `q̄^BR` is the best output for the marginal cost `θH + ν G(ε̂)/(1 - ν
G(ε̂)) Δθ`, that is, **(9.84)** if it is positive; and it is below `q̄*`, strictly if `q̄* > 0`. The
slack satisfies `-ε̄ < ε̂ ≤ ε̄`. -/
theorem proposition_9_8 {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    K.qe = M.qL ∧ K.Ui = 0 ∧ K.Ue = M.Δθ * K.qi + slack M K ∧
      OutputMax (fun q => M.S q - trembleCost M E (slack M K) * q) K.qi ∧
      (0 < K.qi → M.S' K.qi = M.θH + M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) * M.Δθ) ∧
      K.qi ≤ M.qH ∧ (0 < M.qH → K.qi < M.qH) ∧ -E.b < slack M K ∧ slack M K ≤ E.b := by
  obtain ⟨hG, hUi, hqe, hs, hq⟩ := tremble_optimal h
  obtain ⟨-, -, w3⟩ := weight_mem M E (slack M K)
  have hcost : M.θH < trembleCost M E (slack M K) := by
    have : 0 < M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) * M.Δθ :=
      mul_pos (div_pos (mul_pos M.ν_pos hG) w3) M.Δθ_pos
    unfold trembleCost
    linarith
  have hmax : OutputMax (fun q => M.S q - trembleCost M E (slack M K) * q) K.qi := by
    refine ⟨h.1.qi_nonneg, fun q hq0 => ?_⟩
    have h1 := hq q hq0
    rw [reducedValue_eq, reducedValue_eq] at h1
    exact le_of_mul_le_mul_left (by linarith) w3
  refine ⟨hqe, hUi, by unfold slack; rw [hUi]; ring, hmax, fun h0 =>
    (M.surplus.output_iff_foc h0).1 hmax, M.surplus.output_anti hcost.le M.qH_spec hmax,
    fun h0 => M.surplus.output_strictAnti hcost M.qH_spec hmax h0, (E.pos_iff _).1 hG, ?_⟩
  by_contra hc
  push Not at hc
  have h1 := hs E.b
  rw [E.above _ le_rfl, E.above _ hc.le] at h1
  linarith

/-- **(9.85), corrected** (Laffont-Martimort, p. 360). If the slack is interior,
`S(q̲*) - θL q̲* - (S(q̄) - θL q̄) = ε̂ + G(ε̂)/g(ε̂)`. The draft multiplies the last term by the
left-hand side. -/
theorem equation_9_85 {K : RentContract ℝ} (h : IsBest TrembleFeasible (trembleValue M E) K)
    (hi : slack M K < E.b) :
    M.S M.qL - M.θL * M.qL - (M.S K.qi - M.θL * K.qi) =
      slack M K + E.G (slack M K) / E.g (slack M K) := by
  obtain ⟨hG, -, -, hs, -⟩ := tremble_optimal h
  have h0 := (E.pos_iff _).1 hG
  have hd := (E.deriv _ h0 hi).mul ((hasDerivAt_id' (slack M K)).const_sub (mistakeLoss M K.qi))
  have hmax : IsLocalMax (E.G * fun s => mistakeLoss M K.qi - s) (slack M K) :=
    Filter.Eventually.of_forall hs
  have h1 := hmax.hasDerivAt_eq_zero hd
  have hg := E.dens_pos _ h0 hi
  change mistakeLoss M K.qi = _
  have h2 : E.G (slack M K) / E.g (slack M K) = mistakeLoss M K.qi - slack M K := by
    rw [div_eq_iff hg.ne']
    linarith
  linarith

/-- **An interior slack.** If `D(q̄) ≤ x + G(x)/g(x)` for some error `x < ε̄`, where `D(q̄)` is the
left-hand side of (9.85), then `ε̂ ≤ x < ε̄`, and (9.85) holds. This is so when `G/g` is unbounded
near `ε̄`. -/
theorem claim_9_trembling_interior {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) {x : ℝ} (h1 : -E.b < x) (h2 : x < E.b)
    (hx : mistakeLoss M K.qi ≤ x + E.G x / E.g x) : slack M K ≤ x := by
  obtain ⟨-, -, -, hs, -⟩ := tremble_optimal h
  have hle : slack M K ≤ E.b := (proposition_9_8 h).2.2.2.2.2.2.2.2
  by_contra hc
  push Not at hc
  have hanti : StrictAntiOn (fun s => E.G s * (mistakeLoss M K.qi - s)) (Set.Icc x E.b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by have := E.cont; fun_prop) fun y hy => ?_
    rw [interior_Icc] at hy
    have hy1 : -E.b < y := h1.trans hy.1
    have hd := (E.deriv y hy1 hy.2).mul ((hasDerivAt_id' y).const_sub (mistakeLoss M K.qi))
    have hg := E.dens_pos y hy1 hy.2
    have he : HasDerivAt (fun s => E.G s * (mistakeLoss M K.qi - s))
        (E.g y * (mistakeLoss M K.qi - y) + E.G y * -1) y := hd
    rw [he.deriv]
    have h3 : mistakeLoss M K.qi < y + E.G y / E.g y := by
      linarith [E.hazard x y h1 hy.1.le hy.2, hy.1]
    have h4 := mul_lt_mul_of_pos_left h3 hg
    have h5 : E.g y * (E.G y / E.g y) = E.G y := mul_div_cancel₀ _ hg.ne'
    linarith
  have := hanti ⟨le_rfl, h2.le⟩ ⟨hc.le, hle⟩ hc
  exact absurd (hs x) this.not_ge

/-- **The corner.** If `x + G(x)/g(x) < D(q̄)` for every error `x < ε̄`, then `ε̂ = ε̄`: the
principal pays so much that the efficient type never makes a mistake. And conversely. -/
theorem claim_9_trembling_corner {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    slack M K = E.b ↔ ∀ x, -E.b < x → x < E.b → x + E.G x / E.g x < mistakeLoss M K.qi := by
  obtain ⟨-, -, -, -, -, -, -, h0, hle⟩ := proposition_9_8 h
  constructor
  · intro he x h1 h2
    by_contra hc
    have := claim_9_trembling_interior h h1 h2 (not_lt.1 hc)
    linarith
  · intro hx
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have h1 := equation_9_85 h hlt
    have h2 := hx _ h0 hlt
    unfold mistakeLoss at h2
    linarith

/-- **The sign of the slack** (Laffont-Martimort, p. 360). The slack is positive iff the left-hand
side of (9.85) exceeds `G(0)/g(0)`. The book says that it is necessarily positive;
`proposition_9_8_printed_false` is a counterexample. -/
theorem claim_9_slack_sign {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    0 < slack M K ↔ E.G 0 / E.g 0 < mistakeLoss M K.qi := by
  have hb := E.b_pos
  have h0 := (proposition_9_8 h).2.2.2.2.2.2.2.1
  constructor
  · intro hs
    by_contra hc
    have := claim_9_trembling_interior h (x := 0) (by linarith) hb (by linarith)
    linarith
  · intro hD
    by_contra hc
    push Not at hc
    have h1 := equation_9_85 h (by linarith)
    have h2 := E.hazard _ 0 h0 hc hb
    unfold mistakeLoss at hD
    linarith

/-- **The distortion compared with Chapter 2** (Laffont-Martimort, p. 360): `q̄^BR ≥ q̄^SB`. For a
positive `q̄^BR` the inequality is strict iff `G(ε̂) < 1`, iff `ε̂ < ε̄`. The book asserts `G(ε̂) <
1` without conditions. -/
theorem claim_9_trembling_distortion {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) :
    M.qSB ≤ K.qi ∧ (0 < K.qi → (M.qSB < K.qi ↔ E.G (slack M K) < 1)) ∧
      (E.G (slack M K) < 1 ↔ slack M K < E.b) := by
  obtain ⟨-, -, -, hmax, -⟩ := proposition_9_8 h
  obtain ⟨-, w2, w3⟩ := weight_mem M E (slack M K)
  have hν' := M.one_sub_ν_pos
  have hc : trembleCost M E (slack M K) ≤ M.cV := by
    unfold trembleCost BasicModel.cV
    have : M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) ≤ M.ν / (1 - M.ν) :=
      div_le_div₀ M.ν_pos.le w2 hν' (by linarith)
    linarith [mul_le_mul_of_nonneg_right this M.Δθ_pos.le]
  refine ⟨M.surplus.output_anti hc hmax M.qSB_spec, fun h0 => ⟨fun hlt => ?_, fun hlt => ?_⟩,
    E.lt_one_iff _⟩
  · refine lt_of_le_of_ne (E.mem_unit _).2 fun h1 => ?_
    have : trembleCost M E (slack M K) = M.cV := by
      unfold trembleCost BasicModel.cV; rw [h1, mul_one]
    rw [this] at hmax
    exact hlt.ne ((M.surplus.net M.cV).max_unique M.qSB_spec hmax)
  · have h2 : M.ν * E.G (slack M K) < M.ν := mul_lt_of_lt_one_right M.ν_pos hlt
    have h3 : trembleCost M E (slack M K) < M.cV := by
      unfold trembleCost BasicModel.cV
      have : M.ν * E.G (slack M K) / (1 - M.ν * E.G (slack M K)) < M.ν / (1 - M.ν) :=
        div_lt_div₀ h2 (by linarith) M.ν_pos.le hν'
      linarith [mul_lt_mul_of_pos_right this M.Δθ_pos]
    exact M.surplus.output_strictAnti h3 hmax M.qSB_spec h0

/-- **The inefficient type makes no mistake** (Laffont-Martimort, p. 359), if errors are small, in
the sense `2 ε̄ ≤ Δθ (q̲* - q̄*)`: for every error in `[-ε̄, ε̄]` he takes his own contract. -/
theorem claim_9_inefficient_no_error {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) (hb : 2 * E.b ≤ M.Δθ * (M.qL - M.qH))
    {ε : ℝ} (hε : ε ≤ E.b) : K.Ui ≥ K.Ue - M.Δθ * K.qe + ε := by
  obtain ⟨h1, h2, h3, -, -, h4, -, -, h5⟩ := proposition_9_8 h
  rw [h1, h2, h3]
  linarith [mul_le_mul_of_nonneg_left h4 M.Δθ_pos.le]

/-- **Footnote 25** (Laffont-Martimort, p. 360): if `ε̄ < Δθ q̄^SB`, the efficient type's
participation constraint, which the program omits, holds strictly at every optimal contract. -/
theorem footnote_9_25 {K : RentContract ℝ}
    (h : IsBest TrembleFeasible (trembleValue M E) K) (hb : E.b < M.Δθ * M.qSB) :
    0 < E.G (slack M K) * K.Ue + (1 - E.G (slack M K)) * (K.Ui + M.Δθ * K.qi) := by
  obtain ⟨-, h2, h3, -, -, -, -, h5, -⟩ := proposition_9_8 h
  have h6 := mul_le_mul_of_nonneg_left (claim_9_trembling_distortion h).1 M.Δθ_pos.le
  have hG := E.mem_unit (slack M K)
  have h7 : -E.b ≤ E.G (slack M K) * slack M K := by
    have h8 := mul_le_mul_of_nonneg_left h5.le hG.1
    have h9 := mul_le_mul_of_nonneg_right hG.2 E.b_pos.le
    linarith
  have e : E.G (slack M K) * K.Ue + (1 - E.G (slack M K)) * (K.Ui + M.Δθ * K.qi) =
      M.Δθ * K.qi + E.G (slack M K) * slack M K := by rw [h2, h3]; ring
  rw [e]
  linarith

end Incentives.LimitsExtensions
