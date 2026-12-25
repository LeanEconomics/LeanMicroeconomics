/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqEnvelope

/-!
# Sequential screening: implementable allocation rules

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.1 (pp. 210-215).

* `proposition_11_6`: an allocation rule that is increasing in `τ` and `θ` can be implemented, with
  the transfers of Proposition 11.5 and any value of `t(τ̲, θ̲)`; `proposition_11_6_transfer`.
* `claim_11_2_ic_iff`: the exact condition. A direct mechanism is incentive compatible iff it
  satisfies (11.1), the envelope formula for `U`, and an integrated form of monotonicity in `τ`.
* `claim_11_2_not_monotone`: incentive compatibility does not imply that `q` is increasing in `τ`
  (stated without example on pp. 210 and 214): the converse of Proposition 11.6 is false.
* `proposition_11_4_i_printed_false_at_end`: the formula of Proposition 11.4(i) can fail for the
  one-sided derivative at the lowest ex ante type.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

variable {K : SeqMechanism} {M : SeqModel} {C : ℝ}

/-- The mechanism with the allocation rule `q` and the transfers of Proposition 11.5. -/
noncomputable def SeqModel.implement (M : SeqModel) (q : ℝ → ℝ → ℝ) (c : ℝ) : SeqMechanism :=
  ⟨q, M.transfer q c⟩

theorem SeqModel.implement_u {q : ℝ → ℝ → ℝ} (c τ θ : ℝ) :
    (M.implement q c).u τ θ = -M.fee q c τ + ∫ x in M.lo..θ, q τ x := by
  change θ * q τ θ - (M.fee q c τ + θ * q τ θ - ∫ x in M.lo..θ, q τ x) = _
  ring

theorem SeqModel.implement_isICPost {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (c : ℝ) : (M.implement q c).IsICPost M := by
  intro τ hτ
  refine (Screening.DirectMechanism.isIC_iff_payoff (K := (M.implement q c).slice τ)).2
    ⟨(hq τ hτ).1, fun θ _ => ?_⟩
  change (M.implement q c).u τ θ = (M.implement q c).u τ M.lo + ∫ x in M.lo..θ, q τ x
  rw [M.implement_u, M.implement_u, intervalIntegral.integral_same]
  ring

theorem SeqModel.implement_isUnitAlloc {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (c : ℝ) : (M.implement q c).IsUnitAlloc M := fun τ hτ => (hq τ hτ).2

theorem SeqModel.implement_t_lowest (q : ℝ → ℝ → ℝ) (c : ℝ) :
    (M.implement q c).t M.ante.lo M.lo = c := by
  change M.fee q c M.ante.lo + _ - _ = c
  simp [SeqModel.fee]

theorem SeqModel.implement_U {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ)) (c : ℝ)
    {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    (M.implement q c).U M τ = (M.implement q c).U M M.ante.lo -
      ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, q s θ * M.dF s θ := by
  have hp := M.implement_isICPost hq c
  have hu := M.implement_isUnitAlloc hq c
  have h1 : (M.implement q c).U M τ = _ := hp.Uhat_eq hu hτ τ
  have h2 : (M.implement q c).U M M.ante.lo = _ := hp.Uhat_eq hu M.ante_lo_mem M.ante.lo
  rw [h1, h2, M.implement_u, M.implement_u, SeqModel.fee_eq hq c hτ,
    SeqModel.fee_eq hq c M.ante_lo_mem]
  simp only [intervalIntegral.integral_same]
  change _ + M.surplus (q τ) τ = _ + M.surplus (q M.ante.lo) M.ante.lo - _
  ring

/-- The payoff `U(τ̲)` of the lowest ex ante type under the transfers of Proposition 11.5. -/
theorem SeqModel.implement_U_lowest {q : ℝ → ℝ → ℝ} (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (c : ℝ) : (M.implement q c).U M M.ante.lo =
      M.lo * q M.ante.lo M.lo - c + M.surplus (q M.ante.lo) M.ante.lo := by
  have h2 : (M.implement q c).U M M.ante.lo = _ :=
    (M.implement_isICPost hq c).Uhat_eq (M.implement_isUnitAlloc hq c) M.ante_lo_mem M.ante.lo
  rw [h2, M.implement_u, SeqModel.fee_eq hq c M.ante_lo_mem]
  simp only [intervalIntegral.integral_same]
  change _ + M.surplus (q M.ante.lo) M.ante.lo = _
  ring

/-- **The exact condition for incentive compatibility** (not in the book, which has the necessary
conditions of Propositions 11.3-11.5 and the sufficient one of Proposition 11.6). A direct mechanism
is incentive compatible iff (11.1) holds, `U` satisfies the envelope formula, and for all `τ`, `τ'`
the marginal utility under the own allocation exceeds that under the allocation of `τ'` on average
over the types between `τ'` and `τ`. The last integral is `ΔU` on p. 215. -/
theorem claim_11_2_ic_iff (hM : M.IsSmooth C) (hq : K.IsUnitAlloc M) :
    K.IsIC M ↔ K.IsICPost M ∧
      (IntervalIntegrable (fun s => M.marg (K.q s) s) volume M.ante.lo M.ante.hi ∧
        ∀ τ ∈ M.anteSet, K.U M τ = K.U M M.ante.lo -
          ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, K.q s θ * M.dF s θ) ∧
      ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet,
        0 ≤ ∫ s in τ'..τ, (M.marg (K.q s) s - M.marg (K.q τ') s) := by
  have key : K.IsICPost M → (IntervalIntegrable (fun s => M.marg (K.q s) s) volume
      M.ante.lo M.ante.hi ∧ ∀ τ ∈ M.anteSet, K.U M τ = K.U M M.ante.lo -
        ∫ s in M.ante.lo..τ, ∫ θ in M.lo..M.hi, K.q s θ * M.dF s θ) →
      ∀ τ ∈ M.anteSet, ∀ τ' ∈ M.anteSet, K.U M τ - K.Uhat M τ' τ =
        ∫ s in τ'..τ, (M.marg (K.q s) s - M.marg (K.q τ') s) := by
    intro hp hU τ hτ τ' hτ'
    have hr := hp.isRule hq hτ'
    have hsub : ∀ x ∈ M.anteSet, ∀ y ∈ M.anteSet,
        Set.uIcc x y ⊆ Set.uIcc M.ante.lo M.ante.hi := fun x hx y hy => by
      rw [Set.uIcc_of_le M.ante.lo_lt_hi.le]
      exact Set.uIcc_subset_Icc hx hy
    obtain ⟨i1, e1⟩ := hM.integral_marg hr
    have hv : ∀ x ∈ M.anteSet, K.U M x = K.U M M.ante.lo +
        ∫ s in M.ante.lo..x, M.marg (K.q s) s := fun x hx => by
      rw [hU.2 x hx]
      unfold SeqModel.marg
      rw [intervalIntegral.integral_neg]
      ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hU.1.mono_set (hsub _ M.ante_lo_mem _ hτ')) (hU.1.mono_set (hsub _ hτ' _ hτ))
    rw [intervalIntegral.integral_sub (hU.1.mono_set (hsub _ hτ' _ hτ))
      (i1.mono_set (hsub _ hτ' _ hτ)), e1 τ' hτ' τ hτ]
    have e2 := hp.Uhat_eq hq hτ' τ
    have e3 : K.U M τ' = _ := hp.Uhat_eq hq hτ' τ'
    have e4 := hv τ hτ
    have e5 := hv τ' hτ'
    linarith
  constructor
  · intro h
    have hU := proposition_11_4_payoff hM hq h
    refine ⟨h.1, hU, fun τ hτ τ' hτ' => ?_⟩
    rw [← key h.1 hU τ hτ τ' hτ', sub_nonneg]
    exact (proposition_11_2.1 h).2 τ hτ τ' hτ'
  · rintro ⟨hp, hU, hm⟩
    refine proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩
    rw [← sub_nonneg, key hp hU τ hτ τ' hτ']
    exact hm τ hτ τ' hτ'

/-- A sufficient condition: for every ex ante type the marginal utility at `s` is larger under the
allocation of `s` than under that of a lower type, and smaller than under that of a higher type. -/
theorem SeqModel.implement_isIC (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, M.IsRule (q τ))
    (hv : IntervalIntegrable (fun s => M.marg (q s) s) volume M.ante.lo M.ante.hi)
    (hlow : ∀ τ ∈ M.anteSet, ∀ s ∈ M.anteSet, τ ≤ s → M.marg (q τ) s ≤ M.marg (q s) s)
    (hhigh : ∀ τ ∈ M.anteSet, ∀ s ∈ M.anteSet, s ≤ τ → M.marg (q s) s ≤ M.marg (q τ) s)
    (c : ℝ) : (M.implement q c).IsIC M := by
  refine (claim_11_2_ic_iff hM (M.implement_isUnitAlloc hq c)).2
    ⟨M.implement_isICPost hq c, ⟨hv, fun τ hτ => M.implement_U hq c hτ⟩, fun τ hτ τ' hτ' => ?_⟩
  change 0 ≤ ∫ s in τ'..τ, (M.marg (q s) s - M.marg (q τ') s)
  rcases le_total τ' τ with hle | hle
  · exact intervalIntegral.integral_nonneg hle fun s hs =>
      sub_nonneg.2 (hlow τ' hτ' s ⟨hτ'.1.trans hs.1, hs.2.trans hτ.2⟩ hs.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hle fun s hs => by
      rw [neg_sub]
      exact sub_nonneg.2 (hhigh τ' hτ' s ⟨hτ.1.trans hs.1, hs.2.trans hτ'.2⟩ hs.2)

/-- The marginal utility under the own allocation is integrable if `q` is jointly measurable. -/
theorem SeqModel.IsSmooth.intervalIntegrable_marg (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (hm : AEStronglyMeasurable (fun z : ℝ × ℝ => q z.1 z.2) M.rect) :
    IntervalIntegrable (fun s => M.marg (q s) s) volume M.ante.lo M.ante.hi := by
  refine (M.intervalIntegrable_inner (h := fun τ θ => q τ θ * M.dF τ θ)
    (M.integrable_rect_of_bound (hm.mul hM.aestronglyMeasurable_dF) C fun τ hτ θ hθ => ?_)).neg
  change |q τ θ * M.dF τ θ| ≤ C
  rw [abs_mul, abs_of_nonneg (hq τ hτ θ hθ).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq τ hτ θ hθ).2).trans (hM.bound τ hτ θ hθ)

/-- **Proposition 11.6 with the transfers** (Börgers, p. 215). If `q` is increasing in `τ` and `θ`,
then with the transfers of Proposition 11.5, for any value `c` of `t(τ̲, θ̲)`, the direct mechanism
is incentive compatible. -/
theorem proposition_11_6_transfer (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet) (c : ℝ) :
    (M.implement q c).IsIC M ∧ (M.implement q c).t M.ante.lo M.lo = c := by
  have hr : ∀ τ ∈ M.anteSet, M.IsRule (q τ) := fun τ hτ => ⟨h1 τ hτ, hq τ hτ⟩
  refine ⟨M.implement_isIC hM hr (hM.intervalIntegrable_marg hq
    (M.aestronglyMeasurable_of_monotone h1 h2)) (fun τ hτ s hs hle => ?_)
    (fun τ hτ s hs hle => ?_) c, M.implement_t_lowest q c⟩
  · exact hM.marg_mono (hr τ hτ) (hr s hs) hs fun θ hθ => h2 θ hθ hτ hs hle
  · exact hM.marg_mono (hr s hs) (hr τ hτ) hs fun θ hθ => h2 θ hθ hs hτ hle

/-- **Proposition 11.6** (Börgers, p. 215). If `q` is increasing in `τ` and in `θ`, then there is a
transfer schedule `t` such that `(q, t)` is incentive compatible. -/
theorem proposition_11_6 (hM : M.IsSmooth C) {q : ℝ → ℝ → ℝ}
    (hq : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, q τ θ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ τ ∈ M.anteSet, MonotoneOn (q τ) M.postSet)
    (h2 : ∀ θ ∈ M.postSet, MonotoneOn (fun τ => q τ θ) M.anteSet) :
    ∃ t : ℝ → ℝ → ℝ, (⟨q, t⟩ : SeqMechanism).IsIC M :=
  ⟨M.transfer q 0, (proposition_11_6_transfer hM hq h1 h2 0).1⟩

/-! ### Threshold rules -/

/-- `r` is the allocation of a posted price `p` for the ex post types; the type `p` itself may be
treated in either way. -/
def SeqModel.IsThreshold (M : SeqModel) (r : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ θ ∈ M.postSet, (θ < p → r θ = 0) ∧ (p < θ → r θ = 1)

theorem SeqModel.IsThreshold.integral_eq {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hp : p ∈ M.postSet) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume M.lo M.hi) :
    IntervalIntegrable (fun θ => r θ * w θ) volume M.lo M.hi ∧
      ∫ θ in M.lo..M.hi, r θ * w θ = ∫ θ in p..M.hi, w θ := by
  have hne : ∀ᵐ θ : ℝ, θ ≠ p := by simp [ae_iff]
  have hsub1 : Set.uIcc M.lo p ⊆ Set.uIcc M.lo M.hi := Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.Icc_subset_uIcc hp)
  have hsub2 : Set.uIcc p M.hi ⊆ Set.uIcc M.lo M.hi := Set.uIcc_subset_uIcc
    (Set.Icc_subset_uIcc hp) Set.right_mem_uIcc
  have a1 : ∀ᵐ θ, θ ∈ Set.uIoc M.lo p → r θ * w θ = 0 := by
    filter_upwards [hne] with θ hθ hm
    rw [Set.uIoc_of_le hp.1] at hm
    rw [(h θ ⟨hm.1.le, hm.2.trans hp.2⟩).1 (lt_of_le_of_ne hm.2 hθ), zero_mul]
  have a2 : ∀ᵐ θ, θ ∈ Set.uIoc p M.hi → r θ * w θ = w θ := by
    refine Filter.Eventually.of_forall fun θ hm => ?_
    rw [Set.uIoc_of_le hp.2] at hm
    rw [(h θ ⟨hp.1.trans hm.1.le, hm.2⟩).2 hm.1, one_mul]
  have i1 : IntervalIntegrable (fun θ => r θ * w θ) volume M.lo p := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [a1] with θ hθ hm using (hθ hm).symm
  have i2 : IntervalIntegrable (fun θ => r θ * w θ) volume p M.hi := by
    refine (hw.mono_set hsub2).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [a2] with θ hθ hm using (hθ hm).symm
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae a1, intervalIntegral.integral_congr_ae a2]
  simp

theorem SeqModel.IsThreshold.surplus_eq {r : ℝ → ℝ} {p : ℝ} (h : M.IsThreshold r p)
    (hp : p ∈ M.postSet) (τ : ℝ) : M.surplus r τ = ∫ θ in p..M.hi, (1 - M.F τ θ) :=
  (h.integral_eq hp (SeqModel.intervalIntegrable_one_sub_F τ)).2

theorem SeqModel.IsThreshold.marg_eq (hM : M.IsSmooth C) {r : ℝ → ℝ} {p : ℝ}
    (h : M.IsThreshold r p) (hp : p ∈ M.postSet) {τ : ℝ} (hτ : τ ∈ M.anteSet) :
    M.marg r τ = -∫ θ in p..M.hi, M.dF τ θ := by
  rw [SeqModel.marg, (h.integral_eq hp (hM.intervalIntegrable_dF hτ)).2]

/-- `∫_p^1 (1 - F(θ|τ)) dθ` in the model `linModel a`. -/
theorem linModel_integral {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ p : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ in p..1, (1 - (linModel a ha).F τ θ) =
      (1 - p) ^ 2 / 2 + a * τ * (1 / 6 - p ^ 2 / 2 + p ^ 3 / 3) := by
  have e : ∫ θ in p..1, (1 - (linModel a ha).F τ θ) =
      ∫ θ in p..1, (1 - (θ + a * τ * (θ ^ 2 - θ))) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hp.2] at hθ
    simp only [linModel_F ha hτ ⟨hp.1.trans hθ.1, hθ.2⟩]
  have hd : ∀ x ∈ Set.uIcc p 1, HasDerivAt
      (fun x : ℝ => x - (x ^ 2 / 2 + a * τ * (x ^ 3 / 3 - x ^ 2 / 2)))
      (1 - (x + a * τ * (x ^ 2 - x))) x := fun x _ => by
    have h1 := (((hasDerivAt_id' x).pow 3).div_const 3).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)
    have h2 := ((hasDerivAt_id' x).pow 2).div_const 2
    have h3 := (hasDerivAt_id' x).sub (h2.add (h1.const_mul (a * τ)))
    convert h3 using 1
    norm_num
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem linModel_surplus_threshold {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ p : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {r : ℝ → ℝ}
    (h : (linModel a ha).IsThreshold r p) : (linModel a ha).surplus r τ =
      (1 - p) ^ 2 / 2 + a * τ * (1 / 6 - p ^ 2 / 2 + p ^ 3 / 3) :=
  (h.surplus_eq hp τ).trans (linModel_integral ha hτ hp)

theorem linModel_surplus_const {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (linModel a ha).surplus (fun _ => x) τ = x * (1 / 2 + a * τ / 6) := by
  have := linModel_integral ha hτ ⟨le_rfl, zero_le_one⟩
  rw [SeqModel.surplus, intervalIntegral.integral_const_mul]
  change x * ∫ θ in (0 : ℝ)..1, (1 - (linModel a ha).F τ θ) = _
  rw [this]
  ring

/-! ### Two examples -/

/-- Ex ante types below `1/2` may buy at the price `1/2` after learning `θ`; the others pay `1/8`
and get the good with probability `1/2`. -/
noncomputable def switchMechanism : SeqMechanism where
  q τ θ := if τ < 1 / 2 then (if θ < 1 / 2 then 0 else 1) else 1 / 2
  t τ θ := if τ < 1 / 2 then (if θ < 1 / 2 then 0 else 1 / 2) else 1 / 8

/-- **Incentive compatibility does not imply that `q` is increasing in the ex ante type** (Börgers,
pp. 210 and 214, stated without an example); the converse of Proposition 11.6 is false. In the
model with `F(θ|τ) = θ + a τ (θ² - θ)`, which for `0 < a < 1` satisfies all assumptions of p. 205,
`switchMechanism` is incentive compatible and individually rational, but every ex post type above
`1/2` gets the good with probability `1` after a report `τ < 1/2` and with probability `1/2` after a
higher report. -/
theorem claim_11_2_not_monotone {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    switchMechanism.IsUnitAlloc (linModel a ha) ∧ switchMechanism.IsIC (linModel a ha) ∧
      switchMechanism.IsIR (linModel a ha) ∧
      ∀ τ < 1 / 2, ∀ τ' ≥ 1 / 2, ∀ θ ≥ 1 / 2,
        switchMechanism.q τ' θ < switchMechanism.q τ θ := by
  have hu : switchMechanism.IsUnitAlloc (linModel a ha) := fun τ _ θ _ => by
    simp only [switchMechanism]
    split_ifs <;> norm_num
  have hp : switchMechanism.IsICPost (linModel a ha) := fun τ _ θ _ θ' _ => by
    simp only [switchMechanism, SeqMechanism.u]
    split_ifs <;> linarith
  have hU : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      switchMechanism.Uhat (linModel a ha) τ' τ = 1 / 8 + a * τ / 12 := by
    intro τ' hτ' τ hτ
    rw [hp.Uhat_eq hu hτ' τ]
    by_cases h : τ' < 1 / 2
    · rw [linModel_surplus_threshold ha hτ (p := 1 / 2) ⟨by norm_num, by norm_num⟩ fun θ _ =>
        ⟨fun h1 => by simp only [switchMechanism, h, h1, ↓reduceIte],
          fun h1 => by simp only [switchMechanism, h, not_lt.2 h1.le, ↓reduceIte]⟩]
      have : (linModel a ha).lo < 1 / 2 := by change (0 : ℝ) < 1 / 2; norm_num
      simp only [SeqMechanism.u, switchMechanism, h, this, ↓reduceIte]
      ring
    · have e : switchMechanism.q τ' = fun _ => 1 / 2 := by
        funext θ
        simp only [switchMechanism, h, ↓reduceIte]
      rw [e, linModel_surplus_const ha hτ]
      simp only [SeqMechanism.u, switchMechanism, h, ↓reduceIte]
      change 0 * _ - _ + _ = _
      ring
  refine ⟨hu, proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩, fun τ hτ => ?_,
    fun τ hτ τ' hτ' θ hθ => ?_⟩
  · rw [SeqMechanism.U, hU τ' hτ' τ hτ, hU τ hτ τ hτ]
  · rw [SeqMechanism.U, hU τ hτ τ hτ]
    have := mul_nonneg ha.1 hτ.1
    change 0 ≤ a * τ at this
    linarith
  · simp only [switchMechanism, hτ, not_lt.2 hτ', not_lt.2 hθ, ↓reduceIte]
    norm_num

/-- All ex ante types but the lowest buy the good at the price `1/2` before they learn `θ`. -/
noncomputable def advanceSaleExceptLowest : SeqMechanism where
  q τ _ := if τ = 0 then 0 else 1
  t τ _ := if τ = 0 then 0 else 1 / 2

/-- **The formula of Proposition 11.4(i) can fail at the lowest ex ante type** (Börgers, p. 212). In
the model `linModel a` with `a > 0` the mechanism `advanceSaleExceptLowest` is incentive compatible
and individually rational, and `U` has at `τ = 0` the one-sided derivative `a/6`, but
`-∫ q(0, θ) ∂F(θ|0)/∂τ dθ = 0`. -/
theorem proposition_11_4_i_printed_false_at_end {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h0 : 0 < a) : advanceSaleExceptLowest.IsUnitAlloc (linModel a ha) ∧
      advanceSaleExceptLowest.IsIC (linModel a ha) ∧
      advanceSaleExceptLowest.IsIR (linModel a ha) ∧
      HasDerivWithinAt (advanceSaleExceptLowest.U (linModel a ha)) (a / 6) (Set.Icc 0 1) 0 ∧
      -∫ θ in (0 : ℝ)..1, advanceSaleExceptLowest.q 0 θ * (linModel a ha).dF 0 θ ≠ a / 6 := by
  have hu : advanceSaleExceptLowest.IsUnitAlloc (linModel a ha) := fun τ _ θ _ => by
    simp only [advanceSaleExceptLowest]
    split_ifs <;> norm_num
  have hp : advanceSaleExceptLowest.IsICPost (linModel a ha) := fun τ _ θ _ θ' _ => by
    simp only [advanceSaleExceptLowest, SeqMechanism.u]
    exact le_rfl
  have hU : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      advanceSaleExceptLowest.Uhat (linModel a ha) τ' τ = if τ' = 0 then 0 else a * τ / 6 := by
    intro τ' hτ' τ hτ
    rw [hp.Uhat_eq hu hτ' τ]
    have e : advanceSaleExceptLowest.q τ' = fun _ => if τ' = 0 then 0 else 1 := rfl
    rw [e, linModel_surplus_const ha hτ]
    simp only [SeqMechanism.u, advanceSaleExceptLowest]
    change 0 * _ - _ + _ = _
    split_ifs <;> ring
  have hUU : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      advanceSaleExceptLowest.U (linModel a ha) τ = a * τ / 6 := fun τ hτ => by
    rw [SeqMechanism.U, hU τ hτ τ hτ]
    split_ifs with h
    · rw [h]
      ring
    · rfl
  have hnn : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a * τ / 6 := fun τ hτ => by
    have := mul_nonneg ha.1 hτ.1
    linarith
  refine ⟨hu, proposition_11_2.2 ⟨hp, fun τ hτ τ' hτ' => ?_⟩, fun τ hτ => ?_, ?_, ?_⟩
  · rw [hUU τ hτ, hU τ' hτ' τ hτ]
    split_ifs
    · exact hnn τ hτ
    · exact le_rfl
  · rw [hUU τ hτ]
    exact hnn τ hτ
  · have h1 : HasDerivAt (fun τ : ℝ => a * τ / 6) (a / 6) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul a).div_const 6
      simpa using this
    exact h1.hasDerivWithinAt.congr hUU (hUU 0 ⟨le_rfl, zero_le_one⟩)
  · simp only [advanceSaleExceptLowest, ↓reduceIte, zero_mul, intervalIntegral.integral_zero,
      neg_zero]
    exact (by positivity : (0 : ℝ) < a / 6).ne

end Borgers.DynamicDesign
