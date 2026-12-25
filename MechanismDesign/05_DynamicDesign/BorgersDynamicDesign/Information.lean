/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.InformationModel
import BorgersDynamicDesign.SeqExamples

/-!
# The role of private information

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.2 (pp. 218-224).

* `proposition_11_9`: the expected utility of the ex ante type if the signal `γ` is public. The
  proof in the book concludes that `U` is differentiable. This is false
  (`proposition_11_9_proof_printed_false`): `U` has a kink where `q̃` jumps in `τ`. The integral
  formula is true, because `U` is Lipschitz.
* `claim_11_2_equation_11_19`: the seller's profit if `γ` is public.
* `proposition_11_10`: an optimal mechanism with a private signal is also optimal with a public
  signal. `claim_11_2_same_payoffs`, `claim_11_2_a_fortiori`: the payoffs.
* `claim_11_2_reverse`, `claim_11_2_reverse_false`: the converse fails.
* `claim_11_2_no_private_information`: the static benchmark of p. 223.
* `claim_11_2_disclosure`, `claim_11_2_contract_early`: p. 224.

The results assume `SeqModel.IsSmooth` and `SeqModel.IsLipDens`; both follow from the assumptions of
p. 205 (`SeqModel.IsPrinted.smooth`, `SeqModel.IsPrinted.isLipDens`).
-/

namespace Borgers.DynamicDesign

open MeasureTheory

namespace SignalModel

variable {S : SignalModel} {K K' : SeqMechanism}

/-- Mechanisms that agree for all types and signals have the same properties if the signal is
public. -/
theorem IsFeasibleObs.congr (hK : S.IsFeasibleObs K)
    (h : ∀ τ ∈ S.anteSet, ∀ ω ∈ S.supp, K.q τ ω = K'.q τ ω ∧ K.t τ ω = K'.t τ ω) :
    S.IsFeasibleObs K' ∧ (∀ τ ∈ S.anteSet, S.U K τ = S.U K' τ) ∧
      ∀ c, S.profit K c = S.profit K' c := by
  have hU : ∀ τ' ∈ S.anteSet, ∀ τ, S.Uhat K τ' τ = S.Uhat K' τ' τ := fun τ' hτ' τ => by
    refine integral_congr_ae ?_
    filter_upwards [S.supp_ae] with ω hω
    rw [(h τ' hτ' ω hω).1, (h τ' hτ' ω hω).2]
  have hq : ∀ τ ∈ S.anteSet, K.q τ =ᵐ[S.noise] K'.q τ := fun τ hτ => by
    filter_upwards [S.supp_ae] with ω hω
    exact (h τ hτ ω hω).1
  have ht : ∀ τ ∈ S.anteSet, K.t τ =ᵐ[S.noise] K'.t τ := fun τ hτ => by
    filter_upwards [S.supp_ae] with ω hω
    exact (h τ hτ ω hω).2
  refine ⟨⟨⟨fun τ hτ ω hω => ?_, fun τ hτ => (hK.adm.meas τ hτ).congr (hq τ hτ),
    fun τ hτ => (hK.adm.pay τ hτ).congr (ht τ hτ)⟩, hK.meas.congr ?_, fun τ hτ τ' hτ' => ?_,
    fun τ hτ => ?_⟩, fun τ hτ => hU τ hτ τ, fun c => ?_⟩
  · rw [← (h τ hτ ω hω).1]
    exact hK.adm.unit τ hτ ω hω
  · filter_upwards [S.law_ae] with z hz
    exact (h z.1 hz.1 z.2 hz.2).1
  · rw [U, ← hU τ' hτ' τ, ← hU τ hτ τ]
    exact hK.ic τ hτ τ' hτ'
  · rw [U, ← hU τ hτ τ]
    exact hK.ir τ hτ
  · refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le S.ante.lo_lt_hi.le] at hτ
    have : ∫ ω, (K.t τ ω - c * K.q τ ω) ∂S.noise = ∫ ω, (K'.t τ ω - c * K'.q τ ω) ∂S.noise := by
      refine integral_congr_ae ?_
      filter_upwards [S.supp_ae] with ω hω
      rw [(h τ hτ ω hω).1, (h τ hτ ω hω).2]
    simp only [this]

end SignalModel

variable {K L : SeqMechanism} {M : SeqModel} {C C' : ℝ}

/-- The expected utilities of p. 221 in the book's notation: with a public signal the ex ante type
`τ` who reports `τ'` gets `∫_0^1 [F⁻¹(γ|τ) q̃(τ', γ) - t̃(τ', γ)] dγ`. -/
theorem claim_11_2_utility_observable (τ' τ : ℝ) : M.signal.Uhat L τ' τ =
    ∫ γ in (0 : ℝ)..1, (M.quant τ γ * L.q τ' γ - L.t τ' γ) := integral_unitLaw _

/-- **Proposition 11.9** (Börgers, pp. 221-222). If a direct mechanism `(q̃, t̃)` is incentive
compatible with observable `γ`, then
`U(τ) = U(τ̲) + ∫_{τ̲}^{τ} ∫_0^1 ∂F⁻¹(γ|s)/∂τ q̃(s, γ) dγ ds`. -/
theorem proposition_11_9 (hM : M.IsSmooth C) (hl : M.IsLipDens C')
    (hL : M.signal.IsAdmissible L) (hic : M.signal.IsICObs L) :
    IntervalIntegrable (fun s => ∫ γ in (0 : ℝ)..1, M.dquant s γ * L.q s γ) volume
      M.ante.lo M.ante.hi ∧
    ∀ τ ∈ M.anteSet, M.signal.U L τ = M.signal.U L M.ante.lo +
      ∫ s in M.ante.lo..τ, ∫ γ in (0 : ℝ)..1, M.dquant s γ * L.q s γ := by
  obtain ⟨h1, h2⟩ := hic.U_eq hL (M.signal_isSmooth hM hl)
  have e : ∀ s ∈ M.anteSet, ∫ ω, M.signal.slope s ω * L.q s ω ∂M.signal.noise =
      ∫ γ in (0 : ℝ)..1, M.dquant s γ * L.q s γ := fun s hs => by
    rw [← integral_unitLaw]
    refine integral_congr_ae ?_
    filter_upwards [(claim_11_2_quantile_deriv hM hl hs).1] with γ hγ
    change M.qslope s γ * _ = _
    rw [SeqModel.qslope, neg_div, hγ.2, neg_neg]
  refine ⟨h1.congr fun s hs => e s ?_, fun τ hτ => ?_⟩
  · have := Set.uIoc_subset_uIcc hs
    rwa [Set.uIcc_of_le M.ante.lo_lt_hi.le] at this
  · rw [h2 τ hτ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => e s ?_
    have hs' : s ∈ Set.Icc M.ante.lo τ := by
      rwa [Set.uIcc_of_le (show M.signal.ante.lo ≤ τ from hτ.1)] at hs
    exact ⟨hs'.1, hs'.2.trans hτ.2⟩

/-- **The derivative in Proposition 11.9** (Börgers, p. 222): almost everywhere `U` is
differentiable, and at every interior point of differentiability
`U'(τ) = ∫_0^1 ∂F⁻¹(γ|τ)/∂τ q̃(τ, γ) dγ`. -/
theorem proposition_11_9_deriv (hM : M.IsSmooth C) (hl : M.IsLipDens C')
    (hL : M.signal.IsAdmissible L) (hic : M.signal.IsICObs L) :
    (∀ᵐ τ, τ ∈ M.anteSet → DifferentiableAt ℝ (M.signal.U L) τ) ∧
    ∀ τ ∈ Set.Ioo M.ante.lo M.ante.hi, DifferentiableAt ℝ (M.signal.U L) τ →
      deriv (M.signal.U L) τ = ∫ γ in (0 : ℝ)..1, M.dquant τ γ * L.q τ γ := by
  have hS := M.signal_isSmooth hM hl
  constructor
  · have hac := (envelope_lipschitz_ftc M.ante.lo_lt_hi.le
      (fun x hx y hy => hic.abs_U_sub_le hL hS hx hy) fun x hx hd => hic.deriv_U hL hS hx hd).1
    have := hac.ae_differentiableAt
    rwa [Set.uIcc_of_le M.ante.lo_lt_hi.le] at this
  · intro τ hτ hd
    refine (hic.deriv_U hL hS hτ hd).trans ?_
    rw [← integral_unitLaw]
    refine integral_congr_ae ?_
    filter_upwards [(claim_11_2_quantile_deriv hM hl (Set.Ioo_subset_Icc_self hτ)).1] with γ hγ
    change M.qslope τ γ * _ = _
    rw [SeqModel.qslope, neg_div, hγ.2, neg_neg]

/-- Advance sale to the ex ante types `τ ≥ 1/2`, at the expected valuation of the type `1/2`. -/
noncomputable def kinkMechanism (a : ℝ) : SeqMechanism where
  q τ _ := if 1 / 2 ≤ τ then 1 else 0
  t τ _ := if 1 / 2 ≤ τ then 1 / 2 + a / 12 else 0

/-- **The proof of Proposition 11.9 contains a false step** (Börgers, p. 222): "`U` is
differentiable". In the model `linModel a` with `a > 0`, which for `a < 1` satisfies all assumptions
of p. 205, the mechanism `kinkMechanism a` is incentive compatible with observable `γ`, and also
with a private signal, but `U` has a kink at `τ = 1/2`, where `q̃` jumps. The two limits in the
proof give `U'(τ-) ≤ ∫ ∂F⁻¹(γ|τ)/∂τ q̃(τ, γ) dγ ≤ U'(τ+)` only. -/
theorem proposition_11_9_proof_printed_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < a) :
    (linModel a ha).signal.IsFeasibleObs (kinkMechanism a) ∧
      (kinkMechanism a).IsFeasible (linModel a ha) ∧
      ¬DifferentiableAt ℝ ((linModel a ha).signal.U (kinkMechanism a)) (1 / 2) := by
  set M := linModel a ha with hMdef
  have hanteSet : M.anteSet = Set.Icc 0 1 := rfl
  have hmean : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ γ, M.quant τ γ ∂unitLaw = 1 / 2 + a * τ / 6 :=
    fun τ hτ => by
      rw [M.integral_quant_eq, linModel_surplus_const ha hτ 1]
      change (0 : ℝ) + _ = _
      ring
  have := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure M.signal.noise := isProbabilityMeasure_unitLaw
  have hU : ∀ τ' τ, τ ∈ Set.Icc (0 : ℝ) 1 → M.signal.Uhat (kinkMechanism a) τ' τ =
      if 1 / 2 ≤ τ' then a * (τ - 1 / 2) / 6 else 0 := by
    intro τ' τ hτ
    change ∫ γ, (M.quant τ γ * (if 1 / 2 ≤ τ' then 1 else 0) -
      (if 1 / 2 ≤ τ' then 1 / 2 + a / 12 else 0)) ∂unitLaw = _
    split_ifs with h
    · simp only [mul_one]
      rw [integral_sub (M.integrable_quant τ) (integrable_const _), hmean τ hτ, integral_const,
        probReal_univ, one_smul]
      ring
    · simp
  have hmono : ∀ θ : ℝ, Monotone fun τ => (kinkMechanism a).q τ θ := by
    intro θ x y hxy
    change (if 1 / 2 ≤ x then (1 : ℝ) else 0) ≤ if 1 / 2 ≤ y then 1 else 0
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hxy) h2
    · exact zero_le_one
    · exact le_rfl
  have hq : Measurable fun z : ℝ × ℝ => (kinkMechanism a).q z.1 z.2 :=
    (hmono 0).measurable.comp measurable_fst
  have hunit : ∀ τ θ, (kinkMechanism a).q τ θ ∈ Set.Icc (0 : ℝ) 1 := fun τ θ => by
    change (if 1 / 2 ≤ τ then (1 : ℝ) else 0) ∈ _
    split_ifs <;> simp
  have hic : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ τ' ∈ Set.Icc (0 : ℝ) 1,
      M.signal.Uhat (kinkMechanism a) τ' τ ≤ M.signal.Uhat (kinkMechanism a) τ τ := by
    intro τ hτ τ' _
    rw [hU _ _ hτ, hU _ _ hτ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · nlinarith
    · nlinarith
    · exact le_rfl
  have hir : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ M.signal.Uhat (kinkMechanism a) τ τ := by
    intro τ hτ
    rw [hU _ _ hτ]
    split_ifs with h1
    · nlinarith
    · exact le_rfl
  have hpost : (kinkMechanism a).IsICPost M := fun τ _ θ _ θ' _ => le_rfl
  have hUhat : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ∀ τ, (kinkMechanism a).Uhat M τ' τ =
      M.signal.Uhat (kinkMechanism a) τ' τ := fun τ' hτ' τ =>
    (hpost.integrable_u_quant hτ' τ).2.symm
  refine ⟨⟨⟨fun τ _ γ _ => hunit τ γ, fun τ _ => measurable_const.aestronglyMeasurable,
    fun τ _ => integrable_const _⟩, hq.aestronglyMeasurable, hic, hir⟩,
    ⟨fun τ _ θ _ => hunit τ θ, hq.aestronglyMeasurable, proposition_11_2.2 ⟨hpost, ?_⟩, ?_⟩, ?_⟩
  · intro τ hτ τ' hτ'
    rw [SeqMechanism.U, hUhat τ' hτ', hUhat τ hτ]
    exact hic τ hτ τ' hτ'
  · intro τ hτ
    rw [SeqMechanism.U, hUhat τ hτ]
    exact hir τ hτ
  · intro hd
    have hev : ∀ s ∈ Set.Icc (0 : ℝ) 1, M.signal.U (kinkMechanism a) s =
        if 1 / 2 ≤ s then a * (s - 1 / 2) / 6 else 0 := fun s hs => hU s s hs
    have h1 : HasDerivWithinAt (M.signal.U (kinkMechanism a)) (a / 6) (Set.Icc (1 / 2) 1)
        (1 / 2) := by
      have : HasDerivAt (fun s : ℝ => a * (s - 1 / 2) / 6) (a / 6) (1 / 2) := by
        have := (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul a).div_const 6
        simpa using this
      refine this.hasDerivWithinAt.congr (fun s hs => ?_) ?_
      · rw [hev s ⟨by linarith [hs.1], hs.2⟩, ite_eq_left hs.1]
      · rw [hev _ ⟨by norm_num, by norm_num⟩, ite_eq_left le_rfl]
    have h2 : HasDerivWithinAt (M.signal.U (kinkMechanism a)) 0 (Set.Icc 0 (1 / 2)) (1 / 2) := by
      refine (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Icc 0 (1 / 2)) (0 : ℝ)).congr
        (fun s hs => ?_) ?_
      · rw [hev s ⟨hs.1, by linarith [hs.2]⟩]
        split_ifs with h
        · rw [le_antisymm hs.2 h]
          ring
        · rfl
      · rw [hev _ ⟨by norm_num, by norm_num⟩, ite_eq_left le_rfl]
        ring
    have u1 := h1.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩)
    have u2 := h2.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, le_rfl⟩)
    rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩)] at u1
    rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ⟨by norm_num, le_rfl⟩)] at u2
    linarith

/-- **Equations (11.18) and (11.19)** (Börgers, p. 222). With observable `γ` the seller's expected
profit is `∫∫ (ψ̃(τ, γ) - c) q̃(τ, γ) g(τ) dγ dτ - U(τ̲)`. The book has `c = 0`. -/
theorem claim_11_2_equation_11_19 (hM : M.IsSmooth C) (hl : M.IsLipDens C')
    (hL : M.signal.IsFeasibleObs L) (c : ℝ) :
    M.signal.profit L c = (∫ τ in M.ante.lo..M.ante.hi,
      (∫ γ in (0 : ℝ)..1, (M.signal.virt τ γ - c) * L.q τ γ) * M.ante.dens τ) -
        M.signal.U L M.ante.lo := by
  have := isProbabilityMeasure_unitLaw
  have := M.ante.isProbabilityMeasure
  obtain ⟨i, e⟩ := hL.ic.profit_eq hL.adm (M.signal_isSmooth hM hl) hL.meas c
  rw [e]
  have h1 : ∫ z, (M.signal.virt z.1 z.2 - c) * L.q z.1 z.2 ∂M.signal.law =
      ∫ τ in M.ante.lo..M.ante.hi,
        (∫ γ, (M.signal.virt τ γ - c) * L.q τ γ ∂unitLaw) * M.ante.dens τ := by
    refine (integral_prod (μ := M.ante.measure) (ν := unitLaw) _ i).trans ?_
    rw [M.ante.integral_eq]
  rw [h1]
  simp only [integral_unitLaw]
  rfl

/-- **"A fortiori"** (Börgers, p. 223). If a direct mechanism is feasible when `γ` is private, then
the corresponding mechanism is feasible when `γ` is public, and all ex ante types and the seller
have the same expected payoffs. No regularity is needed. -/
theorem claim_11_2_a_fortiori (hK : K.IsFeasible M) :
    M.signal.IsFeasibleObs (K.toSignal M) ∧
      (∀ τ ∈ M.anteSet, M.signal.U (K.toSignal M) τ = K.U M τ) ∧
      ∀ c, M.signal.profit (K.toSignal M) c = K.profit M c := by
  have hpost := hK.ic.1
  have hqi : ∀ τ ∈ M.anteSet, Integrable (K.q τ) (M.post τ).measure := fun τ hτ => by
    rw [SignalModel.integrable_ante_iff]
    exact (hpost.isRule hK.unit hτ).intervalIntegrable_mul (M.intervalIntegrable_dens τ _ _)
  have hti : ∀ τ ∈ M.anteSet, Integrable (K.t τ) (M.post τ).measure := fun τ hτ => by
    rw [SignalModel.integrable_ante_iff]
    exact (hpost.integral_t hK.unit hτ).2.1
  have hcomp : ∀ τ, ∀ f : ℝ → ℝ, Integrable f (M.post τ).measure →
      Integrable (fun γ => f (M.quant τ γ)) unitLaw := fun τ f hf => by
    rw [← M.map_quant τ] at hf
    exact hf.comp_measurable (M.measurable_quant_right τ)
  have hU : ∀ τ ∈ M.anteSet, M.signal.U (K.toSignal M) τ = K.U M τ := fun τ hτ =>
    (hpost.integrable_u_quant hτ τ).2
  have hadm : M.signal.IsAdmissible (K.toSignal M) :=
    ⟨fun τ hτ γ _ => hK.unit τ hτ _ (M.quant_mem τ γ),
      fun τ hτ => (hcomp τ _ (hqi τ hτ)).aestronglyMeasurable, fun τ hτ => hcomp τ _ (hti τ hτ)⟩
  refine ⟨⟨hadm, M.aestronglyMeasurable_toTypes hK.meas, fun τ hτ τ' hτ' => ?_,
    fun τ hτ => ?_⟩, hU, fun c => ?_⟩
  · rw [hU τ hτ]
    refine le_trans ?_ ((hpost.integrable_u_quant hτ' τ).2.trans_le
      ((proposition_11_2.1 hK.ic).2 τ hτ τ' hτ'))
    refine integral_mono ((hadm.integrable_mul hτ' (M.integrable_quant τ)).sub
      (hadm.pay τ' hτ')) (hpost.integrable_u_quant hτ' τ).1 fun γ => ?_
    exact hpost τ' hτ' _ (M.quant_mem τ γ) _ (M.quant_mem τ' γ)
  · rw [hU τ hτ]
    exact hK.ir τ hτ
  · refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le M.signal.ante.lo_lt_hi.le] at hτ
    have h1 := M.integral_quant τ (h := fun θ => K.t τ θ - c * K.q τ θ)
      ((hti τ hτ).sub ((hqi τ hτ).const_mul c)).aestronglyMeasurable
    exact congrArg (· * M.ante.dens τ) h1

/-- **Proposition 11.10** (Börgers, pp. 222-223). Suppose Assumption 11.1 holds. If a mechanism
`(q̃, t̃)` is optimal when `γ` is privately observed, then it is also optimal when `γ` is publicly
observed. A mechanism for a private signal is optimal if the corresponding mechanism for the types
`(τ, θ)` is (`claim_11_2_isomorphic`). -/
theorem proposition_11_10 (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular) {c : ℝ}
    (hL : (L.ofSignal M).IsProfitMax M c) : M.signal.IsProfitMaxObs L c ∧
      M.signal.profit L c = M.maxProfit c := by
  obtain ⟨hF, hU, hp⟩ := (proposition_11_8_iff hM hr c).1 hL
  obtain ⟨h1, -, h3⟩ := claim_11_2_a_fortiori hF
  obtain ⟨g1, -, g3⟩ := h1.congr (K' := L) fun τ _ γ hγ =>
    (claim_11_2_isomorphic (K := L)).2.2.1 τ γ hγ
  have hv : M.signal.profit L c = M.maxProfit c := by
    rw [← g3, h3]
    exact ((hF.profit_le hM c).2).2 ⟨hU, hp⟩
  refine ⟨⟨g1, fun K' hK' => ?_⟩, hv⟩
  rw [hv, ← hM.signal_maxProfit c]
  exact (hK'.profit_le (M.signal_isSmooth hM hl) c).1

/-- **Proposition 11.10 for a mechanism `(q, t)` in terms of `(τ, θ)`** (Börgers, pp. 222-223). -/
theorem proposition_11_10_types (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular)
    {c : ℝ} (hK : K.IsProfitMax M c) : M.signal.IsProfitMaxObs (K.toSignal M) c :=
  (proposition_11_10 hM hl hr
    ((claim_11_2_isomorphic (L := K)).2.2.2.symm.isProfitMax hK)).1

/-- **The payoffs do not depend on whether `γ` is private or public** (Börgers, p. 223). Under
Assumption 11.1 the seller has the same expected profit in every optimal mechanism with a private
signal and in every optimal mechanism with a public signal, and an optimal mechanism with a private
signal gives every ex ante type the same expected utility in the two cases. -/
theorem claim_11_2_same_payoffs (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular)
    {c : ℝ} (hK : K.IsProfitMax M c) :
    (∀ L, M.signal.IsProfitMaxObs L c → M.signal.profit L c = K.profit M c) ∧
      ∀ τ ∈ M.anteSet, M.signal.U (K.toSignal M) τ = K.U M τ := by
  obtain ⟨h1, h2, h3⟩ := claim_11_2_a_fortiori hK.1
  have h := proposition_11_10_types hM hl hr hK
  refine ⟨fun L hL => ?_, h2⟩
  rw [← h3]
  exact le_antisymm (h.2 L hL.1) (hL.2 _ h.1)

/-- The mechanism with the same allocation in which every ex ante type pays the expected value of
the original payment, whatever the signal is. -/
noncomputable def SeqMechanism.averagePay (L : SeqMechanism) : SeqMechanism where
  q := L.q
  t τ _ := ∫ γ, L.t τ γ ∂unitLaw

/-- **Transfers with a public signal are determined only in expectation** (Börgers, p. 223). If a
mechanism is optimal with observable `γ`, it stays so if every ex ante type pays the expected
payment. The new mechanism is not incentive compatible with a private signal if after some report
`τ` the probability of getting the good is larger for one signal than for another at which the
valuation is positive. -/
theorem claim_11_2_reverse {c : ℝ} (hL : M.signal.IsProfitMaxObs L c) :
    M.signal.IsProfitMaxObs L.averagePay c ∧
      (∀ τ ∈ M.anteSet, M.signal.U L.averagePay τ = M.signal.U L τ) ∧
      (∀ τ ∈ M.anteSet, ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ γ' ∈ Set.Icc (0 : ℝ) 1,
        0 < M.quant τ γ → L.q τ γ < L.q τ γ' → ¬L.averagePay.IsICSignal M) := by
  have := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure M.signal.noise := isProbabilityMeasure_unitLaw
  obtain ⟨hF, hmax⟩ := hL
  have hadm : M.signal.IsAdmissible L.averagePay :=
    ⟨hF.adm.unit, hF.adm.meas, fun τ _ => integrable_const _⟩
  have hint : ∀ τ, ∫ γ, L.averagePay.t τ γ ∂unitLaw = ∫ γ, L.t τ γ ∂unitLaw := fun τ => by
    change ∫ _γ, (∫ γ, L.t τ γ ∂unitLaw) ∂unitLaw = _
    rw [integral_const, probReal_univ, one_smul]
  have hU : ∀ τ' ∈ M.anteSet, ∀ τ,
      M.signal.Uhat L.averagePay τ' τ = M.signal.Uhat L τ' τ := fun τ' hτ' τ => by
    have i1 := hF.adm.integrable_mul hτ' (M.integrable_quant τ)
    refine (integral_sub i1 (hadm.pay τ' hτ')).trans
      (Eq.trans ?_ (integral_sub i1 (hF.adm.pay τ' hτ')).symm)
    exact congrArg _ (hint τ')
  have hprofit : M.signal.profit L.averagePay c = M.signal.profit L c := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le M.signal.ante.lo_lt_hi.le] at hτ
    have i1 := (hF.adm.integrable_q hτ).const_mul c
    refine congrArg (· * M.ante.dens τ) ((integral_sub (hadm.pay τ hτ) i1).trans
      (Eq.trans ?_ (integral_sub (hF.adm.pay τ hτ) i1).symm))
    exact congrArg (· - _) (hint τ)
  refine ⟨⟨⟨hadm, hF.meas, fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩, fun K' hK' => ?_⟩,
    fun τ hτ => hU τ hτ τ, fun τ hτ γ hγ γ' hγ' hpos hlt hic => ?_⟩
  · rw [SignalModel.U, hU τ' hτ', hU τ hτ]
    exact hF.ic τ hτ τ' hτ'
  · rw [SignalModel.U, hU τ hτ]
    exact hF.ir τ hτ
  · rw [hprofit]
    exact hmax K' hK'
  · have := hic.1 τ hτ γ hγ γ' hγ'
    have h2 := mul_lt_mul_of_pos_left hlt hpos
    simp only [SeqMechanism.averagePay] at this
    linarith

/-- **The converse of Proposition 11.10 is false** (Börgers, p. 223). In the model `linModel a`,
which satisfies Assumption 11.1, with the opportunity cost `1/2` there is a mechanism that is
optimal with observable `γ`, but is not incentive compatible if `γ` is private. -/
theorem claim_11_2_reverse_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L : SeqMechanism, (linModel a ha).signal.IsProfitMaxObs L (1 / 2) ∧
      ¬L.IsICSignal (linModel a ha) := by
  set M := linModel a ha with hMdef
  have hhi : M.hi = 1 := rfl
  have hc : (1 / 2 : ℝ) ≤ M.hi := by rw [hhi]; norm_num
  have hM := linModel_isSmooth ha
  have hr := linModel_isRegular ha
  have hcont := linModel_continuousOn_virt ha
  obtain ⟨K, hK⟩ := proposition_11_8_exists M hc
  have hopt := (proposition_11_8 hM hr hcont hc hK).1
  have hobs := proposition_11_10_types hM (SeqModel.linModel_isLipDens ha) hr hopt
  have h0 : (0 : ℝ) ∈ M.anteSet := ⟨le_rfl, zero_le_one⟩
  have hcut := (claim_11_2_cutoff hc h0 (hcont 0 h0)).2 hr
  refine ⟨_, (claim_11_2_reverse hobs).1, ?_⟩
  -- a signal with a small positive valuation
  have hvc : Filter.Tendsto (M.virt 0) (nhdsWithin 0 M.postSet) (nhds (M.virt 0 0)) :=
    hcont 0 h0 0 M.lo_mem
  have hv0 : M.virt 0 0 = 0 := M.virt_lo 0
  rw [hv0] at hvc
  have hev := hvc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hev2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      M.virt 0 θ < 1 / 2 ∧ θ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hle : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) ≤ nhdsWithin 0 M.postSet :=
      nhdsWithin_mono _ Set.Ioo_subset_Icc_self
    have h1 := (hev.filter_mono hle).and self_mem_nhdsWithin
    rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at h1
  obtain ⟨θ, hθv, hθ⟩ := hev2.exists
  have hθm : θ ∈ M.postSet := Set.Ioo_subset_Icc_self hθ
  have h1m : (1 : ℝ) ∈ M.postSet := M.hi_mem
  refine (claim_11_2_reverse hobs).2.2 0 h0 (M.F 0 θ) (M.F_mem 0 hθm) (M.F 0 1)
    (M.F_mem 0 M.hi_mem) ?_ ?_
  · rw [M.quant_F 0 hθm]
    exact hθ.1
  · change K.q 0 (M.quant 0 (M.F 0 θ)) < K.q 0 (M.quant 0 (M.F 0 1))
    rw [M.quant_F 0 hθm, M.quant_F 0 h1m, hK.alloc 0 h0 θ hθm, hK.alloc 0 h0 1 h1m,
      ite_eq_right (fun h => absurd ((hcut θ hθm).2 h) (not_le.2 hθv)),
      ite_eq_left ((hcut 1 M.hi_mem).1 (by
        have : M.virt 0 1 = 1 := M.virt_hi 0
        rw [this]; norm_num))]
    exact zero_lt_one

/-- The mechanism that sells the option to buy at the seller's cost `c`, for the fee `A`. -/
noncomputable def costOption (A c : ℝ) : Screening.DirectMechanism where
  q θ := if c ≤ θ then 1 else 0
  t θ := A + if c ≤ θ then c else 0

/-- **No private information when the contract is signed** (Börgers, p. 223). If the buyer learns
her type `θ`, with the distribution `D`, only after the contract is signed, then the seller can
extract all gains from trade: every mechanism that is individually rational in expectation gives the
seller at most `E[max(θ - c, 0)]`, and selling the option to buy at the price `c` for the fee
`E[max(θ - c, 0)]` gives exactly this, is incentive compatible, and leaves the buyer with the
expected utility zero. -/
theorem claim_11_2_no_private_information (D : MWG.MechanismDesign.TypeDensity) (c : ℝ) :
    (∀ K : Screening.DirectMechanism, K.IsUnitAlloc (Set.Icc D.lo D.hi) →
      Integrable K.q D.measure → Integrable K.t D.measure → 0 ≤ ∫ θ, K.payoff θ ∂D.measure →
      ∫ θ, (K.t θ - c * K.q θ) ∂D.measure ≤ ∫ θ, max (θ - c) 0 ∂D.measure) ∧
    (costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).IsIC Set.univ ∧
    ∫ θ, (costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).payoff θ ∂D.measure = 0 ∧
    ∫ θ, ((costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).t θ -
      c * (costOption (∫ θ, max (θ - c) 0 ∂D.measure) c).q θ) ∂D.measure =
        ∫ θ, max (θ - c) 0 ∂D.measure := by
  have := D.isProbabilityMeasure
  have hsupp : ∀ᵐ θ ∂D.measure, θ ∈ Set.Icc D.lo D.hi := mem_ae_iff.2 D.measure_compl_Icc
  have iθ : Integrable (fun θ : ℝ => θ) D.measure := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (|D.lo| + |D.hi|) ?_
    filter_upwards [hsupp] with θ h
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le D.lo, abs_nonneg D.hi, h.1]
    · linarith [le_abs_self D.hi, abs_nonneg D.lo, h.2]
  have im : Integrable (fun θ => max (θ - c) 0) D.measure :=
    (iθ.sub (integrable_const c)).pos_part
  set A := ∫ θ, max (θ - c) 0 ∂D.measure with hA
  refine ⟨fun K hu hq ht h0 => ?_, fun θ _ θ' _ => ?_, ?_, ?_⟩
  · have iq : Integrable (fun θ => θ * K.q θ) D.measure := by
      refine iθ.mul_bdd (c := 1) hq.aestronglyMeasurable ?_
      filter_upwards [hsupp] with θ h
      rw [Real.norm_eq_abs, abs_of_nonneg (hu θ h).1]
      exact (hu θ h).2
    have i1 : Integrable (fun θ => (θ - c) * K.q θ) D.measure :=
      (iq.sub (hq.const_mul c)).congr (Filter.Eventually.of_forall fun θ => by
        change θ * K.q θ - c * K.q θ = _
        ring)
    have e : ∫ θ, (K.t θ - c * K.q θ) ∂D.measure =
        (∫ θ, (θ - c) * K.q θ ∂D.measure) - ∫ θ, K.payoff θ ∂D.measure := by
      have i2 : Integrable K.payoff D.measure := iq.sub ht
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      change _ = (θ - c) * K.q θ - (θ * K.q θ - K.t θ)
      ring
    have h2 : ∫ θ, (θ - c) * K.q θ ∂D.measure ≤ A := by
      refine integral_mono_ae i1 im ?_
      filter_upwards [hsupp] with θ h
      have := hu θ h
      change (θ - c) * K.q θ ≤ max (θ - c) 0
      rcases le_total (θ - c) 0 with h' | h'
      · rw [max_eq_right h']
        nlinarith [this.1]
      · rw [max_eq_left h']
        nlinarith [this.2]
    linarith
  · simp only [Screening.DirectMechanism.payoff, costOption]
    split_ifs <;> linarith
  · have e : ∀ θ, (costOption A c).payoff θ = max (θ - c) 0 - A := fun θ => by
      simp only [Screening.DirectMechanism.payoff, costOption]
      split_ifs with h
      · rw [max_eq_left (by linarith)]
        ring
      · rw [max_eq_right (by linarith)]
        ring
    simp only [e]
    rw [integral_sub im (integrable_const _), integral_const, probReal_univ, one_smul, ← hA,
      sub_self]
  · have e : ∀ θ, (costOption A c).t θ - c * (costOption A c).q θ = A := fun θ => by
      simp only [costOption]
      split_ifs <;> ring
    simp only [e, integral_const, probReal_univ, one_smul]

/-- **The seller wants the buyer to learn as much as possible** (Börgers, p. 224). Suppose that the
seller discloses only the signal `s = φ(γ)`. Let `P` be a mechanism, with a second argument `s`, for
which no ex ante type gains by misreporting `τ`, and which every ex ante type accepts. Under
Assumption 11.1 it earns at most the profit of the optimal mechanism when the buyer privately learns
all of `γ`. (The expected utility of the ex ante type `τ` after the report `τ'` is
`E[F⁻¹(γ|τ) q(τ', φ(γ)) - t(τ', φ(γ))]`, whether or not she learns more than `φ(γ)`.) -/
theorem claim_11_2_disclosure (hM : M.IsSmooth C) (hl : M.IsLipDens C') (hr : M.IsRegular) {c : ℝ}
    (hK : K.IsProfitMax M c) (φ : ℝ → ℝ) (P : SeqMechanism)
    (hP : M.signal.IsFeasibleObs ⟨fun τ γ => P.q τ (φ γ), fun τ γ => P.t τ (φ γ)⟩) :
    M.signal.profit ⟨fun τ γ => P.q τ (φ γ), fun τ γ => P.t τ (φ γ)⟩ c ≤ K.profit M c := by
  rw [← (claim_11_2_a_fortiori hK.1).2.2 c]
  exact (proposition_11_10_types hM hl hr hK).2 _ hP

/-- **The seller likes to contract early** (Börgers, p. 224). If the buyer signs only after she has
learned `θ`, participation has to be optimal for every pair `(τ, θ)`. Every such mechanism is
feasible also when the contract is signed before `θ` is known, so it cannot earn more than the
optimal mechanism of Section 11.2.1. -/
theorem claim_11_2_contract_early {c : ℝ} (hK : K.IsProfitMax M c) {K' : SeqMechanism}
    (hq : K'.IsUnitAlloc M) (hm : K'.IsMeasurable M) (hic : K'.IsIC M)
    (hir : ∀ τ ∈ M.anteSet, ∀ θ ∈ M.postSet, 0 ≤ K'.u τ θ) :
    K'.IsFeasible M ∧ K'.profit M c ≤ K.profit M c := by
  have hF : K'.IsFeasible M := ⟨hq, hm, hic, fun τ hτ =>
    intervalIntegral.integral_nonneg M.lo_lt_hi.le fun θ hθ =>
      mul_nonneg (hir τ hτ θ hθ) (M.dens_nonneg τ θ)⟩
  exact ⟨hF, hK.2 K' hF⟩

end Borgers.DynamicDesign
