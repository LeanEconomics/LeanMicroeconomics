/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqAuction
import BorgersDynamicDesign.SeqExamples
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Proposition 11.11 as printed, and the special case of the handicap auction

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (pp. 226-227).

* `claim_11_2_many_instance`: two buyers of the type `linModel a` satisfy all hypotheses of
  Proposition 11.11.
* `proposition_11_11_printed_false`: the "only if" fails for single profiles of types.
* `SeqModel.shift`, `proposition_11_11_ties_printed_false`: the "if" fails if virtual valuations are
  only weakly increasing: the rule (i) keeps the good at ties, which can have positive probability.
* `claim_11_2_handicap_printed_false`: the special case of p. 227, in which
  `(∂F_i/∂τ_i)/f_i` does not depend on `θ_i`, cannot occur under the assumptions of p. 224. The
  handicap auction for models in which it does occur is in `SeqAuctionHandicap`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

namespace SeqAuction

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : SeqAuction ι} {M : ι → SeqModel}

/-- A change of the allocation rule that no buyer notices, whatever her type is, except with
probability zero, changes neither feasibility nor the revenue. -/
theorem IsFeasible.congr (hA : A.IsFeasible M) {q' : (ι → ℝ × ℝ) → ι → ℝ}
    (h1 : ∀ z ∈ profileSet M, FeasAlloc (q' z)) (h2 : ∀ᵐ z ∂profileLaw M, q' z = A.q z)
    (h3 : ∀ i x, ∀ᵐ z ∂profileLaw M, q' (update z i x) = A.q (update z i x)) :
    (⟨q', A.t⟩ : SeqAuction ι).IsFeasible M ∧
      (∀ i, (⟨q', A.t⟩ : SeqAuction ι).interim M i = A.interim M i) ∧
      (⟨q', A.t⟩ : SeqAuction ι).revenue M = A.revenue M := by
  have hi : ∀ i, (⟨q', A.t⟩ : SeqAuction ι).interim M i = A.interim M i := fun i => by
    have : ((⟨q', A.t⟩ : SeqAuction ι).interim M i).q = (A.interim M i).q := by
      funext τ θ
      refine integral_congr_ae ?_
      filter_upwards [h3 i (τ, θ)] with z hz
      exact congrFun hz i
    change (⟨((⟨q', A.t⟩ : SeqAuction ι).interim M i).q, (A.interim M i).t⟩ : SeqMechanism) = _
    rw [this]
  refine ⟨⟨h1, fun i => (hA.meas i).congr ?_, hA.pay, fun i τ hτ θ hθ =>
    (hA.meas_interim i τ hτ θ hθ).congr ?_, hA.pay_interim, fun i => ?_, fun i => ?_⟩, hi, rfl⟩
  · filter_upwards [h2] with z hz
    exact (congrFun hz i).symm
  · filter_upwards [h3 i (τ, θ)] with z hz
    exact (congrFun hz i).symm
  · rw [hi]
    exact hA.ic i
  · rw [hi]
    exact hA.ir i

omit [LinearOrder ι] in
/-- A single type of a buyer has probability zero. -/
theorem ae_ne_profile (M : ι → SeqModel) (j : ι) (x : ℝ × ℝ) :
    ∀ᵐ z ∂profileLaw M, z j ≠ x := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have h0 : ∀ᵐ y ∂(M j).law, y ≠ x := by
    have h1 : (M j).law {x} = 0 := by
      refine (M j).law_absolutelyContinuous ?_
      rw [SeqModel.rect, show ({x} : Set (ℝ × ℝ)) = {x.1} ×ˢ {x.2} from
        Set.singleton_prod_singleton.symm, Measure.prod_prod, measure_singleton, zero_mul]
    exact measure_eq_zero_iff_ae_notMem.1 h1
  exact (measurePreserving_eval (fun j => (M j).law) j).quasiMeasurePreserving.ae h0

end SeqAuction

/-- **Instance of the hypotheses of Proposition 11.11**: two buyers whose types have the
distribution `linModel a`. -/
theorem claim_11_2_many_instance {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∀ _i : Fin 2, (linModel a ha).IsSmooth 1) ∧
      Assumption112 (fun _ : Fin 2 => linModel a ha) ∧
      ∀ _i : Fin 2, (linModel a ha).IsStrictRegular :=
  ⟨fun _ => linModel_isSmooth ha, fun _ => linModel_isRegular ha,
    fun _ => linModel_isStrictRegular ha⟩

/-- **The "only if" of Proposition 11.11 is false as printed** (Börgers, p. 226). With two buyers
there is an optimal mechanism that keeps the good at one profile of types at which `ψ_1 > 0` and
`ψ_1 > ψ_2`. So (i) need not hold for all `(τ, θ)`, but only with probability one. -/
theorem proposition_11_11_printed_false {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : SeqAuction (Fin 2), A.IsOptimal (fun _ => linModel a ha) ∧
      ∃ z ∈ profileSet (fun _ : Fin 2 => linModel a ha),
        strictAlloc (SeqAuction.virtual (fun _ => linModel a ha) z) 0 = 1 ∧ A.q z 0 = 0 := by
  classical
  obtain ⟨hM, hr, -⟩ := claim_11_2_many_instance ha
  set M : Fin 2 → SeqModel := fun _ => linModel a ha with hMdef
  obtain ⟨⟨hF, hmax⟩, -⟩ := SeqAuction.claim_11_2_many_optimal_exists (C := fun _ => 1) hM hr
  set A := SeqAuction.implementRule M topAlloc with hA
  set z₀ : Fin 2 → ℝ × ℝ := fun j => if j = 0 then (0, 1) else (0, 0) with hz₀
  set q' : (Fin 2 → ℝ × ℝ) → Fin 2 → ℝ := fun z => if z = z₀ then 0 else A.q z with hq'
  have hne : ∀ z, z ≠ z₀ → q' z = A.q z := fun z hz => ite_eq_right hz
  have h2 : ∀ᵐ z ∂profileLaw M, q' z = A.q z := by
    filter_upwards [SeqAuction.ae_ne_profile M 0 (z₀ 0)] with z hz
    exact hne z fun h => hz (congrFun h 0)
  have h3 : ∀ i x, ∀ᵐ z ∂profileLaw M, q' (update z i x) = A.q (update z i x) := fun i x => by
    obtain ⟨j, hj⟩ := exists_ne i
    filter_upwards [SeqAuction.ae_ne_profile M j (z₀ j)] with z hz
    refine hne _ fun h => hz ?_
    rw [← h, update_of_ne hj]
  obtain ⟨g1, -, g3⟩ := hF.congr (q' := q') (fun z hz => by
    by_cases h : z = z₀
    · rw [hq']
      simp only [h, ↓reduceIte]
      exact ⟨fun _ => le_rfl, by simp⟩
    · rw [hne z h]
      exact hF.alloc z hz) h2 h3
  refine ⟨⟨q', A.t⟩, ⟨g1, fun A' hA' => g3 ▸ hmax A' hA'⟩, z₀, fun j => ?_, ?_, ?_⟩
  · have e1 : (0 : ℝ) ∈ (linModel a ha).anteSet := ⟨le_rfl, zero_le_one⟩
    by_cases hj : j = 0
    · simp only [hz₀, hj, ↓reduceIte]
      exact ⟨e1, (linModel a ha).hi_mem⟩
    · simp only [hz₀, hj, ↓reduceIte]
      exact ⟨e1, (linModel a ha).lo_mem⟩
  · have v0 : SeqAuction.virtual M z₀ 0 = 1 := (linModel a ha).virt_hi 0
    have v1 : SeqAuction.virtual M z₀ 1 = 0 := (linModel a ha).virt_lo 0
    refine ite_eq_left ⟨by rw [v0]; exact zero_lt_one, fun j hj => ?_⟩
    have : j = 1 := by omega
    rw [this, v0, v1]
    exact zero_lt_one
  · change (if z₀ = z₀ then (0 : Fin 2 → ℝ) else A.q z₀) 0 = 0
    simp

/-! ### Ties with positive probability -/

/-- The model `M` with `d` added to every valuation. -/
def SeqModel.shift (M : SeqModel) (d : ℝ) (hd : 0 ≤ d) : SeqModel where
  ante := M.ante
  lo := M.lo + d
  hi := M.hi + d
  lo_nonneg := add_nonneg M.lo_nonneg hd
  lo_lt_hi := by linarith [M.lo_lt_hi]
  dens τ θ := M.dens τ (θ - d)
  measurable_dens := M.measurable_dens.comp
    (measurable_fst.prodMk (measurable_snd.sub_const d))
  dens_pos := fun τ θ h => M.dens_pos τ _ ⟨by linarith [h.1], by linarith [h.2]⟩
  dens_eq_zero := fun τ θ h => M.dens_eq_zero τ _ fun h' =>
    h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  integral_dens := fun τ => by
    rw [intervalIntegral.integral_comp_sub_right (fun x => M.dens τ x), add_sub_cancel_right,
      add_sub_cancel_right]
    exact M.integral_dens τ

namespace SeqModel

variable {M : SeqModel} {d : ℝ} (hd : 0 ≤ d)

theorem shift_F (τ θ : ℝ) : (M.shift d hd).F τ θ = M.F τ (θ - d) := by
  change ∫ x in M.lo + d..θ, M.dens τ (x - d) = _
  rw [intervalIntegral.integral_comp_sub_right (fun x => M.dens τ x), add_sub_cancel_right]
  rfl

theorem shift_dF (τ θ : ℝ) : (M.shift d hd).dF τ θ = M.dF τ (θ - d) := by
  change derivWithin (fun s => (M.shift d hd).F s θ) M.anteSet τ = _
  simp only [shift_F]
  rfl

theorem shift_virt (τ θ : ℝ) : (M.shift d hd).virt τ θ = M.virt τ (θ - d) + d := by
  rw [virt, virt, shift_dF]
  change θ + (1 - M.ante.cdf τ) / M.ante.dens τ * (M.dF τ (θ - d) / M.dens τ (θ - d)) = _
  ring

theorem shift_mem {θ : ℝ} (h : θ ∈ (M.shift d hd).postSet) : θ - d ∈ M.postSet := by
  have h1 : M.lo + d ≤ θ := h.1
  have h2 : θ ≤ M.hi + d := h.2
  constructor <;> linarith

theorem shift_isSmooth {C : ℝ} (h : M.IsSmooth C) : (M.shift d hd).IsSmooth C := by
  refine ⟨fun θ hθ => ?_, fun τ hτ θ hθ => ?_, fun τ hτ θ hθ => ?_⟩
  · simp only [shift_F]
    exact h.diff _ (shift_mem hd hθ)
  · rw [shift_dF]
    exact h.bound τ hτ _ (shift_mem hd hθ)
  · rw [shift_dF]
    have h1 : M.lo + d < θ := hθ.1
    have h2 : θ < M.hi + d := hθ.2
    exact h.fosd τ hτ _ ⟨by linarith, by linarith⟩

theorem shift_isStrictFOSD (h : M.IsStrictFOSD) : (M.shift d hd).IsStrictFOSD := by
  intro τ hτ θ hθ
  rw [shift_dF]
  have h1 : M.lo + d < θ := hθ.1
  have h2 : θ < M.hi + d := hθ.2
  exact h τ hτ _ ⟨by linarith, by linarith⟩

theorem shift_isPrinted {C : ℝ} (h : M.IsPrinted C) : (M.shift d hd).IsPrinted C := by
  refine ⟨shift_isSmooth hd h.smooth, shift_isStrictFOSD hd h.strict, fun θ hθ => ?_,
    fun θ hθ => h.dens_diff _ (shift_mem hd hθ), fun θ hθ => h.dens_cont _ (shift_mem hd hθ),
    fun τ hτ θ hθ => h.dens_bound τ hτ _ (shift_mem hd hθ)⟩
  simp only [shift_dF]
  exact h.continuous_dF _ (shift_mem hd hθ)

theorem shift_isRegular (h : M.IsRegular) : (M.shift d hd).IsRegular := by
  refine ⟨fun τ hτ θ hθ θ' hθ' hle => ?_, fun θ hθ τ hτ τ' hτ' hle => ?_⟩
  · rw [shift_virt, shift_virt]
    exact add_le_add (h.1 τ hτ (shift_mem hd hθ) (shift_mem hd hθ') (by linarith)) le_rfl
  · beta_reduce
    rw [shift_virt, shift_virt]
    exact add_le_add (h.2 _ (shift_mem hd hθ) hτ hτ' hle) le_rfl

end SeqModel

/-- **The "if" of Proposition 11.11 is false as printed** (Börgers, p. 226), because of ties. Let
the two buyers have the types of `tieModel` with `1` added to the valuations. This model satisfies
all assumptions of p. 224 and Assumption 11.2. The rule (i), with the payments (ii), is incentive
compatible and individually rational, but not optimal: with positive probability both virtual
valuations equal `1`, and the rule keeps the good. -/
theorem proposition_11_11_ties_printed_false : ∃ M : SeqModel, M.IsPrinted 1 ∧
    Assumption112 (fun _ : Fin 2 => M) ∧ ∃ A : SeqAuction (Fin 2),
      A.IsFeasible (fun _ => M) ∧
      (∀ z i, A.q z i = strictAlloc (SeqAuction.virtual (fun _ => M) z) i) ∧
      A.HasOptimalPayments (fun _ => M) ∧ ¬A.IsOptimal fun _ => M := by
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  set M := tieModel.shift 1 h1 with hMdef
  have hP : M.IsPrinted 1 := SeqModel.shift_isPrinted h1 tieModel_isPrinted
  have hr : Assumption112 (fun _ : Fin 2 => M) := fun _ =>
    SeqModel.shift_isRegular h1 tieModel_isRegular
  have hM : ∀ _i : Fin 2, M.IsSmooth 1 := fun _ => hP.smooth
  have hp := M.isProbabilityMeasure_law
  obtain ⟨hF, hU⟩ := SeqAuction.claim_11_2_many_implementable (C := fun _ => 1)
    (strictAlloc_isRule (ι := Fin 2)) hM hr
  refine ⟨M, hP, hr, SeqAuction.implementRule (fun _ => M) strictAlloc, hF, fun _ _ => rfl,
    (SeqAuction.claim_11_2_many_pinned_down (C := fun _ => 1) hF hM).1 hU, fun hopt => ?_⟩
  have hae := ((SeqAuction.proposition_11_11_iff (C := fun _ => 1) hM hr).1 hopt).2.1
  set S : Set (ℝ × ℝ) := Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo 1 (3 / 2) with hS
  have hS0 : M.law S ≠ 0 := by
    refine M.law_rectangle_ne_zero le_rfl (by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) + 1 ≤ 1 by norm_num) (by norm_num) (show (3 / 2 : ℝ) ≤ 1 + 1 by norm_num)
  have hne : profileLaw (fun _ : Fin 2 => M) (Set.pi Set.univ fun _ => S) ≠ 0 := by
    rw [profileLaw, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hS0
  obtain ⟨z, hz, hz'⟩ := ((frequently_ae_mem_iff.2 hne).and_eventually hae).exists
  have hv : ∀ i, SeqAuction.virtual (fun _ : Fin 2 => M) z i = 1 := fun i => by
    have h2 := hz i (Set.mem_univ _)
    have h3 : (z i).1 ∈ Set.Icc (0 : ℝ) 1 := ⟨h2.1.1.le, by linarith [h2.1.2]⟩
    have h4 : (z i).2 - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
    change M.virt (z i).1 (z i).2 = 1
    rw [hMdef, SeqModel.shift_virt, tieModel_virt h3 h4, ite_eq_left (by linarith [h2.2.2]),
      ite_eq_left h2.1.2.le, zero_add]
  have h5 : ∀ i, strictAlloc (SeqAuction.virtual (fun _ : Fin 2 => M) z) i = 0 := fun i => by
    refine ite_eq_right fun h => ?_
    obtain ⟨j, hj⟩ := exists_ne i
    have := h.2 j hj
    rw [hv, hv] at this
    exact lt_irrefl _ this
  have h6 := hz'.2 (fun i => if i = 0 then 1 else 0)
    ⟨fun i => by beta_reduce; split_ifs <;> norm_num, by simp⟩
  have h7 : ∀ i, (SeqAuction.implementRule (fun _ : Fin 2 => M) strictAlloc).q z i = 0 := h5
  simp only [hv, h7] at h6
  norm_num at h6

/-! ### The special case of p. 227 -/

/-- **The special case of the handicap auction is empty** (Börgers, p. 227). The book considers the
case that `(∂F_i(θ_i|τ_i)/∂τ_i)/f_i(θ_i|τ_i)` is equal to some `φ_i(τ_i)` that does not depend on
`θ_i`. Under the assumptions of p. 224, in particular that the support of `θ_i` is the same bounded
interval for all `τ_i`, this is impossible: such a family of distributions would move with `τ_i`.

The proof uses `E(τ) = ∫ exp(λ(θ - θ̄)) f(θ|τ) dθ ≤ 1`. The special case implies that
`E(τ̄) = E(τ̲) exp(λ Δ)`, where `Δ > 0` is the difference between the expected valuations of the two
types, and this is larger than `1` for large `λ`. -/
theorem claim_11_2_handicap_printed_false {M : SeqModel} {C : ℝ} (hM : M.IsSmooth C)
    (hs : M.IsStrictFOSD) : ¬∃ φ : ℝ → ℝ, ∀ τ ∈ M.anteSet, ∀ θ ∈ Set.Ioo M.lo M.hi,
      M.dF τ θ / M.dens τ θ = φ τ := by
  rintro ⟨φ, hφ⟩
  have hlh := M.lo_lt_hi
  have hae : ∀ τ ∈ M.anteSet, ∀ p : ℝ → ℝ,
      M.marg p τ = -φ τ * ∫ θ in M.lo..M.hi, p θ * M.dens τ θ := fun τ hτ p => by
    rw [SeqModel.marg, neg_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le hlh.le fun θ hθ => ?_
    have h1 := M.dens_pos τ θ (Set.Ioo_subset_Icc_self hθ)
    have h2 := (div_eq_iff h1.ne').1 (hφ τ hτ θ hθ)
    change p θ * M.dF τ θ = φ τ * (p θ * M.dens τ θ)
    rw [h2]
    ring
  have hone : M.IsRule fun _ => 1 := ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => by simp⟩
  have hm1 : ∀ τ ∈ M.anteSet, M.marg (fun _ => 1) τ = -φ τ := fun τ hτ => by
    rw [hae τ hτ]
    simp only [one_mul]
    rw [M.integral_dens, mul_one]
  have hφneg : ∀ τ ∈ M.anteSet, φ τ < 0 := fun τ hτ => by
    have hmid : (M.lo + M.hi) / 2 ∈ Set.Ioo M.lo M.hi := ⟨by linarith, by linarith⟩
    rw [← hφ τ hτ _ hmid]
    exact div_neg_of_neg_of_pos (hs τ hτ _ hmid) (M.dens_pos τ _ (Set.Ioo_subset_Icc_self hmid))
  have hcont : ∀ p, M.IsRule p → ContinuousOn (M.surplus p) M.anteSet := fun p hp => by
    have hL : LipschitzOnWith (C * (M.hi - M.lo)).toNNReal (M.surplus p) M.anteSet := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (hM.abs_surplus_sub_le hp hx hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact hL.continuousOn
  set a := M.ante.lo with ha
  set b := M.ante.hi with hb
  have hab : a < b := M.ante.lo_lt_hi
  set S₀ := M.surplus fun _ => 1 with hS₀
  set Δ := S₀ b - S₀ a with hΔ
  have hΔpos : 0 < Δ := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope S₀ (M.marg fun _ => 1) hab (hcont _ hone)
      fun x hx => hM.hasDerivAt_surplus hone hx
    rw [hm1 c (Set.Ioo_subset_Icc_self hc), eq_div_iff (sub_pos.2 hab).ne'] at he
    rw [hΔ, ← he]
    exact mul_pos (neg_pos.2 (hφneg c (Set.Ioo_subset_Icc_self hc))) (sub_pos.2 hab)
  -- the exponential moments
  have key : ∀ l : ℝ, 0 < l →
      (∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens b θ) =
        (∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens a θ) * Real.exp (l * Δ) := by
    intro l hl
    set p : ℝ → ℝ := fun θ => Real.exp (l * (θ - M.hi)) with hp
    have hprule : M.IsRule p := by
      refine ⟨fun x _ y _ h => Real.exp_le_exp.2 ?_, fun x hx => ⟨(Real.exp_pos _).le, ?_⟩⟩
      · exact mul_le_mul_of_nonneg_left (by linarith) hl.le
      · exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith [hx.2]))
    have hprim : ∀ θ, ∫ x in M.lo..θ, p x = (p θ - p M.lo) / l := fun θ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => p x / l)
        (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      · ring
      · have h1 := (((hasDerivAt_id' x).sub_const M.hi).const_mul l).exp.div_const l
        refine h1.congr_deriv ?_
        rw [mul_one, mul_div_assoc, div_self hl.ne', mul_one]
    set W : ℝ → ℝ := fun τ => ∫ θ in M.lo..M.hi, p θ * M.dens τ θ with hW
    have hWs : ∀ τ, W τ = l * M.surplus p τ + p M.lo := fun τ => by
      have i1 : IntervalIntegrable (fun θ => p θ * M.dens τ θ) volume M.lo M.hi :=
        (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by fun_prop)
      have i2 := (M.intervalIntegrable_dens τ M.lo M.hi).const_mul (p M.lo)
      have e : ∀ θ, (p θ - p M.lo) / l * M.dens τ θ =
          l⁻¹ * (p θ * M.dens τ θ - p M.lo * M.dens τ θ) := fun θ => by
        field_simp
      rw [SeqModel.surplus_eq hprule]
      simp only [hprim, e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, M.integral_dens, ← mul_assoc, mul_inv_cancel₀ hl.ne']
      ring
    have hd : ∀ τ ∈ Set.Ioo a b, HasDerivAt (fun τ => W τ * Real.exp (-(l * S₀ τ))) 0 τ := by
      intro τ hτ
      have hτ' : τ ∈ M.anteSet := Set.Ioo_subset_Icc_self hτ
      have h1 : HasDerivAt W (l * M.marg p τ) τ := by
        have := ((hM.hasDerivAt_surplus hprule hτ).const_mul l).add_const (p M.lo)
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hWs)
      have h2 : HasDerivAt S₀ (M.marg (fun _ => 1) τ) τ := hM.hasDerivAt_surplus hone hτ
      have h3 := h1.mul (h2.const_mul l).neg.exp
      refine h3.congr_deriv ?_
      rw [hm1 τ hτ', hae τ hτ' p]
      change l * (-φ τ * W τ) * _ + _ = _
      ring
    have hc : ContinuousOn (fun τ => W τ * Real.exp (-(l * S₀ τ))) (Set.Icc a b) := by
      refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn
        ((hcont _ hone).const_mul l).neg)
      exact (((hcont p hprule).const_mul l).add continuousOn_const).congr fun τ _ => hWs τ
    obtain ⟨c, -, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hab hc hd
    have h4 : W b * Real.exp (-(l * S₀ b)) = W a * Real.exp (-(l * S₀ a)) := by
      have := (div_eq_zero_iff.1 he.symm).resolve_right (sub_pos.2 hab).ne'
      linarith
    change W b = W a * Real.exp (l * Δ)
    have h5 : Real.exp (l * Δ) = Real.exp (-(l * S₀ a)) * Real.exp (l * S₀ b) := by
      rw [← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    rw [h5, ← mul_assoc, ← h4, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- a lower bound for the lowest type
  set x₀ := max M.lo (M.hi - Δ / 2) with hx₀
  have hx1 : x₀ < M.hi := max_lt hlh (by linarith)
  have hx2 : M.lo ≤ x₀ := le_max_left _ _
  have hx3 : M.hi - Δ / 2 ≤ x₀ := le_max_right _ _
  set P := ∫ θ in x₀..M.hi, M.dens a θ with hP
  have hPpos : 0 < P := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (M.intervalIntegrable_dens a M.lo x₀) (M.intervalIntegrable_dens a x₀ M.hi)
    have h2 := M.strictMonoOn_F a ⟨hx2, hx1.le⟩ M.hi_mem hx1
    have h3 : M.F a M.hi = 1 := M.F_hi a
    rw [M.integral_dens] at h1
    unfold SeqModel.F at h2 h3
    linarith
  set l := 2 / (P * Δ) with hl
  have hlpos : 0 < l := by positivity
  have hp0 : ∀ θ, 0 ≤ Real.exp (l * (θ - M.hi)) := fun θ => (Real.exp_pos _).le
  have hint : ∀ τ u v, IntervalIntegrable (fun θ => Real.exp (l * (θ - M.hi)) * M.dens τ θ)
      volume u v := fun τ u v =>
    (M.intervalIntegrable_dens τ _ _).continuousOn_mul (by fun_prop)
  have h1 : Real.exp (-(l * Δ / 2)) * P ≤
      ∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens a θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a M.lo x₀) (hint a x₀ M.hi), hP,
      ← intervalIntegral.integral_const_mul]
    refine le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hx2 fun θ _ =>
      mul_nonneg (hp0 θ) (M.dens_nonneg a θ)) ?_
    refine intervalIntegral.integral_mono_on hx1.le
      ((M.intervalIntegrable_dens a _ _).const_mul _) (hint a _ _) fun θ hθ => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (M.dens_nonneg a θ)
    have := mul_le_mul_of_nonneg_left (hx3.trans hθ.1) hlpos.le
    linarith
  have h2 : ∫ θ in M.lo..M.hi, Real.exp (l * (θ - M.hi)) * M.dens b θ ≤ 1 := by
    rw [← M.integral_dens b]
    refine intervalIntegral.integral_mono_on hlh.le (hint b _ _)
      (M.intervalIntegrable_dens b _ _) fun θ hθ => ?_
    refine mul_le_of_le_one_left (M.dens_nonneg b θ) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonneg_of_nonpos hlpos.le (by linarith [hθ.2])
  rw [key l hlpos] at h2
  have h3 := (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (l * Δ)).le).trans h2
  have h4 : Real.exp (-(l * Δ / 2)) * P * Real.exp (l * Δ) = P * Real.exp (l * Δ / 2) := by
    rw [mul_comm (Real.exp _) P, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h5 := Real.add_one_le_exp (l * Δ / 2)
  have h6 : P * (l * Δ / 2) = 1 := by
    rw [hl]
    field_simp
  have h7 := mul_le_mul_of_nonneg_left h5 hPpos.le
  rw [h4] at h3
  linarith

end Borgers.DynamicDesign
