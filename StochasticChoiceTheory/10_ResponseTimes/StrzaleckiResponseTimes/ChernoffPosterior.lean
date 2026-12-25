/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.ChernoffModel
import StrzaleckiResponseTimes.StoppingLimit
import StrzaleckiResponseTimes.BrownianExist

/-!
# The Chernoff model: the posterior

Strzalecki, *Stochastic Choice Theory*, formula (9.6) (p. 129). In the Chernoff model
(`IsChernoffModel`; `exists_chernoffModel` shows that the model exists for all parameters):

* `formula_9_6`: given the signals up to time `t` the utilities are independent, and `S x` is
  normal with the mean `postMean` and the variance `postVar`;
* `condExp_utility`: the posterior mean is the conditional expectation of the utility;
* `isLearningProcess_postDiff`: the difference of the posterior means is a process with continuous
  paths and independent normal increments, whose variance over a period is deterministic;
* `isLearningCurve_diffVar`: less is learned in later periods. This is the nonstationarity that
  makes the optimal boundary decrease.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {μ₀ : Bool → ℝ} {σ₀ σ : ℝ≥0} {S : Bool → Ω → ℝ} {B : Bool → ℝ≥0 → Ω → ℝ}

/-! ## The error of the posterior mean -/

/-- The error `S x - μ x t` of the posterior mean, up to a constant. -/
noncomputable def postError (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (x : Bool)
    (t : ℝ≥0) : Ω → ℝ :=
  linComb S B x (1 - postVar σ₀ σ t / σ ^ 2 * t) (-(postVar σ₀ σ t / σ ^ 2 * σ)) t

/-- The error of the posterior mean is `postError` plus a constant. -/
theorem sub_postMean_eq (x : Bool) (t : ℝ≥0) (ω : Ω) :
    S x ω - postMean μ₀ σ₀ σ S B x t ω
      = postError σ₀ σ S B x t ω + -(μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2)) := by
  simp only [postMean, signal, postError, linComb]
  ring

/-- The errors are measurable. -/
theorem IsChernoffModel.measurable_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable (postError σ₀ σ S B x t) :=
  ((h.2.2.1 x).const_mul _).add ((h.2.2.2.1 x t).const_mul _)

/-- The errors are uncorrelated with the signals so far. -/
theorem IsChernoffModel.covariance_postError_signal (h : IsChernoffModel μ₀ σ₀ σ S B P)
    (x y : Bool) {r t : ℝ≥0} (hr : r ≤ t) :
    cov[postError σ₀ σ S B x t, signal S B σ y r; P] = 0 := by
  have hσ₀ : (0 : ℝ) < σ₀ := h.1
  have hσ : (0 : ℝ) < σ := h.2.1
  have hmul := postVar_mul (σ₀ := σ₀) h.2.1 t
  rw [signal_eq_linComb]
  refine (h.covariance_linComb _ _ _ _ _ _ _ _).trans ?_
  set p : ℝ := ((postVar σ₀ σ t : ℝ≥0) : ℝ) with hp
  have hp' : p = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  split_ifs
  · rw [min_eq_right hr, hp']
    field_simp
    ring
  · rfl

/-- The covariance of the errors at the times `s ≤ t` is the posterior variance at time `t`, and
the errors for the two options are uncorrelated. -/
theorem IsChernoffModel.covariance_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x y : Bool)
    {s t : ℝ≥0} (hs : s ≤ t) : cov[postError σ₀ σ S B x s, postError σ₀ σ S B y t; P]
      = if x = y then (postVar σ₀ σ t : ℝ) else 0 := by
  have hσ₀ : (0 : ℝ) < σ₀ := h.1
  have hσ : (0 : ℝ) < σ := h.2.1
  have hmul := postVar_mul (σ₀ := σ₀) h.2.1 t
  have hmul2 := postVar_mul (σ₀ := σ₀) h.2.1 s
  refine (h.covariance_linComb _ _ _ _ _ _ _ _).trans ?_
  set p : ℝ := ((postVar σ₀ σ t : ℝ≥0) : ℝ) with hp
  set q : ℝ := ((postVar σ₀ σ s : ℝ≥0) : ℝ) with hq
  have hp' : p = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  have hq' : q = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + s * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul2
  split_ifs
  · rw [min_eq_left hs, hp', hq']
    field_simp
    ring
  · rfl

/-- The errors are in the span of the utilities and the Brownian motions. -/
theorem postError_mem_span (x : Bool) (t : ℝ≥0) :
    postError σ₀ σ S B x t ∈ Submodule.span ℝ (Set.range (primitives S B)) :=
  linComb_mem_span _ _ _ _

/-- The errors are square integrable. -/
theorem IsChernoffModel.memLp_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : MemLp (postError σ₀ σ S B x t) 2 P := h.memLp_linComb _ _ _ _

/-- The utilities are square integrable. -/
theorem IsChernoffModel.memLp_utility (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) :
    MemLp (S x) 2 P := (h.isGaussianProcess.hasGaussianLaw_eval (x, none)).memLp_two

/-- The mean of the error, before the constant is added. -/
theorem IsChernoffModel.integral_postError (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : ∫ ω, postError σ₀ σ S B x t ω ∂P = μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2) := by
  have hP := h.isProbabilityMeasure
  have hσ₀ : (0 : ℝ) < σ₀ := h.1
  have hσ : (0 : ℝ) < σ := h.2.1
  have hmul := postVar_mul (σ₀ := σ₀) h.2.1 t
  have hS := (h.memLp_utility x).integrable one_le_two
  have hB := (h.isGaussianProcess.hasGaussianLaw_eval (x, some t)).memLp_two.integrable one_le_two
  have hB' : Integrable (B x t) P := hB
  have e1 : ∫ ω, S x ω ∂P = μ₀ x := by
    rw [(h.2.2.2.2.2.1 x).integral_eq, integral_id_gaussianReal]
  have e2 : ∫ ω, B x t ω ∂P = 0 := (h.2.2.2.2.2.2.1 x).integral_eval t
  simp only [postError, linComb]
  rw [integral_add (hS.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul,
    e1, e2]
  set p : ℝ := ((postVar σ₀ σ t : ℝ≥0) : ℝ) with hp
  have hp' : p = σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  rw [hp']
  field_simp
  ring

/-- **The error of the posterior mean is normal** with mean zero and the posterior variance. -/
theorem IsChernoffModel.map_error (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) (t : ℝ≥0) :
    P.map (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) = gaussianReal 0 (postVar σ₀ σ t) := by
  have hP := h.isProbabilityMeasure
  have h1 := (h.map_of_mem_span (postError_mem_span (σ₀ := σ₀) (σ := σ) x t)).map_eq_gaussianReal
  have hv : Var[postError σ₀ σ S B x t; P] = postVar σ₀ σ t := by
    rw [← covariance_self (h.measurable_postError x t).aemeasurable,
      h.covariance_postError x x le_rfl]
    simp
  rw [h.integral_postError, hv, Real.toNNReal_coe] at h1
  simp only [sub_postMean_eq]
  have h2 : P.map (fun ω => postError σ₀ σ S B x t ω + -(μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2)))
      = (P.map (postError σ₀ σ S B x t)).map (· + -(μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2))) :=
    (Measure.map_map (measurable_id.add_const _) (h.measurable_postError x t)).symm
  rw [h2, h1, gaussianReal_map_add_const, add_neg_cancel]

/-! ## The posterior distribution -/

/-- Each member of a family is measurable for the σ-algebra that the family generates. -/
theorem measurable_family {ι : Type*} (f : ι → Ω → ℝ) (i : ι) :
    Measurable[MeasurableSpace.comap (fun ω j => f j ω) inferInstance] (f i) :=
  fun s hs => ⟨(fun g : ι → ℝ => g i) ⁻¹' s, measurable_pi_apply i hs, rfl⟩

/-- The posterior mean is measurable. -/
theorem IsChernoffModel.measurable_postMean (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable (postMean μ₀ σ₀ σ S B x t) :=
  ((h.measurable_signal x t).mul_const _).const_add _

/-- The posterior mean is known at time `t`. -/
theorem IsChernoffModel.measurable_postMean_info (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable[h.info t] (postMean μ₀ σ₀ σ S B x t) :=
  ((h.measurable_signal_info x t).mul_const _).const_add _

/-- The errors for the two options are jointly independent of the information. -/
theorem IsChernoffModel.indep_errors (h : IsChernoffModel μ₀ σ₀ σ S B P) (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω x => postError σ₀ σ S B x t ω) inferInstance)
      (h.info t) P :=
  h.indep_info t (fun x => h.measurable_postError x t) (fun x => postError_mem_span x t)
    fun x y _ hr => h.covariance_postError_signal x y hr

/-- The errors for the two options are independent of each other. -/
theorem IsChernoffModel.indepFun_errors (h : IsChernoffModel μ₀ σ₀ σ S B P) (t : ℝ≥0) :
    IndepFun (fun ω => S true ω - postMean μ₀ σ₀ σ S B true t ω)
      (fun ω => S false ω - postMean μ₀ σ₀ σ S B false t ω) P := by
  have hG : IsGaussianProcess (fun x => postError σ₀ σ S B x t) P :=
    h.isGaussianProcess.of_isGaussianProcess fun x => exists_of_mem_span (postError_mem_span x t)
  have h1 := (hG.hasGaussianLaw_prodMk (s := true) (t := false)).indepFun_of_covariance_eq_zero
    (by rw [h.covariance_postError true false le_rfl]; simp)
  simp only [sub_postMean_eq]
  exact h1.comp (measurable_id.add_const _) (measurable_id.add_const _)

/-- **Formula (9.6)** (Strzalecki, p. 129): the posterior. Given the signals up to time `t`, the
utilities `S ℓ` and `S r` are independent and normal, `S x ∼ N(μ x t, σ t²)`, with
`μ x t = μ₀ x σ t² / σ₀² + M x t σ t² / σ²` and `σ t⁻² = σ₀⁻² + t σ⁻²`. That is, for every event `A`
known at time `t` and every Borel set `C`, the probability of `A` and `(S ℓ, S r) ∈ C` is the
integral over `A` of the probability of `C` under the product of the two normal distributions; and
the parameters are known at time `t`. -/
theorem formula_9_6 (h : IsChernoffModel μ₀ σ₀ σ S B P) (t : ℝ≥0) :
    (postVar σ₀ σ t)⁻¹ = (σ₀ ^ 2)⁻¹ + t * (σ ^ 2)⁻¹ ∧
    (∀ x, Measurable[h.info t] (postMean μ₀ σ₀ σ S B x t)) ∧
    ∀ A, MeasurableSet[h.info t] A → ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      P (A ∩ {ω | (S true ω, S false ω) ∈ C})
        = ∫⁻ ω in A, ((gaussianReal (postMean μ₀ σ₀ σ S B true t ω) (postVar σ₀ σ t)).prod
            (gaussianReal (postMean μ₀ σ₀ σ S B false t ω) (postVar σ₀ σ t))) C ∂P := by
  classical
  have hP := h.isProbabilityMeasure
  refine ⟨postVar_inv h.1 h.2.1 t, fun x => h.measurable_postMean_info x t, fun A hA C hC => ?_⟩
  have hA' : MeasurableSet A := h.info.le t _ hA
  set m : Bool → Ω → ℝ := fun x => postMean μ₀ σ₀ σ S B x t with hm
  set ξ : Ω → ℝ × ℝ := fun ω => (S true ω - m true ω, S false ω - m false ω) with hξ
  set Z : Ω → ℝ≥0∞ × (ℝ × ℝ) := fun ω =>
    (A.indicator (fun _ => 1) ω, (m true ω, m false ω)) with hZ
  have hξm : Measurable ξ := ((h.2.2.1 true).sub (h.measurable_postMean true t)).prodMk
    ((h.2.2.1 false).sub (h.measurable_postMean false t))
  have hZF : Measurable[h.info t] Z :=
    (Measurable.indicator (m := h.info t) measurable_const hA).prodMk
      ((h.measurable_postMean_info true t).prodMk (h.measurable_postMean_info false t))
  have hZm : Measurable Z := hZF.mono (h.info.le t) le_rfl
  have hind : IndepFun ξ Z P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (h.indep_errors t) ?_) hZF.comap_le
    refine Measurable.comap_le ?_
    have h1 : ∀ x, Measurable[MeasurableSpace.comap
        (fun ω x => postError σ₀ σ S B x t ω) inferInstance] (postError σ₀ σ S B x t) :=
      measurable_family fun x => postError σ₀ σ S B x t
    simp only [hξ, hm, sub_postMean_eq]
    exact ((h1 true).add_const _).prodMk ((h1 false).add_const _)
  have hξlaw : P.map ξ
      = (gaussianReal 0 (postVar σ₀ σ t)).prod (gaussianReal 0 (postVar σ₀ σ t)) := by
    have h1 : ∀ x, AEMeasurable (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) P := fun x =>
      ((h.2.2.1 x).sub (h.measurable_postMean x t)).aemeasurable
    have h2 := (h.indepFun_errors t).map_prod_eq_prod_map_map (h1 true) (h1 false)
    rw [h.map_error, h.map_error] at h2
    exact h2
  set Φ : (ℝ × ℝ) × (ℝ≥0∞ × (ℝ × ℝ)) → ℝ≥0∞ := fun p =>
    p.2.1 * C.indicator (fun _ => 1) (p.2.2.1 + p.1.1, p.2.2.2 + p.1.2) with hΦ
  have hg : Measurable fun p : (ℝ × ℝ) × (ℝ≥0∞ × (ℝ × ℝ)) =>
      (p.2.2.1 + p.1.1, p.2.2.2 + p.1.2) := by fun_prop
  have hΦm : Measurable Φ := (measurable_fst.comp measurable_snd).mul
    ((measurable_const.indicator hC).comp hg)
  have key := lintegral_indep_step hξm hZm hind hΦm
  have e1 : ∫⁻ ω, Φ (ξ ω, Z ω) ∂P = P (A ∩ {ω | (S true ω, S false ω) ∈ C}) := by
    have hD : MeasurableSet (A ∩ {ω | (S true ω, S false ω) ∈ C}) :=
      hA'.inter (((h.2.2.1 true).prodMk (h.2.2.1 false)) hC)
    rw [← lintegral_indicator_one hD]
    refine lintegral_congr fun ω => ?_
    simp only [hΦ, hξ, hZ, add_sub_cancel, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Pi.one_apply]
    by_cases h1 : ω ∈ A <;> by_cases h2 : (S true ω, S false ω) ∈ C <;> simp [h1, h2]
  have e2 : ∀ ω, ∫⁻ y, Φ (y, Z ω) ∂P.map ξ = A.indicator (fun ω =>
      ((gaussianReal (m true ω) (postVar σ₀ σ t)).prod
        (gaussianReal (m false ω) (postVar σ₀ σ t))) C) ω := fun ω => by
    have hs : Measurable (Prod.map (m true ω + ·) (m false ω + ·) : ℝ × ℝ → ℝ × ℝ) :=
      (measurable_const_add _).prodMap (measurable_const_add _)
    have h3 : (gaussianReal (m true ω) (postVar σ₀ σ t)).prod
        (gaussianReal (m false ω) (postVar σ₀ σ t)) = (P.map ξ).map
          (Prod.map (m true ω + ·) (m false ω + ·)) := by
      rw [hξlaw, ← Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_add _),
        gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
    by_cases h1 : ω ∈ A
    · rw [Set.indicator_of_mem h1]
      rw [h3, Measure.map_apply hs hC, ← lintegral_indicator_one (hs hC)]
      simp only [hΦ, hZ, Set.indicator_of_mem h1, one_mul]
      rfl
    · rw [Set.indicator_of_notMem h1]
      simp [hΦ, hZ, h1]
  rw [← e1, key, ← lintegral_indicator hA']
  exact lintegral_congr e2

/-- **The posterior mean is the conditional expectation** of the utility. -/
theorem IsChernoffModel.condExp_utility (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) (t : ℝ≥0) :
    postMean μ₀ σ₀ σ S B x t =ᵐ[P] P[S x | h.info t] := by
  have hP := h.isProbabilityMeasure
  have hS := (h.memLp_utility x).integrable one_le_two
  have hE := (h.memLp_postError (σ₀ := σ₀) x t).integrable one_le_two
  have hD : Integrable (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) P := by
    simp only [sub_postMean_eq]
    exact hE.add (integrable_const _)
  have hM : Integrable (postMean μ₀ σ₀ σ S B x t) P := by
    have := hS.sub hD
    convert! this using 1
    funext ω
    simp
  have hle : MeasurableSpace.comap (fun ω x => postError σ₀ σ S B x t ω) inferInstance ≤ mΩ :=
    (Measurable.of_eval fun x => h.measurable_postError x t).comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω x => postError σ₀ σ S B x t ω)
      inferInstance] fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω := by
    simp only [sub_postMean_eq]
    exact ((measurable_family (fun x => postError σ₀ σ S B x t) x).add_const _).stronglyMeasurable
  have h1 := condExp_indep_eq hle (h.info.le t) hsm (h.indep_errors t)
  have hz : ∫ ω, (S x ω - postMean μ₀ σ₀ σ S B x t ω) ∂P = 0 := by
    simp only [sub_postMean_eq]
    rw [integral_add hE (integrable_const _), h.integral_postError]
    simp
  have h2 : P[postMean μ₀ σ₀ σ S B x t | h.info t] = postMean μ₀ σ₀ σ S B x t :=
    condExp_of_stronglyMeasurable (h.info.le t)
      (h.measurable_postMean_info x t).stronglyMeasurable hM
  have h3 := condExp_add hD hM (h.info t)
  have e : (fun ω => S x ω - postMean μ₀ σ₀ σ S B x t ω) + postMean μ₀ σ₀ σ S B x t = S x := by
    funext ω
    simp
  rw [e, h2] at h3
  filter_upwards [h1, h3] with ω h4 h5
  rw [h5, Pi.add_apply, h4, hz, zero_add]

/-! ## The difference of the posterior means -/

/-- The posterior mean difference `μ t = μ ℓ t - μ r t` (Strzalecki, p. 130). -/
noncomputable def postDiff (μ₀ : Bool → ℝ) (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ)
    (B : Bool → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  postMean μ₀ σ₀ σ S B true t ω - postMean μ₀ σ₀ σ S B false t ω

/-- The variance of `μ t` as seen at time zero: `2 (σ₀² - σ t²)`. -/
noncomputable def diffVar (σ₀ σ : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := 2 * (σ₀ ^ 2 - postVar σ₀ σ t)

/-- The posterior variance decreases over time and is at most the prior variance. -/
theorem postVar_antitone (h : 0 < σ) : Antitone (postVar σ₀ σ) ∧ ∀ t, postVar σ₀ σ t ≤ σ₀ ^ 2 := by
  constructor
  · intro s t hst
    unfold postVar
    gcongr
  · intro t
    unfold postVar
    rw [div_le_iff₀ (by positivity)]
    gcongr
    exact le_self_add

/-- `diffVar` as a real number. -/
theorem coe_diffVar (h : 0 < σ) (t : ℝ≥0) :
    (diffVar σ₀ σ t : ℝ) = 2 * (σ₀ ^ 2 - postVar σ₀ σ t) := by
  unfold diffVar
  rw [NNReal.coe_mul, NNReal.coe_sub ((postVar_antitone h).2 t)]
  push_cast
  ring

/-- **Less is learned in later periods**: the variance of the posterior mean difference grows, at
a decreasing rate that is at most `2 σ₀⁴ / σ²`. -/
theorem isLearningCurve_diffVar (h : 0 < σ) :
    IsLearningCurve (diffVar σ₀ σ) (2 * σ₀ ^ 4 / σ ^ 2) := by
  have hσ : (0 : ℝ) < σ := h
  have hmono : Monotone (diffVar σ₀ σ) := fun s t hst => by
    unfold diffVar
    gcongr
    exact (postVar_antitone h).1 hst
  have hinc : ∀ q r : ℝ≥0, ((diffVar σ₀ σ (q + r) - diffVar σ₀ σ q : ℝ≥0) : ℝ)
      = 2 * σ₀ ^ 4 * σ ^ 2 * r / ((σ ^ 2 + q * σ₀ ^ 2) * (σ ^ 2 + (q + r) * σ₀ ^ 2)) := by
    intro q r
    rw [NNReal.coe_sub (hmono le_self_add), coe_diffVar h, coe_diffVar h]
    unfold postVar
    push_cast
    field_simp
    ring
  refine ⟨hmono, fun r => fun q q' hq => ?_, fun q r => ?_⟩
  · rw [← NNReal.coe_le_coe, hinc, hinc]
    have : (q : ℝ) ≤ q' := hq
    gcongr
  · rw [← NNReal.coe_le_coe, hinc]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (σ : ℝ) ^ 2 * σ ^ 2 ≤ (σ ^ 2 + q * σ₀ ^ 2) * (σ ^ 2 + (q + r) * σ₀ ^ 2) := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * σ₀ ^ 4 * r)
    refine le_trans (le_of_eq (by ring)) h2

/-- An increment of the posterior mean difference is a difference of errors, up to a constant. -/
theorem postDiff_sub_eq (s t : ℝ≥0) (ω : Ω) :
    postDiff μ₀ σ₀ σ S B t ω - postDiff μ₀ σ₀ σ S B s ω
      = (postError σ₀ σ S B true s - postError σ₀ σ S B false s
          - (postError σ₀ σ S B true t - postError σ₀ σ S B false t)) ω
        + ((μ₀ true - μ₀ false) * ((postVar σ₀ σ t - postVar σ₀ σ s) / σ₀ ^ 2)) := by
  simp only [postDiff, postMean, signal, postError, linComb, Pi.sub_apply]
  ring

/-- **The posterior mean difference has independent normal increments** and continuous paths, and
it is the conditional expectation of `S ℓ - S r`. -/
theorem isLearningProcess_postDiff (h : IsChernoffModel μ₀ σ₀ σ S B P) :
    IsLearningProcess h.info (postDiff μ₀ σ₀ σ S B) (diffVar σ₀ σ)
      (fun ω => S true ω - S false ω) P := by
  have hP := h.isProbabilityMeasure
  have hσ : (0 : ℝ) < σ := h.2.1
  refine ⟨fun t => (h.measurable_postMean_info true t).sub (h.measurable_postMean_info false t),
    fun ω => ?_, fun s t hst => ?_, (h.memLp_utility true).sub (h.memLp_utility false),
    fun t => ?_⟩
  · have h1 : Continuous fun t => ((postVar σ₀ σ t : ℝ≥0) : ℝ) := by
      unfold postVar
      push_cast
      exact continuous_const.div (by fun_prop) fun t => by positivity
    have h2 : ∀ x, Continuous fun t => signal S B σ x t ω := fun x =>
      (NNReal.continuous_coe.mul_const _).add ((h.2.2.2.2.1 x ω).const_mul _)
    have h3 := h2 true
    have h4 := h2 false
    simp only [postDiff, postMean]
    fun_prop
  · set D : Ω → ℝ := postError σ₀ σ S B true s - postError σ₀ σ S B false s
      - (postError σ₀ σ S B true t - postError σ₀ σ S B false t) with hD
    set k : ℝ := (μ₀ true - μ₀ false) * ((postVar σ₀ σ t - postVar σ₀ σ s) / σ₀ ^ 2) with hk
    have L := fun x r => h.memLp_postError (σ₀ := σ₀) x r
    have hL : ∀ r, MemLp (postError σ₀ σ S B true r - postError σ₀ σ S B false r) 2 P := fun r =>
      (L true r).sub (L false r)
    have hDm : Measurable D :=
      ((h.measurable_postError true s).sub (h.measurable_postError false s)).sub
      ((h.measurable_postError true t).sub (h.measurable_postError false t))
    have hDspan : D ∈ Submodule.span ℝ (Set.range (primitives S B)) :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (postError_mem_span _ _) (postError_mem_span _ _))
        (Submodule.sub_mem _ (postError_mem_span _ _) (postError_mem_span _ _))
    have hvst : postVar σ₀ σ t ≤ postVar σ₀ σ s := (postVar_antitone h.2.1).1 hst
    have hcc : ∀ r q, r ≤ q → cov[postError σ₀ σ S B true r - postError σ₀ σ S B false r,
        postError σ₀ σ S B true q - postError σ₀ σ S B false q; P] = 2 * postVar σ₀ σ q := by
      intro r q hrq
      rw [covariance_sub_left (L _ _) (L _ _) (hL q), covariance_sub_right (L _ _) (L _ _) (L _ _),
        covariance_sub_right (L _ _) (L _ _) (L _ _), h.covariance_postError _ _ hrq,
        h.covariance_postError _ _ hrq, h.covariance_postError _ _ hrq,
        h.covariance_postError _ _ hrq]
      simp
      ring
    have hvar : Var[D; P] = ((diffVar σ₀ σ t - diffVar σ₀ σ s : ℝ≥0) : ℝ) := by
      rw [← covariance_self hDm.aemeasurable, hD, covariance_sub_left (hL s) (hL t)
        ((hL s).sub (hL t)), covariance_sub_right (hL s) (hL s) (hL t),
        covariance_sub_right (hL t) (hL s) (hL t), hcc _ _ le_rfl, hcc _ _ le_rfl, hcc _ _ hst,
        covariance_comm, hcc _ _ hst,
        NNReal.coe_sub ((isLearningCurve_diffVar h.2.1).1 hst), coe_diffVar h.2.1,
        coe_diffVar h.2.1]
      ring
    have hmean : ∫ ω, D ω ∂P = -k := by
      have I := fun x r => (L x r).integrable one_le_two
      have e : ∫ ω, D ω ∂P = ∫ ω, (postError σ₀ σ S B true s ω - postError σ₀ σ S B false s ω
          - (postError σ₀ σ S B true t ω - postError σ₀ σ S B false t ω)) ∂P := rfl
      have I2 : ∀ r, Integrable (fun ω => postError σ₀ σ S B true r ω
        - postError σ₀ σ S B false r ω) P := fun r => (I _ _).sub (I _ _)
      rw [e, integral_sub (I2 s) (I2 t), integral_sub (I _ _) (I _ _),
        integral_sub (I _ _) (I _ _), h.integral_postError, h.integral_postError,
        h.integral_postError, h.integral_postError, hk]
      ring
    have hinc : (fun ω => postDiff μ₀ σ₀ σ S B t ω - postDiff μ₀ σ₀ σ S B s ω)
        = fun ω => D ω + k := funext fun ω => postDiff_sub_eq s t ω
    rw [hinc]
    constructor
    · refine ⟨(hDm.add_const _).aemeasurable, ?_⟩
      have h1 := (h.map_of_mem_span hDspan).map_eq_gaussianReal
      rw [hmean, hvar, Real.toNNReal_coe] at h1
      have h2 : P.map (fun ω => D ω + k) = (P.map D).map (· + k) :=
        (Measure.map_map (measurable_id.add_const _) hDm).symm
      rw [h2, h1, gaussianReal_map_add_const, neg_add_cancel]
    · have h1 := h.indep_info (ι := Unit) s (Y := fun _ => D) (fun _ => hDm) (fun _ => hDspan)
        fun _ y r hr => by
          have hsig : MemLp (signal S B σ y r) 2 P := h.memLp_linComb _ _ _ _
          rw [hD, covariance_sub_left (hL s) (hL t) hsig, covariance_sub_left (L _ _) (L _ _) hsig,
            covariance_sub_left (L _ _) (L _ _) hsig, h.covariance_postError_signal _ _ hr,
            h.covariance_postError_signal _ _ hr,
            h.covariance_postError_signal _ _ (hr.trans hst),
            h.covariance_postError_signal _ _ (hr.trans hst)]
          simp
      refine indep_of_indep_of_le_left h1 (Measurable.comap_le ?_)
      exact (measurable_family (fun _ : Unit => D) ()).add_const _
  · have h1 := condExp_sub ((h.memLp_utility true).integrable one_le_two)
      ((h.memLp_utility false).integrable one_le_two) (h.info t)
    filter_upwards [h1, h.condExp_utility true t, h.condExp_utility false t] with ω h2 h3 h4
    have h5 : (P[fun ω => S true ω - S false ω | h.info t]) ω
        = (P[S true | h.info t]) ω - (P[S false | h.info t]) ω := h2
    rw [h5, postDiff, h3, h4]

/-! ## The model exists -/

/-- A Brownian motion on one probability space gives one on every space that maps onto it. -/
theorem isPreBrownianReal_comp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) {g : Ω' → Ω}
    (hg : MeasurePreserving g Q P) : IsPreBrownianReal (fun t ω => W t (g ω)) Q := by
  refine ⟨fun I => ?_⟩
  have hm : Measurable fun ω => I.restrict (W · ω) := Measurable.of_eval fun i => hWm i
  refine ⟨(hm.comp hg.measurable).aemeasurable, ?_⟩
  have h1 : Q.map (fun ω => I.restrict (fun t => W t (g ω)))
      = (Q.map g).map (fun ω => I.restrict (W · ω)) := (Measure.map_map hm hg.measurable).symm
  rw [h1, hg.map_eq, (hW.hasLaw I).map_eq]

/-- Independence is kept under a measure preserving map. -/
theorem indepFun_comp_measurePreserving {Ω' α β : Type*} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace α] [MeasurableSpace β] {Q : Measure Ω'} {f : Ω → α} {f' : Ω → β}
    (hf : Measurable f) (hf' : Measurable f') (h : IndepFun f f' P) {g : Ω' → Ω}
    (hg : MeasurePreserving g Q P) : IndepFun (fun ω => f (g ω)) (fun ω => f' (g ω)) Q := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 := h s t hs ht
  rw [← hg.measure_preimage ((hf hs).inter (hf' ht)).nullMeasurableSet,
    ← hg.measure_preimage (hf hs).nullMeasurableSet,
    ← hg.measure_preimage (hf' ht).nullMeasurableSet] at h1
  exact h1

/-- **The Chernoff model exists**, for all prior means and all positive `σ₀` and `σ`. -/
theorem exists_chernoffModel (μ₀ : Bool → ℝ) {σ₀ σ : ℝ≥0} (h0 : 0 < σ₀) (h : 0 < σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : Bool → Ω → ℝ)
      (B : Bool → ℝ≥0 → Ω → ℝ), IsChernoffModel μ₀ σ₀ σ S B P := by
  obtain ⟨Ω, mΩ, P, hP, W, hW, hWm, hWc⟩ := exists_isBrownianReal_measurable_continuous
  set ν : Bool → Measure (ℝ × Ω) := fun x => (gaussianReal (μ₀ x) (σ₀ ^ 2)).prod P with hν
  have hνP : ∀ x, IsProbabilityMeasure (ν x) := fun x => by
    simp only [hν]
    infer_instance
  let pr : Bool → (ℝ × Ω) × (ℝ × Ω) → ℝ × Ω := fun x ω => if x then ω.1 else ω.2
  have hpr : ∀ x, MeasurePreserving (pr x) ((ν true).prod (ν false)) (ν x) := fun x => by
    cases x
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hWp : Measurable fun ω t => W t ω := Measurable.of_eval hWm
  have hpair : Measurable fun p : ℝ × Ω => (p.1, fun t => W t p.2) :=
    measurable_fst.prodMk (hWp.comp measurable_snd)
  have h1 : ∀ x, MeasurePreserving (fun ω => (pr x ω).1) ((ν true).prod (ν false))
      (gaussianReal (μ₀ x) (σ₀ ^ 2)) := fun x => measurePreserving_fst.comp (hpr x)
  have h2 : ∀ x, MeasurePreserving (fun ω => (pr x ω).2) ((ν true).prod (ν false)) P := fun x =>
    measurePreserving_snd.comp (hpr x)
  refine ⟨(ℝ × Ω) × (ℝ × Ω), inferInstance, (ν true).prod (ν false), fun x ω => (pr x ω).1,
    fun x t ω => W t (pr x ω).2, h0, h, fun x => (h1 x).measurable,
    fun x t => (hWm t).comp (h2 x).measurable, fun x ω => (hWc _).1,
    fun x => ⟨(h1 x).measurable.aemeasurable, (h1 x).map_eq⟩,
    fun x => isPreBrownianReal_comp hW.toIsPreBrownianReal hWm (h2 x), fun x => ?_, ?_⟩
  · exact indepFun_comp_measurePreserving measurable_fst (hWp.comp measurable_snd)
      (indepFun_prod measurable_id hWp) (hpr x)
  · exact indepFun_prod hpair hpair

end Strzalecki.ResponseTimes
