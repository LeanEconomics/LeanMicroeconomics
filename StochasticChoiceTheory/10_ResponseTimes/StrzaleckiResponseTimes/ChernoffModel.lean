/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.BoundaryLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# The Chernoff model

Strzalecki, *Stochastic Choice Theory*, Section 9.6 (p. 129). The true utilities `S ℓ`, `S r` are
independent, `S x ∼ N(μ₀ x, σ₀²)`; the agent observes the signals `M x t = t S x + σ B x t`, with
independent Brownian motions `B ℓ`, `B r` that are independent of the utilities
(`IsChernoffModel`).

This file has the posterior mean `postMean` and variance `postVar` of formula (9.6), the fact that
the posterior precision is `σ₀⁻² + t σ⁻²`, linear in time (`postVar_inv`), the joint normality of
all variables in the model, their covariances, and the information of the agent (`info`). The
posterior distribution is in `ChernoffPosterior`.

The option `ℓ` is `true` and `r` is `false`. The proofs rest on one fact: jointly normal variables
are independent if they are uncorrelated (`indep_info`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {μ₀ : Bool → ℝ} {σ₀ σ : ℝ≥0} {S : Bool → Ω → ℝ} {B : Bool → ℝ≥0 → Ω → ℝ}

/-- **The Chernoff model** (Strzalecki, p. 129): `σ₀, σ > 0`; the utilities `S x ∼ N(μ₀ x, σ₀²)` and
the Brownian motions `B x`, with continuous paths, are measurable; `S x` is independent of `B x`,
and the pairs `(S x, B x)` are independent across the two options `x`. -/
def IsChernoffModel (μ₀ : Bool → ℝ) (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  0 < σ₀ ∧ 0 < σ ∧ (∀ x, Measurable (S x)) ∧ (∀ x t, Measurable (B x t)) ∧
    (∀ x ω, Continuous fun t => B x t ω) ∧
    (∀ x, HasLaw (S x) (gaussianReal (μ₀ x) (σ₀ ^ 2)) P) ∧ (∀ x, IsPreBrownianReal (B x) P) ∧
    (∀ x, IndepFun (S x) (fun ω t => B x t ω) P) ∧
    IndepFun (fun ω => (S true ω, fun t => B true t ω))
      (fun ω => (S false ω, fun t => B false t ω)) P

/-- The cumulative signal `M x t = t S x + σ B x t` (Strzalecki, p. 129). -/
def signal (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0) (x : Bool) (t : ℝ≥0) (ω : Ω) :
    ℝ := t * S x ω + σ * B x t ω

/-- The posterior variance `σ t²` of formula (9.6). -/
noncomputable def postVar (σ₀ σ : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := σ₀ ^ 2 * σ ^ 2 / (σ ^ 2 + t * σ₀ ^ 2)

/-- The posterior mean `μ x t = μ₀ x σ t² / σ₀² + M x t σ t² / σ²` of formula (9.6). -/
noncomputable def postMean (μ₀ : Bool → ℝ) (σ₀ σ : ℝ≥0) (S : Bool → Ω → ℝ)
    (B : Bool → ℝ≥0 → Ω → ℝ) (x : Bool) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ₀ x * (postVar σ₀ σ t / σ₀ ^ 2) + signal S B σ x t ω * (postVar σ₀ σ t / σ ^ 2)

/-- **Formula (9.6), the posterior precision** (Strzalecki, p. 129):
`σ t⁻² = σ₀⁻² + t σ⁻²`, which is deterministic and linear in time. -/
theorem postVar_inv (h0 : 0 < σ₀) (h : 0 < σ) (t : ℝ≥0) :
    (postVar σ₀ σ t)⁻¹ = (σ₀ ^ 2)⁻¹ + t * (σ ^ 2)⁻¹ := by
  unfold postVar
  field_simp

/-- The defining equation of the posterior variance, without fractions. -/
theorem postVar_mul (h : 0 < σ) (t : ℝ≥0) :
    (postVar σ₀ σ t : ℝ) * (σ ^ 2 + t * σ₀ ^ 2) = σ₀ ^ 2 * σ ^ 2 := by
  have hσ : (0 : ℝ) < σ := h
  unfold postVar
  push_cast
  field_simp

/-! ## The jointly normal family -/

/-- The utilities and the Brownian motions as one family of random variables. -/
def primitives (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) : Bool × Option ℝ≥0 → Ω → ℝ
  | (x, none) => S x
  | (x, some t) => B x t

/-- The model lives on a probability space. -/
theorem IsChernoffModel.isProbabilityMeasure (h : IsChernoffModel μ₀ σ₀ σ S B P) :
    IsProbabilityMeasure P :=
  (h.2.2.2.2.2.2.1 true).isGaussianProcess.isProbabilityMeasure

/-- **Joint normality** of the utilities and the Brownian motions. -/
theorem IsChernoffModel.isGaussianProcess (h : IsChernoffModel μ₀ σ₀ σ S B P) :
    IsGaussianProcess (primitives S B) P := by
  classical
  obtain ⟨-, -, hSm, hBm, -, hS, hB, hSB, hind⟩ := h
  refine ⟨fun I => ?_⟩
  set J : Finset ℝ≥0 := I.biUnion fun i => i.2.toFinset with hJ
  have hmem : ∀ i ∈ I, ∀ t, i.2 = some t → t ∈ J := fun i hi t ht =>
    Finset.mem_biUnion.2 ⟨i, hi, by rw [Option.mem_toFinset]; exact ht⟩
  have hres : Measurable fun f : ℝ≥0 → ℝ => J.restrict f := Finset.measurable_restrict J
  have h1 : ∀ x, HasGaussianLaw (fun ω => (S x ω, J.restrict (B x · ω))) P := fun x => by
    have hSx : HasGaussianLaw (S x) P := 
      { aemeasurable := (hSm x).aemeasurable
        isGaussian_map := by rw [(hS x).map_eq]; infer_instance }
    exact IndepFun.hasGaussianLaw hSx ((hB x).isGaussianProcess.hasGaussianLaw J)
      ((hSB x).comp measurable_id hres)
  have hres2 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) => (p.1, J.restrict p.2) :=
    measurable_fst.prodMk (hres.comp measurable_snd)
  have h2 := IndepFun.hasGaussianLaw (h1 true) (h1 false) (hind.comp hres2 hres2)
  let pr : Bool → ((ℝ × (J → ℝ)) × (ℝ × (J → ℝ))) →L[ℝ] (ℝ × (J → ℝ)) := fun x =>
    if x then ContinuousLinearMap.fst ℝ _ _ else ContinuousLinearMap.snd ℝ _ _
  let co : Option ℝ≥0 → (ℝ × (J → ℝ)) →L[ℝ] ℝ := fun o =>
    match o with
    | none => ContinuousLinearMap.fst ℝ _ _
    | some t => if ht : t ∈ J then
        (ContinuousLinearMap.proj ⟨t, ht⟩).comp (ContinuousLinearMap.snd ℝ _ _) else 0
  let K : ((ℝ × (J → ℝ)) × (ℝ × (J → ℝ))) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => (co i.1.2).comp (pr i.1.1)
  have h3 := h2.map_fun K
  convert! h3 using 1
  funext ω i
  obtain ⟨⟨x, o⟩, hi⟩ := i
  rcases o with - | t
  · cases x <;> rfl
  · have ht : t ∈ J := hmem _ hi t rfl
    cases x <;> simp [K, co, pr, primitives, ht]

/-- A finite linear combination of the family is a continuous linear function of finitely many of
its members. -/
theorem exists_of_mem_span {Y : Ω → ℝ} (hY : Y ∈ Submodule.span ℝ (Set.range (primitives S B))) :
    ∃ (I : Finset (Bool × Option ℝ≥0)) (K : (I → ℝ) →L[ℝ] ℝ),
      ∀ ω, Y ω = K (I.restrict (primitives S B · ω)) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hY
  refine ⟨c.support, ∑ i : c.support, c i • ContinuousLinearMap.proj i, fun ω => ?_⟩
  rw [Finsupp.sum, Finset.sum_apply, ← Finset.sum_coe_sort, sum_apply]
  rfl

/-- A finite linear combination of the family is normal. -/
theorem IsChernoffModel.map_of_mem_span (h : IsChernoffModel μ₀ σ₀ σ S B P) {Y : Ω → ℝ}
    (hY : Y ∈ Submodule.span ℝ (Set.range (primitives S B))) :
    HasGaussianLaw Y P := by
  obtain ⟨I, K, hK⟩ := exists_of_mem_span hY
  have h1 := (h.isGaussianProcess.hasGaussianLaw I).map_fun K
  convert! h1 using 1
  funext ω
  exact hK ω

/-- A linear combination of the utility `S x` and the value `B x t`. -/
def linComb (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (x : Bool) (a b : ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ := a * S x ω + b * B x t ω

/-- Linear combinations are in the span of the family. -/
theorem linComb_mem_span (x : Bool) (a b : ℝ) (t : ℝ≥0) :
    linComb S B x a b t ∈ Submodule.span ℝ (Set.range (primitives S B)) :=
  Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨(x, none), rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨(x, some t), rfl⟩))

/-- Linear combinations are square integrable. -/
theorem IsChernoffModel.memLp_linComb (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool) (a b : ℝ)
    (t : ℝ≥0) : MemLp (linComb S B x a b t) 2 P := by
  have hG := h.isGaussianProcess
  exact ((hG.hasGaussianLaw_eval (x, none)).memLp_two.const_mul a).add
    ((hG.hasGaussianLaw_eval (x, some t)).memLp_two.const_mul b)

/-- The covariance of two linear combinations. -/
theorem IsChernoffModel.covariance_linComb (h : IsChernoffModel μ₀ σ₀ σ S B P) (x y : Bool)
    (a b a' b' : ℝ) (t r : ℝ≥0) : cov[linComb S B x a b t, linComb S B y a' b' r; P]
      = if x = y then a * a' * σ₀ ^ 2 + b * b' * min t r else 0 := by
  have hP := h.isProbabilityMeasure
  have hG := h.isGaussianProcess
  obtain ⟨-, -, hSm, hBm, -, hS, hB, hSB, hind⟩ := h
  have mS : ∀ x, MemLp (S x) 2 P := fun x => (hG.hasGaussianLaw_eval (x, none)).memLp_two
  have mB : ∀ x t, MemLp (B x t) 2 P := fun x t => (hG.hasGaussianLaw_eval (x, some t)).memLp_two
  have e1 : ∀ x a b t, linComb S B x a b t = (fun ω => a * S x ω) + fun ω => b * B x t ω :=
    fun _ _ _ _ => rfl
  have c1 : ∀ x r, cov[S x, B x r; P] = 0 := fun x r =>
    ((hSB x).comp (φ := id) (ψ := fun f : ℝ≥0 → ℝ => f r) measurable_id
      (measurable_pi_apply r)).covariance_eq_zero (mS x) (mB x r)
  have hp1 : Measurable fun p : ℝ × (ℝ≥0 → ℝ) => p.1 := measurable_fst
  have hp2 : ∀ r, Measurable fun p : ℝ × (ℝ≥0 → ℝ) => p.2 r := fun r =>
    (measurable_pi_apply r).comp measurable_snd
  have d1 : cov[S true, S false; P] = 0 := (hind.comp hp1 hp1).covariance_eq_zero (mS _) (mS _)
  have d2 : ∀ r, cov[S true, B false r; P] = 0 := fun r =>
    (hind.comp hp1 (hp2 r)).covariance_eq_zero (mS _) (mB _ _)
  have d3 : ∀ t, cov[B true t, S false; P] = 0 := fun t =>
    (hind.comp (hp2 t) hp1).covariance_eq_zero (mB _ _) (mS _)
  have d4 : ∀ t r, cov[B true t, B false r; P] = 0 := fun t r =>
    (hind.comp (hp2 t) (hp2 r)).covariance_eq_zero (mB _ _) (mB _ _)
  have hvar : ∀ x, cov[S x, S x; P] = σ₀ ^ 2 := fun x => by
    rw [covariance_self (hSm x).aemeasurable, (hS x).variance_eq, variance_id_gaussianReal]
    push_cast
    rfl
  have hbil : cov[linComb S B x a b t, linComb S B y a' b' r; P]
      = a * a' * cov[S x, S y; P] + a * b' * cov[S x, B y r; P] + b * a' * cov[B x t, S y; P]
        + b * b' * cov[B x t, B y r; P] := by
    rw [e1, e1, covariance_add_left ((mS x).const_mul a) ((mB x t).const_mul b)
      (((mS y).const_mul a').add ((mB y r).const_mul b')),
      covariance_add_right ((mS x).const_mul a) ((mS y).const_mul a') ((mB y r).const_mul b'),
      covariance_add_right ((mB x t).const_mul b) ((mS y).const_mul a') ((mB y r).const_mul b')]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hbil]
  split_ifs with hxy
  · subst hxy
    rw [hvar, c1, covariance_comm (B x t), c1, (hB x).covariance_eval]
    push_cast
    ring
  · cases x <;> cases y
    · exact absurd rfl hxy
    · rw [covariance_comm, d1, covariance_comm, d3, covariance_comm, d2, covariance_comm, d4]
      ring
    · rw [d1, d2, d3, d4]
      ring
    · exact absurd rfl hxy

/-- The signal is a linear combination. -/
theorem signal_eq_linComb (x : Bool) (t : ℝ≥0) :
    signal S B σ x t = linComb S B x t σ t := rfl

/-! ## The information of the agent -/

/-- The two signals are measurable. -/
theorem IsChernoffModel.measurable_signal (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable (signal S B σ x t) :=
  ((h.2.2.1 x).const_mul _).add ((h.2.2.2.1 x t).const_mul _)

/-- The pair of signals at time `t` is measurable. -/
theorem IsChernoffModel.stronglyMeasurable_signals (h : IsChernoffModel μ₀ σ₀ σ S B P)
    (t : ℝ≥0) : StronglyMeasurable fun ω (x : Bool) => signal S B σ x t ω :=
  (Measurable.of_eval fun x => h.measurable_signal x t).stronglyMeasurable

/-- The information of the agent: the signals about both options up to time `t`. -/
def IsChernoffModel.info (h : IsChernoffModel μ₀ σ₀ σ S B P) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t ω (x : Bool) => signal S B σ x t ω) h.stronglyMeasurable_signals

/-- The signals are known. -/
theorem IsChernoffModel.measurable_signal_info (h : IsChernoffModel μ₀ σ₀ σ S B P) (x : Bool)
    (t : ℝ≥0) : Measurable[h.info t] (signal S B σ x t) := by
  have h1 := (Filtration.stronglyAdapted_natural h.stronglyMeasurable_signals t).measurable
  exact (measurable_pi_apply x).comp h1

/-- **Uncorrelated normal variables are independent of the information.** A family of finite
linear combinations of the utilities and the Brownian motions that is uncorrelated with the signals
up to time `t` is independent of the information at time `t`. -/
theorem IsChernoffModel.indep_info (h : IsChernoffModel μ₀ σ₀ σ S B P) {ι : Type*} (t : ℝ≥0)
    {Y : ι → Ω → ℝ} (hYm : ∀ i, Measurable (Y i))
    (hY : ∀ i, Y i ∈ Submodule.span ℝ (Set.range (primitives S B)))
    (hcov : ∀ i x, ∀ r ≤ t, cov[Y i, signal S B σ x r; P] = 0) :
    Indep (MeasurableSpace.comap (fun ω i => Y i ω) inferInstance) (h.info t) P := by
  classical
  set Z : Bool × Set.Iic t → Ω → ℝ := fun p => signal S B σ p.1 p.2 with hZ
  have hG : IsGaussianProcess (Sum.elim Y Z) P := by
    refine h.isGaussianProcess.of_isGaussianProcess fun s => ?_
    rcases s with i | ⟨x, r⟩
    · exact exists_of_mem_span (hY i)
    · refine ⟨{(x, none), (x, some (r : ℝ≥0))},
        ((r : ℝ≥0) : ℝ) • ContinuousLinearMap.proj ⟨(x, none), by simp⟩
          + (σ : ℝ) • ContinuousLinearMap.proj ⟨(x, some (r : ℝ≥0)), by simp⟩, fun ω => ?_⟩
      rfl
  have hind := hG.indepFun_of_covariance_eq_zero (fun i => (hYm i).aemeasurable)
    (fun p => (h.measurable_signal p.1 p.2).aemeasurable) fun i p => hcov i p.1 p.2 p.2.2
  have hcur : Measurable fun (f : Bool × Set.Iic t → ℝ) (r : Set.Iic t) (x : Bool) => f (x, r) :=
    Measurable.of_eval fun r => Measurable.of_eval fun x => measurable_pi_apply _
  have h1 := hind.comp measurable_id hcur
  rw [IndepFun_iff_Indep] at h1
  have e : h.info t = MeasurableSpace.comap
      (fun ω (r : Set.Iic t) (x : Bool) => signal S B σ x r ω) inferInstance :=
    Filtration.natural_eq_comap _ _ t
  rw [e]
  exact h1

end Strzalecki.ResponseTimes
