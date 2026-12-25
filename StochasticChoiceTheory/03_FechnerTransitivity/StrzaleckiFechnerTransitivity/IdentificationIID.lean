/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.CDF
import StrzaleckiFechnerTransitivity.DebreuTheorem
import StrzaleckiLogitMixtures.IndependentARU
import StrzaleckiStochasticRisk.ShockGap

/-!
# Identification of additive random utility with i.i.d. shocks

Strzalecki, *Stochastic Choice Theory*, Section 3.2.2 with Proposition 3.10 (p. 32), Appendix A.3.2
(p. 168), and the statement on p. 37 that i.i.d. ARU with a positive density is Fechnerian.

* `PositiveDensity μ`: the common distribution `μ` of the shocks has an everywhere positive density.
  For finite `X` this is the notion of Section 1.6 for the joint distribution of the shocks
  (`hasPositiveDensity_iff_law`).
* `differenceCDF μ` is the distribution function `F` of the difference of two shocks.
* Proposition 3.10 follows from the uniqueness part of Theorem 3.21, as in the book: a continuous
  `F` and an interval of utilities give Richness.
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### Positive density -/

/-- The distribution `μ` on the real line has an **everywhere positive density** (Strzalecki,
p. 16, for the common distribution of i.i.d. shocks). -/
def PositiveDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ENNReal, Measurable f ∧ (∀ t, 0 < f t) ∧ μ = volume.withDensity f

theorem PositiveDensity.absolutelyContinuous {μ : Measure ℝ} (h : PositiveDensity μ) :
    μ ≪ volume := by
  obtain ⟨f, -, -, rfl⟩ := h
  exact withDensity_absolutelyContinuous _ _

theorem PositiveDensity.volume_absolutelyContinuous {μ : Measure ℝ} (h : PositiveDensity μ) :
    volume ≪ μ := by
  obtain ⟨f, hf, h0, rfl⟩ := h
  exact withDensity_absolutelyContinuous' hf.aemeasurable (ae_of_all _ fun t => (h0 t).ne')

/-- A distribution has a positive density iff it has the same null sets as Lebesgue measure. -/
theorem positiveDensity_iff {μ : Measure ℝ} [IsFiniteMeasure μ] :
    PositiveDensity μ ↔ μ ≪ volume ∧ volume ≪ μ := by
  refine ⟨fun h => ⟨h.absolutelyContinuous, h.volume_absolutelyContinuous⟩, fun ⟨h1, h2⟩ => ?_⟩
  let g := μ.rnDeriv volume
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have h3 : ∀ᵐ t ∂(volume : Measure ℝ), 0 < g t := h2.ae_le (Measure.rnDeriv_pos h1)
  refine ⟨fun t => if 0 < g t then g t else 1,
    Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const, fun t => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact one_pos
  · refine (Measure.withDensity_rnDeriv_eq _ _ h1).symm.trans (withDensity_congr_ae ?_)
    exact h3.mono fun t ht => (ite_eq_left ht).symm

/-- Normal distributions have positive densities. -/
theorem positiveDensity_gaussian (m : ℝ) {s : NNReal} (hs : s ≠ 0) :
    PositiveDensity (gaussianReal m s) :=
  positiveDensity_iff.2
    ⟨gaussianReal_absolutelyContinuous m hs, gaussianReal_absolutelyContinuous' m hs⟩

/-- For finite nonempty `X` and i.i.d. shocks, the joint distribution of the shocks has a positive
density, as on p. 16 of the book, iff their common distribution has one. -/
theorem hasPositiveDensity_iff_law [Fintype X] [Nonempty X] {P : Measure Ω} {μ : Measure ℝ}
    {ε : Ω → X → ℝ} (h : IIDShocks P μ ε) (hε : ∀ x, Measurable fun ω => ε ω x) :
    HasPositiveDensity P ε ↔ PositiveDensity μ := by
  have := h.isProb
  have := h.indep.isProbabilityMeasure
  rw [positiveDensity_iff]
  constructor
  · intro h1
    obtain ⟨h2, h3⟩ := hasPositiveDensity_iff.1 h1
    obtain ⟨x⟩ := ‹Nonempty X›
    have hm : Measurable ε := measurable_pi_iff.2 hε
    have h4 : P.map (fun ω => ε ω x) = (P.map ε).map fun e => e x :=
      (Measure.map_map (measurable_pi_apply x) hm).symm
    constructor
    · rw [← h.law x, h4]
      exact (h2.map (measurable_pi_apply x)).trans
        (Measure.quasiMeasurePreserving_eval (fun _ => volume) x).absolutelyContinuous
    · classical
      refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
      rw [← h.law x, h4, Measure.map_apply (measurable_pi_apply x) hN] at hN0
      have h5 := h3 hN0
      have h6 : (fun e : X → ℝ => e x) ⁻¹' N =
          Set.univ.pi fun y => if y = x then N else Set.univ := by
        ext e
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
        refine ⟨fun he y => ?_, fun he => by simpa using he x⟩
        split_ifs with hy
        · exact hy ▸ he
        · trivial
      rw [h6, volume_pi, Measure.pi_pi, Finset.prod_eq_zero_iff] at h5
      obtain ⟨y, -, hy⟩ := h5
      split_ifs at hy with hyx
      · exact hy
      · simp at hy
  · rintro ⟨h1, h2⟩
    exact hasPositiveDensity_of_independent h.indep hε (fun x => by rwa [h.law x])
      fun x => by rwa [h.law x]

/-! ### The distribution of the difference -/

theorem differenceCDF_eq_gap (μ : Measure ℝ) : differenceCDF μ = StochasticRisk.gap μ := rfl

/-- The distribution function of the difference is continuous if the shocks have a density. -/
theorem continuous_differenceCDF {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    Continuous (differenceCDF μ) := by
  have : NullSingletonClass μ := ⟨fun x => hμ (measure_singleton x)⟩
  exact StochasticRisk.continuous_gap μ

/-- **"The function `F` is strictly increasing since `ε` has a positive density (why?)"**
(Strzalecki, p. 168). -/
theorem claim_A_3_2_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : PositiveDensity μ) :
    StrictMono (differenceCDF μ) := by
  have := hμ.volume_absolutelyContinuous.isOpenPosMeasure
  exact StochasticRisk.gap_strictMono μ

/-- The distribution of the difference `ε(y) - ε(x)` of two independent shocks. -/
noncomputable def differenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map fun p => p.2 - p.1

theorem isProbabilityMeasure_differenceLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (differenceLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem differenceLaw_real_Iic (μ : Measure ℝ) (t : ℝ) :
    (differenceLaw μ).real (Set.Iic t) = differenceCDF μ t := by
  rw [differenceLaw, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

/-- `F` determines the distribution of the difference of the shocks. -/
theorem differenceLaw_eq_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    differenceLaw μ = differenceLaw ν ↔ differenceCDF μ = differenceCDF ν := by
  have := isProbabilityMeasure_differenceLaw μ
  have := isProbabilityMeasure_differenceLaw ν
  constructor <;> intro h
  · funext t
    rw [← differenceLaw_real_Iic, ← differenceLaw_real_Iic, h]
  · refine Measure.eq_of_cdf _ _ ?_
    refine StieltjesFunction.ext fun t => ?_
    rw [cdf_eq_real, cdf_eq_real, differenceLaw_real_Iic, differenceLaw_real_Iic, h]

theorem tendsto_differenceCDF (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Filter.Tendsto (differenceCDF μ) Filter.atTop (nhds 1) := by
  have := isProbabilityMeasure_differenceLaw μ
  refine (tendsto_cdf_atTop (differenceLaw μ)).congr fun t => ?_
  rw [cdf_eq_real, differenceLaw_real_Iic]

/-! ### I.i.d. ARU with a positive density is Fechnerian -/

/-- **"A canonical Fechnerian model is i.i.d. ARU with positive density"** (Strzalecki, p. 37): `F`
is the distribution function of the difference of two shocks. -/
theorem claim_3_6_iid_fechnerian {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ}
    {ρ : SCF X} (h : IIDARURep P μ v ε ρ) (hμ : PositiveDensity μ) :
    FechnerRep v (differenceCDF μ) ρ := by
  have := h.iid.isProb
  exact ⟨equation_3_3 h, (claim_A_3_2_strictMono hμ).strictMonoOn _,
    fun k _ => claim_3_2_symmetric hμ.absolutelyContinuous k⟩

/-- I.i.d. ARU models with a positive density exist for every `v` and every set `X`. -/
theorem claim_3_6_iid_instance (v : X → ℝ) : ∃ ρ : SCF X,
    IIDARURep (Measure.infinitePi fun _ : X => gaussianReal 0 1) (gaussianReal 0 1) v
      (fun e => e) ρ ∧ PositiveDensity (gaussianReal 0 1) ∧
        FechnerRep v (differenceCDF (gaussianReal 0 1)) ρ := by
  obtain ⟨ρ, h⟩ := claim_3_2_probit (one_ne_zero (α := NNReal)) v
  have h1 := positiveDensity_gaussian 0 (one_ne_zero (α := NNReal))
  exact ⟨ρ, h, h1, claim_3_6_iid_fechnerian h h1⟩

/-- A continuous `F` and an interval of utilities give Richness. -/
theorem FechnerRep.richness {v : X → ℝ} {F : ℝ → ℝ} {ρ : SCF X} (h : FechnerRep v F ρ)
    (hF : Continuous F) (hv : (Set.range v).OrdConnected) : Richness ρ := by
  intro x y z α h1 h2
  have h3 : ContinuousOn (fun s => F (s - v y)) (Set.uIcc (v x) (v z)) := by fun_prop
  rw [h.binary_eq] at h1 h2
  obtain ⟨s, hs, hα⟩ := intermediate_value_uIcc h3
    (Set.mem_uIcc_of_le h1 h2 : α ∈ Set.uIcc (F (v x - v y)) (F (v z - v y)))
  obtain ⟨w, rfl⟩ := hv.uIcc_subset ⟨x, rfl⟩ ⟨z, rfl⟩ hs
  exact ⟨w, by rw [h.binary_eq, ← hα]⟩

/-! ### Proposition 3.10 -/

/-- **Proposition 3.10** (Strzalecki, p. 32): let `ρ` have two i.i.d. ARU representations with
positive densities, with utilities `v₁`, `v₂` and difference distribution functions `F₁`, `F₂`. If
the range of `v₁` is an interval, then `v₂ = α v₁ + β` with `α > 0`, and `F₂(t) = F₁(α⁻¹ t)` for all
`t ∈ {v₂(x) - v₂(y) : x, y ∈ X}`. (The book asks for a nontrivial interval. For a single point the
statement holds too; nontriviality makes `α` and `β` unique, see `proposition_3_10_scale`.) -/
theorem proposition_3_10 {P₁ : Measure Ω} {P₂ : Measure Ω'} {μ₁ μ₂ : Measure ℝ} {v₁ v₂ : X → ℝ}
    {ε₁ : Ω → X → ℝ} {ε₂ : Ω' → X → ℝ} {ρ : SCF X} (h₁ : IIDARURep P₁ μ₁ v₁ ε₁ ρ)
    (h₂ : IIDARURep P₂ μ₂ v₂ ε₂ ρ) (hμ₁ : PositiveDensity μ₁) (hμ₂ : PositiveDensity μ₂)
    (hv : (Set.range v₁).OrdConnected) : ∃ α > 0, ∃ β : ℝ, (∀ x, v₂ x = α * v₁ x + β) ∧
      ∀ t ∈ utilityDifferences v₂, differenceCDF μ₂ t = differenceCDF μ₁ (α⁻¹ * t) := by
  have := h₁.iid.isProb
  have hF₁ := claim_3_6_iid_fechnerian h₁ hμ₁
  obtain ⟨α, hα, β, h, hF⟩ := theorem_3_21_unique
    (hF₁.richness (continuous_differenceCDF hμ₁.absolutelyContinuous) hv) hF₁
    (claim_3_6_iid_fechnerian h₂ hμ₂)
  refine ⟨α, hα, β, h, ?_⟩
  rintro _ ⟨x, y, rfl⟩
  have h1 : v₂ x - v₂ y = α * (v₁ x - v₁ y) := by rw [h, h]; ring
  rw [h1, hF _ (sub_mem_utilityDifferences v₁ x y), inv_mul_cancel_left₀ hα.ne']

/-- The numbers `α` and `β` of Proposition 3.10 are unique if `v₁` is not constant. -/
theorem proposition_3_10_scale {v₁ v₂ : X → ℝ} (hne : ∃ x y, v₁ x ≠ v₁ y) {α β α' β' : ℝ}
    (h : ∀ x, v₂ x = α * v₁ x + β) (h' : ∀ x, v₂ x = α' * v₁ x + β') : α = α' ∧ β = β' := by
  obtain ⟨x, y, hxy⟩ := hne
  have h1 : (α - α') * (v₁ x - v₁ y) = 0 := by linarith [h x, h y, h' x, h' y]
  have h2 : α = α' := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hxy))
  refine ⟨h2, ?_⟩
  have := h x
  rw [h' x, h2] at this
  linarith

/-- An affine image of a distribution with a density has a density. -/
theorem map_affine_absolutelyContinuous {μ : Measure ℝ} (hμ : μ ≪ volume) {α : ℝ} (hα : α ≠ 0)
    (c : ℝ) : μ.map (fun t => α * t + c) ≪ volume := by
  refine (hμ.map (by fun_prop : Measurable fun t => α * t + c)).trans ?_
  have h1 : (volume : Measure ℝ).map (fun t => α * t + c) =
      ((volume : Measure ℝ).map (α * ·)).map (· + c) :=
    (Measure.map_map (g := fun t => t + c) (f := fun t => α * t) (by fun_prop)
      (by fun_prop)).symm
  rw [h1, Real.map_volume_mul_left hα, Measure.map_smul, map_add_right_eq_self]
  · exact Measure.smul_absolutelyContinuous
  · fun_prop

/-- **The transformations of Proposition 3.10 are possible, and the mean of the shocks cancels out**
(Strzalecki, p. 32): if `v + ε` represents `ρ`, then so does `(α v + β) + (α ε + c)` for all `α > 0`
and all `β`, `c`. -/
theorem claim_3_2_affine {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ}
    {ρ : SCF X} (h : IIDARURep P μ v ε ρ) {α : ℝ} (hα : 0 < α) (β c : ℝ) :
    IIDARURep P (μ.map fun t => α * t + c) (fun x => α * v x + β) (fun ω x => α * ε ω x + c)
      ρ := by
  have hm := fun x => measurable_pi_iff.1 h.aru.measurable x
  have := h.iid.isProb
  have hlaw : ∀ x, P.map (fun ω => α * ε ω x + c) = μ.map fun t => α * t + c := fun x => by
    rw [← h.iid.law x, Measure.map_map (by fun_prop) (hm x)]
    rfl
  have hind : iIndepFun (fun x ω => α * ε ω x + c) P :=
    h.iid.indep.comp (fun _ t => α * t + c) fun _ => by fun_prop
  refine ⟨⟨⟨h.aru.ru.isProb, measurable_pi_iff.2 fun x => ?_, fun A x hx => ?_⟩, ?_⟩,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, hind, hlaw⟩
  · exact ((hm x).const_mul α).add_const c |>.const_add _
  · rw [h.aru.ru.prob_eq A x hx]
    congr 1
    ext ω
    simp only [argmaxEvent, Set.mem_ofPred_eq]
    refine forall₂_congr fun y _ => ?_
    constructor
    · intro h1
      linarith [mul_le_mul_of_nonneg_left h1 hα.le]
    · intro h1
      exact le_of_mul_le_mul_left (by linarith) hα
  · refine isSmooth_of_independent hind (fun x => ((hm x).const_mul α).add_const c) fun x => ?_
    rw [hlaw x]
    exact map_affine_absolutelyContinuous (h.law_absolutelyContinuous x) hα.ne' c

/-- An instance of Proposition 3.10 on the real line: `v₁(x) = x` with standard normal shocks and
`v₂(x) = 2 x + 1` with normal shocks of variance `4`. -/
theorem proposition_3_10_instance : ∃ (ρ : SCF ℝ) (P : Measure (ℝ → ℝ)) (ε₁ ε₂ : (ℝ → ℝ) → ℝ → ℝ),
    IIDARURep P (gaussianReal 0 1) (fun x => x) ε₁ ρ ∧
    IIDARURep P (gaussianReal 0 4) (fun x => 2 * x + 1) ε₂ ρ ∧
      PositiveDensity (gaussianReal 0 1) ∧ PositiveDensity (gaussianReal 0 4) ∧
        (Set.range fun x : ℝ => x).OrdConnected := by
  obtain ⟨ρ, h, hd, -⟩ := claim_3_6_iid_instance (fun x : ℝ => x)
  have h1 := claim_3_2_affine h two_pos 1 0
  have h2 : (gaussianReal 0 1).map (fun t => 2 * t + 0) = gaussianReal 0 4 := by
    simp only [add_zero]
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    refine NNReal.coe_injective ?_
    norm_num
  rw [h2] at h1
  refine ⟨ρ, _, _, _, h, h1, hd, positiveDensity_gaussian 0 (by norm_num), ?_⟩
  rw [Set.range_id']
  exact Set.ordConnected_univ

/-! ### Appendix A.3.2: weaker results without the interval -/

/-- **Appendix A.3.2 (i)** (Strzalecki, p. 168): if two i.i.d. ARU representations have the same
distribution function of the shock differences, `F₁ = F₂`, with a positive density, then the
utilities differ by a constant. The set `X` need not be finite. -/
theorem claim_A_3_2_same_shocks {P₁ : Measure Ω} {P₂ : Measure Ω'} {μ₁ μ₂ : Measure ℝ}
    {v₁ v₂ : X → ℝ} {ε₁ : Ω → X → ℝ} {ε₂ : Ω' → X → ℝ} {ρ : SCF X}
    (h₁ : IIDARURep P₁ μ₁ v₁ ε₁ ρ) (h₂ : IIDARURep P₂ μ₂ v₂ ε₂ ρ) (hμ : PositiveDensity μ₁)
    (hF : differenceCDF μ₁ = differenceCDF μ₂) : ∃ β : ℝ, ∀ x, v₂ x = v₁ x + β := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (hX.false x).elim⟩
  have := h₁.iid.isProb
  refine ⟨v₂ x₀ - v₁ x₀, fun x => ?_⟩
  have h1 := (equation_3_3 h₁ x x₀).symm.trans (equation_3_3 h₂ x x₀)
  rw [← hF] at h1
  linarith [(claim_A_3_2_strictMono hμ).injective h1]

/-- **Appendix A.3.2 (ii)** (Strzalecki, p. 168): if the utilities are the same, then `F₁` and `F₂`
coincide on the set of utility differences. -/
theorem claim_A_3_2_same_utility {P₁ : Measure Ω} {P₂ : Measure Ω'} {μ₁ μ₂ : Measure ℝ}
    {v : X → ℝ} {ε₁ : Ω → X → ℝ} {ε₂ : Ω' → X → ℝ} {ρ : SCF X} (h₁ : IIDARURep P₁ μ₁ v ε₁ ρ)
    (h₂ : IIDARURep P₂ μ₂ v ε₂ ρ) :
    Set.EqOn (differenceCDF μ₁) (differenceCDF μ₂) (utilityDifferences v) := by
  rintro _ ⟨x, y, rfl⟩
  rw [← equation_3_3 h₁, ← equation_3_3 h₂]

/-- **For finite `X` a Fechnerian representation is not unique up to affine transformations**
(Strzalecki, p. 168: only "weaker results can be obtained in the finite `X` case"): the utilities
`(3, 1, 0)` and `(4, 1, 0)` represent the same `ρ`. -/
theorem claim_A_3_2_finite_not_unique : ∃ ρ : SCF (Fin 3), (∃ F, FechnerRep ![3, 1, 0] F ρ) ∧
    (∃ F, FechnerRep ![4, 1, 0] F ρ) ∧
      ¬ ∃ α β : ℝ, ∀ x, (![4, 1, 0] : Fin 3 → ℝ) x = α * (![3, 1, 0] : Fin 3 → ℝ) x + β := by
  obtain ⟨ρ, h, -⟩ := fechnerRep_instance (![3, 1, 0] : Fin 3 → ℝ)
  refine ⟨ρ, ⟨_, h⟩, differenceRep_iff.1 fun x y z w => ?_, ?_⟩
  · rw [h.differenceRep]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> norm_num
  · rintro ⟨α, β, h1⟩
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 2
    simp at h2 h3 h4
    linarith

end Strzalecki.FechnerTransitivity
