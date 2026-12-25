/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import StrzaleckiMenusExpectations.NormalizedStates

/-!
# The measure on subjective states

The analytic part of Theorems 8.10 and 8.11 of Strzalecki, *Stochastic Choice Theory* (p. 116).

* `exists_state_measure`: a function `V` on menus of lotteries that is linear in mixtures and
  increasing in the support function has the form `V(A) = ∫ max_{p ∈ A} E_p u μ(du) + V({c})`, where
  `μ` is a finite measure on the compact set of normalized Bernoulli utilities and `c` is the
  uniform lottery. Differences of support functions form a linear space that contains the
  constants; `V` is a positive linear functional on it, which has a positive extension to all
  continuous functions (M. Riesz), and that is an integral (Riesz, Markov and Kakutani).
* `state_measure_unique`: `μ` is unique. The differences of support functions are closed under
  maxima and separate points, so that they are dense (Stone and Weierstrass).
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk MeasureTheory

universe u

variable {Z : Type u} [Fintype Z]

/-- The space of normalized utilities is compact. -/
theorem compactSpace_normalStates : CompactSpace (normalStates Z) :=
  isCompact_iff_compactSpace.1 isCompact_normalStates

/-- The support function of a menu as a continuous function on the normalized utilities. -/
noncomputable def supportC (A : LotteryMenu Z) : C(normalStates Z, ℝ) :=
  ⟨fun u => menuMax (EU u.1) A, (continuous_menuMax A).comp continuous_subtype_val⟩

theorem supportC_apply (A : LotteryMenu Z) (u : normalStates Z) :
    supportC A u = menuMax (EU u.1) A := rfl

theorem supportC_mix (a : unitInterval) (A B : LotteryMenu Z) :
    supportC (mixLM a A B) = (a : ℝ) • supportC A + (1 - (a : ℝ)) • supportC B :=
  ContinuousMap.ext fun u => menuMax_mix u.1 a A B

variable [Nonempty Z]

theorem supportC_uniform : supportC (singleLM (uniformLottery Z)) = 0 :=
  ContinuousMap.ext fun u => by
    rw [supportC_apply, menuMax_single, EU_uniform_of_mem u.2, ContinuousMap.zero_apply]

theorem supportC_sure : supportC (sureMenu Z) = 1 :=
  ContinuousMap.ext fun u => by
    rw [supportC_apply, menuMax_sure_of_mem u.2, ContinuousMap.one_apply]

/-- The linear extension of the support function to formal combinations of menus. -/
noncomputable def supportLin (Z : Type u) [Fintype Z] [Nonempty Z] :
    (LotteryMenu Z →₀ ℝ) →ₗ[ℝ] C(normalStates Z, ℝ) := Finsupp.linearCombination ℝ supportC

/-- The linear extension of `A ↦ V(A) - V({c})` to formal combinations of menus. -/
noncomputable def valueLin (V : LotteryMenu Z → ℝ) : (LotteryMenu Z →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun A => V A - V (singleLM (uniformLottery Z))

theorem supportLin_single (A : LotteryMenu Z) (t : ℝ) :
    supportLin Z (Finsupp.single A t) = t • supportC A :=
  Finsupp.linearCombination_single ℝ t A

theorem valueLin_single (V : LotteryMenu Z → ℝ) (A : LotteryMenu Z) (t : ℝ) :
    valueLin V (Finsupp.single A t) = t * (V A - V (singleLM (uniformLottery Z))) :=
  Finsupp.linearCombination_single ℝ t A

/-- Every formal combination of menus is, for the support function and for `V`, a multiple of a
difference of two menus. -/
theorem exists_difference {V : LotteryMenu Z → ℝ}
    (hV : ∀ (a : unitInterval) (A B : LotteryMenu Z), V (mixLM a A B) = a * V A + (1 - a) * V B)
    (x : LotteryMenu Z →₀ ℝ) : ∃ (N : ℝ) (A B : LotteryMenu Z), 0 < N ∧
      supportLin Z x = N • (supportC A - supportC B) ∧ valueLin V x = N * (V A - V B) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    refine ⟨1, sureMenu Z, sureMenu Z, one_pos, ?_, ?_⟩
    · rw [map_zero, sub_self, smul_zero]
    · rw [map_zero, sub_self, mul_zero]
  | add x y hx hy =>
    obtain ⟨N, A, B, hN, h1, h2⟩ := hx
    obtain ⟨M, C, D, hM, h3, h4⟩ := hy
    have hS : 0 < N + M := add_pos hN hM
    let a : unitInterval := ⟨N / (N + M), (div_pos hN hS).le,
      (div_le_one hS).2 (le_add_of_nonneg_right hM.le)⟩
    have ha : (N + M) * (a : ℝ) = N := mul_div_cancel₀ _ hS.ne'
    have hb : (N + M) * (1 - (a : ℝ)) = M := by rw [mul_sub, ha]; ring
    refine ⟨N + M, mixLM a A C, mixLM a B D, hS, ?_, ?_⟩
    · rw [map_add, h1, h3, supportC_mix, supportC_mix]
      ext u
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        smul_eq_mul]
      linear_combination (-(supportC A u - supportC B u)) * ha -
        (supportC C u - supportC D u) * hb
    · rw [map_add, h2, h4, hV, hV]
      linear_combination (-(V A - V B)) * ha - (V C - V D) * hb
  | single A t =>
    rw [supportLin_single, valueLin_single]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine ⟨-t, singleLM (uniformLottery Z), A, neg_pos.2 ht, ?_, by ring⟩
      rw [supportC_uniform, zero_sub, smul_neg, neg_smul, neg_neg]
    · refine ⟨1, A, A, one_pos, ?_, ?_⟩
      · rw [zero_smul, sub_self, smul_zero]
      · rw [zero_mul, sub_self, mul_zero]
    · refine ⟨t, A, singleLM (uniformLottery Z), ht, ?_, rfl⟩
      rw [supportC_uniform, sub_zero]

/-- **The integral representation of a linear value of menus.** If `V` is linear in mixtures of
menus and increasing in the support function, then there is a finite measure `μ` on the normalized
Bernoulli utilities with `V(A) = ∫ max_{p ∈ A} E_p u μ(du) + V({c})`. -/
theorem exists_state_measure {V : LotteryMenu Z → ℝ}
    (hV : ∀ (a : unitInterval) (A B : LotteryMenu Z), V (mixLM a A B) = a * V A + (1 - a) * V B)
    (hmono : ∀ A B : LotteryMenu Z, (∀ u : Z → ℝ, menuMax (EU u) B ≤ menuMax (EU u) A) →
      V B ≤ V A) :
    ∃ μ : Measure (normalStates Z), IsFiniteMeasure μ ∧
      ∀ A, V A = ∫ u, menuMax (EU u.1) A ∂μ + V (singleLM (uniformLottery Z)) := by
  have := compactSpace_normalStates (Z := Z)
  -- positivity on formal combinations
  have hpos : ∀ x, 0 ≤ supportLin Z x → 0 ≤ valueLin V x := by
    intro x hx
    obtain ⟨N, A, B, hN, h1, h2⟩ := exists_difference hV x
    rw [h2]
    refine mul_nonneg hN.le (sub_nonneg.2 (hmono A B (menuMax_le_of_normal fun u hu => ?_)))
    have h3 : 0 ≤ supportLin Z x ⟨u, hu⟩ := hx ⟨u, hu⟩
    rw [h1, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul] at h3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 hN)
  -- the functional on differences of support functions
  obtain ⟨s, hs⟩ := (supportLin Z).rangeRestrict.exists_rightInverse_of_surjective
    (supportLin Z).range_rangeRestrict
  have hs' : ∀ f : (supportLin Z).range, supportLin Z (s f) = f := fun f =>
    congrArg Subtype.val (LinearMap.congr_fun hs f)
  let g : C(normalStates Z, ℝ) →ₗ.[ℝ] ℝ := ⟨(supportLin Z).range, (valueLin V).comp s⟩
  have hg : ∀ x (hx : supportLin Z x ∈ (supportLin Z).range),
      valueLin V (s ⟨supportLin Z x, hx⟩) = valueLin V x := by
    intro x hx
    have h1 : supportLin Z (s ⟨supportLin Z x, hx⟩ - x) = 0 := by
      rw [map_sub, hs', sub_self]
    have h2 := hpos _ h1.ge
    have h3 := hpos (-(s ⟨supportLin Z x, hx⟩ - x)) (by rw [map_neg, h1, neg_zero])
    rw [map_sub] at h2
    rw [map_neg, map_sub] at h3
    linarith
  let P : PointedCone ℝ C(normalStates Z, ℝ) :=
    { carrier := {f | ∀ u, 0 ≤ f u}
      add_mem' := fun hf hh u => add_nonneg (hf u) (hh u)
      zero_mem' := fun _ => le_rfl
      smul_mem' := fun c _ hf u => mul_nonneg c.2 (hf u) }
  obtain ⟨L, hL1, hL2⟩ := riesz_extension P g
    (fun f hf => hpos _ (by rw [hs' f]; exact hf)) (fun f => by
      refine ⟨⟨‖f‖ • 1, ?_⟩, fun u => ?_⟩
      · exact Submodule.smul_mem _ _
          ⟨Finsupp.single (sureMenu Z) 1, by rw [supportLin_single, one_smul, supportC_sure]⟩
      · change (0 : ℝ) ≤ ‖f‖ * 1 + f u
        have h1 := (abs_le.1 (f.norm_coe_le_norm u)).1
        linarith)
  -- the measure
  let Λ : CompactlySupportedContinuousMap (normalStates Z) ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f h => L.map_add f.toContinuousMap h.toContinuousMap
      map_smul' := fun c f => L.map_smul c f.toContinuousMap } fun f hf => hL2 _ hf
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun A => ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λ
    (CompactlySupportedContinuousMap.continuousMapEquiv (supportC A))
  have h2 : L (supportC A) = V A - V (singleLM (uniformLottery Z)) := by
    have e : supportLin Z (Finsupp.single A 1) = supportC A := by
      rw [supportLin_single, one_smul]
    have h3 := hL1 ⟨supportLin Z (Finsupp.single A 1), ⟨_, rfl⟩⟩
    have h4 := hg (Finsupp.single A 1) ⟨_, rfl⟩
    rw [valueLin_single, one_mul] at h4
    rw [← e]
    exact h3.trans h4
  have h3 : ∫ u, menuMax (EU u.1) A ∂(RealRMK.rieszMeasure Λ) = L (supportC A) := h1
  rw [h3, h2, sub_add_cancel]

/-! ### Uniqueness -/

theorem supportLin_range_iff (f : C(normalStates Z, ℝ)) : f ∈ (supportLin Z).range ↔
    ∃ (N : ℝ) (A B : LotteryMenu Z), 0 < N ∧ f = N • (supportC A - supportC B) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨N, A, B, hN, h, -⟩ := exists_difference (V := fun _ => 0) (by simp) x
    exact ⟨N, A, B, hN, h⟩
  · rintro ⟨N, A, B, -, rfl⟩
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact ⟨Finsupp.single A 1, by rw [supportLin_single, one_smul]⟩
    · exact ⟨Finsupp.single B 1, by rw [supportLin_single, one_smul]⟩

/-- Enlarging the common factor of a difference of support functions. -/
theorem exists_rescale {N S : ℝ} (hN : 0 < N) (hS : N ≤ S) (A : LotteryMenu Z) :
    ∃ A' : LotteryMenu Z, ∀ u, S * supportC A' u = N * supportC A u := by
  have hS0 : 0 < S := hN.trans_le hS
  refine ⟨mixLM ⟨N / S, (div_pos hN hS0).le, (div_le_one hS0).2 hS⟩ A
    (singleLM (uniformLottery Z)), fun u => ?_⟩
  rw [supportC_mix, supportC_uniform, smul_zero, add_zero, ContinuousMap.smul_apply, smul_eq_mul]
  change S * (N / S * _) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hS0.ne']

/-- Differences of support functions are closed under maxima. -/
theorem sup_mem_range {f g : C(normalStates Z, ℝ)} (hf : f ∈ (supportLin Z).range)
    (hg : g ∈ (supportLin Z).range) : f ⊔ g ∈ (supportLin Z).range := by
  rw [supportLin_range_iff] at hf hg ⊢
  obtain ⟨N, A, B, hN, rfl⟩ := hf
  obtain ⟨M, C, D, hM, rfl⟩ := hg
  have hS : 0 < N + M := add_pos hN hM
  have h1 : N ≤ N + M := le_add_of_nonneg_right hM.le
  have h2 : M ≤ N + M := le_add_of_nonneg_left hN.le
  obtain ⟨A', hA⟩ := exists_rescale hN h1 A
  obtain ⟨B', hB⟩ := exists_rescale hN h1 B
  obtain ⟨C', hC⟩ := exists_rescale hM h2 C
  obtain ⟨D', hD⟩ := exists_rescale hM h2 D
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨2 * (N + M), unionLM (mixLM t A' D') (mixLM t C' B'), mixLM t B' D', by positivity, ?_⟩
  ext u
  have e1 : supportC (unionLM (mixLM t A' D') (mixLM t C' B')) u =
      max (1 / 2 * supportC A' u + (1 - 1 / 2) * supportC D' u)
        (1 / 2 * supportC C' u + (1 - 1 / 2) * supportC B' u) := by
    rw [supportC_apply, menuMax_union, menuMax_mix, menuMax_mix]
    rfl
  have e2 : supportC (mixLM t B' D') u =
      1 / 2 * supportC B' u + (1 - 1 / 2) * supportC D' u := by
    rw [supportC_mix]
    rfl
  simp only [ContinuousMap.sup_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    smul_eq_mul]
  rw [e1, e2, mul_sub, mul_sub, mul_sub, ← hA, ← hB, ← hC, ← hD, eq_sub_iff_add_eq,
    max_add, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * (N + M))]
  congr 1 <;> ring

/-- **Differences of support functions are dense** in the continuous functions on the normalized
utilities. -/
theorem dense_supportLin_range : closure ((supportLin Z).range : Set C(normalStates Z, ℝ)) = ⊤ := by
  have := compactSpace_normalStates (Z := Z)
  have hc : ∀ z : Z, supportC (singleLM (pointMass z)) ∈ (supportLin Z).range := fun z =>
    ⟨Finsupp.single _ 1, by rw [supportLin_single, one_smul]⟩
  have h1 : (1 : C(normalStates Z, ℝ)) ∈ (supportLin Z).range :=
    ⟨Finsupp.single (sureMenu Z) 1, by rw [supportLin_single, one_smul, supportC_sure]⟩
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, Submodule.zero_mem _⟩ (fun f hf g hg => ?_)
    (fun f hf g hg => sup_mem_range hf hg) fun φ u v => ?_
  · have h2 := Submodule.neg_mem _ (sup_mem_range (Submodule.neg_mem _ hf) (Submodule.neg_mem _ hg))
    have e : -(-f ⊔ -g) = f ⊓ g := by
      ext u
      simp only [ContinuousMap.neg_apply, ContinuousMap.sup_apply, ContinuousMap.inf_apply]
      rw [max_neg_neg, neg_neg]
    rwa [e] at h2
  · by_cases huv : u = v
    · subst huv
      refine ⟨φ u • 1, Submodule.smul_mem _ _ h1, ?_, ?_⟩ <;> simp
    · obtain ⟨z, hz⟩ := Function.ne_iff.1 fun e => huv (Subtype.ext e)
      have hz' : v.1 z - u.1 z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
      have hv : ∀ w : normalStates Z, supportC (singleLM (pointMass z)) w = w.1 z := fun w => by
        rw [supportC_apply, menuMax_single, EU_pointMass]
      refine ⟨φ u • 1 + ((φ v - φ u) / (v.1 z - u.1 z)) •
        (supportC (singleLM (pointMass z)) - u.1 z • 1), Submodule.add_mem _
          (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _
            (Submodule.sub_mem _ (hc z) (Submodule.smul_mem _ _ h1))), ?_, ?_⟩
      · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, hv, smul_eq_mul, mul_one, sub_self, mul_zero, add_zero]
      · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, hv, smul_eq_mul, mul_one]
        rw [div_mul_cancel₀ _ hz', add_sub_cancel]

omit [Nonempty Z] in
theorem integrable_supportC (μ : Measure (normalStates Z)) [IsFiniteMeasure μ]
    (A : LotteryMenu Z) : Integrable (fun u : normalStates Z => menuMax (EU u.1) A) μ := by
  have := compactSpace_normalStates (Z := Z)
  exact (BoundedContinuousFunction.mkOfCompact (supportC A)).integrable μ

/-- **Uniqueness of the measure on normalized states**: a finite measure on the normalized Bernoulli
utilities is determined by the values `∫ max_{p ∈ A} E_p u μ(du)` of the menus. -/
theorem state_measure_unique {μ ν : Measure (normalStates Z)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ A : LotteryMenu Z, ∫ u, menuMax (EU u.1) A ∂μ =
      ∫ u, menuMax (EU u.1) A ∂ν) : μ = ν := by
  have := compactSpace_normalStates (Z := Z)
  have hint : ∀ (m : Measure (normalStates Z)) [IsFiniteMeasure m] (f : C(normalStates Z, ℝ)),
      Integrable f m := fun m _ f => (BoundedContinuousFunction.mkOfCompact f).integrable m
  have hcont : ∀ (m : Measure (normalStates Z)) [IsFiniteMeasure m],
      Continuous fun f : C(normalStates Z, ℝ) => ∫ u, f u ∂m := by
    intro m _
    have h1 := (continuous_integral (μ := m) (G := ℝ)).comp
      (ContinuousMap.toLp (E := ℝ) 1 m ℝ).continuous
    refine h1.congr fun f => integral_congr_ae ?_
    exact ContinuousMap.coeFn_toLp m f
  have hcl : IsClosed {f : C(normalStates Z, ℝ) | ∫ u, f u ∂μ = ∫ u, f u ∂ν} :=
    isClosed_eq (hcont μ) (hcont ν)
  have hsub : ((supportLin Z).range : Set C(normalStates Z, ℝ)) ⊆
      {f : C(normalStates Z, ℝ) | ∫ u, f u ∂μ = ∫ u, f u ∂ν} := by
    intro f hf
    obtain ⟨N, A, B, -, rfl⟩ := (supportLin_range_iff f).1 hf
    have key : ∀ (m : Measure (normalStates Z)) [IsFiniteMeasure m],
        ∫ u, (N • (supportC A - supportC B)) u ∂m =
          N * (∫ u, menuMax (EU u.1) A ∂m - ∫ u, menuMax (EU u.1) B ∂m) := by
      intro m _
      rw [← integral_sub (integrable_supportC m A) (integrable_supportC m B),
        ← integral_const_mul]
      rfl
    change ∫ u, _ ∂μ = ∫ u, _ ∂ν
    rw [key μ, key ν, h A, h B]
  have hall : ∀ f : C(normalStates Z, ℝ), ∫ u, f u ∂μ = ∫ u, f u ∂ν := by
    intro f
    have h1 := closure_minimal hsub hcl
    rw [dense_supportLin_range] at h1
    exact h1 trivial
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hall f.toContinuousMap

end Strzalecki.MenusExpectations
