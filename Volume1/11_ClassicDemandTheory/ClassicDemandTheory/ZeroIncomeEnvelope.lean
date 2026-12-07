/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.SmoothExpenditure
import ClassicDemandTheory.IndirectProperties

/-!
# The zero-income envelope on the economic parameter domain

Kreps I, Problem 11.2, p. 287 and the zero-income observation on p. 264.
Utility is continuous on the orthant and has a within-domain derivative at the
origin. The optimized value has a joint derivative within positive prices and
nonnegative income. Local nonsatiation and uniqueness are unnecessary here.

The income coefficient is the value of the linearized utility at income one;
`origin_slope_isLUB` identifies it with the maximum of zero and the marginal
utility/price ratios. All price components are zero. Every affordable bundle
is bounded by a constant times income near the base prices. This transfers the
utility remainder to optimizing selections without assuming they are differentiable;
the actual and linearized optima then bound the value remainder on both sides.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology Asymptotics

/-- Any selection of nearby affordable bundles is bounded in norm by the price-income
displacement. -/
theorem budget_selection_isBigO {k : ℕ} {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {x : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hx : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), x q ∈ budgetSet q.1 q.2) :
    x =O[𝓝[NonnegativeIncomeDomain k] (p, 0)]
      (fun q : (Fin k → ℝ) × ℝ => q - (p, 0)) := by
  let C : ℝ := 1 + ∑ i, 2 / p i
  have hC : 0 ≤ C := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => (div_pos (by norm_num) (hp i)).le)
  have hci (i : Fin k) : 2 / p i ≤ C := by
    have h := Finset.single_le_sum (f := fun i : Fin k => 2 / p i)
      (fun i _ => (div_pos (by norm_num) (hp i)).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  have hnear : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, 0), ∀ i, p i / 2 < q.1 i := by
    rw [eventually_all]
    intro i
    exact (((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (eventually_gt_nhds (half_lt_self (hp i))))
  apply IsBigO.of_bound C
  filter_upwards [hx, self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with q hq hdom hqp
  have hy : 0 ≤ q.2 := hdom.2
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
  intro i
  have hterm : q.1 i * x q i ≤ q.2 :=
    (Finset.single_le_sum (f := fun j => q.1 j * x q j)
      (fun j _ => mul_nonneg (hdom.1 j).le (hq.1 j)) (Finset.mem_univ i)).trans hq.2
  have hxi : x q i ≤ (2 / p i) * q.2 := by
    have hmul := mul_le_mul_of_nonneg_right (hqp i).le (hq.1 i)
    have hdiv : x q i ≤ (2 * q.2) / p i := (le_div_iff₀ (hp i)).mpr (by nlinarith)
    exact hdiv.trans_eq (by ring)
  have hn : q.2 ≤ ‖q - (p, 0)‖ := by
    have h := norm_snd_le (q - (p, (0 : ℝ)))
    simpa [Real.norm_eq_abs, abs_of_nonneg hy] using h
  rw [Real.norm_eq_abs, abs_of_nonneg (hq.1 i)]
  exact hxi.trans ((mul_le_mul_of_nonneg_right (hci i) hy).trans
    (mul_le_mul_of_nonneg_left hn hC))

/-- The optimized value of a continuous linear utility scales linearly with nonnegative income. -/
theorem linear_indirect_scale {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility D p y = y * indirectUtility D p 1 := by
  rcases hy.eq_or_lt with he | hy
  · subst y
    simp [exp_indirectUtility_zero_wealth D hp]
  · obtain ⟨x, hx⟩ := proposition_3_D_1 D.continuous.continuousOn hp (by norm_num : (0 : ℝ) ≤ 1)
    have hscaled : y • x ∈ walrasianDemand D p y := by
      refine ⟨⟨fun i => mul_nonneg hy.le (hx.1.1 i), ?_⟩, ?_⟩
      · rw [dotProduct_smul, smul_eq_mul]
        nlinarith [hx.1.2]
      · intro z hz
        have hzb : y⁻¹ • z ∈ budgetSet p 1 := by
          refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hy.le) (hz.1 i), ?_⟩
          rw [dotProduct_smul, smul_eq_mul]
          exact (inv_mul_le_iff₀ hy).mpr (by simpa using hz.2)
        have he := hx.2 (y⁻¹ • z) hzb
        simp only [map_smul, smul_eq_mul] at he ⊢
        exact (inv_mul_le_iff₀ hy).mp he
    rw [indirectUtility_eq_of_mem hscaled, indirectUtility_eq_of_mem hx,
      map_smul, smul_eq_mul]

/-- The linear utility value has only an income derivative at zero wealth. -/
theorem linear_indirect_origin_derivative {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    HasFDerivWithinAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility D q.1 q.2)
      ((indirectUtility D p 1) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (NonnegativeIncomeDomain k) (p, 0) := by
  have hc : ContinuousAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility D q.1 1) (p, 0) :=
    by
      have hφ : ContinuousAt (fun q : Fin k → ℝ => indirectUtility D q 1) p :=
        exp_continuousAt_indirectUtility_prices D.continuous.continuousOn hp (by norm_num)
      change ContinuousAt ((fun q : Fin k → ℝ => indirectUtility D q 1) ∘ Prod.fst) (p, 0)
      exact hφ.comp continuousAt_fst
  have h := hasFDerivAt_mul_continuous_zero
    (hasFDerivAt_snd (p := (p, (0 : ℝ)))) rfl hc
  apply h.hasFDerivWithinAt.congr ?_ ?_
  · intro q hq
    exact linear_indirect_scale D hq.1 hq.2
  · exact linear_indirect_scale D hp le_rfl

/-- The utility linearization remains little-o along every budget-feasible moving selection. -/
theorem origin_moving_remainder {k : ℕ} {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {u : (Fin k → ℝ) → ℝ} {D : (Fin k → ℝ) →L[ℝ] ℝ}
    (hu : HasFDerivWithinAt u D (nonnegOrthant k) 0)
    {x : ((Fin k → ℝ) × ℝ) → Fin k → ℝ}
    (hx : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), x q ∈ budgetSet q.1 q.2) :
    (fun q => u (x q) - u 0 - D (x q)) =o[𝓝[NonnegativeIncomeDomain k] (p, 0)]
      (fun q : (Fin k → ℝ) × ℝ => q - (p, 0)) := by
  have hb := budget_selection_isBigO hp hx
  have ht0 : Tendsto (fun q : (Fin k → ℝ) × ℝ => q - (p, 0))
      (𝓝[NonnegativeIncomeDomain k] (p, 0)) (𝓝 0) := by
    have h : Continuous (fun q : (Fin k → ℝ) × ℝ => q - (p, 0)) :=
      continuous_id.sub continuous_const
    simpa only [sub_self] using (h.tendsto (p, 0)).mono_left nhdsWithin_le_nhds
  have ht : Tendsto x (𝓝[NonnegativeIncomeDomain k] (p, 0)) (𝓝[nonnegOrthant k] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb.trans_tendsto ht0, hx.mono fun _ h => h.1⟩
  have h := hu.isLittleO.comp_tendsto ht
  simp only [Function.comp_def, sub_zero] at h
  exact h.trans_isBigO hb

/-- Choose an actual consumer optimum when one exists, with zero as a harmless default
elsewhere. -/
noncomputable def selectedDemand {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (q : (Fin k → ℝ) × ℝ) : Fin k → ℝ := by
  classical
  exact if h : ∃ x, x ∈ walrasianDemand u q.1 q.2 then h.choose else 0

/-- Continuity and the economic price-income domain guarantee the selected bundle is an actual
optimum. -/
theorem selectedDemand_mem {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {q : (Fin k → ℝ) × ℝ}
    (hq : q ∈ NonnegativeIncomeDomain k) : selectedDemand u q ∈ walrasianDemand u q.1 q.2 := by
  have h : ∃ x, x ∈ walrasianDemand u q.1 q.2 := proposition_3_D_1 hu hq.1 hq.2
  simpa only [selectedDemand, dite_eq_left h] using h.choose_spec

/-- Continuity and a primitive utility derivative at the origin imply a joint within-domain
value derivative. -/
theorem indirect_zeroIncome_derivative {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {D : (Fin k → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt u D (nonnegOrthant k) 0)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    HasFDerivWithinAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      ((indirectUtility D p 1) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (NonnegativeIncomeDomain k) (p, 0) := by
  let x := selectedDemand u
  let z := selectedDemand D
  have hx : ∀ q ∈ NonnegativeIncomeDomain k, x q ∈ walrasianDemand u q.1 q.2 :=
    fun _ hq => selectedDemand_mem hu hq
  have hz : ∀ q ∈ NonnegativeIncomeDomain k, z q ∈ walrasianDemand D q.1 q.2 :=
    fun _ hq => selectedDemand_mem D.continuous.continuousOn hq
  have hxB : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), x q ∈ budgetSet q.1 q.2 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hx q hq).1
  have hzB : ∀ᶠ q in 𝓝[NonnegativeIncomeDomain k] (p, 0), z q ∈ budgetSet q.1 q.2 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hz q hq).1
  have hrx := origin_moving_remainder hp hD hxB
  have hrz := origin_moving_remainder hp hD hzB
  have hl := linear_indirect_origin_derivative D hp
  have hu0 := exp_indirectUtility_zero_wealth u hp
  have hD0 : indirectUtility D p 0 = 0 := by
    rw [exp_indirectUtility_zero_wealth D hp, map_zero]
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hrx.bound hhalf, hrz.bound hhalf, hl.isLittleO.bound hhalf,
    self_mem_nhdsWithin] with q hxr hzr hlr hq
  have hxq := hx q hq
  have hzq := hz q hq
  have hxu : indirectUtility u q.1 q.2 = u (x q) := indirectUtility_eq_of_mem hxq
  have hzd : indirectUtility D q.1 q.2 = D (z q) := indirectUtility_eq_of_mem hzq
  have hule : u (z q) ≤ u (x q) := hxq.2 _ hzq.1
  have hDle : D (x q) ≤ D (z q) := hzq.2 _ hxq.1
  rw [Real.norm_eq_abs, abs_le] at hxr hzr hlr ⊢
  rw [hD0, hzd] at hlr
  rw [hu0, hxu]
  constructor <;> linarith

/-- Problem 11.2: C¹ utility gives the zero-income derivative, even without unique demand or
local insatiability. -/
theorem problem_11_2_zeroIncome {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u (nonnegOrthant k))
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    let D := fderivWithin ℝ u (nonnegOrthant k) 0
    HasFDerivWithinAt (fun q : (Fin k → ℝ) × ℝ => indirectUtility u q.1 q.2)
      ((indirectUtility D p 1) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ)
      (NonnegativeIncomeDomain k) (p, 0) := by
  apply indirect_zeroIncome_derivative hu.continuousOn ?_ hp
  exact (hu.differentiableOn (by norm_num) 0 (fun _ => le_rfl)).hasFDerivWithinAt

/-- The income derivative is the greatest marginal utility per price, including the zero-
spending option. -/
theorem origin_slope_isLUB {k : ℕ} (D : (Fin k → ℝ) →L[ℝ] ℝ)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    IsLUB (insert 0 (Set.range fun i : Fin k => D (Pi.single i 1) / p i))
      (indirectUtility D p 1) := by
  have hzero : 0 ≤ indirectUtility D p 1 := by
    have h := le_indirectUtility D.continuous.continuousOn hp
      (zero_mem_budgetSet p (by norm_num : (0 : ℝ) ≤ 1))
    simpa only [map_zero] using h
  have hi (i : Fin k) : D (Pi.single i 1) / p i ≤ indirectUtility D p 1 := by
    have hfeas : (p i)⁻¹ • (Pi.single i 1 : Fin k → ℝ) ∈ budgetSet p 1 := by
      refine ⟨fun j => mul_nonneg (inv_nonneg.mpr (hp i).le) ?_, ?_⟩
      · by_cases h : j = i <;> simp [h]
      · simp [dotProduct_smul, dotProduct_single, (hp i).ne']
    have h := le_indirectUtility D.continuous.continuousOn hp hfeas
    simpa only [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases ht with rfl | ⟨i, rfl⟩
    · exact hzero
    · exact hi i
  · intro t ht
    have ht0 : 0 ≤ t := ht (Set.mem_insert _ _)
    have hti (i : Fin k) : D (Pi.single i 1) ≤ t * p i :=
      (div_le_iff₀ (hp i)).mp (ht (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    obtain ⟨x, hx⟩ := proposition_3_D_1 D.continuous.continuousOn hp
      (by norm_num : (0 : ℝ) ≤ 1)
    rw [indirectUtility_eq_of_mem hx, fderiv_apply_eq_gradient_dot]
    have hb : gradientVec D ⬝ᵥ x ≤ t * (p ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have h := mul_le_mul_of_nonneg_right (hti i) (hx.1.1 i)
        simpa only [gradientVec_apply, mul_assoc] using h
    exact hb.trans (by nlinarith [hx.1.2])

end Kreps.ClassicDemandTheory
