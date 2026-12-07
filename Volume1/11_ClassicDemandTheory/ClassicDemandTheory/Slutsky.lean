/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.LocalDemand

/-!
# The Slutsky matrix under local demand uniqueness

Kreps I, Proposition 11.12, pp. 280–281. The negative-semidefiniteness proof is adapted
from MWGClassicalDemand/RelationsBasic.lean, proposition_3_G_2_ii, commit 1d3b13b,
with its globally defined optimizing selection relaxed to local optimality.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Filter Topology

variable {L : ℕ}

/-- Local Hicksian optimality implies a negative semidefinite derivative matrix. -/
theorem hicksian_derivative_negSemidef (u : (Fin L → ℝ) → ℝ) {ub : ℝ}
    {p : Fin L → ℝ} {hf : (Fin L → ℝ) → (Fin L → ℝ)}
    (hhf : ∀ᶠ q in 𝓝 p, hf q ∈ hicksianDemand u q ub)
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt hf D p) : NegSemidef (jacobian D) := by
  intro z
  rw [jacobian_mulVec]
  set γ : ℝ → Fin L → ℝ := fun t => p + t • z with hγ
  have hγd : HasDerivAt γ z 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    simp only [id, one_smul] at h
    exact h
  have hγ0 : γ 0 = p := by simp [γ]
  have hcomp : HasDerivAt (fun t => hf (γ t)) (D z) 0 := by
    rw [← hγ0] at hD
    exact hD.comp_hasDerivAt 0 hγd
  have hg : HasDerivAt (fun t => ∑ l, z l * hf (γ t) l) (∑ l, z l * D z l) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_pi.mp hcomp l).const_mul (z l)
  apply hasDerivAt_nonpos_of_right_le hg
  have hcont : Tendsto γ (𝓝[>] 0) (𝓝 p) := by
    rw [← hγ0]
    exact hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually hhf, self_mem_nhdsWithin]
    with t ht htpos
  have hlaw := proposition_3_E_4 u hhf.self_of_nhds ht
  have hsub : γ t - p = t • z := by simp [γ]
  rw [hsub, smul_dotProduct, smul_eq_mul, dotProduct_sub] at hlaw
  rw [hγ0]
  have : z ⬝ᵥ hf (γ t) - z ⬝ᵥ hf p ≤ 0 := by
    by_contra h
    rw [not_le] at h
    have := mul_pos (show (0 : ℝ) < t from htpos) h
    linarith
  simp only [dotProduct] at this
  linarith


/-- A locally unique Hicksian function is locally the expenditure gradient. Its derivative
is symmetric, without global convexity or global uniqueness of preferences. -/
theorem hicksian_derivative_symmetric {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L)) {v : ℝ} {p : Fin L → ℝ}
    (hp : StrictlyPositive p) {h : (Fin L → ℝ) → (Fin L → ℝ)}
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q v = {h q})
    {D : (Fin L → ℝ) →L[ℝ] (Fin L → ℝ)} (hD : HasFDerivAt h D p) :
    ∀ i j, jacobian D i j = jacobian D j i := by
  have he : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun q => expenditure u q v)
      (dualityDotLin (h q)) q := by
    filter_upwards [hh, relations_eventually_strictlyPositive hp] with q hhq hq
    rw [dualityDotLin_apply]
    exact expenditure_derivative_of_singleton hu hq hhq
  have hd : HasFDerivAt (fun q => dualityDotLin (h q)) (dualityDotLin.comp D) p :=
    dualityDotLin.hasFDerivAt.comp p hD
  intro i j
  have hs := second_derivative_symmetric_of_eventually he hd (Pi.single j 1) (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, dualityDotLin_apply, dualityDotCLM_apply,
    dotProduct_single, mul_one] at hs
  simpa [jacobian] using hs

/-- **Proposition 11.12:** the Slutsky matrix is negative semidefinite and symmetric.
Only local uniqueness of the demand correspondences is required. Differentiability
of Marshallian demand at the point suffices for the stated matrix conclusions. -/
theorem proposition_11_12 {u : (Fin L → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant L))
    (hl : LocallyNonsatiated (nonnegOrthant L) (utilityPref u))
    {p : Fin L → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction L} {h : (Fin L → ℝ) → (Fin L → ℝ)}
    (hd : ∀ᶠ z : (Fin L → ℝ) × ℝ in 𝓝 (p, y), walrasianDemand u z.1 z.2 = {d z.1 z.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    {D : ((Fin L → ℝ) × ℝ) →L[ℝ] (Fin L → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, y)) :
    NegSemidef (slutskyMatrix D (d p y)) ∧
      ∀ i j, slutskyMatrix D (d p y) i j = slutskyMatrix D (d p y) j i := by
  have hs := slutsky_equation_local hu hl hpy hd hh hD
  have hm : ∀ᶠ q in 𝓝 p, h q ∈ hicksianDemand u q (indirectUtility u p y) := by
    filter_upwards [hh] with q hq
    rw [hq]
    rfl
  rw [← jacobian_slutsky_comp D (d p y)]
  exact ⟨hicksian_derivative_negSemidef u hm hs, hicksian_derivative_symmetric hu hpy.1 hh hs⟩

/-- **Section 11.6:** the sign defining compensated substitution is symmetric. -/
theorem compensated_substitutes_symmetric {M : Matrix (Fin L) (Fin L) ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : Fin L) : 0 < M i j ↔ 0 < M j i := by
  rw [hM i j]

/-- **Section 11.6:** the sign defining compensated complementarity is symmetric. -/
theorem compensated_complements_symmetric {M : Matrix (Fin L) (Fin L) ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : Fin L) : M i j < 0 ↔ M j i < 0 := by
  rw [hM i j]

end Kreps.ClassicDemandTheory
