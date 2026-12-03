/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.BlockingExercises
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Prerequisites for the differential Debreu–Scarf proof

Three selected proofs from MWG Chapter 18 `DebreuScarfSpecial.lean`, commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. Used for Kreps I, pp. 378–379.
-/

namespace Kreps.EfficiencyAndCore
open Kreps.EfficiencyAndCore.ConsumerChoice
open Filter Topology
variable {L : ℕ}

/-- **Section 18.B** (MWG, p. 658), the displayed identity. Let `x` be a feasible type allocation,
`∑ₕ xₕ = y + ∑ₕ ωₕ`, and consider the coalition with `N - 1` members of type `h₁` and `N` of every
other type, `cₕ` members of type `h`, `D = ∑ₕ cₕ = (N - 1) + N(H - 1)`; every member of type `h`
gets `x'ₕ = xₕ + (x_{h₁} - ω_{h₁}) / D`. Then `∑ₕ cₕ x'ₕ = N y + ∑ₕ cₕ ωₕ` (the book has
`y = 0`). -/
theorem special_coalition_identity {H : Type*} [Fintype H] [DecidableEq H] (h₁ : H) (N : ℕ)
    {x ω : H → Fin L → ℝ} {y : Fin L → ℝ} (hsum : ∑ h, x h = y + ∑ h, ω h)
    (hD : (N : ℝ) * Fintype.card H - 1 ≠ 0) :
    ∑ h, ((N : ℝ) - if h = h₁ then 1 else 0) •
        (x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ • (x h₁ - ω h₁)) =
      (N : ℝ) • y + ∑ h, ((N : ℝ) - if h = h₁ then 1 else 0) • ω h := by
  have hc : ∑ h : H, ((N : ℝ) - if h = h₁ then 1 else 0) = (N : ℝ) * Fintype.card H - 1 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsplit : ∀ f : H → Fin L → ℝ,
      ∑ h, ((N : ℝ) - if h = h₁ then 1 else 0) • f h = (N : ℝ) • ∑ h, f h - f h₁ := by
    intro f
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, hc, smul_smul, mul_inv_cancel₀ hD, one_smul, hsplit x, hsplit ω, hsum,
    smul_add]
  abel

/-- **Section 18.B** (MWG, p. 658). If every `xₕ ≫ 0`, the consumptions
`x'ₕ = xₕ + (x_{h₁} - ω_{h₁}) / ((N - 1) + N(H - 1))` are nonnegative for all `N` large enough. -/
theorem special_nonneg_eventually {H : Type*} [Fintype H] (h₁ : H) {x ω : H → Fin L → ℝ}
    (hx : ∀ h l, 0 < x h l) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ h,
      x h + ((N : ℝ) * Fintype.card H - 1)⁻¹ • (x h₁ - ω h₁) ∈ nonnegOrthant L := by
  classical
  set v := x h₁ - ω h₁ with hv
  have hex : ∀ q : H × Fin L, ∃ M : ℕ, |v q.2| / x q.1 q.2 + 1 < M := fun q => exists_nat_gt _
  choose M hM using hex
  refine ⟨Finset.univ.sup M + 1, fun N hN h l => ?_⟩
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨h₁⟩
  have hMN : (M (h, l) : ℝ) + 1 ≤ N := by
    have : M (h, l) ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ (h, l))
    exact_mod_cast (show M (h, l) + 1 ≤ N by omega)
  have hD : (N : ℝ) - 1 ≤ (N : ℝ) * Fintype.card H - 1 := by
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hlt := hM (h, l)
  have hxl := hx h l
  have hDpos : |v l| / x h l + 1 < (N : ℝ) * Fintype.card H - 1 := by
    simp only at hlt
    linarith
  have hD0 : 0 < (N : ℝ) * Fintype.card H - 1 := by
    have := div_nonneg (abs_nonneg (v l)) hxl.le
    linarith
  have habs : |v l| < ((N : ℝ) * Fintype.card H - 1) * x h l := by
    rw [div_add_one hxl.ne', div_lt_iff₀ hxl] at hDpos
    nlinarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : -(((N : ℝ) * Fintype.card H - 1) * x h l) < v l := by
    linarith [neg_abs_le (v l)]
  have h2 : -x h l < ((N : ℝ) * Fintype.card H - 1)⁻¹ * v l := by
    rw [inv_mul_eq_div, lt_div_iff₀ hD0]
    linarith
  change 0 ≤ x h l + ((N : ℝ) * Fintype.card H - 1)⁻¹ * v l
  linarith

/-- **Exercise 18.B.4** (MWG, p. 685), Taylor's formula to first order: if `u` is differentiable at
`x` with derivative `u'` and `u'(v) = ∇u(x)·v > 0`, there is `ᾱ > 0` with `u(x + αv) > u(x)` for all
`0 < α < ᾱ`. -/
theorem exercise_18_B_4 {u : (Fin L → ℝ) → ℝ} {u' : (Fin L → ℝ) →L[ℝ] ℝ} {x v : Fin L → ℝ}
    (hu : HasFDerivAt u u' x) (hv : 0 < u' v) :
    ∃ abar : ℝ, 0 < abar ∧ ∀ a : ℝ, 0 < a → a < abar → u x < u (x + a • v) := by
  have hl : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hu0 : HasFDerivAt u u' (x + (0 : ℝ) • v) := by simpa using hu
  have hg : HasDerivAt (fun a : ℝ => u (x + a • v)) (u' v) 0 := hu0.comp_hasDerivAt 0 hl
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < slope (fun a : ℝ => u (x + a • v)) 0 a :=
    ((hs.mono_left (nhdsWithin_mono 0 fun a (ha : 0 < a) => ha.ne')).eventually
      (lt_mem_nhds hv))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨b, hb, fun a ha hab => ?_⟩
  have := hsub ⟨ha, hab⟩
  change 0 < slope (fun a : ℝ => u (x + a • v)) 0 a at this
  simp only [slope_def_field, zero_smul, add_zero, sub_zero] at this
  have := (div_pos_iff_of_pos_right ha).mp this
  linarith

end Kreps.EfficiencyAndCore
