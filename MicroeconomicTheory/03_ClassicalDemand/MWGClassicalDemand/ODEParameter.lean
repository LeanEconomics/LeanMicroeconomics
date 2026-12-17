/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Differentiable dependence of an ODE solution on a parameter

This module contains economics-independent results used by the Frobenius theorem.

* `uniform_taylor_on_compact_convex`: a `C¹` map has a uniform first-order Taylor remainder on
  every compact convex set.
* `hasFDerivAt_endpoint_of_parametric_ode`: for solutions of `y' = G(s, q, y)` on `[a, b]`,
  the endpoint map `q ↦ Y q b` is differentiable if the variational equation has a solution `D`.
  The state and parameter spaces are finite-dimensional (expressed by `ProperSpace`). The proof
  uses Gronwall's inequality first for Lipschitz dependence and then for the first-order error.
-/

namespace MWG

open Filter Topology

/-- A `C¹` map has a uniform first-order Taylor remainder on a compact convex set. -/
theorem uniform_taylor_on_compact_convex {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : V → W} (hG : ContDiff ℝ 1 G) {K : Set V} (hK : IsCompact K) (hKc : Convex ℝ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ ρ →
      ‖G b - G a - fderiv ℝ G a (b - a)‖ ≤ ε * ‖b - a‖ := by
  have hc := hG.continuous_fderiv one_ne_zero
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨ρ / 2, half_pos hρ, fun a ha b hb hab => ?_⟩
  set φ : V → W := fun c => G c - fderiv ℝ G a c with hφ
  have hd : ∀ c, HasFDerivAt φ (fderiv ℝ G c - fderiv ℝ G a) c := fun c =>
    ((hG.differentiable one_ne_zero c).hasFDerivAt).sub (fderiv ℝ G a).hasFDerivAt
  have hs : Convex ℝ (K ∩ Metric.closedBall a (ρ / 2)) := hKc.inter (convex_closedBall a _)
  have key := hs.norm_image_sub_le_of_norm_fderiv_le (f := φ) (C := ε)
    (fun c _ => (hd c).differentiableAt)
    (fun c hc' => by
      rw [(hd c).fderiv]
      have h1 := Metric.mem_closedBall.mp hc'.2
      have := hu c hc'.1 a ha (by linarith)
      rw [dist_eq_norm] at this
      exact this.le)
    ⟨ha, Metric.mem_closedBall_self (half_pos hρ).le⟩
    ⟨hb, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hab⟩
  simp only [hφ] at key
  rw [map_sub]
  convert key using 2
  abel

/-- Differentiable dependence of an ODE endpoint on a parameter, given a solution of the
variational equation along the base trajectory. -/
theorem hasFDerivAt_endpoint_of_parametric_ode {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {G : ℝ × E × F → F} (hG : ContDiff ℝ 1 G) {Y : E → ℝ → F} {q₁ : E}
    {a b B : ℝ} (hab : a ≤ b)
    (hY : ∀ q, ∀ s ∈ Set.Icc a b, HasDerivAt (Y q) (G (s, q, Y q s)) s)
    (hY0 : ∀ q, Y q a = Y q₁ a)
    (hB : ∀ q ∈ Metric.closedBall q₁ 1, ∀ s ∈ Set.Icc a b, ‖Y q s‖ ≤ B)
    {D : ℝ → E →L[ℝ] F} (hD0 : D a = 0)
    (hD : ∀ k, ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun t => D t k) (fderiv ℝ G (s, q₁, Y q₁ s) (0, k, D s k)) s) :
    HasFDerivAt (fun q => Y q b) (D b) q₁ := by
  set K : Set (ℝ × E × F) := Set.Icc a b ×ˢ
    (Metric.closedBall q₁ 1 ×ˢ Metric.closedBall (0 : F) B) with hKdef
  have hKc : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKv : Convex ℝ K :=
    (convex_Icc _ _).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have hGd := hG.differentiable one_ne_zero
  obtain ⟨M₀, hM₀⟩ :=
    hKc.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  set M := max M₀ 0 + 1 with hM
  have hMpos : 0 < M := by positivity
  have hMb : ∀ X ∈ K, ‖fderiv ℝ G X‖ ≤ M := fun X hX =>
    (hM₀ X hX).trans (by linarith [le_max_left M₀ 0])
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G y - G x‖ ≤ M * ‖y - x‖ := fun x hx y hy =>
    hKv.norm_image_sub_le_of_norm_fderiv_le (fun X _ => hGd X) hMb hx hy
  have hmem : ∀ q ∈ Metric.closedBall q₁ 1, ∀ s ∈ Set.Icc a b, (s, q, Y q s) ∈ K :=
    fun q hq s hs => ⟨hs, hq, by simpa [mem_ball_zero_iff] using hB q hq s hs⟩
  have hq₁ : q₁ ∈ Metric.closedBall q₁ 1 := Metric.mem_closedBall_self zero_le_one
  set C := Real.exp (M * (b - a)) - 1 with hC
  have hC0 : 0 ≤ C := by
    have hexp := Real.add_one_le_exp (M * (b - a))
    have hnon : 0 ≤ M * (b - a) := mul_nonneg hMpos.le (sub_nonneg.mpr hab)
    rw [hC]
    linarith
  have hlipdep : ∀ q ∈ Metric.closedBall q₁ 1, ∀ s ∈ Set.Icc a b,
      ‖Y q s - Y q₁ s‖ ≤ C * ‖q - q₁‖ := by
    intro q hq
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s => Y q s - Y q₁ s)
      (f' := fun s => G (s, q, Y q s) - G (s, q₁, Y q₁ s)) (δ := 0) (K := M)
      (ε := M * ‖q - q₁‖) (a := a) (b := b)
      (fun s hs => ((hY q s hs).continuousAt.sub (hY q₁ s hs).continuousAt).continuousWithinAt)
      (fun s hs => ((hY q s (Set.Ico_subset_Icc_self hs)).sub
        (hY q₁ s (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (by simp [hY0 q])
      (fun s hs => by
        have hs' := Set.Ico_subset_Icc_self hs
        have h0 := hlip _ (hmem q₁ hq₁ s hs') _ (hmem q hq s hs')
        refine h0.trans ?_
        simp only [Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero]
        have h1 : max 0 (max ‖q - q₁‖ ‖Y q s - Y q₁ s‖) ≤
            ‖Y q s - Y q₁ s‖ + ‖q - q₁‖ :=
          max_le (by positivity) (max_le (by linarith [norm_nonneg (Y q s - Y q₁ s)])
            (by linarith [norm_nonneg (q - q₁)]))
        calc M * max 0 (max ‖q - q₁‖ ‖Y q s - Y q₁ s‖)
            ≤ M * (‖Y q s - Y q₁ s‖ + ‖q - q₁‖) := mul_le_mul_of_nonneg_left h1 hMpos.le
          _ = M * ‖Y q s - Y q₁ s‖ + M * ‖q - q₁‖ := by ring)
    intro s hs
    have h2 := hgr s hs
    rw [gronwallBound_of_K_ne_0 hMpos.ne'] at h2
    simp only [zero_mul, zero_add] at h2
    refine h2.trans ?_
    have hexp : Real.exp (M * (s - a)) ≤ Real.exp (M * (b - a)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2, hMpos.le])
    rw [mul_div_cancel_left₀ _ hMpos.ne']
    nlinarith [norm_nonneg (q - q₁)]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set c₁ := (Real.exp (M * (b - a)) - 1) / M with hc₁def
  have hc₁ : 0 ≤ c₁ := div_nonneg hC0 hMpos.le
  set ε' := ε / ((1 + C) * c₁ + 1) with hε'def
  have hden : 0 < (1 + C) * c₁ + 1 := by positivity
  have hε' : 0 < ε' := div_pos hε hden
  obtain ⟨ρ, hρ, hT⟩ := uniform_taylor_on_compact_convex hG hKc hKv hε'
  have hball : Metric.ball (0 : E) (min 1 (ρ / (1 + C))) ∈ 𝓝 (0 : E) :=
    Metric.ball_mem_nhds _ (lt_min one_pos (div_pos hρ (by linarith)))
  filter_upwards [hball] with k hk
  rw [mem_ball_zero_iff, lt_min_iff] at hk
  have hq : q₁ + k ∈ Metric.closedBall q₁ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hk.1.le
  have hkρ : (1 + C) * ‖k‖ ≤ ρ := by
    have := hk.2
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s => Y (q₁ + k) s - Y q₁ s - D s k)
    (f' := fun s => G (s, q₁ + k, Y (q₁ + k) s) - G (s, q₁, Y q₁ s) -
      fderiv ℝ G (s, q₁, Y q₁ s) (0, k, D s k)) (δ := 0) (K := M)
    (ε := ε' * ((1 + C) * ‖k‖)) (a := a) (b := b)
    (fun s hs => (((hY _ s hs).continuousAt.sub (hY q₁ s hs).continuousAt).sub
      (hD k s hs).continuousAt).continuousWithinAt)
    (fun s hs => (((hY _ s (Set.Ico_subset_Icc_self hs)).sub
      (hY q₁ s (Set.Ico_subset_Icc_self hs))).sub
        (hD k s (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (by simp [hY0 (q₁ + k), hD0])
    (fun s hs => by
      have hs' := Set.Ico_subset_Icc_self hs
      set x : ℝ × E × F := (s, q₁, Y q₁ s) with hx
      set y : ℝ × E × F := (s, q₁ + k, Y (q₁ + k) s) with hy
      set e := Y (q₁ + k) s - Y q₁ s - D s k with he
      have hba : y - x = (0, k, D s k) + (0, 0, e) := by
        simp only [hx, hy, he, Prod.mk_sub_mk, Prod.mk_add_mk, sub_self, add_zero,
          add_sub_cancel_left]
        congr 2
        abel
      have hsplit : G y - G x - fderiv ℝ G x (0, k, D s k) =
          (G y - G x - fderiv ℝ G x (y - x)) + fderiv ℝ G x (0, 0, e) := by
        rw [hba, map_add]
        abel
      have hnba : ‖y - x‖ ≤ (1 + C) * ‖k‖ := by
        have hd := hlipdep _ hq s hs'
        rw [add_sub_cancel_left] at hd
        simp only [hx, hy, Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero,
          add_sub_cancel_left]
        exact max_le (by positivity)
          (max_le (by nlinarith [norm_nonneg k]) (by linarith [norm_nonneg k]))
      have hTx := hT x (hmem q₁ hq₁ s hs') y (hmem _ hq s hs') (hnba.trans hkρ)
      have hlin : ‖fderiv ℝ G x (0, 0, e)‖ ≤ M * ‖e‖ := by
        refine ((fderiv ℝ G x).le_opNorm _).trans ?_
        have h3 : ‖((0 : ℝ), (0 : E), e)‖ = ‖e‖ := by
          simp only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg e)]
        rw [h3]
        exact mul_le_mul_of_nonneg_right (hMb x (hmem q₁ hq₁ s hs')) (norm_nonneg e)
      change ‖G y - G x - fderiv ℝ G x (0, k, D s k)‖ ≤
        M * ‖e‖ + ε' * ((1 + C) * ‖k‖)
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h4 : ε' * ‖y - x‖ ≤ ε' * ((1 + C) * ‖k‖) :=
        mul_le_mul_of_nonneg_left hnba hε'.le
      linarith)
  have h5 := hgr b ⟨hab, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hMpos.ne'] at h5
  simp only [zero_mul, zero_add] at h5
  change ‖Y (q₁ + k) b - Y q₁ b - D b k‖ ≤ ε * ‖k‖
  refine h5.trans ?_
  have h6 : ε' * ((1 + C) * ‖k‖) / M * (Real.exp (M * (b - a)) - 1) =
      ε' * ((1 + C) * c₁) * ‖k‖ := by
    rw [hc₁def]
    field_simp
  rw [h6]
  have h7 : ε' * ((1 + C) * c₁) ≤ ε := by
    rw [hε'def, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [hε.le, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + C) hc₁]
  exact mul_le_mul_of_nonneg_right h7 (norm_nonneg k)

end MWG
