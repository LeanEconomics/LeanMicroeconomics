/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.Definitions
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Concave rationalization with smooth convex budgets

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 56, on a result of Forges and Minelli
(2009) for budget sets `{y | g k y ≤ 0}` with quasiconvex differentiable functions `g k`.

The text says that then some concave utility rationalizes the data whenever some utility does. This
is false (`claim_3_4_concave_printed_false`). What holds is that a concave utility rationalizes the
data iff it rationalizes the linear budgets tangent at the observed bundles
(`claim_3_4_linearized`), so that a concave rationalization exists iff the linearized data have one
(`claim_3_4_concave_iff_linearized`).
-/

namespace CE.RationalDemand

open Filter Topology

variable {κ ι : Type*} [Fintype ι]

/-- The sign of a function near a zero, in a direction with a nonzero derivative. -/
theorem strong_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {L : E →L[ℝ] ℝ} {x v : E}
    (hg : HasFDerivAt g L x) (hx : g x = 0) :
    (0 < L v → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (x + t • v)) ∧
      (L v < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), g (x + t • v) < 0) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hg.hasLineDerivAt v)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) => ht.ne')
  simp only [zero_add, zero_smul, add_zero, hx, sub_zero, smul_eq_mul] at h1
  constructor
  · intro hL
    filter_upwards [h1.eventually (lt_mem_nhds hL), self_mem_nhdsWithin] with t ht ht0
    exact pos_of_mul_pos_right ht (inv_pos.2 ht0).le
  · intro hL
    filter_upwards [h1.eventually (gt_mem_nhds hL), self_mem_nhdsWithin] with t ht ht0
    by_contra hn
    exact absurd ht (not_lt.2 (mul_nonneg (inv_pos.2 ht0).le (not_lt.1 hn)))

/-- For quasiconvex `g k`, zero at the observed bundle and with the price vector as gradient there,
a concave utility on the nonnegative orthant rationalizes the choices from the budgets
`{y | g k y ≤ 0}` iff it rationalizes those from the linear budgets, p. 56. -/
theorem claim_3_4_linearized (D : Dataset κ (Set.Ici (0 : ι → ℝ))) {g : κ → (ι → ℝ) → ℝ}
    (hq : ∀ k, QuasiconvexOn ℝ (Set.Ici 0) (g k)) (h0 : ∀ k, g k (D.x k) = 0)
    {L : κ → (ι → ℝ) →L[ℝ] ℝ} (hg : ∀ k, HasFDerivAt (g k) (L k) (D.x k))
    (hL : ∀ k v, L k v = D.p k ⬝ᵥ v) {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u) :
    (∀ k, ∀ y ∈ Set.Ici (0 : ι → ℝ), g k y ≤ 0 → u y ≤ u (D.x k)) ↔ D.UtilityRationalizes u := by
  have hseg : ∀ (k : κ) (y : ι → ℝ) (t : ℝ),
      D.x k + t • (y - D.x k) = (1 - t) • D.x k + t • y := by
    intro k y t
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  constructor
  · intro h
    have hlt : ∀ k, ∀ y ∈ Set.Ici (0 : ι → ℝ), D.p k ⬝ᵥ y < D.p k ⬝ᵥ D.x k →
        u y ≤ u (D.x k) := by
      intro k y hy hlt
      have h1 : L k (y - D.x k) < 0 := by
        rw [hL, dotProduct_sub]
        linarith
      obtain ⟨t, ⟨h2, h3⟩, h4⟩ :=
        ((((strong_direction (hg k) (h0 k)).2 h1).and hsmall).and self_mem_nhdsWithin).exists
      have h4 : 0 < t := h4
      rw [hseg] at h2
      have h5 := h k _ ((convex_Ici (0 : ι → ℝ)) (D.mem k) hy (by linarith : 0 ≤ 1 - t) h4.le
        (by ring)) h2.le
      have h6 := hu.2 (D.mem k) hy (by linarith : 0 ≤ 1 - t) h4.le (by ring)
      rw [smul_eq_mul, smul_eq_mul] at h6
      refine le_of_mul_le_mul_left ?_ h4
      linarith
    intro k y hy hle
    rcases hle.lt_or_eq with h1 | h1
    · exact hlt k y hy h1
    · have hx0 : 0 ≤ D.p k ⬝ᵥ D.x k :=
        Finset.sum_nonneg fun i _ => mul_nonneg (D.price_pos k i).le (D.mem k i)
      rcases hx0.eq_or_lt with h2 | h2
      · have hz : ∀ z ∈ Set.Ici (0 : ι → ℝ), D.p k ⬝ᵥ z = 0 → z = 0 := by
          intro z hz hz0
          ext i
          have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            mul_nonneg (D.price_pos k i).le (hz i)).1 hz0 i (Finset.mem_univ i)
          exact (mul_eq_zero.1 h3).resolve_left (D.price_pos k i).ne'
        rw [hz y hy (h1.trans h2.symm), hz _ (D.mem k) h2.symm]
      · have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) * u y + t * u 0 ≤ u (D.x k) := by
          filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
          have ht0 : 0 < t := ht0
          have h4 := hu.2 hy (Set.mem_Ici.2 le_rfl) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
          rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at h4
          refine h4.trans (hlt k _ (Set.mem_Ici.2 (smul_nonneg (by linarith) hy)) ?_)
          rw [dotProduct_smul, h1, smul_eq_mul]
          nlinarith
        have h5 : Tendsto (fun t : ℝ => (1 - t) * u y + t * u 0) (𝓝[>] 0) (𝓝 (u y)) := by
          have h6 : Continuous fun t : ℝ => (1 - t) * u y + t * u 0 := by fun_prop
          have h7 := h6.tendsto 0
          rw [sub_zero, one_mul, zero_mul, add_zero] at h7
          exact h7.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto h5 h3
  · intro h k y hy hle
    refine h k y hy (not_lt.1 fun hn => ?_)
    have h1 : 0 < L k (y - D.x k) := by
      rw [hL, dotProduct_sub]
      linarith
    obtain ⟨t, ⟨h2, h3⟩, h4⟩ :=
      ((((strong_direction (hg k) (h0 k)).1 h1).and hsmall).and self_mem_nhdsWithin).exists
    have h4 : 0 < t := h4
    rw [hseg] at h2
    have h5 := (hq k 0 ⟨D.mem k, (h0 k).le⟩ ⟨hy, hle⟩ (by linarith : 0 ≤ 1 - t) h4.le
      (by ring)).2
    exact absurd h2 (not_lt.2 h5)

/-- The corrected claim, p. 56: with quasiconvex functions that are differentiable at the observed
bundles, a concave rationalization exists iff the linearized dataset has one. -/
theorem claim_3_4_concave_iff_linearized (D : Dataset κ (Set.Ici (0 : ι → ℝ)))
    {g : κ → (ι → ℝ) → ℝ} (hq : ∀ k, QuasiconvexOn ℝ (Set.Ici 0) (g k))
    (h0 : ∀ k, g k (D.x k) = 0) {L : κ → (ι → ℝ) →L[ℝ] ℝ}
    (hg : ∀ k, HasFDerivAt (g k) (L k) (D.x k)) (hL : ∀ k v, L k v = D.p k ⬝ᵥ v) :
    (∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ k, ∀ y ∈ Set.Ici (0 : ι → ℝ), g k y ≤ 0 → u y ≤ u (D.x k)) ↔
    ∃ u : (ι → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      D.UtilityRationalizes u :=
  exists_congr fun _ => and_congr_right fun hu => and_congr_right fun _ =>
    claim_3_4_linearized D hq h0 hg hL hu

/-- The functions `2 x² + 3 y² - 11` and `3 x² + 2 y² - 11`. -/
def strongEllipse (k : Fin 2) (y : Fin 2 → ℝ) : ℝ :=
  if k = 0 then 2 * y 0 ^ 2 + 3 * y 1 ^ 2 - 11 else 3 * y 0 ^ 2 + 2 * y 1 ^ 2 - 11

/-- The bundles `(2, 1)` and `(1, 2)` with the gradients of the two functions there as prices. -/
def strongEllipseData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k = 0 then ![2, 1] else ![1, 2]
  p k := if k = 0 then ![8, 6] else ![6, 8]
  mem k := Set.mem_Ici.2 fun i => by fin_cases k <;> fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

theorem strongEllipse_convex (k : Fin 2) : ConvexOn ℝ Set.univ (strongEllipse k) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 0 - z 0))
  have h1 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 1 - z 1))
  fin_cases k <;> simp only [strongEllipse, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith

theorem strongEllipse_hasFDerivAt (k : Fin 2) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt (strongEllipse k) L (strongEllipseData.x k) ∧
      ∀ v, L v = strongEllipseData.p k ⬝ᵥ v := by
  have h : ∀ i, HasFDerivAt (fun y : Fin 2 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) (strongEllipseData.x k) :=
    fun i => hasFDerivAt_apply i _
  fin_cases k
  · refine ⟨_, ((((h 0).pow 2).const_mul 2).add (((h 1).pow 2).const_mul 3)).sub_const 11,
      fun v => ?_⟩
    norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two]
    ring
  · refine ⟨_, ((((h 0).pow 2).const_mul 3).add (((h 1).pow 2).const_mul 2)).sub_const 11,
      fun v => ?_⟩
    norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two]
    ring

/-- **The claim on p. 56 is false as printed**: for the two convex functions of `strongEllipse` a
continuous and strictly increasing utility rationalizes the data, but no concave and strictly
increasing one does. -/
theorem claim_3_4_concave_printed_false :
    (∀ k, ConvexOn ℝ Set.univ (strongEllipse k)) ∧
    (∀ k, strongEllipse k (strongEllipseData.x k) = 0) ∧
    (∃ u : (Fin 2 → ℝ) → ℝ, Continuous u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ k, ∀ y ∈ Set.Ici (0 : Fin 2 → ℝ), strongEllipse k y ≤ 0 →
        u y ≤ u (strongEllipseData.x k)) ∧
    ¬ ∃ u : (Fin 2 → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u ∧ StrictMonoOn u (Set.Ici 0) ∧
      ∀ k, ∀ y ∈ Set.Ici (0 : Fin 2 → ℝ), strongEllipse k y ≤ 0 →
        u y ≤ u (strongEllipseData.x k) := by
  have h0 : ∀ k, strongEllipse k (strongEllipseData.x k) = 0 := by
    intro k
    fin_cases k <;> norm_num [strongEllipse, strongEllipseData]
  refine ⟨strongEllipse_convex, h0,
    ⟨fun y => min (strongEllipse 0 y) (strongEllipse 1 y), ?_, ?_, ?_⟩, ?_⟩
  · simp only [strongEllipse, one_ne_zero, ↓reduceIte]
    fun_prop
  · intro y hy z hz hyz
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
    have a0 : y 0 ^ 2 ≤ z 0 ^ 2 := pow_le_pow_left₀ (hy 0) (hle 0) 2
    have a1 : y 1 ^ 2 ≤ z 1 ^ 2 := pow_le_pow_left₀ (hy 1) (hle 1) 2
    have a2 : y i ^ 2 < z i ^ 2 := pow_lt_pow_left₀ hi (hy i) two_ne_zero
    have h2 : ∀ k, strongEllipse k y < strongEllipse k z := by
      intro k
      fin_cases k <;> fin_cases i <;> simp only [strongEllipse, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, ↓reduceIte] at a2 ⊢ <;> linarith
    exact min_lt_min (h2 0) (h2 1)
  · intro k y _ hk
    have h2 : min (strongEllipse 0 (strongEllipseData.x k))
        (strongEllipse 1 (strongEllipseData.x k)) = 0 := by
      fin_cases k <;> norm_num [strongEllipse, strongEllipseData]
    refine le_trans ?_ h2.ge
    fin_cases k
    · exact (min_le_left _ _).trans hk
    · exact (min_le_right _ _).trans hk
  · rintro ⟨u, hu, hm, h⟩
    choose L hL1 hL2 using strongEllipse_hasFDerivAt
    have hr := (claim_3_4_linearized strongEllipseData
      (fun k => ((strongEllipse_convex k).subset (Set.subset_univ _)
        (convex_Ici 0)).quasiconvexOn) h0 hL1 hL2 hu).1 h
    have h1 := hr 1 (strongEllipseData.x 0) (strongEllipseData.mem 0) (by
      norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two])
    have hy : (0 : Fin 2 → ℝ) ≤ ![5 / 4, 2] := fun i => by fin_cases i <;> norm_num
    have h2 := hr 0 ![5 / 4, 2] hy (by
      norm_num [strongEllipseData, dotProduct, Fin.sum_univ_two])
    have h3 : strongEllipseData.x 1 < ![5 / 4, 2] := by
      refine Pi.lt_def.2 ⟨fun i => ?_, 0, ?_⟩
      · fin_cases i <;> norm_num [strongEllipseData]
      · norm_num [strongEllipseData]
    exact absurd (h2.trans h1) (not_le.2 (hm (strongEllipseData.mem 1) hy h3))

end CE.RationalDemand
