/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricInverseBids

/-!
# Solutions of the differential equations are equilibria

Krishna, *Auction Theory*, p. 47: a solution `(φ_1, φ_2)` of the system (4.18), together with the
boundary conditions `φ_i(0) = 0` and `φ_i(b̄) = ω_i`, is an equilibrium of the asymmetric
first-price auction. `equation_4_18_sufficient` proves this against all alternative bids.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ} {φ β : Fin 2 → ℝ → ℝ} {B : ℝ}

/-- A solution of (4.18) is strictly increasing. -/
theorem solution_strictMonoOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hc : ∀ i, ContinuousOn (φ i) (Set.Icc 0 B))
    (hm : ∀ i, ∀ b ∈ Set.Ioo 0 B, b < φ i b ∧ φ i b < w i)
    (hd : ∀ i j, j ≠ i → ∀ b ∈ Set.Ioo 0 B, HasDerivAt (φ j)
      ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b) (j : Fin 2) :
    StrictMonoOn (φ j) (Set.Icc 0 B) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 B) (hc j) fun b hb => ?_
  rw [interior_Icc] at hb
  rw [(hd (rival j) j (rival_ne j).symm b hb).deriv]
  have h1 := hm j b hb
  have h2 := hm (rival j) b hb
  have hS : φ j b ∈ openSupport (D j).ω := by
    rw [hw, openSupport_coe]; exact ⟨hb.1.trans h1.1, h1.2⟩
  have := (D j).F_pos (hb.1.trans h1.1)
  have := (D j).f_pos_of_mem hS
  have := sub_pos.2 h2.1
  positivity

/-- **p. 47** (Krishna): a solution of the system (4.18) with the boundary conditions `φ_i(0) = 0`
and `φ_i(b̄) = ω_i` is an equilibrium of the first-price auction: the strategies `β_i = φ_i⁻¹` are
optimal at all values `x ∈ [0, ω_i]` against all bids. -/
theorem equation_4_18_sufficient (hw : ∀ i, (D i).ω = (w i : EReal)) (hB : 0 < B)
    (hc : ∀ i, ContinuousOn (φ i) (Set.Icc 0 B)) (h0 : ∀ i, φ i 0 = 0) (h1 : ∀ i, φ i B = w i)
    (hm : ∀ i, ∀ b ∈ Set.Ioo 0 B, b < φ i b ∧ φ i b < w i)
    (hd : ∀ i j, j ≠ i → ∀ b ∈ Set.Ioo 0 B, HasDerivAt (φ j)
      ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b)
    (hβ : ∀ i, ∀ b ∈ Set.Icc 0 B, β i (φ i b) = b) :
    (∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i))) ∧ IsFirstPriceEq D β := by
  have hφm := solution_strictMonoOn hw hc hm hd
  have hsurj : ∀ i, ∀ x ∈ Set.Icc 0 (w i), ∃ b ∈ Set.Icc 0 B, φ i b = x := fun i x hx => by
    have := intermediate_value_Icc hB.le (hc i)
    rw [h0, h1] at this
    exact this hx
  have hβm : ∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i)) := fun i x hx y hy hxy => by
    obtain ⟨b, hb, rfl⟩ := hsurj i x hx
    obtain ⟨c, hc', rfl⟩ := hsurj i y hy
    rw [hβ i b hb, hβ i c hc']
    exact ((hφm i).lt_iff_lt hb hc').1 hxy
  have hS : ∀ i, closedSupport (D i).ω = Set.Icc 0 (w i) := fun i => by
    rw [hw, closedSupport_coe]
  have hβm' : ∀ i, StrictMonoOn (β i) (closedSupport (D i).ω) := fun i => by
    rw [hS]; exact hβm i
  have hmeas : ∀ i, AEMeasurable (β i) (D i).law := fun i =>
    aemeasurable_of_monotoneOn (hβm' i).monotoneOn
  refine ⟨hβm, (isFirstPriceEq_iff hmeas).2 fun i j hij x hx b => ?_⟩
  have hlaw := (D j).isProbabilityMeasure_law
  rw [hS] at hx
  have hrange : ∀ k, ∀ b ∈ Set.Icc 0 B, φ k b ∈ Set.Icc 0 (w k) := fun k b hb => by
    rw [← h0 k, ← h1 k]
    exact ⟨(hφm k).monotoneOn (Set.left_mem_Icc.2 hB.le) hb hb.1,
      (hφm k).monotoneOn hb (Set.right_mem_Icc.2 hB.le) hb.2⟩
  have hwin : ∀ b ∈ Set.Icc 0 B, bidWin (D j) (β j) b = (D j).F (φ j b) := fun b hb => by
    have h2 := law_lt_of_strictMonoOn (hβm' j) (z := φ j b) (by rw [hS]; exact hrange j b hb)
    have h3 := law_eq_zero_of_strictMonoOn (hβm' j) b
    rw [hβ j b hb] at h2
    rw [bidWin, h2, measureReal_def, h3]
    simp
  obtain ⟨c, hcB, rfl⟩ := hsurj i x hx
  set x := φ i c
  have hgood : bidProfit (D j) (β j) x (β i x) = (D j).F (φ j c) * (x - c) := by
    rw [hβ i c hcB, bidProfit_of_nonneg _ _ _ hcB.1, hwin c hcB]
  have hcx : c ≤ x := by
    rcases hcB.1.eq_or_lt with h2 | h2
    · rw [← h2]; exact hx.1
    · rcases hcB.2.eq_or_lt with h3 | h3
      · have hlim : Tendsto (φ i) (𝓝[<] B) (𝓝 (φ i B)) :=
          ((hc i) B (Set.right_mem_Icc.2 hB.le)).tendsto.mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hB) Set.Ioo_subset_Icc_self))
        have h4 := le_of_tendsto_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlim
          (mem_of_superset (Ioo_mem_nhdsLT hB) fun t ht => (hm i t ht).1.le)
        rw [← h3] at h4
        exact h4
      · exact (hm i c ⟨h2, h3⟩).1.le
  rw [hgood]
  set g : ℝ → ℝ := fun b => (D j).F (φ j b) * (x - b) with hg
  have hgc : ContinuousOn g (Set.Icc 0 B) :=
    ((D j).F_continuous.comp_continuousOn (hc j)).mul (continuousOn_const.sub continuousOn_id)
  have hgd : ∀ b ∈ Set.Ioo 0 B,
      HasDerivAt g ((D j).F (φ j b) * (x - φ i b) / (φ i b - b)) b := fun b hb => by
    have h2 := hm j b hb
    have hSj : φ j b ∈ openSupport (D j).ω := by
      rw [hw, openSupport_coe]; exact ⟨hb.1.trans h2.1, h2.2⟩
    have h3 := (((D j).hasDerivAt_F hSj).comp b (hd i j hij b hb)).mul
      ((hasDerivAt_const b x).sub (hasDerivAt_id b))
    refine h3.congr_deriv ?_
    have h4 := ((D j).f_pos_of_mem hSj).ne'
    have h5 := (sub_pos.2 (hm i b hb).1).ne'
    have h6 : ((fun _ : ℝ => x) - (id : ℝ → ℝ)) b = x - b := rfl
    rw [h6]
    simp only [Function.comp_apply]
    field_simp
    ring
  rcases lt_or_ge b 0 with hb | hb
  · rw [bidProfit_of_neg _ _ _ hb]
    exact mul_nonneg ((D j).F_nonneg _) (sub_nonneg.2 hcx)
  rcases le_or_gt b B with hbB | hbB
  · rw [bidProfit_of_nonneg _ _ _ hb, hwin b ⟨hb, hbB⟩]
    change g b ≤ g c
    rcases le_total b c with hbc | hbc
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        (hgc.mono (Set.Icc_subset_Icc_right hcB.2)) ?_ ?_ ⟨hb, hbc⟩ ⟨hcB.1, le_rfl⟩ hbc
      · rw [interior_Icc]
        exact fun t ht =>
          (hgd t ⟨ht.1, ht.2.trans_le hcB.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht' : t ∈ Set.Ioo 0 B := ⟨ht.1, ht.2.trans_le hcB.2⟩
        rw [(hgd t ht').deriv]
        exact div_nonneg (mul_nonneg ((D j).F_nonneg _) (sub_nonneg.2
          ((hφm i).monotoneOn ⟨ht'.1.le, ht'.2.le⟩ hcB ht.2.le))) (sub_pos.2 (hm i t ht').1).le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc c B)
        (hgc.mono (Set.Icc_subset_Icc_left hcB.1)) ?_ ?_ ⟨le_rfl, hcB.2⟩ ⟨hbc, hbB⟩ hbc
      · rw [interior_Icc]
        exact fun t ht =>
          (hgd t ⟨hcB.1.trans_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht' : t ∈ Set.Ioo 0 B := ⟨hcB.1.trans_lt ht.1, ht.2⟩
        rw [(hgd t ht').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ((D j).F_nonneg _)
          (sub_nonpos.2 ((hφm i).monotoneOn hcB ⟨ht'.1.le, ht'.2.le⟩ ht.1.le)))
          (sub_pos.2 (hm i t ht').1).le
  · have h2 : g B ≤ g c := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c B)
        (hgc.mono (Set.Icc_subset_Icc_left hcB.1)) ?_ ?_ ⟨le_rfl, hcB.2⟩ ⟨hcB.2, le_rfl⟩ hcB.2
      · rw [interior_Icc]
        exact fun t ht =>
          (hgd t ⟨hcB.1.trans_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht' : t ∈ Set.Ioo 0 B := ⟨hcB.1.trans_lt ht.1, ht.2⟩
        rw [(hgd t ht').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ((D j).F_nonneg _)
          (sub_nonpos.2 ((hφm i).monotoneOn hcB ⟨ht'.1.le, ht'.2.le⟩ ht.1.le)))
          (sub_pos.2 (hm i t ht').1).le
    refine le_trans ?_ h2
    have h3 : (D j).F (φ j B) = 1 := (D j).F_eq_one (by rw [h1, hw])
    rw [bidProfit_of_nonneg _ _ _ hb]
    simp only [hg, h3, one_mul]
    have h4 := bidWin_nonneg (D j) (β j) b
    have h5 := bidWin_le_one (hmeas j) b
    rcases le_total 0 (x - b) with h6 | h6
    · nlinarith
    · have h7 : x ≤ w i := hx.2
      by_cases h8 : 0 ≤ x - B
      · exact (mul_nonpos_of_nonneg_of_nonpos h4 h6).trans h8
      · -- a win at a loss is certain, so that a higher bid only costs more
        have h9 : bidWin (D j) (β j) b = 1 := by
          refine le_antisymm h5 ?_
          have h10 := bidWin_mono (hmeas j) hbB.le
          rwa [hwin B ⟨hB.le, le_rfl⟩, h3] at h10
        rw [h9]; linarith

end Krishna.Extensions
