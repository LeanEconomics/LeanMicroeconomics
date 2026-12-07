/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ExcessDemandExistence

/-!
# Budget continuity for the bounded economy

Kreps I, proof of Proposition 14.9, pp. 342–344. Income is endogenous and may include
maximized profits. The lower-continuity argument uses a strictly affordable bundle, then
mixes toward it by a coefficient tending to zero. No demand or equilibrium is assumed.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A budget constraint within a specified consumption space and price-dependent wealth. -/
def linearBudget {k : ℕ} (X : Set (Fin k → ℝ)) (w : (Fin k → ℝ) → ℝ)
    (p : Fin k → ℝ) : Set (Fin k → ℝ) := {y | y ∈ X ∧ p ⬝ᵥ y ≤ w p}

/-- Convex consumption spaces give convex budget sets at arbitrary real prices. -/
theorem linearBudget_convex {k : ℕ} {X : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    (w : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) : Convex ℝ (linearBudget X w p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  change a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ w p
  calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * w p + b * w p :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = w p := by rw [← add_mul, hab, one_mul]

/-- Closed consumption spaces and continuous wealth give a closed budget graph. -/
theorem linearBudget_closedGraph {k : ℕ} {X P : Set (Fin k → ℝ)}
    (hX : IsClosed X) (hP : IsClosed P) {w : (Fin k → ℝ) → ℝ} (hw : Continuous w) :
    IsClosed {v : (Fin k → ℝ) × (Fin k → ℝ) | v.1 ∈ P ∧ v.2 ∈ linearBudget X w v.1} := by
  exact (hP.preimage continuous_fst).inter ((hX.preimage continuous_snd).inter
    (isClosed_le (by fun_prop) (hw.comp continuous_fst)))

/-- The companion-sequence step of Proposition 14.9: a strictly affordable bundle implies
lower continuity of the budget correspondence, including at a binding budget. -/
theorem linearBudget_companion {k : ℕ} {X P : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    {w : (Fin k → ℝ) → ℝ} (hw : ContinuousOn w P)
    {ps : ℕ → Fin k → ℝ} {p : Fin k → ℝ} (hps : ∀ n, ps n ∈ P) (hp : p ∈ P)
    (hlim : Tendsto ps atTop (𝓝 p)) {y : Fin k → ℝ} (hy : y ∈ linearBudget X w p)
    (hslater : ∃ x ∈ X, p ⬝ᵥ x < w p) :
    ∃ ys : ℕ → Fin k → ℝ, (∀ᶠ n in atTop, ys n ∈ linearBudget X w (ps n)) ∧
      Tendsto ys atTop (𝓝 y) := by
  obtain ⟨x, hx, hstrict⟩ := hslater
  have hwlim : Tendsto (fun n => w (ps n)) atTop (𝓝 (w p)) :=
    (hw p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall hps⟩)
  have hcy : Tendsto (fun n => ps n ⬝ᵥ y) atTop (𝓝 (p ⬝ᵥ y)) :=
    ((show Continuous (fun q => q ⬝ᵥ y) by fun_prop).tendsto p).comp hlim
  have hcx : Tendsto (fun n => ps n ⬝ᵥ x) atTop (𝓝 (p ⬝ᵥ x)) :=
    ((show Continuous (fun q => q ⬝ᵥ x) by fun_prop).tendsto p).comp hlim
  rcases lt_or_eq_of_le hy.2 with hylt | hyeq
  · refine ⟨fun _ => y, ?_, tendsto_const_nhds⟩
    have he := (hwlim.sub hcy).eventually (lt_mem_nhds (sub_pos.mpr hylt))
    exact he.mono fun n hn => ⟨hy.1, (sub_pos.mp hn).le⟩
  · let t : ℕ → ℝ := fun n => max 0 (ps n ⬝ᵥ y - w (ps n)) /
      (ps n ⬝ᵥ y - ps n ⬝ᵥ x)
    have hden : 0 < p ⬝ᵥ y - p ⬝ᵥ x := by rw [hyeq]; exact sub_pos.mpr hstrict
    have htlim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have hn := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).max
        (hcy.sub hwlim)
      have ht := hn.div (hcy.sub hcx) hden.ne'
      convert ht using 1
      simp only [hyeq, sub_self, max_self, zero_div]
    have hdpos := (hcy.sub hcx).eventually (lt_mem_nhds hden)
    have hxcheap := (hwlim.sub hcx).eventually (lt_mem_nhds (sub_pos.mpr hstrict))
    refine ⟨fun n => (1 - t n) • y + t n • x, ?_, ?_⟩
    · filter_upwards [hdpos, hxcheap] with n hnD hnC
      have ht0 : 0 ≤ t n := div_nonneg (le_max_left _ _) hnD.le
      have ht1 : t n ≤ 1 := (div_le_one hnD).mpr
        (max_le hnD.le (by linarith))
      have htprod : t n * (ps n ⬝ᵥ y - ps n ⬝ᵥ x) =
          max 0 (ps n ⬝ᵥ y - w (ps n)) := div_mul_cancel₀ _ hnD.ne'
      refine ⟨hX hy.1 hx (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      change (1 - t n) * (ps n ⬝ᵥ y) + t n * (ps n ⬝ᵥ x) ≤ w (ps n)
      have hmax := le_max_right 0 (ps n ⬝ᵥ y - w (ps n))
      nlinarith
    · have h1 : Tendsto (fun n => (1 : ℝ) - t n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub htlim
      have h2 := (h1.smul (tendsto_const_nhds (x := y))).add
        (htlim.smul (tendsto_const_nhds (x := x)))
      simpa only [one_smul, zero_smul, add_zero] using h2

/-- An interior endowment has a strictly cheaper neighboring bundle at every normalized
nonnegative price. This is the strict-feasibility fact used in the bounded economy. -/
theorem interior_endowment_strictly_affordable {k : ℕ} {X : Set (Fin k → ℝ)}
    {e p : Fin k → ℝ} (he : e ∈ interior X) (hp : p ∈ priceSimplex k)
    {w : ℝ} (hw : p ⬝ᵥ e ≤ w) : ∃ x ∈ X, p ⬝ᵥ x < w := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra hn
    push Not at hn
    have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hn i)
    rw [hp.2] at hz
    exact (not_le_of_gt zero_lt_one) hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  let d : Fin k → ℝ := Pi.single i 1
  have hd : ‖d‖ = 1 := by simp [d, Pi.norm_single]
  have hmem : e - (r / 2) • d ∈ X := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : e - (r / 2) • d - e = -((r / 2) • d) := by abel
    rw [heq, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  refine ⟨_, hmem, ?_⟩
  rw [dotProduct_sub, dotProduct_smul]
  simp only [d, dotProduct_single, mul_one, smul_eq_mul]
  have hprod : 0 < (r / 2) * p i := mul_pos (half_pos hr) hi
  linarith

end Kreps.GeneralEquilibrium
