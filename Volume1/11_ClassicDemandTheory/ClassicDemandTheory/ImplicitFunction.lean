/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ClassicalDemand.AppendixME

/-!
# The implicit-function theorem on the book's open domains

Kreps I, Proposition A7.1, p. 534. The partial derivative in the second variable is
represented as a continuous linear map. Its invertibility is the coordinate-free
form of nonsingularity of the displayed square matrix. The resulting open sets lie
inside the original domains and the implicit function is continuously differentiable
throughout its smaller open domain.
-/

namespace Kreps.ClassicDemandTheory

open Filter Topology

/-- **Proposition A7.1:** a nonsingular partial derivative gives a locally unique `C¹`
implicit function on open subsets of the original parameter and unknown domains. -/
theorem proposition_A7_1 {m n : ℕ} {A : Set (Fin m → ℝ)} {B : Set (Fin n → ℝ)}
    (hA : IsOpen A) (hB : IsOpen B) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : a ∈ A) (hb : b ∈ B) {F : ((Fin m → ℝ) × (Fin n → ℝ)) → (Fin n → ℝ)}
    (hF : ContDiffOn ℝ 1 F (A ×ˢ B))
    (hinv : ((fderiv ℝ F (a, b)).comp
      (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin n → ℝ))).IsInvertible) :
    ∃ (A' : Set (Fin m → ℝ)) (B' : Set (Fin n → ℝ)) (φ : (Fin m → ℝ) → (Fin n → ℝ)),
      IsOpen A' ∧ IsOpen B' ∧ A' ⊆ A ∧ B' ⊆ B ∧ a ∈ A' ∧ b ∈ B' ∧
      φ a = b ∧ ContDiffOn ℝ 1 φ A' ∧
      ∀ a' ∈ A', φ a' ∈ B' ∧ F (a', φ a') = F (a, b) ∧
        ∀ b' ∈ B', F (a', b') = F (a, b) → b' = φ a' := by
  have hf : ContDiffAt ℝ 1 F (a, b) :=
    hF.contDiffAt ((hA.prod hB).mem_nhds ⟨ha, hb⟩)
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let φ := hf.implicitFunction hone hinv
  have hφ : φ a = b := hf.implicitFunction_apply_self hone hinv
  have hcd : ContDiffAt ℝ 1 φ a := hf.contDiffAt_implicitFunction hone hinv
  have heq : ∀ᶠ z in 𝓝 (a, b), F z = F (a, b) ↔ φ z.1 = z.2 :=
    hf.eventually_apply_eq_iff_implicitFunction hone hinv
  have hdom : A ×ˢ B ∈ 𝓝 (a, b) := (hA.prod hB).mem_nhds ⟨ha, hb⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (heq.and hdom)
  let B' := Metric.ball b r
  have hb' : b ∈ B' := Metric.mem_ball_self hr
  have hBsub : B' ⊆ B := by
    intro b' hb'
    have hdist : dist (a, b') (a, b) < r := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist b' b)]
      exact hb'
    exact (hball hdist).2.2
  obtain ⟨U, hU, hcdU⟩ := hcd.contDiffOn (le_refl 1) (by norm_num)
  have hφB : φ ⁻¹' B' ∈ 𝓝 a := by
    apply hcd.continuousAt.preimage_mem_nhds
    rw [hφ]
    exact Metric.ball_mem_nhds b hr
  have hsmall : U ∩ A ∩ Metric.ball a r ∩ φ ⁻¹' B' ∈ 𝓝 a :=
    inter_mem (inter_mem (inter_mem hU (hA.mem_nhds ha)) (Metric.ball_mem_nhds a hr)) hφB
  obtain ⟨A', hAsub, hAo, ha'⟩ := mem_nhds_iff.mp hsmall
  refine ⟨A', B', φ, hAo, Metric.isOpen_ball, fun a' ha' => (hAsub ha').1.1.2,
    hBsub, ha', hb', hφ, hcdU.mono (fun a' ha' => (hAsub ha').1.1.1), ?_⟩
  intro a' ha'
  have hsmall' := hAsub ha'
  have haq : dist a' a < r := hsmall'.1.2
  have hφq : φ a' ∈ B' := hsmall'.2
  refine ⟨hφq, ?_, ?_⟩
  · have hdist : dist (a', φ a') (a, b) < r := by
      rw [Prod.dist_eq]
      exact max_lt haq hφq
    exact (hball hdist).1.mpr rfl
  · intro b' hbq hFq
    have hdist : dist (a', b') (a, b) < r := by
      rw [Prod.dist_eq]
      exact max_lt haq hbq
    exact ((hball hdist).1.mp hFq).symm

end Kreps.ClassicDemandTheory
