/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.TrajectoryOptimality
import DynamicChoice.SignedBellman

/-!
# Pasting history-dependent strategies

Kreps I, Appendix 6, pp. 493–495. Conditional trajectory laws depend only on
transitions at histories extending the conditioning prefix. This locality property
is the measure-theoretic foundation for pasting continuation strategies after an observation.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder MeasurableEquiv

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, MeasurableSingletonClass (X n)]

omit [∀ n, MeasurableSingletonClass (X n)] in
/-- The one-period extended-history law depends only on the current transition measure. -/
theorem partialTrajectory_one_step_congr (κ η : HistoryTransition X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (t : ℕ)
    (h : PartialHistory X t) (he : κ t h = η t h) :
    Kernel.partialTraj κ t (t + 1) h = Kernel.partialTraj η t (t + 1) h := by
  rw [Kernel.partialTraj_succ_self, Kernel.partialTraj_succ_self,
    Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop)]
  congr 1
  rw [Kernel.prod_apply, Kernel.prod_apply,
    Kernel.map_apply _ (piSingleton t).measurable,
    Kernel.map_apply _ (piSingleton t).measurable, he]

/-- Every finite continuation remains in the cone of histories extending its initial prefix. -/
theorem partialTrajectory_support (κ : HistoryTransition X) [∀ n, IsMarkovKernel (κ n)]
    {a b : ℕ} (hab : a ≤ b) (h : PartialHistory X a) :
    ∀ᵐ k ∂Kernel.partialTraj κ a b h, frestrictLe₂ hab k = h := by
  have hm : (Kernel.partialTraj κ a b h).map (frestrictLe₂ hab) = Measure.dirac h := by
    rw [Kernel.partialTraj_map_frestrictLe₂_apply, Kernel.partialTraj_self, Kernel.id_apply]
  apply ae_of_ae_map (μ := Kernel.partialTraj κ a b h) (p := fun k => k = h)
    (measurable_frestrictLe₂ hab).aemeasurable
  rw [hm]
  simpa only [Filter.EventuallyEq, Function.const_apply, id_eq] using (ae_eq_dirac (a := h) id)

/-- Agreement on every extension of a prefix determines all of its finite continuation laws. -/
theorem partialTrajectory_congr_on_extensions (κ η : HistoryTransition X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (a : ℕ)
    (h : PartialHistory X a)
    (he : ∀ n (han : a ≤ n) (k : PartialHistory X n), frestrictLe₂ han k = h → κ n k = η n k)
    (b : ℕ) : Kernel.partialTraj κ a b h = Kernel.partialTraj η a b h := by
  by_cases hba : b ≤ a
  · rw [Kernel.partialTraj_le hba, Kernel.partialTraj_le hba]
  · have hab : a ≤ b := le_of_not_ge hba
    clear hba
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ n han ih =>
        rw [Kernel.partialTraj_succ_eq_comp han, Kernel.partialTraj_succ_eq_comp han,
          Kernel.comp_apply, Kernel.comp_apply, ih]
        apply Measure.bind_congr_right
        filter_upwards [partialTrajectory_support η han h] with k hk
        exact partialTrajectory_one_step_congr κ η n k (he n han k hk)

/-- Agreement on extensions determines the entire conditional infinite-history law. -/
theorem conditionalPathLaw_congr_on_extensions (κ η : HistoryTransition X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (a : ℕ)
    (h : PartialHistory X a)
    (he : ∀ n (han : a ≤ n) (k : PartialHistory X n), frestrictLe₂ han k = h → κ n k = η n k) :
    conditionalPathLaw κ a h = conditionalPathLaw η a h := by
  have hf : (fun b => Kernel.partialTraj κ a b h) = fun b => Kernel.partialTraj η a b h :=
    funext (partialTrajectory_congr_on_extensions κ η a h he)
  have hp := Kernel.isProjectiveLimit_trajFun κ a h
  rw [hf] at hp
  exact hp.unique (Kernel.isProjectiveLimit_trajFun η a h)

end Kreps.DynamicChoice
