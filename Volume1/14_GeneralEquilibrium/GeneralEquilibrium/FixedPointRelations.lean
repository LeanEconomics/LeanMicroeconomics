/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Appendix8

/-!
# Brouwer as the singleton case of Kakutani

Kreps I, Appendix 8, pp. 535–536. This exports the reverse relationship using the
fully proved local Kakutani theorem. The final statement accepts a continuous self-map
of the exact compact convex subtype, as in Proposition A8.2.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A continuous ambient self-map gives a singleton correspondence satisfying all
Kakutani hypotheses, so its fixed point follows directly from that theorem. -/
theorem brouwer_from_singleton_kakutani {k : ℕ} {S : Set (Fin k → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    {f : (Fin k → ℝ) → Fin k → ℝ} (hf : ContinuousOn f S) (hm : Set.MapsTo f S S) :
    ∃ x ∈ S, f x = x := by
  have hu : UpperSemicontinuousCorrespondence S (fun x => {f x}) := by
    intro xs ys x y hxs hx hys hxl hyl
    have heq : ys = fun n => f (xs n) := funext fun n => Set.mem_singleton_iff.mp (hys n)
    rw [heq] at hyl
    have hfl := (hf x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxl, Eventually.of_forall hxs⟩)
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hyl hfl)
  obtain ⟨x, hx, hfix⟩ := proposition_A8_3 hne hc hv hu
    (fun x _ => Set.singleton_nonempty (f x)) (fun x _ => convex_singleton (f x))
    (fun x hx y hy => Set.mem_singleton_iff.mp hy ▸ hm hx)
  exact ⟨x, hx, (Set.mem_singleton_iff.mp hfix).symm⟩

/-- The source's exact subtype version of Brouwer is a corollary of Kakutani. -/
theorem brouwer_subtype_from_kakutani {k : ℕ} {S : Set (Fin k → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    {f : S → S} (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let g : (Fin k → ℝ) → Fin k → ℝ := fun x =>
    if hx : x ∈ S then (f ⟨x, hx⟩ : Fin k → ℝ) else x
  have hg : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp hf using 1
    ext x
    simp only [Set.domRestrict, Function.comp_apply, g, dite_eq_left x.property]
  have hmap : Set.MapsTo g S S := by
    intro x hx
    simpa only [g, dite_eq_left hx] using (f ⟨x, hx⟩).property
  obtain ⟨x, hx, heq⟩ := brouwer_from_singleton_kakutani hne hc hv hg hmap
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  simpa only [g, dite_eq_left hx] using heq

end Kreps.GeneralEquilibrium
