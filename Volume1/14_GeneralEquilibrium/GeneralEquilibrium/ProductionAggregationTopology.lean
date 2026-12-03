/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Consumer.IndirectUtility

/-!
# Finite aggregation of correspondences

Local copy from Chapter 13, CorrespondenceAggregation.lean, at commit
56b88880da7dbd3f63473c45e5674ce0a554405. Imports and namespace adapted.

The topology needed for Proposition 13.6 and Problem 13.5. Finite products preserve
the sequential closed-graph property and local compact bounds. A continuous image
preserves the former property when the preimage correspondence has a local compact bound;
this compactness hypothesis is essential and is not inferred from a closed graph alone.
-/

namespace Kreps.GeneralEquilibrium

open Consumer Filter
open scoped Topology

/-- Finite products preserve sequential upper semicontinuity. -/
theorem sequentialUpper_pi {P ι X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : ι → P → Set X) (hA : ∀ i, SequentialUpper (A i)) :
    SequentialUpper (fun p => {x : ι → X | ∀ i, x i ∈ A i p}) := by
  intro p x p₀ x₀ hp hx hm i
  exact hA i p (fun n => x n i) p₀ (x₀ i) hp ((tendsto_pi_nhds.mp hx) i)
    (fun n => hm n i)

/-- A finite family of locally compact-bounded correspondences has a product bound. -/
theorem localCompactBound_pi {P ι X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [Finite ι] (A : ι → P → Set X) (hA : ∀ i, LocalCompactBound (A i)) :
    LocalCompactBound (fun p => {x : ι → X | ∀ i, x i ∈ A i p}) := by
  intro p
  choose K hK hlocal using fun i => hA i p
  refine ⟨{x : ι → X | ∀ i, x i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hlocal] with q hq x hx i
  exact hq i (hx i)

/-- Continuous images preserve local compact bounds. -/
theorem localCompactBound_image {P X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace Y] {A : P → Set X}
    (hA : LocalCompactBound A) {f : X → Y} (hf : Continuous f) :
    LocalCompactBound (fun p => f '' A p) := by
  intro p
  obtain ⟨K, hK, hlocal⟩ := hA p
  refine ⟨f '' K, hK.image hf, ?_⟩
  filter_upwards [hlocal] with q hq
  exact Set.image_mono hq

/-- The compact-preimage argument for upper semicontinuity of an aggregate. -/
theorem sequentialUpper_image {P X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    {A : P → Set X} (hA : SequentialUpper A) (hB : LocalCompactBound A)
    {f : X → Y} (hf : Continuous f) : SequentialUpper (fun p => f '' A p) := by
  intro p y p₀ y₀ hp hy hm
  choose x hx hxy using hm
  obtain ⟨K, hK, hlocal⟩ := hB p₀
  have hev : ∀ᶠ n in atTop, x n ∈ K := by
    filter_upwards [hp hlocal] with n hn
    exact hn (hx n)
  obtain ⟨x₀, _, ns, hns, hlim⟩ := hK.tendsto_subseq' hev.frequently
  have hx₀ : x₀ ∈ A p₀ := hA (fun n => p (ns n)) (fun n => x (ns n)) p₀ x₀
    (hp.comp hns.tendsto_atTop) hlim (fun n => hx (ns n))
  refine ⟨x₀, hx₀, ?_⟩
  have hfx := hf.continuousAt.tendsto.comp hlim
  have hfy : Tendsto (fun n => f (x (ns n))) atTop (𝓝 y₀) := by
    simpa only [Function.comp_def, hxy] using hy.comp hns.tendsto_atTop
  exact tendsto_nhds_unique hfx hfy

/-- Adding the current parameter to a correspondence preserves its closed graph. -/
theorem sequentialUpper_parameterGraph {P X : Type*} [TopologicalSpace P] [T2Space P]
    [TopologicalSpace X] {A : P → Set X} (hA : SequentialUpper A) :
    SequentialUpper (fun p => {q : P × X | q.1 = p ∧ q.2 ∈ A p}) := by
  intro p q p₀ q₀ hp hq hm
  have hfirst : q₀.1 = p₀ := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hq)
    (by simpa only [Function.comp_def, show (fun n => (q n).1) = p from
      funext fun n => (hm n).1] using hp)
  exact ⟨hfirst, hA p (fun n => (q n).2) p₀ q₀.2 hp
    (continuous_snd.continuousAt.tendsto.comp hq) (fun n => (hm n).2)⟩

/-- A compact neighborhood of the parameter and a local compact bound give a compact
bound for the parameterized graph. -/
theorem localCompactBound_parameterGraph {P X : Type*} [TopologicalSpace P]
    [WeaklyLocallyCompactSpace P] [TopologicalSpace X] {A : P → Set X}
    (hA : LocalCompactBound A) :
    LocalCompactBound (fun p => {q : P × X | q.1 = p ∧ q.2 ∈ A p}) := by
  intro p
  obtain ⟨C, hC, hCp⟩ := exists_compact_mem_nhds p
  obtain ⟨K, hK, hlocal⟩ := hA p
  refine ⟨C ×ˢ K, hC.prod hK, ?_⟩
  filter_upwards [hCp, hlocal] with q hq hlocal z hz
  exact ⟨hz.1.symm ▸ hq, hlocal hz.2⟩

end Kreps.GeneralEquilibrium
