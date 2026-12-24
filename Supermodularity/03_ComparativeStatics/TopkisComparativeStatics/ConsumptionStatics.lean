/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSelections
import TopkisSupermodularFunctions.SupermodularExamples

/-!
# Comparative statics of systems of complementary products

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 80-82: Examples 2.8.2-2.8.4 and
Corollaries 2.8.1-2.8.3, on the consumption models of Examples 2.1.1-2.1.3. Optimal consumption
levels increase with the given levels of the other products, decrease with prices, and increase with
the set of available products.

The set of products is any type `ι`, finite only where a sum over the products is taken or where
supermodularity is derived from increasing differences.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Given consumption levels: Corollary 2.8.1 -/

/-- The pairs of parts of the vectors in a sublattice form a sublattice. -/
theorem consumption_isSublattice_pairs {ι : Type*} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (I : Set ι) :
    IsSublattice {q : (I → ℝ) × (↥Iᶜ → ℝ) | joinCoords I q.1 q.2 ∈ X} := by
  constructor
  · intro p hp q hq
    rw [Set.mem_ofPred_eq, Prod.fst_sup, Prod.snd_sup, joinCoords_sup]
    exact hX.supClosed hp hq
  · intro p hp q hq
    rw [Set.mem_ofPred_eq, Prod.fst_inf, Prod.snd_inf, joinCoords_inf]
    exact hX.infClosed hp hq

/-- A supermodular function is supermodular in the two parts of the vector. -/
theorem consumption_supermodular_pairs {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hf : SupermodularOn f X) (I : Set ι) :
    SupermodularOn (fun q : (I → ℝ) × (↥Iᶜ → ℝ) => f (joinCoords I q.1 q.2))
      {q | joinCoords I q.1 q.2 ∈ X} := by
  intro p hp q hq
  have h := hf hp hq
  rwa [← joinCoords_sup, ← joinCoords_inf] at h

/-- Joining two parts is continuous in the first part. -/
theorem consumption_continuous_joinCoords {ι : Type*} (I : Set ι) (y : ↥Iᶜ → ℝ) :
    Continuous fun a : I → ℝ => joinCoords I a y := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ I
  · simpa [joinCoords, h] using continuous_apply (⟨i, h⟩ : I)
  · simpa [joinCoords, h] using continuous_const

/-- If `X` is compact, so are the feasible sets of Example 2.1.1. -/
theorem consumption_isCompact_partialChoices {ι : Type*} {X : Set (ι → ℝ)} (hc : IsCompact X)
    (I : Set ι) (y : ↥Iᶜ → ℝ) : IsCompact (partialChoices X I y) := by
  have hproj : ∀ J : Set ι, Continuous (coordProj J) :=
    fun J => continuous_pi fun i => continuous_apply (i : ι)
  have h1 : IsCompact (X ∩ {x | coordProj Iᶜ x = y}) :=
    hc.inter_right (isClosed_eq (hproj Iᶜ) continuous_const)
  have h2 : partialChoices X I y = coordProj I '' (X ∩ {x | coordProj Iᶜ x = y}) := by
    ext a
    constructor
    · exact fun ha => ⟨_, ⟨ha, coordProj_compl_joinCoords I a y⟩, coordProj_joinCoords I a y⟩
    · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
      rw [partialChoices, Set.mem_ofPred_eq, joinCoords_coordProj]
      exact hx
  rw [h2]
  exact h1.image (hproj I)

/-- **Corollary 2.8.1**, first statement (Topkis, p. 81). If `f` is supermodular on a sublattice `X`
of `ℝⁿ`, the set of optimal consumption levels of the products in `I` is increasing in the given
levels of the other products, where it is nonempty. The book takes `I` nonempty and different from
the set of all products; this is not needed. -/
theorem corollary_2_8_1 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hf : SupermodularOn f X) (I : Set ι) :
    IncreasingCorrOn (optimalSolutions (fun a y => f (joinCoords I a y)) (partialChoices X I))
      {y | (optimalSolutions (fun a y => f (joinCoords I a y)) (partialChoices X I) y).Nonempty} :=
  theorem_2_8_2 (f := fun a y => f (joinCoords I a y)) (consumption_isSublattice_pairs hX I)
    (consumption_supermodular_pairs hf I)

/-- **Corollary 2.8.1**, second statement (Topkis, p. 81). If moreover `X` is compact and `f` is
upper semicontinuous on `X`, then for all given levels in the projection of `X` there are a greatest
and a least optimal vector of consumption levels of the products in `I`, and both are increasing in
the given levels. -/
theorem corollary_2_8_1_selections {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hf : SupermodularOn f X) (hc : IsCompact X)
    (husc : UpperSemicontinuousOn f X) (I : Set ι) :
    IncreasingExtremes (optimalSolutions (fun a y => f (joinCoords I a y)) (partialChoices X I))
      (coordProj Iᶜ '' X) := by
  have h := (theorem_2_8_3_a_compact_sublattice (f := fun a y => f (joinCoords I a y))
    (consumption_isSublattice_pairs hX I) (consumption_supermodular_pairs hf I)
    (fun y => consumption_isCompact_partialChoices hc I y)
    fun y => husc.comp (consumption_continuous_joinCoords I y).continuousOn fun a ha => ha).2
  have hset : {y | (sectionAt {q : (I → ℝ) × (↥Iᶜ → ℝ) | joinCoords I q.1 q.2 ∈ X} y).Nonempty} =
      coordProj Iᶜ '' X := Set.ext fun y => partialChoices_nonempty_iff
  rw [hset] at h
  exact h

/-- **Example 2.8.2** (Topkis, pp. 80-81). In a system of complementary products, where the utility
`f` has increasing differences in the consumption levels on a product of sets of real numbers, the
optimal levels of the products in any set `I` increase with the given levels of the others. -/
theorem example_2_8_2 {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {A : ι → Set ℝ}
    (hf : IncreasingDiffPiOn f (Set.univ.pi A)) (I : Set ι) :
    IncreasingCorrOn
      (optimalSolutions (fun a y => f (joinCoords I a y)) (partialChoices (Set.univ.pi A) I))
      {y | (optimalSolutions (fun a y => f (joinCoords I a y))
        (partialChoices (Set.univ.pi A) I) y).Nonempty} :=
  corollary_2_8_1 (isSublattice_box fun i => example_2_2_5_a (A i))
    (corollary_2_6_1_box.2 hf) I

/-! ### Prices: Corollary 2.8.2 -/

/-- The net value `f x - p · x` is supermodular in `x`. -/
theorem consumption_netUtility_supermodular {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} (hf : SupermodularOn f X) (p : ι → ℝ) :
    SupermodularOn (fun x => netUtility f x p) X :=
  hf.sub (valuationOn_linear p X).2

/-- The net value `f x - p · x` has decreasing differences in `(x, p)`, for every `f`. -/
theorem consumption_netUtility_decreasingDiff {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (S : Set ((ι → ℝ) × (ι → ℝ))) : DecreasingDiffOn (netUtility f) S := by
  intro x y p q hxy hpq _ _ _ _
  have h : ∑ i, (q i - p i) * x i ≤ ∑ i, (q i - p i) * y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (sub_nonneg.2 (hpq i))
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  simp only [netUtility]
  linarith

/-- **Corollary 2.8.2**, first statement (Topkis, p. 81). If `f` is supermodular on a sublattice `X`
of `ℝⁿ`, the set of maximizers of `f x - p · x` over `X` is decreasing in the price vector `p`,
where it is nonempty. -/
theorem corollary_2_8_2 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hf : SupermodularOn f X) :
    DecreasingCorrOn (optimalSolutions (netUtility f) fun _ => X)
      {p | (optimalSolutions (netUtility f) (fun _ => X) p).Nonempty} := by
  have h := theorem_2_8_1_decreasing (D := Set.univ) (S := fun _ : ι → ℝ => X)
    (fun _ _ _ _ _ => inducedLE_self_iff.2 hX) (fun _ _ => Set.Subset.rfl)
    (fun p _ => consumption_netUtility_supermodular hf p)
    (consumption_netUtility_decreasingDiff f _)
  exact fun p hp q hq hpq => h ⟨Set.mem_univ p, hp⟩ ⟨Set.mem_univ q, hq⟩ hpq

/-- **Corollary 2.8.2**, second statement (Topkis, p. 81). If moreover `X` is nonempty and compact
and `f` is upper semicontinuous on `X`, then for every price vector there are a greatest and a least
maximizer, and both are decreasing in the price vector. -/
theorem corollary_2_8_2_selections {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hf : SupermodularOn f X) (hc : IsCompact X) (hne : X.Nonempty)
    (husc : UpperSemicontinuousOn f X) :
    DecreasingExtremes (optimalSolutions (netUtility f) fun _ => X) Set.univ := by
  refine theorem_2_8_3_a_compact_decreasing (fun _ _ _ _ _ => inducedLE_self_iff.2 hX)
    (fun _ _ => Set.Subset.rfl) (fun p _ => consumption_netUtility_supermodular hf p)
    (consumption_netUtility_decreasingDiff f _) (fun _ _ => hne) (fun _ _ => hc) fun p _ => ?_
  have h1 : Continuous fun x : ι → ℝ => -∑ i, p i * x i := by fun_prop
  have h2 := husc.add h1.continuousOn.upperSemicontinuousOn
  simpa only [netUtility, sub_eq_add_neg] using h2

/-- **Example 2.8.3** (Topkis, p. 81): when the price of one product `i` rises, the greatest and the
least optimal consumption levels of all products fall. -/
theorem example_2_8_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} (hX : IsSublattice X) (hf : SupermodularOn f X) {p : ι → ℝ} {i : ι} {r : ℝ}
    (hr : p i ≤ r) {x y : ι → ℝ} :
    (IsGreatest (optimalSolutions (netUtility f) (fun _ => X) p) x →
      IsGreatest (optimalSolutions (netUtility f) (fun _ => X) (Function.update p i r)) y →
      y ≤ x) ∧
    (IsLeast (optimalSolutions (netUtility f) (fun _ => X) p) x →
      IsLeast (optimalSolutions (netUtility f) (fun _ => X) (Function.update p i r)) y →
      y ≤ x) := by
  have hle : p ≤ Function.update p i r := le_update_self_iff.2 hr
  exact ⟨fun h1 h2 => extremes_greatest_le (corollary_2_8_2 hX hf ⟨x, h1.1⟩ ⟨y, h2.1⟩ hle) h2 h1,
    fun h1 h2 => extremes_least_le (corollary_2_8_2 hX hf ⟨x, h1.1⟩ ⟨y, h2.1⟩ hle) h2 h1⟩

/-! ### Available products: Corollary 2.8.3 -/

/-- If `X` is compact, so are the feasible sets of Example 2.1.3. -/
theorem consumption_isCompact_availableChoices {ι : Type*} {X : Set (ι → ℝ)} (hc : IsCompact X)
    (I : Set ι) : IsCompact (availableChoices X I) := by
  have h : availableChoices X I = X ∩ ⋂ i ∈ Iᶜ, {x | x i = 0} := by
    ext x
    simp [availableChoices]
  rw [h]
  exact hc.inter_right (isClosed_biInter fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const)

/-- **Corollary 2.8.3**, first statement (Topkis, p. 82). If `X` is a sublattice of `ℝⁿ` of
nonnegative vectors and `f` is supermodular on `X`, the set of optimal consumption vectors when only
the products in `I` are available is increasing in `I`, where it is nonempty. -/
theorem corollary_2_8_3 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X) :
    IncreasingCorrOn (optimalSolutions (fun x _ => f x) (availableChoices X))
      {I | (optimalSolutions (fun x _ => f x) (availableChoices X) I).Nonempty} :=
  theorem_2_8_2 (f := fun x (_ : Set ι) => f x) (example_2_7_3_sublattice hX hnn)
    fun _ hp _ hq => hf hp.1 hq.1

/-- **Corollary 2.8.3**, second statement (Topkis, p. 82). If moreover `0 ∈ X`, `X` is compact and
`f` is upper semicontinuous on `X`, then for every set `I` of available products there are a
greatest and a least optimal consumption vector, and both are increasing in `I`. -/
theorem corollary_2_8_3_selections {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X)
    (hc : IsCompact X) (husc : UpperSemicontinuousOn f X) :
    IncreasingExtremes (optimalSolutions (fun x _ => f x) (availableChoices X)) Set.univ :=
  extremes_of_compact ((corollary_2_8_3 hX hnn hf).mono fun _ hI => hI.2)
    (fun I _ => availableChoices_nonempty h0 I)
    (fun I _ => consumption_isCompact_availableChoices hc I)
    fun _ _ => husc.mono fun _ hx => hx.1

/-- **Example 2.8.4** (Topkis, p. 82): when a new product `i` is introduced into the market, the
greatest and the least optimal consumption levels of all products rise. -/
theorem example_2_8_4 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X) {I : Set ι} {i : ι} {x y : ι → ℝ} :
    (IsGreatest (optimalSolutions (fun x _ => f x) (availableChoices X) I) x →
      IsGreatest (optimalSolutions (fun x _ => f x) (availableChoices X) (insert i I)) y →
      x ≤ y) ∧
    (IsLeast (optimalSolutions (fun x _ => f x) (availableChoices X) I) x →
      IsLeast (optimalSolutions (fun x _ => f x) (availableChoices X) (insert i I)) y →
      x ≤ y) := by
  have hle : I ≤ insert i I := Set.subset_insert i I
  exact ⟨fun h1 h2 =>
      extremes_greatest_le (corollary_2_8_3 hX hnn hf ⟨x, h1.1⟩ ⟨y, h2.1⟩ hle) h1 h2,
    fun h1 h2 => extremes_least_le (corollary_2_8_3 hX hnn hf ⟨x, h1.1⟩ ⟨y, h2.1⟩ hle) h1 h2⟩

end Topkis.ComparativeStatics
