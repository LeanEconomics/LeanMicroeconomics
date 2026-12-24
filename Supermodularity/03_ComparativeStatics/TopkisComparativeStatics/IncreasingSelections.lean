/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisSupermodularFunctions.Algebra

/-!
# Increasing optimal selections and the LeChatelier principle

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 77-78 and 82: Theorem 2.8.3 and
Example 2.8.1, and the version of Theorem 2.8.3 under the ordinal conditions of Theorem 2.8.6.

* `IncreasingExtremes M D`: on `D`, the values of `M` are nonempty sublattices with a greatest and a
  least element, and both elements increase with the parameter. `DecreasingExtremes` is the
  decreasing form. These are conclusions of theorems, never hypotheses.
* `extremes_of_finite`, `extremes_of_compact` and their variants derive them from any result that
  the sets of optimal solutions are increasing.

The compact case is for a lattice whose topology has closed rays `Set.Ici a` and `Set.Iic a`; the
space `ι → ℝ` and products of such spaces are examples.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The values of `M` on `D` are nonempty sublattices with a greatest and a least element, and these
are increasing functions of the parameter: the conclusion of Theorem 2.8.3(a) (Topkis, p. 77). -/
structure IncreasingExtremes {α τ} [Lattice α] [Preorder τ] (M : τ → Set α) (D : Set τ) : Prop where
  nonempty : ∀ t ∈ D, (M t).Nonempty
  isSublattice : ∀ t ∈ D, IsSublattice (M t)
  exists_isGreatest : ∀ t ∈ D, ∃ g, IsGreatest (M t) g
  exists_isLeast : ∀ t ∈ D, ∃ l, IsLeast (M t) l
  monotone_greatest : ∀ x : τ → α, (∀ t ∈ D, IsGreatest (M t) (x t)) → MonotoneOn x D
  monotone_least : ∀ x : τ → α, (∀ t ∈ D, IsLeast (M t) (x t)) → MonotoneOn x D

/-- The decreasing form of `IncreasingExtremes`. -/
structure DecreasingExtremes {α τ} [Lattice α] [Preorder τ] (M : τ → Set α) (D : Set τ) : Prop where
  nonempty : ∀ t ∈ D, (M t).Nonempty
  isSublattice : ∀ t ∈ D, IsSublattice (M t)
  exists_isGreatest : ∀ t ∈ D, ∃ g, IsGreatest (M t) g
  exists_isLeast : ∀ t ∈ D, ∃ l, IsLeast (M t) l
  antitone_greatest : ∀ x : τ → α, (∀ t ∈ D, IsGreatest (M t) (x t)) → AntitoneOn x D
  antitone_least : ∀ x : τ → α, (∀ t ∈ D, IsLeast (M t) (x t)) → AntitoneOn x D

/-- Greatest elements of two sets are ordered as the sets. -/
theorem extremes_greatest_le {α : Type*} [Lattice α] {A B : Set α} (h : InducedLE A B) {a b : α}
    (ha : IsGreatest A a) (hb : IsGreatest B b) : a ≤ b :=
  le_sup_left.trans (hb.2 (h ha.1 hb.1).2)

/-- Least elements of two sets are ordered as the sets. -/
theorem extremes_least_le {α : Type*} [Lattice α] {A B : Set α} (h : InducedLE A B) {a b : α}
    (ha : IsLeast A a) (hb : IsLeast B b) : a ≤ b :=
  (ha.2 (h ha.1 hb.1).1).trans inf_le_right

/-- An increasing correspondence with nonempty subcomplete values has increasing greatest and least
elements. -/
theorem extremes_of_subcomplete {α τ : Type*} [Lattice α] [Preorder τ] {M : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn M D) (hne : ∀ t ∈ D, (M t).Nonempty)
    (hc : ∀ t ∈ D, IsSubcomplete (M t)) : IncreasingExtremes M D where
  nonempty := hne
  isSublattice := fun t ht => (hc t ht).isSublattice
  exists_isGreatest := fun t ht => (hc t ht).exists_isGreatest (hne t ht)
  exists_isLeast := fun t ht => (hc t ht).exists_isLeast (hne t ht)
  monotone_greatest := fun _ hx s hs t ht hst =>
    extremes_greatest_le (h hs ht hst) (hx s hs) (hx t ht)
  monotone_least := fun _ hx s hs t ht hst => extremes_least_le (h hs ht hst) (hx s hs) (hx t ht)

/-- The decreasing form of `extremes_of_subcomplete`. -/
theorem extremes_of_subcomplete_decreasing {α τ : Type*} [Lattice α] [Preorder τ] {M : τ → Set α}
    {D : Set τ} (h : DecreasingCorrOn M D) (hne : ∀ t ∈ D, (M t).Nonempty)
    (hc : ∀ t ∈ D, IsSubcomplete (M t)) : DecreasingExtremes M D where
  nonempty := hne
  isSublattice := fun t ht => (hc t ht).isSublattice
  exists_isGreatest := fun t ht => (hc t ht).exists_isGreatest (hne t ht)
  exists_isLeast := fun t ht => (hc t ht).exists_isLeast (hne t ht)
  antitone_greatest := fun _ hx s hs t ht hst =>
    extremes_greatest_le (h hs ht hst) (hx t ht) (hx s hs)
  antitone_least := fun _ hx s hs t ht hst => extremes_least_le (h hs ht hst) (hx t ht) (hx s hs)

/-! ### Existence of maximizers, with values in a chain -/

/-- A function with values in a chain has a maximizer on a nonempty finite set. -/
theorem extremes_argmax_nonempty_finite {α β : Type*} [LinearOrder β] {f : α → β} {S : Set α}
    (hfin : S.Finite) (hne : S.Nonempty) : (argmaxOn f S).Nonempty := by
  obtain ⟨x, hx, h⟩ := hfin.exists_maximalFor f S hne
  exact ⟨x, hx, fun y hy => (le_total (f y) (f x)).elim id fun h' => h hy h'⟩

/-- The maximizers of an upper semicontinuous function on a nonempty compact set form a nonempty
compact set. -/
theorem extremes_argmax_compact {α β : Type*} [TopologicalSpace α] [LinearOrder β] {f : α → β}
    {S : Set α} (hc : IsCompact S) (hne : S.Nonempty) (husc : UpperSemicontinuousOn f S) :
    (argmaxOn f S).Nonempty ∧ IsCompact (argmaxOn f S) := by
  obtain ⟨x, hx, hmax⟩ := husc.exists_isMaxOn hne hc
  have heq : argmaxOn f S = S ∩ f ⁻¹' Set.Ici (f x) := Set.ext fun y =>
    ⟨fun hy => ⟨hy.1, hy.2 x hx⟩, fun hy => ⟨hy.1, fun z hz => (hmax hz).trans hy.2⟩⟩
  refine ⟨⟨x, hx, fun y hy => hmax hy⟩, ?_⟩
  rw [heq]
  exact husc.isCompact_inter_preimage_Ici hc _

/-- If the sets of optimal solutions are increasing and the feasible sets are nonempty and finite,
the greatest and the least optimal solutions exist and are increasing. -/
theorem extremes_of_finite {α τ β : Type*} [Lattice α] [Preorder τ] [LinearOrder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn (optimalSolutions f S) (solvableSet f S D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hfin : ∀ t ∈ D, (S t).Finite) :
    IncreasingExtremes (optimalSolutions f S) D := by
  have h' := problems_increasing_solvable_iff.1 h
  exact extremes_of_subcomplete h'
    (fun t ht => extremes_argmax_nonempty_finite (hfin t ht) (hne t ht))
    fun t ht => claim_2_3_finite_subcomplete (h'.isSublattice ht)
      ((hfin t ht).subset maximizers_subset)

/-- The decreasing form of `extremes_of_finite`. -/
theorem extremes_of_finite_decreasing {α τ β : Type*} [Lattice α] [Preorder τ] [LinearOrder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ}
    (h : DecreasingCorrOn (optimalSolutions f S) (solvableSet f S D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hfin : ∀ t ∈ D, (S t).Finite) :
    DecreasingExtremes (optimalSolutions f S) D := by
  have hne' : ∀ t ∈ D, (optimalSolutions f S t).Nonempty :=
    fun t ht => extremes_argmax_nonempty_finite (hfin t ht) (hne t ht)
  have h' : DecreasingCorrOn (optimalSolutions f S) D :=
    fun s hs t ht hst => h ⟨hs, hne' s hs⟩ ⟨ht, hne' t ht⟩ hst
  exact extremes_of_subcomplete_decreasing h' hne' fun t ht =>
    claim_2_3_finite_subcomplete (inducedLE_self_iff.1 (h' ht ht le_rfl))
      ((hfin t ht).subset maximizers_subset)

/-- If the sets of optimal solutions are increasing, the feasible sets are nonempty and compact, and
the objective function is upper semicontinuous on each of them, the greatest and the least optimal
solutions exist and are increasing. -/
theorem extremes_of_compact {α τ β : Type*} [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] [Preorder τ] [LinearOrder β] {f : α → τ → β} {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn (optimalSolutions f S) (solvableSet f S D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hc : ∀ t ∈ D, IsCompact (S t))
    (husc : ∀ t ∈ D, UpperSemicontinuousOn (fun x => f x t) (S t)) :
    IncreasingExtremes (optimalSolutions f S) D := by
  have h' := problems_increasing_solvable_iff.1 h
  have key := fun t ht => extremes_argmax_compact (hc t ht) (hne t ht) (husc t ht)
  exact extremes_of_subcomplete h' (fun t ht => (key t ht).1)
    fun t ht => topology_isSubcomplete_of_isCompact (h'.isSublattice ht) (key t ht).2

/-- The decreasing form of `extremes_of_compact`. -/
theorem extremes_of_compact_decreasing {α τ β : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] [LinearOrder β] {f : α → τ → β}
    {S : τ → Set α} {D : Set τ}
    (h : DecreasingCorrOn (optimalSolutions f S) (solvableSet f S D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hc : ∀ t ∈ D, IsCompact (S t))
    (husc : ∀ t ∈ D, UpperSemicontinuousOn (fun x => f x t) (S t)) :
    DecreasingExtremes (optimalSolutions f S) D := by
  have key := fun t ht => extremes_argmax_compact (hc t ht) (hne t ht) (husc t ht)
  have h' : DecreasingCorrOn (optimalSolutions f S) D :=
    fun s hs t ht hst => h ⟨hs, (key s hs).1⟩ ⟨ht, (key t ht).1⟩ hst
  exact extremes_of_subcomplete_decreasing h' (fun t ht => (key t ht).1) fun t ht =>
    topology_isSubcomplete_of_isCompact (inducedLE_self_iff.1 (h' ht ht le_rfl)) (key t ht).2

/-! ### Theorem 2.8.3(a) -/

/-- **Theorem 2.8.3(a)** under the hypotheses of Theorem 2.8.1, finite case (Topkis, p. 77): if each
`S t` is nonempty and finite, each set of maximizers is a nonempty finite sublattice with a greatest
and a least element, and these are increasing in `t`. -/
theorem theorem_2_8_3_a_finite {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hfin : ∀ t ∈ D, (S t).Finite) :
    (∀ t ∈ D, (optimalSolutions f S t).Finite) ∧ IncreasingExtremes (optimalSolutions f S) D :=
  ⟨fun t ht => (hfin t ht).subset maximizers_subset,
    extremes_of_finite (theorem_2_8_1 hS hX hf hd) hne hfin⟩

/-- **Theorem 2.8.3(a)** under the hypotheses of Theorem 2.8.1, compact case (Topkis, p. 77): if
each `S t` is a nonempty compact set, as in `ℝⁿ`, and `f x t` is upper semicontinuous in `x` on
`S t`, each set of maximizers is a nonempty compact sublattice with a greatest and a least element,
and these are increasing in `t`. -/
theorem theorem_2_8_3_a_compact {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hc : ∀ t ∈ D, IsCompact (S t))
    (husc : ∀ t ∈ D, UpperSemicontinuousOn (fun x => f x t) (S t)) :
    (∀ t ∈ D, IsCompact (optimalSolutions f S t)) ∧
      IncreasingExtremes (optimalSolutions f S) D :=
  ⟨fun t ht => (extremes_argmax_compact (hc t ht) (hne t ht) (husc t ht)).2,
    extremes_of_compact (theorem_2_8_1 hS hX hf hd) hne hc husc⟩

/-- **Theorem 2.8.3(a)** under the hypotheses of Theorem 2.8.2, finite case (Topkis, p. 77). The
parameters are those with a nonempty section. -/
theorem theorem_2_8_3_a_finite_sublattice {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S)
    (hf : SupermodularOn (fun p : α × τ => f p.1 p.2) S)
    (hfin : ∀ t, (sectionAt S t).Finite) :
    (∀ t, (optimalSolutions f (sectionAt S) t).Finite) ∧
      IncreasingExtremes (optimalSolutions f (sectionAt S)) {t | (sectionAt S t).Nonempty} :=
  ⟨fun t => (hfin t).subset maximizers_subset,
    extremes_of_finite ((theorem_2_8_2 hS hf).mono fun _ ht => ht.2) (fun _ ht => ht)
      fun t _ => hfin t⟩

/-- **Theorem 2.8.3(a)** under the hypotheses of Theorem 2.8.2, compact case (Topkis, p. 77). The
parameters are those with a nonempty section. -/
theorem theorem_2_8_3_a_compact_sublattice {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S)
    (hf : SupermodularOn (fun p : α × τ => f p.1 p.2) S)
    (hc : ∀ t, IsCompact (sectionAt S t))
    (husc : ∀ t, UpperSemicontinuousOn (fun x => f x t) (sectionAt S t)) :
    (∀ t, (sectionAt S t).Nonempty → IsCompact (optimalSolutions f (sectionAt S) t)) ∧
      IncreasingExtremes (optimalSolutions f (sectionAt S)) {t | (sectionAt S t).Nonempty} :=
  ⟨fun t ht => (extremes_argmax_compact (hc t) ht (husc t)).2,
    extremes_of_compact ((theorem_2_8_2 hS hf).mono fun _ ht => ht.2) (fun _ ht => ht)
      (fun t _ => hc t) fun t _ => husc t⟩

/-- **Theorem 2.8.3(a)** for decreasing optimal solutions, finite case. -/
theorem theorem_2_8_3_a_finite_decreasing {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : DecreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : DecreasingDiffOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hfin : ∀ t ∈ D, (S t).Finite) :
    DecreasingExtremes (optimalSolutions f S) D :=
  extremes_of_finite_decreasing (theorem_2_8_1_decreasing hS hX hf hd) hne hfin

/-- **Theorem 2.8.3(a)** for decreasing optimal solutions, compact case. -/
theorem theorem_2_8_3_a_compact_decreasing {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : DecreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : DecreasingDiffOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hc : ∀ t ∈ D, IsCompact (S t))
    (husc : ∀ t ∈ D, UpperSemicontinuousOn (fun x => f x t) (S t)) :
    DecreasingExtremes (optimalSolutions f S) D :=
  extremes_of_compact_decreasing (theorem_2_8_1_decreasing hS hX hf hd) hne hc husc

/-- **Theorem 2.8.3(a)** for minimization, finite case: the greatest and the least minimizers of a
submodular function with decreasing differences are increasing. -/
theorem theorem_2_8_3_a_finite_min {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SubmodularOn (fun x => f x t) X) (hd : DecreasingDiffOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hfin : ∀ t ∈ D, (S t).Finite) :
    IncreasingExtremes (minimalSolutions f S) D := by
  rw [problems_minimal_eq]
  exact (theorem_2_8_3_a_finite hS hX hf hd hne hfin).2

/-- **Theorem 2.8.3(a)** for minimization, compact case, with a lower semicontinuous objective
function. -/
theorem theorem_2_8_3_a_compact_min {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SubmodularOn (fun x => f x t) X) (hd : DecreasingDiffOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hc : ∀ t ∈ D, IsCompact (S t))
    (hlsc : ∀ t ∈ D, LowerSemicontinuousOn (fun x => f x t) (S t)) :
    IncreasingExtremes (minimalSolutions f S) D := by
  rw [problems_minimal_eq]
  refine (theorem_2_8_3_a_compact hS hX hf hd hne hc fun t ht x hx y hy => ?_).2
  have h1 := hlsc t ht x hx (-y) (neg_lt.1 hy)
  filter_upwards [h1] with z hz using neg_lt.1 hz

/-- An instance of `IncreasingExtremes` whose values are not all single points: the maximizers of
`x t` over `x ∈ {0, 1}` are `{0, 1}` for `t = 0` and `{1}` for `t = 1`. -/
theorem extremes_increasing_instance :
    IncreasingExtremes (optimalSolutions (fun x t : Fin 2 => (x : ℝ) * (t : ℝ))
      fun _ => Set.univ) Set.univ ∧
    ¬ (optimalSolutions (fun x t : Fin 2 => (x : ℝ) * (t : ℝ)) (fun _ => Set.univ) 0).Subsingleton
    := by
  constructor
  · refine (theorem_2_8_3_a_finite (X := Set.univ)
      (fun _ _ _ _ _ => inducedLE_self_iff.2 isSublattice_univ) (fun _ _ => Set.Subset.rfl)
      (fun t _ => (example_2_6_2_a _ _).1) ?_ (fun _ _ => Set.univ_nonempty)
      fun _ _ => Set.toFinite _).2
    intro x y s t hxy hst _ _ _ _
    have h1 : ((x : ℕ) : ℝ) ≤ (y : ℕ) := by exact_mod_cast hxy
    have h2 : ((s : ℕ) : ℝ) ≤ (t : ℕ) := by exact_mod_cast hst
    dsimp only
    nlinarith
  · intro h
    have h1 := h (x := 0) ⟨Set.mem_univ _, fun y _ => by simp⟩ (y := 1)
      ⟨Set.mem_univ _, fun y _ => by simp⟩
    exact absurd h1 (by decide)

/-- An instance of `DecreasingExtremes` whose values are not all single points: the maximizers of
`-(x t)` over `x ∈ {0, 1}` are `{0, 1}` for `t = 0` and `{0}` for `t = 1`. -/
theorem extremes_decreasing_instance :
    DecreasingExtremes (optimalSolutions (fun x t : Fin 2 => -((x : ℝ) * (t : ℝ)))
      fun _ => Set.univ) Set.univ ∧
    ¬ (optimalSolutions (fun x t : Fin 2 => -((x : ℝ) * (t : ℝ))) (fun _ => Set.univ)
      0).Subsingleton := by
  constructor
  · refine theorem_2_8_3_a_finite_decreasing (X := Set.univ)
      (fun _ _ _ _ _ => inducedLE_self_iff.2 isSublattice_univ) (fun _ _ => Set.Subset.rfl)
      (fun t _ => (example_2_6_2_a _ _).1) ?_ (fun _ _ => Set.univ_nonempty)
      fun _ _ => Set.toFinite _
    intro x y s t hxy hst _ _ _ _
    have h1 : ((x : ℕ) : ℝ) ≤ (y : ℕ) := by exact_mod_cast hxy
    have h2 : ((s : ℕ) : ℝ) ≤ (t : ℕ) := by exact_mod_cast hst
    dsimp only
    nlinarith
  · intro h
    have h1 := h (x := 0) ⟨Set.mem_univ _, fun y _ => by simp⟩ (y := 1)
      ⟨Set.mem_univ _, fun y _ => by simp⟩
    exact absurd h1 (by decide)

/-! ### Theorem 2.8.3(b) -/

/-- From a selection with finitely many values of an increasing correspondence, the suprema over the
lower parameters give an increasing selection. This is Theorem 2.4.4 when only the set of selected
values is known to be finite. -/
theorem extremes_selection_sup {α τ : Type*} [Lattice α] [Preorder τ] {M : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn M D) {x : τ → α} (hfin : (x '' D).Finite) (hx : IsSelectionOn x M D) :
    ∃ y : τ → α, (∀ t ∈ D, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (y t)) ∧
      IsSelectionOn y M D ∧ MonotoneOn y D := by
  classical
  have key : ∀ t, ∃ y, t ∈ D → y ∈ M t ∧ IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) y := by
    intro t
    by_cases ht : t ∈ D
    · have hF : (x '' {s | s ∈ D ∧ s ≤ t}).Finite := hfin.subset (Set.image_mono fun _ hs => hs.1)
      have hxt : x t ∈ hF.toFinset := hF.mem_toFinset.2 ⟨t, ⟨ht, le_rfl⟩, rfl⟩
      have hN : hF.toFinset.Nonempty := ⟨_, hxt⟩
      have hle : x t ≤ hF.toFinset.sup' hN id := Finset.le_sup' (f := id) hxt
      refine ⟨hF.toFinset.sup' hN id, fun _ => ⟨?_, ?_⟩⟩
      · have h1 : hF.toFinset.sup' hN id ⊔ x t ∈ M t := by
          refine Finset.sup'_induction hN id (p := fun a => a ⊔ x t ∈ M t) ?_ ?_
          · intro a ha b hb
            have h2 := (h.isSublattice ht).supClosed ha hb
            rwa [← sup_sup_distrib_right] at h2
          · intro a ha
            obtain ⟨s, hs, rfl⟩ := hF.mem_toFinset.1 ha
            exact (h hs.1 ht hs.2 (hx s hs.1) (hx t ht)).2
        rwa [sup_eq_left.2 hle] at h1
      · refine ⟨fun a ha => Finset.le_sup' (f := id) (hF.mem_toFinset.2 ha), fun b hb => ?_⟩
        exact Finset.sup'_le _ _ fun a ha => hb (hF.mem_toFinset.1 ha)
    · exact ⟨x t, fun h => absurd h ht⟩
  choose y hy using key
  refine ⟨y, fun t ht => (hy t ht).2, fun t ht => (hy t ht).1, fun s hs t ht hst => ?_⟩
  exact (hy s hs).2.2 fun a ha => (hy t ht).2.1 (by
    obtain ⟨r, hr, rfl⟩ := ha
    exact ⟨r, ⟨hr.1, hr.2.trans hst⟩, rfl⟩)

/-- From a selection with finitely many values of an increasing correspondence, the infima over the
higher parameters give an increasing selection. -/
theorem extremes_selection_inf {α τ : Type*} [Lattice α] [Preorder τ] {M : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn M D) {x : τ → α} (hfin : (x '' D).Finite) (hx : IsSelectionOn x M D) :
    ∃ y : τ → α, (∀ t ∈ D, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (y t)) ∧
      IsSelectionOn y M D ∧ MonotoneOn y D := by
  classical
  have key : ∀ t, ∃ y, t ∈ D → y ∈ M t ∧ IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) y := by
    intro t
    by_cases ht : t ∈ D
    · have hF : (x '' {s | s ∈ D ∧ t ≤ s}).Finite := hfin.subset (Set.image_mono fun _ hs => hs.1)
      have hxt : x t ∈ hF.toFinset := hF.mem_toFinset.2 ⟨t, ⟨ht, le_rfl⟩, rfl⟩
      have hN : hF.toFinset.Nonempty := ⟨_, hxt⟩
      have hle : hF.toFinset.inf' hN id ≤ x t := Finset.inf'_le (f := id) hxt
      refine ⟨hF.toFinset.inf' hN id, fun _ => ⟨?_, ?_⟩⟩
      · have h1 : hF.toFinset.inf' hN id ⊓ x t ∈ M t := by
          refine Finset.inf'_induction hN id (p := fun a => a ⊓ x t ∈ M t) ?_ ?_
          · intro a ha b hb
            have h2 := (h.isSublattice ht).infClosed ha hb
            rwa [← inf_inf_distrib_right] at h2
          · intro a ha
            obtain ⟨s, hs, rfl⟩ := hF.mem_toFinset.1 ha
            have h2 := (h ht hs.1 hs.2 (hx t ht) (hx s hs.1)).1
            rwa [inf_comm] at h2
        rwa [inf_eq_left.2 hle] at h1
      · refine ⟨fun a ha => Finset.inf'_le (f := id) (hF.mem_toFinset.2 ha), fun b hb => ?_⟩
        exact Finset.le_inf' _ _ fun a ha => hb (hF.mem_toFinset.1 ha)
    · exact ⟨x t, fun h => absurd h ht⟩
  choose y hy using key
  refine ⟨y, fun t ht => (hy t ht).2, fun t ht => (hy t ht).1, fun s hs t ht hst => ?_⟩
  exact (hy t ht).2.2 fun a ha => (hy s hs).2.1 (by
    obtain ⟨r, hr, rfl⟩ := ha
    exact ⟨r, ⟨hr.1, hst.trans hr.2⟩, rfl⟩)

/-- A selection of optimal solutions has finitely many values if the decision variable or the
parameter is in a finite set. -/
theorem extremes_image_finite {α τ β : Type*} [Preorder β] {f : α → τ → β} {S : τ → Set α}
    {D : Set τ} {X : Set α} (hX : ∀ t ∈ D, S t ⊆ X) (hfin : X.Finite ∨ D.Finite) {x : τ → α}
    (hx : IsSelectionOn x (optimalSolutions f S) D) : (x '' D).Finite := by
  rcases hfin with h | h
  · refine h.subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hX t ht (hx t ht).1
  · exact h.image x

/-- **Theorem 2.8.3(b)** under the hypotheses of Theorem 2.8.1 (Topkis, p. 77): let the set `X` of
decision variables or the set `D` of parameters be finite, and let `x t` be a maximizer for each
`t ∈ D`. Then the suprema of `x s` over `s ≤ t`, and the infima of `x s` over `s ≥ t`, are
increasing selections of maximizers. -/
theorem theorem_2_8_3_b {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D))
    (hfin : X.Finite ∨ D.Finite) {x : τ → α} (hx : IsSelectionOn x (optimalSolutions f S) D) :
    (∃ y : τ → α, (∀ t ∈ D, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (y t)) ∧
      IsSelectionOn y (optimalSolutions f S) D ∧ MonotoneOn y D) ∧
    ∃ y : τ → α, (∀ t ∈ D, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (y t)) ∧
      IsSelectionOn y (optimalSolutions f S) D ∧ MonotoneOn y D := by
  have h := problems_increasing_solvable_iff.1 (theorem_2_8_1 hS hX hf hd)
  have hfin' := extremes_image_finite hX hfin hx
  exact ⟨extremes_selection_sup h hfin' hx, extremes_selection_inf h hfin' hx⟩

/-- **Theorem 2.8.3(b)** under the hypotheses of Theorem 2.8.2 (Topkis, p. 77). The decision
variables and the parameters are in the projections of the sublattice `S`, one of which is
finite. -/
theorem theorem_2_8_3_b_sublattice {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S)
    (hf : SupermodularOn (fun p : α × τ => f p.1 p.2) S)
    (hfin : (Prod.fst '' S).Finite ∨ (Prod.snd '' S).Finite) {x : τ → α}
    (hx : IsSelectionOn x (optimalSolutions f (sectionAt S)) (Prod.snd '' S)) :
    (∃ y : τ → α, (∀ t ∈ Prod.snd '' S, IsLUB (x '' {s | s ∈ Prod.snd '' S ∧ s ≤ t}) (y t)) ∧
      IsSelectionOn y (optimalSolutions f (sectionAt S)) (Prod.snd '' S) ∧
        MonotoneOn y (Prod.snd '' S)) ∧
    ∃ y : τ → α, (∀ t ∈ Prod.snd '' S, IsGLB (x '' {s | s ∈ Prod.snd '' S ∧ t ≤ s}) (y t)) ∧
      IsSelectionOn y (optimalSolutions f (sectionAt S)) (Prod.snd '' S) ∧
        MonotoneOn y (Prod.snd '' S) := by
  have h : IncreasingCorrOn (optimalSolutions f (sectionAt S)) (Prod.snd '' S) :=
    (theorem_2_8_2 hS hf).mono fun t ht => ⟨x t, hx t ht⟩
  have hfin' := extremes_image_finite (X := Prod.fst '' S)
    (fun t _ y hy => ⟨(y, t), hy, rfl⟩) hfin hx
  exact ⟨extremes_selection_sup h hfin' hx, extremes_selection_inf h hfin' hx⟩

/-! ### Increasing selections under ordinal conditions -/

/-- **Theorem 2.8.6** with increasing optimal selections, finite case. The book points out that
Theorem 2.4.3 gives this version (Topkis, p. 82). -/
theorem claim_2_8_ordinal_selections_finite {α τ β : Type*} [Lattice α] [PartialOrder τ]
    [LinearOrder β] {f : α → τ → β} {S : τ → Set α} {D : Set τ} {X : Set α}
    (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => f x t) X) (hd : SingleCrossingOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hfin : ∀ t ∈ D, (S t).Finite) :
    IncreasingExtremes (optimalSolutions f S) D :=
  extremes_of_finite (theorem_2_8_6 hS hX hf hd) hne hfin

/-- **Theorem 2.8.6** with increasing optimal selections, compact case (Topkis, p. 82). -/
theorem claim_2_8_ordinal_selections_compact {α τ β : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [PartialOrder τ] [LinearOrder β] {f : α → τ → β}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => f x t) X) (hd : SingleCrossingOn f (X ×ˢ D))
    (hne : ∀ t ∈ D, (S t).Nonempty) (hc : ∀ t ∈ D, IsCompact (S t))
    (husc : ∀ t ∈ D, UpperSemicontinuousOn (fun x => f x t) (S t)) :
    IncreasingExtremes (optimalSolutions f S) D :=
  extremes_of_compact (theorem_2_8_6 hS hX hf hd) hne hc husc

/-- **Theorem 2.8.6** with increasing optimal selections built from any selection, when the decision
variables or the parameters are finite in number (Topkis, p. 82, by Theorem 2.4.4). -/
theorem claim_2_8_ordinal_selections_b {α τ β : Type*} [Lattice α] [PartialOrder τ] [Preorder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D)
    (hX : ∀ t ∈ D, S t ⊆ X) (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => f x t) X)
    (hd : SingleCrossingOn f (X ×ˢ D)) (hfin : X.Finite ∨ D.Finite) {x : τ → α}
    (hx : IsSelectionOn x (optimalSolutions f S) D) :
    (∃ y : τ → α, (∀ t ∈ D, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (y t)) ∧
      IsSelectionOn y (optimalSolutions f S) D ∧ MonotoneOn y D) ∧
    ∃ y : τ → α, (∀ t ∈ D, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (y t)) ∧
      IsSelectionOn y (optimalSolutions f S) D ∧ MonotoneOn y D := by
  have h := problems_increasing_solvable_iff.1 (theorem_2_8_6 hS hX hf hd)
  have hfin' := extremes_image_finite hX hfin hx
  exact ⟨extremes_selection_sup h hfin' hx, extremes_selection_inf h hfin' hx⟩

/-! ### Example 2.8.1: the LeChatelier principle -/

/-- If `(x, z)` is the greatest maximizer over both variables, `x` is the greatest maximizer when
the second variable is held at `z` (Topkis, Example 2.8.1, p. 78). -/
theorem lechatelier_greatest_section {α κ β : Type*} [Preorder α] [Preorder κ] [Preorder β]
    {g : α × κ → β} {X : Set α} {Z : Set κ} {x : α} {z : κ}
    (h : IsGreatest (argmaxOn g (X ×ˢ Z)) (x, z)) :
    IsGreatest (argmaxOn (fun a => g (a, z)) X) x := by
  obtain ⟨⟨⟨hx, hz⟩, hmax⟩, hub⟩ := h
  refine ⟨⟨hx, fun y hy => hmax _ ⟨hy, hz⟩⟩, fun y hy => ?_⟩
  exact (hub (a := (y, z)) ⟨⟨hy.1, hz⟩, fun p hp => (hmax p hp).trans (hy.2 x hx)⟩).1

/-- If `(x, z)` is the least maximizer over both variables, `x` is the least maximizer when the
second variable is held at `z` (Topkis, Example 2.8.1, p. 78). -/
theorem lechatelier_least_section {α κ β : Type*} [Preorder α] [Preorder κ] [Preorder β]
    {g : α × κ → β} {X : Set α} {Z : Set κ} {x : α} {z : κ}
    (h : IsLeast (argmaxOn g (X ×ˢ Z)) (x, z)) :
    IsLeast (argmaxOn (fun a => g (a, z)) X) x := by
  obtain ⟨⟨⟨hx, hz⟩, hmax⟩, hlb⟩ := h
  refine ⟨⟨hx, fun y hy => hmax _ ⟨hy, hz⟩⟩, fun y hy => ?_⟩
  exact (hlb (a := (y, z)) ⟨⟨hy.1, hz⟩, fun p hp => (hmax p hp).trans (hy.2 x hx)⟩).1

/-- The three comparisons of the LeChatelier principle, as orders between sets of maximizers, from
the ordinal conditions of Theorem 2.8.6: both variables for the parameters `s` and `t`; the first
variable for `s` and `t` with the second fixed; the first variable for two values of the second. -/
theorem lechatelier_inducedLE {α κ τ β : Type*} [Lattice α] [Lattice κ] [PartialOrder τ]
    [Preorder β] {f : α → κ → τ → β} {X : Set α} {Z : Set κ} {D : Set τ} (hX : IsSublattice X)
    (hZ : IsSublattice Z)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z))
    (hd : SingleCrossingOn (fun (p : α × κ) t => f p.1 p.2 t) ((X ×ˢ Z) ×ˢ D))
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
    InducedLE (argmaxOn (fun p : α × κ => f p.1 p.2 s) (X ×ˢ Z))
        (argmaxOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z)) ∧
      (∀ z ∈ Z, InducedLE (argmaxOn (fun x => f x z s) X) (argmaxOn (fun x => f x z t) X)) ∧
      ∀ z ∈ Z, ∀ w ∈ Z, z ≤ w →
        InducedLE (argmaxOn (fun x => f x z t) X) (argmaxOn (fun x => f x w t) X) := by
  have hq : ∀ r ∈ D, ∀ z ∈ Z, QuasisupermodularOn (fun x => f x z r) X := by
    intro r hr z hz x hx y hy
    have h1 := hf r hr (x := (x, z)) ⟨hx, hz⟩ (y := (y, z)) ⟨hy, hz⟩
    simpa only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_idem, sup_idem] using h1
  refine ⟨?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hXZ : IsSublattice (X ×ˢ Z) :=
      ⟨fun p hp q hq => ⟨hX.supClosed hp.1 hq.1, hZ.supClosed hp.2 hq.2⟩,
        fun p hp q hq => ⟨hX.infClosed hp.1 hq.1, hZ.infClosed hp.2 hq.2⟩⟩
    exact problems_increasing_solvable_iff.1 (theorem_2_8_6 (S := fun _ => X ×ˢ Z)
      (fun _ _ _ _ _ => inducedLE_self_iff.2 hXZ) (fun _ _ => Set.Subset.rfl) hf hd) hs ht hst
  · refine problems_increasing_solvable_iff.1 (theorem_2_8_6 (f := fun x r => f x z r)
      (S := fun _ => X) (D := D) (fun _ _ _ _ _ => inducedLE_self_iff.2 hX)
      (fun _ _ => Set.Subset.rfl) (fun r hr => hq r hr z hz) ?_) hs ht hst
    intro x y r r' hxy hr h1 h2 h3 h4
    exact hd (x := (x, z)) (y := (y, z)) (Prod.mk_lt_mk_iff_left.2 hxy) hr
      ⟨⟨h1.1, hz⟩, h1.2⟩ ⟨⟨h2.1, hz⟩, h2.2⟩ ⟨⟨h3.1, hz⟩, h3.2⟩ ⟨⟨h4.1, hz⟩, h4.2⟩
  · refine problems_increasing_solvable_iff.1 (theorem_2_8_6 (f := fun x z => f x z t)
      (S := fun _ => X) (D := Z) (fun _ _ _ _ _ => inducedLE_self_iff.2 hX)
      (fun _ _ => Set.Subset.rfl) (fun r hr => hq t ht r hr) ?_) hz hw hzw
    intro x y r r' hxy hr h1 h2 h3 h4
    have h5 := hf t ht (x := (y, r)) h2 (y := (x, r')) h3
    simpa only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_right.2 hxy.le, sup_eq_left.2 hxy.le,
      inf_eq_left.2 hr.le, sup_eq_right.2 hr.le] using h5

/-- **Example 2.8.1** under the ordinal conditions of Theorem 2.8.6, which the book attributes to
Milgrom and Roberts (Topkis, p. 78). When the parameter rises from `s` to `t`, the greatest optimal
`x` rises in the short run, when `z` is fixed, and rises again in the long run, when `z` adjusts;
the same holds for the least optimal decisions. -/
theorem example_2_8_1_ordinal {α κ τ β : Type*} [Lattice α] [Lattice κ] [PartialOrder τ]
    [Preorder β] {f : α → κ → τ → β} {X : Set α} {Z : Set κ} {D : Set τ} (hX : IsSublattice X)
    (hZ : IsSublattice Z)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z))
    (hd : SingleCrossingOn (fun (p : α × κ) t => f p.1 p.2 t) ((X ×ˢ Z) ×ˢ D))
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t) :
    (∀ x₁ x₂ x₃ z₁ z₃, IsGreatest (argmaxOn (fun p : α × κ => f p.1 p.2 s) (X ×ˢ Z)) (x₁, z₁) →
      IsGreatest (argmaxOn (fun x => f x z₁ t) X) x₂ →
      IsGreatest (argmaxOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z)) (x₃, z₃) →
      z₁ ≤ z₃ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃) ∧
    ∀ x₁ x₂ x₃ z₁ z₃, IsLeast (argmaxOn (fun p : α × κ => f p.1 p.2 s) (X ×ˢ Z)) (x₁, z₁) →
      IsLeast (argmaxOn (fun x => f x z₁ t) X) x₂ →
      IsLeast (argmaxOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z)) (x₃, z₃) →
      z₁ ≤ z₃ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ := by
  obtain ⟨h1, h2, h3⟩ := lechatelier_inducedLE hX hZ hf hd hs ht hst
  constructor
  · intro x₁ x₂ x₃ z₁ z₃ g1 g2 g3
    have hz := (extremes_greatest_le h1 g1 g3).2
    have hz1 := g1.1.1.2
    exact ⟨hz, extremes_greatest_le (h2 z₁ hz1) (lechatelier_greatest_section g1) g2,
      extremes_greatest_le (h3 z₁ hz1 z₃ g3.1.1.2 hz) g2 (lechatelier_greatest_section g3)⟩
  · intro x₁ x₂ x₃ z₁ z₃ g1 g2 g3
    have hz := (extremes_least_le h1 g1 g3).2
    have hz1 := g1.1.1.2
    exact ⟨hz, extremes_least_le (h2 z₁ hz1) (lechatelier_least_section g1) g2,
      extremes_least_le (h3 z₁ hz1 z₃ g3.1.1.2 hz) g2 (lechatelier_least_section g3)⟩

/-- A function supermodular in `(x, z, t)` satisfies the ordinal conditions of
`example_2_8_1_ordinal`. -/
theorem lechatelier_ordinal_of_supermodular {α κ τ : Type*} [Lattice α] [Lattice κ] [Lattice τ]
    {f : α → κ → τ → ℝ} {X : Set α} {Z : Set κ} {D : Set τ}
    (hf : SupermodularOn (fun q : (α × κ) × τ => f q.1.1 q.1.2 q.2) ((X ×ˢ Z) ×ˢ D)) :
    (∀ t ∈ D, QuasisupermodularOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z)) ∧
      SingleCrossingOn (fun (p : α × κ) t => f p.1 p.2 t) ((X ×ˢ Z) ×ˢ D) := by
  constructor
  · intro t ht p hp q hq
    have h1 := hf (x := (p, t)) ⟨hp, ht⟩ (y := (q, t)) ⟨hq, ht⟩
    simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_idem, sup_idem] at h1
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · intro p q s t hpq hst _ h2 h3 _
    have h1 := hf h2 h3
    simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_right.2 hpq.le, sup_eq_left.2 hpq.le,
      inf_eq_left.2 hst.le, sup_eq_right.2 hst.le] at h1
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Example 2.8.1**, existence (Topkis, p. 78): the greatest and the least optimal decisions of
the firm exist, in the long run and in the short run with `z` fixed. -/
theorem example_2_8_1_exists {ι κ τ : Type*} [LinearOrder τ]
    {f : (ι → ℝ) → (κ → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} {Z : Set (κ → ℝ)} {D : Set τ}
    (hX : IsSublattice X) (hXc : IsCompact X) (hXne : X.Nonempty) (hZ : IsSublattice Z)
    (hZc : IsCompact Z) (hZne : Z.Nonempty)
    (husc : ∀ t ∈ D, UpperSemicontinuousOn (fun p : (ι → ℝ) × (κ → ℝ) => f p.1 p.2 t) (X ×ˢ Z))
    (hf : SupermodularOn (fun q : ((ι → ℝ) × (κ → ℝ)) × τ => f q.1.1 q.1.2 q.2)
      ((X ×ˢ Z) ×ˢ D)) {t : τ} (ht : t ∈ D) :
    ((∃ g, IsGreatest (argmaxOn (fun p : (ι → ℝ) × (κ → ℝ) => f p.1 p.2 t) (X ×ˢ Z)) g) ∧
      ∃ l, IsLeast (argmaxOn (fun p : (ι → ℝ) × (κ → ℝ) => f p.1 p.2 t) (X ×ˢ Z)) l) ∧
    ∀ z ∈ Z, (∃ g, IsGreatest (argmaxOn (fun x => f x z t) X) g) ∧
      ∃ l, IsLeast (argmaxOn (fun x => f x z t) X) l := by
  obtain ⟨h1, h2⟩ := lechatelier_ordinal_of_supermodular hf
  obtain ⟨h3, h4, -⟩ := lechatelier_inducedLE hX hZ h1 h2 ht ht le_rfl
  constructor
  · obtain ⟨h5, h6⟩ := extremes_argmax_compact (hXc.prod hZc) (hXne.prod hZne) (husc t ht)
    have h7 := topology_isSubcomplete_of_isCompact (inducedLE_self_iff.1 h3) h6
    exact ⟨h7.exists_isGreatest h5, h7.exists_isLeast h5⟩
  · intro z hz
    have husc' : UpperSemicontinuousOn (fun x => f x z t) X :=
      (husc t ht).comp (g := fun x : ι → ℝ => (x, z)) (by fun_prop) fun x hx => ⟨hx, hz⟩
    obtain ⟨h5, h6⟩ := extremes_argmax_compact hXc hXne husc'
    have h7 := topology_isSubcomplete_of_isCompact (inducedLE_self_iff.1 (h4 z hz)) h6
    exact ⟨h7.exists_isGreatest h5, h7.exists_isLeast h5⟩

/-- **Example 2.8.1**, the LeChatelier principle (Topkis, p. 78). A firm chooses `x ∈ X` and `z ∈ Z`
to maximize a profit `f x z t` that is supermodular in `(x, z, t)`; only `x` can change in the short
run. Let `(x₁, z₁)` be the greatest optimal decision for `s`, `x₂` the greatest optimal `x` for
`t > s` with `z` still at `z₁`, and `(x₃, z₃)` the greatest optimal decision for `t`. Then `x₁` and
`x₃` are the greatest optimal choices of `x` given `z₁` and `z₃`, `(x₁, z₁) ≤ (x₃, z₃)` and
`x₁ ≤ x₂ ≤ x₃`. The same holds with least in place of greatest. -/
theorem example_2_8_1 {α κ τ : Type*} [Lattice α] [Lattice κ] [LinearOrder τ]
    {f : α → κ → τ → ℝ} {X : Set α} {Z : Set κ} {D : Set τ}
    (hX : IsSublattice X) (hZ : IsSublattice Z)
    (hf : SupermodularOn (fun q : (α × κ) × τ => f q.1.1 q.1.2 q.2) ((X ×ˢ Z) ×ˢ D))
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) :
    (∀ x₁ x₂ x₃ z₁ z₃, IsGreatest (argmaxOn (fun p : α × κ => f p.1 p.2 s) (X ×ˢ Z)) (x₁, z₁) →
      IsGreatest (argmaxOn (fun x => f x z₁ t) X) x₂ →
      IsGreatest (argmaxOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z)) (x₃, z₃) →
      IsGreatest (argmaxOn (fun x => f x z₁ s) X) x₁ ∧
        IsGreatest (argmaxOn (fun x => f x z₃ t) X) x₃ ∧ (x₁, z₁) ≤ (x₃, z₃) ∧
        x₁ ≤ x₂ ∧ x₂ ≤ x₃) ∧
    ∀ x₁ x₂ x₃ z₁ z₃, IsLeast (argmaxOn (fun p : α × κ => f p.1 p.2 s) (X ×ˢ Z)) (x₁, z₁) →
      IsLeast (argmaxOn (fun x => f x z₁ t) X) x₂ →
      IsLeast (argmaxOn (fun p : α × κ => f p.1 p.2 t) (X ×ˢ Z)) (x₃, z₃) →
      IsLeast (argmaxOn (fun x => f x z₁ s) X) x₁ ∧
        IsLeast (argmaxOn (fun x => f x z₃ t) X) x₃ ∧ (x₁, z₁) ≤ (x₃, z₃) ∧
        x₁ ≤ x₂ ∧ x₂ ≤ x₃ := by
  obtain ⟨h1, h2⟩ := lechatelier_ordinal_of_supermodular hf
  obtain ⟨h3, h4⟩ := example_2_8_1_ordinal hX hZ h1 h2 hs ht hst.le
  constructor
  · intro x₁ x₂ x₃ z₁ z₃ g1 g2 g3
    obtain ⟨hz, h5, h6⟩ := h3 x₁ x₂ x₃ z₁ z₃ g1 g2 g3
    exact ⟨lechatelier_greatest_section g1, lechatelier_greatest_section g3,
      ⟨h5.trans h6, hz⟩, h5, h6⟩
  · intro x₁ x₂ x₃ z₁ z₃ g1 g2 g3
    obtain ⟨hz, h5, h6⟩ := h4 x₁ x₂ x₃ z₁ z₃ g1 g2 g3
    exact ⟨lechatelier_least_section g1, lechatelier_least_section g3,
      ⟨h5.trans h6, hz⟩, h5, h6⟩

end Topkis.ComparativeStatics
