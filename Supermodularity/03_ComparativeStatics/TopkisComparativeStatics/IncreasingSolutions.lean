/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.ParameterizedProblems

/-!
# Sufficient conditions for increasing optimal solutions

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 74-79 and 82-83: Lemma 2.8.1,
Theorems 2.8.1, 2.8.2, 2.8.4, 2.8.6 and 2.8.7, and the remarks between them.

The problems are those of (2.1.1): maximize `f x t` over `x ∈ S t`, for the parameters `t` in a set
`D`. The hypotheses on `f` are for `x` in a set `X` that contains the feasible sets. The book's
lattice `X` and ordered set `T` are the case in which `X` and `D` are the whole types; a sublattice
`X` of `ℝⁿ` is the other main case. That `X` is closed under joins and meets is never needed.

Everything follows from two statements on a pair of problems: `problems_inducedLE` and
`problems_le`. Each theorem has versions for optimal solutions that decrease with the parameter
(`_decreasing`), and for minimization (`_min`, `_min_decreasing`).
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Two problems -/

/-- Two feasible sets and two objective functions, with the lower problem first: if improving from
`x ⊓ y` to `x` in the first problem implies improving from `y` to `x ⊔ y` in the second, the
maximizers are ordered in the induced set order. -/
theorem problems_inducedLE {α β : Type*} [Lattice α] [Preorder β] {f g : α → β} {A B : Set α}
    (hAB : InducedLE A B)
    (h : ∀ x ∈ A, ∀ y ∈ B, (f (x ⊓ y) ≤ f x → g y ≤ g (x ⊔ y)) ∧
      (f (x ⊓ y) < f x → g y < g (x ⊔ y))) :
    InducedLE (argmaxOn f A) (argmaxOn g B) := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := hAB hx.1 hy.1
  obtain ⟨h3, h4⟩ := h x hx.1 y hy.1
  have h5 := hx.2 _ h1
  refine ⟨⟨h1, fun z hz => ?_⟩, h2, fun z hz => (hy.2 z hz).trans (h3 h5)⟩
  by_contra hcon
  have h6 : f (x ⊓ y) < f x := lt_of_le_not_ge h5 fun h7 => hcon ((hx.2 z hz).trans h7)
  exact (h4 h6).not_ge (hy.2 _ h2)

/-- Two feasible sets and two objective functions: if, for `x` not below `y`, weakly improving from
`x ⊓ y` to `x` in the first problem implies strictly improving from `y` to `x ⊔ y` in the second,
each maximizer of the first problem is below each maximizer of the second. -/
theorem problems_le {α β : Type*} [Lattice α] [Preorder β] {f g : α → β} {A B : Set α}
    (hAB : InducedLE A B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ x ≤ y → f (x ⊓ y) ≤ f x → g y < g (x ⊔ y))
    {x y : α} (hx : x ∈ argmaxOn f A) (hy : y ∈ argmaxOn g B) : x ≤ y := by
  obtain ⟨h1, h2⟩ := hAB hx.1 hy.1
  by_contra hxy
  exact (h x hx.1 y hy.1 hxy (hx.2 _ h1)).not_ge (hy.2 _ h2)

/-- If each optimal solution for `s` is below each optimal solution for `t` whenever `s < t`, every
selection is increasing. -/
theorem problems_selection_monotone {α τ : Type*} [Preorder α] [PartialOrder τ] {M : τ → Set α}
    {D : Set τ}
    (h : ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s < t → ∀ ⦃x⦄, x ∈ M s → ∀ ⦃y⦄, y ∈ M t → x ≤ y)
    {x : τ → α} (hx : ∀ t ∈ D, (M t).Nonempty → x t ∈ M t) :
    MonotoneOn x {t | t ∈ D ∧ (M t).Nonempty} := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact h hs.1 ht.1 hlt (hx s hs.1 hs.2) (hx t ht.1 ht.2)

/-- The decreasing form of `problems_selection_monotone`. -/
theorem problems_selection_antitone {α τ : Type*} [Preorder α] [PartialOrder τ] {M : τ → Set α}
    {D : Set τ}
    (h : ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s < t → ∀ ⦃x⦄, x ∈ M s → ∀ ⦃y⦄, y ∈ M t → y ≤ x)
    {x : τ → α} (hx : ∀ t ∈ D, (M t).Nonempty → x t ∈ M t) :
    AntitoneOn x {t | t ∈ D ∧ (M t).Nonempty} := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact h hs.1 ht.1 hlt (hx s hs.1 hs.2) (hx t ht.1 ht.2)

/-! ### Lemma 2.8.1 -/

/-- **Lemma 2.8.1** (Topkis, p. 75). If `S t` is increasing in `t` and
`f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t` for all `s ≤ t`, `x ∈ S s` and `y ∈ S t` (inequality
(2.8.1)), then the set of maximizers of `f x t` over `S t` is increasing in `t` on the parameters
for which it is nonempty. -/
theorem lemma_2_8_1 {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ} {S : τ → Set α}
    {D : Set τ} (hS : IncreasingCorrOn S D)
    (h : ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s ≤ t → ∀ x ∈ S s, ∀ y ∈ S t,
      f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t) :
    IncreasingCorrOn (optimalSolutions f S) (solvableSet f S D) :=
  problems_increasing_solvable_iff.2 fun s hs t ht hst =>
    problems_inducedLE (hS hs ht hst) fun x hx y hy => by
      have h1 := h hs ht hst x hx y hy
      exact ⟨fun h2 => by linarith, fun h2 => by linarith⟩

/-- **Lemma 2.8.1** for a decreasing constraint correspondence. -/
theorem lemma_2_8_1_decreasing {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} (hS : DecreasingCorrOn S D)
    (h : ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s ≤ t → ∀ x ∈ S t, ∀ y ∈ S s,
      f x t + f y s ≤ f (x ⊓ y) t + f (x ⊔ y) s) :
    DecreasingCorrOn (optimalSolutions f S) (solvableSet f S D) :=
  fun s hs t ht hst => problems_inducedLE (hS hs.1 ht.1 hst) fun x hx y hy => by
    have h1 := h hs.1 ht.1 hst x hx y hy
    exact ⟨fun h2 => by linarith, fun h2 => by linarith⟩

/-- The sublattice assumption in Lemma 2.8.1 serves only to make each set of optimal solutions a
sublattice (Topkis, p. 75): for two parameters `s < t`, the relation between the two sets of
optimal solutions needs only `InducedLE (S s) (S t)` and inequality (2.8.1) for these two
parameters. -/
theorem claim_2_8_lemma_pairwise {α τ : Type*} [Lattice α] {f : α → τ → ℝ}
    {S : τ → Set α} {s t : τ} (hS : InducedLE (S s) (S t))
    (h : ∀ x ∈ S s, ∀ y ∈ S t, f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t) :
    InducedLE (optimalSolutions f S s) (optimalSolutions f S t) :=
  problems_inducedLE hS fun x hx y hy => by
    have h1 := h x hx y hy
    exact ⟨fun h2 => by linarith, fun h2 => by linarith⟩

/-! ### Theorem 2.8.1 -/

/-- Supermodularity in `x` and increasing differences in `(x, t)` imply inequality (2.8.1) (Topkis,
proof of Theorem 2.8.1, p. 76). -/
theorem claim_2_8_inequality {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D))
    ⦃s : τ⦄ (hs : s ∈ D) ⦃t : τ⦄ (ht : t ∈ D) (hst : s ≤ t) :
    ∀ x ∈ S s, ∀ y ∈ S t, f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t := by
  intro x hx y hy
  have hx' := hX s hs hx
  have hy' := hX t ht hy
  have hsup := hX t ht (hS hs ht hst hx hy).2
  have h1 := hf s hs hx' hy'
  have h2 := hd (le_sup_right : y ≤ x ⊔ y) hst ⟨hy', hs⟩ ⟨hsup, hs⟩ ⟨hy', ht⟩ ⟨hsup, ht⟩
  dsimp only at h1
  linarith

/-- **Theorem 2.8.1** (Topkis, p. 76). If `S t ⊆ X` is increasing in `t`, `f x t` is supermodular
in `x` on `X` for each `t`, and `f x t` has increasing differences in `(x, t)` on `X × D`, then the
set of maximizers of `f x t` over `S t` is increasing in `t` on the parameters for which it is
nonempty. The smallest possible `X` is the union of the sets `S t`. -/
theorem theorem_2_8_1 {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D)) :
    IncreasingCorrOn (optimalSolutions f S) (solvableSet f S D) :=
  lemma_2_8_1 hS (claim_2_8_inequality hS hX hf hd)

/-- **Theorem 2.8.1** with the book's domains: `X` and `T` are the whole types (Topkis, p. 76). -/
theorem theorem_2_8_1_univ {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} (hS : IncreasingCorrOn S Set.univ)
    (hf : ∀ t, SupermodularOn (fun x => f x t) Set.univ) (hd : IncreasingDiffOn f Set.univ) :
    IncreasingCorrOn (optimalSolutions f S) {t | (optimalSolutions f S t).Nonempty} := by
  have h := theorem_2_8_1 (X := Set.univ) hS (fun _ _ => Set.subset_univ _) (fun t _ => hf t)
    (by rwa [Set.univ_prod_univ])
  exact h.mono fun t ht => ⟨Set.mem_univ t, ht⟩

/-- **Theorem 2.8.1** for decreasing optimal solutions: `S t` is decreasing in `t` and `f` has
decreasing differences. -/
theorem theorem_2_8_1_decreasing {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : DecreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : DecreasingDiffOn f (X ×ˢ D)) :
    DecreasingCorrOn (optimalSolutions f S) (solvableSet f S D) :=
  lemma_2_8_1_decreasing hS fun s hs t ht hst x hx y hy => by
    have hx' := hX t ht hx
    have hy' := hX s hs hy
    have hsup := hX s hs (hS hs ht hst hx hy).2
    have h1 := hf t ht hx' hy'
    have h2 := hd (le_sup_right : y ≤ x ⊔ y) hst ⟨hy', hs⟩ ⟨hsup, hs⟩ ⟨hy', ht⟩ ⟨hsup, ht⟩
    dsimp only at h1 h2
    linarith

/-- **Theorem 2.8.1** for minimization: the minimizers of a submodular function with decreasing
differences are increasing in the parameter. -/
theorem theorem_2_8_1_min {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SubmodularOn (fun x => f x t) X) (hd : DecreasingDiffOn f (X ×ˢ D)) :
    IncreasingCorrOn (minimalSolutions f S) {t | t ∈ D ∧ (minimalSolutions f S t).Nonempty} := by
  rw [problems_minimal_eq]
  exact theorem_2_8_1 hS hX hf hd

/-- **Theorem 2.8.1** for minimization: the minimizers of a submodular function with increasing
differences are decreasing in the parameter. -/
theorem theorem_2_8_1_min_decreasing {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : DecreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SubmodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D)) :
    DecreasingCorrOn (minimalSolutions f S) {t | t ∈ D ∧ (minimalSolutions f S t).Nonempty} := by
  rw [problems_minimal_eq]
  refine theorem_2_8_1_decreasing hS hX hf ?_
  simpa only [DecreasingDiffOn, neg_neg] using hd

/-- The conditions of Theorem 2.8.1 survive when a component `z` of the decision variable `(x, z)`
becomes a component of the parameter (Topkis, p. 76): the new constraint sets are increasing, and
`f` is supermodular in `x` and has increasing differences in `(x, (z, t))`. -/
theorem claim_2_8_decision_to_parameter {α κ τ : Type*} [Lattice α] [Lattice κ] [Preorder τ]
    {f : α × κ → τ → ℝ} {S : τ → Set (α × κ)} {D : Set τ} {X : Set (α × κ)}
    (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : IncreasingDiffOn f (X ×ˢ D)) :
    IncreasingCorrOn (fun q : κ × τ => sectionAt (S q.2) q.1) {q | q.2 ∈ D} ∧
      (∀ q : κ × τ, q.2 ∈ D → sectionAt (S q.2) q.1 ⊆ sectionAt X q.1) ∧
      (∀ q : κ × τ, q.2 ∈ D → SupermodularOn (fun x => f (x, q.1) q.2) (sectionAt X q.1)) ∧
      IncreasingDiffOn (fun x (q : κ × τ) => f (x, q.1) q.2)
        {p | (p.1, p.2.1) ∈ X ∧ p.2.2 ∈ D} := by
  refine ⟨?_, fun q hq x hx => hX _ hq hx, ?_, ?_⟩
  · rintro ⟨z, s⟩ hs ⟨w, t⟩ ht ⟨hzw, hst⟩ x hx y hy
    have h1 := hS hs ht hst hx hy
    rw [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 hzw, sup_eq_right.2 hzw] at h1
    exact h1
  · rintro ⟨z, t⟩ ht x hx y hy
    have h1 := hf t ht hx hy
    simpa only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_idem, sup_idem] using h1
  · rintro x y ⟨z, s⟩ ⟨w, t⟩ hxy ⟨hzw, hst⟩ ⟨h1, hs⟩ ⟨h2, -⟩ ⟨h3, ht⟩ ⟨h4, -⟩
    dsimp only at hzw hst h1 h2 h3 h4 hs ht ⊢
    have h5 := hf t ht h3 h2
    simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 hxy, sup_eq_right.2 hxy,
      inf_eq_right.2 hzw, sup_eq_left.2 hzw] at h5
    have h6 := hd (Prod.mk_le_mk.2 ⟨hxy, le_rfl⟩ : (x, z) ≤ (y, z)) hst ⟨h1, hs⟩ ⟨h2, hs⟩
      ⟨h1, ht⟩ ⟨h2, ht⟩
    linarith

/-! ### Theorem 2.8.2 -/

/-- If `f x t` is supermodular in `(x, t)` on a sublattice `S`, inequality (2.8.1) holds for the
sections of `S` (Topkis, pp. 76-77). -/
theorem claim_2_8_inequality_of_supermodular {α τ : Type*} [Lattice α] [Lattice τ]
    {f : α → τ → ℝ} {S : Set (α × τ)} (hf : SupermodularOn (fun p : α × τ => f p.1 p.2) S)
    ⦃s t : τ⦄ (hst : s ≤ t) :
    ∀ x ∈ sectionAt S s, ∀ y ∈ sectionAt S t, f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t := by
  intro x hx y hy
  have h1 := hf hx hy
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 hst, sup_eq_right.2 hst] at h1
  linarith

/-- **Theorem 2.8.2** (Topkis, p. 77). If `S` is a sublattice of `X × T` and `f x t` is supermodular
in `(x, t)` on `S`, then the set of maximizers of `f x t` over the section of `S` at `t` is
increasing in `t` on the parameters for which it is nonempty. -/
theorem theorem_2_8_2 {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S)
    (hf : SupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    IncreasingCorrOn (optimalSolutions f (sectionAt S))
      {t | (optimalSolutions f (sectionAt S) t).Nonempty} :=
  (lemma_2_8_1 (theorem_2_4_5_a hS)
    fun _ _ _ _ hst => claim_2_8_inequality_of_supermodular hf hst).mono
    fun _ ht => ⟨ht.mono maximizers_subset, ht⟩

/-- **Theorem 2.8.2** for minimization: the minimizers of a function submodular in `(x, t)` are
increasing in the parameter. -/
theorem theorem_2_8_2_min {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S)
    (hf : SubmodularOn (fun p : α × τ => f p.1 p.2) S) :
    IncreasingCorrOn (minimalSolutions f (sectionAt S))
      {t | (minimalSolutions f (sectionAt S) t).Nonempty} := by
  rw [problems_minimal_eq]
  exact theorem_2_8_2 hS hf

/-- When the parameters form a chain, Lemma 2.8.1 and Theorem 2.8.2 are equivalent (Topkis, p. 77):
the constraint sets are increasing and satisfy (2.8.1) exactly when their graph is a sublattice and
`f` is supermodular on it. -/
theorem claim_2_8_lemma_iff_theorem_2_8_2 {α τ : Type*} [Lattice α] [LinearOrder τ]
    {f : α → τ → ℝ} {S : τ → Set α} :
    (IncreasingCorrOn S {t | (S t).Nonempty} ∧ ∀ ⦃s t⦄, s ≤ t → ∀ x ∈ S s, ∀ y ∈ S t,
      f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t) ↔
    IsSublattice {p : α × τ | p.1 ∈ S p.2} ∧
      SupermodularOn (fun p : α × τ => f p.1 p.2) {p : α × τ | p.1 ∈ S p.2} := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨theorem_2_4_5_b h1, ?_⟩
    rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
    simp only [Prod.mk_inf_mk, Prod.mk_sup_mk]
    rcases le_total s t with hst | hst
    · have h3 := h2 hst x hx y hy
      simp only [inf_eq_left.2 hst, sup_eq_right.2 hst]
      linarith
    · have h3 := h2 hst y hy x hx
      simp only [inf_eq_right.2 hst, sup_eq_left.2 hst, inf_comm x y, sup_comm x y]
      linarith
  · rintro ⟨h1, h2⟩
    exact ⟨theorem_2_4_5_a h1, fun s t hst => claim_2_8_inequality_of_supermodular h2 hst⟩

/-- The hypotheses of Theorem 2.8.2 include conditions on the parameter alone (Topkis, p. 77): for
each `x`, the parameters `t` with `(x, t) ∈ S` form a sublattice, and `f x t` is supermodular in `t`
there. -/
theorem claim_2_8_superfluous_conditions {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S)
    (hf : SupermodularOn (fun p : α × τ => f p.1 p.2) S) (x : α) :
    IsSublattice {t | (x, t) ∈ S} ∧ SupermodularOn (fun t => f x t) {t | (x, t) ∈ S} := by
  refine ⟨⟨fun s hs t ht => ?_, fun s hs t ht => ?_⟩, fun s hs t ht => ?_⟩
  · have h1 := hS.supClosed hs ht
    rwa [Prod.mk_sup_mk, sup_idem] at h1
  · have h1 := hS.infClosed hs ht
    rwa [Prod.mk_inf_mk, inf_idem] at h1
  · have h1 := hf hs ht
    simpa only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_idem, sup_idem] using h1

/-- The conditions on the parameter in Theorem 2.8.2 are superfluous (Topkis, p. 77): for the
constraint sets of Example 2.4.3 and a constant objective function Lemma 2.8.1 applies, but
Theorem 2.8.2 does not, because the constraint sets are not the sections of any sublattice. -/
theorem claim_2_8_lemma_without_theorem_2_8_2 (f : Fin 3 → Fin 2 × Fin 2 → ℝ)
    (hf : ∀ x y s t, f x s = f y t) :
    (IncreasingCorrOn (sectionAt example243Set) Set.univ ∧
      ∀ s t, s ≤ t → ∀ x ∈ sectionAt example243Set s, ∀ y ∈ sectionAt example243Set t,
        f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t) ∧
    ¬ ∃ P : Set (Fin 3 × (Fin 2 × Fin 2)), IsSublattice P ∧
      ∀ t, sectionAt P t = sectionAt example243Set t :=
  ⟨⟨example_2_4_3.2.1, fun s t _ x _ y _ =>
    (congrArg₂ (· + ·) (hf x (x ⊓ y) s s) (hf y (x ⊔ y) t t)).le⟩, example_2_4_3.2.2.2⟩

/-- The conditions of Theorem 2.8.1 concern `f` on a larger set than those of Lemma 2.8.1 (Topkis,
p. 77): with `S 0 = {0}` and `S 1 = {1}` Lemma 2.8.1 applies to every `f`, but Theorem 2.8.1 does
not apply to `f x t = -(x t)`, which does not have increasing differences on `{0, 1} × {0, 1}`. -/
theorem claim_2_8_lemma_without_theorem_2_8_1 :
    (∀ f : Fin 2 → Fin 2 → ℝ, IncreasingCorrOn (fun t : Fin 2 => ({t} : Set (Fin 2))) Set.univ ∧
      ∀ ⦃s t : Fin 2⦄, s ≤ t → ∀ x ∈ ({s} : Set (Fin 2)), ∀ y ∈ ({t} : Set (Fin 2)),
        f x s + f y t ≤ f (x ⊓ y) s + f (x ⊔ y) t) ∧
    ¬ IncreasingDiffOn (fun x t : Fin 2 => -((x : ℝ) * (t : ℝ)))
      ((⋃ t : Fin 2, ({t} : Set (Fin 2))) ×ˢ Set.univ) := by
  refine ⟨fun f => ⟨fun s _ t _ hst => (claim_2_4_singleton s t).2 hst, ?_⟩, fun h => ?_⟩
  · rintro s t hst _ rfl _ rfl
    rw [inf_eq_left.2 hst, sup_eq_right.2 hst]
  · have h1 := h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) (by simp) (by simp)
      (by simp) (by simp)
    norm_num at h1

/-! ### Theorem 2.8.4 -/

/-- **Theorem 2.8.4**, first statement (Topkis, p. 79). With strictly increasing differences in
place of increasing differences in Theorem 2.8.1, for parameters `s < t` each maximizer for `s` is
below each maximizer for `t`. -/
theorem theorem_2_8_4 {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : StrictIncreasingDiffOn f (X ×ˢ D))
    ⦃s : τ⦄ (hs : s ∈ D) ⦃t : τ⦄ (ht : t ∈ D) (hst : s < t) ⦃x : α⦄
    (hx : x ∈ optimalSolutions f S s) ⦃y : α⦄ (hy : y ∈ optimalSolutions f S t) : x ≤ y := by
  refine problems_le (hS hs ht hst.le) (fun a ha b hb hab h1 => ?_) hx hy
  have ha' := hX s hs ha
  have hb' := hX t ht hb
  have hsup := hX t ht (hS hs ht hst.le ha hb).2
  have hlt : b < a ⊔ b := lt_of_le_of_ne le_sup_right fun h => hab (sup_eq_right.1 h.symm)
  have h2 := hf s hs ha' hb'
  have h3 := hd hlt hst ⟨hb', hs⟩ ⟨hsup, hs⟩ ⟨hb', ht⟩ ⟨hsup, ht⟩
  dsimp only at h1 h2 ⊢
  linarith

/-- **Theorem 2.8.4**, second statement (Topkis, p. 79): every selection of maximizers is
increasing on the parameters for which there is a maximizer. -/
theorem theorem_2_8_4_selection {α τ : Type*} [Lattice α] [PartialOrder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : StrictIncreasingDiffOn f (X ×ˢ D))
    {x : τ → α} (hx : ∀ t ∈ D, (optimalSolutions f S t).Nonempty → x t ∈ optimalSolutions f S t) :
    MonotoneOn x (solvableSet f S D) :=
  problems_selection_monotone (theorem_2_8_4 hS hX hf hd) hx

/-- **Theorem 2.8.4** for decreasing optimal solutions. -/
theorem theorem_2_8_4_decreasing {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : DecreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X) (hd : StrictDecreasingDiffOn f (X ×ˢ D))
    ⦃s : τ⦄ (hs : s ∈ D) ⦃t : τ⦄ (ht : t ∈ D) (hst : s < t) ⦃x : α⦄
    (hx : x ∈ optimalSolutions f S s) ⦃y : α⦄ (hy : y ∈ optimalSolutions f S t) : y ≤ x := by
  refine problems_le (hS hs ht hst.le) (fun a ha b hb hab h1 => ?_) hy hx
  have ha' := hX t ht ha
  have hb' := hX s hs hb
  have hsup := hX s hs (hS hs ht hst.le ha hb).2
  have hlt : b < a ⊔ b := lt_of_le_of_ne le_sup_right fun h => hab (sup_eq_right.1 h.symm)
  have h2 := hf t ht ha' hb'
  have h3 := hd hlt hst ⟨hb', hs⟩ ⟨hsup, hs⟩ ⟨hb', ht⟩ ⟨hsup, ht⟩
  dsimp only at h1 h2 h3 ⊢
  linarith

/-- **Theorem 2.8.4** for decreasing optimal solutions: every selection is decreasing. -/
theorem theorem_2_8_4_selection_decreasing {α τ : Type*} [Lattice α] [PartialOrder τ]
    {f : α → τ → ℝ} {S : τ → Set α} {D : Set τ} {X : Set α} (hS : DecreasingCorrOn S D)
    (hX : ∀ t ∈ D, S t ⊆ X) (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : StrictDecreasingDiffOn f (X ×ˢ D)) {x : τ → α}
    (hx : ∀ t ∈ D, (optimalSolutions f S t).Nonempty → x t ∈ optimalSolutions f S t) :
    AntitoneOn x (solvableSet f S D) :=
  problems_selection_antitone (theorem_2_8_4_decreasing hS hX hf hd) hx

/-- **Theorem 2.8.4** for minimization: `f` is submodular in `x` and has strictly decreasing
differences. -/
theorem theorem_2_8_4_min {α τ : Type*} [Lattice α] [Preorder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SubmodularOn (fun x => f x t) X) (hd : StrictDecreasingDiffOn f (X ×ˢ D))
    ⦃s : τ⦄ (hs : s ∈ D) ⦃t : τ⦄ (ht : t ∈ D) (hst : s < t) ⦃x : α⦄
    (hx : x ∈ minimalSolutions f S s) ⦃y : α⦄ (hy : y ∈ minimalSolutions f S t) : x ≤ y := by
  rw [problems_minimal_eq] at hx hy
  exact theorem_2_8_4 hS hX hf hd hs ht hst hx hy

/-- **Theorem 2.8.4** for minimization: every selection of minimizers is increasing. -/
theorem theorem_2_8_4_selection_min {α τ : Type*} [Lattice α] [PartialOrder τ] {f : α → τ → ℝ}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SubmodularOn (fun x => f x t) X) (hd : StrictDecreasingDiffOn f (X ×ˢ D))
    {x : τ → α} (hx : ∀ t ∈ D, (minimalSolutions f S t).Nonempty → x t ∈ minimalSolutions f S t) :
    MonotoneOn x {t | t ∈ D ∧ (minimalSolutions f S t).Nonempty} :=
  problems_selection_monotone (theorem_2_8_4_min hS hX hf hd) hx

/-- The ordering of sets in Theorem 2.8.4, by which every element of the first set is below every
element of the second (Topkis, p. 78), is antisymmetric and transitive on nonempty sets, and is
reflexive exactly on the sets with at most one element. It implies the induced set order by
`Topkis.Lattices.claim_2_4_all_selections_ordered`. -/
theorem claim_2_8_all_le_order {α : Type*} [PartialOrder α] :
    (∀ A B : Set α, A.Nonempty → B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a ≤ b) →
      (∀ b ∈ B, ∀ a ∈ A, b ≤ a) → A = B) ∧
    (∀ A B C : Set α, B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a ≤ b) → (∀ b ∈ B, ∀ c ∈ C, b ≤ c) →
      ∀ a ∈ A, ∀ c ∈ C, a ≤ c) ∧
    ∀ A : Set α, (∀ a ∈ A, ∀ b ∈ A, a ≤ b) ↔ A.Subsingleton := by
  refine ⟨?_, ?_, ?_⟩
  · rintro A B ⟨a, ha⟩ ⟨b, hb⟩ h1 h2
    have h3 : ∀ x ∈ A, ∀ y ∈ B, x = y := fun x hx y hy => le_antisymm (h1 x hx y hy) (h2 y hy x hx)
    exact Set.Subset.antisymm (fun x hx => h3 x hx b hb ▸ hb) fun y hy => h3 a ha y hy ▸ ha
  · rintro A B C ⟨b, hb⟩ h1 h2 a ha c hc
    exact (h1 a ha b hb).trans (h2 b hb c hc)
  · exact fun A => ⟨fun h a ha b hb => le_antisymm (h a ha b hb) (h b hb a ha),
      fun h a ha b hb => (h ha hb).le⟩

/-! ### Theorems 2.8.6 and 2.8.7: ordinal conditions -/

/-- **Theorem 2.8.6** (Topkis, pp. 82-83). If `S t ⊆ X` is increasing in `t`, `f x t` is
quasisupermodular in `x` on `X` for each `t`, and `f x t` has the single crossing property in
`(x, t)` on `X × D`, then the set of maximizers of `f x t` over `S t` is increasing in `t` on the
parameters for which it is nonempty. The values of `f` are in any ordered set. -/
theorem theorem_2_8_6 {α τ β : Type*} [Lattice α] [PartialOrder τ] [Preorder β] {f : α → τ → β}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => f x t) X)
    (hd : SingleCrossingOn f (X ×ˢ D)) :
    IncreasingCorrOn (optimalSolutions f S) (solvableSet f S D) := by
  refine problems_increasing_solvable_iff.2 fun s hs t ht hst =>
    problems_inducedLE (hS hs ht hst) fun x hx y hy => ?_
  have hx' := hX s hs hx
  have hy' := hX t ht hy
  have hsup := hX t ht (hS hs ht hst hx hy).2
  have h1 := hf s hs hx' hy'
  rcases hst.eq_or_lt with rfl | hlt
  · exact h1
  rcases (le_sup_right : y ≤ x ⊔ y).eq_or_lt with heq | hy2
  · rw [← heq] at h1 ⊢
    exact ⟨fun _ => le_rfl, fun h => absurd (h1.2 h) (lt_irrefl _)⟩
  · have h2 := hd hy2 hlt ⟨hy', hs⟩ ⟨hsup, hs⟩ ⟨hy', ht⟩ ⟨hsup, ht⟩
    exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩

/-- **Theorem 2.8.7**, first statement (Topkis, p. 83). With the strict single crossing property in
place of the single crossing property in Theorem 2.8.6, for parameters `s < t` each maximizer for
`s` is below each maximizer for `t`. -/
theorem theorem_2_8_7 {α τ β : Type*} [Lattice α] [Preorder τ] [Preorder β] {f : α → τ → β}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => f x t) X)
    (hd : StrictSingleCrossingOn f (X ×ˢ D))
    ⦃s : τ⦄ (hs : s ∈ D) ⦃t : τ⦄ (ht : t ∈ D) (hst : s < t) ⦃x : α⦄
    (hx : x ∈ optimalSolutions f S s) ⦃y : α⦄ (hy : y ∈ optimalSolutions f S t) : x ≤ y := by
  refine problems_le (hS hs ht hst.le) (fun a ha b hb hab h1 => ?_) hx hy
  have ha' := hX s hs ha
  have hb' := hX t ht hb
  have hsup := hX t ht (hS hs ht hst.le ha hb).2
  have hlt : b < a ⊔ b := lt_of_le_of_ne le_sup_right fun h => hab (sup_eq_right.1 h.symm)
  exact hd hlt hst ⟨hb', hs⟩ ⟨hsup, hs⟩ ⟨hb', ht⟩ ⟨hsup, ht⟩ ((hf s hs ha' hb').1 h1)

/-- **Theorem 2.8.7**, second statement (Topkis, p. 83): every selection of maximizers is
increasing on the parameters for which there is a maximizer. -/
theorem theorem_2_8_7_selection {α τ β : Type*} [Lattice α] [PartialOrder τ] [Preorder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D)
    (hX : ∀ t ∈ D, S t ⊆ X) (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => f x t) X)
    (hd : StrictSingleCrossingOn f (X ×ˢ D)) {x : τ → α}
    (hx : ∀ t ∈ D, (optimalSolutions f S t).Nonempty → x t ∈ optimalSolutions f S t) :
    MonotoneOn x (solvableSet f S D) :=
  problems_selection_monotone (theorem_2_8_7 hS hX hf hd) hx

/-- **Theorem 2.8.6** for minimization, with values in any ordered set: the ordinal conditions are
those of `f` with the order on its values reversed. -/
theorem theorem_2_8_6_min {α τ β : Type*} [Lattice α] [PartialOrder τ] [Preorder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D)
    (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => OrderDual.toDual (f x t)) X)
    (hd : SingleCrossingOn (fun x t => OrderDual.toDual (f x t)) (X ×ˢ D)) :
    IncreasingCorrOn (minimalSolutions f S) {t | t ∈ D ∧ (minimalSolutions f S t).Nonempty} :=
  theorem_2_8_6 hS hX hf hd

/-- **Theorem 2.8.7** for minimization, with values in any ordered set. -/
theorem theorem_2_8_7_min {α τ β : Type*} [Lattice α] [Preorder τ] [Preorder β] {f : α → τ → β}
    {S : τ → Set α} {D : Set τ} {X : Set α} (hS : IncreasingCorrOn S D) (hX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, QuasisupermodularOn (fun x => OrderDual.toDual (f x t)) X)
    (hd : StrictSingleCrossingOn (fun x t => OrderDual.toDual (f x t)) (X ×ˢ D))
    ⦃s : τ⦄ (hs : s ∈ D) ⦃t : τ⦄ (ht : t ∈ D) (hst : s < t) ⦃x : α⦄
    (hx : x ∈ minimalSolutions f S s) ⦃y : α⦄ (hy : y ∈ minimalSolutions f S t) : x ≤ y :=
  theorem_2_8_7 hS hX hf hd hs ht hst hx hy

/-! ### Strictly increasing transformations -/

/-- A strictly increasing transformation of the objective function keeps the set of optimal
solutions (Topkis, p. 82). The transformation may depend on the parameter, and need only be
strictly increasing on the values of the objective function. -/
theorem claim_2_8_transformation {α β γ : Type*} [LinearOrder β] [Preorder γ] {f : α → β}
    {S : Set α} {φ : β → γ} (hφ : StrictMonoOn φ (f '' S)) :
    argmaxOn (fun x => φ (f x)) S = argmaxOn f S :=
  Set.ext fun _ => and_congr_right fun hx => forall₂_congr fun _ hy =>
    hφ.le_iff_le ⟨_, hy, rfl⟩ ⟨_, hx, rfl⟩

/-- A strictly increasing transformation does not keep supermodularity and increasing differences,
so the conditions of Theorem 2.8.1 are not necessary for increasing optimal solutions (Topkis,
p. 82). Here `f x t = x₁ + x₂ + t` on `{0, 1}² × {0, 1}` satisfies them, `φ` is strictly increasing,
and `φ (f x t)` has increasing optimal solutions but is not supermodular in `x` for `t = 0` and does
not have increasing differences in `(x, t)`. -/
theorem claim_2_8_conditions_not_necessary :
    ∃ (f : Fin 2 × Fin 2 → Fin 2 → ℝ) (φ : ℝ → ℝ), StrictMono φ ∧
      (∀ t, SupermodularOn (fun x => f x t) Set.univ) ∧ IncreasingDiffOn f Set.univ ∧
      IncreasingCorrOn (optimalSolutions (fun x t => φ (f x t)) fun _ => Set.univ) Set.univ ∧
      (∀ t, (optimalSolutions (fun x t => φ (f x t)) (fun _ => Set.univ) t).Nonempty) ∧
      ¬ SupermodularOn (fun x => φ (f x 0)) Set.univ ∧
      ¬ IncreasingDiffOn (fun x t => φ (f x t)) Set.univ := by
  have hφ : StrictMono fun u : ℝ => if u ≤ 1 then 2 * u else u + 1 := by
    intro u v huv
    dsimp only
    split_ifs <;> linarith
  refine ⟨fun x t => (x.1 : ℝ) + (x.2 : ℝ) + (t : ℝ), _, hφ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨x1, x2⟩ - ⟨y1, y2⟩ -
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp <;> linarith
  · intro x y s t _ _ _ _ _ _
    dsimp only
    linarith
  · have h : optimalSolutions (fun (x : Fin 2 × Fin 2) (t : Fin 2) =>
        (fun u : ℝ => if u ≤ 1 then 2 * u else u + 1) ((x.1 : ℝ) + (x.2 : ℝ) + (t : ℝ)))
        (fun _ => Set.univ) =
        fun t : Fin 2 => argmaxOn (fun x : Fin 2 × Fin 2 => (x.1 : ℝ) + (x.2 : ℝ) + (t : ℝ))
          Set.univ := funext fun t =>
      claim_2_8_transformation (φ := fun u : ℝ => if u ≤ 1 then 2 * u else u + 1)
        (hφ.strictMonoOn _)
    rw [h]
    intro s _ t _ _ x hx y hy
    have key : ∀ (r : Fin 2) (z : Fin 2 × Fin 2), z ∈ argmaxOn (fun x : Fin 2 × Fin 2 =>
        (x.1 : ℝ) + (x.2 : ℝ) + (r : ℝ)) Set.univ → z = (1, 1) := by
      rintro r ⟨z1, z2⟩ hz
      have h1 := hz.2 (1, 1) (Set.mem_univ _)
      fin_cases z1 <;> fin_cases z2 <;> first | rfl | norm_num at h1
    have hx1 := key s x hx
    have hy1 := key t y hy
    subst hx1 hy1
    rw [inf_idem, sup_idem]
    exact ⟨hx, hy⟩
  · refine fun t => ⟨(1, 1), Set.mem_univ _, fun y _ => hφ.monotone ?_⟩
    obtain ⟨y1, y2⟩ := y
    fin_cases y1 <;> fin_cases y2 <;> norm_num
  · intro h
    have h1 := h (Set.mem_univ (1, 0)) (Set.mem_univ (0, 1))
    norm_num at h1
  · intro h
    have h1 := h (x := (0, 0)) (y := (1, 0)) (s := 0) (t := 1) (by decide) (by decide)
      trivial trivial trivial trivial
    norm_num at h1

end Topkis.ComparativeStatics
