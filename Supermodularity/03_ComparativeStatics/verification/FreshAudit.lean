import TopkisLattices.InducedOrder
import TopkisSupermodularFunctions.ComplementaryProducts
import TopkisSupermodularFunctions.Maximizers
import TopkisSupermodularFunctions.Algebra
import TopkisSupermodularFunctions.DerivativeCriteria
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TopkisSupermodularFunctions.SupermodularExamples
import TopkisSupermodularFunctions.MaximizerConverses
import TopkisSupermodularFunctions.OrdinalGeneralizations
import TopkisSupermodularFunctions.Extensions
import TopkisSupermodularFunctions.Preservation
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Parameterized optimization problems

Topkis, *Supermodularity and Complementarity*, Section 2.1, pp. 7-9: sets of maximizers and of
minimizers, the collection (2.1.1) of parameterized problems, and the three consumption models of
Examples 2.1.1-2.1.3. Their comparative statics is in Section 2.8 (Corollaries 2.8.1-2.8.3).

* `optimalSolutions f S t`: the set of maximizers of `f x t` over `x ∈ S t`. The parameters for
  which it is nonempty form the set `solvableSet f S D`.
* `argminOn f S` and `minimalSolutions f S t`: the same for minimization.
* `joinCoords I a b`: the vector `(x_I, x_{N \ I})` with parts `a` and `b`.
* `partialChoices X I y`, `availableChoices X I`: the feasible sets of Examples 2.1.1 and 2.1.3.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The set of minimizers of `f` on `S` (Topkis, p. 7). -/
def argminOn {α β : Type*} [Preorder β] (f : α → β) (S : Set α) : Set α :=
  {x | x ∈ S ∧ ∀ y ∈ S, f x ≤ f y}

/-- The minimizers of `f` are the maximizers of `-f` (Topkis, p. 7: this is how the book defines
them). -/
theorem claim_2_1_argmin {α : Type*} (f : α → ℝ) (S : Set α) :
    argminOn f S = argmaxOn (fun x => -f x) S :=
  Set.ext fun _ => maximizers_mem_argmaxOn_neg.symm

/-- The set of optimal solutions of problem (2.1.1) at the parameter `t` (Topkis, p. 7): the
maximizers of `f x t` over `x ∈ S t`. -/
abbrev optimalSolutions {α τ β : Type*} [Preorder β] (f : α → τ → β) (S : τ → Set α) (t : τ) :
    Set α :=
  argmaxOn (fun x => f x t) (S t)

/-- The set of minimizers of `f x t` over `x ∈ S t` (Topkis, p. 7). -/
abbrev minimalSolutions {α τ β : Type*} [Preorder β] (f : α → τ → β) (S : τ → Set α) (t : τ) :
    Set α :=
  argminOn (fun x => f x t) (S t)

/-- The parameters in `D` for which problem (2.1.1) has an optimal solution. -/
abbrev solvableSet {α τ β : Type*} [Preorder β] (f : α → τ → β) (S : τ → Set α) (D : Set τ) :
    Set τ :=
  {t | t ∈ D ∧ (optimalSolutions f S t).Nonempty}

/-- Minimizing `f` is maximizing `-f`, for each parameter. -/
theorem problems_minimal_eq {α τ : Type*} (f : α → τ → ℝ) (S : τ → Set α) :
    minimalSolutions f S = optimalSolutions (fun x t => -f x t) S :=
  funext fun t => claim_2_1_argmin (fun x => f x t) (S t)

/-- Whether the sets of optimal solutions increase does not depend on the parameters without an
optimal solution, because the induced set order holds trivially for the empty set. -/
theorem problems_increasing_solvable_iff {α τ β : Type*} [Lattice α] [Preorder τ] [Preorder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ} :
    IncreasingCorrOn (optimalSolutions f S) (solvableSet f S D) ↔
      IncreasingCorrOn (optimalSolutions f S) D :=
  ⟨fun h _ hs _ ht hst a ha b hb => h ⟨hs, a, ha⟩ ⟨ht, b, hb⟩ hst ha hb,
    fun h _ hs _ ht hst => h hs.1 ht.1 hst⟩

/-- An increasing function selects an element of each set of optimal solutions exactly when it is
an increasing selection from the correspondence (Topkis, p. 8). -/
theorem claim_2_1_increasing_selection {α τ β : Type*} [Preorder α] [Preorder τ] [Preorder β]
    {f : α → τ → β} {S : τ → Set α} {D : Set τ} {x : τ → α} :
    (IsSelectionOn x (optimalSolutions f S) D ∧ MonotoneOn x D) ↔
      (∀ t ∈ D, x t ∈ S t ∧ ∀ y ∈ S t, f y t ≤ f (x t) t) ∧
        ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s ≤ t → x s ≤ x t := Iff.rfl

/-! ### Example 2.1.1: some consumption levels are parameters -/

open Classical in
/-- The vector with coordinates `a` in `I` and `b` outside `I`, written `(x_I, x_{N \ I})` in the
book (Topkis, p. 8). -/
noncomputable def joinCoords {ι : Type*} (I : Set ι) (a : I → ℝ) (b : ↥Iᶜ → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ I then a ⟨i, h⟩ else b ⟨i, h⟩

/-- The coordinates of `joinCoords I a b` in `I`. -/
theorem joinCoords_mem {ι : Type*} {I : Set ι} (a : I → ℝ) (b : ↥Iᶜ → ℝ) (i : I) :
    joinCoords I a b i = a i := by
  simp [joinCoords]

/-- The coordinates of `joinCoords I a b` outside `I`. -/
theorem joinCoords_notMem {ι : Type*} {I : Set ι} (a : I → ℝ) (b : ↥Iᶜ → ℝ) (i : ↥Iᶜ) :
    joinCoords I a b i = b i := by
  have h : (i : ι) ∉ I := i.2
  simp [joinCoords, h]

/-- Each vector is joined from its two parts. -/
theorem joinCoords_coordProj {ι : Type*} (I : Set ι) (x : ι → ℝ) :
    joinCoords I (coordProj I x) (coordProj Iᶜ x) = x := by
  funext i
  by_cases h : i ∈ I <;> simp [joinCoords, coordProj, h]

/-- The part of a joined vector in `I`. -/
theorem coordProj_joinCoords {ι : Type*} (I : Set ι) (a : I → ℝ) (b : ↥Iᶜ → ℝ) :
    coordProj I (joinCoords I a b) = a :=
  funext fun i => joinCoords_mem a b i

/-- The part of a joined vector outside `I`. -/
theorem coordProj_compl_joinCoords {ι : Type*} (I : Set ι) (a : I → ℝ) (b : ↥Iᶜ → ℝ) :
    coordProj Iᶜ (joinCoords I a b) = b :=
  funext fun i => joinCoords_notMem a b i

/-- Joining commutes with the join of vectors. -/
theorem joinCoords_sup {ι : Type*} (I : Set ι) (a a' : I → ℝ) (b b' : ↥Iᶜ → ℝ) :
    joinCoords I (a ⊔ a') (b ⊔ b') = joinCoords I a b ⊔ joinCoords I a' b' := by
  funext i
  by_cases h : i ∈ I <;> simp [joinCoords, h]

/-- Joining commutes with the meet of vectors. -/
theorem joinCoords_inf {ι : Type*} (I : Set ι) (a a' : I → ℝ) (b b' : ↥Iᶜ → ℝ) :
    joinCoords I (a ⊓ a') (b ⊓ b') = joinCoords I a b ⊓ joinCoords I a' b' := by
  funext i
  by_cases h : i ∈ I <;> simp [joinCoords, h]

/-- The feasible consumption levels `x_I` of the products in `I` when the levels `y` of the other
products are given (Topkis, Example 2.1.1, p. 8). -/
def partialChoices {ι : Type*} (X : Set (ι → ℝ)) (I : Set ι) (y : ↥Iᶜ → ℝ) : Set (I → ℝ) :=
  {a | joinCoords I a y ∈ X}

/-- The feasible sets of Example 2.1.1 are the sections of one set of pairs. -/
theorem partialChoices_eq_sectionAt {ι : Type*} (X : Set (ι → ℝ)) (I : Set ι) :
    partialChoices X I = sectionAt {q : (I → ℝ) × (↥Iᶜ → ℝ) | joinCoords I q.1 q.2 ∈ X} := rfl

/-- The problem of Example 2.1.1 is feasible exactly when the given levels are in the projection of
`X`. -/
theorem partialChoices_nonempty_iff {ι : Type*} {X : Set (ι → ℝ)} {I : Set ι} {y : ↥Iᶜ → ℝ} :
    (partialChoices X I y).Nonempty ↔ y ∈ coordProj Iᶜ '' X := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, coordProj_compl_joinCoords I a y⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨coordProj I x, ?_⟩
    rw [partialChoices, Set.mem_ofPred_eq, joinCoords_coordProj]
    exact hx

/-- **Example 2.1.1** (Topkis, p. 8): with the consumption levels `y` of the products outside `I`
given, `a` is an optimal choice of the other levels exactly when `(a, y)` maximizes utility over the
vectors in `X` whose coordinates outside `I` are `y`. -/
theorem example_2_1_1 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} {I : Set ι}
    {a : I → ℝ} {y : ↥Iᶜ → ℝ} :
    a ∈ optimalSolutions (fun a y => f (joinCoords I a y)) (partialChoices X I) y ↔
      joinCoords I a y ∈ argmaxOn f {x | x ∈ X ∧ coordProj Iᶜ x = y} := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, coordProj_compl_joinCoords I a y⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    have h3 : joinCoords I (coordProj I x) (coordProj Iᶜ x) ∈ X := by
      rwa [joinCoords_coordProj]
    have h4 := h2 _ h3
    simp only [joinCoords_coordProj] at h4
    exact h4
  · rintro ⟨h1, h2⟩
    exact ⟨h1.1, fun b hb => h2 _ ⟨hb, coordProj_compl_joinCoords I b y⟩⟩

/-! ### Example 2.1.2: prices are parameters -/

/-- The net value `f x - p · x` of the consumption vector `x` at the price vector `p` (Topkis,
Example 2.1.2, p. 9). -/
def netUtility {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (x p : ι → ℝ) : ℝ :=
  f x - ∑ i, p i * x i

/-- **Example 2.1.2** (Topkis, pp. 8-9): `x` is an optimal consumption vector at prices `p` exactly
when it is feasible and no other feasible vector has a greater net value; the net value is then the
optimal value `netValue f X p`. -/
theorem example_2_1_2 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    {x p : ι → ℝ} (h : x ∈ optimalSolutions (netUtility f) (fun _ => X) p) :
    x ∈ X ∧ (∀ y ∈ X, f y - ∑ i, p i * y i ≤ f x - ∑ i, p i * x i) ∧
      netUtility f x p = netValue f X p := by
  refine ⟨h.1, h.2, ?_⟩
  have h1 : IsGreatest ((fun x => f x - ∑ i, p i * x i) '' X) (netUtility f x p) := by
    refine ⟨⟨x, h.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h.2 y hy
  exact h1.csSup_eq.symm

/-! ### Example 2.1.3: the set of available products is a parameter -/

/-- The feasible consumption vectors when only the products in `I` are available (Topkis, Example
2.1.3, p. 9). -/
def availableChoices {ι : Type*} (X : Set (ι → ℝ)) (I : Set ι) : Set (ι → ℝ) :=
  {x | x ∈ X ∧ ∀ i ∉ I, x i = 0}

/-- The feasible sets of Example 2.1.3 are the sections of one set of pairs. -/
theorem availableChoices_eq_sectionAt {ι : Type*} (X : Set (ι → ℝ)) :
    availableChoices X =
      sectionAt {q : (ι → ℝ) × Set ι | q.1 ∈ X ∧ ∀ i ∉ q.2, q.1 i = 0} := rfl

/-- Consuming nothing is feasible for every set of available products (Topkis, p. 9). -/
theorem availableChoices_nonempty {ι : Type*} {X : Set (ι → ℝ)} (h0 : 0 ∈ X) (I : Set ι) :
    (availableChoices X I).Nonempty := ⟨0, h0, fun _ _ => rfl⟩

/-- **Example 2.1.3** (Topkis, p. 9): choosing the levels `x_I` of the available products, with the
other levels equal to `0`, is the same as choosing `x` in `X` with `x_i = 0` for the products that
are not available. -/
theorem example_2_1_3 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} {I : Set ι}
    {a : I → ℝ} :
    a ∈ optimalSolutions (fun a y => f (joinCoords I a y)) (partialChoices X I) 0 ↔
      joinCoords I a 0 ∈ argmaxOn f (availableChoices X I) := by
  have h : {x | x ∈ X ∧ coordProj Iᶜ x = 0} = availableChoices X I := by
    ext x
    exact and_congr_right fun _ => ⟨fun h i hi => congrFun h ⟨i, hi⟩,
      fun h => funext fun i => h i i.2⟩
  rw [example_2_1_1, h]

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strictly increasing optimal selections

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 79-80: Theorem 2.8.5 (Amir), which
strengthens the hypotheses of Theorem 2.8.4 so that a component of the optimal solution increases
strictly.

The general statement `theorem_2_8_5_within` uses a derivative of `f x t` in `x` within the convex
set `X`, so that `f` need not be defined outside `X`; `theorem_2_8_5` is the statement with partial
derivatives. That `X` is a sublattice is not needed.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- Directional derivatives are ordered as the increments of two functions along a segment. -/
theorem strict_derivative_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : E → ℝ}
    {g' h' : E →L[ℝ] ℝ} {X : Set E} {x y e : E} {ε' : ℝ} (hε : 0 < ε')
    (hg : HasFDerivWithinAt g g' X x) (hh : HasFDerivWithinAt h h' X y)
    (hx : ∀ ε ∈ Set.Icc 0 ε', x + ε • e ∈ X) (hy : ∀ ε ∈ Set.Icc 0 ε', y + ε • e ∈ X)
    (hle : ∀ ε ∈ Set.Icc 0 ε', g (x + ε • e) - g x ≤ h (y + ε • e) - h y) : g' e ≤ h' e := by
  have ray : ∀ z : E, HasDerivWithinAt (fun ε : ℝ => z + ε • e) e (Set.Icc 0 ε') 0 := fun z => by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z).hasDerivWithinAt
  have h0 : ∀ z : E, z + (0 : ℝ) • e = z := fun z => by simp
  have d1 := HasFDerivWithinAt.comp_hasDerivWithinAt (l := g) (0 : ℝ)
    (by rw [h0]; exact hg) (ray x) hx
  have d2 := HasFDerivWithinAt.comp_hasDerivWithinAt (l := h) (0 : ℝ)
    (by rw [h0]; exact hh) (ray y) hy
  have d := hasDerivWithinAt_iff_tendsto_slope.1 (d2.sub d1)
  have hset : Set.Icc (0 : ℝ) ε' \ {0} = Set.Ioc 0 ε' := Set.Icc_sdiff_left
  rw [hset, nhdsWithin_Ioc_eq_nhdsGT hε] at d
  have hpos : 0 ≤ h' e - g' e := by
    refine ge_of_tendsto d ?_
    filter_upwards [Ioc_mem_nhdsGT hε] with ε h1
    have h2 := hle ε ⟨h1.1.le, h1.2⟩
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [h1.1])
    simp only [Pi.sub_apply, Function.comp_apply, h0]
    linarith
  linarith

/-- A maximum along a segment that starts at the maximizer has a derivative that is not positive. -/
theorem strict_derivative_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {X : Set E} {x e : E} {ε' : ℝ} (hε : 0 < ε')
    (hg : HasFDerivWithinAt g g' X x) (hx : ∀ ε ∈ Set.Icc 0 ε', x + ε • e ∈ X)
    (hle : ∀ ε ∈ Set.Icc 0 ε', g (x + ε • e) ≤ g x) : g' e ≤ 0 := by
  have h := strict_derivative_le hε hg (hasFDerivWithinAt_const (0 : ℝ) x X) hx hx
    fun ε h1 => by linarith [hle ε h1]
  simpa using h

/-- If the partial derivatives of `f x t` in the components of `x` are strictly increasing in `t` on
a convex set `X`, then `f` has strictly increasing differences on `X × D` (Topkis, proof of Theorem
2.8.5, p. 79). -/
theorem claim_2_8_strictIncreasingDiff_of_derivative {ι τ : Type*} [Finite ι] [DecidableEq ι]
    [Preorder τ] {f : (ι → ℝ) → τ → ℝ} {f' : (ι → ℝ) → τ → ((ι → ℝ) →L[ℝ] ℝ)} {X : Set (ι → ℝ)}
    {D : Set τ} (hX : Convex ℝ X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, HasFDerivWithinAt (fun x => f x t) (f' x t) X x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => f' x t (Pi.single i 1)) D) :
    StrictIncreasingDiffOn f (X ×ˢ D) := by
  have := Fintype.ofFinite ι
  rintro x y s t hxy hst ⟨hx, hs⟩ ⟨hy, -⟩ ⟨-, ht⟩ -
  dsimp only at hx hy hs ht
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
  have hseg : Set.MapsTo (fun r : ℝ => x + r • (y - x)) (Set.Icc 0 1) X :=
    fun r hr => hX.add_smul_sub_mem hx hy hr
  have ray : ∀ r : ℝ, HasDerivWithinAt (fun r : ℝ => x + r • (y - x)) (y - x) (Set.Icc 0 1) r :=
    fun r => by simpa using (((hasDerivAt_id r).smul_const (y - x)).const_add x).hasDerivWithinAt
  have hder : ∀ q ∈ D, ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      ((fun x => f x q) ∘ fun r : ℝ => x + r • (y - x)) (f' (x + r • (y - x)) q (y - x))
      (Set.Icc 0 1) r := fun q hq r hr =>
    (hd q hq _ (hseg hr)).comp_hasDerivWithinAt r (ray r) hseg
  have hexp : ∀ L : (ι → ℝ) →L[ℝ] ℝ, L (y - x) = ∑ j, (y j - x j) * L (Pi.single j 1) := by
    intro L
    conv_lhs => rw [← Finset.univ_sum_single (y - x), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (Pi.single j ((y - x) j) : ι → ℝ) = (y j - x j) • Pi.single j (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one, Pi.sub_apply]
    rw [h1, map_smul, smul_eq_mul]
  have hpos : ∀ r ∈ interior (Set.Icc (0 : ℝ) 1),
      0 < f' (x + r • (y - x)) t (y - x) - f' (x + r • (y - x)) s (y - x) := by
    intro r hr
    have hz := hseg (interior_subset hr)
    rw [hexp, hexp, ← Finset.sum_sub_distrib]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have h1 := hmono j _ hz hs ht hst
      have h2 := hle j
      dsimp only at h1
      nlinarith
    · have h1 := hmono i _ hz hs ht hst
      dsimp only at h1
      nlinarith
  have hmain := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1)
    (f := fun r => f (x + r • (y - x)) t - f (x + r • (y - x)) s)
    (fun r hr => ((hder t ht r hr).sub (hder s hs r hr)).continuousWithinAt)
    (fun r hr => ((hder t ht r (interior_subset hr)).sub
      (hder s hs r (interior_subset hr))).mono interior_subset) hpos
  have h1 := hmain (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  simpa using h1

/-- **Theorem 2.8.5** with derivatives within `X` (Topkis, p. 79). Let `X ⊆ ℝⁿ` be convex, let
`S t ⊆ X` be increasing in `t`, let `f x t` be differentiable and supermodular in `x` on `X`, and
let each partial derivative in `x` be strictly increasing in `t`. If `s < t`, `x` and `y` are
maximizers for `s` and `t`, and `x + ε uⁱ ∈ S s` for all small `|ε|` (or `y + ε uⁱ ∈ S t` for all
small `|ε|`), then `x < y` and `x i < y i`. -/
theorem theorem_2_8_5_within {ι τ : Type*} [Finite ι] [DecidableEq ι] [Preorder τ]
    {f : (ι → ℝ) → τ → ℝ} {f' : (ι → ℝ) → τ → ((ι → ℝ) →L[ℝ] ℝ)} {S : τ → Set (ι → ℝ)}
    {D : Set τ} {X : Set (ι → ℝ)} (hX : Convex ℝ X) (hS : IncreasingCorrOn S D)
    (hSX : ∀ t ∈ D, S t ⊆ X) (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, HasFDerivWithinAt (fun x => f x t) (f' x t) X x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => f' x t (Pi.single i 1)) D)
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) {x y : ι → ℝ}
    (hx : x ∈ optimalSolutions f S s) (hy : y ∈ optimalSolutions f S t) {i : ι}
    (hi : (∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → x + ε • Pi.single i 1 ∈ S s) ∨
      ∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → y + ε • Pi.single i 1 ∈ S t) :
    x < y ∧ x i < y i := by
  have := Fintype.ofFinite ι
  have hxy : x ≤ y := theorem_2_8_4 hS hSX hf
    (claim_2_8_strictIncreasingDiff_of_derivative hX hd hmono) hs ht hst hx hy
  suffices h : x i < y i from ⟨Pi.lt_def.2 ⟨hxy, i, h⟩, h⟩
  by_contra hcon
  have heq : x i = y i := le_antisymm (hxy i) (not_lt.1 hcon)
  have hxX := hSX s hs hx.1
  have hyX := hSX t ht hy.1
  have hst' := hmono i y hyX hs ht hst
  have hst'' := hmono i x hxX hs ht hst
  dsimp only at hst' hst''
  rcases hi with ⟨ε', hε, h⟩ | ⟨ε', hε, h⟩
  · -- moving `x` up in coordinate `i` moves `y` up by the same amount
    have hup : ∀ ε ∈ Set.Icc 0 ε', x + ε • Pi.single i 1 ∈ S s := fun ε h1 =>
      h ε (by rw [abs_of_nonneg h1.1]; exact h1.2)
    have hdown : ∀ ε ∈ Set.Icc 0 ε', x + ε • -Pi.single i 1 ∈ S s := fun ε h1 => by
      have h2 := h (-ε) (by rw [abs_neg, abs_of_nonneg h1.1]; exact h1.2)
      rwa [neg_smul, ← smul_neg] at h2
    have hsup : ∀ ε ∈ Set.Icc 0 ε', (x + ε • Pi.single i 1) ⊔ y = y + ε • Pi.single i 1 := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hinf : ∀ ε ∈ Set.Icc 0 ε', (x + ε • Pi.single i 1) ⊓ y = x := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hyup : ∀ ε ∈ Set.Icc 0 ε', y + ε • Pi.single i 1 ∈ S t := fun ε h1 =>
      hsup ε h1 ▸ (hS hs ht hst.le (hup ε h1) hy.1).2
    have h1 : f' x s (-Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd s hs x hxX)
      (fun ε h1 => hSX s hs (hdown ε h1)) fun ε h1 => hx.2 _ (hdown ε h1)
    have h2 : f' x s (Pi.single i 1) ≤ f' y s (Pi.single i 1) :=
      strict_derivative_le hε (hd s hs x hxX) (hd s hs y hyX)
        (fun ε h1 => hSX s hs (hup ε h1)) (fun ε h1 => hSX t ht (hyup ε h1)) fun ε h1 => by
          have h3 := hf s hs (hSX s hs (hup ε h1)) hyX
          rw [hsup ε h1, hinf ε h1] at h3
          linarith
    have h3 : f' y t (Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd t ht y hyX)
      (fun ε h1 => hSX t ht (hyup ε h1)) fun ε h1 => hy.2 _ (hyup ε h1)
    rw [map_neg] at h1
    linarith
  · -- moving `y` down in coordinate `i` moves `x` down by the same amount
    have hup : ∀ ε ∈ Set.Icc 0 ε', y + ε • Pi.single i 1 ∈ S t := fun ε h1 =>
      h ε (by rw [abs_of_nonneg h1.1]; exact h1.2)
    have hdown : ∀ ε ∈ Set.Icc 0 ε', y + ε • -Pi.single i 1 ∈ S t := fun ε h1 => by
      have h2 := h (-ε) (by rw [abs_neg, abs_of_nonneg h1.1]; exact h1.2)
      rwa [neg_smul, ← smul_neg] at h2
    have hinf : ∀ ε ∈ Set.Icc 0 ε', x ⊓ (y + ε • -Pi.single i 1) = x + ε • -Pi.single i 1 := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hsup : ∀ ε ∈ Set.Icc 0 ε', x ⊔ (y + ε • -Pi.single i 1) = y := by
      intro ε h1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [heq, h1.1]
      · simp [hj, hxy j]
    have hxdown : ∀ ε ∈ Set.Icc 0 ε', x + ε • -Pi.single i 1 ∈ S s := fun ε h1 =>
      hinf ε h1 ▸ (hS hs ht hst.le hx.1 (hdown ε h1)).1
    have h1 : f' y t (Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd t ht y hyX)
      (fun ε h1 => hSX t ht (hup ε h1)) fun ε h1 => hy.2 _ (hup ε h1)
    have h2 : f' y s (-Pi.single i 1) ≤ f' x s (-Pi.single i 1) :=
      strict_derivative_le hε (hd s hs y hyX) (hd s hs x hxX)
        (fun ε h1 => hSX t ht (hdown ε h1)) (fun ε h1 => hSX s hs (hxdown ε h1)) fun ε h1 => by
          have h3 := hf s hs hxX (hSX t ht (hdown ε h1))
          rw [hsup ε h1, hinf ε h1] at h3
          linarith
    have h3 : f' x s (-Pi.single i 1) ≤ 0 := strict_derivative_nonpos hε (hd s hs x hxX)
      (fun ε h1 => hSX s hs (hxdown ε h1)) fun ε h1 => hx.2 _ (hxdown ε h1)
    rw [map_neg, map_neg] at h2
    rw [map_neg] at h3
    linarith

/-- **Theorem 2.8.5** (Topkis, p. 79; Amir). Let `X ⊆ ℝⁿ` be convex, let `S t ⊆ X` be increasing in
`t`, let `f x t` be differentiable and supermodular in `x` on `X`, and let `∂f(x, t)/∂xᵢ` be
strictly increasing in `t` for each `i` and `x ∈ X`. If `s < t`, `x` and `y` are maximizers for `s`
and `t`, and `x + ε uⁱ ∈ S s` for all small `|ε|` (or `y + ε uⁱ ∈ S t` for all small `|ε|`), then
`x < y` and `x i < y i`. -/
theorem theorem_2_8_5 {ι τ : Type*} [Finite ι] [DecidableEq ι] [Preorder τ]
    {f : (ι → ℝ) → τ → ℝ} {S : τ → Set (ι → ℝ)} {D : Set τ} {X : Set (ι → ℝ)} (hX : Convex ℝ X)
    (hS : IncreasingCorrOn S D) (hSX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, DifferentiableAt ℝ (fun x => f x t) x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => partialDeriv (fun x => f x t) i x) D)
    {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) {x y : ι → ℝ}
    (hx : x ∈ optimalSolutions f S s) (hy : y ∈ optimalSolutions f S t) {i : ι}
    (hi : (∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → x + ε • Pi.single i 1 ∈ S s) ∨
      ∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → y + ε • Pi.single i 1 ∈ S t) :
    x < y ∧ x i < y i := by
  refine theorem_2_8_5_within (f' := fun x t => fderiv ℝ (fun x => f x t) x) hX hS hSX hf
    (fun t ht x hx => (hd t ht x hx).hasFDerivAt.hasFDerivWithinAt) (fun i x hx => ?_) hs ht hst
    hx hy hi
  intro s hs t ht hst
  have h1 := hmono i x hx hs ht hst
  simp only [partialDeriv_eq_fderiv (hd s hs x hx), partialDeriv_eq_fderiv (hd t ht x hx)] at h1
  exact h1

/-- Under the hypotheses of Theorem 2.8.5, a selection of maximizers that can be moved a little in
both directions of the `i`-th coordinate within the feasible set has a strictly increasing `i`-th
coordinate, on the parameters for which there is a maximizer (Topkis, p. 79). -/
theorem theorem_2_8_5_selection {ι τ : Type*} [Finite ι] [DecidableEq ι] [Preorder τ]
    {f : (ι → ℝ) → τ → ℝ} {S : τ → Set (ι → ℝ)} {D : Set τ} {X : Set (ι → ℝ)} (hX : Convex ℝ X)
    (hS : IncreasingCorrOn S D) (hSX : ∀ t ∈ D, S t ⊆ X)
    (hf : ∀ t ∈ D, SupermodularOn (fun x => f x t) X)
    (hd : ∀ t ∈ D, ∀ x ∈ X, DifferentiableAt ℝ (fun x => f x t) x)
    (hmono : ∀ i, ∀ x ∈ X, StrictMonoOn (fun t => partialDeriv (fun x => f x t) i x) D)
    {x : τ → ι → ℝ}
    (hx : ∀ t ∈ D, (optimalSolutions f S t).Nonempty → x t ∈ optimalSolutions f S t) {i : ι}
    (hi : ∀ t ∈ solvableSet f S D,
      ∃ ε' > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε' → x t + ε • Pi.single i 1 ∈ S t) :
    StrictMonoOn x (solvableSet f S D) ∧ StrictMonoOn (fun t => x t i) (solvableSet f S D) := by
  have h : ∀ s ∈ solvableSet f S D, ∀ t ∈ solvableSet f S D, s < t → x s < x t ∧ x s i < x t i :=
    fun s hs t ht hst => theorem_2_8_5 hX hS hSX hf hd hmono hs.1 ht.1 hst (hx s hs.1 hs.2)
      (hx t ht.1 ht.2) (Or.inl (hi s hs))
  exact ⟨fun s hs t ht hst => (h s hs t ht hst).1, fun s hs t ht hst => (h s hs t ht hst).2⟩

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The sufficient conditions on products of chains

Topkis, *Supermodularity and Complementarity*, Section 2.8.1, pp. 76-77: what the conditions of
Theorems 2.8.1 and 2.8.2 on the objective function say when the decision variable and the parameter
are vectors.

* `claim_2_8_product_conditions_iff`: the conditions of Theorem 2.8.1 hold exactly when each pair of
  components of `x`, and each component of `x` with each component of `t`, has increasing
  differences.
* `claim_2_8_derivatives_theorem_2_8_1`, `claim_2_8_derivatives_theorem_2_8_2`: sufficient
  conditions by the signs of second partial derivatives.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- A real function on a finite product that is increasing in each coordinate is increasing. -/
theorem conditions_monotoneOn_box {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {A : ∀ i, Set (X i)} {g : (∀ i, X i) → ℝ}
    (h : ∀ i, ∀ x ∈ Set.univ.pi A, MonotoneOn (fun a => g (Function.update x i a)) (A i)) :
    MonotoneOn g (Set.univ.pi A) := by
  have := Fintype.ofFinite ι
  intro x hx y hy hxy
  have key : ∀ s : Finset ι, g x ≤ g (s.piecewise y x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hz := piecewise_mem_box hy hx s
      have h1 := h i _ hz (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)) (hxy i)
      have h2 : Function.update (s.piecewise y x) i (x i) = s.piecewise y x := by
        rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
      dsimp only at h1
      rw [h2] at h1
      rw [Finset.piecewise_insert]
      exact ih.trans h1
  simpa using key Finset.univ

/-- Increasing differences in `(x, t)` on a product of finite products are increasing differences of
each component of `x` with each component of `t`. -/
theorem conditions_increasingDiff_box_iff {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {X : ι → Type*} {Y : κ → Type*} [∀ i, Preorder (X i)] [∀ j, Preorder (Y j)]
    {f : (∀ i, X i) → (∀ j, Y j) → ℝ} {A : ∀ i, Set (X i)} {B : ∀ j, Set (Y j)} :
    IncreasingDiffOn f (Set.univ.pi A ×ˢ Set.univ.pi B) ↔
      ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B, IncreasingDiffOn
        (fun a b => f (Function.update x i a) (Function.update t j b)) (A i ×ˢ B j) := by
  constructor
  · intro h i j x hx t ht a a' b b' haa hbb h1 h2 h3 h4
    exact h (Function.update_mono haa) (Function.update_mono hbb)
      ⟨update_mem_box hx h1.1, update_mem_box ht h1.2⟩
      ⟨update_mem_box hx h2.1, update_mem_box ht h2.2⟩
      ⟨update_mem_box hx h3.1, update_mem_box ht h3.2⟩
      ⟨update_mem_box hx h4.1, update_mem_box ht h4.2⟩
  · intro h x y s t hxy hst h1 h2 h3 _
    refine conditions_monotoneOn_box (g := fun z => f z t - f z s)
      (fun i z hz a ha a' ha' haa => ?_) h1.1 h2.1 hxy
    have h5 := conditions_monotoneOn_box (A := B)
      (g := fun r => f (Function.update z i a') r - f (Function.update z i a) r)
      (fun j r hr b hb b' hb' hbb => ?_) h1.2 h3.2 hst
    · dsimp only at h5 ⊢
      linarith
    · have h6 := h i j z hz r hr haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩
      dsimp only at h6 ⊢
      linarith

/-- When `X` and `T` are product sets, the conditions of Theorem 2.8.1 on the objective function
hold exactly when each pair of components of the decision variable `x` are complements and each
component of `x` is complementary with each component of the parameter `t` (Topkis, p. 76). Nothing
is required of pairs of components of `t`. -/
theorem claim_2_8_product_conditions_iff {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {X : ι → Type*} {Y : κ → Type*} [∀ i, LinearOrder (X i)]
    [∀ j, Preorder (Y j)] {f : (∀ i, X i) → (∀ j, Y j) → ℝ} {A : ∀ i, Set (X i)}
    {B : ∀ j, Set (Y j)} :
    ((∀ t ∈ Set.univ.pi B, SupermodularOn (fun x => f x t) (Set.univ.pi A)) ∧
      IncreasingDiffOn f (Set.univ.pi A ×ˢ Set.univ.pi B)) ↔
    (∀ t ∈ Set.univ.pi B, IncreasingDiffPiOn (fun x => f x t) (Set.univ.pi A)) ∧
      ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B, IncreasingDiffOn
        (fun a b => f (Function.update x i a) (Function.update t j b)) (A i ×ˢ B j) :=
  and_congr (forall₂_congr fun _ _ => corollary_2_6_1_box) conditions_increasingDiff_box_iff

/-! ### Second partial derivatives -/

/-- A convex set of real numbers with two distinct points has an interior point. -/
theorem conditions_interior_nonempty {A : Set ℝ} (hA : Convex ℝ A) {a b : ℝ} (ha : a ∈ A)
    (hb : b ∈ A) (hab : a < b) : (interior A).Nonempty := by
  have h : Set.Ioo a b ⊆ interior A :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans (hA.ordConnected.out ha hb)) isOpen_Ioo
  exact (Set.nonempty_Ioo.2 hab).mono h

/-- A function of two real variables with a nonnegative mixed second derivative on a product of
convex sets has increasing differences there; the convex sets may be single points. -/
theorem conditions_increasingDiff_of_deriv2 {g : ℝ → ℝ → ℝ} {A B : Set ℝ} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hd : ∀ a ∈ A, ∀ b ∈ B, DifferentiableAt ℝ (fun x => g x b) a)
    (hd2 : ∀ a ∈ A, ∀ b ∈ B, DifferentiableAt ℝ (fun s => deriv (fun x => g x s) a) b)
    (h : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ deriv (fun s => deriv (fun x => g x s) a) b) :
    IncreasingDiffOn g (A ×ˢ B) := by
  intro x y s t hxy hst h1 h2 h3 h4
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  exact (increasingDiffOn_iff_deriv2 hA (conditions_interior_nonempty hA h1.1 h2.1 hxy') hB
    (conditions_interior_nonempty hB h1.2 h3.2 hst') hd hd2).2 h hxy hst h1 h2 h3 h4

/-- A function on a finite product of convex sets of real numbers whose mixed second partial
derivatives are nonnegative is supermodular. The convex sets may be single points. -/
theorem conditions_supermodular_of_deriv2 {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {A : ι → Set ℝ} (hA : ∀ i, Convex ℝ (A i))
    (hd : ∀ i, ∀ x ∈ Set.univ.pi A, DifferentiableAt ℝ (fun a => g (Function.update x i a)) (x i))
    (hd2 : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun b => partialDeriv g i (Function.update x j b)) (x j))
    (h : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ Set.univ.pi A, 0 ≤ partialDeriv (partialDeriv g i) j x) :
    SupermodularOn g (Set.univ.pi A) := by
  refine corollary_2_6_1_box.2 (increasingDiffPiOn_box_iff.2 fun i j hij z hz => ?_)
  have hmem : ∀ a ∈ A i, ∀ b ∈ A j,
      Function.update (Function.update z i a) j b ∈ Set.univ.pi A :=
    fun a ha b hb => update_mem_box (update_mem_box hz ha) hb
  have hup : ∀ a b c, Function.update (Function.update (Function.update z i a) j b) i c =
      Function.update (Function.update z i c) j b := fun a b c => by
    rw [Function.update_comm hij.symm, Function.update_idem]
  have hval : ∀ a b, Function.update (Function.update z i a) j b i = a := fun a b => by
    simp [hij]
  have hder : ∀ a b, deriv (fun c => g (Function.update (Function.update z i c) j b)) a =
      partialDeriv g i (Function.update (Function.update z i a) j b) := fun a b => by
    simp only [partialDeriv, hup, hval]
  have key : IncreasingDiffOn (fun a b => g (Function.update (Function.update z i a) j b))
      (A i ×ˢ A j) := by
    refine conditions_increasingDiff_of_deriv2 (hA i) (hA j) (fun a ha b hb => ?_)
      (fun a ha b hb => ?_) fun a ha b hb => ?_
    · have h1 := hd i _ (hmem a ha b hb)
      simpa only [hup, hval] using h1
    · have h1 := hd2 hij _ (hmem a ha b hb)
      simpa only [hder, Function.update_idem, Function.update_self] using h1
    · have h1 := h hij _ (hmem a ha b hb)
      rw [partialDeriv] at h1
      simpa only [hder, Function.update_idem, Function.update_self] using h1
  intro a ha a' ha' haa b hb b' hb' hbb
  exact key haa hbb ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩

/-- The conditions of Theorem 2.8.1 from second partial derivatives (Topkis, p. 77). Let `X × T` be
contained in a product of convex sets of real numbers on which `f` has the partial derivatives
below. If `∂²f/∂xᵢ∂xₖ ≥ 0` for `i ≠ k` and `∂²f/∂xᵢ∂tⱼ ≥ 0` for all `i` and `j`, then `f x t` is
supermodular in `x` on `X` and has increasing differences on `X × T`. -/
theorem claim_2_8_derivatives_theorem_2_8_1 {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {f : (ι → ℝ) → (κ → ℝ) → ℝ} {A : ι → Set ℝ} {B : κ → Set ℝ}
    {X : Set (ι → ℝ)} {T : Set (κ → ℝ)} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (hX : X ⊆ Set.univ.pi A) (hT : T ⊆ Set.univ.pi B)
    (hd : ∀ t ∈ Set.univ.pi B, ∀ i, ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun a => f (Function.update x i a) t) (x i))
    (hxx : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x t) i (Function.update x k b)) (x k))
    (hxt : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x (Function.update t j b)) i x) (t j))
    (h1 : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      0 ≤ partialDeriv (partialDeriv (fun x => f x t) i) k x)
    (h2 : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      0 ≤ partialDeriv (fun t => partialDeriv (fun x => f x t) i x) j t) :
    (∀ t ∈ T, SupermodularOn (fun x => f x t) X) ∧ IncreasingDiffOn f (X ×ˢ T) := by
  constructor
  · exact fun t ht => (conditions_supermodular_of_deriv2 hA (hd t (hT ht)) (hxx t (hT ht))
      (h1 t (hT ht))).mono hX
  · refine IncreasingDiffOn.mono ?_ (Set.prod_mono hX hT)
    refine conditions_increasingDiff_box_iff.2 fun i j x hx t ht => ?_
    have hder : ∀ a s, deriv (fun c => f (Function.update x i c) s) a =
        partialDeriv (fun x => f x s) i (Function.update x i a) := fun a s =>
      (partialDeriv_update (fun x => f x s) i x a).symm
    refine conditions_increasingDiff_of_deriv2 (hA i) (hB j) (fun a ha b hb => ?_)
      (fun a ha b hb => ?_) fun a ha b hb => ?_
    · have h3 := hd _ (update_mem_box ht hb) i _ (update_mem_box hx ha)
      simpa only [Function.update_idem, Function.update_self] using h3
    · have h3 := hxt i j _ (update_mem_box hx ha) _ (update_mem_box ht hb)
      simpa only [hder, Function.update_idem, Function.update_self] using h3
    · have h3 := h2 i j _ (update_mem_box hx ha) _ (update_mem_box ht hb)
      rw [partialDeriv] at h3
      simpa only [hder, Function.update_idem, Function.update_self] using h3

/-- The conditions of Theorem 2.8.2 from second partial derivatives (Topkis, p. 77). If, in addition
to the conditions for Theorem 2.8.1, `∂²f/∂tⱼ∂tₖ ≥ 0` for `j ≠ k`, then `f x t` is supermodular in
`(x, t)` on every subset `S` of the product. -/
theorem claim_2_8_derivatives_theorem_2_8_2 {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {f : (ι → ℝ) → (κ → ℝ) → ℝ} {A : ι → Set ℝ} {B : κ → Set ℝ}
    {S : Set ((ι → ℝ) × (κ → ℝ))} (hA : ∀ i, Convex ℝ (A i)) (hB : ∀ j, Convex ℝ (B j))
    (hS : S ⊆ Set.univ.pi A ×ˢ Set.univ.pi B)
    (hd : ∀ t ∈ Set.univ.pi B, ∀ i, ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun a => f (Function.update x i a) t) (x i))
    (hxx : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x t) i (Function.update x k b)) (x k))
    (hxt : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => partialDeriv (fun x => f x (Function.update t j b)) i x) (t j))
    (hd' : ∀ x ∈ Set.univ.pi A, ∀ j, ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => f x (Function.update t j b)) (t j))
    (htt : ∀ x ∈ Set.univ.pi A, ∀ ⦃j k⦄, j ≠ k → ∀ t ∈ Set.univ.pi B,
      DifferentiableAt ℝ (fun b => partialDeriv (f x) j (Function.update t k b)) (t k))
    (h1 : ∀ t ∈ Set.univ.pi B, ∀ ⦃i k⦄, i ≠ k → ∀ x ∈ Set.univ.pi A,
      0 ≤ partialDeriv (partialDeriv (fun x => f x t) i) k x)
    (h2 : ∀ i j, ∀ x ∈ Set.univ.pi A, ∀ t ∈ Set.univ.pi B,
      0 ≤ partialDeriv (fun t => partialDeriv (fun x => f x t) i x) j t)
    (h3 : ∀ x ∈ Set.univ.pi A, ∀ ⦃j k⦄, j ≠ k → ∀ t ∈ Set.univ.pi B,
      0 ≤ partialDeriv (partialDeriv (f x) j) k t) :
    SupermodularOn (fun p : (ι → ℝ) × (κ → ℝ) => f p.1 p.2) S := by
  obtain ⟨h4, h5⟩ := claim_2_8_derivatives_theorem_2_8_1 hA hB Set.Subset.rfl Set.Subset.rfl hd hxx
    hxt h1 h2
  exact (theorem_2_6_2_prod (isSublattice_box fun i => example_2_2_5_a (A i))
    (isSublattice_box fun j => example_2_2_5_a (B j)) h5 h4 fun x hx =>
      conditions_supermodular_of_deriv2 hB (hd' x hx) (htt x hx) (h3 x hx)).mono hS

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Necessary conditions for increasing optimal solutions

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 83-91.

* Theorem 2.8.8: a function on a sublattice of `ℝⁿ` is supermodular if, on each sublattice, any two
  price vectors admit monotone optimal solutions.
* Theorems 2.8.10 and 2.8.11: the converses of Theorem 2.8.1, by linear perturbations.
* Theorems 2.8.13 and 2.8.14 (Milgrom and Shannon): the ordinal conditions of Theorem 2.8.6 are
  necessary.

The theorems on selections use `HasIncreasingSelectionOn`. Each has a version (`_solutions`) for
increasing sets of optimal solutions, and a characterization (`_iff`) that includes the
corresponding sufficient condition. In Theorem 2.8.8 the set `T` of the book is `ℝⁿ`.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Increasing selections on two parameters -/

/-- The correspondence `M` has an **increasing selection** on the set `D` of parameters
(Topkis, p. 35). -/
def HasIncreasingSelectionOn {α τ : Type*} [Preorder α] [Preorder τ] (M : τ → Set α) (D : Set τ) :
    Prop :=
  ∃ x : τ → α, IsSelectionOn x M D ∧ MonotoneOn x D

/-- An increasing selection on two parameters `s < t` is a pair of ordered points. -/
theorem necessary_selection_pair_iff {α τ : Type*} [Preorder α] [PartialOrder τ] {M : τ → Set α}
    {s t : τ} (hst : s < t) :
    HasIncreasingSelectionOn M {s, t} ↔ ∃ a ∈ M s, ∃ b ∈ M t, a ≤ b := by
  classical
  constructor
  · rintro ⟨x, hx, hm⟩
    exact ⟨x s, hx s (Or.inl rfl), x t, hx t (Or.inr rfl), hm (Or.inl rfl) (Or.inr rfl) hst.le⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨fun r => if r = s then a else b, ?_, ?_⟩
    · rintro r (rfl | rfl)
      · simpa using ha
      · simpa [hst.ne'] using hb
    · rintro r (rfl | rfl) q (rfl | rfl) hrq
      · exact le_rfl
      · simpa [hst.ne'] using hab
      · exact absurd hrq hst.not_ge
      · exact le_rfl

/-- **Increasing optimal selections are weaker than increasing sets of optimal solutions**
(Topkis, p. 84): if `M` is increasing on two parameters at which its values are nonempty, then it
has an increasing selection on them. -/
theorem claim_2_8_selection_of_solutions {α τ : Type*} [Lattice α] [PartialOrder τ]
    {M : τ → Set α} {s t : τ} (h : IncreasingCorrOn M {s, t}) (hs : (M s).Nonempty)
    (ht : (M t).Nonempty) : HasIncreasingSelectionOn M {s, t} := by
  classical
  have key : ∀ q r : τ, q < r → IncreasingCorrOn M {q, r} → (M q).Nonempty → (M r).Nonempty →
      HasIncreasingSelectionOn M {q, r} := by
    rintro q r hqr h ⟨a, ha⟩ ⟨b, hb⟩
    exact (necessary_selection_pair_iff hqr).2
      ⟨a ⊓ b, (h (Or.inl rfl) (Or.inr rfl) hqr.le ha hb).1, b, hb, inf_le_right⟩
  by_cases h1 : s ≤ t
  · rcases h1.eq_or_lt with rfl | h1
    · obtain ⟨a, ha⟩ := hs
      refine ⟨fun _ => a, ?_, fun _ _ _ _ _ => le_rfl⟩
      rintro r (rfl | rfl) <;> exact ha
    · exact key s t h1 h hs ht
  by_cases h2 : t ≤ s
  · rw [Set.pair_comm] at h ⊢
    exact key t s (h2.lt_of_not_ge h1) h ht hs
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have hne : t ≠ s := fun e => h1 e.ge
  refine ⟨fun r => if r = s then a else b, ?_, ?_⟩
  · rintro r (rfl | rfl)
    · simpa using ha
    · simpa [hne] using hb
  · rintro r (rfl | rfl) q (rfl | rfl) hrq
    exacts [le_rfl, absurd hrq h1, absurd hrq h2, le_rfl]

/-! ### Two-point sublattices -/

/-- Two ordered points form a sublattice. -/
theorem necessary_pair_isSublattice {α : Type*} [Lattice α] {x y : α} (h : x ≤ y) :
    IsSublattice ({x, y} : Set α) := by
  constructor
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]

/-- The pairs `{x, x ⊓ y}` and `{y, x ⊔ y}` are ordered. -/
theorem necessary_pairs_inducedLE {α : Type*} [Lattice α] (x y : α) :
    InducedLE ({x, x ⊓ y} : Set α) {y, x ⊔ y} := by
  have h : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  rintro a (rfl | rfl) b (rfl | rfl)
  · exact ⟨Or.inr rfl, Or.inr rfl⟩
  · exact ⟨Or.inl (inf_eq_left.2 le_sup_left), Or.inr (sup_eq_right.2 le_sup_left)⟩
  · exact ⟨Or.inr (inf_eq_left.2 inf_le_right), Or.inl (sup_eq_right.2 inf_le_right)⟩
  · exact ⟨Or.inr (inf_eq_left.2 h), Or.inr (sup_eq_right.2 h)⟩

/-- The maximizers on two points, when the first is strictly better. -/
theorem necessary_argmax_pair {α β : Type*} [Preorder β] {F : α → β} {x y : α} (h : F y < F x) :
    argmaxOn F {x, y} = {x} := by
  ext z
  constructor
  · rintro ⟨rfl | rfl, hz⟩
    · rfl
    · exact absurd (hz x (Or.inl rfl)) h.not_ge
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro v (rfl | rfl)
    exacts [le_rfl, h.le]

/-! ### Theorem 2.8.8 -/

/-- **Theorem 2.8.8** (Topkis, p. 84). Let `f` be a real function on a sublattice `X` of `ℝⁿ`. If
for each sublattice `X'` of `X`, and any two distinct vectors `s` and `t` at which `f x + s · x` and
`f x + t · x` have maximizers on `X'`, there is an increasing selection on `{s, t}` from the sets of
maximizers, then `f` is supermodular on `X`. The book writes `T` for the set of vectors `t`. -/
theorem theorem_2_8_8 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ X' ⊆ X, IsSublattice X' → ∀ s t : ι → ℝ, s ≠ t →
      (argmaxOn (fun x => f x + ∑ i, s i * x i) X').Nonempty →
      (argmaxOn (fun x => f x + ∑ i, t i * x i) X').Nonempty →
      HasIncreasingSelectionOn (fun p : ι → ℝ => argmaxOn (fun x => f x + ∑ i, p i * x i) X')
        {s, t}) :
    SupermodularOn f X := by
  classical
  by_contra hf
  obtain ⟨x, -, y, -, hxy, hyx, hsub, t, ht⟩ := theorem_2_7_3_moreover hX hf
  obtain ⟨i, hi⟩ := not_forall.1 hyx
  rw [not_le] at hi
  set Q : Set (ι → ℝ) := {x, y, x ⊔ y, x ⊓ y} with hQ
  have hxm : x ∈ argmaxOn (fun z => f z + ∑ i, t i * z i) Q := ht ▸ Or.inl rfl
  have hym : y ∈ argmaxOn (fun z => f z + ∑ i, t i * z i) Q := ht ▸ Or.inr rfl
  have hbd : ∀ z ∈ Q, x i ≤ z i ∧ z i ≤ y i := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨le_rfl, hi.le⟩
    · exact ⟨hi.le, le_rfl⟩
    · exact ⟨le_sup_left, sup_le hi.le le_rfl⟩
    · exact ⟨le_inf le_rfl hi.le, inf_le_right⟩
  have e1 : ∀ z : ι → ℝ, ∑ k, (t - Pi.single i 1 : ι → ℝ) k * z k = ∑ k, t k * z k - z i :=
    fun z => by simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have e2 : ∀ z : ι → ℝ, ∑ k, (t + Pi.single i 1 : ι → ℝ) k * z k = ∑ k, t k * z k + z i :=
    fun z => by simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hpos : (0 : ι → ℝ) < Pi.single i 1 := by
    rw [Pi.lt_def]
    exact ⟨Pi.single_nonneg.2 zero_le_one, i, by simp⟩
  have hst : t - Pi.single i 1 < t + Pi.single i 1 :=
    (sub_lt_self t hpos).trans (lt_add_of_pos_right t hpos)
  have hsel := h Q hsub (converses_four_isSublattice x y) _ _ hst.ne
    ⟨x, hxm.1, fun z hz => by
      have := hxm.2 z hz
      simp only [e1] at this ⊢
      linarith [(hbd z hz).1]⟩
    ⟨y, hym.1, fun z hz => by
      have := hym.2 z hz
      simp only [e2] at this ⊢
      linarith [(hbd z hz).2]⟩
  obtain ⟨a, ha, b, hb, hab⟩ := (necessary_selection_pair_iff hst).1 hsel
  have ha1 := ha.2 x hxm.1
  have ha2 := hxm.2 a ha.1
  have hb1 := hb.2 y hym.1
  have hb2 := hym.2 b hb.1
  simp only [e1] at ha1
  simp only [e2] at hb1
  dsimp only at ha2 hb2
  have ha3 : a ∈ ({x, y} : Set (ι → ℝ)) := ht ▸
    ⟨ha.1, fun z hz => (hxm.2 z hz).trans (by dsimp only; linarith [(hbd a ha.1).1])⟩
  have hb3 : b ∈ ({x, y} : Set (ι → ℝ)) := ht ▸
    ⟨hb.1, fun z hz => (hym.2 z hz).trans (by dsimp only; linarith [(hbd b hb.1).2])⟩
  have ha4 : a = x := ha3.resolve_right fun e => by subst e; linarith
  have hb4 : b = y := hb3.resolve_left fun e => by subst e; linarith
  exact hxy (ha4 ▸ hb4 ▸ hab)

/-- **Theorem 2.8.8 with Corollary 2.8.2** (Topkis, p. 84): a function on a sublattice `X` of `ℝⁿ`
is supermodular if and only if, for each sublattice of `X`, the optimal consumption levels for the
utility net of the acquisition cost `p · x` are decreasing in the price vector `p`. -/
theorem theorem_2_8_8_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    SupermodularOn f X ↔ ∀ X' ⊆ X, IsSublattice X' →
      DecreasingCorrOn (fun p : ι → ℝ => argmaxOn (fun x => f x - ∑ i, p i * x i) X')
        {p | (argmaxOn (fun x => f x - ∑ i, p i * x i) X').Nonempty} := by
  have hneg : ∀ p x : ι → ℝ, f x - ∑ i, p i * x i = f x + ∑ i, (-p) i * x i := fun p x => by
    simp [sub_eq_add_neg]
  constructor
  · intro hf X' hsub hX'
    have h1 := theorem_2_8_1_decreasing (f := fun (x p : ι → ℝ) => f x - ∑ i, p i * x i)
      (S := fun _ => X') (D := Set.univ) (X := X')
      (fun _ _ _ _ _ => inducedLE_self_iff.2 hX') (fun _ _ => subset_rfl) (fun p _ => by
        simp only [hneg]
        exact converses_add_separable (fun _ hx _ hy => hf (hsub hx) (hsub hy))
          (claim_2_7_linear_separable _)) (by
        intro x y s t hxy hst _ _ _ _
        have h2 : ∑ i, (t i - s i) * x i ≤ ∑ i, (t i - s i) * y i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (sub_nonneg.2 (hst i))
        simp only [sub_mul, Finset.sum_sub_distrib] at h2
        dsimp only
        linarith)
    exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩
  · intro h
    refine theorem_2_8_8 hX fun X' hsub hX' s t _ hs ht =>
      claim_2_8_selection_of_solutions (fun q hq r hr hqr => ?_) hs ht
    have hne : ∀ q ∈ ({s, t} : Set (ι → ℝ)),
        (argmaxOn (fun x => f x + ∑ i, q i * x i) X').Nonempty := by
      rintro q (rfl | rfl)
      exacts [hs, ht]
    have hne' : ∀ q ∈ ({s, t} : Set (ι → ℝ)),
        (argmaxOn (fun x => f x - ∑ i, (-q) i * x i) X').Nonempty := fun q hq => by
      simp only [hneg, neg_neg]
      exact hne q hq
    have h1 := h X' hsub hX' (hne' r hr) (hne' q hq) (neg_le_neg hqr)
    simpa only [hneg, neg_neg] using h1

/-- **Theorem 2.8.8** (Topkis, p. 84) for sets of optimal solutions: `f` is supermodular if on each
sublattice of `X` the sets of maximizers of `f x - p · x` are decreasing in the price vector. -/
theorem theorem_2_8_8_solutions {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ X' ⊆ X, IsSublattice X' →
      DecreasingCorrOn (fun p : ι → ℝ => argmaxOn (fun x => f x - ∑ i, p i * x i) X')
        {p | (argmaxOn (fun x => f x - ∑ i, p i * x i) X').Nonempty}) :
    SupermodularOn f X := (theorem_2_8_8_iff hX).2 h

/-! ### Theorem 2.8.10 -/

/-- **Theorem 2.8.10** (Topkis, p. 87). Let `f` be a real function on a sublattice `X` of `ℝⁿ`. If
for each vector `p` and all `S₁ ⊑ S₂` in `X` on which `f x + p · x` has maximizers there is an
increasing selection from the two sets of maximizers (a maximizer on `S₁` below a maximizer on
`S₂`), then `f` is supermodular on `X`. Sublattices `S₁` and `S₂` are enough. -/
theorem theorem_2_8_10 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ (p : ι → ℝ) (S₁ S₂ : Set (ι → ℝ)), S₁ ⊆ X → S₂ ⊆ X → IsSublattice S₁ →
      IsSublattice S₂ → InducedLE S₁ S₂ →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₁).Nonempty →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₂).Nonempty →
      ∃ a ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₁,
        ∃ b ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₂, a ≤ b) :
    SupermodularOn f X := by
  intro x hx y hy
  by_contra hcon
  rw [not_le] at hcon
  have hxy : ¬x ≤ y := fun e => by
    rw [sup_eq_right.2 e, inf_eq_left.2 e] at hcon
    linarith
  have hv : y - x ⊔ y ≠ 0 := fun e => hxy ((sub_eq_zero.1 e) ▸ le_sup_left)
  obtain ⟨p, hp⟩ := exists_dot_eq hv ((f (x ⊔ y) - f y + (f x - f (x ⊓ y))) / 2)
  have h1 := converses_separable_eq (claim_2_7_linear_separable p) x y
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hp
  have a1 : argmaxOn (fun z => f z + ∑ i, p i * z i) {x, x ⊓ y} = {x} :=
    necessary_argmax_pair (by linarith)
  have a2 : argmaxOn (fun z => f z + ∑ i, p i * z i) {y, x ⊔ y} = {y} :=
    necessary_argmax_pair (by linarith)
  obtain ⟨a, ha, b, hb, hab⟩ := h p {x, x ⊓ y} {y, x ⊔ y}
    (by rintro z (rfl | rfl); exacts [hx, hX.infClosed hx hy])
    (by rintro z (rfl | rfl); exacts [hy, hX.supClosed hx hy])
    (Set.pair_comm (x ⊓ y) x ▸ necessary_pair_isSublattice inf_le_left)
    (necessary_pair_isSublattice le_sup_right) (necessary_pairs_inducedLE x y)
    (a1 ▸ Set.singleton_nonempty x) (a2 ▸ Set.singleton_nonempty y)
  rw [a1] at ha
  rw [a2] at hb
  exact hxy (ha ▸ hb ▸ hab)

/-! ### Theorem 2.8.11 -/

/-- **Theorem 2.8.11** (Topkis, p. 87). Let `X` be a subset of `ℝⁿ`, `T` an ordered set and `f x t`
a real function. If for each vector `p`, each sublattice `X'` of `X` and any two distinct
parameters at which `f x t + p · x` has maximizers on `X'` there is an increasing selection from the
sets of maximizers, then `f` has increasing differences in `(x, t)` on `X × T`. -/
theorem theorem_2_8_11 {ι τ : Type*} [Fintype ι] [PartialOrder τ] {f : (ι → ℝ) → τ → ℝ}
    {X : Set (ι → ℝ)}
    (h : ∀ (p : ι → ℝ), ∀ X' ⊆ X, IsSublattice X' → ∀ s t : τ, s ≠ t →
      (argmaxOn (fun x => f x s + ∑ i, p i * x i) X').Nonempty →
      (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty →
      HasIncreasingSelectionOn (fun r => argmaxOn (fun x => f x r + ∑ i, p i * x i) X') {s, t}) :
    IncreasingDiffOn f (X ×ˢ Set.univ) := by
  intro x y s t hxy hst hxs hys _ _
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  rcases hst.eq_or_lt with rfl | hst
  · simp
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, hp⟩ := exists_dot_eq (sub_ne_zero.2 hxy.ne)
    ((f y t - f x t + (f y s - f x s)) / 2)
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hp
  have a1 : argmaxOn (fun z => f z s + ∑ i, p i * z i) {x, y} = {y} := by
    rw [Set.pair_comm]
    exact necessary_argmax_pair (by linarith)
  have a2 : argmaxOn (fun z => f z t + ∑ i, p i * z i) {x, y} = {x} :=
    necessary_argmax_pair (by linarith)
  obtain ⟨a, ha, b, hb, hab⟩ := (necessary_selection_pair_iff hst).1
    (h p {x, y} (by rintro z (rfl | rfl); exacts [hxs.1, hys.1])
      (necessary_pair_isSublattice hxy.le) s t hst.ne (by rw [a1]; exact ⟨y, rfl⟩)
      (by rw [a2]; exact ⟨x, rfl⟩))
  rw [a1] at ha
  rw [a2] at hb
  exact hxy.not_ge (ha ▸ hb ▸ hab)

/-! ### Theorem 2.8.13 -/

/-- **Theorem 2.8.13** (Milgrom and Shannon; Topkis, p. 90). Let `f` be a function from a lattice
into a chain. If the sets of maximizers of `f` on `S t` are increasing in `t` for each increasing
collection of feasible sets, then `f` is quasisupermodular. The book quantifies over all ordered
sets `T` of parameters; the chain with two elements is enough. Here `X` is any sublattice of the
lattice; the book's statement is `X = Set.univ`. -/
theorem theorem_2_8_13 {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β} {X : Set α}
    (hX : IsSublattice X)
    (h : ∀ S : Fin 2 → Set α, (∀ t, S t ⊆ X) → (∀ t, (S t).Nonempty) →
      IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn f (S t)) {t | (argmaxOn f (S t)).Nonempty}) :
    QuasisupermodularOn f X := by
  intro x hx y hy
  have h1 := h ![{x, x ⊓ y}, {y, x ⊔ y}] (by
      rw [Fin.forall_fin_two]
      constructor
      · rintro z (rfl | rfl)
        exacts [hx, hX.infClosed hx hy]
      · rintro z (rfl | rfl)
        exacts [hy, hX.supClosed hx hy])
    (by
      rw [Fin.forall_fin_two]
      exact ⟨⟨x, Or.inl rfl⟩, ⟨y, Or.inl rfl⟩⟩)
    (by
      have b1 : InducedLE ({x, x ⊓ y} : Set α) {x, x ⊓ y} := inducedLE_self_iff.2
        (Set.pair_comm (x ⊓ y) x ▸ necessary_pair_isSublattice inf_le_left)
      have b2 : InducedLE ({y, x ⊔ y} : Set α) {y, x ⊔ y} := inducedLE_self_iff.2
        (necessary_pair_isSublattice le_sup_right)
      intro s _ t _ hst
      fin_cases s <;> fin_cases t
      exacts [b1, necessary_pairs_inducedLE x y, absurd hst (by decide), b2])
    (s := 0) (t := 1)
  have h2 : (argmaxOn f {x, x ⊓ y}).Nonempty → (argmaxOn f {y, x ⊔ y}).Nonempty →
      InducedLE (argmaxOn f {x, x ⊓ y}) (argmaxOn f {y, x ⊔ y}) :=
    fun a b => h1 a b zero_le_one
  have hA : f (x ⊓ y) ≤ f x → x ∈ argmaxOn f {x, x ⊓ y} := fun hle => ⟨Or.inl rfl, by
    rintro z (rfl | rfl)
    exacts [le_rfl, hle]⟩
  constructor
  · intro hle
    by_contra hcon
    rw [not_le] at hcon
    have hB : y ∈ argmaxOn f {y, x ⊔ y} := ⟨Or.inl rfl, by
      rintro z (rfl | rfl)
      exacts [le_rfl, hcon.le]⟩
    exact ((h2 ⟨x, hA hle⟩ ⟨y, hB⟩ (hA hle) hB).2.2 y (Or.inl rfl)).not_gt hcon
  · intro hlt
    by_contra hcon
    rw [not_lt] at hcon
    have hB : y ∈ argmaxOn f {y, x ⊔ y} := ⟨Or.inl rfl, by
      rintro z (rfl | rfl)
      exacts [le_rfl, hcon]⟩
    exact ((h2 ⟨x, hA hlt.le⟩ ⟨y, hB⟩ (hA hlt.le) hB).1.2 x (Or.inl rfl)).not_gt hlt

/-- **Theorem 2.8.13** with the hypothesis as printed (Topkis, p. 90): `X` is the whole lattice, and
the sets of maximizers are increasing for every ordered set `T` and every increasing collection of
subsets. -/
theorem theorem_2_8_13_univ {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β}
    (h : ∀ (T : Type) [PartialOrder T] (S : T → Set α), IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn f (S t)) {t | (argmaxOn f (S t)).Nonempty}) :
    QuasisupermodularOn f Set.univ :=
  theorem_2_8_13 isSublattice_univ fun S _ _ hS => h (Fin 2) S hS

/-- **Theorems 2.8.6 and 2.8.13** (Topkis, p. 90): a function from a sublattice `X` into a chain is
quasisupermodular if and only if, for every ordered set of parameters and every increasing
collection of subsets of `X`, the sets of maximizers are increasing. -/
theorem theorem_2_8_13_iff {α β : Type*} [Lattice α] [LinearOrder β] {f : α → β} {X : Set α}
    (hX : IsSublattice X) :
    QuasisupermodularOn f X ↔ ∀ (T : Type) [PartialOrder T] (S : T → Set α), (∀ t, S t ⊆ X) →
      IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn f (S t)) {t | (argmaxOn f (S t)).Nonempty} := by
  refine ⟨fun hf T _ S hSX hS => ?_,
    fun h => theorem_2_8_13 hX fun S hSX _ hS => h (Fin 2) S hSX hS⟩
  have h1 := theorem_2_8_6 (f := fun x (_ : T) => f x) hS (fun t _ => hSX t) (fun _ _ => hf)
    fun _ _ _ _ _ _ _ _ _ _ => ⟨id, id⟩
  exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩

/-! ### Theorem 2.8.14 -/

/-- **Theorem 2.8.14** (Milgrom and Shannon; Topkis, p. 91). Let `X` be a lattice, `T` an ordered
set and `f x t` a function into a chain. If for each sublattice `X'` of `X` the sets of maximizers
of `f x t` on `X'` are increasing in `t`, then `f` has the single crossing property in `(x, t)`.
Here `X` is any set in a lattice and the parameters range over any set `D`. -/
theorem theorem_2_8_14 {α τ β : Type*} [Lattice α] [PartialOrder τ] [LinearOrder β]
    {f : α → τ → β} {X : Set α} {D : Set τ}
    (h : ∀ X' ⊆ X, IsSublattice X' → X'.Nonempty →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x t) X')
        {t | t ∈ D ∧ (argmaxOn (fun x => f x t) X').Nonempty}) :
    SingleCrossingOn f (X ×ˢ D) := by
  intro x y s t hxy hst hxs hys hxt _
  have h1 := h {x, y} (by rintro z (rfl | rfl); exacts [hxs.1, hys.1])
    (necessary_pair_isSublattice hxy.le) ⟨x, Or.inl rfl⟩ (s := s) (t := t)
  have hA : f x s ≤ f y s → y ∈ argmaxOn (fun x => f x s) {x, y} := fun hle => ⟨Or.inr rfl, by
    rintro z (rfl | rfl)
    exacts [hle, le_rfl]⟩
  have hB : f y t ≤ f x t → x ∈ argmaxOn (fun x => f x t) {x, y} := fun hle => ⟨Or.inl rfl, by
    rintro z (rfl | rfl)
    exacts [le_rfl, hle]⟩
  constructor
  · intro hle
    by_contra hcon
    rw [not_le] at hcon
    have h2 := (h1 ⟨hxs.2, y, hA hle⟩ ⟨hxt.2, x, hB hcon.le⟩ hst.le (hA hle) (hB hcon.le)).2
    rw [sup_eq_left.2 hxy.le] at h2
    exact (h2.2 x (Or.inl rfl)).not_gt hcon
  · intro hlt
    by_contra hcon
    rw [not_lt] at hcon
    have h2 := (h1 ⟨hxs.2, y, hA hlt.le⟩ ⟨hxt.2, x, hB hcon⟩ hst.le (hA hlt.le) (hB hcon)).1
    rw [inf_eq_right.2 hxy.le] at h2
    exact (h2.2 y (Or.inr rfl)).not_gt hlt

/-- **The ordinal conditions of Theorem 2.8.6 characterize increasing optimal solutions**
(Topkis, p. 90). A function `f x t` into a chain is quasisupermodular in `x` and has the single
crossing property in `(x, t)` if and only if, for every collection of feasible sets that is
increasing in `t` and in a second parameter `k` with two values, the sets of maximizers of `f x t`
are increasing in `(t, k)`. The second parameter moves the feasible set with `f` unchanged, as in
Theorem 2.8.13. -/
theorem claim_2_8_ordinal_characterization {α τ β : Type*} [Lattice α] [PartialOrder τ]
    [LinearOrder β] {f : α → τ → β} {X : Set α} (hX : IsSublattice X) :
    ((∀ t, QuasisupermodularOn (fun x => f x t) X) ∧ SingleCrossingOn f (X ×ˢ Set.univ)) ↔
      ∀ S : τ × Fin 2 → Set α, (∀ q, S q ⊆ X) → IncreasingCorrOn S Set.univ →
        IncreasingCorrOn (fun q => argmaxOn (fun x => f x q.1) (S q))
          {q | (argmaxOn (fun x => f x q.1) (S q)).Nonempty} := by
  constructor
  · rintro ⟨hf, hd⟩ S hSX hS
    have h1 := theorem_2_8_6 (f := fun x (q : τ × Fin 2) => f x q.1) hS (fun t _ => hSX t)
      (fun q _ => hf q.1) (by
        intro x y s t hxy hst a b _ _
        rcases hst.le.1.eq_or_lt with e | e
        · dsimp only
          rw [e]
          exact ⟨id, id⟩
        · exact hd hxy e ⟨a.1, Set.mem_univ _⟩ ⟨b.1, Set.mem_univ _⟩ ⟨a.1, Set.mem_univ _⟩
            ⟨b.1, Set.mem_univ _⟩)
    exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩
  · intro h
    refine ⟨fun t => theorem_2_8_13 hX fun S hSX _ hS => ?_,
      theorem_2_8_14 fun X' hsub hX' _ => ?_⟩
    · have h1 := h (fun q => S q.2) (fun q => hSX q.2)
        fun a _ b _ hab => hS (Set.mem_univ _) (Set.mem_univ _) hab.2
      exact fun a ha b hb hab => h1 (s := (t, a)) (t := (t, b)) ha hb ⟨le_rfl, hab⟩
    · have h1 := h (fun _ => X') (fun _ => hsub) fun _ _ _ _ _ => inducedLE_self_iff.2 hX'
      exact fun a ha b hb hab => h1 (s := (a, 0)) (t := (b, 0)) ha.2 hb.2 ⟨hab, le_rfl⟩

/-! ### The cardinal conditions by increasing optimal solutions -/

/-- **Theorem 2.8.10 for increasing optimal solutions** (Milgrom and Shannon; Topkis, p. 86),
from Theorems 2.6.5 and 2.8.13: `f` is supermodular if for each vector `p` and each increasing pair
of subsets of `X` the sets of maximizers of `f x + p · x` are increasing. -/
theorem theorem_2_8_10_solutions {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X)
    (h : ∀ (p : ι → ℝ) (S : Fin 2 → Set (ι → ℝ)), (∀ t, S t ⊆ X) → (∀ t, (S t).Nonempty) →
      IncreasingCorrOn S Set.univ →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x + ∑ i, p i * x i) (S t))
        {t | (argmaxOn (fun x => f x + ∑ i, p i * x i) (S t)).Nonempty}) :
    SupermodularOn f X :=
  theorem_2_6_5.1 fun p => theorem_2_8_13 hX (h p)

/-- **Theorem 2.8.11 for increasing optimal solutions** (Milgrom and Shannon; Topkis, p. 86), from
Theorems 2.6.6 and 2.8.14: `f` has increasing differences if for each vector `p` and each sublattice
`X'` of `X` the sets of maximizers of `f x t + p · x` on `X'` are increasing in `t`. -/
theorem theorem_2_8_11_solutions {ι τ : Type*} [Fintype ι] [PartialOrder τ]
    {f : (ι → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} {D : Set τ}
    (h : ∀ (p : ι → ℝ), ∀ X' ⊆ X, IsSublattice X' → X'.Nonempty →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + ∑ i, p i * x i) X')
        {t | t ∈ D ∧ (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty}) :
    IncreasingDiffOn f (X ×ˢ D) :=
  theorem_2_6_6.1 fun p => theorem_2_8_14 (f := fun x t => f x t + ∑ i, p i * x i) (h p)

/-- **Theorem 2.8.10 is a converse of Theorem 2.8.1** (Topkis, p. 86): `f` is supermodular on a
sublattice `X` of `ℝⁿ` if and only if, for each linear perturbation and all sublattices `S₁ ⊑ S₂` of
`X` on which it has maximizers, there is an increasing selection from the sets of maximizers. -/
theorem theorem_2_8_10_iff {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    SupermodularOn f X ↔ ∀ (p : ι → ℝ) (S₁ S₂ : Set (ι → ℝ)), S₁ ⊆ X → S₂ ⊆ X →
      IsSublattice S₁ → IsSublattice S₂ → InducedLE S₁ S₂ →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₁).Nonempty →
      (argmaxOn (fun x => f x + ∑ i, p i * x i) S₂).Nonempty →
      ∃ a ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₁,
        ∃ b ∈ argmaxOn (fun x => f x + ∑ i, p i * x i) S₂, a ≤ b := by
  refine ⟨?_, theorem_2_8_10 hX⟩
  rintro hf p S₁ S₂ h1 h2 - - h12 ⟨a, ha⟩ ⟨b, hb⟩
  have hg := lemma_2_6_5_b (converses_add_separable hf (claim_2_7_linear_separable p))
  exact ⟨a ⊓ b, (problems_inducedLE h12 (fun x hx y hy => hg (h1 hx) (h2 hy)) ha hb).1, b, hb,
    inf_le_right⟩

/-- **The converse of Theorem 2.8.1** (Topkis, p. 86). A function `f x t` on `X × T`, with `X` a
sublattice of `ℝⁿ`, is supermodular in `x` and has increasing differences in `(x, t)` if and only
if, for each vector `p` and each collection of feasible sets in `X` increasing in `t`, the sets of
maximizers of `f x t + p · x` are increasing in `t`. -/
theorem claim_2_8_converse_theorem_2_8_1 {ι τ : Type*} [Fintype ι] [PartialOrder τ]
    {f : (ι → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X) :
    ((∀ t, SupermodularOn (fun x => f x t) X) ∧ IncreasingDiffOn f (X ×ˢ Set.univ)) ↔
      ∀ (p : ι → ℝ) (S : τ → Set (ι → ℝ)), (∀ t, S t ⊆ X) → IncreasingCorrOn S Set.univ →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + ∑ i, p i * x i) (S t))
          {t | (argmaxOn (fun x => f x t + ∑ i, p i * x i) (S t)).Nonempty} := by
  constructor
  · rintro ⟨hf, hd⟩ p S hSX hS
    have h1 := theorem_2_8_1 (f := fun x t => f x t + ∑ i, p i * x i) hS (fun t _ => hSX t)
      (fun t _ => converses_add_separable (hf t) (claim_2_7_linear_separable p)) (by
        intro x y s t hxy hst a b c d
        have := hd hxy hst a b c d
        dsimp only
        linarith)
    exact fun s hs t ht => h1 ⟨Set.mem_univ _, hs⟩ ⟨Set.mem_univ _, ht⟩
  · intro h
    have h1 : ∀ (p : ι → ℝ), ∀ X' ⊆ X, IsSublattice X' →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + ∑ i, p i * x i) X')
          {t | (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty} := fun p X' hsub hX' =>
      h p (fun _ => X') (fun _ => hsub) fun _ _ _ _ _ => inducedLE_self_iff.2 hX'
    refine ⟨fun t => theorem_2_7_3 hX fun X' hsub hX' p => ?_,
      theorem_2_8_11_solutions fun p X' hsub hX' _ a ha b hb =>
        h1 p X' hsub hX' ha.2 hb.2⟩
    by_cases hne : (argmaxOn (fun x => f x t + ∑ i, p i * x i) X').Nonempty
    · exact (h1 p X' hsub hX').isSublattice hne
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isSublattice_empty

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Necessary conditions by separable perturbations

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 87-89: Theorem 2.8.12. The
feasible sets are the sections of one sublattice `S` of `X × T`, and the objective function is
perturbed by all separable functions of the decision variable instead of being maximized on subsets.

* `separable_two_points`: the perturbation in the book's proof.
* `theorem_2_8_12`: the theorem, with monotonicity on the parameters at which the *perturbed*
  problem has a solution. The book prints the parameters at which the problem *without* the
  perturbation has a solution, and with this set the statement is false:
  `theorem_2_8_12_printed_false`.
* `claim_2_8_12_selections`: the version with increasing selections (p. 88).
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- **The perturbation in the proof of Theorem 2.8.12** (Topkis, pp. 88-89). Two problems have
feasible sets `A` and `B` and objective functions `F` and `G` with bounded differences. The points
of `A` whose components are all taken from `x` or `y` are `x` and `x ⊓ y`, and those of `B` are `y`
and `x ⊔ y`. If the supermodular inequality fails for these four points and `y i < x i` for some
`i`, then for some separable `w` the only maximizer of `F + w` on `A` is `x`, and the only
maximizer of `G + w` on `B` is `y`. -/
theorem separable_two_points {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {F G : (∀ i, X i) → ℝ} {A B : Set (∀ i, X i)} {x y : ∀ i, X i} (hx : x ∈ A) (hy : y ∈ B)
    (hinf : x ⊓ y ∈ A) (hsup : x ⊔ y ∈ B)
    (hA : ∀ z ∈ A, (∀ k, z k = x k ∨ z k = y k) → z = x ∨ z = x ⊓ y)
    (hB : ∀ z ∈ B, (∀ k, z k = x k ∨ z k = y k) → z = y ∨ z = x ⊔ y) {i : ι} (hi : y i < x i)
    {γ : ℝ} (hF : ∀ u ∈ A, ∀ v ∈ A, F v - F u < γ / 2) (hG : ∀ u ∈ B, ∀ v ∈ B, G v - G u < γ / 2)
    (hlt : G (x ⊔ y) + F (x ⊓ y) < F x + G y) :
    ∃ w : (∀ i, X i) → ℝ, IsSeparable w ∧ argmaxOn (fun z => F z + w z) A = {x} ∧
      argmaxOn (fun z => G z + w z) B = {y} := by
  classical
  set c := (F x - G y + G (x ⊔ y) - F (x ⊓ y)) / 2 with hc
  let g : ∀ k, X k → ℝ := fun k v =>
    if v = x k then 0 else if v = y k then (if k = i then c else 0) else -γ
  let w : (∀ i, X i) → ℝ := fun z => ∑ k, g k (z k)
  have hwbox : ∀ z : ∀ i, X i, (∀ k, z k = x k ∨ z k = y k) → w z = g i (z i) := by
    intro z hz
    refine Fintype.sum_eq_single i fun k hk => ?_
    rcases hz k with h1 | h1
    · simp [g, h1]
    · simp [g, h1, hk]
  have hgx : g i (x i) = 0 := by simp [g]
  have hgy : g i (y i) = c := by simp [g, hi.ne]
  have wx : w x = 0 := by rw [hwbox x fun _ => Or.inl rfl, hgx]
  have wy : w y = c := by rw [hwbox y fun _ => Or.inr rfl, hgy]
  have wm : w (x ⊓ y) = c := by
    rw [hwbox (x ⊓ y) fun k => min_choice (x k) (y k), Pi.inf_apply, inf_eq_right.2 hi.le, hgy]
  have wj : w (x ⊔ y) = 0 := by
    rw [hwbox (x ⊔ y) fun k => max_choice (x k) (y k), Pi.sup_apply, sup_eq_left.2 hi.le, hgx]
  have hγ : 0 < γ := by linarith [hF x hx x hx]
  have hout : ∀ z : ∀ i, X i, ¬(∀ k, z k = x k ∨ z k = y k) → w z ≤ max c 0 - γ := by
    intro z hz
    obtain ⟨k, hk⟩ := not_forall.1 hz
    rw [not_or] at hk
    have h1 : ∀ l, g l (z l) ≤ (if l = i then max c 0 else 0) + if l = k then -γ else 0 := by
      intro l
      by_cases hl : l = k
      · subst hl
        simp only [g, hk.1, hk.2, ↓reduceIte]
        split_ifs <;> linarith [le_max_right c 0]
      · simp only [g, hl, ↓reduceIte, add_zero]
        split_ifs <;> first | exact le_max_right _ _ | exact le_max_left _ _ | exact le_rfl |
          exact (neg_nonpos.2 hγ.le).trans (le_max_right _ _) | exact neg_nonpos.2 hγ.le
    refine (Finset.sum_le_sum fun l _ => h1 l).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ k]
    simp [sub_eq_add_neg]
  have f1 := hF _ hinf x hx
  have f2 := hF x hx _ hinf
  have g1 := hG _ hsup y hy
  have g2 := hG y hy _ hsup
  refine ⟨w, ⟨g, fun _ => rfl⟩, ?_, ?_⟩
  · have key : ∀ z ∈ A, z ≠ x → F z + w z < F x + w x := by
      intro z hz hzx
      by_cases hb : ∀ k, z k = x k ∨ z k = y k
      · rw [(hA z hz hb).resolve_left hzx, wm, wx]
        linarith
      · have h1 := hout z hb
        have h2 := hF x hx z hz
        rw [wx]
        rcases max_cases c 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 <;> linarith
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · by_contra hne
      exact (hz.2 x hx).not_gt (key z hz.1 hne)
    · rintro rfl
      refine ⟨hx, fun v hv => ?_⟩
      by_cases hvx : v = z
      · rw [hvx]
      · exact (key v hv hvx).le
  · have key : ∀ z ∈ B, z ≠ y → G z + w z < G y + w y := by
      intro z hz hzy
      by_cases hb : ∀ k, z k = x k ∨ z k = y k
      · rw [(hB z hz hb).resolve_left hzy, wj, wy]
        linarith
      · have h1 := hout z hb
        have h2 := hG y hy z hz
        rw [wy]
        rcases max_cases c 0 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 <;> linarith
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · by_contra hne
      exact (hz.2 y hy).not_gt (key z hz.1 hne)
    · rintro rfl
      refine ⟨hy, fun v hv => ?_⟩
      by_cases hvy : v = z
      · rw [hvy]
      · exact (key v hv hvy).le

universe u v w

/-- **Theorem 2.6.3 on a product `X × T`** as it is used in the proof of Theorem 2.8.12 (Topkis,
p. 88): if `F` is not supermodular on a sublattice `S` of `X × T`, with `X` a finite product of
chains and `T` a chain, then the inequality fails for some `x` and `y` in `S` such that the points
of `S` with all components taken from `x` or `y` are `x`, `y`, `x ⊔ y` and `x ⊓ y`. -/
theorem separable_exists_pair_prod {ι : Type w} [Finite ι] {X : ι → Type u}
    [∀ i, LinearOrder (X i)] {T : Type v} [LinearOrder T] {F : (∀ i, X i) × T → ℝ}
    {S : Set ((∀ i, X i) × T)} (hS : IsSublattice S) (hf : ¬SupermodularOn F S) :
    ∃ x ∈ S, ∃ y ∈ S, F (x ⊔ y) + F (x ⊓ y) < F x + F y ∧
      ∀ z ∈ S, (∀ i, z.1 i = x.1 i ∨ z.1 i = y.1 i) → (z.2 = x.2 ∨ z.2 = y.2) →
        z = x ∨ z = y ∨ z = x ⊔ y ∨ z = x ⊓ y := by
  let Y : Option ι → Type (max u v) := fun o =>
    match o with
    | none => ULift.{u} T
    | some i => ULift.{v} (X i)
  let _ : ∀ o, LinearOrder (Y o) := fun o =>
    match o with
    | none => inferInstanceAs (LinearOrder (ULift.{u} T))
    | some i => inferInstanceAs (LinearOrder (ULift.{v} (X i)))
  let φ : (∀ i, X i) × T → ∀ o, Y o := fun p o =>
    match o with
    | none => ULift.up p.2
    | some i => ULift.up (p.1 i)
  let ψ : (∀ o, Y o) → (∀ i, X i) × T := fun q =>
    (fun i => ULift.down (q (some i)), ULift.down (q none))
  have hφ : ∀ q, φ (ψ q) = q := fun q => funext fun o => by cases o <;> rfl
  have hS' : IsSublattice (ψ ⁻¹' S) :=
    ⟨fun _ ha _ hb => hS.supClosed ha hb, fun _ ha _ hb => hS.infClosed ha hb⟩
  have hf' : ¬SupermodularOn (fun q => F (ψ q)) (ψ ⁻¹' S) := fun h =>
    hf fun x hx y hy => h (x := φ x) hx (y := φ y) hy
  obtain ⟨x, hx, y, hy, hlt, hbox⟩ := converses_exists_pair hS' hf'
  refine ⟨ψ x, hx, ψ y, hy, hlt, fun z hz h1 h2 => ?_⟩
  have h3 : φ z ∈ ψ ⁻¹' S ∩ Set.univ.pi fun o => {x o, y o} := by
    refine ⟨hz, fun o _ => ?_⟩
    cases o with
    | none => exact h2.imp (congrArg ULift.up) (congrArg ULift.up)
    | some i => exact (h1 i).imp (congrArg ULift.up) (congrArg ULift.up)
  rw [hbox] at h3
  rcases h3 with h3 | h3 | h3 | h3
  · exact Or.inl (congrArg ψ h3)
  · exact Or.inr (Or.inl (congrArg ψ h3))
  · exact Or.inr (Or.inr (Or.inl (congrArg ψ h3)))
  · exact Or.inr (Or.inr (Or.inr (congrArg ψ h3)))

/-- The common part of `theorem_2_8_12` and `claim_2_8_12_selections`: the sets of maximizers of the
perturbed functions are sublattices, and for any two parameters `s < t` at which there are
maximizers, some maximizer at `s` lies below some maximizer at `t`. -/
theorem separable_necessity {ι τ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)}
    (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2)
    (hsub : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → ∀ t,
      IsSublattice (argmaxOn (fun x => f x t + w x) (sectionAt S t)))
    (hsel : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → ∀ s t, s < t →
      (argmaxOn (fun x => f x s + w x) (sectionAt S s)).Nonempty →
      (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty →
      ∃ a ∈ argmaxOn (fun x => f x s + w x) (sectionAt S s),
        ∃ b ∈ argmaxOn (fun x => f x t + w x) (sectionAt S t), a ≤ b) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S := by
  obtain ⟨γ, hγ⟩ := hγ
  have hsec : ∀ t, SupermodularOn (fun x => f x t) (sectionAt S t) := fun t =>
    theorem_2_7_4 ⟨fun a ha b hb => by simpa [mem_sectionAt] using hS.supClosed ha hb,
      fun a ha b hb => by simpa [mem_sectionAt] using hS.infClosed ha hb⟩ ⟨γ, hγ t⟩
      fun w hw => hsub w hw t
  by_contra hf
  obtain ⟨⟨a, s⟩, hx, ⟨b, t⟩, hy, hlt, hbox⟩ := separable_exists_pair_prod hS hf
  have key : ∀ (a b : ∀ i, X i) (s t : τ), (a, s) ∈ S → (b, t) ∈ S → s < t →
      f (a ⊔ b) t + f (a ⊓ b) s < f a s + f b t →
      (∀ z ∈ S, (∀ i, z.1 i = a i ∨ z.1 i = b i) → (z.2 = s ∨ z.2 = t) →
        z = (a, s) ∨ z = (b, t) ∨ z = (a ⊔ b, t) ∨ z = (a ⊓ b, s)) → False := by
    intro a b s t ha hb hst hlt hbox
    have hinf := hS.infClosed ha hb
    have hsup := hS.supClosed ha hb
    rw [Prod.mk_inf_mk, inf_eq_left.2 hst.le] at hinf
    rw [Prod.mk_sup_mk, sup_eq_right.2 hst.le] at hsup
    have hab : ¬a ≤ b := fun h => by
      rw [sup_eq_right.2 h, inf_eq_left.2 h] at hlt
      linarith
    obtain ⟨i, hi⟩ := not_forall.1 hab
    obtain ⟨w, hw, h1, h2⟩ := separable_two_points (F := fun x => f x s) (G := fun x => f x t)
      (A := sectionAt S s) (B := sectionAt S t) ha hb hinf hsup
      (fun z hz hz' => by
        rcases hbox (z, s) hz hz' (Or.inl rfl) with h | h | h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact absurd (congrArg Prod.snd h) hst.ne
        · exact absurd (congrArg Prod.snd h) hst.ne
        · exact Or.inr (congrArg Prod.fst h))
      (fun z hz hz' => by
        rcases hbox (z, t) hz hz' (Or.inr rfl) with h | h | h | h
        · exact absurd (congrArg Prod.snd h) hst.ne'
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)
        · exact absurd (congrArg Prod.snd h) hst.ne')
      (not_le.1 hi) (hγ s) (hγ t) hlt
    obtain ⟨u, hu, v, hv, huv⟩ := hsel w hw s t hst ⟨a, by rw [h1]; rfl⟩ ⟨b, by rw [h2]; rfl⟩
    rw [h1] at hu
    rw [h2] at hv
    exact hab (hu ▸ hv ▸ huv)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at hlt hbox
  rcases lt_trichotomy s t with hst | rfl | hst
  · rw [sup_eq_right.2 hst.le, inf_eq_left.2 hst.le] at hlt hbox
    exact key a b s t hx hy hst hlt hbox
  · rw [sup_idem, inf_idem] at hlt
    exact hlt.not_ge (hsec s hx hy)
  · rw [sup_eq_left.2 hst.le, inf_eq_right.2 hst.le] at hlt hbox
    refine key b a t s hy hx hst (by rw [sup_comm, inf_comm]; linarith) fun z hz h1 h2 => ?_
    rw [sup_comm b a, inf_comm b a]
    rcases hbox z hz (fun i => (h1 i).symm) h2.symm with h | h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

/-- **Theorem 2.8.12 with increasing optimal selections** (Topkis, pp. 87-88). Let `X` be a product
of finitely many chains, `T` a chain, `S` a sublattice of `X × T`, and let `f x t` have bounded
differences in `x` on the sections of `S`. Suppose that for each separable function `w` on `X` the
maximizers of `f x t + w x` on the section at `t` form a sublattice for each `t`, and that there is
an increasing selection from them on the parameters at which they exist. Then `f` is supermodular in
`(x, t)` on `S`. -/
theorem claim_2_8_12_selections {ι τ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)}
    (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2)
    (hsub : ∀ w : (∀ i, X i) → ℝ, IsSeparable w → ∀ t,
      IsSublattice (argmaxOn (fun x => f x t + w x) (sectionAt S t)))
    (hsel : ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      HasIncreasingSelectionOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
        {t | (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty}) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S :=
  separable_necessity hS hγ hsub fun w hw s t hst hs ht => by
    obtain ⟨x, hx, hm⟩ := hsel w hw
    exact ⟨x s, hx s hs, x t, hx t ht, hm hs ht hst.le⟩

/-- **Theorem 2.8.12** (Topkis, p. 88). Let `X` be a product of finitely many chains, `T` a chain,
`S` a sublattice of `X × T` with sections `S_t`, and `f x t` a real function on `S` with
`f x'' t - f x' t < γ / 2` for some `γ` and all `x'`, `x''` in `S_t`. If for each separable function
`w` on `X` the sets of maximizers of `f x t + w x` on `S_t` are increasing in `t` on the set of
parameters at which they are nonempty, then `f` is supermodular in `(x, t)` on `S`.

The book has the set of parameters at which `f x t`, without `w x`, has a maximizer; see
`theorem_2_8_12_printed_false`. -/
theorem theorem_2_8_12 {ι τ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)} (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2)
    (h : ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
        {t | (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty}) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S := by
  refine separable_necessity hS hγ (fun w hw t => ?_) fun w hw s t hst hs ht => ?_
  · by_cases hne : (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty
    · exact (h w hw).isSublattice hne
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact isSublattice_empty
  · obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨a ⊓ b, (h w hw ⟨a, ha⟩ ⟨b, hb⟩ hst.le ha hb).1, b, hb, inf_le_right⟩

/-- **Theorems 2.8.2 and 2.8.12**: under the conditions of Theorem 2.8.12 a function is supermodular
in `(x, t)` if and only if each separable perturbation of it has increasing sets of maximizers. -/
theorem theorem_2_8_12_iff {ι τ : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    [LinearOrder τ] {f : (∀ i, X i) → τ → ℝ} {S : Set ((∀ i, X i) × τ)} (hS : IsSublattice S)
    (hγ : ∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2) :
    SupermodularOn (fun p : (∀ i, X i) × τ => f p.1 p.2) S ↔
      ∀ w : (∀ i, X i) → ℝ, IsSeparable w →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
          {t | (argmaxOn (fun x => f x t + w x) (sectionAt S t)).Nonempty} := by
  refine ⟨fun hf w hw => ?_, theorem_2_8_12 hS hγ⟩
  refine theorem_2_8_2 (f := fun x t => f x t + w x) hS fun p hp q hq => ?_
  have h1 := hf hp hq
  have h2 := converses_separable_eq hw p.1 q.1
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf] at h1 ⊢
  linarith

/-- The function `x / (x + 1)` on the natural numbers takes values in `[0, 1)` and is strictly
increasing, so it has no maximizer. -/
theorem separable_ratio (n : ℕ) : 0 ≤ (n : ℝ) / (n + 1) ∧ (n : ℝ) / (n + 1) < 1 ∧
    (n : ℝ) / (n + 1) < ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) := by
  have h : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by positivity, (div_lt_one h).2 (lt_add_one _), ?_⟩
  push_cast
  rw [div_lt_div_iff₀ h (by positivity)]
  nlinarith

/-- **Theorem 2.8.12 is false as printed** (Topkis, p. 88). The book requires monotonicity in `t`
only on the set of parameters at which `f x t` itself has a maximizer. For one chain `X = ℕ`, with
`T = {0, 1}`, `S = X × T`, `f x 0 = x / (x + 1)` and `f x 1 = f x 0 / 2`, that set is empty, so the
hypothesis holds vacuously. The function is bounded and not supermodular in `(x, t)`. -/
theorem theorem_2_8_12_printed_false :
    ¬∀ (X : Fin 1 → Type) [∀ i, LinearOrder (X i)] (T : Type) [LinearOrder T]
      (f : (∀ i, X i) → T → ℝ) (S : Set ((∀ i, X i) × T)), IsSublattice S →
      (∃ γ : ℝ, ∀ t, ∀ x ∈ sectionAt S t, ∀ y ∈ sectionAt S t, f y t - f x t < γ / 2) →
      (∀ w : (∀ i, X i) → ℝ, IsSeparable w →
        IncreasingCorrOn (fun t => argmaxOn (fun x => f x t + w x) (sectionAt S t))
          {t | (argmaxOn (fun x => f x t) (sectionAt S t)).Nonempty}) →
      SupermodularOn (fun p : (∀ i, X i) × T => f p.1 p.2) S := by
  intro h
  let g : ℕ → ℝ := fun n => (n : ℝ) / (n + 1)
  let f : (Fin 1 → ℕ) → Fin 2 → ℝ := fun x t => if t = 0 then g (x 0) else g (x 0) / 2
  have hg : ∀ n, 0 ≤ g n ∧ g n < 1 ∧ g n < g (n + 1) := separable_ratio
  have h1 := h (fun _ => ℕ) (Fin 2) f Set.univ isSublattice_univ
    ⟨4, fun t x _ y _ => by
      have h2 := hg (x 0)
      have h3 := hg (y 0)
      dsimp only [f]
      split_ifs <;> linarith⟩
    (fun w _ s hs => by
      exfalso
      obtain ⟨x, -, hx⟩ := hs
      have h2 := hx (fun _ => x 0 + 1) (Set.mem_univ _)
      have h3 := hg (x 0)
      dsimp only [f] at h2
      split_ifs at h2 <;> linarith)
    (x := (fun _ => 1, 0)) (Set.mem_univ _) (y := (fun _ => 0, 1)) (Set.mem_univ _)
  have e1 : ((fun _ => 1, 0) : (Fin 1 → ℕ) × Fin 2) ⊔ (fun _ => 0, 1) = (fun _ => 1, 1) := by
    decide
  have e2 : ((fun _ => 1, 0) : (Fin 1 → ℕ) × Fin 2) ⊓ (fun _ => 0, 1) = (fun _ => 0, 0) := by
    decide
  rw [e1, e2] at h1
  norm_num [f, g] at h1

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The limits of the necessary conditions: Examples 2.8.5-2.8.8

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 89-92.

* Example 2.8.5: linear perturbations on the whole domain are not enough in Theorems 2.8.11 and
  2.8.12.
* Example 2.8.6: in Theorem 2.8.12 increasing selections are not enough, unless the sets of
  maximizers are also assumed to be sublattices.
* Examples 2.8.7 and 2.8.8: Theorems 2.8.13 and 2.8.14 fail for increasing selections.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### Example 2.8.5 -/

/-- The function of **Example 2.8.5** (Topkis, p. 90): `f x t = 1` for `x ∈ {0, 2}`, `f 1 0 = 0` and
`f 1 1 = δ`. -/
noncomputable def hiddenPointFunction (δ x t : ℝ) : ℝ :=
  if x = 1 then (if t = 1 then δ else 0) else 1

/-- **Example 2.8.5** (Topkis, p. 90): the maximizers of `f x t + p x` on `X = {0, 1, 2}`, for
`δ < 1`, are `2` for `p > 0`, both `0` and `2` for `p = 0`, and `0` for `p < 0`. -/
theorem example_2_8_5_argmax {δ : ℝ} (hδ : δ < 1) (p t : ℝ) :
    argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2} =
      if 0 < p then {2} else if p = 0 then {0, 2} else {0} := by
  have e0 : hiddenPointFunction δ 0 t = 1 := by simp [hiddenPointFunction]
  have e2 : hiddenPointFunction δ 2 t = 1 := by norm_num [hiddenPointFunction]
  have e1 : hiddenPointFunction δ 1 t < 1 := by
    simp only [hiddenPointFunction, ↓reduceIte]
    split_ifs
    exacts [hδ, one_pos]
  have key : ∀ z, z ∈ argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2} ↔
      (z = 0 ∧ p ≤ 0) ∨ (z = 2 ∧ 0 ≤ p) := by
    intro z
    constructor
    · rintro ⟨rfl | rfl | rfl, hz⟩
      · have := hz 2 (by simp)
        simp only [e0, e2] at this
        exact Or.inl ⟨rfl, by linarith⟩
      · have h0 := hz 0 (by simp)
        have h2 := hz 2 (by simp)
        simp only [e0, e2] at h0 h2
        linarith
      · have := hz 0 (by simp)
        simp only [e0, e2] at this
        exact Or.inr ⟨rfl, by linarith⟩
    · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩)
      · refine ⟨by simp, ?_⟩
        rintro v (rfl | rfl | rfl) <;> simp only [e0, e2] <;> linarith
      · refine ⟨by simp, ?_⟩
        rintro v (rfl | rfl | rfl) <;> simp only [e0, e2] <;> linarith
  ext z
  rw [key]
  split_ifs with h1 h2
  · simp [h1.le, h1.not_ge]
  · simp [h2]
  · have h3 : p < 0 := lt_of_le_of_ne (not_lt.1 h1) h2
    simp [h3.le, h3.not_ge]

/-- **Example 2.8.5** (Topkis, p. 90). On `X = {0, 1, 2}` and `T = {0, 1}`, with `δ < 1` and
`δ ≠ 0`: for each `p` the sets of maximizers of `f x t + p x` on `X` are nonempty and increasing in
`t`, and `f` has bounded differences; but `f` is not supermodular in `(x, t)` and does not have
increasing differences. So Theorem 2.8.12 fails with linear perturbations only, and Theorem 2.8.11
fails if `f` is maximized over its whole domain only. -/
theorem example_2_8_5 {δ : ℝ} (hδ : δ < 1) (h0 : δ ≠ 0) :
    (∀ p : ℝ, IncreasingCorrOn
      (fun t => argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2}) {0, 1}) ∧
    (∀ p t : ℝ, (argmaxOn (fun x => hiddenPointFunction δ x t + p * x) {0, 1, 2}).Nonempty) ∧
    (∃ γ : ℝ, ∀ t x y : ℝ, hiddenPointFunction δ y t - hiddenPointFunction δ x t < γ / 2) ∧
    ¬IncreasingDiffOn (hiddenPointFunction δ) (({0, 1, 2} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) ∧
    ¬SupermodularOn (fun q : ℝ × ℝ => hiddenPointFunction δ q.1 q.2)
      (({0, 1, 2} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) := by
  have hnot : ¬IncreasingDiffOn (hiddenPointFunction δ)
      (({0, 1, 2} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) := by
    intro h
    have h1 := h (x := 1) (y := 2) (s := 0) (t := 1) (by norm_num) (by norm_num) (by simp)
      (by simp) (by simp) (by simp)
    have h2 := h (x := 0) (y := 1) (s := 0) (t := 1) (by norm_num) (by norm_num) (by simp)
      (by simp) (by simp) (by simp)
    norm_num [hiddenPointFunction] at h1 h2
    exact h0 (h1.antisymm h2)
  refine ⟨fun p s _ t _ _ => ?_, fun p t => ?_, ⟨2 * (3 + |δ|), fun t x y => ?_⟩, hnot,
    fun h => hnot (theorem_2_6_1_prod h)⟩
  · dsimp only
    rw [example_2_8_5_argmax hδ, example_2_8_5_argmax hδ]
    exact inducedLE_self_iff.2 ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  · rw [example_2_8_5_argmax hδ]
    split_ifs
    exacts [⟨2, rfl⟩, ⟨0, Or.inl rfl⟩, ⟨0, rfl⟩]
  · have h1 := abs_le.1 (le_refl |δ|)
    simp only [hiddenPointFunction]
    split_ifs <;> linarith [h1.1, h1.2]

/-! ### Example 2.8.6 -/

/-- **Example 2.8.6** (Topkis, p. 90). Let `g` be a bounded function on a finite product `X` of
chains that is not supermodular, let `T` have one element and `f x t = g x`. Then for each separable
`w` there is an increasing selection from the sets of maximizers of `f x t + w x`, and the
differences of `f` are bounded; but `f` is not supermodular, and for some separable `w` the set of
maximizers is not a sublattice. -/
theorem example_2_8_6 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {g : (∀ i, X i) → ℝ} (hb : ∃ C, ∀ x, |g x| ≤ C) (hg : ¬SupermodularOn g Set.univ) :
    (∀ w : (∀ i, X i) → ℝ, IsSeparable w →
      HasIncreasingSelectionOn (fun _ : Unit => argmaxOn (fun x => g x + w x) Set.univ)
        {_t | (argmaxOn (fun x => g x + w x) Set.univ).Nonempty}) ∧
    (∃ γ : ℝ, ∀ x y, g y - g x < γ / 2) ∧
    ¬SupermodularOn (fun p : (∀ i, X i) × Unit => g p.1) Set.univ ∧
    ∃ w : (∀ i, X i) → ℝ, IsSeparable w ∧
      ¬IsSublattice (argmaxOn (fun x => g x + w x) Set.univ) := by
  obtain ⟨C, hC⟩ := hb
  have hγ : ∀ x y, g y - g x < (4 * C + 2) / 2 := fun x y => by
    linarith [(abs_le.1 (hC x)).1, (abs_le.1 (hC y)).2]
  refine ⟨fun w _ => ?_, ⟨_, hγ⟩, fun h => hg fun x _ y _ =>
    h (x := (x, ())) (Set.mem_univ _) (y := (y, ())) (Set.mem_univ _), ?_⟩
  · by_cases hne : (argmaxOn (fun x => g x + w x) Set.univ).Nonempty
    · exact ⟨fun _ => hne.some, fun _ _ => hne.some_mem, fun _ _ _ _ _ => le_rfl⟩
    · obtain ⟨x⟩ : Nonempty (∀ i, X i) := by
        by_contra hX
        exact hg fun x => absurd ⟨x⟩ hX
      exact ⟨fun _ => x, fun _ h => absurd h hne, fun _ _ _ _ _ => le_rfl⟩
  · by_contra h
    push Not at h
    exact hg (theorem_2_7_4 isSublattice_univ ⟨_, fun x _ y _ => hγ x y⟩ h)

/-- Example 2.8.6 is not vacuous: minus the product of two components on `{0, 1}²` is bounded and
not supermodular. -/
theorem example_2_8_6_instance : ∃ g : (Fin 2 → Fin 2) → ℝ, (∃ C, ∀ x, |g x| ≤ C) ∧
    ¬SupermodularOn g Set.univ := by
  refine ⟨fun x => if x = 1 then -1 else 0, ⟨1, fun x => ?_⟩, fun h => ?_⟩
  · dsimp only
    split_ifs <;> simp
  · have h1 := h (x := ![1, 0]) (Set.mem_univ _) (y := ![0, 1]) (Set.mem_univ _)
    have e1 : (![1, 0] : Fin 2 → Fin 2) ⊔ ![0, 1] = 1 := by decide
    have e2 : ¬(![1, 0] : Fin 2 → Fin 2) ⊓ ![0, 1] = 1 := by decide
    have e3 : ¬(![1, 0] : Fin 2 → Fin 2) = 1 := by decide
    have e4 : ¬(![0, 1] : Fin 2 → Fin 2) = 1 := by decide
    simp only [e1, e2, e3, e4, ↓reduceIte] at h1
    norm_num at h1

/-! ### Example 2.8.7 -/

/-- The function of **Example 2.8.7** (Topkis, p. 91) on `{0, 1}²`: `0` at `(0, 0)` and `1` at the
other points. -/
def anyActivityFunction (x : Fin 2 × Fin 2) : ℝ := if x = (0, 0) then 0 else 1

/-- The function of Example 2.8.7 is increasing. -/
theorem anyActivityFunction_mono : Monotone anyActivityFunction := by
  intro x y hxy
  simp only [anyActivityFunction]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact zero_le_one
  · subst h2
    exact absurd (hxy.antisymm ⟨Fin.zero_le _, Fin.zero_le _⟩) h1
  · exact le_rfl

/-- **Example 2.8.7** (Topkis, p. 91), first claim: the function is not quasisupermodular. -/
theorem example_2_8_7_not_quasisupermodular :
    ¬QuasisupermodularOn anyActivityFunction Set.univ := by
  intro h
  have h1 := (h (x := (0, 1)) (Set.mem_univ _) (y := (1, 0)) (Set.mem_univ _)).2
  have e1 : ((0, 1) : Fin 2 × Fin 2) ⊓ (1, 0) = (0, 0) := by decide
  have e2 : ((0, 1) : Fin 2 × Fin 2) ⊔ (1, 0) = (1, 1) := by decide
  rw [e1, e2] at h1
  norm_num [anyActivityFunction] at h1

/-- **Example 2.8.7** (Topkis, p. 91): for each ordered set `T` and each increasing collection of
nonempty feasible sets `S t`, the greatest element of `S t` exists and is an increasing selection
from the sets of maximizers. So Theorem 2.8.13 fails for increasing optimal selections. -/
theorem example_2_8_7 {τ : Type*} [PartialOrder τ] {S : τ → Set (Fin 2 × Fin 2)}
    (hne : ∀ t, (S t).Nonempty) (hS : IncreasingCorrOn S Set.univ) :
    ∃ x : τ → Fin 2 × Fin 2, (∀ t, IsGreatest (S t) (x t)) ∧
      IsSelectionOn x (fun t => argmaxOn anyActivityFunction (S t)) Set.univ ∧
      MonotoneOn x Set.univ := by
  have h1 := fun t => (lemma_2_2_1_greatest (hS.isSublattice (Set.mem_univ t)) (Set.toFinite _)
    (hne t)).1
  choose x hx using h1
  exact ⟨x, hx, fun t _ => ⟨(hx t).1, fun y hy => anyActivityFunction_mono ((hx t).2 hy)⟩,
    (theorem_2_4_3_greatest hS fun t _ => hx t).2⟩

/-- **Example 2.8.7** (Topkis, p. 91), last remark: with `S₁ = {(0, 0), (0, 1)}` and
`S₂ = {(1, 0), (1, 1)}` one has `S₁ ⊑ S₂`, the sets of maximizers are `{(0, 1)}` and
`{(1, 0), (1, 1)}`, and they are not ordered. -/
theorem example_2_8_7_sets :
    InducedLE ({(0, 0), (0, 1)} : Set (Fin 2 × Fin 2)) {(1, 0), (1, 1)} ∧
    argmaxOn anyActivityFunction {(0, 0), (0, 1)} = {(0, 1)} ∧
    argmaxOn anyActivityFunction {(1, 0), (1, 1)} = {(1, 0), (1, 1)} ∧
    ((0, 1) : Fin 2 × Fin 2) < (1, 1) ∧
    ¬InducedLE (argmaxOn anyActivityFunction {(0, 0), (0, 1)})
      (argmaxOn anyActivityFunction {(1, 0), (1, 1)}) := by
  have a1 : argmaxOn anyActivityFunction {(0, 0), (0, 1)} = {(0, 1)} := by
    rw [Set.pair_comm]
    exact necessary_argmax_pair (by simp [anyActivityFunction])
  have a2 : argmaxOn anyActivityFunction {(1, 0), (1, 1)} = {(1, 0), (1, 1)} := by
    refine Set.Subset.antisymm (fun _ h => h.1) fun z hz => ⟨hz, ?_⟩
    rcases hz with rfl | rfl <;> rintro v (rfl | rfl) <;> simp [anyActivityFunction]
  refine ⟨?_, a1, a2, lt_of_le_of_ne ⟨by decide, le_rfl⟩ (by decide), fun h => ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) <;>
      simp [Prod.ext_iff]
  · rw [a1, a2] at h
    have h1 := (h (a := (0, 1)) rfl (b := (1, 0)) (Or.inl rfl)).1
    exact absurd h1 (by simp [Prod.ext_iff])

/-! ### Example 2.8.8 -/

/-- The function of **Example 2.8.8** (Topkis, p. 92) on `{0, 1} × {0, 1}`: `f 0 0 = 0` and `f = 1`
at the other points. -/
def anyActivityFunctionTwo (x t : Fin 2) : ℝ := if x = 0 ∧ t = 0 then 0 else 1

/-- **Example 2.8.8** (Topkis, p. 92). The function does not have the single crossing property, but
on each nonempty subset `X'` of `{0, 1}` the constant selection `1` (or `0`, if `1 ∉ X'`) is an
increasing selection from the sets of maximizers. So Theorem 2.8.14 fails for increasing optimal
selections. -/
theorem example_2_8_8 : ¬SingleCrossingOn anyActivityFunctionTwo Set.univ ∧
    ∀ X' : Set (Fin 2), X'.Nonempty →
      (1 ∈ X' → IsSelectionOn (fun _ => 1)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ) ∧
      (1 ∉ X' → IsSelectionOn (fun _ => 0)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ) ∧
      HasIncreasingSelectionOn (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X')
        Set.univ := by
  constructor
  · intro h
    have h1 := (h (x := 0) (y := 1) (s := 0) (t := 1) (by decide) (by decide) (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)).2
    norm_num [anyActivityFunctionTwo] at h1
  · intro X' hne
    have h1 : 1 ∈ X' → IsSelectionOn (fun _ => 1)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ := fun h t _ => by
      refine ⟨h, fun y _ => ?_⟩
      simp only [anyActivityFunctionTwo]
      split_ifs <;> simp_all
    have h0 : 1 ∉ X' → IsSelectionOn (fun _ => 0)
        (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) X') Set.univ := fun h t _ => by
      have h2 : ∀ y ∈ X', y = 0 := fun y hy => by
        rcases Fin.exists_fin_two.1 ⟨y, rfl⟩ with e | e
        · exact e
        · exact absurd (e ▸ hy) h
      obtain ⟨z, hz⟩ := hne
      refine ⟨h2 z hz ▸ hz, fun y hy => ?_⟩
      rw [h2 y hy]
    refine ⟨h1, h0, ?_⟩
    by_cases h : 1 ∈ X'
    · exact ⟨_, h1 h, fun _ _ _ _ _ => le_rfl⟩
    · exact ⟨_, h0 h, fun _ _ _ _ _ => le_rfl⟩

/-- **Example 2.8.8** (Topkis, p. 92), last remark: on `X = {0, 1}` the maximizers are `{1}` at
`t = 0` and `{0, 1}` at `t = 1`, and they are not increasing in `t`. -/
theorem example_2_8_8_sets :
    argmaxOn (fun x => anyActivityFunctionTwo x 0) Set.univ = {1} ∧
    argmaxOn (fun x => anyActivityFunctionTwo x 1) Set.univ = {0, 1} ∧
    ¬IncreasingCorrOn (fun t => argmaxOn (fun x => anyActivityFunctionTwo x t) Set.univ)
      Set.univ := by
  have hu : (Set.univ : Set (Fin 2)) = {1, 0} := by
    ext z
    fin_cases z <;> simp
  have a1 : argmaxOn (fun x => anyActivityFunctionTwo x 0) Set.univ = {1} := by
    rw [hu]
    exact necessary_argmax_pair (by simp [anyActivityFunctionTwo])
  have a2 : argmaxOn (fun x => anyActivityFunctionTwo x 1) Set.univ = {0, 1} := by
    rw [Set.pair_comm, ← hu]
    exact Set.eq_univ_of_forall fun z => ⟨Set.mem_univ _, fun v _ => by
      simp [anyActivityFunctionTwo]⟩
  refine ⟨a1, a2, fun h => ?_⟩
  have h1 := h (Set.mem_univ 0) (Set.mem_univ 1) zero_le_one
  dsimp only at h1
  rw [a1, a2] at h1
  have h2 := (h1 (a := 1) rfl (b := 0) (Or.inl rfl)).1
  exact absurd h2 (by decide)

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Increasing sets as sets of maximizers of a supermodular function

Topkis, *Supermodularity and Complementarity*, Section 2.8.2, pp. 85-86: Theorem 2.8.9 and
Corollaries 2.8.4 and 2.8.5. Any increasing collection of nonempty compact subsets `S t` of `ℝⁿ`,
with `t` in a chain, is the collection of sets of maximizers of one function that is supermodular
in `(x, t)`. The function is minus the distance `∑ᵢ |xᵢ - zᵢ|` from `x` to `S t`. Closed sets are
enough.

The induced set order of the book is an order on nonempty sets, so "`S t` is increasing" includes
that each `S t` is nonempty; here this is an explicit hypothesis.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-- **Theorem 2.8.9 for closed sets** (Topkis, p. 85): if `T` is a chain and the sets `S t` in `ℝⁿ`
are nonempty, closed and increasing in `t`, then there is a function `f x t`, supermodular on
`ℝⁿ × T`, whose set of maximizers over `ℝⁿ` at `t` is `S t`. -/
theorem theorem_2_8_9_closed {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    (hS : IncreasingCorrOn S Set.univ) (hne : ∀ t, (S t).Nonempty) (hc : ∀ t, IsClosed (S t)) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) Set.univ = S t := by
  have := Fintype.ofFinite ι
  let P : Set ((ι → ℝ) × (ι → ℝ) × τ) := {q | q.1 ∈ S q.2.2}
  let F : (ι → ℝ) × (ι → ℝ) × τ → ℝ := fun q => -l1Dist q.1 q.2.1
  have hP : IsSublattice P := by
    have h := theorem_2_4_5_b (hS.mono (Set.subset_univ {t | (S t).Nonempty}))
    exact ⟨fun a ha b hb => h.supClosed (a := (a.1, a.2.2)) ha (b := (b.1, b.2.2)) hb,
      fun a ha b hb => h.infClosed (a := (a.1, a.2.2)) ha (b := (b.1, b.2.2)) hb⟩
  have hF : SupermodularOn F P := fun a _ b _ =>
    extension_l1_supermodular (x := (a.1, a.2.1)) (Set.mem_univ _) (y := (b.1, b.2.1))
      (Set.mem_univ _)
  have hproj : Prod.snd '' P = Set.univ := Set.eq_univ_of_forall fun q => by
    obtain ⟨z, hz⟩ := hne q.2
    exact ⟨(z, q), hz, rfl⟩
  have hle0 : ∀ x z : ι → ℝ, -l1Dist x z ≤ 0 := fun x z =>
    neg_nonpos.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hbdd : ∀ q, BddAbove ((fun z => F (z, q)) '' sectionAt P q) := fun q =>
    ⟨0, by
      rintro _ ⟨z, -, rfl⟩
      exact hle0 _ _⟩
  have hsm := theorem_2_7_6 hP hF fun q _ => hbdd q
  rw [hproj] at hsm
  have hnonpos : ∀ q, partialSup F P q ≤ 0 := fun q => by
    obtain ⟨z, hz⟩ := hne q.2
    refine csSup_le ⟨_, z, hz, rfl⟩ ?_
    rintro _ ⟨z, -, rfl⟩
    exact hle0 _ _
  have hzero : ∀ t, ∀ x ∈ S t, partialSup F P (x, t) = 0 := fun t x hx =>
    (hnonpos _).antisymm (le_csSup (hbdd _) ⟨x, hx, by simp [F, l1Dist_self]⟩)
  have hneg : ∀ t, ∀ x ∉ S t, partialSup F P (x, t) < 0 := by
    intro t x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hc t).isOpen_compl x hx
    obtain ⟨z, hz⟩ := hne t
    have h1 : partialSup F P (x, t) ≤ -ε := csSup_le ⟨_, z, hz, rfl⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      have h2 : ε ≤ dist v x := not_lt.1 fun h2 => hball h2 hv
      have h3 := dist_le_l1Dist v x
      change -l1Dist v x ≤ -ε
      linarith)
    linarith
  refine ⟨fun x t => partialSup F P (x, t), hsm, fun t => Set.ext fun x => ⟨fun hx => ?_,
    fun hx => ⟨Set.mem_univ _, fun y _ => ?_⟩⟩⟩
  · by_contra hxS
    obtain ⟨z, hz⟩ := hne t
    have h1 := hx.2 z (Set.mem_univ _)
    dsimp only at h1
    rw [hzero t z hz] at h1
    exact h1.not_gt (hneg t x hxS)
  · dsimp only
    rw [hzero t x hx]
    exact hnonpos _

/-- **Theorem 2.8.9** (Topkis, p. 85): if `T` is a chain and the sets `S t` in `ℝⁿ` are nonempty,
compact and increasing in `t`, then there is a function `f x t`, supermodular on `ℝⁿ × T`, whose
set of maximizers over `ℝⁿ` at `t` is `S t`. -/
theorem theorem_2_8_9 {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    (hne : ∀ t, (S t).Nonempty) (hc : ∀ t, IsCompact (S t)) (hS : IncreasingCorrOn S Set.univ) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) Set.univ = S t :=
  theorem_2_8_9_closed hS hne fun t => (hc t).isClosed

/-- The maximizers over the whole space are the maximizers on a set that contains them, if there are
any. -/
theorem representation_argmax_subset {α β : Type*} [Preorder β] {F : α → β} {S : Set α}
    (h : argmaxOn F Set.univ ⊆ S) (hne : (argmaxOn F Set.univ).Nonempty) :
    argmaxOn F S = argmaxOn F Set.univ := by
  obtain ⟨a, ha⟩ := hne
  exact Set.ext fun x => ⟨fun hx => ⟨Set.mem_univ _, fun y hy =>
    (ha.2 y hy).trans (hx.2 a (h ha))⟩, fun hx => ⟨h hx, fun y _ => hx.2 y (Set.mem_univ _)⟩⟩

/-- The maximizers of an upper semicontinuous function on a nonempty compact set form a nonempty
compact set. -/
theorem representation_argmax_compact {α : Type*} [TopologicalSpace α] {g : α → ℝ} {S : Set α}
    (hne : S.Nonempty) (hc : IsCompact S) (hg : UpperSemicontinuousOn g S) :
    (argmaxOn g S).Nonempty ∧ IsCompact (argmaxOn g S) := by
  obtain ⟨x, hx, hmax⟩ := hg.exists_isMaxOn hne hc
  have heq : argmaxOn g S = S ∩ g ⁻¹' Set.Ici (g x) := Set.ext fun y =>
    ⟨fun hy => ⟨hy.1, hy.2 x hx⟩, fun hy => ⟨hy.1, fun z hz => (hmax hz).trans hy.2⟩⟩
  refine ⟨⟨x, hx, fun z hz => hmax hz⟩, ?_⟩
  obtain ⟨u, hu, he⟩ := (upperSemicontinuousOn_iff_preimage_Ici.1 hg) (g x)
  rw [heq, he]
  exact hc.inter_right hu

/-- **Corollary 2.8.4** (Topkis, p. 86). Let `T` be a chain, `S t` a nonempty compact subset of `ℝⁿ`
and `g x t` upper semicontinuous in `x` for each `t`. If the sets of maximizers of `g x t` on `S t`
are increasing in `t`, then there is a function `f x t`, supermodular on `ℝⁿ × T`, whose maximizers
on `S t` and on `ℝⁿ` are both the maximizers of `g x t` on `S t`. -/
theorem corollary_2_8_4 {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    {g : (ι → ℝ) → τ → ℝ} (hne : ∀ t, (S t).Nonempty) (hc : ∀ t, IsCompact (S t))
    (hg : ∀ t, UpperSemicontinuousOn (fun x => g x t) (S t))
    (hinc : IncreasingCorrOn (fun t => argmaxOn (fun x => g x t) (S t)) Set.univ) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) (S t) = argmaxOn (fun x => f x t) Set.univ ∧
        argmaxOn (fun x => f x t) Set.univ = argmaxOn (fun x => g x t) (S t) := by
  have h1 := fun t => representation_argmax_compact (hne t) (hc t) (hg t)
  obtain ⟨f, hf, hfS⟩ := theorem_2_8_9 (fun t => (h1 t).1) (fun t => (h1 t).2) hinc
  refine ⟨f, hf, fun t => ⟨representation_argmax_subset ?_ ?_, hfS t⟩⟩
  · rw [hfS t]
    exact fun x hx => hx.1
  · rw [hfS t]
    exact (h1 t).1

/-- **Corollary 2.8.5** (Topkis, p. 86). Let `T` be a chain, `S t` a nonempty compact subset of `ℝⁿ`
increasing in `t`, and `g x t` upper semicontinuous and quasisupermodular in `x` for each `t`, with
the single crossing property in `(x, t)`. Then there is a function `f x t`, supermodular on
`ℝⁿ × T`, whose maximizers on `S t` and on `ℝⁿ` are both the maximizers of `g x t` on `S t`. The
conditions on `g` are needed only on a set `X` that contains the sets `S t`; the book has
`X = ℝⁿ`. -/
theorem corollary_2_8_5 {ι τ : Type*} [Finite ι] [LinearOrder τ] {S : τ → Set (ι → ℝ)}
    {g : (ι → ℝ) → τ → ℝ} {X : Set (ι → ℝ)} (hX : ∀ t, S t ⊆ X) (hne : ∀ t, (S t).Nonempty)
    (hc : ∀ t, IsCompact (S t)) (hS : IncreasingCorrOn S Set.univ)
    (hg : ∀ t, UpperSemicontinuousOn (fun x => g x t) (S t))
    (hq : ∀ t, QuasisupermodularOn (fun x => g x t) X)
    (hd : SingleCrossingOn g (X ×ˢ Set.univ)) :
    ∃ f : (ι → ℝ) → τ → ℝ, SupermodularOn (fun p : (ι → ℝ) × τ => f p.1 p.2) Set.univ ∧
      ∀ t, argmaxOn (fun x => f x t) (S t) = argmaxOn (fun x => f x t) Set.univ ∧
        argmaxOn (fun x => f x t) Set.univ = argmaxOn (fun x => g x t) (S t) :=
  corollary_2_8_4 hne hc hg (problems_increasing_solvable_iff.1
    (theorem_2_8_6 hS (fun t _ => hX t) (fun t _ => hq t) hd))

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
/-!
# Complementarity equivalences

Topkis, *Supermodularity and Complementarity*, Section 2.9, pp. 92-93. The book lists ten verbal
properties (A)-(J) of a utility function `f` of the consumption levels `x` of finitely many
products, and states without technical details how they are related. Here they are predicates
`PropertyA` - `PropertyJ` on `f : (ι → ℝ) → ℝ` and a set `X` of feasible consumption vectors.

* `claim_2_9_tfae`: (A)-(F) are equivalent if `X` is a box, that is a product of sets of numbers.
  On any sublattice `X`, (B)-(F) are equivalent (`claim_2_9_tfae_sublattice`), and (B) implies (A).
* `claim_2_9_G_iff_H`: (G) and (H) are equivalent on any sublattice.
* (B) implies (G); (G) implies (J); (H) implies (I) if `X` is compact and `f` is upper
  semicontinuous (`claim_2_9_H_imp_I`).

The properties (C), (E), (F) and (H) refer to subproblems, as the theorems cited by the book do:
"the set of all feasible solutions is taken as a parameter". The module `EquivalencesExamples` shows
that this is needed, and that the other implications fail.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### The ten properties -/

/-- The feasible consumption vectors that agree with `y` on the products outside `I`: the levels of
the products outside `I` are parameters, and those in `I` are chosen. -/
def fixedChoices {ι : Type*} (X : Set (ι → ℝ)) (I : Set ι) (y : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ X ∧ ∀ i ∉ I, x i = y i}

/-- The optimal consumption levels increase with the set of feasible vectors, which ranges over the
sublattices of `X` with the induced set order. -/
def SolutionsIncreaseInFeasibleSet {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ S₁ ⊆ X, ∀ S₂ ⊆ X, IsSublattice S₁ → IsSublattice S₂ → InducedLE S₁ S₂ →
    (argmaxOn f S₁).Nonempty → (argmaxOn f S₂).Nonempty →
    InducedLE (argmaxOn f S₁) (argmaxOn f S₂)

/-- For each set `I` of products, the optimal consumption levels of the products in `I` increase
with the levels of the other products. -/
def SolutionsIncreaseInFixedLevels {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ I : Set ι, IncreasingCorrOn (fun y => argmaxOn f (fixedChoices X I y))
    {y | (argmaxOn f (fixedChoices X I y)).Nonempty}

/-- **Property (A)** (Topkis, p. 93): increasing differences. -/
def PropertyA {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  IncreasingDiffPiOn f X

/-- **Property (B)** (Topkis, p. 93): supermodularity. -/
def PropertyB {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  SupermodularOn f X

/-- **Property (C)** (Topkis, p. 93): price monotonicity. On each sublattice of `X` the consumption
levels that maximize `f x - p · x` are decreasing in the price vector `p`. -/
def PropertyC {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ X' ⊆ X, IsSublattice X' →
    DecreasingCorrOn (fun p : ι → ℝ => argmaxOn (fun x => f x - ∑ i, p i * x i) X')
      {p | (argmaxOn (fun x => f x - ∑ i, p i * x i) X').Nonempty}

/-- **Property (D)** (Topkis, p. 93): each linear perturbation of the utility function is
quasisupermodular. -/
def PropertyD {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ p : ι → ℝ, QuasisupermodularOn (fun x => f x + ∑ i, p i * x i) X

/-- **Property (E)** (Topkis, p. 93): for each separable (in particular, each linear) perturbation
of the utility function, the optimal consumption levels increase with the levels of the products
that are taken as parameters, and with the set of feasible vectors. -/
def PropertyE {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ w : (ι → ℝ) → ℝ, IsSeparable w →
    SolutionsIncreaseInFixedLevels (fun x => f x + w x) X ∧
      SolutionsIncreaseInFeasibleSet (fun x => f x + w x) X

/-- **Property (F)** (Topkis, p. 93): for each separable (in particular, each linear) perturbation
of the utility function and each sublattice of `X`, the optimal consumption vectors form a
sublattice. -/
def PropertyF {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ w : (ι → ℝ) → ℝ, IsSeparable w → ∀ X' ⊆ X, IsSublattice X' →
    IsSublattice (argmaxOn (fun x => f x + w x) X')

/-- **Property (G)** (Topkis, p. 93): quasisupermodularity. -/
def PropertyG {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  QuasisupermodularOn f X

/-- **Property (H)** (Topkis, p. 93): the optimal consumption levels increase with the levels of the
products that are taken as parameters, and with the set of feasible vectors. -/
def PropertyH {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  SolutionsIncreaseInFixedLevels f X ∧ SolutionsIncreaseInFeasibleSet f X

/-- **Property (I)** (Topkis, p. 93): for each product `j` there is a supermodular utility function
`g` such that, for each consumption level of product `j`, the optimal consumption levels of the
other products are the same for `g` as for `f`. -/
def PropertyI {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  ∀ j : ι, ∃ g : (ι → ℝ) → ℝ, SupermodularOn g X ∧
    ∀ y, argmaxOn g (fixedChoices X {j}ᶜ y) = argmaxOn f (fixedChoices X {j}ᶜ y)

/-- **Property (J)** (Topkis, p. 93): the optimal consumption vectors form a sublattice. -/
def PropertyJ {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) : Prop :=
  IsSublattice (argmaxOn f X)

/-! ### The sets of feasible vectors with some levels fixed -/

/-- Fixing the level of the single product `j`. -/
theorem equivalences_mem_single {ι : Type*} {X : Set (ι → ℝ)} {j : ι} {x y : ι → ℝ} :
    x ∈ fixedChoices X {j}ᶜ y ↔ x ∈ X ∧ x j = y j := by
  simp [fixedChoices]

/-- The feasible sets increase with the fixed levels. -/
theorem equivalences_fixedChoices_increasing {ι : Type*} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (I : Set ι) : IncreasingCorrOn (fixedChoices X I) Set.univ := by
  intro s _ t _ hst a ha b hb
  refine ⟨⟨hX.infClosed ha.1 hb.1, fun i hi => ?_⟩, hX.supClosed ha.1 hb.1, fun i hi => ?_⟩
  · rw [Pi.inf_apply, ha.2 i hi, hb.2 i hi, inf_eq_left.2 (hst i)]
  · rw [Pi.sup_apply, ha.2 i hi, hb.2 i hi, sup_eq_right.2 (hst i)]

/-! ### Properties (G) and (H) -/

/-- **(G) implies (H)** (Topkis, p. 93, from Theorem 2.8.6). -/
theorem claim_2_9_G_imp_H {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (h : PropertyG f X) : PropertyH f X :=
  ⟨fun I s _ t _ hst => problems_inducedLE
    (equivalences_fixedChoices_increasing hX I (Set.mem_univ s) (Set.mem_univ t) hst)
    fun _ hx _ hy => h hx.1 hy.1,
  fun _ h1 _ h2 _ _ h12 _ _ => problems_inducedLE h12 fun _ hx _ hy => h (h1 hx) (h2 hy)⟩

/-- The part of (H) in which the feasible set is the parameter implies (G) (Topkis, p. 93, from
Theorem 2.8.13). -/
theorem claim_2_9_H_sets_imp_G {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (h : SolutionsIncreaseInFeasibleSet f X) : PropertyG f X :=
  theorem_2_8_13 hX fun S hSX _ hS s hs t ht hst =>
    h (S s) (hSX s) (S t) (hSX t) (hS.isSublattice (Set.mem_univ s))
      (hS.isSublattice (Set.mem_univ t)) (hS (Set.mem_univ s) (Set.mem_univ t) hst) hs ht

/-- **(G) and (H) are equivalent** (Topkis, pp. 92-93) on a sublattice `X`. -/
theorem claim_2_9_G_iff_H {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X) :
    PropertyG f X ↔ PropertyH f X :=
  ⟨claim_2_9_G_imp_H hX, fun h => claim_2_9_H_sets_imp_G hX h.2⟩

/-! ### Properties (A)-(F) -/

/-- **(B) implies (A)** (Topkis, p. 93, from Theorem 2.6.1), for any set `X`. -/
theorem claim_2_9_B_imp_A {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (h : PropertyB f X) : PropertyA f X := theorem_2_6_1 h

/-- **(A) and (B) are equivalent** (Topkis, p. 93, from Theorem 2.6.1 and Corollary 2.6.1) if the
feasible set is a box. -/
theorem claim_2_9_A_iff_B {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {C : ι → Set ℝ} : PropertyA f (Set.univ.pi C) ↔ PropertyB f (Set.univ.pi C) :=
  corollary_2_6_1_box.symm

/-- **(B) and (C) are equivalent** (Topkis, p. 93, from Corollary 2.8.2 and Theorem 2.8.8). -/
theorem claim_2_9_B_iff_C {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) : PropertyB f X ↔ PropertyC f X := theorem_2_8_8_iff hX

/-- **(B) and (D) are equivalent** (Topkis, p. 93, from Theorem 2.6.5), for any set `X`. -/
theorem claim_2_9_B_iff_D {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} :
    PropertyB f X ↔ PropertyD f X := theorem_2_6_5.symm

/-- **(B) and (E) are equivalent** (Topkis, p. 93, from Theorems 2.8.2 and 2.8.10). -/
theorem claim_2_9_B_iff_E {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) : PropertyB f X ↔ PropertyE f X :=
  ⟨fun h _ hw => claim_2_9_G_imp_H hX (lemma_2_6_5_b (converses_add_separable h hw)),
    fun h => theorem_2_6_5.1 fun p =>
      claim_2_9_H_sets_imp_G hX (h _ (claim_2_7_linear_separable p)).2⟩

/-- **(B) and (F) are equivalent** (Topkis, p. 93, from Theorems 2.7.1 and 2.7.3). -/
theorem claim_2_9_B_iff_F {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) : PropertyB f X ↔ PropertyF f X :=
  ⟨fun h _ hw _ hsub hX' => theorem_2_7_1 hX'
      (converses_add_separable (fun _ hx _ hy => h (hsub hx) (hsub hy)) hw),
    fun h => theorem_2_7_3 hX fun X' hsub hX' t => h _ (claim_2_7_linear_separable t) X' hsub hX'⟩

/-- **Properties (B)-(F) are equivalent** (Topkis, pp. 92-93) on any sublattice `X` of `ℝⁿ`. -/
theorem claim_2_9_tfae_sublattice {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    List.TFAE [PropertyB f X, PropertyC f X, PropertyD f X, PropertyE f X, PropertyF f X] := by
  tfae_have 1 ↔ 2 := claim_2_9_B_iff_C hX
  tfae_have 1 ↔ 3 := claim_2_9_B_iff_D
  tfae_have 1 ↔ 4 := claim_2_9_B_iff_E hX
  tfae_have 1 ↔ 5 := claim_2_9_B_iff_F hX
  tfae_finish

/-- **Properties (A)-(F) are equivalent** (Topkis, pp. 92-93) if the feasible set is a product of
sets of real numbers. -/
theorem claim_2_9_tfae {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} {C : ι → Set ℝ} (hX : X = Set.univ.pi C) :
    List.TFAE [PropertyA f X, PropertyB f X, PropertyC f X, PropertyD f X, PropertyE f X,
      PropertyF f X] := by
  have hS : IsSublattice X := by
    rw [hX]
    exact isSublattice_box fun _ => ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  tfae_have 1 ↔ 2 := by
    rw [hX]
    exact claim_2_9_A_iff_B
  tfae_have 2 ↔ 3 := claim_2_9_B_iff_C hS
  tfae_have 2 ↔ 4 := claim_2_9_B_iff_D
  tfae_have 2 ↔ 5 := claim_2_9_B_iff_E hS
  tfae_have 2 ↔ 6 := claim_2_9_B_iff_F hS
  tfae_finish

/-- The properties (A)-(F) hold for the utility function `x₁ x₂` of two products. -/
theorem claim_2_9_instance :
    PropertyA (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ ∧
      PropertyB (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ ∧
      PropertyC (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ ∧
      PropertyD (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ ∧
      PropertyE (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ ∧
      PropertyF (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ := by
  have h := claim_2_9_tfae (f := fun x : Fin 2 → ℝ => x 0 * x 1) (X := Set.univ)
    (C := fun _ => Set.univ) (Set.pi_univ _).symm
  have hB : PropertyB (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ := example_2_6_2_c
  exact ⟨(h.out 1 2).2 hB, hB, (h.out 3 2).2 hB, (h.out 4 2).2 hB, (h.out 5 2).2 hB,
    (h.out 6 2).2 hB⟩

/-- **(E) with fixed levels only** (Topkis, p. 93, "By Theorem 2.8.12, (E) implies (B)"). Let `X` be
a sublattice on which `f` has bounded differences. If for each separable perturbation of `f` and
each single product `j` the optimal levels of the other products are increasing in the level of `j`,
then `f` is supermodular; and conversely. No other feasible sets are used. -/
theorem claim_2_9_E_fixed_levels {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hγ : ∃ γ : ℝ, ∀ x ∈ X, ∀ y ∈ X, f y - f x < γ / 2) :
    PropertyB f X ↔ ∀ w : (ι → ℝ) → ℝ, IsSeparable w → ∀ j : ι,
      IncreasingCorrOn (fun y => argmaxOn (fun x => f x + w x) (fixedChoices X {j}ᶜ y))
        {y | (argmaxOn (fun x => f x + w x) (fixedChoices X {j}ᶜ y)).Nonempty} := by
  refine ⟨fun h w hw j => ((claim_2_9_B_iff_E hX).1 h w hw).1 _, fun h => ?_⟩
  obtain ⟨γ, hγ⟩ := hγ
  by_contra hf
  obtain ⟨x, hx, y, hy, hlt, hbox⟩ := converses_exists_pair hX hf
  have hxy : ¬x ≤ y := fun h => by
    rw [sup_eq_right.2 h, inf_eq_left.2 h] at hlt
    linarith
  have hyx : ¬y ≤ x := fun h => by
    rw [sup_eq_left.2 h, inf_eq_right.2 h] at hlt
    linarith
  obtain ⟨i, hi⟩ := not_forall.1 hxy
  obtain ⟨j, hj⟩ := not_forall.1 hyx
  rw [not_le] at hi hj
  have em : (x ⊓ y) j = x j := inf_eq_left.2 hj.le
  have es : (x ⊔ y) j = y j := sup_eq_right.2 hj.le
  have hmem : ∀ z ∈ X, (∀ k, z k = x k ∨ z k = y k) → z = x ∨ z = y ∨ z = x ⊔ y ∨ z = x ⊓ y :=
    fun z hz hz' => by
      have : z ∈ X ∩ Set.univ.pi (fun k => {x k, y k}) := ⟨hz, fun k _ => hz' k⟩
      rwa [hbox] at this
  obtain ⟨w, hw, h1, h2⟩ := separable_two_points (F := f) (G := f)
    (A := fixedChoices X {j}ᶜ (x ⊓ y)) (B := fixedChoices X {j}ᶜ y) (x := x) (y := y)
    (equivalences_mem_single.2 ⟨hx, em.symm⟩) (equivalences_mem_single.2 ⟨hy, rfl⟩)
    (equivalences_mem_single.2 ⟨hX.infClosed hx hy, rfl⟩)
    (equivalences_mem_single.2 ⟨hX.supClosed hx hy, es⟩)
    (fun z hz hz' => by
      obtain ⟨hz1, hz2⟩ := equivalences_mem_single.1 hz
      rw [em] at hz2
      rcases hmem z hz1 hz' with e | e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hz2) hj.ne'
      · rw [e, es] at hz2
        exact absurd hz2 hj.ne'
      · exact Or.inr e)
    (fun z hz hz' => by
      obtain ⟨hz1, hz2⟩ := equivalences_mem_single.1 hz
      rcases hmem z hz1 hz' with e | e | e | e
      · exact absurd (e ▸ hz2) hj.ne
      · exact Or.inl e
      · exact Or.inr e
      · rw [e, em] at hz2
        exact absurd hz2 hj.ne)
    hi (fun u hu v hv => hγ u hu.1 v hv.1) (fun u hu v hv => hγ u hu.1 v hv.1) hlt
  have h3 := h w hw j (s := x ⊓ y) ⟨x, by rw [h1]; rfl⟩ (t := y) ⟨y, by rw [h2]; rfl⟩ inf_le_right
  dsimp only at h3
  rw [h1, h2] at h3
  exact hxy (inf_eq_left.1 (h3 (a := x) rfl (b := y) rfl).1)

/-- **(F) with the whole feasible set only** (Topkis, p. 93, "By Theorem 2.7.4, (F) implies (B)"):
if `f` has bounded differences on the sublattice `X`, then `f` is supermodular if and only if the
optimal solutions on `X` of each separable perturbation of `f` form a sublattice. -/
theorem claim_2_9_F_whole_set {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hγ : ∃ γ : ℝ, ∀ x ∈ X, ∀ y ∈ X, f y - f x < γ / 2) :
    PropertyB f X ↔ ∀ w : (ι → ℝ) → ℝ, IsSeparable w → PropertyJ (fun x => f x + w x) X :=
  theorem_2_7_4_iff hX hγ

/-! ### The weaker properties -/

/-- **(B) implies (G)** (Topkis, p. 93, from Lemma 2.6.5(b)). -/
theorem claim_2_9_B_imp_G {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (h : PropertyB f X) :
    PropertyG f X := lemma_2_6_5_b h

/-- **(G) implies (J)** (Topkis, p. 93, from Theorem 2.7.2). -/
theorem claim_2_9_G_imp_J {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (h : PropertyG f X) : PropertyJ f X := theorem_2_7_2 hX h

/-- **(D), (E) and (F) are perturbed versions of (G), (H) and (J)** (Topkis, p. 92): (D) is (G) for
all linear perturbations, (E) is (H) for all separable ones, and (F) contains (J) for all separable
ones; with the perturbation zero, (D), (E) and (F) imply (G), (H) and (J). -/
theorem claim_2_9_perturbed {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) :
    (PropertyD f X ↔ ∀ p : ι → ℝ, PropertyG (fun x => f x + ∑ i, p i * x i) X) ∧
    (PropertyE f X ↔ ∀ w : (ι → ℝ) → ℝ, IsSeparable w → PropertyH (fun x => f x + w x) X) ∧
    (PropertyF f X → ∀ w : (ι → ℝ) → ℝ, IsSeparable w → PropertyJ (fun x => f x + w x) X) ∧
    (PropertyD f X → PropertyG f X) ∧ (PropertyE f X → PropertyH f X) ∧
    (PropertyF f X → PropertyJ f X) := by
  have h0 : IsSeparable fun _ : ι → ℝ => (0 : ℝ) := ⟨fun _ _ => 0, fun _ => by simp⟩
  refine ⟨Iff.rfl, Iff.rfl, fun h w hw => h w hw X subset_rfl hX, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · simpa [PropertyG] using h 0
  · simpa [PropertyH] using h _ h0
  · simpa [PropertyJ] using h _ h0 X subset_rfl hX

/-- **Property (I) is monotonicity in the level of each single product** (Topkis, p. 93, from
Corollary 2.8.4). Let `X` be a compact sublattice and `f` upper semicontinuous on `X`. Then (I)
holds if and only if for each product `j` the optimal levels of the other products are increasing in
the level of `j`. -/
theorem claim_2_9_I_iff {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hc : IsCompact X) (hf : UpperSemicontinuousOn f X) :
    PropertyI f X ↔ ∀ j : ι, IncreasingCorrOn (fun y => argmaxOn f (fixedChoices X {j}ᶜ y))
      {y | (argmaxOn f (fixedChoices X {j}ᶜ y)).Nonempty} := by
  classical
  constructor
  · intro h j
    obtain ⟨g, hg, hgf⟩ := h j
    have h1 := (claim_2_9_G_imp_H hX (claim_2_9_B_imp_G hg)).1 {j}ᶜ
    simpa only [hgf] using h1
  · intro h j
    let P : Set ℝ := (fun x : ι → ℝ => x j) '' X
    let S : P → Set (ι → ℝ) := fun t => {x | x ∈ X ∧ x j = t}
    have hSf : ∀ (y : ι → ℝ) (hy : y j ∈ P), fixedChoices X {j}ᶜ y = S ⟨y j, hy⟩ := fun y hy =>
      Set.ext fun x => equivalences_mem_single
    have hne : ∀ t, (S t).Nonempty := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    have hSc : ∀ t, IsCompact (S t) := fun t =>
      hc.inter_right (isClosed_eq (continuous_apply j) continuous_const)
    have hinc : IncreasingCorrOn (fun t : P => argmaxOn f (S t)) Set.univ := by
      rintro s - t - hst a ha b hb
      have ea : (a ⊓ b) j = s := by
        rw [Pi.inf_apply, ha.1.2, hb.1.2]
        exact inf_eq_left.2 hst
      have e1 : fixedChoices X {j}ᶜ (a ⊓ b) = S s := Set.ext fun x => by
        rw [equivalences_mem_single, ea]
        rfl
      have e2 : fixedChoices X {j}ᶜ b = S t := Set.ext fun x => by
        rw [equivalences_mem_single, hb.1.2]
        rfl
      have h1 := h j (s := a ⊓ b) ⟨a, by rwa [e1]⟩ (t := b) ⟨b, by rwa [e2]⟩ inf_le_right
      dsimp only at h1
      rw [e1, e2] at h1
      exact h1 ha hb
    obtain ⟨F, hF, hFS⟩ := corollary_2_8_4 (g := fun x _ => f x) hne hSc
      (fun t => hf.mono fun x hx => hx.1) hinc
    let g : (ι → ℝ) → ℝ := fun x => if h : x j ∈ P then F x ⟨x j, h⟩ else 0
    have hgF : ∀ (x : ι → ℝ) (t : P), x j = t → g x = F x t := by
      rintro x ⟨t, ht⟩ rfl
      simp only [g, ht, ↓reduceDIte]
    refine ⟨g, fun x hx y hy => ?_, fun y => ?_⟩
    · have hxP : x j ∈ P := ⟨x, hx, rfl⟩
      have hyP : y j ∈ P := ⟨y, hy, rfl⟩
      have h1 := hF (x := (x, ⟨x j, hxP⟩)) (Set.mem_univ _) (y := (y, ⟨y j, hyP⟩)) (Set.mem_univ _)
      rw [hgF x ⟨x j, hxP⟩ rfl, hgF y ⟨y j, hyP⟩ rfl]
      rcases le_total (x j) (y j) with hle | hle
      · have hle' : (⟨x j, hxP⟩ : P) ≤ ⟨y j, hyP⟩ := hle
        rw [hgF (x ⊔ y) ⟨y j, hyP⟩ (sup_eq_right.2 hle),
          hgF (x ⊓ y) ⟨x j, hxP⟩ (inf_eq_left.2 hle)]
        simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hle',
          inf_eq_left.2 hle'] using h1
      · have hle' : (⟨y j, hyP⟩ : P) ≤ ⟨x j, hxP⟩ := hle
        rw [hgF (x ⊔ y) ⟨x j, hxP⟩ (sup_eq_left.2 hle),
          hgF (x ⊓ y) ⟨y j, hyP⟩ (inf_eq_right.2 hle)]
        simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hle',
          inf_eq_right.2 hle'] using h1
    · by_cases hy : y j ∈ P
      · rw [hSf y hy, ← (hFS ⟨y j, hy⟩).2, ← (hFS ⟨y j, hy⟩).1]
        have e : ∀ x ∈ S ⟨y j, hy⟩, g x = F x ⟨y j, hy⟩ := fun x hx => hgF x _ hx.2
        ext x
        constructor
        · rintro ⟨hx, hm⟩
          exact ⟨hx, fun v hv => by
            have := hm v hv
            rwa [e v hv, e x hx] at this⟩
        · rintro ⟨hx, hm⟩
          exact ⟨hx, fun v hv => by
            rw [e v hv, e x hx]
            exact hm v hv⟩
      · have h0 : fixedChoices X {j}ᶜ y = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨h1, h2⟩ := equivalences_mem_single.1 hx
          exact hy ⟨x, h1, h2⟩
        rw [h0]
        ext x
        exact ⟨fun hx => absurd hx.1 (Set.notMem_empty x),
          fun hx => absurd hx.1 (Set.notMem_empty x)⟩

/-- **(H) implies (I)** (Topkis, p. 93, from Corollary 2.8.4), for a compact sublattice `X` and `f`
upper semicontinuous on `X`: the conditions of Corollary 2.8.4. -/
theorem claim_2_9_H_imp_I {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hc : IsCompact X) (hf : UpperSemicontinuousOn f X)
    (h : PropertyH f X) : PropertyI f X :=
  (claim_2_9_I_iff hX hc hf).2 fun j => h.1 {j}ᶜ

/-- **Summary of the implications among the properties (B), (G), (H), (I) and (J)** (Topkis, p. 92)
on a compact sublattice `X`, with `f` upper semicontinuous on `X`: (B) implies (G), (G) and (H) are
equivalent, and they imply (I) and (J). -/
theorem claim_2_9_implications {ι : Type*} [Finite ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hc : IsCompact X) (hf : UpperSemicontinuousOn f X) :
    (PropertyB f X → PropertyG f X) ∧ (PropertyG f X ↔ PropertyH f X) ∧
      (PropertyG f X → PropertyI f X ∧ PropertyJ f X) :=
  ⟨claim_2_9_B_imp_G, claim_2_9_G_iff_H hX, fun h =>
    ⟨claim_2_9_H_imp_I hX hc hf (claim_2_9_G_imp_H hX h), claim_2_9_G_imp_J hX h⟩⟩

end Topkis.ComparativeStatics

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complementarity equivalences: implications that fail

Topkis, *Supermodularity and Complementarity*, Section 2.9, pp. 92-93. The book omits technical
details in this section. These examples show what its statements need.

* `claim_2_9_A_not_imp_B`: (A) does not imply (B) on a sublattice that is not a box.
* `claim_2_9_whole_set_not_enough`: with *linear* perturbations, the properties (C), (E) and (F) are
  strictly weaker than (B) if they are stated for the whole feasible set only.
* `claim_2_9_IJ_not_imp_G`: (I) and (J) together do not imply (G); and (H) must include monotonicity
  in the feasible set, because monotonicity in the levels of other products does not imply (G).
* `claim_2_9_G_strictly_weaker`: (G) does not imply (B), not even for a strictly increasing
  transformation of the utility function.
-/

namespace Topkis.ComparativeStatics

open Topkis.Lattices Topkis.SupermodularFunctions

/-! ### (A) without (B) on a sublattice that is not a box -/

/-- The sublattice `{x : x₁ = x₂}` of `{0, 1}³`. -/
def tiedProducts : Set (Fin 3 → ℝ) := {x | (∀ i, x i = 0 ∨ x i = 1) ∧ x 0 = x 1}

/-- The set `tiedProducts` is a sublattice. -/
theorem tiedProducts_isSublattice : IsSublattice tiedProducts := by
  constructor
  · intro a ha b hb
    refine ⟨fun i => ?_, ?_⟩
    · rcases max_choice (a i) (b i) with h | h
      · rw [Pi.sup_apply, h]
        exact ha.1 i
      · rw [Pi.sup_apply, h]
        exact hb.1 i
    · rw [Pi.sup_apply, Pi.sup_apply, ha.2, hb.2]
  · intro a ha b hb
    refine ⟨fun i => ?_, ?_⟩
    · rcases min_choice (a i) (b i) with h | h
      · rw [Pi.inf_apply, h]
        exact ha.1 i
      · rw [Pi.inf_apply, h]
        exact hb.1 i
    · rw [Pi.inf_apply, Pi.inf_apply, ha.2, hb.2]

/-- **(A) does not imply (B) on a sublattice that is not a box** (compare Topkis, p. 93). On the
four points of `{0, 1}³` with `x₁ = x₂`, where no single level can be changed except the third, each
function has increasing differences, but `x₁ (1 - x₃)` is not supermodular. -/
theorem claim_2_9_A_not_imp_B : IsSublattice tiedProducts ∧
    PropertyA (fun x : Fin 3 → ℝ => x 0 * (1 - x 2)) tiedProducts ∧
    ¬PropertyB (fun x : Fin 3 → ℝ => x 0 * (1 - x 2)) tiedProducts := by
  refine ⟨tiedProducts_isSublattice, ?_, fun h => ?_⟩
  · intro i j hij z x y s t _ _ h1 h2 h3 h4
    have a1 := h1.2
    have a2 := h2.2
    have a3 := h3.2
    have a4 := h4.2
    have key : x = y ∨ s = t := by
      fin_cases i <;> fin_cases j <;> simp_all [Function.update]
    rcases key with rfl | rfl
    · exact le_rfl
    · simp
  · have h1 := h (x := ![1, 1, 0]) ⟨fun i => by fin_cases i <;> simp, by simp⟩
      (y := ![0, 0, 1]) ⟨fun i => by fin_cases i <;> simp, by simp⟩
    norm_num [Pi.sup_apply, Pi.inf_apply] at h1

/-! ### Linear perturbations on the whole feasible set -/

/-- The grid `{0, 1, 2}²`. -/
def threeByThree : Set (Fin 2 → ℝ) := {x | ∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2}

/-- The utility function on `{0, 1, 2}²` that is `1` at the four corners, `-1/2` at the centre and
`0` at the other points. -/
noncomputable def cornerUtility (x : Fin 2 → ℝ) : ℝ :=
  (if x 0 = 1 then -1 / 2 else 1 / 2) + (if x 1 = 1 then -1 / 2 else 1 / 2) +
    if x 0 = 1 ∧ x 1 = 1 then 1 / 2 else 0

/-- The maximizers of a linear perturbation of `cornerUtility`, with some levels fixed: each free
level is `0` or `2`, and it maximizes `p i * x i` on `{0, 2}`. -/
theorem cornerUtility_argmax (p : Fin 2 → ℝ) (I : Set (Fin 2)) (y : Fin 2 → ℝ) :
    argmaxOn (fun x => cornerUtility x + ∑ i, p i * x i) (fixedChoices threeByThree I y) =
      {x | x ∈ fixedChoices threeByThree I y ∧
        ∀ i ∈ I, (x i = 0 ∧ p i ≤ 0) ∨ (x i = 2 ∧ 0 ≤ p i)} := by
  ext x
  simp only [Fin.sum_univ_two]
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun i hi => ?_⟩
    have hx0 := hx.1 0
    have hx1 := hx.1 1
    fin_cases i
    · have hc : ∀ v : ℝ, v = 0 ∨ v = 1 ∨ v = 2 → ![v, x 1] ∈ fixedChoices threeByThree I y :=
        fun v hv => ⟨fun k => by fin_cases k; exacts [hv, hx1], fun k hk => by
          fin_cases k
          exacts [absurd hi hk, hx.2 1 hk]⟩
      have h0 := hm _ (hc 0 (by simp))
      have h2 := hm _ (hc 2 (by simp))
      dsimp only [cornerUtility] at h0 h2
      rcases hx0 with e | e | e <;> by_cases e1 : x 1 = 1 <;>
        norm_num [e, e1] at h0 h2 ⊢ <;> linarith
    · have hc : ∀ v : ℝ, v = 0 ∨ v = 1 ∨ v = 2 → ![x 0, v] ∈ fixedChoices threeByThree I y :=
        fun v hv => ⟨fun k => by fin_cases k; exacts [hx0, hv], fun k hk => by
          fin_cases k
          exacts [hx.2 0 hk, absurd hi hk]⟩
      have h0 := hm _ (hc 0 (by simp))
      have h2 := hm _ (hc 2 (by simp))
      dsimp only [cornerUtility] at h0 h2
      rcases hx1 with e | e | e <;> by_cases e1 : x 0 = 1 <;>
        norm_num [e, e1] at h0 h2 ⊢ <;> linarith
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun z hz => ?_⟩
    have hout : ∀ i ∉ I, z i = x i := fun i hi => (hz.2 i hi).trans (hx.2 i hi).symm
    have hin : ∀ i ∈ I, (if z i = 1 then (-1 / 2 : ℝ) else 1 / 2) + p i * z i +
        (if z i = 1 then 1 / 2 else 0) ≤
          (if x i = 1 then (-1 / 2 : ℝ) else 1 / 2) + p i * x i := by
      intro i hi
      rcases hm i hi with ⟨e, hp⟩ | ⟨e, hp⟩ <;> rcases hz.1 i with e' | e' | e' <;>
        norm_num [e, e'] <;> linarith
    have hhalf : ∀ i, (0 : ℝ) ≤ if z i = 1 then 1 / 2 else 0 := fun i => by
      split_ifs <;> norm_num
    have hz0 : (if z 0 = 1 ∧ z 1 = 1 then (1 / 2 : ℝ) else 0) ≤ if z 0 = 1 then 1 / 2 else 0 := by
      by_cases h0 : z 0 = 1 <;> by_cases h1 : z 1 = 1 <;> norm_num [h0, h1]
    have hz1 : (if z 0 = 1 ∧ z 1 = 1 then (1 / 2 : ℝ) else 0) ≤ if z 1 = 1 then 1 / 2 else 0 := by
      by_cases h0 : z 0 = 1 <;> by_cases h1 : z 1 = 1 <;> norm_num [h0, h1]
    have hxc : (0 : ℝ) ≤ if x 0 = 1 ∧ x 1 = 1 then 1 / 2 else 0 := by split_ifs <;> norm_num
    dsimp only [cornerUtility]
    by_cases i0 : (0 : Fin 2) ∈ I <;> by_cases i1 : (1 : Fin 2) ∈ I
    · linarith [hin 0 i0, hin 1 i1, hhalf 1]
    · have := hin 0 i0
      rw [hout 1 i1] at hz0 ⊢
      linarith
    · have := hin 1 i1
      rw [hout 0 i0] at hz1 ⊢
      linarith
    · rw [hout 0 i0, hout 1 i1]

/-- **Linear perturbations on the whole feasible set are not enough** (compare Topkis, p. 93, and
Example 2.8.5). On the box `X = {0, 1, 2}²` the function `cornerUtility` is not supermodular, but

* the maximizers of `f x - p · x` on `X` exist and are decreasing in the price vector `p`;
* for each linear perturbation, the optimal levels of any set of products are increasing in the
  levels of the other products;
* for each linear perturbation the maximizers on `X` form a sublattice.

So (C) must be read for all sublattices of `X`, and in (E) and (F) one needs either all sublattices
or all separable perturbations. -/
theorem claim_2_9_whole_set_not_enough :
    threeByThree = Set.univ.pi (fun _ => {0, 1, 2}) ∧ ¬PropertyB cornerUtility threeByThree ∧
    (∀ p : Fin 2 → ℝ,
      (argmaxOn (fun x => cornerUtility x - ∑ i, p i * x i) threeByThree).Nonempty) ∧
    DecreasingCorrOn (fun p : Fin 2 → ℝ =>
      argmaxOn (fun x => cornerUtility x - ∑ i, p i * x i) threeByThree) Set.univ ∧
    (∀ p : Fin 2 → ℝ,
      SolutionsIncreaseInFixedLevels (fun x => cornerUtility x + ∑ i, p i * x i) threeByThree) ∧
    ∀ p : Fin 2 → ℝ, PropertyJ (fun x => cornerUtility x + ∑ i, p i * x i) threeByThree := by
  have hbox : threeByThree = Set.univ.pi (fun _ => {0, 1, 2}) := by
    ext x
    simp [threeByThree, Set.mem_pi]
  have hX : IsSublattice threeByThree := by
    rw [hbox]
    exact isSublattice_box fun _ => ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  have hall : fixedChoices threeByThree Set.univ 0 = threeByThree := by
    ext x
    simp [fixedChoices]
  have harg : ∀ p : Fin 2 → ℝ, argmaxOn (fun x => cornerUtility x + ∑ i, p i * x i) threeByThree =
      {x | x ∈ threeByThree ∧ ∀ i, (x i = 0 ∧ p i ≤ 0) ∨ (x i = 2 ∧ 0 ≤ p i)} := fun p => by
    have h := cornerUtility_argmax p Set.univ 0
    rw [hall] at h
    simpa using h
  have hneg : ∀ p x : Fin 2 → ℝ, cornerUtility x - ∑ i, p i * x i =
      cornerUtility x + ∑ i, (-p) i * x i := fun p x => by simp [sub_eq_add_neg]
  have hinc : ∀ q r : Fin 2 → ℝ, q ≤ r →
      InducedLE (argmaxOn (fun x => cornerUtility x + ∑ i, q i * x i) threeByThree)
        (argmaxOn (fun x => cornerUtility x + ∑ i, r i * x i) threeByThree) := by
    intro q r hqr
    rw [harg, harg]
    intro a ha b hb
    refine ⟨⟨hX.infClosed ha.1 hb.1, fun i => ?_⟩, hX.supClosed ha.1 hb.1, fun i => ?_⟩
    · have := hqr i
      rw [Pi.inf_apply]
      rcases ha.2 i with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases hb.2 i with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        rw [e, e'] <;> norm_num <;> linarith
    · have := hqr i
      rw [Pi.sup_apply]
      rcases ha.2 i with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases hb.2 i with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        rw [e, e'] <;> norm_num <;> linarith
  refine ⟨hbox, fun h => ?_, fun p => ?_, fun s _ t _ hst => ?_, fun p I s _ t _ hst => ?_,
    fun p => inducedLE_self_iff.1 (hinc p p le_rfl)⟩
  · have h1 := h (x := ![1, 1]) (fun i => by fin_cases i <;> simp) (y := ![2, 0])
      (fun i => by fin_cases i <;> simp)
    norm_num [cornerUtility, Pi.sup_apply, Pi.inf_apply] at h1
  · simp only [hneg]
    rw [harg]
    refine ⟨fun i => if (-p) i ≤ 0 then 0 else 2, fun i => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      split_ifs with h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, (not_le.1 h).le⟩
  · simp only [hneg]
    exact hinc _ _ (neg_le_neg hst)
  · dsimp only
    rw [cornerUtility_argmax, cornerUtility_argmax]
    intro a ha b hb
    obtain ⟨h1, h2⟩ := equivalences_fixedChoices_increasing hX I (Set.mem_univ s) (Set.mem_univ t)
      hst ha.1 hb.1
    refine ⟨⟨h1, fun i hi => ?_⟩, h2, fun i hi => ?_⟩
    · rcases min_choice (a i) (b i) with e | e
      · rw [Pi.inf_apply, e]
        exact ha.2 i hi
      · rw [Pi.inf_apply, e]
        exact hb.2 i hi
    · rcases max_choice (a i) (b i) with e | e
      · rw [Pi.sup_apply, e]
        exact ha.2 i hi
      · rw [Pi.sup_apply, e]
        exact hb.2 i hi

/-! ### (I) and (J) without (G) -/

/-- The grid `{0, 1, 2} × {0, 1}`. -/
def threeByTwo : Set (Fin 2 → ℝ) := {x | (x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) ∧ (x 1 = 0 ∨ x 1 = 1)}

/-- A utility function on `{0, 1, 2} × {0, 1}` with values `3, 1, 2` for `x₂ = 0` and `13, 12, 11`
for `x₂ = 1`. The preference between `x₁ = 1` and `x₁ = 2`, which are never optimal, is reversed. -/
noncomputable def reversalUtility (x : Fin 2 → ℝ) : ℝ :=
  if x 1 = 1 then (if x 0 = 0 then 13 else if x 0 = 1 then 12 else 11)
  else if x 0 = 0 then 3 else if x 0 = 1 then 1 else 2

/-- The maximizers of `reversalUtility` with some levels fixed. -/
theorem reversalUtility_argmax (I : Set (Fin 2)) (y : Fin 2 → ℝ) :
    argmaxOn reversalUtility (fixedChoices threeByTwo I y) =
      {x | x ∈ fixedChoices threeByTwo I y ∧ (0 ∈ I → x 0 = 0) ∧ (1 ∈ I → x 1 = 1)} := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun hi => ?_, fun hi => ?_⟩
    · have h0 := hm ![0, x 1] ⟨⟨by simp, by simpa using hx.1.2⟩, fun k hk => by
        fin_cases k
        exacts [absurd hi hk, hx.2 1 hk]⟩
      rcases hx.1.1 with e | e | e <;> rcases hx.1.2 with e1 | e1 <;>
        first | assumption | exact absurd h0 (by norm_num [reversalUtility, e, e1])
    · have h0 := hm ![x 0, 1] ⟨⟨by simpa using hx.1.1, by simp⟩, fun k hk => by
        fin_cases k
        exacts [hx.2 0 hk, absurd hi hk]⟩
      rcases hx.1.1 with e | e | e <;> rcases hx.1.2 with e1 | e1 <;>
        first | assumption | exact absurd h0 (by norm_num [reversalUtility, e, e1])
  · rintro ⟨hx, h0, h1⟩
    refine ⟨hx, fun z hz => ?_⟩
    have hout : ∀ i ∉ I, z i = x i := fun i hi => (hz.2 i hi).trans (hx.2 i hi).symm
    simp only [reversalUtility]
    by_cases i0 : (0 : Fin 2) ∈ I <;> by_cases i1 : (1 : Fin 2) ∈ I
    · simp only [h0 i0, h1 i1, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h0 i0, hout 1 i1, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h1 i1, hout 0 i0, ↓reduceIte]
      split_ifs <;> norm_num
    · rw [hout 0 i0, hout 1 i1]

/-- **(I) and (J) do not imply (G)** (compare Topkis, pp. 92-93). On the box `{0, 1, 2} × {0, 1}`
the function `reversalUtility` has the properties (I) and (J), and the optimal levels of any set of
products are increasing in the levels of the other products; but it is not quasisupermodular, so by
`claim_2_9_G_iff_H` it does not have property (H). The part of (H) in which the feasible set is the
parameter cannot be left out. -/
theorem claim_2_9_IJ_not_imp_G :
    IsSublattice threeByTwo ∧ PropertyI reversalUtility threeByTwo ∧
    PropertyJ reversalUtility threeByTwo ∧
    SolutionsIncreaseInFixedLevels reversalUtility threeByTwo ∧
    ¬PropertyG reversalUtility threeByTwo ∧ ¬PropertyH reversalUtility threeByTwo := by
  have hbox : threeByTwo = Set.univ.pi ![{0, 1, 2}, {0, 1}] := by
    ext x
    simp [threeByTwo, Set.mem_pi, Fin.forall_fin_two]
  have hX : IsSublattice threeByTwo := by
    rw [hbox]
    exact isSublattice_box fun _ => ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  have hfin : threeByTwo.Finite := by
    rw [hbox]
    refine Set.Finite.pi fun i => ?_
    fin_cases i <;> simp
  have hinc : SolutionsIncreaseInFixedLevels reversalUtility threeByTwo := by
    intro I s _ t _ hst
    dsimp only
    rw [reversalUtility_argmax, reversalUtility_argmax]
    intro a ha b hb
    obtain ⟨h1, h2⟩ := equivalences_fixedChoices_increasing hX I (Set.mem_univ s) (Set.mem_univ t)
      hst ha.1 hb.1
    refine ⟨⟨h1, fun hi => ?_, fun hi => ?_⟩, h2, fun hi => ?_, fun hi => ?_⟩
    · rw [Pi.inf_apply, ha.2.1 hi, hb.2.1 hi, inf_idem]
    · rw [Pi.inf_apply, ha.2.2 hi, hb.2.2 hi, inf_idem]
    · rw [Pi.sup_apply, ha.2.1 hi, hb.2.1 hi, sup_idem]
    · rw [Pi.sup_apply, ha.2.2 hi, hb.2.2 hi, sup_idem]
  have hG : ¬PropertyG reversalUtility threeByTwo := by
    intro h
    have h1 := (h (x := ![2, 0]) ⟨by simp, by simp⟩ (y := ![1, 1]) ⟨by simp, by simp⟩).1
    norm_num [reversalUtility, Pi.sup_apply, Pi.inf_apply] at h1
  refine ⟨hX, (claim_2_9_I_iff hX hfin.isCompact
    (hfin.continuousOn _).upperSemicontinuousOn).2 fun j => hinc _, ?_, hinc, hG,
    fun h => hG ((claim_2_9_G_iff_H hX).2 h)⟩
  have hall : fixedChoices threeByTwo Set.univ 0 = threeByTwo := by
    ext x
    simp [fixedChoices]
  have h1 := hinc Set.univ (s := 0) (t := 0)
  have h2 : (argmaxOn reversalUtility (fixedChoices threeByTwo Set.univ 0)).Nonempty := by
    rw [reversalUtility_argmax, hall]
    exact ⟨![0, 1], ⟨by simp, by simp⟩, by simp, by simp⟩
  have h3 := h1 h2 h2 le_rfl
  dsimp only at h3
  rw [hall] at h3
  exact inducedLE_self_iff.1 h3

/-! ### (G) is strictly weaker than (B) -/

/-- The embedding of the lattice `{0, 1} × {0, 1, 2, 3}` of Example 2.6.6 in the plane. -/
def gridEmbedding (q : Fin 2 × Fin 4) : Fin 2 → ℝ := ![((q.1 : ℕ) : ℝ), ((q.2 : ℕ) : ℝ)]

/-- The embedding is injective. -/
theorem gridEmbedding_injective : Function.Injective gridEmbedding := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [gridEmbedding, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

/-- The embedding preserves joins and meets. -/
theorem gridEmbedding_sup_inf (a b : Fin 2 × Fin 4) :
    gridEmbedding a ⊔ gridEmbedding b = gridEmbedding (a ⊔ b) ∧
      gridEmbedding a ⊓ gridEmbedding b = gridEmbedding (a ⊓ b) := by
  constructor
  · ext i
    fin_cases i
    · simp [gridEmbedding, Fin.coe_max]
    · simp [gridEmbedding, Fin.coe_max]
  · ext i
    fin_cases i
    · simp [gridEmbedding, Fin.coe_min]
    · simp [gridEmbedding, Fin.coe_min]

/-- **(G) is strictly weaker than (B), and than any strictly increasing transformation of (B)**
(Topkis, pp. 92-93, from Example 2.6.6). There are a finite sublattice `X` of the plane, a product
of two sets of numbers, and a function `f` that is quasisupermodular on `X`, such that `f` is not
`h (u x)` on `X` for any `u` supermodular on `X` and any `h` strictly increasing on the values of
`u`. In particular `f` is not supermodular. -/
theorem claim_2_9_G_strictly_weaker : ∃ (X : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ),
    IsSublattice X ∧ X.Finite ∧ (∃ C : Fin 2 → Set ℝ, X = Set.univ.pi C) ∧
    PropertyG f X ∧ ¬PropertyB f X ∧
    ¬∃ (u : (Fin 2 → ℝ) → ℝ) (h : ℝ → ℝ), PropertyB u X ∧ StrictMonoOn h (u '' X) ∧
      ∀ x ∈ X, f x = h (u x) := by
  let m : Fin 2 × Fin 4 → ℝ := fun q => ((milgromShannonExample q : ℕ) : ℝ)
  let f : (Fin 2 → ℝ) → ℝ := Function.extend gridEmbedding m 0
  have hf : ∀ q, f (gridEmbedding q) = m q := gridEmbedding_injective.extend_apply m 0
  have hnot : ¬∃ (u : (Fin 2 → ℝ) → ℝ) (h : ℝ → ℝ), PropertyB u (Set.range gridEmbedding) ∧
      StrictMonoOn h (u '' Set.range gridEmbedding) ∧
      ∀ x ∈ Set.range gridEmbedding, f x = h (u x) := by
    rintro ⟨u, h, hu, hh, huh⟩
    have hsurj : ∀ c : Fin 5, ∃ x, milgromShannonExample x = c := by decide
    choose s hs using hsurj
    have hmem : ∀ q, u (gridEmbedding q) ∈ u '' Set.range gridEmbedding := fun q =>
      ⟨_, ⟨q, rfl⟩, rfl⟩
    have hval : ∀ q, h (u (gridEmbedding q)) = m q := fun q => by rw [← huh _ ⟨q, rfl⟩, hf]
    refine example_2_6_6 (fun c => u (gridEmbedding (s c))) (fun c d hcd => ?_) fun a _ b _ => ?_
    · refine (hh.lt_iff_lt (hmem _) (hmem _)).1 ?_
      rw [hval, hval]
      dsimp only [m]
      rw [hs, hs]
      exact Nat.cast_lt.2 hcd
    · have e : ∀ q, u (gridEmbedding (s (milgromShannonExample q))) = u (gridEmbedding q) :=
        fun q => hh.injOn (hmem _) (hmem _) (by
          rw [hval, hval]
          dsimp only [m]
          rw [hs])
      simp only [e]
      rw [← (gridEmbedding_sup_inf a b).1, ← (gridEmbedding_sup_inf a b).2]
      exact hu ⟨a, rfl⟩ ⟨b, rfl⟩
  refine ⟨Set.range gridEmbedding, f, ⟨?_, ?_⟩, Set.finite_range _,
    ⟨![Set.range fun a : Fin 2 => ((a : ℕ) : ℝ), Set.range fun a : Fin 4 => ((a : ℕ) : ℝ)], ?_⟩,
    ?_, fun h => hnot ⟨f, id, h, strictMonoOn_id, fun _ _ => rfl⟩, hnot⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊔ b, (gridEmbedding_sup_inf a b).1.symm⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊓ b, (gridEmbedding_sup_inf a b).2.symm⟩
  · ext x
    rw [Set.mem_univ_pi, Fin.forall_fin_two]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, rfl⟩, ⟨a.2, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(a, b), funext fun i => ?_⟩
      fin_cases i
      exacts [ha, hb]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [(gridEmbedding_sup_inf a b).1, (gridEmbedding_sup_inf a b).2, hf, hf, hf, hf]
    have h1 := example_2_6_6_quasisupermodular (Set.mem_univ a) (Set.mem_univ b)
    exact ⟨fun h => Nat.cast_le.2 (h1.1 (Nat.cast_le.1 h)),
      fun h => Nat.cast_lt.2 (h1.2 (Nat.cast_lt.1 h))⟩

end Topkis.ComparativeStatics

set_option linter.style.longLine false
#print axioms Topkis.ComparativeStatics.argminOn
#print axioms Topkis.ComparativeStatics.claim_2_1_argmin
#print axioms Topkis.ComparativeStatics.optimalSolutions
#print axioms Topkis.ComparativeStatics.minimalSolutions
#print axioms Topkis.ComparativeStatics.solvableSet
#print axioms Topkis.ComparativeStatics.problems_minimal_eq
#print axioms Topkis.ComparativeStatics.problems_increasing_solvable_iff
#print axioms Topkis.ComparativeStatics.claim_2_1_increasing_selection
#print axioms Topkis.ComparativeStatics.joinCoords
#print axioms Topkis.ComparativeStatics.joinCoords_mem
#print axioms Topkis.ComparativeStatics.joinCoords_notMem
#print axioms Topkis.ComparativeStatics.joinCoords_coordProj
#print axioms Topkis.ComparativeStatics.coordProj_joinCoords
#print axioms Topkis.ComparativeStatics.coordProj_compl_joinCoords
#print axioms Topkis.ComparativeStatics.joinCoords_sup
#print axioms Topkis.ComparativeStatics.joinCoords_inf
#print axioms Topkis.ComparativeStatics.partialChoices
#print axioms Topkis.ComparativeStatics.partialChoices_eq_sectionAt
#print axioms Topkis.ComparativeStatics.partialChoices_nonempty_iff
#print axioms Topkis.ComparativeStatics.example_2_1_1
#print axioms Topkis.ComparativeStatics.netUtility
#print axioms Topkis.ComparativeStatics.example_2_1_2
#print axioms Topkis.ComparativeStatics.availableChoices
#print axioms Topkis.ComparativeStatics.availableChoices_eq_sectionAt
#print axioms Topkis.ComparativeStatics.availableChoices_nonempty
#print axioms Topkis.ComparativeStatics.example_2_1_3
#print axioms Topkis.ComparativeStatics.problems_inducedLE
#print axioms Topkis.ComparativeStatics.problems_le
#print axioms Topkis.ComparativeStatics.problems_selection_monotone
#print axioms Topkis.ComparativeStatics.problems_selection_antitone
#print axioms Topkis.ComparativeStatics.lemma_2_8_1
#print axioms Topkis.ComparativeStatics.lemma_2_8_1_decreasing
#print axioms Topkis.ComparativeStatics.claim_2_8_lemma_pairwise
#print axioms Topkis.ComparativeStatics.claim_2_8_inequality
#print axioms Topkis.ComparativeStatics.theorem_2_8_1
#print axioms Topkis.ComparativeStatics.theorem_2_8_1_univ
#print axioms Topkis.ComparativeStatics.theorem_2_8_1_decreasing
#print axioms Topkis.ComparativeStatics.theorem_2_8_1_min
#print axioms Topkis.ComparativeStatics.theorem_2_8_1_min_decreasing
#print axioms Topkis.ComparativeStatics.claim_2_8_decision_to_parameter
#print axioms Topkis.ComparativeStatics.claim_2_8_inequality_of_supermodular
#print axioms Topkis.ComparativeStatics.theorem_2_8_2
#print axioms Topkis.ComparativeStatics.theorem_2_8_2_min
#print axioms Topkis.ComparativeStatics.claim_2_8_lemma_iff_theorem_2_8_2
#print axioms Topkis.ComparativeStatics.claim_2_8_superfluous_conditions
#print axioms Topkis.ComparativeStatics.claim_2_8_lemma_without_theorem_2_8_2
#print axioms Topkis.ComparativeStatics.claim_2_8_lemma_without_theorem_2_8_1
#print axioms Topkis.ComparativeStatics.theorem_2_8_4
#print axioms Topkis.ComparativeStatics.theorem_2_8_4_selection
#print axioms Topkis.ComparativeStatics.theorem_2_8_4_decreasing
#print axioms Topkis.ComparativeStatics.theorem_2_8_4_selection_decreasing
#print axioms Topkis.ComparativeStatics.theorem_2_8_4_min
#print axioms Topkis.ComparativeStatics.theorem_2_8_4_selection_min
#print axioms Topkis.ComparativeStatics.claim_2_8_all_le_order
#print axioms Topkis.ComparativeStatics.theorem_2_8_6
#print axioms Topkis.ComparativeStatics.theorem_2_8_7
#print axioms Topkis.ComparativeStatics.theorem_2_8_7_selection
#print axioms Topkis.ComparativeStatics.theorem_2_8_6_min
#print axioms Topkis.ComparativeStatics.theorem_2_8_7_min
#print axioms Topkis.ComparativeStatics.claim_2_8_transformation
#print axioms Topkis.ComparativeStatics.claim_2_8_conditions_not_necessary
#print axioms Topkis.ComparativeStatics.IncreasingExtremes
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.mk
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.nonempty
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.isSublattice
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.exists_isGreatest
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.exists_isLeast
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.monotone_greatest
#print axioms Topkis.ComparativeStatics.IncreasingExtremes.monotone_least
#print axioms Topkis.ComparativeStatics.DecreasingExtremes
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.mk
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.nonempty
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.isSublattice
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.exists_isGreatest
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.exists_isLeast
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.antitone_greatest
#print axioms Topkis.ComparativeStatics.DecreasingExtremes.antitone_least
#print axioms Topkis.ComparativeStatics.extremes_greatest_le
#print axioms Topkis.ComparativeStatics.extremes_least_le
#print axioms Topkis.ComparativeStatics.extremes_of_subcomplete
#print axioms Topkis.ComparativeStatics.extremes_of_subcomplete_decreasing
#print axioms Topkis.ComparativeStatics.extremes_argmax_nonempty_finite
#print axioms Topkis.ComparativeStatics.extremes_argmax_compact
#print axioms Topkis.ComparativeStatics.extremes_of_finite
#print axioms Topkis.ComparativeStatics.extremes_of_finite_decreasing
#print axioms Topkis.ComparativeStatics.extremes_of_compact
#print axioms Topkis.ComparativeStatics.extremes_of_compact_decreasing
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_finite
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_compact
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_finite_sublattice
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_compact_sublattice
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_finite_decreasing
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_compact_decreasing
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_finite_min
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_a_compact_min
#print axioms Topkis.ComparativeStatics.extremes_increasing_instance
#print axioms Topkis.ComparativeStatics.extremes_decreasing_instance
#print axioms Topkis.ComparativeStatics.extremes_selection_sup
#print axioms Topkis.ComparativeStatics.extremes_selection_inf
#print axioms Topkis.ComparativeStatics.extremes_image_finite
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_b
#print axioms Topkis.ComparativeStatics.theorem_2_8_3_b_sublattice
#print axioms Topkis.ComparativeStatics.claim_2_8_ordinal_selections_finite
#print axioms Topkis.ComparativeStatics.claim_2_8_ordinal_selections_compact
#print axioms Topkis.ComparativeStatics.claim_2_8_ordinal_selections_b
#print axioms Topkis.ComparativeStatics.lechatelier_greatest_section
#print axioms Topkis.ComparativeStatics.lechatelier_least_section
#print axioms Topkis.ComparativeStatics.lechatelier_inducedLE
#print axioms Topkis.ComparativeStatics.example_2_8_1_ordinal
#print axioms Topkis.ComparativeStatics.lechatelier_ordinal_of_supermodular
#print axioms Topkis.ComparativeStatics.example_2_8_1_exists
#print axioms Topkis.ComparativeStatics.example_2_8_1
#print axioms Topkis.ComparativeStatics.strict_derivative_le
#print axioms Topkis.ComparativeStatics.strict_derivative_nonpos
#print axioms Topkis.ComparativeStatics.claim_2_8_strictIncreasingDiff_of_derivative
#print axioms Topkis.ComparativeStatics.theorem_2_8_5_within
#print axioms Topkis.ComparativeStatics.theorem_2_8_5
#print axioms Topkis.ComparativeStatics.theorem_2_8_5_selection
#print axioms Topkis.ComparativeStatics.conditions_monotoneOn_box
#print axioms Topkis.ComparativeStatics.conditions_increasingDiff_box_iff
#print axioms Topkis.ComparativeStatics.claim_2_8_product_conditions_iff
#print axioms Topkis.ComparativeStatics.conditions_interior_nonempty
#print axioms Topkis.ComparativeStatics.conditions_increasingDiff_of_deriv2
#print axioms Topkis.ComparativeStatics.conditions_supermodular_of_deriv2
#print axioms Topkis.ComparativeStatics.claim_2_8_derivatives_theorem_2_8_1
#print axioms Topkis.ComparativeStatics.claim_2_8_derivatives_theorem_2_8_2
#print axioms Topkis.ComparativeStatics.consumption_isSublattice_pairs
#print axioms Topkis.ComparativeStatics.consumption_supermodular_pairs
#print axioms Topkis.ComparativeStatics.consumption_continuous_joinCoords
#print axioms Topkis.ComparativeStatics.consumption_isCompact_partialChoices
#print axioms Topkis.ComparativeStatics.corollary_2_8_1
#print axioms Topkis.ComparativeStatics.corollary_2_8_1_selections
#print axioms Topkis.ComparativeStatics.example_2_8_2
#print axioms Topkis.ComparativeStatics.consumption_netUtility_supermodular
#print axioms Topkis.ComparativeStatics.consumption_netUtility_decreasingDiff
#print axioms Topkis.ComparativeStatics.corollary_2_8_2
#print axioms Topkis.ComparativeStatics.corollary_2_8_2_selections
#print axioms Topkis.ComparativeStatics.example_2_8_3
#print axioms Topkis.ComparativeStatics.consumption_isCompact_availableChoices
#print axioms Topkis.ComparativeStatics.corollary_2_8_3
#print axioms Topkis.ComparativeStatics.corollary_2_8_3_selections
#print axioms Topkis.ComparativeStatics.example_2_8_4
#print axioms Topkis.ComparativeStatics.HasIncreasingSelectionOn
#print axioms Topkis.ComparativeStatics.necessary_selection_pair_iff
#print axioms Topkis.ComparativeStatics.claim_2_8_selection_of_solutions
#print axioms Topkis.ComparativeStatics.necessary_pair_isSublattice
#print axioms Topkis.ComparativeStatics.necessary_pairs_inducedLE
#print axioms Topkis.ComparativeStatics.necessary_argmax_pair
#print axioms Topkis.ComparativeStatics.theorem_2_8_8
#print axioms Topkis.ComparativeStatics.theorem_2_8_8_iff
#print axioms Topkis.ComparativeStatics.theorem_2_8_8_solutions
#print axioms Topkis.ComparativeStatics.theorem_2_8_10
#print axioms Topkis.ComparativeStatics.theorem_2_8_11
#print axioms Topkis.ComparativeStatics.theorem_2_8_13
#print axioms Topkis.ComparativeStatics.theorem_2_8_13_univ
#print axioms Topkis.ComparativeStatics.theorem_2_8_13_iff
#print axioms Topkis.ComparativeStatics.theorem_2_8_14
#print axioms Topkis.ComparativeStatics.claim_2_8_ordinal_characterization
#print axioms Topkis.ComparativeStatics.theorem_2_8_10_solutions
#print axioms Topkis.ComparativeStatics.theorem_2_8_11_solutions
#print axioms Topkis.ComparativeStatics.theorem_2_8_10_iff
#print axioms Topkis.ComparativeStatics.claim_2_8_converse_theorem_2_8_1
#print axioms Topkis.ComparativeStatics.separable_two_points
#print axioms Topkis.ComparativeStatics.separable_exists_pair_prod
#print axioms Topkis.ComparativeStatics.separable_necessity
#print axioms Topkis.ComparativeStatics.claim_2_8_12_selections
#print axioms Topkis.ComparativeStatics.theorem_2_8_12
#print axioms Topkis.ComparativeStatics.theorem_2_8_12_iff
#print axioms Topkis.ComparativeStatics.separable_ratio
#print axioms Topkis.ComparativeStatics.theorem_2_8_12_printed_false
#print axioms Topkis.ComparativeStatics.hiddenPointFunction
#print axioms Topkis.ComparativeStatics.example_2_8_5_argmax
#print axioms Topkis.ComparativeStatics.example_2_8_5
#print axioms Topkis.ComparativeStatics.example_2_8_6
#print axioms Topkis.ComparativeStatics.example_2_8_6_instance
#print axioms Topkis.ComparativeStatics.anyActivityFunction
#print axioms Topkis.ComparativeStatics.anyActivityFunction_mono
#print axioms Topkis.ComparativeStatics.example_2_8_7_not_quasisupermodular
#print axioms Topkis.ComparativeStatics.example_2_8_7
#print axioms Topkis.ComparativeStatics.example_2_8_7_sets
#print axioms Topkis.ComparativeStatics.anyActivityFunctionTwo
#print axioms Topkis.ComparativeStatics.example_2_8_8
#print axioms Topkis.ComparativeStatics.example_2_8_8_sets
#print axioms Topkis.ComparativeStatics.theorem_2_8_9_closed
#print axioms Topkis.ComparativeStatics.theorem_2_8_9
#print axioms Topkis.ComparativeStatics.representation_argmax_subset
#print axioms Topkis.ComparativeStatics.representation_argmax_compact
#print axioms Topkis.ComparativeStatics.corollary_2_8_4
#print axioms Topkis.ComparativeStatics.corollary_2_8_5
#print axioms Topkis.ComparativeStatics.fixedChoices
#print axioms Topkis.ComparativeStatics.SolutionsIncreaseInFeasibleSet
#print axioms Topkis.ComparativeStatics.SolutionsIncreaseInFixedLevels
#print axioms Topkis.ComparativeStatics.PropertyA
#print axioms Topkis.ComparativeStatics.PropertyB
#print axioms Topkis.ComparativeStatics.PropertyC
#print axioms Topkis.ComparativeStatics.PropertyD
#print axioms Topkis.ComparativeStatics.PropertyE
#print axioms Topkis.ComparativeStatics.PropertyF
#print axioms Topkis.ComparativeStatics.PropertyG
#print axioms Topkis.ComparativeStatics.PropertyH
#print axioms Topkis.ComparativeStatics.PropertyI
#print axioms Topkis.ComparativeStatics.PropertyJ
#print axioms Topkis.ComparativeStatics.equivalences_mem_single
#print axioms Topkis.ComparativeStatics.equivalences_fixedChoices_increasing
#print axioms Topkis.ComparativeStatics.claim_2_9_G_imp_H
#print axioms Topkis.ComparativeStatics.claim_2_9_H_sets_imp_G
#print axioms Topkis.ComparativeStatics.claim_2_9_G_iff_H
#print axioms Topkis.ComparativeStatics.claim_2_9_B_imp_A
#print axioms Topkis.ComparativeStatics.claim_2_9_A_iff_B
#print axioms Topkis.ComparativeStatics.claim_2_9_B_iff_C
#print axioms Topkis.ComparativeStatics.claim_2_9_B_iff_D
#print axioms Topkis.ComparativeStatics.claim_2_9_B_iff_E
#print axioms Topkis.ComparativeStatics.claim_2_9_B_iff_F
#print axioms Topkis.ComparativeStatics.claim_2_9_tfae_sublattice
#print axioms Topkis.ComparativeStatics.claim_2_9_tfae
#print axioms Topkis.ComparativeStatics.claim_2_9_instance
#print axioms Topkis.ComparativeStatics.claim_2_9_E_fixed_levels
#print axioms Topkis.ComparativeStatics.claim_2_9_F_whole_set
#print axioms Topkis.ComparativeStatics.claim_2_9_B_imp_G
#print axioms Topkis.ComparativeStatics.claim_2_9_G_imp_J
#print axioms Topkis.ComparativeStatics.claim_2_9_perturbed
#print axioms Topkis.ComparativeStatics.claim_2_9_I_iff
#print axioms Topkis.ComparativeStatics.claim_2_9_H_imp_I
#print axioms Topkis.ComparativeStatics.claim_2_9_implications
#print axioms Topkis.ComparativeStatics.tiedProducts
#print axioms Topkis.ComparativeStatics.tiedProducts_isSublattice
#print axioms Topkis.ComparativeStatics.claim_2_9_A_not_imp_B
#print axioms Topkis.ComparativeStatics.threeByThree
#print axioms Topkis.ComparativeStatics.cornerUtility
#print axioms Topkis.ComparativeStatics.cornerUtility_argmax
#print axioms Topkis.ComparativeStatics.claim_2_9_whole_set_not_enough
#print axioms Topkis.ComparativeStatics.threeByTwo
#print axioms Topkis.ComparativeStatics.reversalUtility
#print axioms Topkis.ComparativeStatics.reversalUtility_argmax
#print axioms Topkis.ComparativeStatics.claim_2_9_IJ_not_imp_G
#print axioms Topkis.ComparativeStatics.gridEmbedding
#print axioms Topkis.ComparativeStatics.gridEmbedding_injective
#print axioms Topkis.ComparativeStatics.gridEmbedding_sup_inf
#print axioms Topkis.ComparativeStatics.claim_2_9_G_strictly_weaker
