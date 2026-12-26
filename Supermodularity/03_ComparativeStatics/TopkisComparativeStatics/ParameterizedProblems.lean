/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.InducedOrder
import TopkisSupermodularFunctions.ComplementaryProducts
import TopkisSupermodularFunctions.Maximizers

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
