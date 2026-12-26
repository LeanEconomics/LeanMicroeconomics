/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import TopkisSupermodularFunctions.Algebra

/-!
# Supermodularity and increasing differences

Topkis, *Supermodularity and Complementarity*, Section 2.6.1, pp. 42-49: Theorem 2.6.1
(supermodularity implies increasing differences), Theorem 2.6.2 (increasing differences and
supermodularity in each component imply supermodularity on a finite product of lattices),
Corollary 2.6.1 (finite products of chains), Example 2.6.1 (infinitely many chains), Theorem 2.6.4
(valuations are the separable functions), and the surrounding claims.

* The domain of Theorem 2.6.2, Corollary 2.6.1 and Theorem 2.6.4 is a box
  `Set.univ.pi S`, a product of sublattices `S i` of the factors. The book's full product is
  `S i = Set.univ`; boxes also cover the nonnegative orthant.
* Theorem 2.6.1 holds on every subset `S` of the product; `S` need not be a sublattice.
* Each result has a version for functions `f x t` on `α × τ` (suffix `_prod`).
* Theorem 2.6.4 needs at least one factor: for the empty product a sum of no functions is `0`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Theorem 2.6.1 -/

/-- Join of two points that agree off `i` and `j`. -/
theorem update_update_sup {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (z : ∀ i, X i) {i j : ι} (a a' : X i) (b b' : X j) :
    Function.update (Function.update z i a) j b ⊔ Function.update (Function.update z i a') j b' =
      Function.update (Function.update z i (a ⊔ a')) j (b ⊔ b') := by
  rw [Function.update_sup, Function.update_sup]
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- Meet of two points that agree off `i` and `j`. -/
theorem update_update_inf {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (z : ∀ i, X i) {i j : ι} (a a' : X i) (b b' : X j) :
    Function.update (Function.update z i a) j b ⊓ Function.update (Function.update z i a') j b' =
      Function.update (Function.update z i (a ⊓ a')) j (b ⊓ b') := by
  rw [Function.update_inf, Function.update_inf]
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- **Theorem 2.6.1** for functions `f x t` (Topkis, p. 44): supermodularity implies increasing
differences. -/
theorem theorem_2_6_1_prod {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : SupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    IncreasingDiffOn f S := by
  intro x y s t hxy hst _ hb hc _
  have := h hb hc
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, sup_eq_right.2 hst,
    inf_eq_right.2 hxy, inf_eq_left.2 hst] at this
  linarith

/-- **Theorem 2.6.1** for functions `f x t`, strict version (Topkis, p. 44). -/
theorem theorem_2_6_1_prod_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : StrictSupermodularOn (fun p : α × τ => f p.1 p.2) S) :
    StrictIncreasingDiffOn f S := by
  intro x y s t hxy hst _ hb hc _
  have := h hb hc (fun h => hxy.not_ge h.1) fun h => hst.not_ge h.2
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy.le, sup_eq_right.2 hst.le,
    inf_eq_right.2 hxy.le, inf_eq_left.2 hst.le] at this
  linarith

/-- **Theorem 2.6.1** for functions `f x t` and submodularity (Topkis, p. 44). -/
theorem theorem_2_6_1_prod_submodular {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {S : Set (α × τ)} (h : SubmodularOn (fun p : α × τ => f p.1 p.2) S) :
    DecreasingDiffOn f S := theorem_2_6_1_prod (f := fun x t => -f x t) h

/-- **Theorem 2.6.1** (Topkis, p. 44): a supermodular function on a sublattice of a product of
lattices, with any index set, has increasing differences. The set `S` may be any subset. -/
theorem theorem_2_6_1 {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : SupermodularOn f S) :
    IncreasingDiffPiOn f S := by
  intro i j _ z x y s t hxy hst _ hb hc _
  have := h hb hc
  simp only [update_update_sup, update_update_inf, sup_eq_left.2 hxy, sup_eq_right.2 hst,
    inf_eq_right.2 hxy, inf_eq_left.2 hst] at this
  linarith

/-- **Theorem 2.6.1**, strict version (Topkis, p. 44): a strictly supermodular function has
strictly increasing differences. -/
theorem theorem_2_6_1_strict {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : StrictSupermodularOn f S) :
    StrictIncreasingDiffPiOn f S := by
  intro i j hij z x y s t hxy hst _ hb hc _
  have := h hb hc (fun h => hxy.not_ge (by simpa [hij] using h i))
    fun h => hst.not_ge (by simpa using h j)
  simp only [update_update_sup, update_update_inf, sup_eq_left.2 hxy.le, sup_eq_right.2 hst.le,
    inf_eq_right.2 hxy.le, inf_eq_left.2 hst.le] at this
  linarith

/-- **Theorem 2.6.1** for submodular functions (Topkis, p. 44). -/
theorem theorem_2_6_1_submodular {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : SubmodularOn f S) :
    DecreasingDiffPiOn f S := theorem_2_6_1 h

/-- **Theorem 2.6.1** for strictly submodular functions (Topkis, p. 44). -/
theorem theorem_2_6_1_strictSubmodular {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)}
    (h : StrictSubmodularOn f S) : StrictDecreasingDiffPiOn f S := theorem_2_6_1_strict h

/-! ### Increasing differences on boxes -/

/-- Changing one coordinate stays in a box. -/
theorem update_mem_box {ι : Type*} [DecidableEq ι] {X : ι → Type*} {S : ∀ i, Set (X i)}
    {u : ∀ i, X i} (hu : u ∈ Set.univ.pi S) {i : ι} {a : X i} (ha : a ∈ S i) :
    Function.update u i a ∈ Set.univ.pi S := by
  intro k _
  by_cases hk : k = i
  · subst hk; simpa using ha
  · simpa [hk] using hu k trivial

/-- Mixing two points of a box stays in the box. -/
theorem piecewise_mem_box {ι : Type*} [DecidableEq ι] {X : ι → Type*} {S : ∀ i, Set (X i)}
    {u v : ∀ i, X i} (hu : u ∈ Set.univ.pi S) (hv : v ∈ Set.univ.pi S) (s : Finset ι) :
    s.piecewise u v ∈ Set.univ.pi S := by
  intro k _
  by_cases hk : k ∈ s
  · simpa [hk] using hu k trivial
  · simpa [hk] using hv k trivial

/-- A product of sublattices is a sublattice. -/
theorem isSublattice_box {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) : IsSublattice (Set.univ.pi S) :=
  ⟨fun _ hx _ hy i _ => (hS i).supClosed (hx i trivial) (hy i trivial),
    fun _ hx _ hy i _ => (hS i).infClosed (hx i trivial) (hy i trivial)⟩

/-- Increasing differences on a box: the fixed coordinates may be taken in the box. -/
theorem increasingDiffPiOn_box_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    IncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ z ∈ Set.univ.pi S,
      ∀ a ∈ S i, ∀ a' ∈ S i, a ≤ a' → ∀ b ∈ S j, ∀ b' ∈ S j, b ≤ b' →
        f (Function.update (Function.update z i a) j b') -
            f (Function.update (Function.update z i a) j b) ≤
          f (Function.update (Function.update z i a') j b') -
            f (Function.update (Function.update z i a') j b) := by
  constructor
  · intro h i j hij z hz a ha a' ha' haa b hb b' hb' hbb
    exact h hij z haa hbb (update_mem_box (update_mem_box hz ha) hb)
      (update_mem_box (update_mem_box hz ha') hb) (update_mem_box (update_mem_box hz ha) hb')
      (update_mem_box (update_mem_box hz ha') hb')
  · intro h i j hij z a a' b b' haa hbb h1 h2 h3 _
    have key : ∀ c d, Function.update (Function.update
        (Function.update (Function.update z i a) j b) i c) j d =
          Function.update (Function.update z i c) j d := by
      intro c d
      rw [Function.update_comm hij.symm b c, Function.update_idem, Function.update_idem]
    have := h hij _ h1 a (by simpa [hij] using h1 i trivial) a'
      (by simpa [hij] using h2 i trivial) haa b (by simpa using h1 j trivial) b'
      (by simpa using h3 j trivial) hbb
    simpa only [key] using this

/-- Strictly increasing differences on a box: the fixed coordinates may be taken in the box. -/
theorem strictIncreasingDiffPiOn_box_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    StrictIncreasingDiffPiOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ z ∈ Set.univ.pi S,
      ∀ a ∈ S i, ∀ a' ∈ S i, a < a' → ∀ b ∈ S j, ∀ b' ∈ S j, b < b' →
        f (Function.update (Function.update z i a) j b') -
            f (Function.update (Function.update z i a) j b) <
          f (Function.update (Function.update z i a') j b') -
            f (Function.update (Function.update z i a') j b) := by
  constructor
  · intro h i j hij z hz a ha a' ha' haa b hb b' hb' hbb
    exact h hij z haa hbb (update_mem_box (update_mem_box hz ha) hb)
      (update_mem_box (update_mem_box hz ha') hb) (update_mem_box (update_mem_box hz ha) hb')
      (update_mem_box (update_mem_box hz ha') hb')
  · intro h i j hij z a a' b b' haa hbb h1 h2 h3 _
    have key : ∀ c d, Function.update (Function.update
        (Function.update (Function.update z i a) j b) i c) j d =
          Function.update (Function.update z i c) j d := by
      intro c d
      rw [Function.update_comm hij.symm b c, Function.update_idem, Function.update_idem]
    have := h hij _ h1 a (by simpa [hij] using h1 i trivial) a'
      (by simpa [hij] using h2 i trivial) haa b (by simpa using h1 j trivial) b'
      (by simpa using h3 j trivial) hbb
    simpa only [key] using this

/-- With finitely many coordinates, increasing differences for single coordinates add up: the gain
from raising coordinate `i` is increasing in all the other coordinates together. -/
theorem IncreasingDiffPiOn.step_le {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Preorder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (h : IncreasingDiffPiOn f (Set.univ.pi S)) {i : ι} {p q : X i} (hp : p ∈ S i) (hq : q ∈ S i)
    (hpq : p ≤ q) {u v : ∀ i, X i} (hu : u ∈ Set.univ.pi S) (hv : v ∈ Set.univ.pi S)
    (huv : ∀ k, k ≠ i → u k ≤ v k) :
    f (Function.update u i q) - f (Function.update u i p) ≤
      f (Function.update v i q) - f (Function.update v i p) := by
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, i ∉ s → f (Function.update u i q) - f (Function.update u i p) ≤
      f (Function.update (s.piecewise v u) i q) - f (Function.update (s.piecewise v u) i p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro hi
      have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self _ _)
      refine (ih fun h' => hi (Finset.mem_insert_of_mem h')).trans ?_
      have hw := piecewise_mem_box hv hu s
      have := increasingDiffPiOn_box_iff.1 h hij _ hw p hp q hq hpq (u j) (hu j trivial)
        (v j) (hv j trivial) (huv j hij.symm)
      have e1 : ∀ c, Function.update (Function.update (s.piecewise v u) i c) j (u j) =
          Function.update (s.piecewise v u) i c := by
        intro c
        rw [Function.update_comm hij, show Function.update (s.piecewise v u) j (u j) =
          s.piecewise v u from by
            conv_rhs => rw [← Function.update_eq_self j (s.piecewise v u)]
            rw [Finset.piecewise_eq_of_notMem _ _ _ hj]]
      have e2 : ∀ c, Function.update (Function.update (s.piecewise v u) i c) j (v j) =
          Function.update ((insert j s).piecewise v u) i c := by
        intro c
        rw [Function.update_comm hij, Finset.piecewise_insert]
      simp only [e1, e2] at this
      linarith
  have := key (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have e : ∀ c, Function.update ((Finset.univ.erase i).piecewise v u) i c =
      Function.update v i c := by
    intro c
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simpa only [e] using this

/-- The strict version of `IncreasingDiffPiOn.step_le`: one of the other coordinates increases
strictly. -/
theorem StrictIncreasingDiffPiOn.step_lt {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (h : StrictIncreasingDiffPiOn f (Set.univ.pi S)) {i : ι} {p q : X i} (hp : p ∈ S i)
    (hq : q ∈ S i) (hpq : p < q) {u v : ∀ i, X i} (hu : u ∈ Set.univ.pi S)
    (hv : v ∈ Set.univ.pi S) (huv : ∀ k, k ≠ i → u k ≤ v k) {j : ι} (hji : j ≠ i)
    (hj : u j < v j) :
    f (Function.update u i q) - f (Function.update u i p) <
      f (Function.update v i q) - f (Function.update v i p) := by
  have h1 := h.increasingDiffPiOn.step_le (u := u) (v := Function.update v j (u j)) hp hq hpq.le hu
    (update_mem_box hv (hu j trivial)) (fun k hk => by
      by_cases hkj : k = j
      · subst hkj; simp
      · simpa [hkj] using huv k hk)
  have h2 := strictIncreasingDiffPiOn_box_iff.1 h hji.symm v hv p hp q hq hpq (u j) (hu j trivial)
    (v j) (hv j trivial) hj
  have e1 : ∀ c, Function.update (Function.update v i c) j (v j) = Function.update v i c := by
    intro c
    rw [Function.update_comm hji.symm, Function.update_eq_self]
  simp only [e1, Function.update_comm hji.symm] at h2
  linarith

/-! ### Theorem 2.6.2 and Corollary 2.6.1 -/

/-- The telescoping step of Theorem 2.6.2, for the coordinates in a finite set `s`. -/
theorem supermodular_telescope {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : IncreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S, SupermodularOn (fun a => f (Function.update z i a)) (S i))
    {x y : ∀ i, X i} (hx : x ∈ Set.univ.pi S) (hy : y ∈ Set.univ.pi S) (s : Finset ι) :
    f (s.piecewise x (x ⊓ y)) - f (x ⊓ y) ≤ f (s.piecewise (x ⊔ y) y) - f y := by
  cases nonempty_fintype ι
  have hsup := (isSublattice_box hS).supClosed hx hy
  have hinf := (isSublattice_box hS).infClosed hx hy
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hu := piecewise_mem_box hx hinf s
    have hv := piecewise_mem_box hsup hy s
    have h1 := h.step_le (u := s.piecewise x (x ⊓ y)) (v := s.piecewise (x ⊔ y) y)
      (hinf i trivial) (hx i trivial) inf_le_left hu hv (fun k _ => by
        by_cases hk : k ∈ s <;> simp [hk])
    have h2 := hc i _ hv (hx i trivial) (hy i trivial)
    have e1 : Function.update (s.piecewise x (x ⊓ y)) i ((x ⊓ y) i) = s.piecewise x (x ⊓ y) := by
      conv_rhs => rw [← Function.update_eq_self i (s.piecewise x (x ⊓ y))]
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    have e2 : Function.update (s.piecewise (x ⊔ y) y) i (y i) = s.piecewise (x ⊔ y) y := by
      conv_rhs => rw [← Function.update_eq_self i (s.piecewise (x ⊔ y) y)]
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    rw [Finset.piecewise_insert, Finset.piecewise_insert]
    simp only [e1] at h1
    simp only [e2] at h2
    simp only [Pi.inf_apply] at h1
    simp only [Pi.sup_apply]
    linarith

/-- **Theorem 2.6.2** (Topkis, p. 45) on a product of sublattices: on a finite product of lattices,
increasing differences and supermodularity in each component imply supermodularity. -/
theorem theorem_2_6_2_box {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : IncreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S, SupermodularOn (fun a => f (Function.update z i a)) (S i)) :
    SupermodularOn f (Set.univ.pi S) := by
  cases nonempty_fintype ι
  intro x hx y hy
  have := supermodular_telescope hS h hc hx hy Finset.univ
  simp only [Finset.piecewise_univ] at this
  linarith

/-- **Theorem 2.6.2** (Topkis, p. 45), strict version, on a product of sublattices. -/
theorem theorem_2_6_2_box_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : StrictIncreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S,
      StrictSupermodularOn (fun a => f (Function.update z i a)) (S i)) :
    StrictSupermodularOn f (Set.univ.pi S) := by
  cases nonempty_fintype ι
  intro x hx y hy hxy hyx
  have hsup := (isSublattice_box hS).supClosed hx hy
  have hinf := (isSublattice_box hS).infClosed hx hy
  -- it is enough to find a coordinate whose step, taken last, is strict
  have main : ∀ i, f (Function.update x i (x i)) - f (Function.update x i (x i ⊓ y i)) <
      f (Function.update (x ⊔ y) i (x i ⊔ y i)) - f (Function.update (x ⊔ y) i (y i)) →
      f x + f y < f (x ⊔ y) + f (x ⊓ y) := by
    intro i hi
    have ht := supermodular_telescope hS h.increasingDiffPiOn
      (fun i z hz => (hc i z hz).supermodularOn) hx hy (Finset.univ.erase i)
    have e1 : (Finset.univ.erase i).piecewise x (x ⊓ y) =
        Function.update x i (x i ⊓ y i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have e2 : (Finset.univ.erase i).piecewise (x ⊔ y) y =
        Function.update (x ⊔ y) i (y i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have e3 : Function.update (x ⊔ y) i (x i ⊔ y i) = x ⊔ y :=
      Function.update_eq_self i (x ⊔ y)
    rw [e1, e2] at ht
    rw [e3, Function.update_eq_self] at hi
    linarith
  have weak : ∀ i, f (Function.update x i (x i)) - f (Function.update x i (x i ⊓ y i)) ≤
      f (Function.update (x ⊔ y) i (x i)) - f (Function.update (x ⊔ y) i (x i ⊓ y i)) := fun i =>
    h.increasingDiffPiOn.step_le (hinf i trivial) (hx i trivial) inf_le_left hx hsup
      fun k _ => le_sup_left
  by_cases hcomp : ∃ i, ¬ x i ≤ y i ∧ ¬ y i ≤ x i
  · obtain ⟨i, h1, h2⟩ := hcomp
    have := hc i _ hsup (hx i trivial) (hy i trivial) h1 h2
    exact main i (by have := weak i; simp only at *; linarith)
  · push Not at hcomp
    obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ y i := by simpa [Pi.le_def] using hxy
    obtain ⟨j, hj⟩ : ∃ j, ¬ y j ≤ x j := by simpa [Pi.le_def] using hyx
    have hyi : y i ≤ x i := hcomp i hi
    have hji : j ≠ i := fun e => hj (e ▸ hyi)
    refine main i ?_
    have h1 : x i ⊓ y i = y i := inf_eq_right.2 hyi
    have h2 : x i ⊔ y i = x i := sup_eq_left.2 hyi
    rw [h1, h2]
    exact h.step_lt (hy i trivial) (hx i trivial) (lt_of_le_not_ge hyi hi) hx hsup
      (fun k _ => le_sup_left) hji (lt_of_le_not_ge le_sup_left fun hle =>
        hj (le_sup_right.trans hle))

/-- The full product as a box. -/
theorem box_univ {ι : Type*} {X : ι → Type*} :
    Set.univ.pi (fun i => (Set.univ : Set (X i))) = Set.univ := Set.pi_univ _

/-- **Theorem 2.6.2** (Topkis, p. 45): on a finite product of lattices, a function with increasing
differences that is supermodular in each component is supermodular. -/
theorem theorem_2_6_2 {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} (h : IncreasingDiffPiOn f Set.univ)
    (hc : ∀ i, ∀ z, SupermodularOn (fun a => f (Function.update z i a)) Set.univ) :
    SupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact theorem_2_6_2_box (fun _ => isSublattice_univ) h fun i z _ => hc i z

/-- **Theorem 2.6.2** (Topkis, p. 45), strict version. -/
theorem theorem_2_6_2_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} (h : StrictIncreasingDiffPiOn f Set.univ)
    (hc : ∀ i, ∀ z, StrictSupermodularOn (fun a => f (Function.update z i a)) Set.univ) :
    StrictSupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact theorem_2_6_2_box_strict (fun _ => isSublattice_univ) h fun i z _ => hc i z

/-- **Theorem 2.6.2** for submodular functions, on a product of sublattices. -/
theorem theorem_2_6_2_submodular {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : DecreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S, SubmodularOn (fun a => f (Function.update z i a)) (S i)) :
    SubmodularOn f (Set.univ.pi S) := theorem_2_6_2_box hS h hc

/-- **Theorem 2.6.2** for strictly submodular functions, on a product of sublattices. -/
theorem theorem_2_6_2_strictSubmodular {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h : StrictDecreasingDiffPiOn f (Set.univ.pi S))
    (hc : ∀ i, ∀ z ∈ Set.univ.pi S,
      StrictSubmodularOn (fun a => f (Function.update z i a)) (S i)) :
    StrictSubmodularOn f (Set.univ.pi S) := theorem_2_6_2_box_strict hS h hc

/-- **Theorem 2.6.2** for functions `f x t` on a product of two sublattices (Topkis, p. 45). -/
theorem theorem_2_6_2_prod {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ} {A : Set α}
    {T : Set τ} (hA : IsSublattice A) (hT : IsSublattice T) (h : IncreasingDiffOn f (A ×ˢ T))
    (h1 : ∀ t ∈ T, SupermodularOn (fun x => f x t) A)
    (h2 : ∀ x ∈ A, SupermodularOn (fun t => f x t) T) :
    SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩
  simp only at hx hs hy ht
  have hj := hA.supClosed hx hy
  have hm := hA.infClosed hx hy
  have kj := hT.supClosed hs ht
  have km := hT.infClosed hs ht
  have a1 := h1 s hs hx hy
  have a2 := h (x := y) (y := x ⊔ y) (s := s) (t := s ⊔ t) le_sup_right le_sup_left
    ⟨hy, hs⟩ ⟨hj, hs⟩ ⟨hy, kj⟩ ⟨hj, kj⟩
  have a3 := h2 y hy hs ht
  have a4 := h (x := x ⊓ y) (y := y) (s := s ⊓ t) (t := s) inf_le_right inf_le_left
    ⟨hm, km⟩ ⟨hy, km⟩ ⟨hm, hs⟩ ⟨hy, hs⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  linarith

/-- **Theorem 2.6.2** for functions `f x t`, strict version (Topkis, p. 45). -/
theorem theorem_2_6_2_prod_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} (hA : IsSublattice A) (hT : IsSublattice T)
    (h : StrictIncreasingDiffOn f (A ×ˢ T)) (h1 : ∀ t ∈ T, StrictSupermodularOn (fun x => f x t) A)
    (h2 : ∀ x ∈ A, StrictSupermodularOn (fun t => f x t) T) :
    StrictSupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ hn1 hn2
  simp only at hx hs hy ht
  have hj := hA.supClosed hx hy
  have hm := hA.infClosed hx hy
  have kj := hT.supClosed hs ht
  have km := hT.infClosed hs ht
  have h' := h.increasingDiffOn
  have a1 := (h1 s hs).supermodularOn hx hy
  have a2 := h' (x := y) (y := x ⊔ y) (s := s) (t := s ⊔ t) le_sup_right le_sup_left
    ⟨hy, hs⟩ ⟨hj, hs⟩ ⟨hy, kj⟩ ⟨hj, kj⟩
  have a3 := (h2 y hy).supermodularOn hs ht
  have a4 := h' (x := x ⊓ y) (y := y) (s := s ⊓ t) (t := s) inf_le_right inf_le_left
    ⟨hm, km⟩ ⟨hy, km⟩ ⟨hm, hs⟩ ⟨hy, hs⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  simp only [Prod.mk_le_mk, not_and_or] at hn1 hn2
  by_cases c1 : ¬ x ≤ y ∧ ¬ y ≤ x
  · have := h1 s hs hx hy c1.1 c1.2
    linarith
  by_cases c2 : ¬ s ≤ t ∧ ¬ t ≤ s
  · have := h2 y hy hs ht c2.1 c2.2
    linarith
  simp only [not_and_or, not_not] at c1 c2
  rcases c1 with hxy | hyx
  · have hst : ¬ s ≤ t := by tauto
    have hts : t ≤ s := c2.resolve_left hst
    have hyx : ¬ y ≤ x := by tauto
    have := h (lt_of_le_not_ge hxy hyx) (lt_of_le_not_ge hts hst) ⟨hx, ht⟩ ⟨hy, ht⟩ ⟨hx, hs⟩
      ⟨hy, hs⟩
    rw [sup_eq_right.2 hxy, inf_eq_left.2 hxy, sup_eq_left.2 hts, inf_eq_right.2 hts]
    linarith
  · by_cases hxy : x ≤ y
    · obtain rfl := le_antisymm hxy hyx
      exfalso
      rcases c2 with c | c
      · exact hn1.elim (fun h => h le_rfl) fun h => h c
      · exact hn2.elim (fun h => h le_rfl) fun h => h c
    · have hts : ¬ t ≤ s := by tauto
      have hst : s ≤ t := c2.resolve_right hts
      have := h (lt_of_le_not_ge hyx hxy) (lt_of_le_not_ge hst hts) ⟨hy, hs⟩ ⟨hx, hs⟩ ⟨hy, ht⟩
        ⟨hx, ht⟩
      rw [sup_eq_left.2 hyx, inf_eq_right.2 hyx, sup_eq_right.2 hst, inf_eq_left.2 hst]
      linarith

/-- **Corollary 2.6.1** (Topkis, p. 45) together with Theorem 2.6.1: on a box in a finite product
of chains, supermodularity and increasing differences are the same. -/
theorem corollary_2_6_1_box {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SupermodularOn f (Set.univ.pi S) ↔ IncreasingDiffPiOn f (Set.univ.pi S) :=
  ⟨theorem_2_6_1, fun h => theorem_2_6_2_box
    (fun _ => ⟨fun _ hx _ hy => LinearOrder.supClosed _ hx hy,
      fun _ hx _ hy => LinearOrder.infClosed _ hx hy⟩) h fun _ _ _ => (example_2_6_2_a _ _).1⟩

/-- **Corollary 2.6.1** (Topkis, p. 45), strict version, with its converse, on a box. -/
theorem corollary_2_6_1_box_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    StrictSupermodularOn f (Set.univ.pi S) ↔ StrictIncreasingDiffPiOn f (Set.univ.pi S) :=
  ⟨theorem_2_6_1_strict, fun h => theorem_2_6_2_box_strict
    (fun _ => ⟨fun _ hx _ hy => LinearOrder.supClosed _ hx hy,
      fun _ hx _ hy => LinearOrder.infClosed _ hx hy⟩) h
      fun _ _ _ => strictSupermodularOn_of_linearOrder _ _⟩

/-- **Corollary 2.6.1** for submodular functions, on a box. -/
theorem corollary_2_6_1_box_submodular {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SubmodularOn f (Set.univ.pi S) ↔ DecreasingDiffPiOn f (Set.univ.pi S) := corollary_2_6_1_box

/-- **Corollary 2.6.1** for strictly submodular functions, on a box. -/
theorem corollary_2_6_1_box_strictSubmodular {ι : Type*} [Finite ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    StrictSubmodularOn f (Set.univ.pi S) ↔ StrictDecreasingDiffPiOn f (Set.univ.pi S) :=
  corollary_2_6_1_box_strict

/-- **Corollary 2.6.1** (Topkis, p. 45): on a finite product of chains, increasing differences
imply supermodularity. -/
theorem corollary_2_6_1 {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} (h : IncreasingDiffPiOn f Set.univ) :
    SupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact corollary_2_6_1_box.2 h

/-- **Corollary 2.6.1** (Topkis, p. 45), strict version. -/
theorem corollary_2_6_1_strict {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} (h : StrictIncreasingDiffPiOn f Set.univ) :
    StrictSupermodularOn f Set.univ := by
  rw [← box_univ] at h ⊢
  exact corollary_2_6_1_box_strict.2 h

/-- The characterisation of p. 43: on a finite product of chains a function has increasing
differences exactly when it is supermodular. -/
theorem claim_2_6_supermodular_iff_increasingDiff {ι : Type*} [Finite ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} :
    SupermodularOn f Set.univ ↔ IncreasingDiffPiOn f Set.univ := ⟨theorem_2_6_1, corollary_2_6_1⟩

/-- **Corollary 2.6.1** for functions `f x t` of two variables in chains, on a rectangle. -/
theorem corollary_2_6_1_prod {α τ : Type*} [LinearOrder α] [LinearOrder τ] {f : α → τ → ℝ}
    {A : Set α} {T : Set τ} : SupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔
      IncreasingDiffOn f (A ×ˢ T) :=
  ⟨theorem_2_6_1_prod, fun h => theorem_2_6_2_prod
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩ h
    (fun _ _ => (example_2_6_2_a _ _).1) fun _ _ => (example_2_6_2_a _ _).1⟩

/-- **Corollary 2.6.1** for functions `f x t` of two variables in chains, strict version. -/
theorem corollary_2_6_1_prod_strict {α τ : Type*} [LinearOrder α] [LinearOrder τ]
    {f : α → τ → ℝ} {A : Set α} {T : Set τ} :
    StrictSupermodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔
      StrictIncreasingDiffOn f (A ×ˢ T) :=
  ⟨theorem_2_6_1_prod_strict, fun h => theorem_2_6_2_prod_strict
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩ h
    (fun _ _ => strictSupermodularOn_of_linearOrder _ _)
    fun _ _ => strictSupermodularOn_of_linearOrder _ _⟩

/-- **Corollary 2.6.1** for submodular functions `f x t` of two variables in chains. -/
theorem corollary_2_6_1_prod_submodular {α τ : Type*} [LinearOrder α] [LinearOrder τ]
    {f : α → τ → ℝ} {A : Set α} {T : Set τ} :
    SubmodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔ DecreasingDiffOn f (A ×ˢ T) :=
  corollary_2_6_1_prod (f := fun x t => -f x t)

/-- **Corollary 2.6.1** for strictly submodular functions `f x t` of two variables in chains. -/
theorem corollary_2_6_1_prod_strictSubmodular {α τ : Type*} [LinearOrder α] [LinearOrder τ]
    {f : α → τ → ℝ} {A : Set α} {T : Set τ} :
    StrictSubmodularOn (fun p : α × τ => f p.1 p.2) (A ×ˢ T) ↔
      StrictDecreasingDiffOn f (A ×ˢ T) :=
  corollary_2_6_1_prod_strict (f := fun x t => -f x t)

/-- Two is enough (Topkis, p. 44): on a finite product of chains, supermodularity is the same as
supermodularity in each pair of coordinates, the others being fixed. -/
theorem claim_2_6_pairwise {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SupermodularOn f (Set.univ.pi S) ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ z ∈ Set.univ.pi S,
      SupermodularOn (fun p : X i × X j => f (Function.update (Function.update z i p.1) j p.2))
        (S i ×ˢ S j) := by
  rw [corollary_2_6_1_box, increasingDiffPiOn_box_iff]
  refine forall₂_congr fun i j => forall₃_congr fun _ z _ => ?_
  rw [corollary_2_6_1_prod (f := fun a b => f (Function.update (Function.update z i a) j b))]
  exact ⟨fun h a a' b b' h1 h2 m1 m2 m3 _ => h a m1.1 a' m2.1 h1 b m1.2 b' m3.2 h2,
    fun h a ha a' ha' h1 b hb b' hb' h2 => h h1 h2 ⟨ha, hb⟩ ⟨ha', hb⟩ ⟨ha, hb'⟩ ⟨ha', hb'⟩⟩

/-- The reformulation of Corollary 2.6.1 on p. 47: on a finite product of chains it is enough to
check the pairs `x`, `y` that each differ from `x ⊓ y` in exactly one component. -/
theorem claim_2_6_four_element {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (h : ∀ x ∈ Set.univ.pi S, ∀ y ∈ Set.univ.pi S, (∃! i, x i ≠ (x ⊓ y) i) →
      (∃! j, y j ≠ (x ⊓ y) j) → SupermodularOn f {x, y, x ⊔ y, x ⊓ y}) :
    SupermodularOn f (Set.univ.pi S) := by
  classical
  rw [corollary_2_6_1_box, increasingDiffPiOn_box_iff]
  intro i j hij z hz a ha a' ha' haa b hb b' hb' hbb
  rcases haa.eq_or_lt with rfl | haa
  · exact le_rfl
  rcases hbb.eq_or_lt with rfl | hbb
  · simp
  have e2 := update_update_inf z a' a b b'
  have e1 := update_update_sup z a' a b b'
  rw [inf_eq_right.2 haa.le, inf_eq_left.2 hbb.le] at e2
  rw [sup_eq_left.2 haa.le, sup_eq_right.2 hbb.le] at e1
  have := h _ (update_mem_box (update_mem_box hz ha') hb) _
    (update_mem_box (update_mem_box hz ha) hb') (by
      rw [e2]
      refine ⟨i, by simpa [hij] using haa.ne', fun k hk => ?_⟩
      by_contra hki
      apply hk
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, hki]) (by
      rw [e2]
      refine ⟨j, by simpa using hbb.ne', fun k hk => ?_⟩
      by_contra hkj
      apply hk
      simp [hkj])
  have := this (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [e1, e2] at this
  linarith

/-! ### Example 2.6.1 -/

/-- The function of **Example 2.6.1** (Topkis, p. 45) on the sequences of zeros and ones: `1` when
infinitely many terms are `1`, and `0` otherwise. -/
noncomputable def infinitelyManyOnes (x : ℕ → Fin 2) : ℝ :=
  open Classical in if {i | x i = 1}.Infinite then 1 else 0

/-- Changing one term does not change the value of the function of Example 2.6.1. -/
theorem infinitelyManyOnes_update (x : ℕ → Fin 2) (i : ℕ) (a : Fin 2) :
    infinitelyManyOnes (Function.update x i a) = infinitelyManyOnes x := by
  have key : ∀ (y : ℕ → Fin 2) (b : Fin 2), {k | y k = 1}.Infinite →
      {k | Function.update y i b k = 1}.Infinite := by
    intro y b h
    refine (h.sdiff (Set.finite_singleton i)).mono fun k hk => ?_
    have h1 : k ≠ i := hk.2
    have h2 : y k = 1 := hk.1
    change Function.update y i b k = 1
    rw [Function.update_of_ne h1, h2]
  have h2 : {k | Function.update x i a k = 1}.Infinite ↔ {k | x k = 1}.Infinite :=
    ⟨fun h => by simpa using key _ (x i) h, key x a⟩
  by_cases h : {k | x k = 1}.Infinite
  · exact (ite_eq_left (h2.2 h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right fun h' => h (h2.1 h')).trans (ite_eq_right h).symm

/-- **Example 2.6.1** (Topkis, pp. 45-46): on a product of countably many two-point chains a
function can have increasing and decreasing differences without being supermodular. -/
theorem example_2_6_1 : IncreasingDiffPiOn infinitelyManyOnes Set.univ ∧
    DecreasingDiffPiOn infinitelyManyOnes Set.univ ∧
    ¬ SupermodularOn infinitelyManyOnes Set.univ := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · intro i j _ z x y s t _ _ _ _ _ _
    simp [infinitelyManyOnes_update]
  · intro i j _ z x y s t _ _ _ _ _ _
    simp [infinitelyManyOnes_update]
  · have h1 := h (Set.mem_univ fun i : ℕ => if Even i then (0 : Fin 2) else 1)
      (Set.mem_univ fun i : ℕ => if Even i then (1 : Fin 2) else 0)
    have hinj : ∀ c : ℕ, Function.Injective fun k : ℕ => 2 * k + c := by
      intro c a b hab
      simp only at hab
      omega
    have a1 : infinitelyManyOnes (fun i : ℕ => if Even i then (0 : Fin 2) else 1) = 1 := by
      refine ite_eq_left ((Set.infinite_range_of_injective (hinj 1)).mono ?_)
      rintro _ ⟨k, rfl⟩
      change (if Even (2 * k + 1) then (0 : Fin 2) else 1) = 1
      simp
    have a2 : infinitelyManyOnes (fun i : ℕ => if Even i then (1 : Fin 2) else 0) = 1 := by
      refine ite_eq_left ((Set.infinite_range_of_injective (hinj 0)).mono ?_)
      rintro _ ⟨k, rfl⟩
      change (if Even (2 * k + 0) then (1 : Fin 2) else 0) = 1
      simp
    have a3 : infinitelyManyOnes ((fun i : ℕ => if Even i then (0 : Fin 2) else 1) ⊓
        fun i : ℕ => if Even i then (1 : Fin 2) else 0) = 0 := by
      refine ite_eq_right fun h => h ?_
      convert Set.finite_empty
      ext i
      by_cases hi : Even i <;> simp [hi]
    have a4 : infinitelyManyOnes ((fun i : ℕ => if Even i then (0 : Fin 2) else 1) ⊔
        fun i : ℕ => if Even i then (1 : Fin 2) else 0) ≤ 1 := by
      unfold infinitelyManyOnes
      split_ifs <;> norm_num
    linarith

/-! ### Theorem 2.6.4 -/

/-- `f` is **separable** on a set in a product: it is a sum of functions of the single coordinates
(Topkis, p. 48). -/
def SeparableOn {ι : Type*} [Fintype ι] {X : ι → Type*} (f : (∀ i, X i) → ℝ)
    (S : Set (∀ i, X i)) : Prop :=
  ∃ g : ∀ i, X i → ℝ, ∀ x ∈ S, f x = ∑ i, g i (x i)

/-- A separable function on a sublattice of a finite product of chains is a valuation (Topkis,
p. 49, first half of the proof of Theorem 2.6.4). -/
theorem SeparableOn.valuationOn {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (h : SeparableOn f S) (hS : IsSublattice S) :
    ValuationOn f S := by
  obtain ⟨g, hg⟩ := h
  rw [valuationOn_iff]
  intro x hx y hy
  rw [hg x hx, hg y hy, hg _ (hS.supClosed hx hy), hg _ (hS.infClosed hx hy),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (valuationOn_iff.1 (example_2_6_2_a (g i) Set.univ)
    (Set.mem_univ (x i)) (Set.mem_univ (y i)))

/-- On a product of sublattices, a function that has both increasing and decreasing differences is
separable. The factors may be any lattices. -/
theorem separableOn_of_increasingDiff_decreasingDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {X : ι → Type*} [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)}
    (hS : ∀ i, IsSublattice (S i)) (h1 : IncreasingDiffPiOn f (Set.univ.pi S))
    (h2 : DecreasingDiffPiOn f (Set.univ.pi S)) : SeparableOn f (Set.univ.pi S) := by
  classical
  rcases (Set.univ.pi S).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨fun _ _ => 0, fun x hx => by rw [he] at hx; exact hx.elim⟩
  -- the gain in coordinate `i` does not depend on the others
  have step1 : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p ≤ q → ∀ u ∈ Set.univ.pi S, ∀ v ∈ Set.univ.pi S,
      u ≤ v → f (Function.update u i q) - f (Function.update u i p) =
        f (Function.update v i q) - f (Function.update v i p) := by
    intro i p hp q hq hpq u hu v hv huv
    have a := h1.step_le hp hq hpq hu hv fun k _ => huv k
    have b := IncreasingDiffPiOn.step_le h2 hp hq hpq hu hv fun k _ => huv k
    linarith
  have step2 : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, p ≤ q → ∀ u ∈ Set.univ.pi S, ∀ v ∈ Set.univ.pi S,
      f (Function.update u i q) - f (Function.update u i p) =
        f (Function.update v i q) - f (Function.update v i p) := by
    intro i p hp q hq hpq u hu v hv
    have hm := (isSublattice_box hS).infClosed hu hv
    exact (step1 i p hp q hq hpq _ hm u hu inf_le_left).symm.trans
      (step1 i p hp q hq hpq _ hm v hv inf_le_right)
  have step3 : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, ∀ u ∈ Set.univ.pi S, ∀ v ∈ Set.univ.pi S,
      f (Function.update u i q) - f (Function.update u i p) =
        f (Function.update v i q) - f (Function.update v i p) := by
    intro i p hp q hq u hu v hv
    have hm := (hS i).infClosed hp hq
    have a := step2 i _ hm p hp inf_le_left u hu v hv
    have b := step2 i _ hm q hq inf_le_right u hu v hv
    linarith
  have tele : ∀ x ∈ Set.univ.pi S, ∀ s : Finset ι, f (s.piecewise x x₀) =
      f x₀ + ∑ i ∈ s, (f (Function.update x₀ i (x i)) - f x₀) := by
    intro x hx s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.piecewise_insert]
      have := step3 i (x₀ i) (hx₀ i trivial) (x i) (hx i trivial) _
        (piecewise_mem_box hx hx₀ s) x₀ hx₀
      have e : Function.update (s.piecewise x x₀) i (x₀ i) = s.piecewise x x₀ := by
        conv_rhs => rw [← Function.update_eq_self i (s.piecewise x x₀)]
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      rw [e, Function.update_eq_self] at this
      linarith
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i a => f (Function.update x₀ i a) - f x₀ + if i = i₀ then f x₀ else 0,
    fun x hx => ?_⟩
  have := tele x hx Finset.univ
  rw [Finset.piecewise_univ] at this
  rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀]
  simp [add_comm]

/-- **Theorem 2.6.4** (Topkis, p. 48) on a box: on a finite nonempty product of chains, a function
is separable if and only if it is a valuation. -/
theorem theorem_2_6_4_box {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} {S : ∀ i, Set (X i)} :
    SeparableOn f (Set.univ.pi S) ↔ ValuationOn f (Set.univ.pi S) := by
  classical
  have hS : ∀ i, IsSublattice (S i) := fun _ =>
    ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  exact ⟨fun h => h.valuationOn (isSublattice_box hS), fun h =>
    separableOn_of_increasingDiff_decreasingDiff hS (theorem_2_6_1 h.1)
      (theorem_2_6_1_submodular h.2)⟩

/-- **Theorem 2.6.4** (Topkis, p. 48): on a finite nonempty product of chains, a function is
separable if and only if it is a valuation. -/
theorem theorem_2_6_4 {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → ℝ} :
    SeparableOn f Set.univ ↔ ValuationOn f Set.univ := by
  rw [← box_univ]
  exact theorem_2_6_4_box

/-- A finite sum of functions of single coordinates is a valuation on every subset of a product of
chains. -/
theorem valuationOn_sum_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    (g : ∀ i, X i → ℝ) (S : Set (∀ i, X i)) : ValuationOn (fun x => ∑ i, g i (x i)) S := by
  have h : ValuationOn (fun x : ∀ i, X i => ∑ i, g i (x i)) Set.univ :=
    SeparableOn.valuationOn ⟨g, fun _ _ => rfl⟩ isSublattice_univ
  exact ⟨h.1.mono (Set.subset_univ _), h.2.mono (Set.subset_univ _)⟩

/-- A linear function `x ↦ p · x` is a valuation on every subset of `ℝⁿ`. -/
theorem valuationOn_linear {ι : Type*} [Fintype ι] (p : ι → ℝ) (S : Set (ι → ℝ)) :
    ValuationOn (fun x => ∑ i, p i * x i) S := valuationOn_sum_apply (fun i a => p i * a) S

/-! ### Complementarity as additional utility -/

/-- The economic reading of increasing differences (Topkis, pp. 42-43): `f` has increasing
differences on `ℝⁿ` exactly when the additional utility `f (x + ε uⁱ) - f x` of `ε > 0` more units
of any product `i` is increasing in the level of every other product `j`. -/
theorem claim_2_6_additional_utility {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} :
    IncreasingDiffPiOn f Set.univ ↔ ∀ i, ∀ ε > (0 : ℝ), ∀ j, j ≠ i → ∀ x : ι → ℝ,
      Monotone fun b => f (Function.update x j b + Pi.single i ε) - f (Function.update x j b) := by
  have e : ∀ {i j : ι}, j ≠ i → ∀ (x : ι → ℝ) (b ε : ℝ), Function.update x j b + Pi.single i ε =
      Function.update (Function.update x i (x i + ε)) j b := by
    intro i j hji x b ε
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [hji]
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj, hki]
  have e' : ∀ {i j : ι}, j ≠ i → ∀ (x : ι → ℝ) (b : ℝ), Function.update x j b =
      Function.update (Function.update x i (x i)) j b := fun _ x b => by
    rw [Function.update_eq_self]
  constructor
  · intro h i ε hε j hji x b b' hbb
    have := h hji.symm x (x := x i) (y := x i + ε) (by linarith) hbb trivial trivial trivial trivial
    simp only [e hji]
    rw [e' hji x b, e' hji x b']
    linarith
  · intro h i j hij z a a' b b' haa hbb _ _ _ _
    rcases haa.eq_or_lt with rfl | haa
    · exact le_rfl
    have := h i (a' - a) (by linarith) j hij.symm (Function.update z i a) hbb
    simp only [e hij.symm] at this
    simp only [Function.update_self, Function.update_idem, add_sub_cancel] at this
    linarith

/-- The version for **substitutes** (Topkis, p. 43): decreasing differences mean that the
additional utility of more of product `i` is decreasing in the level of every other product. -/
theorem claim_2_6_additional_utility_substitutes {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} :
    DecreasingDiffPiOn f Set.univ ↔ ∀ i, ∀ ε > (0 : ℝ), ∀ j, j ≠ i → ∀ x : ι → ℝ,
      Antitone fun b => f (Function.update x j b + Pi.single i ε) - f (Function.update x j b) := by
  refine claim_2_6_additional_utility.trans ?_
  refine forall_congr' fun i => forall₂_congr fun ε _ => forall₂_congr fun j _ =>
    forall_congr' fun x => forall₂_congr fun b b' => forall_congr' fun _ => ?_
  simp only
  constructor <;> intro h <;> linarith

end Topkis.SupermodularFunctions
