/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.SublatticeStructure
import Mathlib.Logic.Function.DependsOn

/-!
# Sublattice-generating functions

Topkis, *Supermodularity and Complementarity*, pp. 15 and 21-24: level sets, generalized indicator
functions, sublattice-generating functions, univariate, bivariate and bimonotone functions,
Lemma 2.2.6 and Theorem 2.2.2.

"The pointwise infimum of a collection" is `IsPointwiseInf`: at each point the value is the
greatest lower bound of the values in the collection. The number of functions in Theorem 2.2.2 is
the number of indices of the family, as in `lemma_2_2_4`. The proof of Theorem 2.2.2 is more direct
than the one in the book: the functions are the least upper bounds of `f` over the points that
agree with the given one in two components, or are ordered with it in them.
-/

namespace Topkis.Lattices

/-! ### Level sets and generalized indicator functions -/

/-- The **level set** `{x : y ≤ f(x)}` of a function into a partially ordered set
(Topkis, p. 15). -/
def levelSet {X Y : Type*} [LE Y] (f : X → Y) (y : Y) : Set X := {x | y ≤ f x}

/-- `f` is a **generalized indicator function** for `S` (Topkis, p. 15): it has one value on `S` and
a strictly smaller value off `S`. -/
def IsGeneralizedIndicator {X Y : Type*} [LT Y] (f : X → Y) (S : Set X) : Prop :=
  ∃ a b, a < b ∧ (∀ x ∈ S, f x = b) ∧ ∀ x ∉ S, f x = a

/-- `f` is the **pointwise infimum** of the family `g` (Topkis, p. 22). -/
def IsPointwiseInf {X Y A : Type*} [Preorder Y] (g : A → X → Y) (f : X → Y) : Prop :=
  ∀ x, IsGLB (Set.range fun a => g a x) (f x)

/-- The two-valued function with value `b` on `S` and `a < b` off `S` is a generalized indicator
function for `S`. -/
theorem isGeneralizedIndicator_ite {X Y : Type*} [LT Y] {a b : Y} (hab : a < b) (S : Set X)
    [DecidablePred (· ∈ S)] : IsGeneralizedIndicator (fun x => if x ∈ S then b else a) S :=
  ⟨a, b, hab, fun x hx => by simp only [hx, ite_true], fun x hx => by simp only [hx, ite_false]⟩

/-- **Indicator functions** (Topkis, p. 15): the indicator function of a set is a generalized
indicator function for it. -/
theorem claim_2_2_indicator {X : Type*} (S : Set X) :
    IsGeneralizedIndicator (S.indicator fun _ => (1 : ℝ)) S :=
  ⟨0, 1, one_pos, fun _ hx => Set.indicator_of_mem hx _, fun _ hx => Set.indicator_of_notMem hx _⟩

/-- **Level sets of generalized indicator functions** (Topkis, p. 15): each level set is the whole
space, the set `S`, or empty, and `S` is a level set. If `S` is a nonempty proper subset, this
characterizes generalized indicator functions for `S`. -/
theorem claim_2_2_generalizedIndicator_levelSets {X Y : Type*} [PartialOrder Y] {f : X → Y}
    {S : Set X} : (IsGeneralizedIndicator f S → (∃ y, levelSet f y = S) ∧
        ∀ y, levelSet f y = Set.univ ∨ levelSet f y = S ∨ levelSet f y = ∅) ∧
    (S.Nonempty → S ≠ Set.univ → (∃ y, levelSet f y = S) →
      (∀ y, levelSet f y = Set.univ ∨ levelSet f y = S ∨ levelSet f y = ∅) →
        IsGeneralizedIndicator f S) := by
  constructor
  · rintro ⟨a, b, hab, h1, h2⟩
    have hb : levelSet f b = S := Set.ext fun x => by
      by_cases hx : x ∈ S
      · exact ⟨fun _ => hx, fun _ => (h1 x hx).ge⟩
      · exact ⟨fun h => absurd ((h2 x hx) ▸ h : b ≤ a) hab.not_ge, fun h => absurd h hx⟩
    refine ⟨⟨b, hb⟩, fun y => ?_⟩
    by_cases hya : y ≤ a
    · refine Or.inl (Set.eq_univ_of_forall fun x => ?_)
      by_cases hx : x ∈ S
      · exact (hya.trans hab.le).trans (h1 x hx).ge
      · exact hya.trans (h2 x hx).ge
    · by_cases hyb : y ≤ b
      · refine Or.inr (Or.inl (Set.ext fun x => ⟨fun h => ?_, fun hx => hyb.trans (h1 x hx).ge⟩))
        by_contra hx
        exact hya ((h2 x hx) ▸ h)
      · refine Or.inr (Or.inr (Set.eq_empty_of_forall_notMem fun x h => ?_))
        by_cases hx : x ∈ S
        · exact hyb ((h1 x hx) ▸ h)
        · exact hya ((h2 x hx) ▸ h)
  · rintro ⟨s, hs⟩ hne ⟨y, hy⟩ hall
    obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem S).1 hne
    have hmem : ∀ x, x ∈ levelSet f (f x) := fun x => (le_refl (f x) : f x ≤ f x)
    have hmin : ∀ u ∉ S, ∀ x, f u ≤ f x := by
      intro u hu x
      rcases hall (f u) with h | h | h
      · exact (h ▸ Set.mem_univ x : x ∈ levelSet f (f u))
      · exact absurd (h ▸ hmem u) hu
      · exact absurd (h ▸ hmem u) (Set.notMem_empty u)
    have hS : ∀ u ∈ S, ∀ x ∈ S, f u ≤ f x := by
      intro u hu x hx
      rcases hall (f u) with h | h | h
      · exact (h ▸ Set.mem_univ x : x ∈ levelSet f (f u))
      · exact (h ▸ hx : x ∈ levelSet f (f u))
      · exact absurd (h ▸ hmem u) (Set.notMem_empty u)
    refine ⟨f t, f s, lt_of_le_of_ne (hmin t ht s) fun h => ?_,
      fun x hx => (hS x hx s hs).antisymm (hS s hs x hx),
      fun x hx => (hmin x hx t).antisymm (hmin t ht x)⟩
    have h1 : s ∈ levelSet f y := hy ▸ hs
    have h2 : t ∈ levelSet f y := (h1 : y ≤ f s).trans_eq h.symm
    exact ht (hy ▸ h2)

/-- **Level sets do not identify every generalized indicator function** (Topkis, p. 15): the book
says that `f` is a generalized indicator function for `S` if its only level sets are the whole
space, `S`, and perhaps the empty set. For `S` the whole space this is false: the constant function
`0` from a point to the chain `{0, 1}` has only these level sets, but no value lies below `0`. -/
theorem claim_2_2_generalizedIndicator_levelSets_printed_false :
    ∃ (f : Unit → Fin 2) (S : Set Unit), (∃ y, levelSet f y = S) ∧ levelSet f 0 = Set.univ ∧
      (∀ y, levelSet f y = Set.univ ∨ levelSet f y = S ∨ levelSet f y = ∅) ∧
      ¬IsGeneralizedIndicator f S := by
  have h0 : levelSet (fun _ : Unit => (0 : Fin 2)) 0 = Set.univ :=
    Set.eq_univ_of_forall fun _ => (le_rfl : (0 : Fin 2) ≤ 0)
  refine ⟨fun _ => 0, Set.univ, ⟨0, h0⟩, h0, fun y => ?_, ?_⟩
  · by_cases hy : y ≤ 0
    · exact Or.inl (Set.eq_univ_of_forall fun _ => hy)
    · exact Or.inr (Or.inr (Set.eq_empty_of_forall_notMem fun _ h => hy h))
  · rintro ⟨a, b, hab, h1, -⟩
    rw [← h1 () (Set.mem_univ _)] at hab
    exact absurd hab (not_lt.2 (Fin.zero_le a))

/-- **Constraint sets as level sets** (Topkis, p. 21): each set is a level set of its indicator
function, so an intersection of level sets of a collection of functions is a level set of one
function. -/
theorem claim_2_2_levelSet_of_set {X A Y : Type*} [LE Y] (f : A → X → Y) (y : A → Y) :
    (∀ S : Set X, levelSet (S.indicator fun _ => (1 : ℝ)) 1 = S) ∧
      ∃ g : X → ℝ, ∃ z, levelSet g z = ⋂ a, levelSet (f a) (y a) := by
  have h : ∀ S : Set X, levelSet (S.indicator fun _ => (1 : ℝ)) 1 = S := fun S =>
      Set.ext fun x => by
    by_cases hx : x ∈ S
    · simp [levelSet, hx]
    · simp [levelSet, hx]
  exact ⟨h, _, 1, h _⟩

/-! ### Sublattice-generating functions -/

/-- A **sublattice-generating function** (Topkis, p. 21): each level set is a sublattice. -/
def IsSublatticeGenerating {X Y : Type*} [Lattice X] [LE Y] (f : X → Y) : Prop :=
  ∀ y, IsSublattice (levelSet f y)

/-- A function into a chain is sublattice-generating exactly when its values at the join and at the
meet of two points are at least the smaller of its values at the two points. -/
theorem isSublatticeGenerating_iff_min_le {X Y : Type*} [Lattice X] [LinearOrder Y] {f : X → Y} :
    IsSublatticeGenerating f ↔
      ∀ x y, min (f x) (f y) ≤ f (x ⊔ y) ∧ min (f x) (f y) ≤ f (x ⊓ y) :=
  ⟨fun h x y => ⟨(h _).supClosed (min_le_left _ _ : _ ≤ f x) (min_le_right _ _ : _ ≤ f y),
      (h _).infClosed (min_le_left _ _ : _ ≤ f x) (min_le_right _ _ : _ ≤ f y)⟩,
    fun h _ => ⟨fun x hx y hy => (le_min hx hy).trans (h x y).1,
      fun x hx y hy => (le_min hx hy).trans (h x y).2⟩⟩

/-- A function into a chain is sublattice-generating exactly when each strict level set
`{x : z < f(x)}` is a sublattice. -/
theorem isSublatticeGenerating_iff_lt {X Y : Type*} [Lattice X] [LinearOrder Y] {f : X → Y} :
    IsSublatticeGenerating f ↔ ∀ z, IsSublattice {x | z < f x} := by
  constructor
  · intro h z
    have h' := isSublatticeGenerating_iff_min_le.1 h
    exact ⟨fun x hx y hy => (lt_min hx hy).trans_le (h' x y).1,
      fun x hx y hy => (lt_min hx hy).trans_le (h' x y).2⟩
  · intro h
    refine isSublatticeGenerating_iff_min_le.2 fun x y => ⟨?_, ?_⟩
    · by_contra hlt
      rw [not_le, lt_min_iff] at hlt
      exact lt_irrefl _ ((h _).supClosed (a := x) hlt.1 (b := y) hlt.2)
    · by_contra hlt
      rw [not_le, lt_min_iff] at hlt
      exact lt_irrefl _ ((h _).infClosed (a := x) hlt.1 (b := y) hlt.2)

/-- **Generalized indicator functions and sublattices** (Topkis, p. 21): a generalized indicator
function for `S` is sublattice-generating exactly when `S` is a sublattice. -/
theorem claim_2_2_generalizedIndicator_sublattice {X Y : Type*} [Lattice X] [PartialOrder Y]
    {f : X → Y} {S : Set X} (hf : IsGeneralizedIndicator f S) :
    IsSublatticeGenerating f ↔ IsSublattice S := by
  obtain ⟨⟨y, hy⟩, h⟩ := claim_2_2_generalizedIndicator_levelSets.1 hf
  refine ⟨fun h' => hy ▸ h' y, fun hS y => ?_⟩
  rcases h y with h | h | h <;> rw [h]
  · exact isSublattice_univ
  · exact hS
  · exact isSublattice_empty

/-- The level sets of a pointwise infimum are the intersections of the level sets. -/
theorem IsPointwiseInf.levelSet_eq {X Y A : Type*} [Preorder Y] {g : A → X → Y} {f : X → Y}
    (h : IsPointwiseInf g f) (y : Y) : levelSet f y = ⋂ a, levelSet (g a) y := by
  ext x
  rw [Set.mem_iInter]
  exact ⟨fun hx a => le_trans hx ((h x).1 ⟨a, rfl⟩),
    fun hx => (h x).2 (by rintro _ ⟨a, rfl⟩; exact hx a)⟩

/-- **Lemma 2.2.6(a)** (Topkis, p. 22): the pointwise infimum of a collection of
sublattice-generating functions is sublattice-generating. -/
theorem lemma_2_2_6_a {X Y A : Type*} [Lattice X] [Preorder Y] {g : A → X → Y} {f : X → Y}
    (h : IsPointwiseInf g f) (hg : ∀ a, IsSublatticeGenerating (g a)) :
    IsSublatticeGenerating f := fun y => by
  rw [h.levelSet_eq]
  exact lemma_2_2_2 fun a => hg a y

/-- **Lemma 2.2.6(b)**, necessity (Topkis, p. 22): a sublattice-generating function that is bounded
above, with values in a chain that has two distinct elements, is the pointwise infimum of a
nonempty collection of sublattice-generating generalized indicator functions. -/
theorem lemma_2_2_6_b_necessity {X Y : Type*} [Lattice X] [LinearOrder Y] [Nontrivial Y]
    {f : X → Y} (hf : IsSublatticeGenerating f) (hb : BddAbove (Set.range f)) :
    ∃ G : Set (X → Y), G.Nonempty ∧
      (∀ g ∈ G, IsSublatticeGenerating g ∧ ∃ S, IsGeneralizedIndicator g S) ∧
      IsPointwiseInf (fun g : G => (g : X → Y)) f := by
  classical
  by_cases hconst : ∀ x y, f x = f y
  · refine ⟨{f}, Set.singleton_nonempty f, ?_, fun x => ?_⟩
    · intro g hg
      rw [Set.mem_singleton_iff.1 hg]
      refine ⟨hf, ?_⟩
      rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
      · obtain ⟨a, b, hab⟩ := exists_pair_lt Y
        exact ⟨∅, a, b, hab, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
      · obtain ⟨d, hd⟩ := exists_ne (f x₀)
        rcases lt_or_gt_of_ne hd with hd | hd
        · exact ⟨Set.univ, d, f x₀, hd, fun x _ => hconst x x₀,
            fun x hx => absurd (Set.mem_univ x) hx⟩
        · exact ⟨∅, f x₀, d, hd, fun x hx => absurd hx (Set.notMem_empty x),
            fun x _ => hconst x x₀⟩
    · exact ⟨by rintro _ ⟨⟨_, rfl⟩, rfl⟩; exact le_rfl, fun u hu => hu ⟨⟨f, rfl⟩, rfl⟩⟩
  · obtain ⟨M, hM, hM'⟩ : ∃ M, (∀ x, f x ≤ M) ∧ ∀ x, (∀ y, f y ≤ f x) → f x = M := by
      by_cases hx : ∃ x, ∀ y, f y ≤ f x
      · obtain ⟨x, hx⟩ := hx
        exact ⟨f x, hx, fun y hy => (hx y).antisymm (hy x)⟩
      · obtain ⟨M, hM⟩ := hb
        exact ⟨M, fun x => hM ⟨x, rfl⟩, fun x h => absurd ⟨x, h⟩ hx⟩
    let g : Y → X → Y := fun y x => if x ∈ {x | y < f x} then M else y
    have hfg : ∀ y x, f x ≤ g y x := by
      intro y x
      by_cases h : y < f x
      · simp only [g, Set.mem_ofPred_eq, h, ite_true]
        exact hM x
      · simp only [g, Set.mem_ofPred_eq, h, ite_false]
        exact not_lt.1 h
    push Not at hconst
    obtain ⟨p, q, hpq⟩ := hconst
    have hne : ∃ y, ∃ x, y < f x :=
      (lt_or_gt_of_ne hpq).elim (fun h => ⟨_, _, h⟩) fun h => ⟨_, _, h⟩
    refine ⟨{h | ∃ y, (∃ x, y < f x) ∧ h = g y}, ?_, ?_, fun x => ⟨?_, fun u hu => ?_⟩⟩
    · obtain ⟨y, hy⟩ := hne
      exact ⟨g y, y, hy, rfl⟩
    · rintro _ ⟨y, ⟨x, hx⟩, rfl⟩
      have hgi : IsGeneralizedIndicator (g y) {x | y < f x} :=
        isGeneralizedIndicator_ite (hx.trans_le (hM x)) _
      exact ⟨(claim_2_2_generalizedIndicator_sublattice hgi).2
        (isSublatticeGenerating_iff_lt.1 hf y), _, hgi⟩
    · rintro _ ⟨⟨_, y, -, rfl⟩, rfl⟩
      exact hfg y x
    · by_cases hx : ∃ y, f x < f y
      · have h := hu ⟨⟨g (f x), f x, hx, rfl⟩, rfl⟩
        have h' : g (f x) x = f x := by
          simp only [g, Set.mem_ofPred_eq, lt_irrefl, ite_false]
        exact h.trans_eq h'
      · push Not at hx
        have hxM := hM' x hx
        obtain ⟨y, z, hy⟩ := hne
        have h := hu ⟨⟨g y, y, ⟨z, hy⟩, rfl⟩, rfl⟩
        have h' : g y x = M := by
          simp only [g, Set.mem_ofPred_eq, hy.trans_le (hx z), ite_true]
        exact h.trans_eq (h'.trans hxM.symm)

/-- **Lemma 2.2.6(b)** (Topkis, p. 22): for a chain with two distinct elements, a function is
sublattice-generating and bounded above exactly when it is the pointwise infimum of a collection of
sublattice-generating generalized indicator functions. The collection may be empty here; by
`lemma_2_2_6_b_necessity` it can be chosen nonempty. -/
theorem lemma_2_2_6_b {X Y : Type*} [Lattice X] [LinearOrder Y] [Nontrivial Y] (f : X → Y) :
    (IsSublatticeGenerating f ∧ BddAbove (Set.range f)) ↔ ∃ G : Set (X → Y),
      (∀ g ∈ G, IsSublatticeGenerating g ∧ ∃ S, IsGeneralizedIndicator g S) ∧
      IsPointwiseInf (fun g : G => (g : X → Y)) f := by
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨G, -, h1, h2⟩ := lemma_2_2_6_b_necessity hf hb
    exact ⟨G, h1, h2⟩
  · rintro ⟨G, hG, hf⟩
    refine ⟨lemma_2_2_6_a hf fun g => (hG g.1 g.2).1, ?_⟩
    rcases G.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
      · obtain ⟨a, -⟩ := exists_pair_ne Y
        exact ⟨a, by rintro _ ⟨x, rfl⟩; exact (hX.false x).elim⟩
      · refine ⟨f x₀, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact (hf x₀).2 (by rintro _ ⟨g, -⟩; exact absurd g.2 (Set.notMem_empty _))
    · obtain ⟨-, S, a, b, hab, h1, h2⟩ := hG g hg
      refine ⟨b, ?_⟩
      rintro _ ⟨x, rfl⟩
      refine ((hf x).1 ⟨⟨g, hg⟩, rfl⟩).trans ?_
      by_cases hx : x ∈ S
      · exact (h1 x hx).le
      · exact (h2 x hx).trans_le hab.le

/-! ### Univariate, bivariate and bimonotone functions -/

/-- A **univariate** function on a product (Topkis, p. 23): it depends on one component only. -/
def IsUnivariate {ι : Type*} {X : ι → Type*} {Y : Type*} (f : (∀ i, X i) → Y) : Prop :=
  ∃ i, DependsOn f {i}

/-- A **bivariate** function on a product (Topkis, p. 23): it depends on two components only. -/
def IsBivariate {ι : Type*} {X : ι → Type*} {Y : Type*} (f : (∀ i, X i) → Y) : Prop :=
  ∃ i j, i ≠ j ∧ DependsOn f {i, j}

/-- `f` is **bimonotone in the components `i` and `j`**: it is increasing in component `i`,
decreasing in component `j`, and depends on no other component (Topkis, p. 23;
`claim_2_2_bimonotone_fun_iff` gives the definition in the form of the book). -/
def IsBimonotoneIn {ι : Type*} {X : ι → Type*} {Y : Type*} [∀ i, LE (X i)] [LE Y]
    (f : (∀ i, X i) → Y) (i j : ι) : Prop :=
  ∀ x y : ∀ i, X i, x i ≤ y i → y j ≤ x j → f x ≤ f y

/-- A **bimonotone** function on a product (Topkis, p. 23): for some distinct `i` and `j` it is
increasing in component `i`, decreasing in component `j`, and depends on no other component. -/
def IsBimonotoneFun {ι : Type*} {X : ι → Type*} {Y : Type*} [∀ i, LE (X i)] [LE Y]
    (f : (∀ i, X i) → Y) : Prop :=
  ∃ i j, i ≠ j ∧ IsBimonotoneIn f i j

/-- **"Does not depend on `xᵢ`"** (Topkis, p. 23): on a finite product, `f` depends only on the
components in `s` exactly when changing any one component outside `s` leaves `f` unchanged. -/
theorem claim_2_2_dependsOn_iff {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (s : Set ι) :
    DependsOn f s ↔ ∀ i ∉ s, ∀ x : ∀ i, X i, ∀ a, f (Function.update x i a) = f x := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro h i hi x a
    refine h fun k hk => Function.update_of_ne ?_ _ _
    rintro rfl
    exact hi hk
  · intro h x y hxy
    have key : ∀ T : Finset ι, f (T.piecewise y x) = f x := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [Finset.piecewise_empty]
      | insert a T ha ih =>
        rw [Finset.piecewise_insert]
        by_cases has : a ∈ s
        · have h1 : y a = T.piecewise y x a := by
            rw [Finset.piecewise_eq_of_notMem _ _ _ ha, hxy a has]
          rw [h1, Function.update_eq_self, ih]
        · rw [h a has, ih]
    rw [← key Finset.univ, Finset.piecewise_univ]

/-- **Bimonotone functions** (Topkis, p. 23): for distinct `i`, `j`, `f` is bimonotone in `i` and
`j` exactly when it depends only on these components, is increasing in `xᵢ` and decreasing in
`xⱼ`. -/
theorem claim_2_2_bimonotone_fun_iff {ι : Type*} [DecidableEq ι] {X : ι → Type*} {Y : Type*}
    [∀ i, PartialOrder (X i)] [PartialOrder Y] {f : (∀ i, X i) → Y} {i j : ι} (hij : i ≠ j) :
    IsBimonotoneIn f i j ↔ DependsOn f {i, j} ∧
      (∀ x : ∀ i, X i, Monotone fun a => f (Function.update x i a)) ∧
      ∀ x : ∀ i, X i, Antitone fun b => f (Function.update x j b) := by
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun x a b hab => h _ _ ?_ ?_, fun x a b hab => h _ _ ?_ ?_⟩
    · have hi : x i = y i := hxy i (Or.inl rfl)
      have hj : x j = y j := hxy j (Or.inr rfl)
      exact (h x y hi.le hj.ge).antisymm (h y x hi.ge hj.le)
    · simpa only [Function.update_self] using hab
    · simp only [Function.update_of_ne hij.symm, le_refl]
    · simp only [Function.update_of_ne hij, le_refl]
    · simpa only [Function.update_self] using hab
  · rintro ⟨hd, hi, hj⟩ x y hxi hxj
    have h1 := hi x hxi
    have h2 := hj (Function.update x i (y i)) hxj
    simp only [Function.update_eq_self] at h1
    have h3 : Function.update (Function.update x i (y i)) j (x j) = Function.update x i (y i) := by
      rw [Function.update_eq_iff]
      exact ⟨(Function.update_of_ne hij.symm _ _).symm, fun _ _ => rfl⟩
    simp only [h3] at h2
    refine (h1.trans h2).trans_eq (hd fun k hk => ?_)
    rcases hk with rfl | rfl
    · rw [Function.update_of_ne hij, Function.update_self]
    · rw [Function.update_self]

/-- A bimonotone function is bivariate (Topkis, p. 23). -/
theorem IsBimonotoneFun.isBivariate {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, PartialOrder (X i)] [PartialOrder Y] {f : (∀ i, X i) → Y} (h : IsBimonotoneFun f) :
    IsBivariate f := by
  classical
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨i, j, hij, ((claim_2_2_bimonotone_fun_iff hij).1 h).1⟩

/-- **Generalized indicator functions of bivariate sets** are bivariate (Topkis, p. 23). -/
theorem claim_2_2_indicator_bivariate {ι : Type*} {X : ι → Type*} {Y : Type*} [LT Y]
    {f : (∀ i, X i) → Y} {S : Set (∀ i, X i)} (hf : IsGeneralizedIndicator f S)
    (hS : IsBivariateSet S) : IsBivariate f := by
  obtain ⟨i, j, hij, L, rfl⟩ := hS
  obtain ⟨a, b, -, h1, h2⟩ := hf
  refine ⟨i, j, hij, fun x y hxy => ?_⟩
  have h : x ∈ bivariateSet i j L ↔ y ∈ bivariateSet i j L := by
    rw [bivariateSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hxy i (Or.inl rfl), hxy j (Or.inr rfl)]
  by_cases hx : x ∈ bivariateSet i j L
  · rw [h1 x hx, h1 y (h.1 hx)]
  · rw [h2 x hx, h2 y fun hy => hx (h.2 hy)]

/-- **Generalized indicator functions of bimonotone sets** are bimonotone (Topkis, p. 23). -/
theorem claim_2_2_indicator_bimonotone {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, Preorder (X i)] [Preorder Y] {f : (∀ i, X i) → Y} {S : Set (∀ i, X i)}
    (hf : IsGeneralizedIndicator f S) (hS : IsBimonotoneSet S) : IsBimonotoneFun f := by
  obtain ⟨i, j, hij, h⟩ := (isBimonotoneSet_iff S).1 hS
  obtain ⟨a, b, hab, h1, h2⟩ := hf
  refine ⟨i, j, hij, fun x y hxi hxj => ?_⟩
  by_cases hx : x ∈ S
  · rw [h1 x hx, h1 y (h x hx y hxi hxj)]
  · rw [h2 x hx]
    by_cases hy : y ∈ S
    · rw [h1 y hy]; exact hab.le
    · rw [h2 y hy]

/-- **Level sets of bimonotone functions** are bimonotone (Topkis, p. 23). -/
theorem claim_2_2_levelSet_bimonotone {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, Preorder (X i)] [Preorder Y] {f : (∀ i, X i) → Y} (hf : IsBimonotoneFun f) (y : Y) :
    IsBimonotoneSet (levelSet f y) := by
  obtain ⟨i, j, hij, h⟩ := hf
  exact (isBimonotoneSet_iff _).2 ⟨i, j, hij, fun x hx z h1 h2 => le_trans hx (h x z h1 h2)⟩

/-! ### Theorem 2.2.2 -/

/-- **Theorem 2.2.2(c)** (Topkis, p. 24): a univariate function on a product of chains is
sublattice-generating. -/
theorem theorem_2_2_2_c {ι : Type*} {X : ι → Type*} {Y : Type*} [∀ i, LinearOrder (X i)]
    [Preorder Y] {f : (∀ i, X i) → Y} (hf : IsUnivariate f) : IsSublatticeGenerating f := by
  obtain ⟨i, hi⟩ := hf
  have h : ∀ x y : ∀ i, X i, x i = y i → f x = f y := fun x y hxy =>
    hi fun k hk => by rw [Set.mem_singleton_iff.1 hk, hxy]
  refine fun z => (claim_2_2_isSublattice_iff _).2 fun x hx y hy => ⟨?_, ?_⟩
  · rcases le_total (x i) (y i) with h1 | h1
    · exact le_trans hy (h y _ (sup_eq_right.2 h1).symm).le
    · exact le_trans hx (h x _ (sup_eq_left.2 h1).symm).le
  · rcases le_total (x i) (y i) with h1 | h1
    · exact le_trans hx (h x _ (inf_eq_left.2 h1).symm).le
    · exact le_trans hy (h y _ (inf_eq_right.2 h1).symm).le

/-- **Theorem 2.2.2(d)** (Topkis, p. 24): a bimonotone function on a product of chains is
sublattice-generating. -/
theorem theorem_2_2_2_d {ι : Type*} {X : ι → Type*} {Y : Type*} [∀ i, LinearOrder (X i)]
    [Preorder Y] {f : (∀ i, X i) → Y} (hf : IsBimonotoneFun f) : IsSublatticeGenerating f :=
  fun y => (claim_2_2_levelSet_bimonotone hf y).isSublattice

/-- **Theorem 2.2.2(e)** (Topkis, p. 24): on a product of chains, the pointwise infimum of
`n(n-1)` bimonotone functions and `n` univariate functions is sublattice-generating. (The proof
works for any number of functions.) -/
theorem theorem_2_2_2_e {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*}
    [∀ i, LinearOrder (X i)] [Preorder Y] {f : (∀ i, X i) → Y}
    {g : Fin (Fintype.card ι * (Fintype.card ι - 1)) → (∀ i, X i) → Y}
    {u : Fin (Fintype.card ι) → (∀ i, X i) → Y} (hg : ∀ k, IsBimonotoneFun (g k))
    (hu : ∀ k, IsUnivariate (u k)) (hf : IsPointwiseInf (Sum.elim g u) f) :
    IsSublatticeGenerating f :=
  lemma_2_2_6_a hf fun a =>
    match a with
    | Sum.inl k => theorem_2_2_2_d (hg k)
    | Sum.inr k => theorem_2_2_2_c (hu k)

/-- In a chain in which nonempty sets that are bounded below have a greatest lower bound, nonempty
sets that are bounded above have a least upper bound. -/
theorem exists_isLUB_of_exists_isGLB {Y : Type*} [Preorder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) {s : Set Y} (hne : s.Nonempty)
    (hb : BddAbove s) : ∃ a, IsLUB s a := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨a, ha⟩ := hY (upperBounds s) hb ⟨y, fun u hu => hu hy⟩
  exact ⟨a, isGLB_upperBounds.1 ha⟩

/-- The upper envelope of a bounded function along a reflexive relation `R`: at `x` it is the least
upper bound of `f` over the points related to `x`. It lies above `f` and inherits its bounds, and
its strict level sets are the sets of points related to the strict level sets of `f`. -/
theorem exists_envelope {X Y : Type*} [LinearOrder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) {f : X → Y}
    (hb : BddAbove (Set.range f)) {R : X → X → Prop} (hR : ∀ x, R x x) :
    ∃ h : X → Y, (∀ x, IsLUB (f '' {y | R x y}) (h x)) ∧ (∀ x, f x ≤ h x) ∧
      BddAbove (Set.range h) ∧ ∀ z x, z < h x ↔ ∃ y, z < f y ∧ R x y := by
  obtain ⟨M, hM⟩ := hb
  have h : ∀ x, ∃ a, IsLUB (f '' {y | R x y}) a := fun x =>
    exists_isLUB_of_exists_isGLB hY ⟨f x, x, hR x, rfl⟩
      ⟨M, by rintro _ ⟨y, -, rfl⟩; exact hM ⟨y, rfl⟩⟩
  choose h hh using h
  refine ⟨h, hh, fun x => (hh x).1 ⟨x, hR x, rfl⟩, ⟨M, ?_⟩, fun z x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (hh x).2 (by rintro _ ⟨y, -, rfl⟩; exact hM ⟨y, rfl⟩)
  · rw [lt_isLUB_iff (hh x), Set.exists_mem_image]
    exact exists_congr fun y => and_comm

/-- **Theorem 2.2.2(a)**, necessity, one function for each pair of indices (Topkis, pp. 23-24). -/
theorem theorem_2_2_2_a_explicit {ι : Type*} [Finite ι] [Nontrivial ι] {X : ι → Type*} {Y : Type*}
    [∀ i, Lattice (X i)] [LinearOrder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) {f : (∀ i, X i) → Y}
    (hf : IsSublatticeGenerating f) (hb : BddAbove (Set.range f)) :
    ∃ g : ι → ι → (∀ i, X i) → Y, (∀ i j, g i j = g j i) ∧
      (∀ i j, DependsOn (g i j) {i, j} ∧ IsSublatticeGenerating (g i j) ∧
        BddAbove (Set.range (g i j))) ∧
      ∀ x, IsGLB {r | ∃ i j, i ≠ j ∧ r = g i j x} (f x) := by
  have h := fun i j => exists_envelope hY hb
    (R := fun x y : ∀ i, X i => y i = x i ∧ y j = x j) fun _ => ⟨rfl, rfl⟩
  choose g hg hfg hgb hlt using h
  refine ⟨g, fun i j => funext fun x => ?_, fun i j => ⟨fun x y hxy => ?_, ?_, hgb i j⟩,
    fun x => ⟨?_, fun u hu => ?_⟩⟩
  · have h1 := hg i j x
    simp only [and_comm (a := _ = x i)] at h1
    exact h1.unique (hg j i x)
  · have h1 := hg i j x
    rw [hxy i (Or.inl rfl), hxy j (Or.inr rfl)] at h1
    exact h1.unique (hg i j y)
  · refine isSublatticeGenerating_iff_lt.2 fun z => ?_
    simp only [hlt i j z]
    have h1 := isSublatticeGenerating_iff_lt.1 hf z
    refine (claim_2_2_isSublattice_iff _).2 ?_
    rintro x ⟨a, ha, ha1, ha2⟩ y ⟨b, hb, hb1, hb2⟩
    exact ⟨⟨a ⊔ b, h1.supClosed ha hb, congrArg₂ _ ha1 hb1, congrArg₂ _ ha2 hb2⟩,
      ⟨a ⊓ b, h1.infClosed ha hb, congrArg₂ _ ha1 hb1, congrArg₂ _ ha2 hb2⟩⟩
  · rintro _ ⟨i, j, -, rfl⟩
    exact hfg i j x
  · by_contra hlt'
    rw [not_le] at hlt'
    have h1 : x ∈ {y | f x < f y} :=
      (mem_iff_forall_pair (isSublatticeGenerating_iff_lt.1 hf (f x)) x).2 fun i j hij =>
        (hlt i j (f x) x).1 (hlt'.trans_le (hu ⟨i, j, hij, rfl⟩))
    exact lt_irrefl _ h1

/-- **Theorem 2.2.2(a)** (Topkis, p. 23): for lattices `X₁, …, Xₙ` with `n ≥ 2`, a function into a
chain with greatest lower bounds is sublattice-generating and bounded above exactly when it is the
pointwise infimum of `n(n-1)/2` bivariate sublattice-generating functions that are bounded
above. -/
theorem theorem_2_2_2_a {ι : Type*} [Fintype ι] {X : ι → Type*} {Y : Type*} [∀ i, Lattice (X i)]
    [LinearOrder Y] (hn : 2 ≤ Fintype.card ι)
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) (f : (∀ i, X i) → Y) :
    (IsSublatticeGenerating f ∧ BddAbove (Set.range f)) ↔
      ∃ g : Fin (Fintype.card ι * (Fintype.card ι - 1) / 2) → (∀ i, X i) → Y,
        (∀ k, IsBivariate (g k) ∧ IsSublatticeGenerating (g k) ∧ BddAbove (Set.range (g k))) ∧
        IsPointwiseInf g f := by
  classical
  have hι : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hn
  let e := Fintype.equivFinOfCardEq (card_unordered_pairs ι)
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨g, hsymm, hg, hinf⟩ := theorem_2_2_2_a_explicit hY hf hb
    refine ⟨fun k => g (e.symm k).1.out.1 (e.symm k).1.out.2,
      fun k => ⟨⟨_, _, out_fst_ne_out_snd _, (hg _ _).1⟩, (hg _ _).2⟩, fun x => ?_⟩
    refine ⟨?_, fun u hu => (hinf x).2 ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (hinf x).1 ⟨_, _, out_fst_ne_out_snd _, rfl⟩
    · have h1 := (forall_unordered_pairs_iff (P := fun i j => u ≤ g i j x)
        fun i j h => hsymm i j ▸ h).1 fun s => by
          have h2 := hu ⟨e s, rfl⟩
          simpa only [Equiv.symm_apply_apply] using h2
      rintro _ ⟨i, j, hij, rfl⟩
      exact h1 i j hij
  · rintro ⟨g, hg, hinf⟩
    refine ⟨lemma_2_2_6_a hinf fun k => (hg k).2.1, ?_⟩
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    obtain ⟨M, hM⟩ := (hg (e ⟨s(i, j), hij⟩)).2.2
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ((hinf x).1 ⟨_, rfl⟩).trans (hM ⟨x, rfl⟩)

/-- **Theorem 2.2.2(b)**, necessity, one bimonotone function for each ordered pair of distinct
indices and one univariate function for each index (Topkis, pp. 23-24). -/
theorem theorem_2_2_2_b_explicit {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*} {Y : Type*}
    [∀ i, Lattice (X i)] [LinearOrder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) {f : (∀ i, X i) → Y}
    (hf : IsSublatticeGenerating f) (hb : BddAbove (Set.range f)) :
    ∃ (g : ι → ι → (∀ i, X i) → Y) (u : ι → (∀ i, X i) → Y),
      (∀ i j, IsBimonotoneIn (g i j) i j ∧ IsSublatticeGenerating (g i j) ∧
        BddAbove (Set.range (g i j))) ∧
      (∀ i, DependsOn (u i) {i} ∧ IsSublatticeGenerating (u i) ∧ BddAbove (Set.range (u i))) ∧
      ∀ x, IsGLB ({r | ∃ i j, i ≠ j ∧ r = g i j x} ∪ {r | ∃ i, r = u i x}) (f x) := by
  have h := fun i j => exists_envelope hY hb
    (R := fun x y : ∀ i, X i => y i ≤ x i ∧ x j ≤ y j) fun _ => ⟨le_rfl, le_rfl⟩
  choose g hg hfg hgb hlt using h
  have h' := fun i => exists_envelope hY hb
    (R := fun x y : ∀ i, X i => y i = x i) fun _ => rfl
  choose u hu hfu hub hult using h'
  refine ⟨g, u, fun i j => ⟨fun x y h1 h2 => ?_, ?_, hgb i j⟩,
    fun i => ⟨fun x y hxy => ?_, ?_, hub i⟩, fun x => ⟨?_, fun v hv => ?_⟩⟩
  · refine (hg i j x).mono (hg i j y) (Set.image_mono ?_)
    exact fun a ha => ⟨le_trans ha.1 h1, h2.trans ha.2⟩
  · refine isSublatticeGenerating_iff_lt.2 fun z => ?_
    simp only [hlt i j z]
    have h1 := isSublatticeGenerating_iff_lt.1 hf z
    refine (claim_2_2_isSublattice_iff _).2 ?_
    rintro x ⟨a, ha, ha1, ha2⟩ y ⟨b, hb, hb1, hb2⟩
    exact ⟨⟨a ⊔ b, h1.supClosed ha hb, sup_le_sup ha1 hb1, sup_le_sup ha2 hb2⟩,
      ⟨a ⊓ b, h1.infClosed ha hb, inf_le_inf ha1 hb1, inf_le_inf ha2 hb2⟩⟩
  · have h1 := hu i x
    rw [hxy i rfl] at h1
    exact h1.unique (hu i y)
  · refine isSublatticeGenerating_iff_lt.2 fun z => ?_
    simp only [hult i z]
    have h1 := isSublatticeGenerating_iff_lt.1 hf z
    refine (claim_2_2_isSublattice_iff _).2 ?_
    rintro x ⟨a, ha, ha1⟩ y ⟨b, hb, hb1⟩
    exact ⟨⟨a ⊔ b, h1.supClosed ha hb, congrArg₂ _ ha1 hb1⟩,
      ⟨a ⊓ b, h1.infClosed ha hb, congrArg₂ _ ha1 hb1⟩⟩
  · rintro _ (⟨i, j, -, rfl⟩ | ⟨i, rfl⟩)
    · exact hfg i j x
    · exact hfu i x
  · by_contra hlt'
    rw [not_le] at hlt'
    have h1 : x ∈ {y | f x < f y} :=
      (mem_iff_forall_hull (isSublatticeGenerating_iff_lt.1 hf (f x)) x).2
        ⟨fun i j hij => (hlt i j (f x) x).1 (hlt'.trans_le (hv (Or.inl ⟨i, j, hij, rfl⟩))),
          fun i => (hult i (f x) x).1 (hlt'.trans_le (hv (Or.inr ⟨i, rfl⟩)))⟩
    exact lt_irrefl _ h1

/-- **Theorem 2.2.2(b)** (Topkis, p. 23): for lattices `X₁, …, Xₙ`, a function into a chain with
greatest lower bounds is sublattice-generating and bounded above exactly when it is the pointwise
infimum of `n(n-1)` bimonotone sublattice-generating functions that are bounded above and `n`
univariate sublattice-generating functions that are bounded above. The book assumes `n ≥ 2`;
`n ≥ 1` is enough. -/
theorem theorem_2_2_2_b {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} {Y : Type*}
    [∀ i, Lattice (X i)] [LinearOrder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) (f : (∀ i, X i) → Y) :
    (IsSublatticeGenerating f ∧ BddAbove (Set.range f)) ↔
      ∃ (g : Fin (Fintype.card ι * (Fintype.card ι - 1)) → (∀ i, X i) → Y)
        (u : Fin (Fintype.card ι) → (∀ i, X i) → Y),
        (∀ k, IsBimonotoneFun (g k) ∧ IsSublatticeGenerating (g k) ∧ BddAbove (Set.range (g k))) ∧
        (∀ k, IsUnivariate (u k) ∧ IsSublatticeGenerating (u k) ∧ BddAbove (Set.range (u k))) ∧
        IsPointwiseInf (Sum.elim g u) f := by
  classical
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨g, u, hg, hu, hinf⟩ := theorem_2_2_2_b_explicit hY hf hb
    let e := Fintype.equivFinOfCardEq (card_ordered_pairs ι)
    let e' := Fintype.equivFin ι
    refine ⟨fun k => g (e.symm k).1.1 (e.symm k).1.2, fun k => u (e'.symm k),
      fun k => ⟨⟨_, _, (e.symm k).2, (hg _ _).1⟩, (hg _ _).2⟩,
      fun k => ⟨⟨_, (hu _).1⟩, (hu _).2⟩, fun x => ⟨?_, fun v hv => (hinf x).2 ?_⟩⟩
    · rintro _ ⟨k | k, rfl⟩
      · exact (hinf x).1 (Or.inl ⟨_, _, (e.symm k).2, rfl⟩)
      · exact (hinf x).1 (Or.inr ⟨_, rfl⟩)
    · rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩)
      · have h := hv ⟨Sum.inl (e ⟨(i, j), hij⟩), rfl⟩
        simpa only [Sum.elim_inl, Equiv.symm_apply_apply] using h
      · have h := hv ⟨Sum.inr (e' i), rfl⟩
        simpa only [Sum.elim_inr, Equiv.symm_apply_apply] using h
  · rintro ⟨g, u, hg, hu, hinf⟩
    refine ⟨lemma_2_2_6_a hinf fun a => ?_, ?_⟩
    · rcases a with k | k
      · exact (hg k).2.1
      · exact (hu k).2.1
    · obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨M, hM⟩ := (hu (Fintype.equivFin ι i)).2.2
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ((hinf x).1 ⟨Sum.inr _, rfl⟩).trans (hM ⟨x, rfl⟩)

/-- **Theorem 2.2.2(f)** (Topkis, p. 24): on a product of chains, a sublattice-generating function
that is bounded above, with values in a chain with greatest lower bounds, is the pointwise infimum
of `n(n-1)` bimonotone functions and `n` univariate functions, all bounded above. -/
theorem theorem_2_2_2_f {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} {Y : Type*}
    [∀ i, LinearOrder (X i)] [LinearOrder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) {f : (∀ i, X i) → Y}
    (hf : IsSublatticeGenerating f) (hb : BddAbove (Set.range f)) :
    ∃ (g : Fin (Fintype.card ι * (Fintype.card ι - 1)) → (∀ i, X i) → Y)
      (u : Fin (Fintype.card ι) → (∀ i, X i) → Y),
      (∀ k, IsBimonotoneFun (g k) ∧ BddAbove (Set.range (g k))) ∧
      (∀ k, IsUnivariate (u k) ∧ BddAbove (Set.range (u k))) ∧ IsPointwiseInf (Sum.elim g u) f := by
  obtain ⟨g, u, hg, hu, h⟩ := (theorem_2_2_2_b hY f).1 ⟨hf, hb⟩
  exact ⟨g, u, fun k => ⟨(hg k).1, (hg k).2.2⟩, fun k => ⟨(hu k).1, (hu k).2.2⟩, h⟩

/-- **Sublattice-generating functions on products of chains** (Topkis, p. 23): a function into a
chain with greatest lower bounds is sublattice-generating and bounded above exactly when it is the
pointwise infimum of `n(n-1)` bimonotone and `n` univariate functions, all bounded above. -/
theorem claim_2_2_generating_chains {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    {Y : Type*} [∀ i, LinearOrder (X i)] [LinearOrder Y]
    (hY : ∀ s : Set Y, s.Nonempty → BddBelow s → ∃ a, IsGLB s a) (f : (∀ i, X i) → Y) :
    (IsSublatticeGenerating f ∧ BddAbove (Set.range f)) ↔
      ∃ (g : Fin (Fintype.card ι * (Fintype.card ι - 1)) → (∀ i, X i) → Y)
        (u : Fin (Fintype.card ι) → (∀ i, X i) → Y),
        (∀ k, IsBimonotoneFun (g k) ∧ BddAbove (Set.range (g k))) ∧
        (∀ k, IsUnivariate (u k) ∧ BddAbove (Set.range (u k))) ∧
        IsPointwiseInf (Sum.elim g u) f := by
  refine ⟨fun h => theorem_2_2_2_f hY h.1 h.2, ?_⟩
  rintro ⟨g, u, hg, hu, h⟩
  exact (theorem_2_2_2_b hY f).2 ⟨g, u, fun k => ⟨(hg k).1, theorem_2_2_2_d (hg k).1, (hg k).2⟩,
    fun k => ⟨(hu k).1, theorem_2_2_2_c (hu k).1, (hu k).2⟩, h⟩

end Topkis.Lattices
