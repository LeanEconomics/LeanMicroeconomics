/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.NecessaryConditionsSeparable
import TopkisComparativeStatics.SupermodularRepresentation
import TopkisSupermodularFunctions.SupermodularExamples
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
