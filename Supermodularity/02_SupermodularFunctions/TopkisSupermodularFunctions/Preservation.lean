/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.Definitions
import TopkisLattices.Sublattices
import Mathlib.Analysis.Convex.Function

/-!
# Preservation of supermodularity under maximization

Topkis, *Supermodularity and Complementarity*, Section 2.7.2, pp. 70-71: if `f (x, t)` is
supermodular on a sublattice `S` of `α × τ`, then its supremum over the section of `S` at `t` is
supermodular in `t` on the projection of `S` (Theorem 2.7.6); if `f` is strictly supermodular and
the maxima are attained, then the maximum is strictly supermodular (Theorem 2.7.7).

* `partialSup f S t` and `partialInf f S t` are the supremum and the infimum over the section of
  `S` at `t`. "Finite on the projection" is the hypothesis that `f` is bounded above on each
  section; a section at a point of the projection is nonempty.
* The versions ending in `_isLUB` are for any function `g` whose value `g t` is the least upper
  bound over the section. They do not use `sSup` and need no separate boundedness hypothesis.
  The versions ending in `_max` are for an attained maximum.
* `preservation_map` maximizes over the fibres of a map that preserves the lattice operations. The
  theorems of the book are the case of a projection.
* Versions ending in `_min` are the dual ones: minimizing a submodular function.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- The supremum of `f (x, t)` over `x` in the section of `S` at `t` (Topkis, p. 70). -/
noncomputable def partialSup {α τ : Type*} (f : α × τ → ℝ) (S : Set (α × τ)) (t : τ) : ℝ :=
  sSup ((fun x => f (x, t)) '' sectionAt S t)

/-- The infimum of `f (x, t)` over `x` in the section of `S` at `t`. -/
noncomputable def partialInf {α τ : Type*} (f : α × τ → ℝ) (S : Set (α × τ)) (t : τ) : ℝ :=
  sInf ((fun x => f (x, t)) '' sectionAt S t)

/-- The section of `S` at a point of its projection is nonempty. -/
theorem preservation_section_nonempty {α τ : Type*} {S : Set (α × τ)} {t : τ}
    (ht : t ∈ Prod.snd '' S) : (sectionAt S t).Nonempty := by
  obtain ⟨⟨x, _⟩, hx, rfl⟩ := ht
  exact ⟨x, hx⟩

/-- On the projection, `partialSup` is the least upper bound over the section when `f` is bounded
above on the section. -/
theorem partialSup_isLUB {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    (ht : t ∈ Prod.snd '' S) (hb : BddAbove ((fun x => f (x, t)) '' sectionAt S t)) :
    IsLUB ((fun x => f (x, t)) '' sectionAt S t) (partialSup f S t) :=
  isLUB_csSup ((preservation_section_nonempty ht).image _) hb

/-- On the projection, `partialInf` is the greatest lower bound over the section when `f` is
bounded below on the section. -/
theorem partialInf_isGLB {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    (ht : t ∈ Prod.snd '' S) (hb : BddBelow ((fun x => f (x, t)) '' sectionAt S t)) :
    IsGLB ((fun x => f (x, t)) '' sectionAt S t) (partialInf f S t) :=
  isGLB_csInf ((preservation_section_nonempty ht).image _) hb

/-- `partialSup` is the attained maximum when there is one. -/
theorem partialSup_eq_of_isGreatest {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    {m : ℝ} (h : IsGreatest ((fun x => f (x, t)) '' sectionAt S t) m) : partialSup f S t = m :=
  h.csSup_eq

/-- `partialInf` is the attained minimum when there is one. -/
theorem partialInf_eq_of_isLeast {α τ : Type*} {f : α × τ → ℝ} {S : Set (α × τ)} {t : τ}
    {m : ℝ} (h : IsLeast ((fun x => f (x, t)) '' sectionAt S t) m) : partialInf f S t = m :=
  h.csInf_eq

/-! ### Maximizing over the fibres of a map -/

/-- **Supermodularity under maximization over fibres**, the general form of Theorem 2.7.6 (Topkis,
p. 70): let `f` be supermodular on a sublattice `S`, let the map `p` preserve the lattice operations
on `S`, and let `g t` be the finite supremum of `f` over the points of `S` that `p` sends to `t`.
Then `g` is supermodular on the image of `S`. -/
theorem preservation_map {α τ : Type*} [Lattice α] [Lattice τ] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : SupermodularOn f S) {p : α → τ}
    (hsup : ∀ x ∈ S, ∀ y ∈ S, p (x ⊔ y) = p x ⊔ p y)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, p (x ⊓ y) = p x ⊓ p y) {g : τ → ℝ}
    (hg : ∀ t ∈ p '' S, IsLUB (f '' {x | x ∈ S ∧ p x = t}) (g t)) :
    SupermodularOn g (p '' S) := by
  intro s hs t ht
  have key : ∀ x, x ∈ S → p x = s → ∀ y, y ∈ S → p y = t →
      f x + f y ≤ g (s ⊔ t) + g (s ⊓ t) := by
    rintro x hx rfl y hy rfl
    have h1 := hS.supClosed hx hy
    have h2 := hS.infClosed hx hy
    have h3 := (hg (p x ⊔ p y) ⟨_, h1, hsup x hx y hy⟩).1 ⟨_, ⟨h1, hsup x hx y hy⟩, rfl⟩
    have h4 := (hg (p x ⊓ p y) ⟨_, h2, hinf x hx y hy⟩).1 ⟨_, ⟨h2, hinf x hx y hy⟩, rfl⟩
    linarith [hf hx hy]
  have h1 : ∀ x, x ∈ S → p x = s → f x ≤ g (s ⊔ t) + g (s ⊓ t) - g t := by
    intro x hx hxs
    have : g t ≤ g (s ⊔ t) + g (s ⊓ t) - f x := (hg t ht).2 (by
      rintro _ ⟨y, ⟨hy, hyt⟩, rfl⟩
      linarith [key x hx hxs y hy hyt])
    linarith
  have h2 : g s ≤ g (s ⊔ t) + g (s ⊓ t) - g t := (hg s hs).2 (by
    rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact h1 x hx hxs)
  linarith

/-- **Strict supermodularity under maximization over fibres**, the general form of Theorem 2.7.7
(Topkis, p. 71). The maximum over each fibre is attained. -/
theorem preservation_map_strict {α τ : Type*} [Lattice α] [Lattice τ] {f : α → ℝ} {S : Set α}
    (hS : IsSublattice S) (hf : StrictSupermodularOn f S) {p : α → τ}
    (hsup : ∀ x ∈ S, ∀ y ∈ S, p (x ⊔ y) = p x ⊔ p y)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, p (x ⊓ y) = p x ⊓ p y) {g : τ → ℝ}
    (hg : ∀ t ∈ p '' S, IsGreatest (f '' {x | x ∈ S ∧ p x = t}) (g t)) :
    StrictSupermodularOn g (p '' S) := by
  intro s hs t ht hst hts
  obtain ⟨x, ⟨hx, rfl⟩, hgx⟩ := (hg s hs).1
  obtain ⟨y, ⟨hy, rfl⟩, hgy⟩ := (hg t ht).1
  have h1 := hS.supClosed hx hy
  have h2 := hS.infClosed hx hy
  have h3 := (hg (p x ⊔ p y) ⟨_, h1, hsup x hx y hy⟩).2 ⟨_, ⟨h1, hsup x hx y hy⟩, rfl⟩
  have h4 := (hg (p x ⊓ p y) ⟨_, h2, hinf x hx y hy⟩).2 ⟨_, ⟨h2, hinf x hx y hy⟩, rfl⟩
  have h5 : ¬x ≤ y := fun h => hst (by
    have h6 := hsup x hx y hy
    rw [sup_eq_right.2 h] at h6
    exact h6 ▸ le_sup_left)
  have h6 : ¬y ≤ x := fun h => hts (by
    have h6 := hsup x hx y hy
    rw [sup_eq_left.2 h] at h6
    exact h6 ▸ le_sup_right)
  linarith [hf hx hy h5 h6]

/-- The values of `f` on a section are its values on a fibre of the projection. -/
theorem preservation_image_section {α τ : Type*} (f : α × τ → ℝ) (S : Set (α × τ)) (t : τ) :
    f '' {q | q ∈ S ∧ q.2 = t} = (fun x => f (x, t)) '' sectionAt S t := by
  ext r
  constructor
  · rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, t), ⟨hx, rfl⟩, rfl⟩

/-! ### Theorem 2.7.6 -/

/-- **Theorem 2.7.6** (Topkis, p. 70), for any function `g` whose value at each point `t` of the
projection of `S` is the least upper bound of `f (x, t)` over the section of `S` at `t`. -/
theorem theorem_2_7_6_isLUB {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SupermodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsLUB ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    SupermodularOn g (Prod.snd '' S) :=
  preservation_map hS hf (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun t ht => by
    rw [preservation_image_section]
    exact hg t ht

/-- **Theorem 2.7.6** (Topkis, p. 70): if `f (x, t)` is supermodular on a sublattice `S` of `α × τ`
and its supremum over the section of `S` at `t` is finite for each `t` in the projection of `S`,
then this supremum is supermodular in `t` on the projection. No maximum need be attained. -/
theorem theorem_2_7_6 {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ} {S : Set (α × τ)}
    (hS : IsSublattice S) (hf : SupermodularOn f S)
    (hb : ∀ t ∈ Prod.snd '' S, BddAbove ((fun x => f (x, t)) '' sectionAt S t)) :
    SupermodularOn (partialSup f S) (Prod.snd '' S) :=
  theorem_2_7_6_isLUB hS hf fun t ht => partialSup_isLUB ht (hb t ht)

/-- **Theorem 2.7.6** (Topkis, p. 70) with attained maxima. -/
theorem theorem_2_7_6_max {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SupermodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsGreatest ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    SupermodularOn g (Prod.snd '' S) :=
  theorem_2_7_6_isLUB hS hf fun t ht => (hg t ht).isLUB

/-- **Theorem 2.7.6** (Topkis, p. 70) with finite sections: the maxima are attained and the maximum
is supermodular. -/
theorem theorem_2_7_6_finite {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SupermodularOn f S)
    (hfin : ∀ t ∈ Prod.snd '' S, (sectionAt S t).Finite) :
    SupermodularOn (partialSup f S) (Prod.snd '' S) ∧ ∀ t ∈ Prod.snd '' S,
      ∃ x ∈ sectionAt S t, f (x, t) = partialSup f S t :=
  ⟨theorem_2_7_6 hS hf fun t ht => ((hfin t ht).image _).bddAbove, fun t ht =>
    ((preservation_section_nonempty ht).image _).csSup_mem ((hfin t ht).image _)⟩

/-- **Theorem 2.7.6** (Topkis, p. 70) with a feasible set `X` that does not depend on the parameter:
if `f (x, t)` is supermodular on `X × D` for sublattices `X` and `D`, `X` is nonempty and `f` is
bounded above in `x` for each `t`, then the supremum over `X` is supermodular in `t` on `D`. -/
theorem theorem_2_7_6_prod {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ} {X : Set α}
    {D : Set τ} (hX : IsSublattice X) (hD : IsSublattice D) (hne : X.Nonempty)
    (hf : SupermodularOn f (X ×ˢ D)) (hb : ∀ t ∈ D, BddAbove ((fun x => f (x, t)) '' X)) :
    SupermodularOn (fun t => sSup ((fun x => f (x, t)) '' X)) D := by
  have hS : IsSublattice (X ×ˢ D) :=
    ⟨fun a ha b hb => ⟨hX.supClosed ha.1 hb.1, hD.supClosed ha.2 hb.2⟩,
      fun a ha b hb => ⟨hX.infClosed ha.1 hb.1, hD.infClosed ha.2 hb.2⟩⟩
  have h := theorem_2_7_6_isLUB hS hf (g := fun t => sSup ((fun x => f (x, t)) '' X)) (by
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    have hsec : sectionAt (X ×ˢ D) t = X := Set.ext fun y => ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    rw [hsec]
    exact isLUB_csSup (hne.image _) (hb t ht))
  rwa [Set.snd_image_prod hne] at h

/-- **Theorem 2.7.6** (Topkis, p. 70) for a finite feasible set given as a `Finset`. -/
theorem theorem_2_7_6_finset {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {X : Finset α} {D : Set τ} (hX : IsSublattice (X : Set α)) (hD : IsSublattice D)
    (hne : X.Nonempty) (hf : SupermodularOn f ((X : Set α) ×ˢ D)) :
    SupermodularOn (fun t => X.sup' hne fun x => f (x, t)) D := by
  have h := theorem_2_7_6_prod hX hD hne hf fun t _ => (X.finite_toSet.image _).bddAbove
  simpa only [Finset.sup'_eq_csSup_image] using h

/-! ### Theorem 2.7.7 -/

/-- **Theorem 2.7.7** (Topkis, p. 71): if `f (x, t)` is strictly supermodular on a sublattice `S` of
`α × τ` and `g t` is its attained maximum over the section of `S` at `t`, for each `t` in the
projection of `S`, then `g` is strictly supermodular on the projection. -/
theorem theorem_2_7_7 {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ} {S : Set (α × τ)}
    (hS : IsSublattice S) (hf : StrictSupermodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsGreatest ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    StrictSupermodularOn g (Prod.snd '' S) :=
  preservation_map_strict hS hf (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun t ht => by
    rw [preservation_image_section]
    exact hg t ht

/-- **Theorem 2.7.7** (Topkis, p. 71) for the function `partialSup`. The maximum is attained when
some point of the section is a maximizer. -/
theorem theorem_2_7_7_partialSup {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : StrictSupermodularOn f S)
    (hg : ∀ t ∈ Prod.snd '' S, (argmaxOn (fun x => f (x, t)) (sectionAt S t)).Nonempty) :
    StrictSupermodularOn (partialSup f S) (Prod.snd '' S) :=
  theorem_2_7_7 hS hf fun t ht => by
    obtain ⟨x, hx, hmax⟩ := hg t ht
    have h : IsGreatest ((fun x => f (x, t)) '' sectionAt S t) (f (x, t)) :=
      ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
    rwa [partialSup_eq_of_isGreatest h]

/-! ### Minimizing a submodular function -/

/-- **Theorem 2.7.6** (Topkis, p. 70), dual version: if `f (x, t)` is submodular on a sublattice `S`
of `α × τ` and `g t` is its greatest lower bound over the section of `S` at `t`, then `g` is
submodular on the projection of `S`. -/
theorem theorem_2_7_6_min_isGLB {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SubmodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsGLB ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    SubmodularOn g (Prod.snd '' S) :=
  theorem_2_7_6_isLUB hS hf fun t ht => by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg ((hg t ht).1 ⟨x, hx, rfl⟩)
    · refine neg_le.1 ((hg t ht).2 ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le.1 (hb ⟨x, hx, rfl⟩)

/-- **Theorem 2.7.6** (Topkis, p. 70), dual version: the finite infimum of a submodular function
`f (x, t)` over the sections of a sublattice is submodular in `t` on the projection. -/
theorem theorem_2_7_6_min {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : SubmodularOn f S)
    (hb : ∀ t ∈ Prod.snd '' S, BddBelow ((fun x => f (x, t)) '' sectionAt S t)) :
    SubmodularOn (partialInf f S) (Prod.snd '' S) :=
  theorem_2_7_6_min_isGLB hS hf fun t ht => partialInf_isGLB ht (hb t ht)

/-- **Theorem 2.7.7** (Topkis, p. 71), dual version: the attained minimum of a strictly submodular
function `f (x, t)` over the sections of a sublattice is strictly submodular in `t`. -/
theorem theorem_2_7_7_min {α τ : Type*} [Lattice α] [Lattice τ] {f : α × τ → ℝ}
    {S : Set (α × τ)} (hS : IsSublattice S) (hf : StrictSubmodularOn f S) {g : τ → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsLeast ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    StrictSubmodularOn g (Prod.snd '' S) :=
  theorem_2_7_7 hS hf fun t ht => by
    obtain ⟨x, hx, hxg⟩ := (hg t ht).1
    refine ⟨⟨x, hx, congrArg Neg.neg hxg⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg ((hg t ht).2 ⟨y, hy, rfl⟩)

/-! ### The analogous property of concave functions -/

/-- **Concavity under maximization** (Dantzig; Topkis, p. 70): if `f (x, t)` is concave on a convex
set `S` and `g t` is its finite supremum over the section of `S` at `t`, then `g` is concave on the
projection of `S`. -/
theorem claim_2_7_concave_partialSup {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E × F → ℝ} {S : Set (E × F)} (hf : ConcaveOn ℝ S f)
    {g : F → ℝ}
    (hg : ∀ t ∈ Prod.snd '' S, IsLUB ((fun x => f (x, t)) '' sectionAt S t) (g t)) :
    ConcaveOn ℝ (Prod.snd '' S) g := by
  refine ⟨hf.1.linear_image (LinearMap.snd ℝ E F), fun s hs t ht a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have key : ∀ x ∈ sectionAt S s, ∀ y ∈ sectionAt S t,
      a * f (x, s) + b * f (y, t) ≤ g (a • s + b • t) := by
    intro x hx y hy
    have h1 := hf.1 hx hy ha hb hab
    exact (hf.2 hx hy ha hb hab).trans ((hg _ ⟨_, h1, rfl⟩).1 ⟨a • x + b • y, h1, rfl⟩)
  have scale : ∀ (c : ℝ) (u : F) (C : ℝ), 0 ≤ c → u ∈ Prod.snd '' S →
      (∀ x ∈ sectionAt S u, c * f (x, u) ≤ C) → c * g u ≤ C := by
    intro c u C hc hu h
    rcases hc.eq_or_lt with rfl | hc
    · obtain ⟨x, hx⟩ := preservation_section_nonempty hu
      simpa using h x hx
    · rw [← le_div_iff₀' hc]
      refine (hg u hu).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (le_div_iff₀' hc).2 (h x hx)
  have h1 : ∀ x ∈ sectionAt S s, a * f (x, s) ≤ g (a • s + b • t) - b * g t := fun x hx => by
    have := scale b t (g (a • s + b • t) - a * f (x, s)) hb ht fun y hy => by
      linarith [key x hx y hy]
    linarith
  linarith [scale a s _ ha hs h1]

end Topkis.SupermodularFunctions
