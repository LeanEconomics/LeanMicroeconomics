/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisMatchingFirm.MatchingOptimal
import TopkisSupermodularFunctions.Preservation

/-!
# Matching with operational decisions within the firms

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 101-102. After workers with
qualities `x` are assigned to firm `j`, the firm chooses an operational decision `z` in a set
`Sx x j` to maximize `g z x j`. The maximum `f x j` is the profit function of the matching problem.

* `IsOperationalProfit`: equation (3.2.4); each maximization problem has an optimal solution, as the
  book assumes.
* `operationalSet`: the set `S` of all `(z, x, j)`.
* `theorem_3_2_6_a`, `theorem_3_2_6_b`, `theorem_3_2_6_c`: `S` a sublattice, `g` supermodular.
* `theorem_3_2_7_a`, `theorem_3_2_7_b`, `theorem_3_2_7_c`: `g` strictly supermodular.

The operational decisions are in a general lattice; in the book this is `ℝᵏ`, here `Fin k → ℝ`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Equation (3.2.4) (Topkis, p. 101): `f x j` is the attained maximum of `g z x j` over the
operational decisions `z` in `Sx x j`, for all available `x` and all firms `j`. -/
def IsOperationalProfit {ι α : Type*} {m : ℕ} (X : ι → Multiset ℝ)
    (Sx : (ι → ℝ) → Fin m → Set α) (g : α → (ι → ℝ) → Fin m → ℝ) (f : (ι → ℝ) → Fin m → ℝ) :
    Prop :=
  ∀ x ∈ qualityBox X, ∀ j, IsGreatest ((fun z => g z x j) '' Sx x j) (f x j)

/-- The set `S` of all `(z, x, j)` with `x` available and `z` in `Sx x j` (Topkis, p. 101). -/
def operationalSet {ι α : Type*} {m : ℕ} (X : ι → Multiset ℝ) (Sx : (ι → ℝ) → Fin m → Set α) :
    Set (α × (ι → ℝ) × Fin m) :=
  {p | p.2.1 ∈ qualityBox X ∧ p.1 ∈ Sx p.2.1 p.2.2}

/-- The optimal operational decisions of firm `j` with the workers `x`. -/
def operationalDecisions {ι α : Type*} {m : ℕ} (Sx : (ι → ℝ) → Fin m → Set α)
    (g : α → (ι → ℝ) → Fin m → ℝ) (x : ι → ℝ) (j : Fin m) : Set α :=
  argmaxOn (fun z => g z x j) (Sx x j)

/-- If each problem has an optimal solution, there is a profit function that satisfies (3.2.4). -/
theorem operationalProfit_exists {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ}
    (h : ∀ x ∈ qualityBox X, ∀ j, (operationalDecisions Sx g x j).Nonempty) :
    ∃ f, IsOperationalProfit X Sx g f := by
  classical
  choose z hz using h
  refine ⟨fun x j => if hx : x ∈ qualityBox X then g (z x hx j) x j else 0, fun x hx j => ?_⟩
  simp only [hx, ↓reduceDIte]
  refine ⟨⟨_, (hz x hx j).1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hz x hx j).2 y hy

/-- The section of `S` at `(x, j)` is the set of operational decisions of firm `j` with the
workers `x`. -/
theorem sectionAt_operationalSet {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    (Sx : (ι → ℝ) → Fin m → Set α) {x : ι → ℝ} (hx : x ∈ qualityBox X) (j : Fin m) :
    sectionAt (operationalSet X Sx) (x, j) = Sx x j := by
  ext z
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- The projection of `S` on the pairs `(x, j)`. -/
theorem snd_image_operationalSet {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) :
    Prod.snd '' operationalSet X Sx = qualityBox X ×ˢ Set.univ := by
  ext ⟨x, j⟩
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hp.1, trivial⟩
  · rintro ⟨hx, _⟩
    obtain ⟨z, hz, _⟩ := (hg x hx j).1
    exact ⟨(z, x, j), ⟨hx, hz⟩, rfl⟩

/-- The maxima over the sections of `S`. -/
theorem isGreatest_operationalSet {ι α : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) :
    ∀ t ∈ Prod.snd '' operationalSet X Sx, IsGreatest ((fun z => g z t.1 t.2) ''
      sectionAt (operationalSet X Sx) t) (f t.1 t.2) := by
  rintro ⟨x, j⟩ ht
  rw [snd_image_operationalSet hg] at ht
  rw [sectionAt_operationalSet Sx ht.1 j]
  exact hg x ht.1 j

/-- **Theorem 3.2.6(a)** (Topkis, p. 102). If `S` is a sublattice and `g z x j` is supermodular in
`(z, x, j)` on `S`, the profit function `f x j` is supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}`. -/
theorem theorem_3_2_6_a {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : SupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx)) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  rw [← snd_image_operationalSet hg]
  exact theorem_2_7_6_max hS hgs (isGreatest_operationalSet hg)

/-- **Theorem 3.2.6(b)** (Topkis, p. 102). Under the hypotheses of part (a) there is an increasing
optimal matching. -/
theorem theorem_3_2_6_b {ι α : Type*} [Finite ι] [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hX : ∀ i, m ≤ (X i).card) (hg : IsOperationalProfit X Sx g f)
    (hS : IsSublattice (operationalSet X Sx))
    (hgs : SupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx)) :
    ∃ x ∈ optimalMatchings X f, IsIncreasingMatching X x :=
  theorem_3_2_3 hX (theorem_3_2_6_a hg hS hgs)

/-- **Theorem 3.2.6(c)** (Topkis, p. 102). Under the hypotheses of part (a), for each increasing
matching `x` the set of optimal operational decisions of firm `j` with the workers `x j` is
increasing in `j` for the induced set order. -/
theorem theorem_3_2_6_c {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ}
    (hS : IsSublattice (operationalSet X Sx))
    (hgs : SupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx))
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) :
    IncreasingCorrOn (fun j => operationalDecisions Sx g (x j) j) Set.univ := by
  intro s _ t _ hst a ha b hb
  have h1 : ∀ j, optimalSolutions (fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2)
      (sectionAt (operationalSet X Sx)) (x j, j) = operationalDecisions Sx g (x j) j := fun j => by
    rw [optimalSolutions, sectionAt_operationalSet Sx (hx.1.mem_box j) j, operationalDecisions]
  have h2 := theorem_2_8_2 (f := fun z (p : (ι → ℝ) × Fin m) => g z p.1 p.2) hS hgs
    (s := (x s, s)) ⟨a, (h1 s).symm ▸ ha⟩ (t := (x t, t)) ⟨b, (h1 t).symm ▸ hb⟩
    (Prod.mk_le_mk.2 ⟨hx.2 hst, hst⟩)
  rw [h1 s, h1 t] at h2
  exact h2 ha hb

/-- **Theorem 3.2.7(a)** (Topkis, p. 102). If `S` is a sublattice and `g z x j` is strictly
supermodular in `(z, x, j)` on `S`, the profit function `f x j` is strictly supermodular in `(x, j)`
on `(×ᵢ Xᵢ) × {1, …, m}`. -/
theorem theorem_3_2_7_a {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : StrictSupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx)) :
    StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  rw [← snd_image_operationalSet hg]
  exact theorem_2_7_7 hS hgs (isGreatest_operationalSet hg)

/-- **Theorem 3.2.7(b)** (Topkis, p. 102). Under the hypotheses of part (a) every optimal matching
is increasing. -/
theorem theorem_3_2_7_b {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : StrictSupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) : IsIncreasingMatching X x :=
  theorem_3_2_5 (theorem_3_2_7_a hg hS hgs) hx

/-- **Theorem 3.2.7(c)** (Topkis, p. 102). Under the hypotheses of part (a), for each optimal
matching `x` the set of optimal operational decisions of firm `j` with the workers `x j` is
increasing in `j` for the induced set order. -/
theorem theorem_3_2_7_c {ι α : Type*} [Lattice α] {m : ℕ} {X : ι → Multiset ℝ}
    {Sx : (ι → ℝ) → Fin m → Set α} {g : α → (ι → ℝ) → Fin m → ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hg : IsOperationalProfit X Sx g f) (hS : IsSublattice (operationalSet X Sx))
    (hgs : StrictSupermodularOn (fun p : α × (ι → ℝ) × Fin m => g p.1 p.2.1 p.2.2)
      (operationalSet X Sx))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) :
    IncreasingCorrOn (fun j => operationalDecisions Sx g (x j) j) Set.univ :=
  theorem_3_2_6_c hS hgs.supermodularOn (theorem_3_2_7_b hg hS hgs hx)

end Topkis.MatchingFirm
