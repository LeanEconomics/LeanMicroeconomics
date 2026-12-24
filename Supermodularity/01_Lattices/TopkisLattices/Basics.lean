/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Order.SupClosed

/-!
# Orders on sets, sections and subcomplete sublattices

The definitions that the whole book uses (Topkis, *Supermodularity and Complementarity*,
Sections 2.2-2.4): the induced set order and its weak version (pp. 32, 38), increasing
correspondences (p. 33), sections and projections (p. 16), and subcomplete sublattices (p. 29).
Sublattices are Mathlib's `IsSublattice`, a predicate on sets.

The book's induced set order compares nonempty sublattices only. `InducedLE` is the bare
relation: it holds vacuously when one of the sets is empty, and `InducedLE S S` says that `S` is
a sublattice. An increasing correspondence is therefore stated on a set `D` of parameters
(`IncreasingCorrOn`), and nonemptiness is an explicit hypothesis wherever it is needed.
-/

namespace Topkis.Lattices

/-- The **induced set order** (Topkis, p. 32): `S ⊑ T` when `a ∈ S` and `b ∈ T` imply
`a ⊓ b ∈ S` and `a ⊔ b ∈ T`. -/
def InducedLE {α : Type*} [Lattice α] (S T : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ T → a ⊓ b ∈ S ∧ a ⊔ b ∈ T

/-- The **weak induced set order** (Topkis, p. 38): every element of `S` lies below some element
of `T`, and every element of `T` lies above some element of `S`. -/
def WeakInducedLE {α : Type*} [Preorder α] (S T : Set α) : Prop :=
  (∀ a ∈ S, ∃ b ∈ T, a ≤ b) ∧ ∀ b ∈ T, ∃ a ∈ S, a ≤ b

/-- The correspondence `S` is **increasing** on the set `D` of parameters (Topkis, p. 33). Taking
equal parameters, every value on `D` is a sublattice. -/
def IncreasingCorrOn {α τ : Type*} [Lattice α] [Preorder τ] (S : τ → Set α) (D : Set τ) : Prop :=
  ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s ≤ t → InducedLE (S s) (S t)

/-- The correspondence `S` is **decreasing** on the set `D` of parameters (Topkis, p. 33). -/
def DecreasingCorrOn {α τ : Type*} [Lattice α] [Preorder τ] (S : τ → Set α) (D : Set τ) : Prop :=
  ∀ ⦃s⦄, s ∈ D → ∀ ⦃t⦄, t ∈ D → s ≤ t → InducedLE (S t) (S s)

/-- The **section** of `S ⊆ α × τ` at `t` (Topkis, p. 16). -/
def sectionAt {α τ : Type*} (S : Set (α × τ)) (t : τ) : Set α := {x | (x, t) ∈ S}

/-- A **subcomplete sublattice** (Topkis, p. 29): a sublattice that contains the least upper bound
and the greatest lower bound, taken in the whole lattice, of each of its nonempty subsets. -/
structure IsSubcomplete {α : Type*} [Lattice α] (S : Set α) : Prop where
  isSublattice : IsSublattice S
  exists_isLUB : ∀ A ⊆ S, A.Nonempty → ∃ s ∈ S, IsLUB A s
  exists_isGLB : ∀ A ⊆ S, A.Nonempty → ∃ s ∈ S, IsGLB A s

/-- `InducedLE S S` says exactly that `S` is a sublattice (Topkis, p. 33). -/
theorem inducedLE_self_iff {α : Type*} [Lattice α] {S : Set α} :
    InducedLE S S ↔ IsSublattice S :=
  ⟨fun h => ⟨fun _ ha _ hb => (h ha hb).2, fun _ ha _ hb => (h ha hb).1⟩,
    fun h _ ha _ hb => ⟨h.infClosed ha hb, h.supClosed ha hb⟩⟩

/-- Every value of an increasing correspondence is a sublattice. -/
theorem IncreasingCorrOn.isSublattice {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) {t : τ} (ht : t ∈ D) : IsSublattice (S t) :=
  inducedLE_self_iff.1 (h ht ht le_rfl)

/-- Membership in a section. -/
theorem mem_sectionAt {α τ : Type*} {S : Set (α × τ)} {x : α} {t : τ} :
    x ∈ sectionAt S t ↔ (x, t) ∈ S := Iff.rfl

end Topkis.Lattices
