import Mathlib.Order.SupClosed
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Partially ordered sets and increasing functions

Topkis, *Supermodularity and Complementarity*, Section 2.2.1, pp. 11-13 and 15-16: the dual
order, covers, chains, Examples 2.2.1 and 2.2.2, greatest and maximal elements, increasing
functions, and increasing sets.

A partially ordered set is a type with Mathlib's `PartialOrder`, its dual is `Xᵒᵈ`, "covers" is
`⋖`, increasing and decreasing are `Monotone` and `Antitone`, and an increasing set is an
`IsUpperSet`. The theorems below state that these agree with the definitions of the book.
-/

namespace Topkis.Lattices

/-! ### Relations, duals, covers and chains -/

/-- **The strict order** (Topkis, p. 11): `x < y` means `x ≤ y` and `x ≠ y`. -/
theorem claim_2_2_lt_iff {X : Type*} [PartialOrder X] (x y : X) : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne

/-- **The dual** (Topkis, p. 11): the reversed relation is again reflexive, antisymmetric and
transitive, and it is the order of `Xᵒᵈ`. -/
theorem claim_2_2_dual {X : Type*} [PartialOrder X] :
    (∀ x : X, x ≥ x) ∧ (∀ x y : X, x ≥ y → y ≥ x → x = y) ∧
      (∀ x y z : X, x ≥ y → y ≥ z → x ≥ z) ∧
      ∀ x y : X, OrderDual.toDual x ≤ OrderDual.toDual y ↔ y ≤ x :=
  ⟨fun _ => le_rfl, fun _ _ h h' => le_antisymm h' h, fun _ _ _ h h' => le_trans h' h,
    fun _ _ => Iff.rfl⟩

/-- **Covers** (Topkis, p. 11): `y` covers `x` when `x < y` and nothing lies strictly between. -/
theorem claim_2_2_covers_iff {X : Type*} [PartialOrder X] (x y : X) :
    x ⋖ y ↔ x < y ∧ ¬∃ z, x < z ∧ z < y :=
  ⟨fun h => ⟨h.1, fun ⟨_, hz⟩ => h.2 hz.1 hz.2⟩, fun h => ⟨h.1, fun z hz hz' => h.2 ⟨z, hz, hz'⟩⟩⟩

/-- **Chains** (Topkis, p. 11): the order of `X` is total exactly when `X` contains no unordered
pair of elements. -/
theorem claim_2_2_chain_iff {X : Type*} [PartialOrder X] :
    (∀ x y : X, x ≤ y ∨ y ≤ x) ↔ ¬∃ x y : X, ¬x ≤ y ∧ ¬y ≤ x := by
  push Not
  exact forall₂_congr fun x y => or_iff_not_imp_left

/-! ### Example 2.2.1 -/

/-- **Example 2.2.1(a)** (Topkis, p. 12): the real line is a partially ordered set. -/
theorem example_2_2_1_a : (∀ x : ℝ, x ≤ x) ∧ (∀ x y : ℝ, x ≤ y → y ≤ x → x = y) ∧
    ∀ x y z : ℝ, x ≤ y → y ≤ z → x ≤ z :=
  ⟨fun _ => le_rfl, fun _ _ => le_antisymm, fun _ _ _ => le_trans⟩

/-- **Example 2.2.1(c)** (Topkis, p. 12): the componentwise relation on a direct product of
partially ordered sets is a partial order, and it is the order of the product type. -/
theorem example_2_2_1_c {A : Type*} {X : A → Type*} [∀ a, PartialOrder (X a)] :
    (∀ x y : ∀ a, X a, x ≤ y ↔ ∀ a, x a ≤ y a) ∧ (∀ x : ∀ a, X a, ∀ a, x a ≤ x a) ∧
      (∀ x y : ∀ a, X a, (∀ a, x a ≤ y a) → (∀ a, y a ≤ x a) → x = y) ∧
      ∀ x y z : ∀ a, X a, (∀ a, x a ≤ y a) → (∀ a, y a ≤ z a) → ∀ a, x a ≤ z a :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => le_rfl, fun _ _ h h' => funext fun a => (h a).antisymm (h' a),
    fun _ _ _ h h' a => (h a).trans (h' a)⟩

/-- **Example 2.2.1(b)** (Topkis, p. 12): `ℝⁿ` with the componentwise order is a partially ordered
set. This is the special case of part (c) in which every factor is the real line. -/
theorem example_2_2_1_b (n : ℕ) :
    (∀ x y : Fin n → ℝ, x ≤ y ↔ ∀ i, x i ≤ y i) ∧ (∀ x : Fin n → ℝ, x ≤ x) ∧
      (∀ x y : Fin n → ℝ, x ≤ y → y ≤ x → x = y) ∧
      ∀ x y z : Fin n → ℝ, x ≤ y → y ≤ z → x ≤ z :=
  example_2_2_1_c

/-- The **indicator vector** of a set (Topkis, p. 12), with values in `{0, 1}`. -/
noncomputable def indicatorVector {X : Type*} (S : Set X) : X → Fin 2 :=
  open Classical in fun x => if x ∈ S then 1 else 0

/-- **Example 2.2.1(d)** (Topkis, p. 12): the power set ordered by inclusion is a partially ordered
set. Passing to indicator vectors is a one-to-one correspondence of the subsets of `X` with the
direct product of copies of `{0, 1}`, and `S ⊆ T` holds exactly when the indicator vectors are
ordered. -/
theorem example_2_2_1_d {X : Type*} :
    ((∀ S : Set X, S ⊆ S) ∧ (∀ S T : Set X, S ⊆ T → T ⊆ S → S = T) ∧
      ∀ S T U : Set X, S ⊆ T → T ⊆ U → S ⊆ U) ∧
    (∀ S T : Set X, S ⊆ T ↔ indicatorVector S ≤ indicatorVector T) ∧
    Function.Bijective (indicatorVector : Set X → X → Fin 2) := by
  classical
  have key : ∀ S T : Set X, S ⊆ T ↔ indicatorVector S ≤ indicatorVector T := by
    intro S T
    refine forall_congr' fun x => ?_
    by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp [indicatorVector, hS, hT]
  refine ⟨⟨fun _ => subset_rfl, fun _ _ => Set.Subset.antisymm, fun _ _ _ => Set.Subset.trans⟩,
    key, fun S T h => ?_, fun v => ⟨{x | v x = 1}, funext fun x => ?_⟩⟩
  · exact ((key S T).2 h.le).antisymm ((key T S).2 h.ge)
  · rcases (by omega : v x = 0 ∨ v x = 1) with h | h <;> simp [indicatorVector, h]

/-- The **lexicographic relation** on `ℝⁿ` (Topkis, p. 12). -/
def LexLE {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  x = y ∨ ∃ i, (∀ j < i, x j = y j) ∧ x i < y i

/-- The lexicographic relation of the book is the order of Mathlib's `Lex (Fin n → ℝ)`. -/
theorem lexLE_iff_toLex_le {n : ℕ} (x y : Fin n → ℝ) : LexLE x y ↔ toLex x ≤ toLex y := by
  rw [le_iff_eq_or_lt]
  exact Iff.rfl

/-- **Example 2.2.1(e)** (Topkis, p. 12): `ℝⁿ` with the lexicographic relation is a partially
ordered set, and it is a chain. -/
theorem example_2_2_1_e {n : ℕ} : (∀ x : Fin n → ℝ, LexLE x x) ∧
    (∀ x y : Fin n → ℝ, LexLE x y → LexLE y x → x = y) ∧
    (∀ x y z : Fin n → ℝ, LexLE x y → LexLE y z → LexLE x z) ∧
    ∀ x y : Fin n → ℝ, LexLE x y ∨ LexLE y x := by
  simp only [lexLE_iff_toLex_le]
  exact ⟨fun _ => le_rfl, fun _ _ h h' => toLex.injective (le_antisymm h h'),
    fun _ _ _ => le_trans, fun _ _ => le_total _ _⟩

/-! ### Greatest and maximal elements -/

/-- **Maximal elements** (Topkis, p. 13): `x` is a maximal element of `S` when it is in `S` and no
element of `S` is strictly above it; dually for a minimal element. -/
theorem claim_2_2_maximal_iff {X : Type*} [PartialOrder X] (S : Set X) (x : X) :
    (Maximal (· ∈ S) x ↔ x ∈ S ∧ ¬∃ y ∈ S, x < y) ∧
      (Minimal (· ∈ S) x ↔ x ∈ S ∧ ¬∃ y ∈ S, y < x) := by
  constructor
  · rw [maximal_iff_forall_gt]
    exact and_congr_right fun _ =>
      ⟨fun h ⟨y, hy, hxy⟩ => h hxy hy, fun h y hxy hy => h ⟨y, hy, hxy⟩⟩
  · rw [minimal_iff_forall_lt]
    exact and_congr_right fun _ =>
      ⟨fun h ⟨y, hy, hxy⟩ => h hxy hy, fun h y hxy hy => h ⟨y, hy, hxy⟩⟩

/-- **Greatest elements are maximal** (Topkis, p. 13), and least elements are minimal. -/
theorem claim_2_2_greatest_maximal {X : Type*} [PartialOrder X] {S : Set X} {x : X} :
    (IsGreatest S x → Maximal (· ∈ S) x) ∧ (IsLeast S x → Minimal (· ∈ S) x) :=
  ⟨fun h => h.maximal, fun h => h.minimal⟩

/-- **At most one greatest element** (Topkis, p. 13), and at most one least element. -/
theorem claim_2_2_greatest_unique {X : Type*} [PartialOrder X] {S : Set X} {x y : X} :
    (IsGreatest S x → IsGreatest S y → x = y) ∧ (IsLeast S x → IsLeast S y → x = y) :=
  ⟨fun h h' => h.unique h', fun h h' => h.unique h'⟩

/-- **Any number of maximal elements** (Topkis, p. 13): for each `n` there is a set in a partially
ordered set with exactly `n` elements, all of them both maximal and minimal. -/
theorem claim_2_2_any_number_of_maximal (n : ℕ) : ∃ S : Set (Set (Fin n)), S.ncard = n ∧
    {s | Maximal (· ∈ S) s} = S ∧ {s | Minimal (· ∈ S) s} = S := by
  refine ⟨Set.range fun i => {i}, ?_, ?_, ?_⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ Set.singleton_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine Set.ext fun s => ⟨fun h => h.prop, ?_⟩
    rintro ⟨i, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩ h
    exact (Set.singleton_subset_singleton.1 h ▸ le_rfl)
  · refine Set.ext fun s => ⟨fun h => h.prop, ?_⟩
    rintro ⟨i, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩ h
    exact (Set.singleton_subset_singleton.1 h ▸ le_rfl)

/-- **Distinct maximal elements are unordered** (Topkis, p. 13), and so are distinct minimal
elements. -/
theorem claim_2_2_maximal_unordered {X : Type*} [PartialOrder X] {S : Set X} {x y : X}
    (hne : x ≠ y) :
    (Maximal (· ∈ S) x → Maximal (· ∈ S) y → ¬x ≤ y ∧ ¬y ≤ x) ∧
      (Minimal (· ∈ S) x → Minimal (· ∈ S) y → ¬x ≤ y ∧ ¬y ≤ x) :=
  ⟨fun hx hy => ⟨fun h => hne (hx.eq_of_le hy.prop h), fun h => hne (hy.eq_of_le hx.prop h).symm⟩,
    fun hx hy => ⟨fun h => hne (hy.eq_of_ge hx.prop h).symm, fun h => hne (hx.eq_of_ge hy.prop h)⟩⟩

/-- **Finite partially ordered sets** (Topkis, p. 16): a nonempty finite partially ordered set has
a maximal element and a minimal element. -/
theorem claim_2_2_finite_maximal {X : Type*} [PartialOrder X] {S : Set X} (hS : S.Finite)
    (hne : S.Nonempty) : (∃ x, Maximal (· ∈ S) x) ∧ ∃ x, Minimal (· ∈ S) x :=
  ⟨hS.exists_maximal hne, hS.exists_minimal hne⟩

/-- **Example 2.2.2** (Topkis, p. 13): the supremum depends on the underlying set. In `ℝ` the
supremum of `[0, 1)` is `1`; in `[0, 1) ∪ {2}` it is `2`. -/
theorem example_2_2_2 : IsLUB (Set.Ico (0 : ℝ) 1) 1 ∧
    IsLUB {y : ↥(Set.Ico (0 : ℝ) 1 ∪ {2}) | (y : ℝ) ∈ Set.Ico (0 : ℝ) 1} ⟨2, Or.inr rfl⟩ ∧
    (1 : ℝ) ≠ 2 := by
  refine ⟨isLUB_Ico one_pos, ⟨fun y hy => ?_, ?_⟩, by norm_num⟩
  · exact Subtype.coe_le_coe.1 (by linarith [hy.2] : (y : ℝ) ≤ 2)
  · rintro ⟨u, hu⟩ hub
    rcases hu with hu | rfl
    · exfalso
      have h := hub (a := ⟨(u + 1) / 2, Or.inl ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h' : (u + 1) / 2 ≤ u := h
      linarith [hu.2]
    · exact le_rfl

/-! ### Increasing functions and increasing sets -/

/-- **Increasing functions** (Topkis, p. 15): `Monotone`, `Antitone`, `StrictMono` and `StrictAnti`
are the book's increasing, decreasing, strictly increasing and strictly decreasing functions, and
constant functions are both increasing and decreasing. -/
theorem claim_2_2_increasing {X Y : Type*} [PartialOrder X] [PartialOrder Y] (f : X → Y) :
    (Monotone f ↔ ∀ x y, x ≤ y → f x ≤ f y) ∧ (Antitone f ↔ ∀ x y, x ≤ y → f y ≤ f x) ∧
      (StrictMono f ↔ ∀ x y, x < y → f x < f y) ∧ (StrictAnti f ↔ ∀ x y, x < y → f y < f x) ∧
      ∀ c : Y, Monotone (fun _ : X => c) ∧ Antitone (fun _ : X => c) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ => ⟨monotone_const, antitone_const⟩⟩

/-- **"Nondecreasing" is weaker than "increasing"** (Topkis, p. 15): the function on `{0, 1}` with
values `(1, 2)` and `(2, 1)` never strictly decreases, but it is not increasing (nor decreasing). -/
theorem claim_2_2_nondecreasing_not_increasing :
    let f : Fin 2 → ℝ × ℝ := ![(1, 2), (2, 1)]
    (∀ x y, x < y → ¬f y < f x) ∧ ¬Monotone f ∧ ¬Antitone f := by
  intro f
  have h0 : f 0 = (1, 2) := rfl
  have h1 : f 1 = (2, 1) := rfl
  have h01 : ¬f 0 ≤ f 1 := by rw [h0, h1, Prod.mk_le_mk]; norm_num
  have h10 : ¬f 1 ≤ f 0 := by rw [h0, h1, Prod.mk_le_mk]; norm_num
  refine ⟨fun x y hxy hlt => ?_, fun h => h01 (h zero_le_one), fun h => h10 (h zero_le_one)⟩
  have hx : x = 0 := by omega
  have hy : y = 1 := by omega
  exact h10 (hx ▸ hy ▸ hlt.le)

/-- **Increasing sets** (Topkis, p. 15): `S` is an increasing set when `[x, ∞) ⊆ S` for each `x` in
`S`; this is Mathlib's `IsUpperSet`. -/
theorem claim_2_2_increasing_set_iff {X : Type*} [PartialOrder X] (S : Set X) :
    IsUpperSet S ↔ ∀ x ∈ S, Set.Ici x ⊆ S :=
  ⟨fun h _ hx _ hy => h hy hx, fun h _ _ hxy hx => h _ hx hxy⟩

/-- **Increasing sets through indicator functions** (Topkis, p. 15): `S` is an increasing set
exactly when the indicator function of `S ∩ [x, ∞)` is increasing for each `x` in `S`. -/
theorem claim_2_2_increasing_set_indicator {X : Type*} [PartialOrder X] (S : Set X) :
    IsUpperSet S ↔
      ∀ x ∈ S, Monotone ((S ∩ Set.Ici x).indicator (fun _ => (1 : ℝ))) := by
  classical
  constructor
  · intro h x _ y z hyz
    by_cases hy : y ∈ S ∩ Set.Ici x
    · have hz : z ∈ S ∩ Set.Ici x := ⟨h hyz hy.1, le_trans hy.2 hyz⟩
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hz, le_refl]
    · rw [Set.indicator_of_notMem hy]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
  · intro h x y hxy hx
    by_contra hy
    have h1 := h x hx hxy
    have hxS : x ∈ S ∩ Set.Ici x := ⟨hx, le_rfl⟩
    have hyS : y ∉ S ∩ Set.Ici x := fun h' => hy h'.1
    rw [Set.indicator_of_mem hxS, Set.indicator_of_notMem hyS] at h1
    linarith

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lattices and sublattices

Topkis, *Supermodularity and Complementarity*, Section 2.2.1, pp. 13-17: Examples 2.2.3-2.2.6,
Lemmas 2.2.1-2.2.3, and the claims in the text about sublattices, closures, greatest elements,
closed intervals, sections, projections and the parallel facts for convex sets.

A sublattice is a set with Mathlib's `IsSublattice`; as in the book the empty set is one. The
projection of `S ⊆ X × T` on `T` is written as the image `Prod.snd '' S`, which is the book's set
of all `t` with a nonempty section (`claim_2_2_projection_eq`). For a product `∀ i, X i` the
projections are the images under evaluation at one or two indices.
-/

namespace Topkis.Lattices

/-! ### Example 2.2.3: lattices -/

/-- **Example 2.2.3(a)** (Topkis, p. 13): on the real line the join of two numbers is their maximum
and the meet is their minimum. -/
theorem example_2_2_3_a (x y : ℝ) : IsLUB {x, y} (max x y) ∧ IsGLB {x, y} (min x y) :=
  ⟨isLUB_pair, isGLB_pair⟩

/-- **Example 2.2.3(b)** (Topkis, p. 13): any chain is a lattice. In a totally ordered set each pair
of elements has a least upper bound and a greatest lower bound, one of the two elements. -/
theorem example_2_2_3_b {X : Type*} [PartialOrder X] (htot : ∀ x y : X, x ≤ y ∨ y ≤ x) (x y : X) :
    (∃ z ∈ ({x, y} : Set X), IsLUB {x, y} z) ∧ ∃ z ∈ ({x, y} : Set X), IsGLB {x, y} z := by
  rcases htot x y with h | h
  · refine ⟨⟨y, by simp, ?_⟩, ⟨x, by simp, ?_⟩⟩
    · exact ⟨by simp [upperBounds, h], fun u hu => hu (by simp)⟩
    · exact ⟨by simp [lowerBounds, h], fun u hu => hu (by simp)⟩
  · refine ⟨⟨x, by simp, ?_⟩, ⟨y, by simp, ?_⟩⟩
    · exact ⟨by simp [upperBounds, h], fun u hu => hu (by simp)⟩
    · exact ⟨by simp [lowerBounds, h], fun u hu => hu (by simp)⟩

/-- **Example 2.2.3(d)** (Topkis, p. 13): in a direct product of partially ordered sets the vector
of componentwise joins is the join, and the vector of componentwise meets is the meet. -/
theorem example_2_2_3_d {A : Type*} {X : A → Type*} [∀ a, PartialOrder (X a)]
    {x y j m : ∀ a, X a} (hj : ∀ a, IsLUB {x a, y a} (j a)) (hm : ∀ a, IsGLB {x a, y a} (m a)) :
    IsLUB {x, y} j ∧ IsGLB {x, y} m := by
  refine ⟨⟨?_, fun u hu a => (hj a).2 ?_⟩, ⟨?_, fun u hu a => (hm a).2 ?_⟩⟩
  · rintro _ (rfl | rfl) a
    · exact (hj a).1 (by simp)
    · exact (hj a).1 (by simp)
  · rintro _ (rfl | rfl)
    · exact hu (by simp) a
    · exact hu (by simp) a
  · rintro _ (rfl | rfl) a
    · exact (hm a).1 (by simp)
    · exact (hm a).1 (by simp)
  · rintro _ (rfl | rfl)
    · exact hu (by simp) a
    · exact hu (by simp) a

/-- **Example 2.2.3(d)**, in terms of the lattice operations (Topkis, p. 13): the operations of a
direct product of lattices are componentwise. -/
theorem example_2_2_3_d_apply {A : Type*} {X : A → Type*} [∀ a, Lattice (X a)] (x y : ∀ a, X a) :
    x ⊔ y = (fun a => x a ⊔ y a) ∧ x ⊓ y = fun a => x a ⊓ y a :=
  ⟨rfl, rfl⟩

/-- **Example 2.2.3(c)** (Topkis, p. 13): in `ℝⁿ` the join and the meet are the componentwise
maximum and minimum. -/
theorem example_2_2_3_c {n : ℕ} (x y : Fin n → ℝ) :
    IsLUB {x, y} (fun i => max (x i) (y i)) ∧ IsGLB {x, y} (fun i => min (x i) (y i)) :=
  example_2_2_3_d (fun _ => isLUB_pair) (fun _ => isGLB_pair)

/-- **Example 2.2.3(e)** (Topkis, p. 13): in a power set the join is the union and the meet is the
intersection. -/
theorem example_2_2_3_e {X : Type*} (S T : Set X) :
    IsLUB {S, T} (S ∪ T) ∧ IsGLB {S, T} (S ∩ T) :=
  ⟨isLUB_pair, isGLB_pair⟩

/-! ### Sublattices -/

/-- **Sublattices** (Topkis, p. 13): `S` is a sublattice when it contains the join and the meet of
each pair of its elements. -/
theorem claim_2_2_isSublattice_iff {X : Type*} [Lattice X] (S : Set X) :
    IsSublattice S ↔ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S :=
  ⟨fun h _ hx _ hy => ⟨h.supClosed hx hy, h.infClosed hx hy⟩,
    fun h => ⟨fun _ hx _ hy => (h _ hx _ hy).1, fun _ hx _ hy => (h _ hx _ hy).2⟩⟩

/-- **A sublattice is a lattice with the same operations** (Topkis, p. 13): in the partially
ordered set `S` the join and the meet of two elements exist and are those of `X`. -/
theorem claim_2_2_sublattice_is_lattice {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    (x y : S) : IsLUB {x, y} (⟨x.1 ⊔ y.1, hS.supClosed x.2 y.2⟩ : S) ∧
      IsGLB {x, y} (⟨x.1 ⊓ y.1, hS.infClosed x.2 y.2⟩ : S) := by
  refine ⟨⟨?_, fun u hu => ?_⟩, ⟨?_, fun u hu => ?_⟩⟩
  · rintro _ (rfl | rfl)
    · exact Subtype.coe_le_coe.1 le_sup_left
    · exact Subtype.coe_le_coe.1 le_sup_right
  · exact Subtype.coe_le_coe.1 (sup_le (hu (by simp) : x ≤ u) (hu (by simp) : y ≤ u))
  · rintro _ (rfl | rfl)
    · exact Subtype.coe_le_coe.1 inf_le_left
    · exact Subtype.coe_le_coe.1 inf_le_right
  · exact Subtype.coe_le_coe.1 (le_inf (hu (by simp) : u ≤ x) (hu (by simp) : u ≤ y))

/-- **Sublattices of sublattices** (Topkis, pp. 13-14): if `S` is a sublattice of `X` and `T ⊆ S`
contains the join and the meet, taken in the lattice `S`, of each pair of its elements, then `T` is
a sublattice of `X`. -/
theorem claim_2_2_sublattice_trans {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    {T : Set S} (hT : ∀ x ∈ T, ∀ y ∈ T, (∀ z : S, IsLUB {x, y} z → z ∈ T) ∧
      ∀ z : S, IsGLB {x, y} z → z ∈ T) : IsSublattice (Subtype.val '' T) := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h := claim_2_2_sublattice_is_lattice hS x y
  exact ⟨⟨_, (hT x hx y hy).1 _ h.1, rfl⟩, ⟨_, (hT x hx y hy).2 _ h.2, rfl⟩⟩

/-- The four-point set of **Example 2.2.4** (Topkis, p. 14). -/
def fourPoints : Set (ℝ × ℝ) := {(0, 0), (2, 1), (1, 2), (3, 3)}

/-- The four points of **Example 2.2.4** are in the set. -/
theorem fourPoints_mem : (0, 0) ∈ fourPoints ∧ (2, 1) ∈ fourPoints ∧ (1, 2) ∈ fourPoints ∧
    (3, 3) ∈ fourPoints :=
  ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩

/-- **Example 2.2.4** (Topkis, p. 14): the set `{(0,0), (2,1), (1,2), (3,3)}` is a lattice in the
order of the plane, but it is not a sublattice of the plane. The join of `(2,1)` and `(1,2)` is
`(2,2)` in the plane and `(3,3)` in the set; their meet is `(1,1)` in the plane and `(0,0)` in the
set. -/
theorem example_2_2_4 :
    (∀ x y : fourPoints, (∃ z, IsLUB {x, y} z) ∧ ∃ z, IsGLB {x, y} z) ∧
    ¬IsSublattice fourPoints ∧
    ((2, 1) : ℝ × ℝ) ⊔ (1, 2) = (2, 2) ∧ ((2, 2) : ℝ × ℝ) ∉ fourPoints ∧
    ((2, 1) : ℝ × ℝ) ⊓ (1, 2) = (1, 1) ∧ ((1, 1) : ℝ × ℝ) ∉ fourPoints ∧
    IsLUB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(3, 3), fourPoints_mem.2.2.2⟩ ∧
    IsGLB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(0, 0), fourPoints_mem.1⟩ := by
  have hsup : ((2, 1) : ℝ × ℝ) ⊔ (1, 2) = (2, 2) := by
    rw [Prod.mk_sup_mk]; norm_num
  have hinf : ((2, 1) : ℝ × ℝ) ⊓ (1, 2) = (1, 1) := by
    rw [Prod.mk_inf_mk]; norm_num
  have h22 : ((2, 2) : ℝ × ℝ) ∉ fourPoints := by norm_num [fourPoints]
  have h11 : ((1, 1) : ℝ × ℝ) ∉ fourPoints := by norm_num [fourPoints]
  have hl : IsLUB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(3, 3), fourPoints_mem.2.2.2⟩ := by
    constructor
    · rintro _ (rfl | rfl) <;>
        exact Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 (by norm_num))
    · rintro ⟨u, hu⟩ hub
      have h1 : ((2, 1) : ℝ × ℝ) ≤ u := hub (Or.inl rfl)
      have h2 : ((1, 2) : ℝ × ℝ) ≤ u := hub (Or.inr rfl)
      rcases hu with rfl | rfl | rfl | rfl <;>
        solve
        | exact le_rfl
        | (refine absurd h1 ?_; norm_num [Prod.mk_le_mk])
        | (refine absurd h2 ?_; norm_num [Prod.mk_le_mk])
  have hg : IsGLB {(⟨(2, 1), fourPoints_mem.2.1⟩ : fourPoints), ⟨(1, 2), fourPoints_mem.2.2.1⟩}
      ⟨(0, 0), fourPoints_mem.1⟩ := by
    constructor
    · rintro _ (rfl | rfl) <;>
        exact Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 (by norm_num))
    · rintro ⟨u, hu⟩ hub
      have h1 : u ≤ ((2, 1) : ℝ × ℝ) := hub (Or.inl rfl)
      have h2 : u ≤ ((1, 2) : ℝ × ℝ) := hub (Or.inr rfl)
      rcases hu with rfl | rfl | rfl | rfl <;>
        solve
        | exact le_rfl
        | (refine absurd h1 ?_; norm_num [Prod.mk_le_mk])
        | (refine absurd h2 ?_; norm_num [Prod.mk_le_mk])
  have hle : ∀ x y : fourPoints, x ≤ y → IsLUB {x, y} y ∧ IsGLB {x, y} x := fun x y h =>
    ⟨⟨by simp [upperBounds, h], fun u hu => hu (by simp)⟩,
      ⟨by simp [lowerBounds, h], fun u hu => hu (by simp)⟩⟩
  refine ⟨fun x y => ?_, fun h => h22 ?_, hsup, h22, hinf, h11, hl, hg⟩
  · by_cases hxy : x ≤ y
    · exact ⟨⟨_, (hle x y hxy).1⟩, ⟨_, (hle x y hxy).2⟩⟩
    by_cases hyx : y ≤ x
    · rw [Set.pair_comm]
      exact ⟨⟨_, (hle y x hyx).1⟩, ⟨_, (hle y x hyx).2⟩⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    rw [Subtype.mk_le_mk] at hxy hyx
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      solve
      | exact ⟨⟨_, hl⟩, ⟨_, hg⟩⟩
      | exact ⟨⟨_, by rw [Set.pair_comm]; exact hl⟩, ⟨_, by rw [Set.pair_comm]; exact hg⟩⟩
      | exact absurd le_rfl hxy
      | (refine absurd (Prod.mk_le_mk.2 ?_) hxy; norm_num)
      | (refine absurd (Prod.mk_le_mk.2 ?_) hyx; norm_num)
  · rw [← hsup]
    exact h.supClosed fourPoints_mem.2.1 fourPoints_mem.2.2.1

/-! ### Example 2.2.5: common sublattices -/

/-- **Example 2.2.5(b)** (Topkis, p. 14): any subset of a chain is a sublattice. -/
theorem example_2_2_5_b {X : Type*} [LinearOrder X] (S : Set X) : IsSublattice S :=
  LinearOrder.isSublattice S

/-- **Example 2.2.5(a)** (Topkis, p. 14): any subset of the real line is a sublattice. -/
theorem example_2_2_5_a (S : Set ℝ) : IsSublattice S := example_2_2_5_b S

/-- **Example 2.2.5(c)** (Topkis, p. 14): a subset of `ℝⁿ` that is closed under componentwise
maxima and minima is a sublattice of `ℝⁿ` (and conversely). -/
theorem example_2_2_5_c {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsSublattice S ↔ ∀ x ∈ S, ∀ y ∈ S,
      (fun i => max (x i) (y i)) ∈ S ∧ (fun i => min (x i) (y i)) ∈ S :=
  claim_2_2_isSublattice_iff S

/-- **Example 2.2.5(d)** (Topkis, p. 14): the direct product of sublattices is a sublattice of the
direct product. -/
theorem example_2_2_5_d {A : Type*} {X : A → Type*} [∀ a, Lattice (X a)] {S : ∀ a, Set (X a)}
    (hS : ∀ a, IsSublattice (S a)) : IsSublattice (Set.univ.pi S) :=
  isSublattice_pi fun a _ => hS a

/-- **Example 2.2.5(e)** (Topkis, p. 14): the closed intervals `[a, ∞)`, `(-∞, b]` and `[a, b]` of a
lattice are sublattices. -/
theorem example_2_2_5_e {X : Type*} [Lattice X] (a b : X) :
    IsSublattice (Set.Ici a) ∧ IsSublattice (Set.Iic b) ∧ IsSublattice (Set.Icc a b) := by
  have h1 : IsSublattice (Set.Ici a) :=
    ⟨fun _ hx _ _ => le_sup_of_le_left hx, fun _ hx _ hy => le_inf hx hy⟩
  have h2 : IsSublattice (Set.Iic b) :=
    ⟨fun _ hx _ hy => sup_le hx hy, fun _ hx _ _ => inf_le_of_left_le hx⟩
  exact ⟨h1, h2, h1.inter h2⟩

/-- **The closure of a sublattice** (Topkis, p. 14): in a lattice with continuous operations the
closure of a sublattice is a sublattice. -/
theorem claim_2_2_closure {X : Type*} [Lattice X] [TopologicalSpace X] [ContinuousSup X]
    [ContinuousInf X] {S : Set X} (hS : IsSublattice S) : IsSublattice (closure S) :=
  ⟨fun _ hx _ hy => map_mem_closure₂ continuous_sup hx hy fun _ ha _ hb => hS.supClosed ha hb,
    fun _ hx _ hy => map_mem_closure₂ continuous_inf hx hy fun _ ha _ hb => hS.infClosed ha hb⟩

/-- The join and the meet of a direct product of topological lattices are continuous. -/
theorem continuousSup_continuousInf_pi {A : Type*} {X : A → Type*} [∀ a, Lattice (X a)]
    [∀ a, TopologicalSpace (X a)] [∀ a, ContinuousSup (X a)] [∀ a, ContinuousInf (X a)] :
    ContinuousSup (∀ a, X a) ∧ ContinuousInf (∀ a, X a) :=
  ⟨⟨continuous_pi fun a =>
      ((continuous_apply a).comp continuous_fst).sup ((continuous_apply a).comp continuous_snd)⟩,
    ⟨continuous_pi fun a =>
      ((continuous_apply a).comp continuous_fst).inf ((continuous_apply a).comp continuous_snd)⟩⟩

/-- **The closure of a sublattice of `ℝⁿ`** is a sublattice (Topkis, p. 14), and the closure of a
convex subset of `ℝⁿ` is convex. -/
theorem claim_2_2_closure_real {n : ℕ} (S : Set (Fin n → ℝ)) :
    (IsSublattice S → IsSublattice (closure S)) ∧ (Convex ℝ S → Convex ℝ (closure S)) :=
  ⟨fun h =>
    have := (continuousSup_continuousInf_pi (X := fun _ : Fin n => ℝ)).1
    have := (continuousSup_continuousInf_pi (X := fun _ : Fin n => ℝ)).2
    claim_2_2_closure h, Convex.closure⟩

/-! ### Example 2.2.6: a budget constraint -/

/-- The budget set `{x ≥ 0, ∑ xᵢ ≤ B}` of **Example 2.2.6** (Topkis, p. 14). -/
def budgetSet (n : ℕ) (B : ℝ) : Set (Fin n → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i ≤ B}

/-- The transformed budget set `{0 ≤ z₁ ≤ ⋯ ≤ zₙ ≤ B}` of **Example 2.2.6** (Topkis, p. 14). -/
def cumulativeBudgetSet (n : ℕ) (B : ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ Monotone z ∧ ∀ i, z i ≤ B}

/-- The partial sums `zₖ = x₁ + ⋯ + xₖ` of **Example 2.2.6** (Topkis, p. 14). -/
def partialSums {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun k => ∑ i ∈ Finset.Iic k, x i

/-- **Example 2.2.6**, first part (Topkis, p. 14): for `B > 0` and distinct `i`, `j` the vectors
`B uⁱ` and `B uʲ` are in the budget set, their join is `B uⁱ + B uʲ`, and it is not in the set. -/
theorem example_2_2_6_unit_vectors {n : ℕ} {B : ℝ} (hB : 0 < B) {i j : Fin n} (hij : i ≠ j) :
    Pi.single i B ∈ budgetSet n B ∧ Pi.single j B ∈ budgetSet n B ∧
      (Pi.single i B ⊔ Pi.single j B : Fin n → ℝ) = Pi.single i B + Pi.single j B ∧
      (Pi.single i B ⊔ Pi.single j B : Fin n → ℝ) ∉ budgetSet n B := by
  have hmem : ∀ k : Fin n, Pi.single k B ∈ budgetSet n B := fun k =>
    ⟨Pi.single_nonneg.2 hB.le, by rw [Finset.sum_pi_single']; simp⟩
  have hsup : (Pi.single i B ⊔ Pi.single j B : Fin n → ℝ) = Pi.single i B + Pi.single j B := by
    funext k
    rw [Pi.sup_apply, Pi.add_apply]
    by_cases hi : k = i
    · subst hi
      simp [hij, hB.le]
    · by_cases hj : k = j
      · subst hj
        simp [hi, hB.le]
      · simp [hi, hj]
  refine ⟨hmem i, hmem j, hsup, fun h => ?_⟩
  have h2 := h.2
  rw [hsup] at h2
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true] at h2
  linarith

/-- **Example 2.2.6** (Topkis, p. 14): for `B > 0` and `n ≥ 2` the budget set is not a sublattice
of `ℝⁿ`. -/
theorem example_2_2_6_not_sublattice {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    ¬IsSublattice (budgetSet n B) := by
  intro h
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨h1, h2, -, h4⟩ := example_2_2_6_unit_vectors hB hij
  exact h4 (h.supClosed h1 h2)

/-- **Example 2.2.6** (Topkis, pp. 14-15): the transformed set `Z` is a sublattice of `ℝⁿ`. -/
theorem example_2_2_6_sublattice (n : ℕ) (B : ℝ) : IsSublattice (cumulativeBudgetSet n B) :=
  ⟨fun _ hx _ hy => ⟨fun i => le_sup_of_le_left (hx.1 i), hx.2.1.sup hy.2.1,
      fun i => sup_le (hx.2.2 i) (hy.2.2 i)⟩,
    fun _ hx _ hy => ⟨fun i => le_inf (hx.1 i) (hy.1 i), hx.2.1.inf hy.2.1,
      fun i => inf_le_of_left_le (hx.2.2 i)⟩⟩

/-- A partial sum is the previous partial sums plus one term. -/
theorem partialSums_eq_add {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    partialSums x k = ∑ i ∈ Finset.Iio k, x i + x k := by
  rw [partialSums, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]

/-- The sum of the terms before index `k + 1` is the partial sum at `k`. -/
theorem partialSums_pred {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n) :
    ∑ i ∈ Finset.Iio (⟨k + 1, hk⟩ : Fin n), x i = partialSums x ⟨k, by omega⟩ := by
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
  omega

/-- **Example 2.2.6** (Topkis, p. 15): taking partial sums is a one-to-one correspondence between
the budget set and its transform. -/
theorem example_2_2_6_bijection (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Set.BijOn partialSums (budgetSet n B) (cumulativeBudgetSet n B) := by
  refine ⟨fun x hx => ⟨fun k => ?_, fun k l hkl => ?_, fun k => ?_⟩, fun x _ y _ h => ?_,
    fun z hz => ?_⟩
  · exact Finset.sum_nonneg fun i _ => hx.1 i
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 hkl) fun i _ _ => hx.1 i
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hx.1 i).trans
      hx.2
  · funext ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have h1 := congrFun h ⟨k, hk⟩
      rw [partialSums_eq_add, partialSums_eq_add, Finset.sum_congr rfl fun i hi =>
        ih i.1 (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) i.2] at h1
      exact add_left_cancel h1
  · let x : Fin n → ℝ := fun k =>
      z k - if h : k.1 = 0 then 0 else z ⟨k.1 - 1, by omega⟩
    have hx : partialSums x = z := by
      funext ⟨k, hk⟩
      induction k with
      | zero =>
        rw [partialSums_eq_add]
        have : Finset.Iio (⟨0, hk⟩ : Fin n) = ∅ := by
          ext i; simp [Fin.lt_def]
        simp [this, x]
      | succ k ih =>
        rw [partialSums_eq_add, partialSums_pred, ih]
        simp [x]
    have hx0 : 0 ≤ x := by
      intro k
      by_cases h : k.1 = 0
      · simpa [x, h] using hz.1 k
      · have := hz.2.1 (show (⟨k.1 - 1, by omega⟩ : Fin n) ≤ k by rw [Fin.le_def]; simp)
        simpa [x, h] using this
    refine ⟨x, ⟨hx0, ?_⟩, hx⟩
    rcases n with _ | n
    · simpa using hB
    · have h1 : partialSums x (Fin.last n) = ∑ i, x i := by
        rw [partialSums, ← Fin.top_eq_last, Finset.Iic_top]
      rw [← h1, hx]
      exact hz.2.2 _

/-! ### Greatest elements and Lemma 2.2.1 -/

/-- **Maximal elements of a lattice** (Topkis, p. 16): a maximal element of a sublattice is its
greatest element, and a minimal element is its least element. -/
theorem claim_2_2_maximal_is_greatest {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    {x : X} : (Maximal (· ∈ S) x → IsGreatest S x) ∧ (Minimal (· ∈ S) x → IsLeast S x) :=
  ⟨fun h => ⟨h.prop, fun _ hy =>
      le_sup_right.trans (h.2 (hS.supClosed h.prop hy) le_sup_left)⟩,
    fun h => ⟨h.prop, fun _ hy =>
      (h.2 (hS.infClosed h.prop hy) inf_le_left).trans inf_le_right⟩⟩

/-- **Lemma 2.2.1** (Topkis, p. 16): a nonempty finite subset of a sublattice `S` of a lattice `X`
has a least upper bound and a greatest lower bound in `X`, and both are in `S`. -/
theorem lemma_2_2_1 {X : Type*} [Lattice X] {S T : Set X} (hS : IsSublattice S) (hTS : T ⊆ S)
    (hT : T.Finite) (hne : T.Nonempty) : (∃ s ∈ S, IsLUB T s) ∧ ∃ s ∈ S, IsGLB T s := by
  lift T to Finset X using hT
  have hne' : T.Nonempty := hne
  exact ⟨⟨T.sup' hne' id, hS.supClosed.finsetSup'_mem hne' fun _ hx => hTS hx, T.isLUB_sup' hne'⟩,
    ⟨T.inf' hne' id, hS.infClosed.finsetInf'_mem hne' fun _ hx => hTS hx, T.isGLB_inf' hne'⟩⟩

/-- **Lemma 2.2.1**, second part (Topkis, p. 16): a nonempty finite sublattice, in particular a
nonempty finite lattice, has a greatest element and a least element. -/
theorem lemma_2_2_1_greatest {X : Type*} [Lattice X] {S : Set X} (hS : IsSublattice S)
    (hfin : S.Finite) (hne : S.Nonempty) : (∃ s, IsGreatest S s) ∧ ∃ s, IsLeast S s := by
  obtain ⟨⟨s, hs, h⟩, t, ht, h'⟩ := lemma_2_2_1 hS subset_rfl hfin hne
  exact ⟨⟨s, hs, h.1⟩, ⟨t, ht, h'.1⟩⟩

/-- **Maximal elements of compact sets** (Topkis, p. 16): on a nonempty compact subset of `ℝⁿ` a
strictly increasing continuous function has a maximiser and a minimiser; every maximiser is a
maximal element and every minimiser is a minimal element. -/
theorem claim_2_2_compact_maximal_of_strictMono {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) {f : (Fin n → ℝ) → ℝ} (hf : StrictMono f) (hc : Continuous f) :
    (∃ x ∈ S, IsMaxOn f S x) ∧ (∃ x ∈ S, IsMinOn f S x) ∧
      (∀ x ∈ S, IsMaxOn f S x → Maximal (· ∈ S) x) ∧
      ∀ x ∈ S, IsMinOn f S x → Minimal (· ∈ S) x := by
  refine ⟨hS.exists_isMaxOn hne hc.continuousOn, hS.exists_isMinOn hne hc.continuousOn,
    fun x hx hmax => ⟨hx, fun y hy hxy => ?_⟩, fun x hx hmin => ⟨hx, fun y hy hyx => ?_⟩⟩
  · by_contra h
    exact absurd (hmax hy) (not_le.2 (hf (lt_of_le_not_ge hxy h)))
  · by_contra h
    exact absurd (hmin hy) (not_le.2 (hf (lt_of_le_not_ge hyx h)))

/-- **Compact sets have maximal elements** (Topkis, p. 16): a nonempty compact subset of `ℝⁿ` has a
maximal element and a minimal element. -/
theorem claim_2_2_compact_maximal {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    (hne : S.Nonempty) : (∃ x, Maximal (· ∈ S) x) ∧ ∃ x, Minimal (· ∈ S) x := by
  have hf : StrictMono fun x : Fin n → ℝ => ∑ i, x i := fun x y hxy => by
    obtain ⟨h1, i, hi⟩ := Pi.lt_def.1 hxy
    exact Finset.sum_lt_sum (fun j _ => h1 j) ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, h1, h2⟩ := claim_2_2_compact_maximal_of_strictMono hS hne hf
    (continuous_finsetSum _ fun i _ => continuous_apply i)
  exact ⟨⟨x, h1 x hx hx'⟩, ⟨y, h2 y hy hy'⟩⟩

/-- **Sublattices without greatest or least elements** (Topkis, p. 16): the open interval `(0, 1)`
and the whole real line are nonempty sublattices of the real line with neither. -/
theorem claim_2_2_no_greatest :
    (IsSublattice (Set.Ioo (0 : ℝ) 1) ∧ (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      (¬∃ x, IsGreatest (Set.Ioo (0 : ℝ) 1) x) ∧ ¬∃ x, IsLeast (Set.Ioo (0 : ℝ) 1) x) ∧
    IsSublattice (Set.univ : Set ℝ) ∧ (Set.univ : Set ℝ).Nonempty ∧
      (¬∃ x, IsGreatest (Set.univ : Set ℝ) x) ∧ ¬∃ x, IsLeast (Set.univ : Set ℝ) x := by
  refine ⟨⟨example_2_2_5_a _, ⟨1 / 2, by norm_num⟩, ?_, ?_⟩, example_2_2_5_a _, ⟨0, trivial⟩,
    ?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    have := h (show (x + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 from
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    linarith [hx.2]
  · rintro ⟨x, hx, h⟩
    have := h (show x / 2 ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2, hx.1]⟩)
    linarith [hx.1]
  · rintro ⟨x, -, h⟩
    linarith [h (Set.mem_univ (x + 1))]
  · rintro ⟨x, -, h⟩
    linarith [h (Set.mem_univ (x - 1))]

/-! ### Intersections, sections and projections -/

/-- **Lemma 2.2.2** (Topkis, p. 17): the intersection of any collection of sublattices is a
sublattice. -/
theorem lemma_2_2_2 {X A : Type*} [Lattice X] {S : A → Set X} (hS : ∀ a, IsSublattice (S a)) :
    IsSublattice (⋂ a, S a) :=
  isSublattice_iInter hS

/-- **The projection** (Topkis, p. 16): the set of all `t` at which the section of `S` is nonempty
is the image of `S` under the second coordinate map. -/
theorem claim_2_2_projection_eq {X T : Type*} (S : Set (X × T)) :
    {t | (sectionAt S t).Nonempty} = Prod.snd '' S := by
  ext t
  exact ⟨fun ⟨x, hx⟩ => ⟨(x, t), hx, rfl⟩, by rintro ⟨⟨x, t⟩, hx, rfl⟩; exact ⟨x, hx⟩⟩

/-- **Lemma 2.2.3(a)** (Topkis, p. 17): each section of a sublattice of `X × T` is a sublattice
of `X`. -/
theorem lemma_2_2_3_a {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)} (hS : IsSublattice S)
    (t : T) : IsSublattice (sectionAt S t) := by
  constructor
  · intro x hx y hy
    have := hS.supClosed hx hy
    rwa [Prod.mk_sup_mk, sup_idem] at this
  · intro x hx y hy
    have := hS.infClosed hx hy
    rwa [Prod.mk_inf_mk, inf_idem] at this

/-- **Lemma 2.2.3(b)** (Topkis, p. 17): the projection on `T` of a sublattice of `X × T` is a
sublattice of `T`. -/
theorem lemma_2_2_3_b {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)}
    (hS : IsSublattice S) : IsSublattice (Prod.snd '' S) :=
  hS.image (LatticeHom.snd : LatticeHom (X × T) T)

/-- **Lemma 2.2.3(b)**, for the first factor (Topkis, p. 17). -/
theorem lemma_2_2_3_b_fst {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)}
    (hS : IsSublattice S) : IsSublattice (Prod.fst '' S) :=
  hS.image (LatticeHom.fst : LatticeHom (X × T) X)

/-- **Lemma 2.2.3(a)**, for sections at a point of the first factor (Topkis, p. 17). -/
theorem lemma_2_2_3_a_fst {X T : Type*} [Lattice X] [Lattice T] {S : Set (X × T)}
    (hS : IsSublattice S) (x : X) : IsSublattice {t | (x, t) ∈ S} := by
  constructor
  · intro s hs t ht
    have := hS.supClosed hs ht
    rwa [Prod.mk_sup_mk, sup_idem] at this
  · intro s hs t ht
    have := hS.infClosed hs ht
    rwa [Prod.mk_inf_mk, inf_idem] at this

/-- **Lemma 2.2.3(b)** in a general direct product (Topkis, p. 17): the projection of a sublattice
on one factor is a sublattice. -/
theorem isSublattice_image_eval {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) (i : ι) :
    IsSublattice ((fun x : ∀ i, X i => x i) '' S) := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨⟨x ⊔ y, hS.supClosed hx hy, rfl⟩, ⟨x ⊓ y, hS.infClosed hx hy, rfl⟩⟩

/-- **Lemma 2.2.3(b)** in a general direct product (Topkis, pp. 17-18): the projection of a
sublattice on two factors is a sublattice. -/
theorem isSublattice_image_pair {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) (i j : ι) :
    IsSublattice ((fun x : ∀ i, X i => (x i, x j)) '' S) := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨⟨x ⊔ y, hS.supClosed hx hy, rfl⟩, ⟨x ⊓ y, hS.infClosed hx hy, rfl⟩⟩

/-- **The parallel facts for convex sets** (Topkis, p. 16): intersections, sections and projections
of convex sets are convex, and so is a direct product of convex sets. -/
theorem claim_2_2_convex_analogues {E F A : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {V : A → Type*} [∀ a, AddCommGroup (V a)]
    [∀ a, Module ℝ (V a)] :
    (∀ C : A → Set E, (∀ a, Convex ℝ (C a)) → Convex ℝ (⋂ a, C a)) ∧
    (∀ C : Set (E × F), Convex ℝ C → ∀ t, Convex ℝ (sectionAt C t)) ∧
    (∀ C : Set (E × F), Convex ℝ C → Convex ℝ (Prod.snd '' C)) ∧
    ∀ C : ∀ a, Set (V a), (∀ a, Convex ℝ (C a)) → Convex ℝ (Set.univ.pi C) := by
  refine ⟨fun C h => convex_iInter h, fun C h t x hx y hy a b ha hb hab => ?_,
    fun C h => h.linear_image (LinearMap.snd ℝ E F), fun C h => convex_pi fun a _ => h a⟩
  have := h hx hy ha hb hab
  rwa [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] at this

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The structure of sublattices of a finite direct product

Topkis, *Supermodularity and Complementarity*, Section 2.2.2, pp. 17-21: bivariate sets and their
generators, Lemma 2.2.4, bimonotone hulls and bimonotone sets, Lemma 2.2.5, Theorem 2.2.1.

The direct product of `X₁, …, Xₙ` is `∀ i, X i` over a finite index type `ι`, with
`n = Fintype.card ι`. A representation by `n(n-1)/2` or `n(n-1)` sets is a family indexed by
`Fin (n * (n - 1) / 2)` or `Fin (n * (n - 1))`; repetitions are allowed, as in the book, where the
sets of a family need not be distinct. The explicit forms `mem_iff_forall_pair` and
`mem_iff_forall_hull` say when a point belongs to a sublattice, and are the forms to use later.
-/

namespace Topkis.Lattices

/-! ### Bivariate sets -/

/-- The bivariate subset of a product with **`ij`-generator** `L` (Topkis, p. 18): the points whose
components `i` and `j` form a pair in `L`. -/
def bivariateSet {ι : Type*} {X : ι → Type*} (i j : ι) (L : Set (X i × X j)) : Set (∀ k, X k) :=
  {x | (x i, x j) ∈ L}

/-- A **bivariate** subset of a product (Topkis, p. 18): one with an `ij`-generator for some
distinct indices `i` and `j`. -/
def IsBivariateSet {ι : Type*} {X : ι → Type*} (S : Set (∀ k, X k)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ L : Set (X i × X j), S = bivariateSet i j L

/-- A bivariate set with a sublattice as generator is a sublattice (Topkis, p. 18). -/
theorem isSublattice_bivariateSet {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {i j : ι}
    {L : Set (X i × X j)} (hL : IsSublattice L) : IsSublattice (bivariateSet i j L) :=
  ⟨fun _ hx _ hy => hL.supClosed hx hy, fun _ hx _ hy => hL.infClosed hx hy⟩

/-- Two distinct components of a point of a product of nonempty sets can be prescribed. -/
theorem exists_apply_eq_pair {ι : Type*} {X : ι → Type*} [∀ i, Nonempty (X i)] {i j : ι}
    (hij : i ≠ j) (a : X i) (b : X j) : ∃ x : ∀ k, X k, x i = a ∧ x j = b := by
  classical
  refine ⟨Function.update (Function.update (fun k => Classical.arbitrary (X k)) i a) j b, ?_, ?_⟩
  · rw [Function.update_of_ne hij, Function.update_self]
  · rw [Function.update_self]

/-- **Bivariate sublattices** (Topkis, p. 18): for nonempty lattices, a bivariate set is a
sublattice exactly when its generator is a sublattice. -/
theorem claim_2_2_bivariate_sublattice_iff {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)]
    [∀ i, Nonempty (X i)] {i j : ι} (hij : i ≠ j) (L : Set (X i × X j)) :
    IsSublattice (bivariateSet i j L) ↔ IsSublattice L := by
  refine ⟨fun h => ?_, isSublattice_bivariateSet⟩
  rw [claim_2_2_isSublattice_iff]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  obtain ⟨x, rfl, rfl⟩ := exists_apply_eq_pair hij a b
  obtain ⟨y, rfl, rfl⟩ := exists_apply_eq_pair hij c d
  exact ⟨h.supClosed (a := x) hab (b := y) hcd, h.infClosed (a := x) hab (b := y) hcd⟩

/-! ### Lemma 2.2.4 -/

/-- **The core of Lemma 2.2.4** (Topkis, p. 18): a point belongs to a sublattice of a finite
product as soon as, for each pair of indices, some element of the sublattice agrees with it at
those two indices. -/
theorem mem_of_forall_pair {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) {x : ∀ i, X i}
    (h : ∀ i j, ∃ y ∈ S, y i = x i ∧ y j = x j) : x ∈ S := by
  classical
  have := Fintype.ofFinite ι
  choose y hyS hyi hyj using h
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have hz : ∀ i, ∃ z ∈ S, z ≤ x ∧ z i = x i := by
    intro i
    have hle : Finset.univ.inf' huniv (y i) ≤ x := fun k =>
      (Finset.inf'_le (y i) (Finset.mem_univ k) k).trans_eq (hyj i k)
    refine ⟨Finset.univ.inf' huniv (y i), hS.infClosed.finsetInf'_mem huniv fun j _ => hyS i j, hle,
      (hle i).antisymm ?_⟩
    rw [Finset.inf'_apply]
    exact Finset.le_inf' _ _ fun j _ => (hyi i j).ge
  choose z hzS hzx hzi using hz
  have hx : x = Finset.univ.sup' huniv z := by
    refine le_antisymm (fun k => ?_) (Finset.sup'_le _ _ fun i _ => hzx i)
    exact (hzi k).symm.trans_le (Finset.le_sup' z (Finset.mem_univ k) k)
  rw [hx]
  exact hS.supClosed.finsetSup'_mem huniv fun i _ => hzS i

/-- **Lemma 2.2.4**, pointwise form (Topkis, p. 18): with at least two indices, a point belongs to
a sublattice exactly when its projection on each pair of distinct factors belongs to the projection
of the sublattice. -/
theorem mem_iff_forall_pair {ι : Type*} [Finite ι] [Nontrivial ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) (x : ∀ i, X i) :
    x ∈ S ↔ ∀ i j, i ≠ j → ∃ y ∈ S, y i = x i ∧ y j = x j := by
  refine ⟨fun hx i j _ => ⟨x, hx, rfl, rfl⟩, fun h => mem_of_forall_pair hS fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨y, hy, hyi, -⟩ := h i k hk.symm
    exact ⟨y, hy, hyi, hyi⟩
  · exact h i j hij

/-- **Lemma 2.2.4**, with the sets of the proof (Topkis, p. 18): with at least two indices, a
sublattice is the intersection, over the pairs of distinct indices, of the bivariate sublattices
generated by its projections on two factors. -/
theorem lemma_2_2_4_projections {ι : Type*} [Finite ι] [Nontrivial ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    S = ⋂ (i) (j) (_ : i ≠ j), bivariateSet i j ((fun x : ∀ i, X i => (x i, x j)) '' S) := by
  ext x
  rw [mem_iff_forall_pair hS]
  simp only [Set.mem_iInter]
  exact forall₃_congr fun i j _ =>
    ⟨fun ⟨y, hy, h1, h2⟩ => ⟨y, hy, Prod.ext h1 h2⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy, congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- The number of unordered pairs of distinct indices is `n(n-1)/2`. -/
theorem card_unordered_pairs (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card {s : Sym2 ι // ¬s.IsDiag} = Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  rw [Sym2.card_subtype_not_diag, Nat.choose_two_right]

/-- The number of ordered pairs of distinct indices is `n(n-1)`. -/
theorem card_ordered_pairs (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card {p : ι × ι // p.1 ≠ p.2} = Fintype.card ι * (Fintype.card ι - 1) := by
  have h := Finset.offDiag_card (Finset.univ : Finset ι)
  rw [Finset.card_univ] at h
  rw [Fintype.card_subtype, Nat.mul_sub_one, ← h]
  congr 1
  ext p
  simp

/-- The two members of a chosen ordering of an unordered pair of distinct indices are distinct. -/
theorem out_fst_ne_out_snd {ι : Type*} (s : {s : Sym2 ι // ¬s.IsDiag}) :
    s.1.out.1 ≠ s.1.out.2 := by
  intro h
  have h2 : s(s.1.out.1, s.1.out.2) = s.1 := Quot.out_eq _
  exact s.2 (h2 ▸ h)

/-- A symmetric relation holds for all pairs of distinct indices when it holds for one ordering of
each unordered pair. -/
theorem forall_unordered_pairs_iff {ι : Type*} {P : ι → ι → Prop} (hP : ∀ i j, P i j → P j i) :
    (∀ s : {s : Sym2 ι // ¬s.IsDiag}, P s.1.out.1 s.1.out.2) ↔ ∀ i j, i ≠ j → P i j := by
  constructor
  · intro h i j hij
    have h1 := h ⟨s(i, j), hij⟩
    have h2 : s((s(i, j)).out.1, (s(i, j)).out.2) = s(i, j) := Quot.out_eq _
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h3, h4] at h1
    · rw [h3, h4] at h1
      exact hP _ _ h1
  · intro h s
    exact h _ _ (out_fst_ne_out_snd s)

/-- **Lemma 2.2.4** (Topkis, p. 18): for lattices `X₁, …, Xₙ` with `n ≥ 2`, a set is a sublattice
of the direct product exactly when it is the intersection of `n(n-1)/2` bivariate sublattices. -/
theorem lemma_2_2_4 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (hn : 2 ≤ Fintype.card ι) (S : Set (∀ i, X i)) :
    IsSublattice S ↔ ∃ B : Fin (Fintype.card ι * (Fintype.card ι - 1) / 2) → Set (∀ i, X i),
      (∀ k, IsBivariateSet (B k) ∧ IsSublattice (B k)) ∧ S = ⋂ k, B k := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hn
  constructor
  · intro hS
    let e := Fintype.equivFinOfCardEq (card_unordered_pairs ι)
    let C : {s : Sym2 ι // ¬s.IsDiag} → Set (∀ i, X i) := fun s =>
      bivariateSet s.1.out.1 s.1.out.2
        ((fun x : ∀ i, X i => (x s.1.out.1, x s.1.out.2)) '' S)
    refine ⟨fun k => C (e.symm k), fun k => ⟨⟨_, _, ?_, _, rfl⟩,
      isSublattice_bivariateSet (isSublattice_image_pair hS _ _)⟩, ?_⟩
    · exact out_fst_ne_out_snd _
    · rw [e.symm.surjective.iInter_comp C]
      ext x
      rw [mem_iff_forall_pair hS, ← forall_unordered_pairs_iff
        fun i j ⟨y, hy, h1, h2⟩ => ⟨y, hy, h2, h1⟩, Set.mem_iInter]
      exact forall_congr' fun s =>
        ⟨fun ⟨y, hy, h1, h2⟩ => ⟨y, hy, Prod.ext h1 h2⟩,
          fun ⟨y, hy, h⟩ => ⟨y, hy, congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  · rintro ⟨B, hB, rfl⟩
    exact lemma_2_2_2 fun k => (hB k).2

/-! ### Bimonotone hulls and bimonotone sets -/

/-- The first **bimonotone hull** `H₁(S)`, the union of the sets `[x₁, ∞) × (-∞, x₂]` over the
points `(x₁, x₂)` of `S` (Topkis, p. 18). -/
def bimonotoneHull₁ {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) : Set (X × Y) :=
  ⋃ s ∈ S, Set.Ici s.1 ×ˢ Set.Iic s.2

/-- The second **bimonotone hull** `H₂(S)`, the union of the sets `(-∞, x₁] × [x₂, ∞)` over the
points `(x₁, x₂)` of `S` (Topkis, p. 19). -/
def bimonotoneHull₂ {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) : Set (X × Y) :=
  ⋃ s ∈ S, Set.Iic s.1 ×ˢ Set.Ici s.2

/-- Membership in the first bimonotone hull. -/
theorem mem_bimonotoneHull₁ {X Y : Type*} [Preorder X] [Preorder Y] {S : Set (X × Y)} {z : X × Y} :
    z ∈ bimonotoneHull₁ S ↔ ∃ s ∈ S, s.1 ≤ z.1 ∧ z.2 ≤ s.2 := by
  simp only [bimonotoneHull₁, Set.mem_iUnion, Set.mem_prod, Set.mem_Ici, Set.mem_Iic, exists_prop]

/-- Membership in the second bimonotone hull. -/
theorem mem_bimonotoneHull₂ {X Y : Type*} [Preorder X] [Preorder Y] {S : Set (X × Y)} {z : X × Y} :
    z ∈ bimonotoneHull₂ S ↔ ∃ s ∈ S, z.1 ≤ s.1 ∧ s.2 ≤ z.2 := by
  simp only [bimonotoneHull₂, Set.mem_iUnion, Set.mem_prod, Set.mem_Ici, Set.mem_Iic, exists_prop]

/-- A set is contained in both of its bimonotone hulls. -/
theorem subset_bimonotoneHull {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) :
    S ⊆ bimonotoneHull₁ S ∧ S ⊆ bimonotoneHull₂ S :=
  ⟨fun z hz => mem_bimonotoneHull₁.2 ⟨z, hz, le_rfl, le_rfl⟩,
    fun z hz => mem_bimonotoneHull₂.2 ⟨z, hz, le_rfl, le_rfl⟩⟩

/-- A **bimonotone** subset of a product of two partially ordered sets (Topkis, p. 20): either
`[x₁, ∞) × (-∞, x₂] ⊆ S` for each point of `S`, or `(-∞, x₁] × [x₂, ∞) ⊆ S` for each point
of `S`. -/
def IsBimonotone {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) : Prop :=
  (∀ s ∈ S, Set.Ici s.1 ×ˢ Set.Iic s.2 ⊆ S) ∨ ∀ s ∈ S, Set.Iic s.1 ×ˢ Set.Ici s.2 ⊆ S

/-- **Bimonotone sets and hulls** (Topkis, p. 20): a set is bimonotone exactly when it equals one of
its bimonotone hulls. -/
theorem claim_2_2_bimonotone_iff_hull {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) :
    IsBimonotone S ↔ S = bimonotoneHull₁ S ∨ S = bimonotoneHull₂ S := by
  refine or_congr ⟨fun h => ?_, fun h s hs => ?_⟩ ⟨fun h => ?_, fun h s hs => ?_⟩
  · exact (subset_bimonotoneHull S).1.antisymm (Set.iUnion₂_subset h)
  · conv_rhs => rw [h]
    exact Set.subset_biUnion_of_mem (u := fun s : X × Y => Set.Ici s.1 ×ˢ Set.Iic s.2) hs
  · exact (subset_bimonotoneHull S).2.antisymm (Set.iUnion₂_subset h)
  · conv_rhs => rw [h]
    exact Set.subset_biUnion_of_mem (u := fun s : X × Y => Set.Iic s.1 ×ˢ Set.Ici s.2) hs

/-- **Hulls are bimonotone** (Topkis, p. 20). -/
theorem claim_2_2_hull_bimonotone {X Y : Type*} [Preorder X] [Preorder Y] (S : Set (X × Y)) :
    IsBimonotone (bimonotoneHull₁ S) ∧ IsBimonotone (bimonotoneHull₂ S) := by
  refine ⟨Or.inl fun s hs z hz => ?_, Or.inr fun s hs z hz => ?_⟩
  · obtain ⟨t, ht, h1, h2⟩ := mem_bimonotoneHull₁.1 hs
    exact mem_bimonotoneHull₁.2 ⟨t, ht, h1.trans hz.1, le_trans hz.2 h2⟩
  · obtain ⟨t, ht, h1, h2⟩ := mem_bimonotoneHull₂.1 hs
    exact mem_bimonotoneHull₂.2 ⟨t, ht, le_trans hz.1 h1, h2.trans hz.2⟩

/-- **Hulls are smallest** (Topkis, p. 20): a bimonotone set that contains `S` contains at least one
of the two bimonotone hulls of `S`. -/
theorem claim_2_2_hull_minimal {X Y : Type*} [Preorder X] [Preorder Y] {S T : Set (X × Y)}
    (hT : IsBimonotone T) (hST : S ⊆ T) : bimonotoneHull₁ S ⊆ T ∨ bimonotoneHull₂ S ⊆ T :=
  hT.imp (fun h => Set.iUnion₂_subset fun s hs => h s (hST hs))
    fun h => Set.iUnion₂_subset fun s hs => h s (hST hs)

/-- **Bimonotone sets in chains** (Topkis, p. 20): every bimonotone subset of a product of two
chains is a sublattice. -/
theorem claim_2_2_bimonotone_chains {X Y : Type*} [LinearOrder X] [LinearOrder Y] {S : Set (X × Y)}
    (hS : IsBimonotone S) : IsSublattice S := by
  rw [claim_2_2_isSublattice_iff]
  rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases hS with h | h
  · refine ⟨?_, ?_⟩
    · rcases le_total b d with hbd | hbd
      · exact h _ hy ⟨le_sup_right, (sup_eq_right.2 hbd).le⟩
      · exact h _ hx ⟨le_sup_left, (sup_eq_left.2 hbd).le⟩
    · rcases le_total a c with hac | hac
      · exact h _ hx ⟨(inf_eq_left.2 hac).ge, inf_le_left⟩
      · exact h _ hy ⟨(inf_eq_right.2 hac).ge, inf_le_right⟩
  · refine ⟨?_, ?_⟩
    · rcases le_total a c with hac | hac
      · exact h _ hy ⟨(sup_eq_right.2 hac).le, le_sup_right⟩
      · exact h _ hx ⟨(sup_eq_left.2 hac).le, le_sup_left⟩
    · rcases le_total b d with hbd | hbd
      · exact h _ hx ⟨inf_le_left, (inf_eq_left.2 hbd).ge⟩
      · exact h _ hy ⟨inf_le_right, (inf_eq_right.2 hbd).ge⟩

/-- **Hulls in chains** (Topkis, p. 20): in a product of two chains the bimonotone hulls of any set
are sublattices. -/
theorem claim_2_2_hull_chains {X Y : Type*} [LinearOrder X] [LinearOrder Y] (S : Set (X × Y)) :
    IsSublattice (bimonotoneHull₁ S) ∧ IsSublattice (bimonotoneHull₂ S) :=
  ⟨claim_2_2_bimonotone_chains (claim_2_2_hull_bimonotone S).1,
    claim_2_2_bimonotone_chains (claim_2_2_hull_bimonotone S).2⟩

/-- **A hull that is not a sublattice** (Topkis, pp. 19-20): with `X₁ = X₂ = ℝ²` and
`S = {(0,1,0,1), (1,0,1,0)}`, both points are in both bimonotone hulls, their join `(1,1,1,1)` and
their meet `(0,0,0,0)` are in neither. Hence the hulls, which are bimonotone sets, are not
sublattices. -/
theorem claim_2_2_hull_not_sublattice :
    let p : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), (0, 1))
    let q : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (1, 0))
    let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p, q}
    (p ⊔ q = ((1, 1), (1, 1)) ∧ p ⊓ q = ((0, 0), (0, 0))) ∧
    (p ⊔ q ∉ bimonotoneHull₁ S ∧ p ⊓ q ∉ bimonotoneHull₁ S) ∧
    (p ⊔ q ∉ bimonotoneHull₂ S ∧ p ⊓ q ∉ bimonotoneHull₂ S) ∧
    (IsBimonotone (bimonotoneHull₁ S) ∧ ¬IsSublattice (bimonotoneHull₁ S)) ∧
    IsBimonotone (bimonotoneHull₂ S) ∧ ¬IsSublattice (bimonotoneHull₂ S) := by
  intro p q S
  have hsup : p ⊔ q = ((1, 1), (1, 1)) := by
    simp only [p, q, Prod.mk_sup_mk]; norm_num
  have hinf : p ⊓ q = ((0, 0), (0, 0)) := by
    simp only [p, q, Prod.mk_inf_mk]; norm_num
  have h1 : p ⊔ q ∉ bimonotoneHull₁ S := by
    rw [hsup, mem_bimonotoneHull₁]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1 h2
  have h2 : p ⊓ q ∉ bimonotoneHull₁ S := by
    rw [hinf, mem_bimonotoneHull₁]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1
  have h3 : p ⊔ q ∉ bimonotoneHull₂ S := by
    rw [hsup, mem_bimonotoneHull₂]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1
  have h4 : p ⊓ q ∉ bimonotoneHull₂ S := by
    rw [hinf, mem_bimonotoneHull₂]
    rintro ⟨_, rfl | rfl, h1, h2⟩ <;> norm_num [p, q, Prod.mk_le_mk] at h1 h2
  have hs := subset_bimonotoneHull S
  have hp : p ∈ S := Or.inl rfl
  have hq : q ∈ S := Or.inr rfl
  exact ⟨⟨hsup, hinf⟩, ⟨h1, h2⟩, ⟨h3, h4⟩,
    ⟨(claim_2_2_hull_bimonotone S).1, fun h => h1 (h.supClosed (hs.1 hp) (hs.1 hq))⟩,
    (claim_2_2_hull_bimonotone S).2, fun h => h3 (h.supClosed (hs.2 hp) (hs.2 hq))⟩

/-! ### Lemma 2.2.5 -/

/-- **Lemma 2.2.5(a)** (Topkis, p. 19): the bimonotone hulls of a sublattice of a product of two
lattices are sublattices. -/
theorem lemma_2_2_5_a {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) :
    IsSublattice (bimonotoneHull₁ S) ∧ IsSublattice (bimonotoneHull₂ S) := by
  simp only [claim_2_2_isSublattice_iff, mem_bimonotoneHull₁, mem_bimonotoneHull₂]
  constructor
  · rintro x ⟨s, hs, h1, h2⟩ y ⟨t, ht, h3, h4⟩
    exact ⟨⟨s ⊔ t, hS.supClosed hs ht, sup_le_sup h1 h3, sup_le_sup h2 h4⟩,
      ⟨s ⊓ t, hS.infClosed hs ht, inf_le_inf h1 h3, inf_le_inf h2 h4⟩⟩
  · rintro x ⟨s, hs, h1, h2⟩ y ⟨t, ht, h3, h4⟩
    exact ⟨⟨s ⊔ t, hS.supClosed hs ht, sup_le_sup h1 h3, sup_le_sup h2 h4⟩,
      ⟨s ⊓ t, hS.infClosed hs ht, inf_le_inf h1 h3, inf_le_inf h2 h4⟩⟩

/-- **Lemma 2.2.5(b)** (Topkis, p. 19): a section of a sublattice `S` of `X₁ × X₂` contains each
element of the projection of `S` on `X₁` that lies between two elements of the section. -/
theorem lemma_2_2_5_b {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) {y : Y} {a b : X} (ha : a ∈ sectionAt S y) (hb : b ∈ sectionAt S y) :
    Set.Icc a b ∩ Prod.fst '' S ⊆ sectionAt S y := by
  rintro _ ⟨⟨haz, hzb⟩, ⟨z, w⟩, hzw, rfl⟩
  have h := hS.infClosed hb (hS.supClosed ha hzw)
  rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 haz, inf_eq_right.2 hzb,
    inf_eq_left.2 le_sup_left] at h

/-- **Lemma 2.2.5(b)**, second part (Topkis, p. 19): if the infimum `a` and the supremum `b` of the
section exist in `X₁` and are in the section, then the section is the part of the projection of `S`
in the closed interval `[a, b]`. -/
theorem lemma_2_2_5_b_interval {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) {y : Y} {a b : X} (ha : IsGLB (sectionAt S y) a)
    (ha' : a ∈ sectionAt S y) (hb : IsLUB (sectionAt S y) b) (hb' : b ∈ sectionAt S y) :
    sectionAt S y = Set.Icc a b ∩ Prod.fst '' S :=
  Set.Subset.antisymm (fun x hx => ⟨⟨ha.1 hx, hb.1 hx⟩, (x, y), hx, rfl⟩) (lemma_2_2_5_b hS ha' hb')

/-- **Lemma 2.2.5(c)** (Topkis, p. 19): a sublattice of a product of two lattices is the
intersection of its two bimonotone hulls and the direct product of its two projections. -/
theorem lemma_2_2_5_c {X Y : Type*} [Lattice X] [Lattice Y] {S : Set (X × Y)}
    (hS : IsSublattice S) :
    S = bimonotoneHull₁ S ∩ bimonotoneHull₂ S ∩ (Prod.fst '' S) ×ˢ (Prod.snd '' S) := by
  refine Set.Subset.antisymm (fun z hz => ⟨⟨(subset_bimonotoneHull S).1 hz,
    (subset_bimonotoneHull S).2 hz⟩, ⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩) ?_
  rintro z ⟨⟨h1, h2⟩, ⟨u, hu, huz⟩, v, hv, hvz⟩
  obtain ⟨s, hs, hs1, hs2⟩ := mem_bimonotoneHull₁.1 h1
  obtain ⟨t, ht, ht1, ht2⟩ := mem_bimonotoneHull₂.1 h2
  have hz : z = (u ⊔ s) ⊓ (v ⊔ t) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_inf, Prod.fst_sup, Prod.fst_sup, huz, sup_eq_left.2 hs1,
        inf_eq_left.2 (ht1.trans le_sup_right)]
    · rw [Prod.snd_inf, Prod.snd_sup, Prod.snd_sup, hvz, sup_eq_left.2 ht2,
        inf_eq_right.2 (hs2.trans le_sup_right)]
  rw [hz]
  exact hS.infClosed (hS.supClosed hu hs) (hS.supClosed hv ht)

/-! ### Bimonotone subsets of a finite product and Theorem 2.2.1 -/

/-- A **bimonotone** subset of a product (Topkis, p. 20): a bivariate set whose generator is
bimonotone. -/
def IsBimonotoneSet {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] (S : Set (∀ i, X i)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ L : Set (X i × X j), IsBimonotone L ∧ S = bivariateSet i j L

/-- **Bimonotone sets, pointwise**: `S` is bimonotone exactly when, for some distinct `i` and `j`,
it contains with `x` each `y` that is no smaller at `i` and no larger at `j`. -/
theorem isBimonotoneSet_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    (S : Set (∀ i, X i)) :
    IsBimonotoneSet S ↔ ∃ i j, i ≠ j ∧ ∀ x ∈ S, ∀ y : ∀ i, X i, x i ≤ y i → y j ≤ x j → y ∈ S := by
  classical
  constructor
  · rintro ⟨i, j, hij, L, hL | hL, rfl⟩
    · exact ⟨i, j, hij, fun x hx y h1 h2 => hL _ hx ⟨h1, h2⟩⟩
    · exact ⟨j, i, hij.symm, fun x hx y h1 h2 => hL _ hx ⟨h2, h1⟩⟩
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, hij, (fun x : ∀ i, X i => (x i, x j)) '' S, Or.inl ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ ⟨a, b⟩ ⟨ha, hb⟩
      refine ⟨Function.update (Function.update x i a) j b, h x hx _ ?_ ?_, ?_⟩
      · rw [Function.update_of_ne hij, Function.update_self]
        exact ha
      · rw [Function.update_self]
        exact hb
      · simp only [Function.update_of_ne hij, Function.update_self]
    · refine Set.Subset.antisymm (fun x hx => ⟨x, hx, rfl⟩) ?_
      rintro y ⟨x, hx, hxy⟩
      exact h x hx y (congrArg Prod.fst hxy).le (congrArg Prod.snd hxy).ge

/-- **Bimonotone subsets of a product of chains** (Topkis, pp. 20, 24) are sublattices. -/
theorem IsBimonotoneSet.isSublattice {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsBimonotoneSet S) : IsSublattice S := by
  obtain ⟨i, j, -, L, hL, rfl⟩ := hS
  exact isSublattice_bivariateSet (claim_2_2_bimonotone_chains hL)

/-- **Theorem 2.2.1**, pointwise form (Topkis, pp. 20-21): a point belongs to a sublattice of a
finite product exactly when each of its components belongs to the projection on that factor and,
for each ordered pair of distinct indices `i`, `j`, some element of the sublattice is no larger at
`i` and no smaller at `j`. -/
theorem mem_iff_forall_hull {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) (x : ∀ i, X i) :
    x ∈ S ↔ (∀ i j, i ≠ j → ∃ y ∈ S, y i ≤ x i ∧ x j ≤ y j) ∧ ∀ i, ∃ y ∈ S, y i = x i := by
  refine ⟨fun hx => ⟨fun i j _ => ⟨x, hx, le_rfl, le_rfl⟩, fun i => ⟨x, hx, rfl⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩
  refine mem_of_forall_pair hS fun i j => ?_
  obtain ⟨u, hu, hui⟩ := h2 i
  by_cases hij : i = j
  · subst hij
    exact ⟨u, hu, hui, hui⟩
  obtain ⟨v, hv, hvj⟩ := h2 j
  obtain ⟨s, hs, hs1, hs2⟩ := h1 i j hij
  obtain ⟨t, ht, ht1, ht2⟩ := h1 j i (Ne.symm hij)
  refine ⟨(u ⊔ s) ⊓ (v ⊔ t), hS.infClosed (hS.supClosed hu hs) (hS.supClosed hv ht), ?_, ?_⟩
  · rw [Pi.inf_apply, Pi.sup_apply, Pi.sup_apply, hui, sup_eq_left.2 hs1,
      inf_eq_left.2 (ht2.trans le_sup_right)]
  · rw [Pi.inf_apply, Pi.sup_apply, Pi.sup_apply, hvj, sup_eq_left.2 ht1,
      inf_eq_right.2 (hs2.trans le_sup_right)]

/-- The bimonotone set of **Theorem 2.2.1** that belongs to the ordered pair `i`, `j`: the points
that lie, in the factors `i` and `j`, in the first bimonotone hull of the projection of `S`. -/
def pairHull {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] (S : Set (∀ i, X i)) (i j : ι) :
    Set (∀ i, X i) :=
  bivariateSet i j (bimonotoneHull₁ ((fun x : ∀ i, X i => (x i, x j)) '' S))

/-- Membership in `pairHull`. -/
theorem mem_pairHull {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] {S : Set (∀ i, X i)}
    {i j : ι} {x : ∀ i, X i} : x ∈ pairHull S i j ↔ ∃ y ∈ S, y i ≤ x i ∧ x j ≤ y j := by
  rw [pairHull, bivariateSet, Set.mem_ofPred_eq, mem_bimonotoneHull₁, Set.exists_mem_image]

/-- For distinct indices `pairHull` is a bimonotone set, and it is a sublattice when `S` is. -/
theorem pairHull_spec {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {S : Set (∀ i, X i)}
    (hS : IsSublattice S) {i j : ι} (hij : i ≠ j) :
    IsBimonotoneSet (pairHull S i j) ∧ IsSublattice (pairHull S i j) :=
  ⟨⟨i, j, hij, _, (claim_2_2_hull_bimonotone _).1, rfl⟩,
    isSublattice_bivariateSet (lemma_2_2_5_a (isSublattice_image_pair hS i j)).1⟩

/-- **Theorem 2.2.1**, with the sets of the proof (Topkis, pp. 20-21): a sublattice is the
intersection of the bimonotone sublattices of all ordered pairs of distinct indices together with
the direct product of its projections. -/
theorem theorem_2_2_1_hulls {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    S = (⋂ (i) (j) (_ : i ≠ j), pairHull S i j) ∩
      Set.univ.pi fun i => (fun x : ∀ i, X i => x i) '' S := by
  ext x
  rw [mem_iff_forall_hull hS]
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_pairHull, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_image]

/-- **Theorem 2.2.1** (Topkis, pp. 20-21): for lattices `X₁, …, Xₙ` with `n ≥ 1`, a set `S` is a
sublattice of the direct product exactly when it is the intersection of `n(n-1)` bimonotone
sublattices together with the direct product of the projections of `S`, where each projection is a
sublattice. -/
theorem theorem_2_2_1 {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} [∀ i, Lattice (X i)]
    (S : Set (∀ i, X i)) :
    IsSublattice S ↔ ∃ B : Fin (Fintype.card ι * (Fintype.card ι - 1)) → Set (∀ i, X i),
      (∀ k, IsBimonotoneSet (B k) ∧ IsSublattice (B k)) ∧
      (∀ i, IsSublattice ((fun x : ∀ i, X i => x i) '' S)) ∧
      S = (⋂ k, B k) ∩ Set.univ.pi fun i => (fun x : ∀ i, X i => x i) '' S := by
  classical
  constructor
  · intro hS
    let e := Fintype.equivFinOfCardEq (card_ordered_pairs ι)
    let C : {p : ι × ι // p.1 ≠ p.2} → Set (∀ i, X i) := fun p => pairHull S p.1.1 p.1.2
    refine ⟨fun k => C (e.symm k), fun k => pairHull_spec hS (e.symm k).2,
      isSublattice_image_eval hS, ?_⟩
    rw [e.symm.surjective.iInter_comp C]
    conv_lhs => rw [theorem_2_2_1_hulls hS]
    congr 1
    ext x
    simp only [Set.mem_iInter, C, Subtype.forall, Prod.forall]
  · rintro ⟨B, hB, hP, hS⟩
    rw [hS]
    exact (lemma_2_2_2 fun k => (hB k).2).inter (example_2_2_5_d hP)

/-- **Theorem 2.2.1 for chains** (Topkis, pp. 20-21): for chains the bimonotone sets and the
projections are sublattices without further conditions, so `S` is a sublattice exactly when it is
the intersection of `n(n-1)` bimonotone sets and a direct product of subsets of the factors. -/
theorem theorem_2_2_1_chains {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i)) :
    IsSublattice S ↔ ∃ B : Fin (Fintype.card ι * (Fintype.card ι - 1)) → Set (∀ i, X i),
      (∀ k, IsBimonotoneSet (B k)) ∧ ∃ P : ∀ i, Set (X i), S = (⋂ k, B k) ∩ Set.univ.pi P := by
  constructor
  · intro hS
    obtain ⟨B, hB, -, h⟩ := (theorem_2_2_1 S).1 hS
    exact ⟨B, fun k => (hB k).1, _, h⟩
  · rintro ⟨B, hB, P, rfl⟩
    exact (lemma_2_2_2 fun k => (hB k).isSublattice).inter
      (example_2_2_5_d fun i => example_2_2_5_b (P i))

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Separable functions and systems of inequalities

Topkis, *Supermodularity and Complementarity*, pp. 25-26: Lemma 2.2.7 on separable
sublattice-generating functions, and Example 2.2.7 on systems of inequality constraints whose
solutions form a sublattice of `ℝⁿ`.
-/

namespace Topkis.Lattices

/-! ### Lemma 2.2.7 -/

/-- A real-valued function on a finite product is **separable** (Topkis, p. 25) when it is a sum of
functions of the single components. -/
def IsSeparable {ι : Type*} [Fintype ι] {X : ι → Type*} (f : (∀ i, X i) → ℝ) : Prop :=
  ∃ g : ∀ i, X i → ℝ, ∀ x, f x = ∑ i, g i (x i)

/-- The value of a separable sum when the components `i` and `j` are set to `a` and `b`: a part for
each of the two components and a remainder that does not depend on `a` and `b`. -/
theorem separable_sum_update_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (g : ∀ i, X i → ℝ) (x : ∀ i, X i) {i j : ι} (hij : i ≠ j) :
    ∃ R : ℝ, ∀ a b, ∑ k, g k (Function.update (Function.update x i a) j b k) =
      g i a + g j b + R := by
  refine ⟨∑ k ∈ (Finset.univ \ {j}) \ {i}, g k (x k), fun a b => ?_⟩
  have h1 : ∀ k, g k (Function.update (Function.update x i a) j b k) =
      Function.update (Function.update (fun k => g k (x k)) i (g i a)) j (g j b) k := by
    intro k
    by_cases hj : k = j
    · subst hj
      simp only [Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      by_cases hi : k = i
      · subst hi
        simp only [Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_update_of_mem (by simp [hij] : i ∈ Finset.univ \ {j})]
  ring

/-- **The core of Lemma 2.2.7** (Topkis, p. 25): if a separable function on a nonempty product of
chains is sublattice-generating, then for distinct `i` and `j` it is impossible that both terms
strictly increase somewhere, and impossible that both strictly decrease somewhere. -/
theorem separable_pair_opposite {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    [Nonempty (∀ i, X i)] {g : ∀ i, X i → ℝ}
    (hf : IsSublatticeGenerating fun x : ∀ i, X i => ∑ i, g i (x i)) {i j : ι} (hij : i ≠ j) :
    (Antitone (g i) ∨ Antitone (g j)) ∧ (Monotone (g i) ∨ Monotone (g j)) := by
  classical
  obtain ⟨p⟩ := ‹Nonempty (∀ i, X i)›
  obtain ⟨R, hR⟩ := separable_sum_update_pair g p hij
  have hmin := isSublatticeGenerating_iff_min_le.1 hf
  have hlat : ∀ {a b : X i} {c d : X j}, a < b → c < d →
      Function.update (Function.update p i b) j c ⊔ Function.update (Function.update p i a) j d =
        Function.update (Function.update p i b) j d ∧
      Function.update (Function.update p i b) j c ⊓ Function.update (Function.update p i a) j d =
        Function.update (Function.update p i a) j c := by
    intro a b c d hab hcd
    constructor <;> funext k
    · rw [Pi.sup_apply]
      by_cases hj : k = j
      · subst hj
        simp only [Function.update_self, sup_eq_right.2 hcd.le]
      · simp only [Function.update_of_ne hj]
        by_cases hi : k = i
        · subst hi
          simp only [Function.update_self, sup_eq_left.2 hab.le]
        · simp only [Function.update_of_ne hi, sup_idem]
    · rw [Pi.inf_apply]
      by_cases hj : k = j
      · subst hj
        simp only [Function.update_self, inf_eq_left.2 hcd.le]
      · simp only [Function.update_of_ne hj]
        by_cases hi : k = i
        · subst hi
          simp only [Function.update_self, inf_eq_right.2 hab.le]
        · simp only [Function.update_of_ne hi, inf_idem]
  constructor
  · by_contra h
    simp only [Antitone, not_or, not_forall, not_le] at h
    obtain ⟨⟨a, b, hab, h1⟩, c, d, hcd, h2⟩ := h
    have hab' : a < b := hab.lt_of_ne fun h => by simp [h] at h1
    have hcd' : c < d := hcd.lt_of_ne fun h => by simp [h] at h2
    have h3 := (hmin (Function.update (Function.update p i b) j c)
      (Function.update (Function.update p i a) j d)).2
    rw [(hlat hab' hcd').2] at h3
    simp only [hR] at h3
    rcases min_le_iff.1 h3 with h3 | h3 <;> linarith
  · by_contra h
    simp only [Monotone, not_or, not_forall, not_le] at h
    obtain ⟨⟨a, b, hab, h1⟩, c, d, hcd, h2⟩ := h
    have hab' : a < b := hab.lt_of_ne fun h => by simp [h] at h1
    have hcd' : c < d := hcd.lt_of_ne fun h => by simp [h] at h2
    have h3 := (hmin (Function.update (Function.update p i b) j c)
      (Function.update (Function.update p i a) j d)).1
    rw [(hlat hab' hcd').1] at h3
    simp only [hR] at h3
    rcases min_le_iff.1 h3 with h3 | h3 <;> linarith

/-- **Lemma 2.2.7** (Topkis, p. 25): a real-valued separable sublattice-generating function on the
direct product of a finite nonempty collection of chains is univariate or bimonotone. -/
theorem lemma_2_2_7 {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {f : (∀ i, X i) → ℝ} (hsep : IsSeparable f) (hf : IsSublatticeGenerating f) :
    IsUnivariate f ∨ IsBimonotoneFun f := by
  obtain ⟨g, hg⟩ := hsep
  obtain rfl : f = fun x => ∑ i, g i (x i) := funext hg
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases isEmpty_or_nonempty (∀ i, X i) with hX | hX
  · exact Or.inl ⟨i₀, fun x => (hX.false x).elim⟩
  have hopp := fun i j (hij : i ≠ j) => separable_pair_opposite hf hij
  have hconst : ∀ i, Monotone (g i) → Antitone (g i) → ∀ a b, g i a = g i b := fun i h1 h2 a b =>
    (le_total a b).elim (fun h => (h1 h).antisymm (h2 h)) fun h => (h2 h).antisymm (h1 h)
  have huni : ∀ i, (∀ k, k ≠ i → Monotone (g k) ∧ Antitone (g k)) →
      IsUnivariate fun x : ∀ i, X i => ∑ i, g i (x i) := fun i h =>
    ⟨i, fun x y hxy => Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = i
      · subst hk
        rw [hxy k rfl]
      · exact hconst k (h k hk).1 (h k hk).2 _ _⟩
  by_cases h1 : ∃ i, ¬Antitone (g i)
  · obtain ⟨i, hi⟩ := h1
    have hi' : ∀ k, k ≠ i → Antitone (g k) := fun k hk => (hopp k i hk).1.resolve_right hi
    by_cases h2 : ∃ j, ¬Monotone (g j)
    · obtain ⟨j, hj⟩ := h2
      have hj' : ∀ k, k ≠ j → Monotone (g k) := fun k hk => (hopp k j hk).2.resolve_right hj
      by_cases hij : i = j
      · subst hij
        exact Or.inl (huni i fun k hk => ⟨hj' k hk, hi' k hk⟩)
      · refine Or.inr ⟨i, j, hij, fun x y hxi hxj => Finset.sum_le_sum fun k _ => ?_⟩
        by_cases hki : k = i
        · subst hki
          exact hj' k hij hxi
        · by_cases hkj : k = j
          · subst hkj
            exact hi' k hki hxj
          · exact (hconst k (hj' k hkj) (hi' k hki) _ _).le
    · push Not at h2
      exact Or.inl (huni i fun k hk => ⟨h2 k, hi' k hk⟩)
  · push Not at h1
    by_cases h2 : ∃ j, ¬Monotone (g j)
    · obtain ⟨j, hj⟩ := h2
      exact Or.inl (huni j fun k hk => ⟨(hopp k j hk).2.resolve_right hj, h1 k⟩)
    · push Not at h2
      exact Or.inl (huni i₀ fun k _ => ⟨h2 k, h1 k⟩)

/-! ### Example 2.2.7 -/

/-- Real numbers satisfy the condition on the range in Theorem 2.2.2. -/
theorem real_exists_isGLB (s : Set ℝ) (hs : s.Nonempty) (hb : BddBelow s) : ∃ a, IsGLB s a :=
  ⟨_, isGLB_csInf hs hb⟩

/-- A real-valued **bimonotone** function of two variables (Topkis, p. 25): increasing in one and
decreasing in the other. -/
def IsBimonotoneTwo {X Y : Type*} [LE X] [LE Y] (F : X → Y → ℝ) : Prop :=
  (∀ a a' b b', a ≤ a' → b' ≤ b → F a b ≤ F a' b') ∨ ∀ a a' b b', a' ≤ a → b ≤ b' → F a b ≤ F a' b'

/-- **Example 2.2.7(a)** (Topkis, p. 25), for any chains: the solutions of a system of constraints
`0 ≤ gᵢ(xᵢ)` and `0 ≤ fᵢⱼ(xᵢ, xⱼ)`, `i ≠ j`, with each `fᵢⱼ` bimonotone, form a sublattice. -/
theorem example_2_2_7_a_chains {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    (g : ∀ i, X i → ℝ) {F : ∀ i j, X i → X j → ℝ} (hF : ∀ i j, i ≠ j → IsBimonotoneTwo (F i j)) :
    IsSublattice {x : ∀ i, X i | (∀ i, 0 ≤ g i (x i)) ∧ ∀ i j, i ≠ j → 0 ≤ F i j (x i) (x j)} := by
  have h1 : ∀ i, IsSublattice (levelSet (fun x : ∀ i, X i => g i (x i)) 0) := fun i =>
    theorem_2_2_2_c ⟨i, fun x y hxy => by rw [hxy i rfl]⟩ 0
  have h2 : ∀ i j, i ≠ j → IsSublattice (levelSet (fun x : ∀ i, X i => F i j (x i) (x j)) 0) := by
    intro i j hij
    refine theorem_2_2_2_d ?_ 0
    rcases hF i j hij with h | h
    · exact ⟨i, j, hij, fun x y h1 h2 => h _ _ _ _ h1 h2⟩
    · exact ⟨j, i, hij.symm, fun x y h1 h2 => h _ _ _ _ h2 h1⟩
  constructor
  · exact fun x hx y hy => ⟨fun i => (h1 i).supClosed (hx.1 i) (hy.1 i),
      fun i j hij => (h2 i j hij).supClosed (hx.2 i j hij) (hy.2 i j hij)⟩
  · exact fun x hx y hy => ⟨fun i => (h1 i).infClosed (hx.1 i) (hy.1 i),
      fun i j hij => (h2 i j hij).infClosed (hx.2 i j hij) (hy.2 i j hij)⟩

/-- **Example 2.2.7(a)** (Topkis, p. 25): the solutions in `ℝⁿ` of a system of constraints
`0 ≤ gᵢ(xᵢ)` and `0 ≤ fᵢⱼ(xᵢ, xⱼ)`, `i ≠ j`, with each `fᵢⱼ` bimonotone, form a sublattice. -/
theorem example_2_2_7_a {n : ℕ} (g : Fin n → ℝ → ℝ) {F : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hF : ∀ i j, i ≠ j → IsBimonotoneTwo (F i j)) :
    IsSublattice {x : Fin n → ℝ | (∀ i, 0 ≤ g i (x i)) ∧ ∀ i j, i ≠ j → 0 ≤ F i j (x i) (x j)} :=
  example_2_2_7_a_chains g hF

/-- **Example 2.2.7(a)**, converse (Topkis, pp. 25-26): for `n ≥ 1`, the real-valued
sublattice-generating functions on `ℝⁿ` that are bounded above are exactly the pointwise infima of
`n²` functions that are bounded above: a function `gᵢ(xᵢ)` for each `i`, and for each ordered pair
of distinct `i`, `j` a function `fᵢⱼ(xᵢ, xⱼ)` that is increasing in `xᵢ` and decreasing in `xⱼ`. -/
theorem example_2_2_7_a_converse {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ℝ) → ℝ) :
    (IsSublatticeGenerating f ∧ BddAbove (Set.range f)) ↔
      ∃ (g : Fin n → ℝ → ℝ) (F : Fin n → Fin n → ℝ → ℝ → ℝ),
        (∀ i, BddAbove (Set.range (g i))) ∧
        (∀ i j, i ≠ j → (∃ M, ∀ a b, F i j a b ≤ M) ∧
          ∀ a a' b b', a ≤ a' → b' ≤ b → F i j a b ≤ F i j a' b') ∧
        ∀ x, IsGLB ({r | ∃ i, r = g i (x i)} ∪ {r | ∃ i j, i ≠ j ∧ r = F i j (x i) (x j)})
          (f x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · rintro ⟨hf, hb⟩
    obtain ⟨G, u, hG, hu, hinf⟩ := theorem_2_2_2_b_explicit real_exists_isGLB hf hb
    refine ⟨fun i t => u i fun _ => t, fun i j a b => G i j (Function.update (fun _ => a) j b),
      fun i => ?_, fun i j hij => ⟨?_, fun a a' b b' h1 h2 => ?_⟩, fun x => ?_⟩
    · obtain ⟨M, hM⟩ := (hu i).2.2
      exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM ⟨_, rfl⟩⟩
    · obtain ⟨M, hM⟩ := (hG i j).2.2
      exact ⟨M, fun a b => hM ⟨_, rfl⟩⟩
    · refine (hG i j).1 _ _ ?_ ?_
      · simpa only [Function.update_of_ne hij] using h1
      · simpa only [Function.update_self] using h2
    · have h1 : ∀ i, u i (fun _ => x i) = u i x := fun i =>
        (hu i).1 fun k hk => by rw [Set.mem_singleton_iff.1 hk]
      have h2 : ∀ i j, i ≠ j → G i j (Function.update (fun _ => x i) j (x j)) = G i j x := by
        intro i j hij
        refine le_antisymm ((hG i j).1 _ _ ?_ ?_) ((hG i j).1 _ _ ?_ ?_)
        all_goals simp only [Function.update_of_ne hij, Function.update_self, le_refl]
      have h3 := hinf x
      rw [Set.union_comm] at h3
      convert h3 using 2
      · simp only [h1]
      · ext r
        exact exists₂_congr fun i j => and_congr_right fun hij =>
          iff_of_eq (congrArg _ (h2 i j hij))
  · rintro ⟨g, F, hg, hF, hinf⟩
    constructor
    · have h : IsPointwiseInf (A := Fin n ⊕ {p : Fin n × Fin n // p.1 ≠ p.2})
          (Sum.elim (fun i x => g i (x i)) fun p x => F p.1.1 p.1.2 (x p.1.1) (x p.1.2)) f := by
        intro x
        convert hinf x using 1
        ext r
        constructor
        · rintro ⟨i | ⟨⟨i, j⟩, hij⟩, rfl⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨i, j, hij, rfl⟩
        · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
          · exact ⟨Sum.inl i, rfl⟩
          · exact ⟨Sum.inr ⟨(i, j), hij⟩, rfl⟩
      refine lemma_2_2_6_a h fun a => ?_
      rcases a with i | ⟨⟨i, j⟩, hij⟩
      · exact theorem_2_2_2_c ⟨i, fun x y hxy => by simp only [Sum.elim_inl, hxy i rfl]⟩
      · exact theorem_2_2_2_d ⟨i, j, hij, fun x y h1 h2 => (hF i j hij).2 _ _ _ _ h1 h2⟩
    · obtain ⟨M, hM⟩ := hg ⟨0, hn⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ((hinf x).1 (Or.inl ⟨⟨0, hn⟩, rfl⟩)).trans (hM ⟨_, rfl⟩)

/-- **Example 2.2.7(a)**, the system of `n²` inequalities (Topkis, pp. 25-26): each level set of a
sublattice-generating function on `ℝⁿ` that is bounded above is the solution set of a system of `n`
constraints on one component and `n(n-1)` constraints on two components, each of the latter
increasing in one component and decreasing in the other. The functions do not depend on the
level. -/
theorem example_2_2_7_a_system {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : IsSublatticeGenerating f) (hb : BddAbove (Set.range f)) :
    ∃ (g : Fin n → ℝ → ℝ) (F : Fin n → Fin n → ℝ → ℝ → ℝ),
      (∀ i, BddAbove (Set.range (g i))) ∧
      (∀ i j, i ≠ j → (∃ M, ∀ a b, F i j a b ≤ M) ∧
        ∀ a a' b b', a ≤ a' → b' ≤ b → F i j a b ≤ F i j a' b') ∧
      ∀ y, levelSet f y =
        {x | (∀ i, y ≤ g i (x i)) ∧ ∀ i j, i ≠ j → y ≤ F i j (x i) (x j)} := by
  obtain ⟨g, F, hg, hF, hinf⟩ := (example_2_2_7_a_converse hn f).1 ⟨hf, hb⟩
  refine ⟨g, F, hg, hF, fun y => Set.ext fun x => ⟨fun hx => ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩⟩
  · exact le_trans hx ((hinf x).1 (Or.inl ⟨i, rfl⟩))
  · exact le_trans hx ((hinf x).1 (Or.inr ⟨i, j, hij, rfl⟩))
  · rintro ⟨h1, h2⟩
    refine (hinf x).2 ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact h1 i
    · exact h2 i j hij

/-- A system of constraints `bⱼ ≤ fⱼ(x)` has a sublattice of solutions for every right-hand side
exactly when each `fⱼ` is sublattice-generating. -/
theorem system_isSublattice_iff {X J : Type*} [Lattice X] (f : J → X → ℝ) :
    (∀ b : J → ℝ, IsSublattice {x | ∀ j, b j ≤ f j x}) ↔ ∀ j, IsSublatticeGenerating (f j) := by
  constructor
  · intro h j
    refine isSublatticeGenerating_iff_min_le.2 fun x y => ?_
    have h1 := h fun j => min (f j x) (f j y)
    have hx : x ∈ {z | ∀ j, min (f j x) (f j y) ≤ f j z} := fun j => min_le_left _ _
    have hy : y ∈ {z | ∀ j, min (f j x) (f j y) ≤ f j z} := fun j => min_le_right _ _
    exact ⟨h1.supClosed hx hy j, h1.infClosed hx hy j⟩
  · exact fun h b => ⟨fun x hx y hy j => (h j (b j)).supClosed (hx j) (hy j),
      fun x hx y hy j => (h j (b j)).infClosed (hx j) (hy j)⟩

/-- **Example 2.2.7(b)**, one inequality (Topkis, p. 26): the linear function `x ↦ a · x` on `ℝⁿ`
is sublattice-generating exactly when `a`, if it has more than one nonzero component, has exactly
two, of opposite signs. -/
theorem linear_isSublatticeGenerating_iff {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    IsSublatticeGenerating (fun x : ι → ℝ => ∑ i, a i * x i) ↔
      (1 < {i | a i ≠ 0}.ncard → {i | a i ≠ 0}.ncard = 2 ∧ ∃ i j, 0 < a i ∧ a j < 0) := by
  classical
  constructor
  · intro h hcard
    have hopp : ∀ i j, i ≠ j → (a i ≤ 0 ∨ a j ≤ 0) ∧ (0 ≤ a i ∨ 0 ≤ a j) := by
      intro i j hij
      have h1 := separable_pair_opposite (X := fun _ : ι => ℝ) (g := fun i t => a i * t) h hij
      refine ⟨h1.1.imp (fun h => ?_) fun h => ?_, h1.2.imp (fun h => ?_) fun h => ?_⟩ <;>
        simpa using h zero_le_one
    obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 hcard
    have key : ∀ i j, i ≠ j → 0 < a i → a j < 0 → {i | a i ≠ 0} = {i, j} := by
      intro i j hij hi hj
      ext k
      constructor
      · intro hk
        by_contra hk'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk'
        rcases lt_or_gt_of_ne hk with h1 | h1
        · exact ((hopp k j hk'.2).2).elim (fun h => h.not_gt h1) fun h => h.not_gt hj
        · exact ((hopp k i hk'.1).1).elim (fun h => h.not_gt h1) fun h => h.not_gt hi
      · rintro (rfl | rfl)
        · exact hi.ne'
        · exact hj.ne
    rcases lt_or_gt_of_ne hi with h1 | h1
    · have h2 : 0 < a j := lt_of_le_of_ne ((hopp i j hij).2.resolve_left h1.not_ge) (Ne.symm hj)
      exact ⟨by rw [key j i hij.symm h2 h1, Set.ncard_pair hij.symm], j, i, h2, h1⟩
    · have h2 : a j < 0 := lt_of_le_of_ne ((hopp i j hij).1.resolve_left h1.not_ge) hj
      exact ⟨by rw [key i j hij h1 h2, Set.ncard_pair hij], i, j, h1, h2⟩
  · intro h
    by_cases hcard : 1 < {i | a i ≠ 0}.ncard
    · obtain ⟨h2, i, j, hi, hj⟩ := h hcard
      have hij : i ≠ j := by rintro rfl; exact lt_asymm hi hj
      have hset : ({i, j} : Set ι) = {i | a i ≠ 0} := by
        refine Set.eq_of_subset_of_ncard_le ?_ (by rw [h2, Set.ncard_pair hij]) (Set.toFinite _)
        rintro _ (rfl | rfl)
        · exact hi.ne'
        · exact hj.ne
      refine theorem_2_2_2_d ⟨i, j, hij, fun x y h1 h2 => Finset.sum_le_sum fun k _ => ?_⟩
      by_cases hk : a k = 0
      · rw [hk, zero_mul, zero_mul]
      · rcases (hset ▸ hk : k ∈ ({i, j} : Set ι)) with rfl | rfl
        · exact mul_le_mul_of_nonneg_left h1 hi.le
        · exact mul_le_mul_of_nonpos_left h2 hj.le
    · have hsub := (Set.ncard_le_one (Set.toFinite _)).1 (not_lt.1 hcard)
      by_cases hz : ∃ i, a i ≠ 0
      · obtain ⟨i, hi⟩ := hz
        refine theorem_2_2_2_c ⟨i, fun x y hxy => Finset.sum_congr rfl fun k _ => ?_⟩
        by_cases hk : a k = 0
        · rw [hk, zero_mul, zero_mul]
        · rw [hsub k hk i hi, hxy i rfl]
      · push Not at hz
        refine isSublatticeGenerating_iff_min_le.2 fun x y => ?_
        simp [hz]

/-- **Example 2.2.7(b)** (Topkis, p. 26): the solution set of the system `bⱼ ≤ aʲ · x`,
`j = 1, …, m`, is a sublattice of `ℝⁿ` for every `b` exactly when each `aʲ` with more than one
nonzero component has exactly two nonzero components, and these are of opposite signs. -/
theorem example_2_2_7_b {m n : ℕ} (a : Fin m → Fin n → ℝ) :
    (∀ b : Fin m → ℝ, IsSublattice {x : Fin n → ℝ | ∀ j, b j ≤ ∑ i, a j i * x i}) ↔
      ∀ j, 1 < {i | a j i ≠ 0}.ncard →
        {i | a j i ≠ 0}.ncard = 2 ∧ ∃ i i', 0 < a j i ∧ a j i' < 0 := by
  rw [system_isSublattice_iff fun j (x : Fin n → ℝ) => ∑ i, a j i * x i]
  exact forall_congr' fun j => linear_isSublatticeGenerating_iff (a j)

/-- **Example 2.2.7(c)** (Topkis, p. 26): selections of activities. If activity `i` requires each
activity in `A i`, then the set of indicator vectors of the feasible selections is a sublattice of
`ℝⁿ`; its constraint `0 ≤ x_{i'} - x_i` says that `x_i = 1` only if `x_{i'} = 1`. -/
theorem example_2_2_7_c {n : ℕ} (A : Fin n → Set (Fin n)) :
    IsSublattice {x : Fin n → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ i, ∀ i' ∈ A i, 0 ≤ x i' - x i} ∧
    ∀ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) →
      ((∀ i, ∀ i' ∈ A i, 0 ≤ x i' - x i) ↔ ∀ i, ∀ i' ∈ A i, x i = 1 → x i' = 1) := by
  refine ⟨⟨fun x hx y hy => ⟨fun i => ?_, fun i i' hi => ?_⟩,
    fun x hx y hy => ⟨fun i => ?_, fun i i' hi => ?_⟩⟩, fun x hx => ?_⟩
  · rcases max_choice (x i) (y i) with h | h
    · exact (h.symm ▸ hx.1 i : max (x i) (y i) = 0 ∨ max (x i) (y i) = 1)
    · exact (h.symm ▸ hy.1 i : max (x i) (y i) = 0 ∨ max (x i) (y i) = 1)
  · exact sub_nonneg.2 (sup_le_sup (sub_nonneg.1 (hx.2 i i' hi)) (sub_nonneg.1 (hy.2 i i' hi)))
  · rcases min_choice (x i) (y i) with h | h
    · exact (h.symm ▸ hx.1 i : min (x i) (y i) = 0 ∨ min (x i) (y i) = 1)
    · exact (h.symm ▸ hy.1 i : min (x i) (y i) = 0 ∨ min (x i) (y i) = 1)
  · exact sub_nonneg.2 (inf_le_inf (sub_nonneg.1 (hx.2 i i' hi)) (sub_nonneg.1 (hy.2 i i' hi)))
  · refine forall₃_congr fun i i' _ => ?_
    rcases hx i with h | h <;> rcases hx i' with h' | h' <;> rw [h, h'] <;> norm_num

/-- **Example 2.2.7(d)** (Topkis, p. 26): the edges `(i, j)`, `1 ≤ i < j ≤ n`, of an acyclic network
form a sublattice of `ℝ²`. -/
theorem example_2_2_7_d (n : ℕ) :
    IsSublattice {p : ℝ × ℝ | ∃ i j : ℤ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))} := by
  rw [claim_2_2_isSublattice_iff]
  rintro _ ⟨i, j, h1, h2, h3, rfl⟩ _ ⟨k, l, h4, h5, h6, rfl⟩
  refine ⟨⟨max i k, max j l, by omega, by omega, by omega, ?_⟩,
    ⟨min i k, min j l, by omega, by omega, by omega, ?_⟩⟩
  · rw [Prod.mk_sup_mk, Int.cast_max, Int.cast_max]
  · rw [Prod.mk_inf_mk, Int.cast_min, Int.cast_min]

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Increasable sets of indices and increasable covers

Topkis, *Supermodularity and Complementarity*, pp. 26-28: the sets of indices whose components can
strictly increase within a sublattice of a product of chains, the claims and examples about them,
and Theorem 2.2.3.

The product is `∀ i, X i` with each `X i` a linear order, and a set of indices is a `Set ι`.
`CorrespondsTo S x I y` says that `y` corresponds to the increasable set of indices `I` for `x`
in `S`. `exists_increasableCover_subset`, which the proof of Theorem 2.2.3(c) uses without comment,
finds an increasable cover inside any nonempty increasable set when there are finitely many indices.
-/

namespace Topkis.Lattices

/-! ### Definitions -/

/-- `y` **corresponds to** the set of indices `I` for `x` in `S` (Topkis, p. 27): `y` is in `S`,
`x ≤ y`, and the components at which `y` is strictly larger are those in `I`. -/
def CorrespondsTo {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i))
    (x : ∀ i, X i) (I : Set ι) (y : ∀ i, X i) : Prop :=
  y ∈ S ∧ x ≤ y ∧ ∀ i, x i < y i ↔ i ∈ I

/-- `I` is an **increasable set of indices** for `x` in `S` (Topkis, p. 27). -/
def IsIncreasable {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i))
    (x : ∀ i, X i) (I : Set ι) : Prop :=
  ∃ y, CorrespondsTo S x I y

/-- `I` is an **increasable cover** for `x` in `S` (Topkis, p. 27): a nonempty increasable set of
indices for which no nonempty proper subset is increasable. -/
def IsIncreasableCover {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] (S : Set (∀ i, X i))
    (x : ∀ i, X i) (I : Set ι) : Prop :=
  I.Nonempty ∧ IsIncreasable S x I ∧ ¬∃ J, IsIncreasable S x J ∧ ∅ ⊂ J ∧ J ⊂ I

/-- An increasable cover equals each nonempty increasable set that it contains. -/
theorem IsIncreasableCover.eq_of_subset {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} {I J : Set ι} (hI : IsIncreasableCover S x I)
    (hJ : IsIncreasable S x J) (hne : J.Nonempty) (hJI : J ⊆ I) : J = I := by
  by_contra h
  exact hI.2.2 ⟨J, hJ, Set.empty_ssubset.2 hne, hJI.ssubset_of_ne h⟩

/-- A point that corresponds to `I` agrees with `x` off `I`. -/
theorem CorrespondsTo.apply_eq {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x y : ∀ i, X i} {I : Set ι} (h : CorrespondsTo S x I y) {i : ι}
    (hi : i ∉ I) : y i = x i :=
  ((h.2.1 i).eq_or_lt.resolve_right fun h' => hi ((h.2.2 i).1 h')).symm

/-- Each point `y ≥ x` of `S` corresponds to the set of indices at which it is strictly larger. -/
theorem correspondsTo_setOf_lt {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x y : ∀ i, X i} (hy : y ∈ S) (hxy : x ≤ y) :
    CorrespondsTo S x {i | x i < y i} y :=
  ⟨hy, hxy, fun _ => Iff.rfl⟩

/-- The empty set is increasable for each point of `S`. -/
theorem isIncreasable_empty {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} (hx : x ∈ S) : IsIncreasable S x ∅ :=
  ⟨x, hx, le_rfl, fun i => iff_of_false (lt_irrefl _) (Set.notMem_empty i)⟩

/-- **Increasable covers as covers** (Topkis, p. 27): for `x` in `S`, an increasable cover is a set
that covers the empty set in the collection of all increasable sets, ordered by inclusion. -/
theorem claim_2_2_increasableCover_iff_covBy {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} (hx : x ∈ S) {I : Set ι} (hI : IsIncreasable S x I) :
    IsIncreasableCover S x I ↔
      (⟨∅, isIncreasable_empty hx⟩ : {J // IsIncreasable S x J}) ⋖ ⟨I, hI⟩ := by
  rw [claim_2_2_covers_iff]
  constructor
  · rintro ⟨hne, -, h⟩
    exact ⟨Set.empty_ssubset.2 hne, fun ⟨J, h1, h2⟩ => h ⟨J.1, J.2, h1, h2⟩⟩
  · rintro ⟨hne, h⟩
    exact ⟨Set.empty_ssubset.1 hne, hI, fun ⟨J, hJ, h1, h2⟩ => h ⟨⟨J, hJ⟩, h1, h2⟩⟩

/-- **The collection of increasable sets** (Topkis, p. 27): for a sublattice `S` of a product of
chains it is closed under union and intersection, so it is a sublattice of the power set of the
indices. -/
theorem claim_2_2_increasable_sublattice {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) (x : ∀ i, X i) :
    IsSublattice {I | IsIncreasable S x I} := by
  constructor
  · rintro I ⟨y, hy, hxy, hI⟩ J ⟨z, hz, hxz, hJ⟩
    refine ⟨y ⊔ z, hS.supClosed hy hz, le_sup_of_le_left hxy, fun i => ?_⟩
    rw [Pi.sup_apply, lt_sup_iff, hI, hJ]
    exact Iff.rfl
  · rintro I ⟨y, hy, hxy, hI⟩ J ⟨z, hz, hxz, hJ⟩
    refine ⟨y ⊓ z, hS.infClosed hy hz, le_inf hxy hxz, fun i => ?_⟩
    rw [Pi.inf_apply, lt_inf_iff, hI, hJ]
    exact Iff.rfl

/-- With finitely many indices, each nonempty increasable set contains an increasable cover. -/
theorem exists_increasableCover_subset {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)} {x : ∀ i, X i} {J : Set ι}
    (hJ : IsIncreasable S x J) (hne : J.Nonempty) : ∃ I ⊆ J, IsIncreasableCover S x I := by
  obtain ⟨I, hIJ, hI⟩ := (Set.toFinite {I : Set ι | IsIncreasable S x I ∧ I.Nonempty})
    |>.exists_le_minimal ⟨hJ, hne⟩
  exact ⟨I, hIJ, hI.prop.2, hI.prop.1, fun ⟨K, hK, h1, h2⟩ =>
    h2.not_subset (hI.2 ⟨hK, Set.empty_ssubset.1 h1⟩ h2.subset)⟩

/-- If a single index is increasable, each increasable cover that contains it is that singleton. -/
theorem IsIncreasableCover.eq_singleton {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} {I : Set ι} (hI : IsIncreasableCover S x I) {k : ι}
    (hk : IsIncreasable S x {k}) (hkI : k ∈ I) : I = {k} :=
  (hI.eq_of_subset hk (Set.singleton_nonempty k) (Set.singleton_subset_iff.2 hkI)).symm

/-- An increasable singleton is an increasable cover. -/
theorem isIncreasableCover_singleton {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} {x : ∀ i, X i} {k : ι} (hk : IsIncreasable S x {k}) :
    IsIncreasableCover S x {k} :=
  ⟨Set.singleton_nonempty k, hk, fun ⟨_, _, h1, h2⟩ =>
    h1.ne' (Set.ssubset_singleton_iff.1 h2)⟩

/-- A single index is increasable when the change of that component alone stays in the set. -/
theorem isIncreasable_singleton {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)} {x : ∀ i, X i} {k : ι} {a : X k} (ha : x k < a)
    (hS : Function.update x k a ∈ S) : IsIncreasable S x {k} := by
  refine ⟨_, hS, le_update_self_iff.2 ha.le, fun i => ?_⟩
  by_cases hi : i = k
  · subst hi
    simp [ha]
  · simp [hi]

/-! ### Theorem 2.2.3 -/

/-- **Theorem 2.2.3(a)** (Topkis, p. 27): distinct increasable covers for a point in a sublattice
of a product of chains are disjoint. -/
theorem theorem_2_2_3_a {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)}
    (hS : IsSublattice S) {x : ∀ i, X i} {I J : Set ι} (hI : IsIncreasableCover S x I)
    (hJ : IsIncreasableCover S x J) (hIJ : I ≠ J) : Disjoint I J := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h
  have hne : (I ∩ J).Nonempty := Set.nonempty_iff_ne_empty.2 h
  have hinc : IsIncreasable S x (I ∩ J) :=
    (claim_2_2_increasable_sublattice hS x).infClosed hI.2.1 hJ.2.1
  exact hIJ ((hI.eq_of_subset hinc hne Set.inter_subset_left).symm.trans
    (hJ.eq_of_subset hinc hne Set.inter_subset_right))

/-- **Theorem 2.2.3(b)** (Topkis, p. 27): if `x` and `y` in a sublattice `S` of a product of chains
correspond to distinct increasable covers for `x ⊓ y` in `S`, then the only elements of `S` whose
components are all taken from `x` or `y` are `x`, `y`, `x ⊔ y` and `x ⊓ y`. -/
theorem theorem_2_2_3_b {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] {S : Set (∀ i, X i)}
    (hS : IsSublattice S) {x y : ∀ i, X i} {I J : Set ι} (hI : IsIncreasableCover S (x ⊓ y) I)
    (hJ : IsIncreasableCover S (x ⊓ y) J) (hIJ : I ≠ J) (hx : CorrespondsTo S (x ⊓ y) I x)
    (hy : CorrespondsTo S (x ⊓ y) J y) :
    S ∩ Set.univ.pi (fun i => {x i, y i}) = {x, y, x ⊔ y, x ⊓ y} := by
  have hdisj := theorem_2_2_3_a hS hI hJ hIJ
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzbox⟩
    have hzi : ∀ i, z i = x i ∨ z i = y i := fun i => hzbox i (Set.mem_univ i)
    have hmz : x ⊓ y ≤ z := fun i => by
      rcases hzi i with h | h <;> rw [h]
      · exact inf_le_left
      · exact inf_le_right
    have hzK := correspondsTo_setOf_lt hz hmz
    have hlat := claim_2_2_increasable_sublattice hS (x ⊓ y)
    have key : ∀ {L : Set ι}, IsIncreasableCover S (x ⊓ y) L →
        (∀ i ∈ L, ¬(x ⊓ y) i < z i) ∨ ∀ i ∈ L, (x ⊓ y) i < z i := by
      intro L hL
      by_cases h : ({i | (x ⊓ y) i < z i} ∩ L).Nonempty
      · right
        have h1 := hL.eq_of_subset (hlat.infClosed ⟨z, hzK⟩ hL.2.1) h Set.inter_subset_right
        exact fun i hi => ((Set.ext_iff.1 h1 i).2 hi).1
      · exact Or.inl fun i hi hlt => h ⟨i, hlt, hi⟩
    have hoff : ∀ i, i ∉ I → i ∉ J → x i = y i := fun i h1 h2 =>
      (hx.apply_eq h1).trans (hy.apply_eq h2).symm
    have hIx : ∀ i ∈ I, (x ⊓ y) i = y i ∧ y i < x i := fun i hi => by
      have h1 := hy.apply_eq (Set.disjoint_left.1 hdisj hi)
      have h2 := (hx.2.2 i).2 hi
      rw [← h1] at h2
      exact ⟨h1.symm, h2⟩
    have hJy : ∀ i ∈ J, (x ⊓ y) i = x i ∧ x i < y i := fun i hi => by
      have h1 := hx.apply_eq (Set.disjoint_right.1 hdisj hi)
      have h2 := (hy.2.2 i).2 hi
      rw [← h1] at h2
      exact ⟨h1.symm, h2⟩
    have hlow : ∀ i, ¬(x ⊓ y) i < z i → z i = (x ⊓ y) i := fun i h =>
      (not_lt.1 h).antisymm (hmz i)
    have hIup : ∀ i ∈ I, (x ⊓ y) i < z i → z i = x i := fun i hi h =>
      (hzi i).resolve_right fun h' => by rw [h', (hIx i hi).1] at h; exact lt_irrefl _ h
    have hJup : ∀ i ∈ J, (x ⊓ y) i < z i → z i = y i := fun i hi h =>
      (hzi i).resolve_left fun h' => by rw [h', (hJy i hi).1] at h; exact lt_irrefl _ h
    have hext : ∀ w : ∀ i, X i, (∀ i ∈ I, z i = w i) → (∀ i ∈ J, z i = w i) →
        (∀ i, i ∉ I → i ∉ J → z i = w i) → z = w := fun w h1 h2 h3 => funext fun i => by
      by_cases hi : i ∈ I
      · exact h1 i hi
      · by_cases hj : i ∈ J
        · exact h2 i hj
        · exact h3 i hi hj
    have hzoff : ∀ i, i ∉ I → i ∉ J → z i = x i := fun i h1 h2 =>
      (hzi i).elim id fun h => h.trans (hoff i h1 h2).symm
    rcases key hI with h1 | h1 <;> rcases key hJ with h2 | h2
    · refine Or.inr (Or.inr (Or.inr (hext _ (fun i hi => hlow i (h1 i hi))
        (fun i hi => hlow i (h2 i hi)) fun i hi hj => ?_)))
      rw [hzoff i hi hj, Pi.inf_apply, ← hoff i hi hj, inf_idem]
    · refine Or.inr (Or.inl (hext _ (fun i hi => ?_) (fun i hi => hJup i hi (h2 i hi))
        fun i hi hj => (hzoff i hi hj).trans (hoff i hi hj)))
      exact (hlow i (h1 i hi)).trans (hIx i hi).1
    · refine Or.inl (hext _ (fun i hi => hIup i hi (h1 i hi)) (fun i hi => ?_) hzoff)
      exact (hlow i (h2 i hi)).trans (hJy i hi).1
    · refine Or.inr (Or.inr (Or.inl (hext _ (fun i hi => ?_) (fun i hi => ?_)
        fun i hi hj => ?_)))
      · rw [hIup i hi (h1 i hi), Pi.sup_apply, sup_eq_left.2 (hIx i hi).2.le]
      · rw [hJup i hi (h2 i hi), Pi.sup_apply, sup_eq_right.2 (hJy i hi).2.le]
      · rw [hzoff i hi hj, Pi.sup_apply, ← hoff i hi hj, sup_idem]
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨hx.1, fun i _ => Or.inl rfl⟩
    · exact ⟨hy.1, fun i _ => Or.inr rfl⟩
    · exact ⟨hS.supClosed hx.1 hy.1, fun i _ => max_choice (x i) (y i)⟩
    · exact ⟨hS.infClosed hx.1 hy.1, fun i _ => min_choice (x i) (y i)⟩

/-- **Theorem 2.2.3(c)** (Topkis, p. 28): let `x` and `y` be unordered elements of a sublattice `S`
of a finite product of chains, and let `B` be the set of elements of `S` whose components are all
taken from `x` or `y`. Then there are `z` and `w` in `B` that correspond to distinct increasable
covers for `x ⊓ y` in `B`, with `z ≤ x`, `w ≤ y`, `x < x ⊔ w`, `y < y ⊔ z`, and such that the
elements of `S` whose components are all taken from `z` or `w` are `z`, `w`, `z ⊔ w` and `z ⊓ w`.
The book also assumes that `B` is not `{x, y, x ⊔ y, x ⊓ y}`; this is not needed. -/
theorem theorem_2_2_3_c {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) {x y : ∀ i, X i} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) :
    ∃ z ∈ S ∩ Set.univ.pi (fun i => {x i, y i}), ∃ w ∈ S ∩ Set.univ.pi (fun i => {x i, y i}),
      S ∩ Set.univ.pi (fun i => {z i, w i}) = {z, w, z ⊔ w, z ⊓ w} ∧
      (∃ I J, I ≠ J ∧ IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I ∧
        IsIncreasableCover (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J ∧
        CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) I z ∧
        CorrespondsTo (S ∩ Set.univ.pi fun i => {x i, y i}) (x ⊓ y) J w) ∧
      z ≤ x ∧ w ≤ y ∧ x < x ⊔ w ∧ y < y ⊔ z := by
  set B : Set (∀ i, X i) := S ∩ Set.univ.pi fun i => {x i, y i} with hBdef
  have hB : IsSublattice B := hS.inter (example_2_2_5_d fun i => example_2_2_5_b _)
  have hxB : x ∈ B := ⟨hx, fun i _ => Or.inl rfl⟩
  have hyB : y ∈ B := ⟨hy, fun i _ => Or.inr rfl⟩
  have hxK := correspondsTo_setOf_lt hxB (inf_le_left : x ⊓ y ≤ x)
  have hyK := correspondsTo_setOf_lt hyB (inf_le_right : x ⊓ y ≤ y)
  have hx1 : ∀ i, (x ⊓ y) i < x i ↔ y i < x i := fun i => by
    rw [Pi.inf_apply, inf_lt_left, not_le]
  have hy1 : ∀ i, (x ⊓ y) i < y i ↔ x i < y i := fun i => by
    rw [Pi.inf_apply, inf_lt_right, not_le]
  have hxne : {i | (x ⊓ y) i < x i}.Nonempty := by
    rw [Pi.le_def] at hxy
    push Not at hxy
    exact hxy.imp fun i hi => (hx1 i).2 hi
  have hyne : {i | (x ⊓ y) i < y i}.Nonempty := by
    rw [Pi.le_def] at hyx
    push Not at hyx
    exact hyx.imp fun i hi => (hy1 i).2 hi
  obtain ⟨I, hIx, hI⟩ := exists_increasableCover_subset ⟨x, hxK⟩ hxne
  obtain ⟨J, hJy, hJ⟩ := exists_increasableCover_subset ⟨y, hyK⟩ hyne
  have hdisj : Disjoint I J := Set.disjoint_left.2 fun i hi hj =>
    lt_asymm ((hx1 i).1 (hIx hi)) ((hy1 i).1 (hJy hj))
  have hIJ : I ≠ J := by
    rintro rfl
    exact hI.1.ne_empty (disjoint_self.1 hdisj)
  obtain ⟨z, hz⟩ := hI.2.1
  obtain ⟨w, hw⟩ := hJ.2.1
  have hzx : z ≤ x := fun i => by
    by_cases hi : i ∈ I
    · have h1 : y i < x i := (hx1 i).1 (hIx hi)
      rcases hz.1.2 i (Set.mem_univ i) with h | h
      · exact le_of_eq h
      · exact (le_of_eq h).trans h1.le
    · exact (hz.apply_eq hi).trans_le inf_le_left
  have hwy : w ≤ y := fun i => by
    by_cases hi : i ∈ J
    · have h1 : x i < y i := (hy1 i).1 (hJy hi)
      rcases hw.1.2 i (Set.mem_univ i) with h | h
      · exact (le_of_eq h).trans h1.le
      · exact le_of_eq h
    · exact (hw.apply_eq hi).trans_le inf_le_right
  have hzw : z ⊓ w = x ⊓ y := funext fun i => by
    by_cases hi : i ∈ I
    · have h1 := hw.apply_eq (Set.disjoint_left.1 hdisj hi)
      rw [Pi.inf_apply, h1, inf_eq_right.2 (hz.2.1 i)]
    · rw [Pi.inf_apply, hz.apply_eq hi, inf_eq_left.2 (hw.2.1 i)]
  have hbox : S ∩ Set.univ.pi (fun i => {z i, w i}) = B ∩ Set.univ.pi fun i => {z i, w i} := by
    refine Set.Subset.antisymm (fun v hv => ⟨⟨hv.1, fun i _ => ?_⟩, hv.2⟩) fun v hv =>
      ⟨hv.1.1, hv.2⟩
    rcases hv.2 i (Set.mem_univ i) with h | h
    · rw [h]
      exact hz.1.2 i (Set.mem_univ i)
    · rw [h]
      exact hw.1.2 i (Set.mem_univ i)
  refine ⟨z, hz.1, w, hw.1, ?_, ⟨I, J, hIJ, hI, hJ, hz, hw⟩, hzx, hwy, ?_, ?_⟩
  · rw [hbox]
    rw [← hzw] at hI hJ hz hw
    exact theorem_2_2_3_b hB hI hJ hIJ hz hw
  · refine left_lt_sup.2 fun h => ?_
    obtain ⟨i, hi⟩ := hJ.1
    exact ((hw.2.2 i).2 hi).not_ge (le_inf (h i) (hwy i))
  · refine left_lt_sup.2 fun h => ?_
    obtain ⟨i, hi⟩ := hI.1
    exact ((hz.2.2 i).2 hi).not_ge (le_inf (hzx i) (h i))

/-! ### Examples of increasable covers -/

/-- **The whole product** (Topkis, p. 27): for `S` the whole product of chains, an increasable cover
consists of one index, and a point that corresponds to it differs from `x` in exactly one
component. -/
theorem claim_2_2_cover_univ {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {x : ∀ i, X i} {I : Set ι} (hI : IsIncreasableCover (Set.univ : Set (∀ i, X i)) x I) :
    ∃ k, I = {k} ∧ ∀ y, CorrespondsTo Set.univ x I y → ∀ i, y i ≠ x i ↔ i = k := by
  classical
  obtain ⟨k, hk⟩ := hI.1
  obtain ⟨y, hy⟩ := hI.2.1
  have h := hI.eq_singleton (isIncreasable_singleton ((hy.2.2 k).2 hk) (Set.mem_univ _)) hk
  refine ⟨k, h, fun z hz i => ?_⟩
  rw [← Set.mem_singleton_iff, ← h, ← hz.2.2 i, lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h => ⟨hz.2.1 i, h⟩, fun h => h.2⟩

/-- **Bivariate sets** (Topkis, p. 27): for a point `x` of a bivariate set, each increasable cover
consists of one or two indices, and at most one consists of two. -/
theorem claim_2_2_cover_bivariate {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)]
    {S : Set (∀ i, X i)} (hS : IsBivariateSet S) {x : ∀ i, X i} (hx : x ∈ S) :
    (∀ I, IsIncreasableCover S x I → I.ncard = 1 ∨ I.ncard = 2) ∧
      ∀ I J, IsIncreasableCover S x I → IsIncreasableCover S x J → I.ncard = 2 → J.ncard = 2 →
        I = J := by
  classical
  obtain ⟨i, j, hij, L, rfl⟩ := hS
  have key : ∀ I, IsIncreasableCover (bivariateSet i j L) x I → I.ncard = 1 ∨ I ⊆ {i, j} := by
    intro I hI
    by_cases h : I ⊆ {i, j}
    · exact Or.inr h
    · obtain ⟨k, hk, hk'⟩ := Set.not_subset.1 h
      obtain ⟨y, hy⟩ := hI.2.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk'
      have hmem : Function.update x k (y k) ∈ bivariateSet i j L := by
        rw [bivariateSet, Set.mem_ofPred_eq, Function.update_of_ne (Ne.symm hk'.1),
          Function.update_of_ne (Ne.symm hk'.2)]
        exact hx
      rw [hI.eq_singleton (isIncreasable_singleton ((hy.2.2 k).2 hk) hmem) hk]
      exact Or.inl (Set.ncard_singleton k)
  have htwo : ∀ I : Set ι, I ⊆ {i, j} → I.ncard = 2 → I = {i, j} := fun I h h2 =>
    Set.eq_of_subset_of_ncard_le h (by rw [h2, Set.ncard_pair hij]) (Set.toFinite _)
  constructor
  · intro I hI
    refine (key I hI).elim Or.inl fun h => ?_
    have h3 : I.ncard ≤ 2 := (Set.ncard_le_ncard h (Set.toFinite _)).trans_eq (Set.ncard_pair hij)
    have h4 : 0 < I.ncard := (Set.ncard_pos ((Set.toFinite _).subset h)).2 hI.1
    omega
  · intro I J hI hJ h1 h2
    rw [htwo I ((key I hI).resolve_left (by omega)) h1,
      htwo J ((key J hJ).resolve_left (by omega)) h2]

/-- **Euclidean space** (Topkis, p. 27): for `S = ℝⁿ` each set of indices is increasable, the
increasable covers are the sets with one index, and `y` corresponds to an increasable cover exactly
when `y = x + ε uⁱ` for some `ε > 0` and some index `i`. -/
theorem claim_2_2_cover_real {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    (∀ I, IsIncreasable (Set.univ : Set (ι → ℝ)) x I) ∧
    (∀ I, IsIncreasableCover (Set.univ : Set (ι → ℝ)) x I ↔ ∃ i, I = {i}) ∧
    ∀ y, (∃ I, IsIncreasableCover (Set.univ : Set (ι → ℝ)) x I ∧ CorrespondsTo Set.univ x I y) ↔
      ∃ ε > 0, ∃ i, y = x + Pi.single i ε := by
  classical
  have h1 : ∀ I, IsIncreasable (Set.univ : Set (ι → ℝ)) x I := fun I => by
    refine ⟨fun i => if i ∈ I then x i + 1 else x i, Set.mem_univ _, fun i => ?_, fun i => ?_⟩ <;>
      by_cases hi : i ∈ I <;> simp [hi]
  have h2 : ∀ I, IsIncreasableCover (Set.univ : Set (ι → ℝ)) x I ↔ ∃ i, I = {i} := by
    refine fun I => ⟨fun hI => ?_, ?_⟩
    · obtain ⟨k, hk, -⟩ := claim_2_2_cover_univ hI
      exact ⟨k, hk⟩
    · rintro ⟨i, rfl⟩
      exact isIncreasableCover_singleton (h1 _)
  refine ⟨h1, h2, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨I, hI, hy⟩
    obtain ⟨i, rfl⟩ := (h2 I).1 hI
    refine ⟨y i - x i, sub_pos.2 ((hy.2.2 i).2 rfl), i, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk, hy.apply_eq hk]
  · rintro ⟨ε, hε, i, rfl⟩
    refine ⟨{i}, (h2 _).2 ⟨i, rfl⟩, Set.mem_univ _, fun k => ?_, fun k => ?_⟩ <;>
      by_cases hk : k = i
    · subst hk
      simp [hε.le]
    · simp [hk]
    · subst hk
      simp [hε]
    · simp [hk]

/-- **Corresponding vectors** (Topkis, p. 27): a vector that corresponds to an increasable cover for
`x` need not cover `x`, and many vectors can correspond to one increasable cover. In `ℝⁿ` each
vector `x + ε uⁱ` with `ε > 0` corresponds to the cover `{i}`, distinct `ε` give distinct vectors,
and none of these vectors covers `x`. -/
theorem claim_2_2_corresponds_not_covBy {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    IsIncreasableCover (Set.univ : Set (ι → ℝ)) x {i} ∧
    (∀ ε > 0, CorrespondsTo (Set.univ : Set (ι → ℝ)) x {i} (x + Pi.single i ε) ∧
      ¬x ⋖ x + Pi.single i ε) ∧
    Function.Injective fun ε : ℝ => x + Pi.single i ε := by
  refine ⟨((claim_2_2_cover_real x).2.1 _).2 ⟨i, rfl⟩, fun ε hε => ⟨⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩,
    fun a b h => ?_⟩
  · exact le_add_of_nonneg_right (Pi.single_nonneg.2 hε.le)
  · intro k
    by_cases hk : k = i
    · subst hk
      simp [hε]
    · simp [hk]
  · intro h
    have hhalf : (0 : ι → ℝ) < Pi.single i (ε / 2) := Pi.single_pos.2 (by linarith)
    refine h.2 (c := x + Pi.single i (ε / 2)) (lt_add_of_pos_right _ hhalf) ?_
    have hsum : (Pi.single i ε : ι → ℝ) = Pi.single i (ε / 2) + Pi.single i (ε / 2) := by
      rw [← Pi.single_add, add_halves]
    rw [hsum, ← add_assoc]
    exact lt_add_of_pos_right _ hhalf
  · exact Pi.single_injective i (add_left_cancel h)

/-- **The set `x₁ = x₂`** (Topkis, p. 27): let `S` be the set of vectors with equal components at
two distinct indices `i` and `j`, and let `x` be in `S`. The increasable sets are the sets that are
disjoint from `{i, j}` or contain it; the increasable covers are `{i, j}` and the singletons of the
other indices; and `y` corresponds to an increasable cover exactly when, for some `ε > 0`,
`y = x + ε uᵏ` with `k` another index, or `y = x + ε uⁱ + ε uʲ`. -/
theorem claim_2_2_cover_equal_components {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {x : ι → ℝ} (hx : x i = x j) :
    let S : Set (ι → ℝ) := {x | x i = x j}
    (∀ I, IsIncreasable S x I ↔ Disjoint I {i, j} ∨ {i, j} ⊆ I) ∧
    (∀ I, IsIncreasableCover S x I ↔ I = {i, j} ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ I = {k}) ∧
    ∀ y, (∃ I, IsIncreasableCover S x I ∧ CorrespondsTo S x I y) ↔
      ∃ ε > 0, (∃ k, k ≠ i ∧ k ≠ j ∧ y = x + Pi.single k ε) ∨
        y = x + Pi.single i ε + Pi.single j ε := by
  classical
  intro S
  have h1 : ∀ I, IsIncreasable S x I ↔ Disjoint I {i, j} ∨ {i, j} ⊆ I := by
    intro I
    constructor
    · rintro ⟨y, hy, -, hI⟩
      have h : i ∈ I ↔ j ∈ I := by
        rw [← hI, ← hI, hx, (hy : y i = y j)]
      by_cases hi : i ∈ I
      · right
        rintro _ (rfl | rfl)
        · exact hi
        · exact h.1 hi
      · left
        rw [Set.disjoint_right]
        rintro _ (rfl | rfl)
        · exact hi
        · exact fun hj => hi (h.2 hj)
    · intro h
      have h' : i ∈ I ↔ j ∈ I := by
        rcases h with h | h
        · exact iff_of_false (Set.disjoint_right.1 h (Or.inl rfl))
            (Set.disjoint_right.1 h (Or.inr rfl))
        · exact iff_of_true (h (Or.inl rfl)) (h (Or.inr rfl))
      refine ⟨fun k => if k ∈ I then x k + 1 else x k, ?_, fun k => ?_, fun k => ?_⟩
      · by_cases hi : i ∈ I
        · simp [S, hi, h'.1 hi, hx]
        · simp [S, hi, mt h'.2 hi, hx]
      · by_cases hk : k ∈ I <;> simp [hk]
      · by_cases hk : k ∈ I <;> simp [hk]
  have hsing : ∀ k, k ≠ i → k ≠ j → IsIncreasable S x {k} := fun k hi hj =>
    (h1 _).2 (Or.inl (by simp [hi, hj]))
  have h2 : ∀ I, IsIncreasableCover S x I ↔ I = {i, j} ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ I = {k} := by
    intro I
    constructor
    · intro hI
      rcases (h1 I).1 hI.2.1 with h | h
      · obtain ⟨k, hk⟩ := hI.1
        have hk' := Set.disjoint_left.1 h hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk'
        exact Or.inr ⟨k, hk'.1, hk'.2, hI.eq_singleton (hsing k hk'.1 hk'.2) hk⟩
      · exact Or.inl (hI.eq_of_subset ((h1 _).2 (Or.inr subset_rfl)) ⟨i, Or.inl rfl⟩ h).symm
    · rintro (rfl | ⟨k, hi, hj, rfl⟩)
      · refine ⟨⟨i, Or.inl rfl⟩, (h1 _).2 (Or.inr subset_rfl), fun ⟨J, hJ, h3, h4⟩ => ?_⟩
        rcases (h1 J).1 hJ with h | h
        · exact h3.ne' (disjoint_self.1 (h.mono_right h4.subset))
        · exact h4.not_subset h
      · exact isIncreasableCover_singleton (hsing k hi hj)
  refine ⟨h1, h2, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨I, hI, hy⟩
    rcases (h2 I).1 hI with rfl | ⟨k, hi, hj, rfl⟩
    · refine ⟨y i - x i, sub_pos.2 ((hy.2.2 i).2 (Or.inl rfl)), Or.inr (funext fun k => ?_)⟩
      by_cases hki : k = i
      · subst hki
        simp [hij]
      · by_cases hkj : k = j
        · subst hkj
          have h3 : y i = y k := hy.1
          simp [hki, h3, hx]
        · have h3 : k ∉ ({i, j} : Set ι) := by simp [hki, hkj]
          simp [hki, hkj, hy.apply_eq h3]
    · refine ⟨y k - x k, sub_pos.2 ((hy.2.2 k).2 rfl), Or.inl ⟨k, hi, hj, funext fun l => ?_⟩⟩
      by_cases hl : l = k
      · subst hl
        simp
      · simp [hl, hy.apply_eq hl]
  · rintro ⟨ε, hε, ⟨k, hi, hj, rfl⟩ | rfl⟩
    · refine ⟨{k}, (h2 _).2 (Or.inr ⟨k, hi, hj, rfl⟩), ?_, fun l => ?_, fun l => ?_⟩
      · simp [S, hi.symm, hj.symm, hx]
      · by_cases hl : l = k
        · subst hl
          simp [hε.le]
        · simp [hl]
      · by_cases hl : l = k
        · subst hl
          simp [hε]
        · simp [hl]
    · refine ⟨{i, j}, (h2 _).2 (Or.inl rfl), ?_, fun l => ?_, fun l => ?_⟩
      · simp [S, hij, hij.symm, hx]
      · by_cases hli : l = i
        · subst hli
          simp [hij, hε.le]
        · by_cases hlj : l = j
          · subst hlj
            simp [hli, hε.le]
          · simp [hli, hlj]
      · by_cases hli : l = i
        · subst hli
          simp [hij, hε]
        · by_cases hlj : l = j
          · subst hlj
            simp [hli, hε]
          · simp [hli, hlj]

/-- The sublattice of the plane in the last example of p. 27 (Topkis): the nonpositive quadrant
together with the positive part of the diagonal. -/
def quadrantAndDiagonal : Set (Fin 2 → ℝ) :=
  {x | x 0 ≤ 0 ∧ x 1 ≤ 0} ∪ {x | x 0 = x 1 ∧ 0 < x 1}

/-- **Covers depend on the point** (Topkis, p. 27): the set `quadrantAndDiagonal` is a sublattice of
the plane. For `x₁ = x₂ ≥ 0` the only nonempty increasable set, and so the only increasable cover,
is `{1, 2}`; for `x₁ < 0`, `x₂ = 0` the only increasable cover is `{1}`; for `x₁ = 0`, `x₂ < 0` it
is `{2}`; and for `x₁ < 0`, `x₂ < 0` the increasable covers are `{1}` and `{2}`. (The indices in
Lean are `0` and `1`.) -/
theorem claim_2_2_cover_depends_on_point :
    IsSublattice quadrantAndDiagonal ∧
    (∀ x : Fin 2 → ℝ, x 0 = x 1 → 0 ≤ x 1 → ∀ I,
      ((IsIncreasable quadrantAndDiagonal x I ∧ I.Nonempty) ↔ I = {0, 1}) ∧
      (IsIncreasableCover quadrantAndDiagonal x I ↔ I = {0, 1})) ∧
    (∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 = 0 → ∀ I,
      IsIncreasableCover quadrantAndDiagonal x I ↔ I = {0}) ∧
    (∀ x : Fin 2 → ℝ, x 0 = 0 → x 1 < 0 → ∀ I,
      IsIncreasableCover quadrantAndDiagonal x I ↔ I = {1}) ∧
    ∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 < 0 → ∀ I,
      IsIncreasableCover quadrantAndDiagonal x I ↔ I = {0} ∨ I = {1} := by
  have h0 : ∀ x : Fin 2 → ℝ, x 0 < 0 → x 1 ≤ 0 → IsIncreasable quadrantAndDiagonal x {0} := by
    intro x h1 h2
    refine isIncreasable_singleton h1 (Or.inl ⟨?_, ?_⟩)
    · rw [Function.update_self]
    · rwa [Function.update_of_ne (by decide)]
  have h1 : ∀ x : Fin 2 → ℝ, x 0 ≤ 0 → x 1 < 0 → IsIncreasable quadrantAndDiagonal x {1} := by
    intro x h1 h2
    refine isIncreasable_singleton h2 (Or.inl ⟨?_, ?_⟩)
    · rwa [Function.update_of_ne (by decide)]
    · rw [Function.update_self]
  refine ⟨?_, fun x hx hx1 I => ?_, fun x hx0 hx1 I => ⟨fun hI => ?_, ?_⟩,
    fun x hx0 hx1 I => ⟨fun hI => ?_, ?_⟩, fun x hx0 hx1 I => ⟨fun hI => ?_, ?_⟩⟩
  · rw [claim_2_2_isSublattice_iff]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) y (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨Or.inl ⟨sup_le h1 h3, sup_le h2 h4⟩,
        Or.inl ⟨inf_le_of_left_le h1, inf_le_of_left_le h2⟩⟩
    · refine ⟨Or.inr ⟨?_, lt_sup_of_lt_right h4⟩,
        Or.inl ⟨inf_le_of_left_le h1, inf_le_of_left_le h2⟩⟩
      rw [Pi.sup_apply, Pi.sup_apply, sup_eq_right.2 (h1.trans (h3 ▸ h4.le)),
        sup_eq_right.2 (h2.trans h4.le), h3]
    · refine ⟨Or.inr ⟨?_, lt_sup_of_lt_left h2⟩,
        Or.inl ⟨inf_le_of_right_le h3, inf_le_of_right_le h4⟩⟩
      rw [Pi.sup_apply, Pi.sup_apply, sup_eq_left.2 (h3.trans (h1 ▸ h2.le)),
        sup_eq_left.2 (h4.trans h2.le), h1]
    · refine ⟨Or.inr ⟨?_, lt_sup_of_lt_left h2⟩, Or.inr ⟨?_, lt_inf_iff.2 ⟨h2, h4⟩⟩⟩
      · rw [Pi.sup_apply, Pi.sup_apply, h1, h3]
      · rw [Pi.inf_apply, Pi.inf_apply, h1, h3]
  · have key : ∀ I, IsIncreasable quadrantAndDiagonal x I → I.Nonempty → I = {0, 1} := by
      rintro I ⟨y, hy, hxy, hI⟩ ⟨k, hk⟩
      have hk' := (hI k).2 hk
      have h2 : ∀ l, x l < y l := by
        rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · fin_cases k
          · exact absurd hk' (not_lt.2 (h3.trans (hx1.trans_eq hx.symm)))
          · exact absurd hk' (not_lt.2 (h4.trans hx1))
        · intro l
          fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at hk' ⊢ <;>
            linarith
      ext l
      refine ⟨fun _ => ?_, fun _ => (hI l).1 (h2 l)⟩
      fin_cases l <;> simp
    have hinc : IsIncreasable quadrantAndDiagonal x {0, 1} := by
      refine ⟨fun k => x k + 1, Or.inr ⟨congrArg (· + 1) hx, add_pos_of_nonneg_of_pos hx1 one_pos⟩,
        fun k => ?_, fun k => ?_⟩
      · linarith
      · refine iff_of_true (by linarith) ?_
        fin_cases k <;> simp
    refine ⟨⟨fun h => key I h.1 h.2, ?_⟩, fun h => key I h.2.1 h.1, ?_⟩
    · rintro rfl
      exact ⟨hinc, ⟨0, Or.inl rfl⟩⟩
    · rintro rfl
      exact ⟨⟨0, Or.inl rfl⟩, hinc, fun ⟨J, hJ, h1, h2⟩ =>
        h2.ne (key J hJ (Set.empty_ssubset.1 h1))⟩
  · refine hI.eq_singleton (h0 x hx0 hx1.le) ?_
    obtain ⟨k, hk⟩ := hI.1
    obtain ⟨y, hy, hxy, hI'⟩ := hI.2.1
    have hk' := (hI' k).2 hk
    fin_cases k
    · exact hk
    · refine (hI' 0).1 ?_
      simp only [Fin.mk_one] at hk'
      rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  · rintro rfl
    exact isIncreasableCover_singleton (h0 x hx0 hx1.le)
  · refine hI.eq_singleton (h1 x hx0.le hx1) ?_
    obtain ⟨k, hk⟩ := hI.1
    obtain ⟨y, hy, hxy, hI'⟩ := hI.2.1
    have hk' := (hI' k).2 hk
    fin_cases k
    · refine (hI' 1).1 ?_
      simp only [Fin.zero_eta] at hk'
      rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    · exact hk
  · rintro rfl
    exact isIncreasableCover_singleton (h1 x hx0.le hx1)
  · obtain ⟨k, hk⟩ := hI.1
    fin_cases k
    · exact Or.inl (hI.eq_singleton (h0 x hx0 hx1.le) hk)
    · exact Or.inr (hI.eq_singleton (h1 x hx0.le hx1) hk)
  · rintro (rfl | rfl)
    · exact isIncreasableCover_singleton (h0 x hx0 hx1.le)
    · exact isIncreasableCover_singleton (h1 x hx0.le hx1)

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complete lattices and subcomplete sublattices

Topkis, *Supermodularity and Complementarity*, Section 2.3, p. 29, the text before the interval
topology, and the remark on intersections with closed intervals on p. 40.

The book calls a lattice complete when each *nonempty* subset has a supremum and an infimum, so the
empty lattice is complete. Two forms are used here.

* `IsCompleteLatticeOn S`: the subset `S` of a partially ordered set is a complete lattice in its
  own order, suprema and infima being taken within `S`.
* `IsSubcomplete S` (module `Basics`): suprema and infima are those of the ambient lattice.
  `IsSubcomplete (Set.univ : Set α)` says that the lattice `α` itself is complete.

For a nonempty lattice the second notion with `S = Set.univ` is the same as carrying a Mathlib
`CompleteLattice` structure (`claim_2_3_complete_iff_completeLattice`).
-/

namespace Topkis.Lattices

/-- The subset `S` of a partially ordered set is a **complete lattice** in the order it inherits
(Topkis, p. 29): each nonempty subset of `S` has a least upper bound within `S` and a greatest lower
bound within `S`. They may differ from the bounds in the whole space. -/
structure IsCompleteLatticeOn {α : Type*} [PartialOrder α] (S : Set α) : Prop where
  exists_sup : ∀ A ⊆ S, A.Nonempty → ∃ s, IsLeast (upperBounds A ∩ S) s
  exists_inf : ∀ A ⊆ S, A.Nonempty → ∃ s, IsGreatest (lowerBounds A ∩ S) s

/-- A nonempty subset that is a complete lattice in its own order has a greatest element
(Topkis, p. 29). -/
theorem IsCompleteLatticeOn.exists_isGreatest {α : Type*} [PartialOrder α] {S : Set α}
    (h : IsCompleteLatticeOn S) (hne : S.Nonempty) : ∃ g, IsGreatest S g := by
  obtain ⟨g, hg, -⟩ := h.exists_sup S subset_rfl hne
  exact ⟨g, hg.2, hg.1⟩

/-- A nonempty subset that is a complete lattice in its own order has a least element
(Topkis, p. 29). -/
theorem IsCompleteLatticeOn.exists_isLeast {α : Type*} [PartialOrder α] {S : Set α}
    (h : IsCompleteLatticeOn S) (hne : S.Nonempty) : ∃ g, IsLeast S g := by
  obtain ⟨g, hg, -⟩ := h.exists_inf S subset_rfl hne
  exact ⟨g, hg.2, hg.1⟩

/-- A nonempty subcomplete sublattice has a greatest element (Topkis, p. 29). -/
theorem IsSubcomplete.exists_isGreatest {α : Type*} [Lattice α] {S : Set α}
    (h : IsSubcomplete S) (hne : S.Nonempty) : ∃ g, IsGreatest S g := by
  obtain ⟨g, hg, hl⟩ := h.exists_isLUB S subset_rfl hne
  exact ⟨g, hg, hl.1⟩

/-- A nonempty subcomplete sublattice has a least element (Topkis, p. 29). -/
theorem IsSubcomplete.exists_isLeast {α : Type*} [Lattice α] {S : Set α}
    (h : IsSubcomplete S) (hne : S.Nonempty) : ∃ g, IsLeast S g := by
  obtain ⟨g, hg, hl⟩ := h.exists_isGLB S subset_rfl hne
  exact ⟨g, hg, hl.1⟩

/-- A least upper bound of a nonempty subset of a subcomplete sublattice lies in it. -/
theorem IsSubcomplete.isLUB_mem {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) {s : α} (hs : IsLUB A s) : s ∈ S := by
  obtain ⟨g, hg, hl⟩ := h.exists_isLUB A hA hne
  exact hs.unique hl ▸ hg

/-- A greatest lower bound of a nonempty subset of a subcomplete sublattice lies in it. -/
theorem IsSubcomplete.isGLB_mem {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) {s : α} (hs : IsGLB A s) : s ∈ S := by
  obtain ⟨g, hg, hl⟩ := h.exists_isGLB A hA hne
  exact hs.unique hl ▸ hg

/-- The empty set is (vacuously) subcomplete. -/
theorem completeness_empty {α : Type*} [Lattice α] : IsSubcomplete (∅ : Set α) :=
  ⟨⟨fun _ h => h.elim, fun _ h => h.elim⟩,
    fun _ hA hne => (hne.mono hA).elim fun _ h => h.elim,
    fun _ hA hne => (hne.mono hA).elim fun _ h => h.elim⟩

/-- A one-point set is a subcomplete sublattice. -/
theorem completeness_singleton {α : Type*} [Lattice α] (a : α) : IsSubcomplete ({a} : Set α) := by
  refine ⟨⟨supClosed_singleton, infClosed_singleton⟩, fun A hA hne => ⟨a, rfl, ?_⟩,
    fun A hA hne => ⟨a, rfl, ?_⟩⟩
  · rw [(Set.Nonempty.subset_singleton_iff hne).1 hA]; exact isLUB_singleton
  · rw [(Set.Nonempty.subset_singleton_iff hne).1 hA]; exact isGLB_singleton

/-- The intersection of two subcomplete sublattices is a subcomplete sublattice. -/
theorem IsSubcomplete.inter {α : Type*} [Lattice α] {S T : Set α} (hS : IsSubcomplete S)
    (hT : IsSubcomplete T) : IsSubcomplete (S ∩ T) := by
  refine ⟨⟨hS.isSublattice.supClosed.inter hT.isSublattice.supClosed,
    hS.isSublattice.infClosed.inter hT.isSublattice.infClosed⟩, fun A hA hne => ?_,
    fun A hA hne => ?_⟩
  · obtain ⟨s, hs, hl⟩ := hS.exists_isLUB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hT.isLUB_mem (fun x hx => (hA hx).2) hne hl⟩, hl⟩
  · obtain ⟨s, hs, hl⟩ := hS.exists_isGLB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hT.isGLB_mem (fun x hx => (hA hx).2) hne hl⟩, hl⟩

/-- The direct product of subcomplete sublattices is a subcomplete sublattice of the direct product
of the lattices. -/
theorem completeness_pi {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {S : ∀ i, Set (X i)}
    (h : ∀ i, IsSubcomplete (S i)) : IsSubcomplete (Set.univ.pi S) := by
  refine ⟨⟨fun x hx y hy i hi => (h i).isSublattice.supClosed (hx i hi) (hy i hi),
    fun x hx y hy i hi => (h i).isSublattice.infClosed (hx i hi) (hy i hi)⟩,
    fun A hA hne => ?_, fun A hA hne => ?_⟩
  · have key : ∀ i, ∃ s ∈ S i, IsLUB (Function.eval i '' A) s := fun i =>
      (h i).exists_isLUB _ (by rintro _ ⟨x, hx, rfl⟩; exact hA hx i trivial) (hne.image _)
    choose s hs hl using key
    exact ⟨s, fun i _ => hs i, isLUB_pi.2 hl⟩
  · have key : ∀ i, ∃ s ∈ S i, IsGLB (Function.eval i '' A) s := fun i =>
      (h i).exists_isGLB _ (by rintro _ ⟨x, hx, rfl⟩; exact hA hx i trivial) (hne.image _)
    choose s hs hl using key
    exact ⟨s, fun i _ => hs i, isGLB_pi.2 hl⟩

/-- A finite sublattice of a lattice is subcomplete (Topkis, p. 29, from Lemma 2.2.1). -/
theorem claim_2_3_finite_subcomplete {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S)
    (hfin : S.Finite) : IsSubcomplete S := by
  refine ⟨hS, fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨F, rfl⟩ := (hfin.subset hA).exists_finset_coe
    have hF : F.Nonempty := by simpa using hne
    exact ⟨F.sup' hF id, hS.supClosed.finsetSup'_mem hF fun i hi => hA hi, F.isLUB_sup' hF⟩
  · obtain ⟨F, rfl⟩ := (hfin.subset hA).exists_finset_coe
    have hF : F.Nonempty := by simpa using hne
    exact ⟨F.inf' hF id, hS.infClosed.finsetInf'_mem hF fun i hi => hA hi, F.isGLB_inf' hF⟩

/-- Every sublattice of a finite lattice is subcomplete (Topkis, p. 29). -/
theorem claim_2_3_sublattice_of_finite {α : Type*} [Lattice α] [Finite α] {S : Set α}
    (hS : IsSublattice S) : IsSubcomplete S :=
  claim_2_3_finite_subcomplete hS S.toFinite

/-- A finite lattice is complete (Topkis, p. 29, from Lemma 2.2.1). -/
theorem claim_2_3_finite_complete {α : Type*} [Lattice α] [Finite α] :
    IsSubcomplete (Set.univ : Set α) :=
  claim_2_3_sublattice_of_finite isSublattice_univ

/-- In a Mathlib complete lattice the whole space is subcomplete, so every theorem of this project
about a nonempty subcomplete sublattice applies to a `CompleteLattice` type. -/
theorem completeness_univ {α : Type*} [CompleteLattice α] : IsSubcomplete (Set.univ : Set α) :=
  ⟨isSublattice_univ, fun A _ _ => ⟨sSup A, trivial, isLUB_sSup A⟩,
    fun A _ _ => ⟨sInf A, trivial, isGLB_sInf A⟩⟩

/-- For the whole lattice, being complete in its own order and being subcomplete are the same. -/
theorem completeness_univ_iff {α : Type*} [Lattice α] :
    IsCompleteLatticeOn (Set.univ : Set α) ↔ IsSubcomplete (Set.univ : Set α) := by
  constructor
  · intro h
    refine ⟨isSublattice_univ, fun A hA hne => ?_, fun A hA hne => ?_⟩
    · obtain ⟨s, hs⟩ := h.exists_sup A hA hne
      exact ⟨s, trivial, by simpa [IsLUB] using hs⟩
    · obtain ⟨s, hs⟩ := h.exists_inf A hA hne
      exact ⟨s, trivial, by simpa [IsGLB] using hs⟩
  · intro h
    refine ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩
    · obtain ⟨s, -, hs⟩ := h.exists_isLUB A hA hne
      exact ⟨s, by simpa [IsLUB] using hs⟩
    · obtain ⟨s, -, hs⟩ := h.exists_isGLB A hA hne
      exact ⟨s, by simpa [IsGLB] using hs⟩

/-- The book's completeness (each nonempty subset has a supremum and an infimum, Topkis p. 29) is,
for a nonempty lattice, the same as Mathlib's: there is a `CompleteLattice` structure with the same
order. -/
theorem claim_2_3_complete_iff_completeLattice {α : Type*} [L : Lattice α] [Nonempty α] :
    IsSubcomplete (Set.univ : Set α) ↔
      ∃ c : CompleteLattice α, c.toPartialOrder = L.toPartialOrder := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_isLeast Set.univ_nonempty
    have key : ∀ A : Set α, ∃ s, IsLUB A s := by
      intro A
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact ⟨b, by simp, fun x _ => hb.2 trivial⟩
      · obtain ⟨s, -, hs⟩ := h.exists_isLUB A (Set.subset_univ A) hne
        exact ⟨s, hs⟩
    choose f hf using key
    let : SupSet α := ⟨f⟩
    exact ⟨completeLatticeOfSup α hf, rfl⟩
  · rintro ⟨c, hc⟩
    have hle : ∀ x y : α, c.le x y ↔ L.le x y := fun x y =>
      iff_of_eq (congrArg (fun p : PartialOrder α => p.le x y) hc)
    refine ⟨isSublattice_univ, fun A _ _ => ⟨c.sSup A, trivial, ?_⟩,
      fun A _ _ => ⟨c.sInf A, trivial, ?_⟩⟩
    · exact ⟨fun x hx => (hle _ _).1 ((c.isLUB_sSup A).1 hx),
        fun y hy => (hle _ _).1 ((c.isLUB_sSup A).2 fun x hx => (hle _ _).2 (hy hx))⟩
    · exact ⟨fun x hx => (hle _ _).1 ((c.isGLB_sInf A).1 hx),
        fun y hy => (hle _ _).1 ((c.isGLB_sInf A).2 fun x hx => (hle _ _).2 (hy hx))⟩

/-- A subset `S` is a complete lattice in its own order exactly when each nonempty set of the
subtype `↥S` has a least upper bound and a greatest lower bound there. -/
theorem completeness_on_iff_subtype {α : Type*} [PartialOrder α] {S : Set α} :
    IsCompleteLatticeOn S ↔
      ∀ A : Set S, A.Nonempty → (∃ s, IsLUB A s) ∧ ∃ s, IsGLB A s := by
  constructor
  · intro h A hne
    have hsub : Subtype.val '' A ⊆ S := by rintro _ ⟨x, -, rfl⟩; exact x.2
    obtain ⟨s, ⟨hs, hsS⟩, hl⟩ := h.exists_sup _ hsub (hne.image _)
    obtain ⟨t, ⟨ht, htS⟩, hg⟩ := h.exists_inf _ hsub (hne.image _)
    exact ⟨⟨⟨s, hsS⟩, fun x hx => hs ⟨x, hx, rfl⟩,
      fun y hy => hl ⟨by rintro _ ⟨x, hx, rfl⟩; exact hy hx, y.2⟩⟩,
      ⟨⟨t, htS⟩, fun x hx => ht ⟨x, hx, rfl⟩,
      fun y hy => hg ⟨by rintro _ ⟨x, hx, rfl⟩; exact hy hx, y.2⟩⟩⟩
  · intro h
    refine ⟨fun A hA ⟨a, ha⟩ => ?_, fun A hA ⟨a, ha⟩ => ?_⟩
    · obtain ⟨s, hs⟩ := (h {x : S | x.1 ∈ A} ⟨⟨a, hA ha⟩, ha⟩).1
      exact ⟨s, ⟨fun x hx => hs.1 (show (⟨x, hA hx⟩ : S) ∈ _ from hx), s.2⟩,
        fun y hy => hs.2 (show (⟨y, hy.2⟩ : S) ∈ _ from fun x hx => hy.1 hx)⟩
    · obtain ⟨s, hs⟩ := (h {x : S | x.1 ∈ A} ⟨⟨a, hA ha⟩, ha⟩).2
      exact ⟨s, ⟨fun x hx => hs.1 (show (⟨x, hA hx⟩ : S) ∈ _ from hx), s.2⟩,
        fun y hy => hs.2 (show (⟨y, hy.2⟩ : S) ∈ _ from fun x hx => hy.1 hx)⟩

/-- A nonempty complete lattice has a greatest element and a least element (Topkis, p. 29). -/
theorem claim_2_3_complete_greatest_least {α : Type*} [Lattice α] [Nonempty α]
    (h : IsSubcomplete (Set.univ : Set α)) : (∃ g : α, IsTop g) ∧ ∃ l : α, IsBot l := by
  obtain ⟨g, hg⟩ := h.exists_isGreatest Set.univ_nonempty
  obtain ⟨l, hl⟩ := h.exists_isLeast Set.univ_nonempty
  exact ⟨⟨g, fun x => hg.2 trivial⟩, ⟨l, fun x => hl.2 trivial⟩⟩

/-- In a subcomplete sublattice `S` the supremum of a nonempty subset taken in the whole lattice and
the one taken within `S` are the same (Topkis, p. 29). -/
theorem claim_2_3_sup_eq {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) (s : α) :
    IsLUB A s ↔ IsLeast (upperBounds A ∩ S) s := by
  constructor
  · intro hs
    exact ⟨⟨hs.1, h.isLUB_mem hA hne hs⟩, fun y hy => hs.2 hy.1⟩
  · intro hs
    obtain ⟨g, hg, hl⟩ := h.exists_isLUB A hA hne
    have : s = g := le_antisymm (hs.2 ⟨hl.1, hg⟩) (hl.2 hs.1.1)
    exact this ▸ hl

/-- In a subcomplete sublattice `S` the infimum of a nonempty subset taken in the whole lattice and
the one taken within `S` are the same (Topkis, p. 29). -/
theorem claim_2_3_inf_eq {α : Type*} [Lattice α] {S A : Set α} (h : IsSubcomplete S)
    (hA : A ⊆ S) (hne : A.Nonempty) (s : α) :
    IsGLB A s ↔ IsGreatest (lowerBounds A ∩ S) s := by
  constructor
  · intro hs
    exact ⟨⟨hs.1, h.isGLB_mem hA hne hs⟩, fun y hy => hs.2 hy.1⟩
  · intro hs
    obtain ⟨g, hg, hl⟩ := h.exists_isGLB A hA hne
    have : s = g := le_antisymm (hl.2 hs.1.1) (hs.2 ⟨hl.1, hg⟩)
    exact this ▸ hl

/-- A subcomplete sublattice is itself a complete lattice (Topkis, p. 29). -/
theorem claim_2_3_subcomplete_complete {α : Type*} [Lattice α] {S : Set α}
    (h : IsSubcomplete S) : IsCompleteLatticeOn S := by
  refine ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨s, -, hs⟩ := h.exists_isLUB A hA hne
    exact ⟨s, (claim_2_3_sup_eq h hA hne s).1 hs⟩
  · obtain ⟨s, -, hs⟩ := h.exists_isGLB A hA hne
    exact ⟨s, (claim_2_3_inf_eq h hA hne s).1 hs⟩

/-- The part of a subcomplete sublattice above a given element of the lattice is a subcomplete
sublattice (Topkis, p. 40). -/
theorem claim_2_5_inter_Ici {α : Type*} [Lattice α] {S : Set α} (h : IsSubcomplete S) (a : α) :
    IsSubcomplete (S ∩ Set.Ici a) := by
  refine ⟨⟨fun x hx y hy => ⟨h.isSublattice.supClosed hx.1 hy.1, le_sup_of_le_left hx.2⟩,
    fun x hx y hy => ⟨h.isSublattice.infClosed hx.1 hy.1, le_inf hx.2 hy.2⟩⟩,
    fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isLUB A (fun x hx => (hA hx).1) hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨s, ⟨hs, le_trans (hA hx).2 (hl.1 hx)⟩, hl⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isGLB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hl.2 fun x hx => (hA hx).2⟩, hl⟩

/-- The part of a subcomplete sublattice below a given element of the lattice is a subcomplete
sublattice (Topkis, p. 40). -/
theorem claim_2_5_inter_Iic {α : Type*} [Lattice α] {S : Set α} (h : IsSubcomplete S) (a : α) :
    IsSubcomplete (S ∩ Set.Iic a) := by
  refine ⟨⟨fun x hx y hy => ⟨h.isSublattice.supClosed hx.1 hy.1, sup_le hx.2 hy.2⟩,
    fun x hx y hy => ⟨h.isSublattice.infClosed hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩,
    fun A hA hne => ?_, fun A hA hne => ?_⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isLUB A (fun x hx => (hA hx).1) hne
    exact ⟨s, ⟨hs, hl.2 fun x hx => (hA hx).2⟩, hl⟩
  · obtain ⟨s, hs, hl⟩ := h.exists_isGLB A (fun x hx => (hA hx).1) hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨s, ⟨hs, le_trans (hl.1 hx) (hA hx).2⟩, hl⟩

/-- The part of a subcomplete sublattice in a closed interval of the lattice is a subcomplete
sublattice (Topkis, p. 40). -/
theorem claim_2_5_inter_Icc {α : Type*} [Lattice α] {S : Set α} (h : IsSubcomplete S) (a b : α) :
    IsSubcomplete (S ∩ Set.Icc a b) := by
  rw [← Set.Ici_inter_Iic, ← Set.inter_assoc]
  exact claim_2_5_inter_Iic (claim_2_5_inter_Ici h a) b

/-- Each closed interval of a complete lattice, of any of the three forms, is a subcomplete
sublattice (Topkis, p. 29). By `claim_2_3_sup_eq` and `claim_2_3_inf_eq` the suprema and infima of
its nonempty subsets are therefore the same within the interval as in the whole lattice. -/
theorem claim_2_3_closed_interval {α : Type*} [Lattice α]
    (h : IsSubcomplete (Set.univ : Set α)) (a b : α) :
    IsSubcomplete (Set.Icc a b) ∧ IsSubcomplete (Set.Ici a) ∧ IsSubcomplete (Set.Iic b) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using claim_2_5_inter_Icc h a b
  · simpa using claim_2_5_inter_Ici h a
  · simpa using claim_2_5_inter_Iic h b

/-- For the *empty* subset the suprema can differ: in the complete lattice `{0, 1}` the interval
`[1, 1]` has least element `1`, which is the supremum of the empty set within the interval, while
the supremum of the empty set in the whole lattice is `0`. So "any subset" on p. 29 has to be read
as "any nonempty subset", as in the definition of completeness. -/
theorem claim_2_3_closed_interval_empty_printed_false :
    IsLUB (∅ : Set (Fin 2)) 0 ∧
      IsLeast (upperBounds (∅ : Set (Fin 2)) ∩ Set.Icc 1 1) 1 := by
  exact ⟨isLUB_empty, ⟨by simp, fun x hx => hx.2.1⟩⟩

/-- **A complete lattice inside a complete lattice need not be subcomplete** (Topkis, p. 29). In
`X = [0, 2]` the subset `X' = [0, 1) ∪ {2}` is a sublattice and a complete lattice in its own order,
but the supremum in `X` of `X'' = [0, 1)` is `1`, which is not in `X'`; so `X'` is not
subcomplete. -/
theorem claim_2_3_complete_not_subcomplete :
    IsSubcomplete (Set.univ : Set (Set.Icc (0 : ℝ) 2)) ∧
      IsSublattice {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} ∧
      IsCompleteLatticeOn {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} ∧
      IsLUB {x : Set.Icc (0 : ℝ) 2 | x.1 < 1} ⟨1, by norm_num, by norm_num⟩ ∧
      ¬ IsSubcomplete {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} := by
  have hlub : IsLUB {x : Set.Icc (0 : ℝ) 2 | x.1 < 1} ⟨1, by norm_num, by norm_num⟩ := by
    refine ⟨fun x hx => le_of_lt (show x.1 < 1 from hx), fun y hy => ?_⟩
    change (1 : ℝ) ≤ y.1
    refine le_of_forall_lt fun c hc => ?_
    have h0 : (0 : ℝ) ≤ max c 0 := le_max_right _ _
    have h1 : max c 0 < 1 := max_lt hc one_pos
    have hm : (max c 0 + 1) / 2 ≤ y.1 :=
      hy (show (⟨(max c 0 + 1) / 2, by constructor <;> linarith⟩ : Set.Icc (0 : ℝ) 2) ∈ _ from by
        change (max c 0 + 1) / 2 < 1; linarith)
    have := le_max_left c 0
    linarith
  have hcomp : IsSubcomplete (Set.univ : Set (Set.Icc (0 : ℝ) 2)) := by
    have : Fact ((0 : ℝ) ≤ 2) := ⟨by norm_num⟩
    refine ⟨isSublattice_univ, fun A _ _ => ⟨sSup A, trivial, isLUB_sSup A⟩,
      fun A _ _ => ⟨sInf A, trivial, isGLB_sInf A⟩⟩
  have hsub : IsSublattice {x : Set.Icc (0 : ℝ) 2 | x.1 < 1 ∨ x.1 = 2} := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rcases le_total x y with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · rcases le_total x y with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  refine ⟨hcomp, hsub, ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩, hlub, fun h => ?_⟩
  · obtain ⟨s, -, hs⟩ := hcomp.exists_isLUB A (Set.subset_univ A) hne
    by_cases h1 : s.1 < 1
    · exact ⟨s, ⟨hs.1, Or.inl h1⟩, fun y hy => hs.2 hy.1⟩
    by_cases hmem : s ∈ A
    · exact ⟨s, ⟨hs.1, hA hmem⟩, fun y hy => hs.2 hy.1⟩
    · refine ⟨⟨2, by norm_num, le_rfl⟩, ⟨fun x _ => x.2.2, Or.inr rfl⟩, fun y hy => ?_⟩
      rcases hy.2 with hy1 | hy2
      · have : s.1 ≤ y.1 := hs.2 hy.1
        exact absurd (lt_of_le_of_lt this hy1) h1
      · exact (show (2 : ℝ) ≤ y.1 from hy2.ge)
  · obtain ⟨s, -, hs⟩ := hcomp.exists_isGLB A (Set.subset_univ A) hne
    refine ⟨s, ⟨hs.1, ?_⟩, fun y hy => hs.2 hy.1⟩
    by_cases hex : ∃ x ∈ A, x.1 < 1
    · obtain ⟨x, hx, hx1⟩ := hex
      exact Or.inl (lt_of_le_of_lt (show s.1 ≤ x.1 from hs.1 hx) hx1)
    · right
      have : (⟨2, by norm_num, le_rfl⟩ : Set.Icc (0 : ℝ) 2) ≤ s := hs.2 fun x hx => by
        rcases hA hx with h | h
        · exact absurd ⟨x, hx, h⟩ hex
        · exact (show (2 : ℝ) ≤ x.1 from h.ge)
      exact le_antisymm s.2.2 this
  · have := h.isLUB_mem (fun x hx => Or.inl hx) ⟨⟨0, by norm_num, by norm_num⟩,
      show (0 : ℝ) < 1 from one_pos⟩ hlub
    rcases this with h | h
    · exact lt_irrefl _ h
    · norm_num at h

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Compactness of subcomplete sublattices and the interval topology

Topkis, *Supermodularity and Complementarity*, Section 2.3, pp. 29-31.

* `theorem_2_3_1`: a sublattice of `R^n` is subcomplete exactly when it is compact, with
  `corollary_2_3_1` and `corollary_2_3_2` on greatest and least elements. They are proved for
  `ι → ℝ` with any index type `ι`; for `R^n` take `ι = Fin n`.
* `intervalTopology`, the characterisation of its closed sets that the book uses as the definition,
  and the results the book quotes without proof: Frink's theorem that a complete lattice is compact
  in its interval topology, Birkhoff's converse, Frink's theorem on products, and the two general
  versions of Theorem 2.3.1 (Topkis 1977) for the interval topology and for products of interval
  topologies.

The two directions are proved once each: `topology_isCompact_of_subbasis` (subcomplete implies
compact, by Alexander's subbasis theorem) and `topology_exists_isLUB` (compact implies that suprema
exist, in any topology in which the closed intervals are closed).
-/

namespace Topkis.Lattices

/-- The complements of the closed intervals `[a, ∞)` and `(-∞, a]`. -/
abbrev intervalSubbasis (α : Type*) [Preorder α] : Set (Set α) :=
  {U | ∃ a, U = (Set.Ici a)ᶜ ∨ U = (Set.Iic a)ᶜ}

/-- The **interval topology** (Topkis, p. 29): the topology whose closed sets are generated by the
closed intervals. See `claim_2_3_interval_topology_closed` for the book's description of the closed
sets. It is a definition and not an instance, as `R^n` carries its usual topology. -/
abbrev intervalTopology (α : Type*) [Preorder α] : TopologicalSpace α :=
  TopologicalSpace.generateFrom (intervalSubbasis α)

/-- A **closed interval** of a partially ordered set, in one of the three forms `[a, ∞)`,
`(-∞, a]`, `[a, b]` (Topkis, Example 2.2.5(e), p. 14). -/
def IsClosedInterval {α : Type*} [Preorder α] (C : Set α) : Prop :=
  ∃ a, C = Set.Ici a ∨ C = Set.Iic a ∨ ∃ b, C = Set.Icc a b

/-- Closed sets of a topology given by a subbasis: if `K` consists of closed sets and contains the
complements of the subbasis, then the closed sets are the intersections of finite unions of members
of `K`. -/
theorem topology_isClosed_iff {α : Type*} [T : TopologicalSpace α] {B K : Set (Set α)}
    (hT : T = TopologicalSpace.generateFrom B) (hBK : ∀ U ∈ B, Uᶜ ∈ K)
    (hK : ∀ C ∈ K, IsClosed C) (C : Set α) :
    IsClosed C ↔ ∃ F : Set (Set α),
      (∀ D ∈ F, ∃ t : Set (Set α), t.Finite ∧ t ⊆ K ∧ D = ⋃₀ t) ∧ C = ⋂₀ F := by
  constructor
  · intro hC
    obtain ⟨S, hS, hCS⟩ := (TopologicalSpace.isTopologicalBasis_of_subbasis hT).open_eq_sUnion
      hC.isOpen_compl
    refine ⟨compl '' S, ?_, ?_⟩
    · rintro _ ⟨V, hV, rfl⟩
      obtain ⟨f, ⟨hf, hfB⟩, rfl⟩ := hS hV
      refine ⟨compl '' f, hf.image _, ?_, ?_⟩
      · rintro _ ⟨U, hU, rfl⟩
        exact hBK U (hfB hU)
      · exact Set.compl_sInter f
    · rw [← Set.compl_sUnion, ← hCS, compl_compl]
  · rintro ⟨F, hF, rfl⟩
    refine isClosed_sInter fun D hD => ?_
    obtain ⟨t, ht, htK, rfl⟩ := hF D hD
    exact ht.isClosed_sUnion fun C hC => hK C (htK hC)

/-- Closed intervals are closed in the interval topology. -/
theorem topology_isClosed_interval {α : Type*} [Preorder α] {C : Set α}
    (hC : IsClosedInterval C) : @IsClosed _ (intervalTopology α) C := by
  let T : TopologicalSpace α := intervalTopology α
  have h1 : ∀ a : α, IsClosed (Set.Ici a) := fun a =>
    ⟨TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inl rfl⟩⟩
  have h2 : ∀ a : α, IsClosed (Set.Iic a) := fun a =>
    ⟨TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, Or.inr rfl⟩⟩
  obtain ⟨a, rfl | rfl | ⟨b, rfl⟩⟩ := hC
  · exact h1 a
  · exact h2 a
  · exact (h1 a).inter (h2 b)

/-- **The closed sets of the interval topology** (Topkis, p. 29): the whole space, the empty set and
the intersections of sets that are finite unions of closed intervals. -/
theorem claim_2_3_interval_topology_closed {α : Type*} [Preorder α] (C : Set α) :
    @IsClosed _ (intervalTopology α) C ↔ C = Set.univ ∨ C = ∅ ∨ ∃ F : Set (Set α),
      (∀ D ∈ F, ∃ t : Set (Set α), t.Finite ∧ (∀ I ∈ t, IsClosedInterval I) ∧ D = ⋃₀ t) ∧
        C = ⋂₀ F := by
  let T : TopologicalSpace α := intervalTopology α
  have key := topology_isClosed_iff (T := T) (B := intervalSubbasis α)
    (K := {I | IsClosedInterval I}) rfl
    (by
      rintro _ ⟨a, rfl | rfl⟩
      · exact ⟨a, Or.inl (compl_compl _)⟩
      · exact ⟨a, Or.inr (Or.inl (compl_compl _))⟩)
    (fun _ hC => topology_isClosed_interval hC) C
  constructor
  · exact fun h => Or.inr (Or.inr (key.1 h))
  · rintro (rfl | rfl | h)
    · exact isClosed_univ
    · exact isClosed_empty
    · exact key.2 h

/-- **The closed sets of the product topology** (Topkis, p. 31): the intersections of sets that are
finite unions of direct products of closed sets. -/
theorem claim_2_3_product_topology_closed {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (C : Set (∀ i, X i)) :
    IsClosed C ↔ ∃ F : Set (Set (∀ i, X i)),
      (∀ D ∈ F, ∃ t : Set (Set (∀ i, X i)), t.Finite ∧
        (∀ I ∈ t, ∃ c : ∀ i, Set (X i), (∀ i, IsClosed (c i)) ∧ I = Set.univ.pi c) ∧
          D = ⋃₀ t) ∧ C = ⋂₀ F := by
  classical
  refine topology_isClosed_iff
    (B := ⋃ i, {U | ∃ V : Set (X i), IsOpen V ∧ Function.eval i ⁻¹' V = U})
    (K := {I | ∃ c : ∀ i, Set (X i), (∀ i, IsClosed (c i)) ∧ I = Set.univ.pi c}) ?_ ?_ ?_ C
  · exact (generateFrom_iUnion_isOpen fun i : ι =>
      TopologicalSpace.induced (Function.eval i) inferInstance).symm
  · intro U hU
    obtain ⟨i, V, hV, rfl⟩ := Set.mem_iUnion.1 hU
    refine ⟨Function.update (fun _ => Set.univ) i Vᶜ, fun j => ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hV
      · simp [Function.update_of_ne hj]
    · ext x
      constructor
      · intro hx j _
        rcases eq_or_ne j i with rfl | hj
        · simpa using hx
        · simp [Function.update_of_ne hj]
      · intro hx
        simpa using hx i trivial
  · rintro _ ⟨c, hc, rfl⟩
    exact isClosed_set_pi fun i _ => hc i

/-- The interval topology is coarser than every topology in which the closed intervals `[a, ∞)` and
`(-∞, a]` are closed: a set that is closed in the interval topology is closed. -/
theorem topology_isClosed_of_interval {α : Type*} [Preorder α] [T : TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] {C : Set α}
    (hC : @IsClosed _ (intervalTopology α) C) : IsClosed C := by
  have hle : T ≤ intervalTopology α := le_generateFrom (by
    rintro _ ⟨a, rfl | rfl⟩
    · exact isClosed_Ici.isOpen_compl
    · exact isClosed_Iic.isOpen_compl)
  exact hC.mono hle

/-- On a chain with its order topology, such as `R^1`, the interval topology is the usual topology
(Topkis, p. 31). -/
theorem claim_2_3_interval_topology_chain {α : Type*} [LinearOrder α] [T : TopologicalSpace α]
    [OrderTopology α] : intervalTopology α = T := by
  refine Eq.trans (congrArg TopologicalSpace.generateFrom (Set.ext fun U => ?_))
    (OrderTopology.topology_eq_generate_intervals (α := α)).symm
  constructor
  · rintro ⟨a, rfl | rfl⟩
    · exact ⟨a, Or.inr Set.compl_Ici⟩
    · exact ⟨a, Or.inl Set.compl_Iic⟩
  · rintro ⟨a, rfl | rfl⟩
    · exact ⟨a, Or.inr Set.compl_Iic.symm⟩
    · exact ⟨a, Or.inl Set.compl_Ici.symm⟩

/-- A subcomplete sublattice `S` is compact in every topology that has a subbasis each of whose
members `U` either contains `S`, or misses exactly the part of `S` above one of its elements, or
misses exactly the part of `S` below one of its elements. -/
theorem topology_isCompact_of_subbasis {α : Type*} [Lattice α] [T : TopologicalSpace α]
    {S : Set α} (hS : IsSubcomplete S) {B : Set (Set α)}
    (hT : T = TopologicalSpace.generateFrom B)
    (hB : ∀ U ∈ B, S ⊆ U ∨ (∃ m ∈ S, ∀ x ∈ S, x ∉ U ↔ m ≤ x) ∨
      ∃ m ∈ S, ∀ x ∈ S, x ∉ U ↔ x ≤ m) : IsCompact S := by
  refine isCompact_generateFrom hT fun P hP hcov => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, Set.empty_subset _, Set.finite_empty, Set.empty_subset _⟩
  by_cases h1 : ∃ U ∈ P, S ⊆ U
  · obtain ⟨U, hU, hSU⟩ := h1
    exact ⟨{U}, by simpa using hU, Set.finite_singleton U, by simpa using hSU⟩
  by_cases h2 : ∃ U ∈ P, ∃ V ∈ P, ∃ m ∈ S, ∃ n ∈ S, (∀ x ∈ S, x ∉ U ↔ m ≤ x) ∧
      (∀ x ∈ S, x ∉ V ↔ x ≤ n) ∧ ¬ m ≤ n
  · obtain ⟨U, hU, V, hV, m, -, n, -, hm, hn, hmn⟩ := h2
    refine ⟨{U, V}, ?_, by simp, fun x hx => ?_⟩
    · rintro W (rfl | rfl)
      · exact hU
      · exact hV
    · by_cases hxU : x ∈ U
      · exact ⟨U, by simp, hxU⟩
      by_cases hxV : x ∈ V
      · exact ⟨V, by simp, hxV⟩
      exact absurd (((hm x hx).1 hxU).trans ((hn x hx).1 hxV)) hmn
  exfalso
  let M : Set α := {m | m ∈ S ∧ ∃ U ∈ P, ∀ x ∈ S, x ∉ U ↔ m ≤ x}
  let N : Set α := {n | n ∈ S ∧ ∃ U ∈ P, ∀ x ∈ S, x ∉ U ↔ x ≤ n}
  have hMN : ∀ m ∈ M, ∀ n ∈ N, m ≤ n := by
    rintro m ⟨hmS, U, hU, hm⟩ n ⟨hnS, V, hV, hn⟩
    by_contra hmn
    exact h2 ⟨U, hU, V, hV, m, hmS, n, hnS, hm, hn, hmn⟩
  have key : ∃ x ∈ S, (∀ m ∈ M, m ≤ x) ∧ ∀ n ∈ N, x ≤ n := by
    rcases M.eq_empty_or_nonempty with hM | hM
    · rcases N.eq_empty_or_nonempty with hN | hN
      · exact ⟨x₀, hx₀, by simp [hM], by simp [hN]⟩
      · obtain ⟨x, hx, hl⟩ := hS.exists_isGLB N (fun n hn => hn.1) hN
        exact ⟨x, hx, by simp [hM], fun n hn => hl.1 hn⟩
    · obtain ⟨x, hx, hl⟩ := hS.exists_isLUB M (fun n hn => hn.1) hM
      exact ⟨x, hx, fun m hm => hl.1 hm, fun n hn => hl.2 fun m hm => hMN m hm n hn⟩
  obtain ⟨x, hx, hxM, hxN⟩ := key
  obtain ⟨U, hU, hxU⟩ := hcov hx
  rcases hB U (hP hU) with h | ⟨m, hmS, hm⟩ | ⟨n, hnS, hn⟩
  · exact h1 ⟨U, hU, h⟩
  · exact (hm x hx).2 (hxM m ⟨hmS, U, hU, hm⟩) hxU
  · exact (hn x hx).2 (hxN n ⟨hnS, U, hU, hn⟩) hxU

/-- In a topology in which the closed intervals are closed, every nonempty subset of a compact set
that is closed under joins has a supremum, and the supremum is in the compact set. -/
theorem topology_exists_isLUB {α : Type*} [SemilatticeSup α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] {S : Set α} (hS : SupClosed S)
    (hc : IsCompact S) {A : Set α} (hA : A ⊆ S) (hne : A.Nonempty) : ∃ s ∈ S, IsLUB A s := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  let t : A ⊕ upperBounds A → Set α := Sum.elim (fun a => Set.Ici a.1) fun b => Set.Iic b.1
  have hfin : ∀ u : Finset (A ⊕ upperBounds A), ∃ x ∈ S, (∀ b ∈ upperBounds A, x ≤ b) ∧
      ∀ i ∈ u, x ∈ t i := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact ⟨a₀, hA ha₀, fun b hb => hb ha₀, by simp⟩
    | insert i u _ ih =>
      obtain ⟨x, hxS, hxb, hxt⟩ := ih
      rcases i with a | b
      · refine ⟨x ⊔ a.1, hS hxS (hA a.2), fun b hb => sup_le (hxb b hb) (hb a.2), fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_sup_right (a := x) (b := a.1)
        · rcases j with c | c
          · exact le_sup_of_le_left (hxt _ hj)
          · exact sup_le (hxb _ c.2) (c.2 a.2)
      · refine ⟨x, hxS, hxb, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hxb _ b.2
        · exact hxt _ hj
  obtain ⟨x, hxS, hx⟩ := hc.inter_iInter_nonempty t
    (by rintro (a | b); exacts [isClosed_Ici, isClosed_Iic])
    (fun u => by
      obtain ⟨x, hxS, -, hx⟩ := hfin u
      exact ⟨x, hxS, Set.mem_iInter₂.2 hx⟩)
  rw [Set.mem_iInter] at hx
  exact ⟨x, hxS, fun a ha => hx (Sum.inl ⟨a, ha⟩), fun b hb => hx (Sum.inr ⟨b, hb⟩)⟩

/-- **Compact sublattices are subcomplete** in every topology in which the closed intervals
`[a, ∞)` and `(-∞, a]` are closed. This is the direction of Theorem 2.3.1 that gives greatest and
least elements. -/
theorem topology_isSubcomplete_of_isCompact {α : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] {S : Set α} (hS : IsSublattice S)
    (hc : IsCompact S) : IsSubcomplete S :=
  ⟨hS, fun _ hA hne => topology_exists_isLUB hS.supClosed hc hA hne,
    fun _ hA hne => topology_exists_isLUB (α := αᵒᵈ) (S := S) hS.infClosed hc hA hne⟩

/-- **Topkis (1977)**, quoted on p. 31 of Topkis (1998): a sublattice of a lattice with the interval
topology is subcomplete if and only if it is compact (in the relative topology). -/
theorem claim_2_3_interval_subcomplete_iff_compact {α : Type*} [Lattice α] {S : Set α}
    (hS : IsSublattice S) :
    IsSubcomplete S ↔ @IsCompact α (intervalTopology α) S := by
  let T : TopologicalSpace α := intervalTopology α
  constructor
  · intro h
    refine topology_isCompact_of_subbasis h (B := intervalSubbasis α) rfl ?_
    rintro _ ⟨a, rfl | rfl⟩
    · rcases (S ∩ Set.Ici a).eq_empty_or_nonempty with he | hne
      · exact Or.inl fun x hx hxa => (he ▸ (⟨hx, hxa⟩ : x ∈ S ∩ Set.Ici a) : x ∈ (∅ : Set α))
      · obtain ⟨m, hm⟩ := (claim_2_5_inter_Ici h a).exists_isLeast hne
        exact Or.inr (Or.inl ⟨m, hm.1.1, fun x hx => by
          rw [Set.notMem_compl_iff]
          exact ⟨fun hxa => hm.2 ⟨hx, hxa⟩, fun hmx => le_trans hm.1.2 hmx⟩⟩)
    · rcases (S ∩ Set.Iic a).eq_empty_or_nonempty with he | hne
      · exact Or.inl fun x hx hxa => (he ▸ (⟨hx, hxa⟩ : x ∈ S ∩ Set.Iic a) : x ∈ (∅ : Set α))
      · obtain ⟨m, hm⟩ := (claim_2_5_inter_Iic h a).exists_isGreatest hne
        exact Or.inr (Or.inr ⟨m, hm.1.1, fun x hx => by
          rw [Set.notMem_compl_iff]
          exact ⟨fun hxa => hm.2 ⟨hx, hxa⟩, fun hmx => le_trans hmx hm.1.2⟩⟩)
  · intro h
    have h1 : ClosedIciTopology α := ⟨fun a => topology_isClosed_interval ⟨a, Or.inl rfl⟩⟩
    have h2 : ClosedIicTopology α :=
      ⟨fun a => topology_isClosed_interval ⟨a, Or.inr (Or.inl rfl)⟩⟩
    exact topology_isSubcomplete_of_isCompact hS h

/-- **Frink (1942)**, quoted on p. 29: a complete lattice is compact in its interval topology. -/
theorem claim_2_3_frink {α : Type*} [Lattice α] (h : IsSubcomplete (Set.univ : Set α)) :
    @CompactSpace α (intervalTopology α) :=
  @CompactSpace.mk α (intervalTopology α)
    ((claim_2_3_interval_subcomplete_iff_compact isSublattice_univ).1 h)

/-- **Birkhoff (1967)**, quoted on p. 29: a lattice that is compact in its interval topology is
complete. -/
theorem claim_2_3_birkhoff {α : Type*} [Lattice α] (h : @CompactSpace α (intervalTopology α)) :
    IsSubcomplete (Set.univ : Set α) :=
  (claim_2_3_interval_subcomplete_iff_compact isSublattice_univ).2
    (@CompactSpace.isCompact_univ α (intervalTopology α) h)

/-- A subbasis of the product of the interval topologies. -/
theorem topology_product_subbasis {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)] :
    @Pi.topologicalSpace ι X (fun i => intervalTopology (X i)) =
      TopologicalSpace.generateFrom
        (⋃ i, Set.preimage (Function.eval i) '' intervalSubbasis (X i)) := by
  rw [generateFrom_iUnion]
  exact iInf_congr fun i => induced_generateFrom_eq

/-- **Topkis (1977)**, quoted on p. 31 of Topkis (1998): give each lattice `X i` its interval
topology. A sublattice of the direct product is subcomplete if and only if it is compact in the
product topology. -/
theorem claim_2_3_product_subcomplete_iff_compact {ι : Type*} {X : ι → Type*}
    [∀ i, Lattice (X i)] {S : Set (∀ i, X i)} (hS : IsSublattice S) :
    IsSubcomplete S ↔
      @IsCompact _ (@Pi.topologicalSpace ι X fun i => intervalTopology (X i)) S := by
  let T : ∀ i, TopologicalSpace (X i) := fun i => intervalTopology (X i)
  constructor
  · intro h
    refine topology_isCompact_of_subbasis h (topology_product_subbasis X) fun U hU => ?_
    obtain ⟨i, _, ⟨a, rfl | rfl⟩, rfl⟩ := Set.mem_iUnion.1 hU
    · rcases {x | x ∈ S ∧ a ≤ x i}.eq_empty_or_nonempty with he | hne
      · exact Or.inl fun x hx hxa =>
          (he ▸ (⟨hx, hxa⟩ : x ∈ {x | x ∈ S ∧ a ≤ x i}) : x ∈ (∅ : Set _))
      · obtain ⟨m, hm, hl⟩ := h.exists_isGLB _ (fun x hx => hx.1) hne
        have ham : a ≤ m i := (isGLB_pi.1 hl i).2 (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
        exact Or.inr (Or.inl ⟨m, hm, fun x hx => by
          rw [Set.mem_preimage, Set.notMem_compl_iff]
          exact ⟨fun hxa => hl.1 ⟨hx, hxa⟩, fun hmx => le_trans ham (hmx i)⟩⟩)
    · rcases {x | x ∈ S ∧ x i ≤ a}.eq_empty_or_nonempty with he | hne
      · exact Or.inl fun x hx hxa =>
          (he ▸ (⟨hx, hxa⟩ : x ∈ {x | x ∈ S ∧ x i ≤ a}) : x ∈ (∅ : Set _))
      · obtain ⟨m, hm, hl⟩ := h.exists_isLUB _ (fun x hx => hx.1) hne
        have ham : m i ≤ a := (isLUB_pi.1 hl i).2 (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
        exact Or.inr (Or.inr ⟨m, hm, fun x hx => by
          rw [Set.mem_preimage, Set.notMem_compl_iff]
          exact ⟨fun hxa => hl.1 ⟨hx, hxa⟩, fun hmx => le_trans (hmx i) ham⟩⟩)
  · intro h
    have h1 : ClosedIciTopology (∀ i, X i) := ⟨fun a => by
      rw [← Set.pi_univ_Ici]
      exact isClosed_set_pi fun i _ => topology_isClosed_interval ⟨a i, Or.inl rfl⟩⟩
    have h2 : ClosedIicTopology (∀ i, X i) := ⟨fun a => by
      rw [← Set.pi_univ_Iic]
      exact isClosed_set_pi fun i _ => topology_isClosed_interval ⟨a i, Or.inr (Or.inl rfl)⟩⟩
    exact topology_isSubcomplete_of_isCompact hS h

/-- Theorem 2.3.1 for a direct product of chains with their order topologies: a sublattice is
subcomplete if and only if it is compact. -/
theorem topology_subcomplete_iff_compact_chains {ι : Type*} {X : ι → Type*}
    [∀ i, LinearOrder (X i)] [T : ∀ i, TopologicalSpace (X i)] [∀ i, OrderTopology (X i)]
    {S : Set (∀ i, X i)} (hS : IsSublattice S) : IsSubcomplete S ↔ IsCompact S := by
  have hT : (fun i => intervalTopology (X i)) = T :=
    funext fun i => claim_2_3_interval_topology_chain
  have := claim_2_3_product_subcomplete_iff_compact hS
  rwa [hT] at this

/-- **Theorem 2.3.1** (Topkis, p. 30). A sublattice of `R^n` is subcomplete if and only if it is
compact. The index type may be infinite. -/
theorem theorem_2_3_1 {ι : Type*} {S : Set (ι → ℝ)} (hS : IsSublattice S) :
    IsSubcomplete S ↔ IsCompact S :=
  topology_subcomplete_iff_compact_chains hS

/-- **Theorem 2.3.1** on the line (Topkis, p. 30): every set of real numbers is a sublattice, so a
set of real numbers is subcomplete if and only if it is compact. The same holds in every chain with
its order topology. -/
theorem theorem_2_3_1_chain {α : Type*} [LinearOrder α] [T : TopologicalSpace α] [OrderTopology α]
    {S : Set α} : IsSubcomplete S ↔ IsCompact S := by
  have hS : IsSublattice S := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rcases le_total x y with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · rcases le_total x y with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]
  have := claim_2_3_interval_subcomplete_iff_compact hS
  rwa [claim_2_3_interval_topology_chain (T := T)] at this

/-- In a compact sublattice of `R^n` the supremum and the infimum of a nonempty subset are the same
in `R^n` as within the sublattice (Topkis, p. 30). -/
theorem claim_2_3_compact_sup_inf_eq {ι : Type*} {S A : Set (ι → ℝ)} (hS : IsSublattice S)
    (hc : IsCompact S) (hA : A ⊆ S) (hne : A.Nonempty) (s : ι → ℝ) :
    (IsLUB A s ↔ IsLeast (upperBounds A ∩ S) s) ∧
      (IsGLB A s ↔ IsGreatest (lowerBounds A ∩ S) s) :=
  ⟨claim_2_3_sup_eq ((theorem_2_3_1 hS).2 hc) hA hne s,
    claim_2_3_inf_eq ((theorem_2_3_1 hS).2 hc) hA hne s⟩

/-- **Corollary 2.3.1**, bounded above (Topkis, p. 31). A nonempty closed sublattice of `R^n` that
is bounded above has a greatest element. -/
theorem corollary_2_3_1_greatest {ι : Type*} {S : Set (ι → ℝ)} (hS : IsSublattice S)
    (hne : S.Nonempty) (hcl : IsClosed S) (hb : BddAbove S) : ∃ g, IsGreatest S g := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hb⟩ := hb
  have hsub : IsSublattice (S ∩ Set.Icc x b) :=
    ⟨fun y hy z hz => ⟨hS.supClosed hy.1 hz.1, le_sup_of_le_left hy.2.1, sup_le hy.2.2 hz.2.2⟩,
      fun y hy z hz => ⟨hS.infClosed hy.1 hz.1, le_inf hy.2.1 hz.2.1, inf_le_of_left_le hy.2.2⟩⟩
  obtain ⟨g, hg⟩ := ((theorem_2_3_1 hsub).2 (isCompact_Icc.inter_left hcl)).exists_isGreatest
    ⟨x, hx, le_rfl, hb hx⟩
  exact ⟨g, hg.1.1, fun y hy => le_trans le_sup_left
    (hg.2 ⟨hS.supClosed hy hx, le_sup_right, sup_le (hb hy) (hb hx)⟩)⟩

/-- **Corollary 2.3.1**, bounded below (Topkis, p. 31). A nonempty closed sublattice of `R^n` that
is bounded below has a least element. -/
theorem corollary_2_3_1_least {ι : Type*} {S : Set (ι → ℝ)} (hS : IsSublattice S)
    (hne : S.Nonempty) (hcl : IsClosed S) (hb : BddBelow S) : ∃ g, IsLeast S g := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hb⟩ := hb
  have hsub : IsSublattice (S ∩ Set.Icc b x) :=
    ⟨fun y hy z hz => ⟨hS.supClosed hy.1 hz.1, le_sup_of_le_left hy.2.1, sup_le hy.2.2 hz.2.2⟩,
      fun y hy z hz => ⟨hS.infClosed hy.1 hz.1, le_inf hy.2.1 hz.2.1, inf_le_of_left_le hy.2.2⟩⟩
  obtain ⟨g, hg⟩ := ((theorem_2_3_1 hsub).2 (isCompact_Icc.inter_left hcl)).exists_isLeast
    ⟨x, hx, hb hx, le_rfl⟩
  exact ⟨g, hg.1.1, fun y hy => le_trans
    (hg.2 ⟨hS.infClosed hy hx, le_inf (hb hy) (hb hx), inf_le_right⟩) inf_le_left⟩

/-- **Corollary 2.3.2** (Topkis, p. 31). A nonempty compact sublattice of `R^n` has a greatest
element and a least element. -/
theorem corollary_2_3_2 {ι : Type*} {S : Set (ι → ℝ)} (hS : IsSublattice S)
    (hne : S.Nonempty) (hc : IsCompact S) : (∃ g, IsGreatest S g) ∧ ∃ l, IsLeast S l :=
  ⟨((theorem_2_3_1 hS).2 hc).exists_isGreatest hne, ((theorem_2_3_1 hS).2 hc).exists_isLeast hne⟩

/-- On a subset `X` of `R^n`, a set that is closed in the interval topology of `X` is closed in `X`
relative to the usual topology (Topkis, pp. 29-30). -/
theorem claim_2_3_interval_closed_relatively_closed {ι : Type*} (X : Set (ι → ℝ)) (C : Set X)
    (hC : @IsClosed _ (intervalTopology X) C) : IsClosed C :=
  topology_isClosed_of_interval hC

/-- The set `[0, 1) ∪ {2}` of real numbers. -/
abbrev gapSet : Set ℝ := {x | (0 ≤ x ∧ x < 1) ∨ x = 2}

/-- The set `[0, 1) ∪ {2}` is a complete lattice in its own order (Topkis, p. 29). -/
theorem claim_2_3_gap_complete : IsCompleteLatticeOn gapSet := by
  refine ⟨fun A hA hne => ?_, fun A hA hne => ?_⟩
  · have hbd : BddAbove A := ⟨2, fun x hx => by rcases hA hx with h | h <;> linarith [h]⟩
    obtain ⟨s, hs⟩ := Real.exists_isLUB hne hbd
    obtain ⟨a, ha⟩ := hne
    have ha0 : 0 ≤ s := le_trans (by rcases hA ha with h | h <;> linarith [h]) (hs.1 ha)
    by_cases h1 : s < 1
    · exact ⟨s, ⟨hs.1, Or.inl ⟨ha0, h1⟩⟩, fun y hy => hs.2 hy.1⟩
    · refine ⟨2, ⟨fun x hx => by rcases hA hx with h | h <;> linarith [h], Or.inr rfl⟩,
        fun y hy => ?_⟩
      rcases hy.2 with h | h
      · exact absurd (lt_of_le_of_lt (hs.2 hy.1) h.2) h1
      · exact h.ge
  · have hbd : BddBelow A := ⟨0, fun x hx => by rcases hA hx with h | h <;> linarith [h]⟩
    obtain ⟨s, hs⟩ := Real.exists_isGLB hne hbd
    refine ⟨s, ⟨hs.1, ?_⟩, fun y hy => hs.2 hy.1⟩
    have hs0 : 0 ≤ s := hs.2 fun x hx => by rcases hA hx with h | h <;> linarith [h]
    by_cases hex : ∃ x ∈ A, x < 1
    · obtain ⟨x, hx, hx1⟩ := hex
      exact Or.inl ⟨hs0, lt_of_le_of_lt (hs.1 hx) hx1⟩
    · have hall : ∀ x ∈ A, x = 2 := fun x hx => by
        rcases hA hx with h | h
        · exact absurd ⟨x, hx, h.2⟩ hex
        · exact h
      obtain ⟨a, ha⟩ := hne
      right
      exact le_antisymm (hall a ha ▸ hs.1 ha) (hs.2 fun x hx => (hall x hx).ge)

/-- The set `[0, 1) ∪ {2}` is compact in its own interval topology, though it is not a compact
subset of the line (Topkis, p. 29). -/
theorem claim_2_3_gap_compact :
    @CompactSpace gapSet (intervalTopology gapSet) ∧ ¬ IsCompact gapSet := by
  constructor
  · refine claim_2_3_frink ⟨isSublattice_univ, fun A _ hne => ?_, fun A _ hne => ?_⟩
    · obtain ⟨s, hs⟩ := (completeness_on_iff_subtype.1 claim_2_3_gap_complete A hne).1
      exact ⟨s, trivial, hs⟩
    · obtain ⟨s, hs⟩ := (completeness_on_iff_subtype.1 claim_2_3_gap_complete A hne).2
      exact ⟨s, trivial, hs⟩
  · intro h
    have hlub : IsLUB (Set.Ico (0 : ℝ) 1) 1 := isLUB_Ico one_pos
    have := (theorem_2_3_1_chain.2 h).isLUB_mem (fun x hx => Or.inl hx)
      ⟨0, le_rfl, one_pos⟩ hlub
    rcases this with h | h
    · exact lt_irrefl _ h.2
    · norm_num at h

/-- In `X = [0, 1) ∪ {2}` the set `[0, 1)` is closed relative to the usual topology on the line but
is not closed in the interval topology of `X` (Topkis, p. 30). So the first collection of closed
sets can be strictly larger. -/
theorem claim_2_3_gap_relatively_closed :
    IsClosed {x : gapSet | x.1 < 1} ∧
      ¬ @IsClosed _ (intervalTopology gapSet) {x : gapSet | x.1 < 1} := by
  constructor
  · have : {x : gapSet | x.1 < 1} = Subtype.val ⁻¹' Set.Iic (1 : ℝ) := by
      ext x
      constructor
      · exact fun h => le_of_lt (show x.1 < 1 from h)
      · intro h
        rcases x.2 with hx | hx
        · exact hx.2
        · have h' : x.1 ≤ 1 := h
          linarith
    rw [this]
    exact isClosed_Iic.preimage continuous_subtype_val
  · intro hC
    let T : TopologicalSpace gapSet := intervalTopology gapSet
    have hmem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ∈ gapSet := fun n => by
      have h1 : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.2 (Nat.cast_add_one_pos n)
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Or.inl ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun n : ℕ => (⟨_, hmem n⟩ : gapSet)) Filter.atTop
        (nhds (⟨2, Or.inr rfl⟩ : gapSet)) := by
      refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
      rintro _ ⟨a, rfl | rfl⟩ hs
      · exact absurd (show a.1 ≤ 2 by rcases a.2 with h | h <;> linarith [h]) hs
      · have ha : a.1 < 1 := by
          rcases a.2 with h | h
          · exact h.2
          · exact absurd (show (2 : ℝ) ≤ a.1 from h.ge) hs
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 ha)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn hle
        have h1 : 1 - 1 / ((n : ℝ) + 1) ≤ a.1 := hle
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le
          (Nat.cast_add_one_pos N) (by exact_mod_cast Nat.succ_le_succ hn)
        linarith
    have h2 : (2 : ℝ) < 1 := hC.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
      change 1 - 1 / ((n : ℝ) + 1) < 1
      have h1 : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.2 (Nat.cast_add_one_pos n)
      linarith)
    norm_num at h2

/-- A set that is closed in the interval topology of a direct product of partially ordered sets is
closed in the product of the interval topologies (Topkis, p. 31). Greatest and least elements are
not needed. -/
theorem claim_2_3_interval_closed_product_closed {ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] (C : Set (∀ i, X i)) (hC : @IsClosed _ (intervalTopology (∀ i, X i)) C) :
    @IsClosed _ (@Pi.topologicalSpace ι X fun i => intervalTopology (X i)) C := by
  let T : ∀ i, TopologicalSpace (X i) := fun i => intervalTopology (X i)
  have h1 : ClosedIciTopology (∀ i, X i) := ⟨fun a => by
    rw [← Set.pi_univ_Ici]
    exact isClosed_set_pi fun i _ => topology_isClosed_interval ⟨a i, Or.inl rfl⟩⟩
  have h2 : ClosedIicTopology (∀ i, X i) := ⟨fun a => by
    rw [← Set.pi_univ_Iic]
    exact isClosed_set_pi fun i _ => topology_isClosed_interval ⟨a i, Or.inr (Or.inl rfl)⟩⟩
  exact topology_isClosed_of_interval hC

/-- **Frink (1942)**, quoted on p. 31: if each `X i` has a greatest element and a least element,
then the interval topology of the direct product is the product of the interval topologies. -/
theorem claim_2_3_frink_product {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    [∀ i, OrderTop (X i)] [∀ i, OrderBot (X i)] :
    intervalTopology (∀ i, X i) =
      @Pi.topologicalSpace ι X fun i => intervalTopology (X i) := by
  classical
  apply le_antisymm
  · rw [topology_product_subbasis]
    refine le_generateFrom fun U hU => ?_
    obtain ⟨i, _, ⟨a, rfl | rfl⟩, rfl⟩ := Set.mem_iUnion.1 hU
    · refine TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨Function.update ⊥ i a, Or.inl (congrArg compl ?_)⟩
      ext x
      exact ⟨fun h => update_le_iff.2 ⟨h, fun _ _ => bot_le⟩, fun h => (update_le_iff.1 h).1⟩
    · refine TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨Function.update ⊤ i a, Or.inr (congrArg compl ?_)⟩
      ext x
      exact ⟨fun h => le_update_iff.2 ⟨h, fun _ _ => le_top⟩, fun h => (le_update_iff.1 h).1⟩
  · intro U hU
    let T := intervalTopology (∀ i, X i)
    have hc : IsClosed Uᶜ := isClosed_compl_iff.2 hU
    exact @isClosed_compl_iff _ (@Pi.topologicalSpace ι X fun i => intervalTopology (X i)) U
      |>.1 (claim_2_3_interval_closed_product_closed Uᶜ hc)

/-- Without greatest and least elements Frink's product theorem can fail (Topkis, p. 31): in `R^2`
the half-plane `{x | 0 ≤ x 0}` is closed in the usual topology, which is the product of the interval
topologies of the two lines, but it is not closed in the interval topology of `R^2`. -/
theorem claim_2_3_half_plane :
    IsClosed {x : Fin 2 → ℝ | 0 ≤ x 0} ∧
      ¬ @IsClosed _ (intervalTopology (Fin 2 → ℝ)) {x : Fin 2 → ℝ | 0 ≤ x 0} := by
  refine ⟨isClosed_le continuous_const (continuous_apply 0), fun hC => ?_⟩
  let T : TopologicalSpace (Fin 2 → ℝ) := intervalTopology (Fin 2 → ℝ)
  have hlim : Filter.Tendsto (fun t : ℝ => ![t, -t]) Filter.atTop
      (nhds (![-1, 0] : Fin 2 → ℝ)) := by
    refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
    rintro _ ⟨a, rfl | rfl⟩ -
    · filter_upwards [Filter.eventually_gt_atTop (-(a 1))] with t ht hle
      have h : a 1 ≤ -t := hle 1
      linarith
    · filter_upwards [Filter.eventually_gt_atTop (a 0)] with t ht hle
      have h : t ≤ a 0 := hle 0
      linarith
  have h : (0 : ℝ) ≤ -1 := hC.mem_of_tendsto hlim
    ((Filter.eventually_ge_atTop 0).mono fun t ht => ht)
  norm_num at h

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The induced set order

Topkis, *Supermodularity and Complementarity*, Section 2.4, pp. 32-38.

The relation `InducedLE` of module `Basics` is studied here: it is a partial order on the nonempty
sublattices of a lattice, and those are the largest collection of nonempty sets on which it is one
(Theorem 2.4.1); increasing correspondences are closed under intersection and products, have
increasing greatest and least selections, and correspond to sublattices of a product when the
parameters form a chain (Theorems 2.4.2-2.4.6); and Theorem 2.4.7 compares it with the weak order.

`InducedLE` holds vacuously when one of the sets is empty, so nonemptiness is an explicit hypothesis
where the result needs it, and is dropped where it does not. Correspondences are stated on a set `D`
of parameters; for a correspondence on all of `T` take `D = Set.univ`. Suprema and infima are stated
with `IsLUB`, `IsGLB`, `IsGreatest`, `IsLeast`.
-/

namespace Topkis.Lattices

/-! ### The induced set order as a partial order -/

/-- One-point sets are ordered by the induced set order exactly as their elements are
(Topkis, p. 32). -/
theorem claim_2_4_singleton {α : Type*} [Lattice α] (a b : α) :
    InducedLE ({a} : Set α) {b} ↔ a ≤ b := by
  constructor
  · intro h
    exact inf_eq_left.1 (h rfl rfl).1
  · rintro h _ rfl _ rfl
    exact ⟨inf_eq_left.2 h, sup_eq_right.2 h⟩

/-- **Lemma 2.4.1**, antisymmetry (Topkis, p. 32): the induced set order is antisymmetric on the
nonempty subsets of a lattice. -/
theorem lemma_2_4_1_antisymm {α : Type*} [Lattice α] {S T : Set α} (hS : S.Nonempty)
    (hT : T.Nonempty) (h1 : InducedLE S T) (h2 : InducedLE T S) : S = T := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  apply Set.Subset.antisymm
  · intro x hx
    have := (h2 (h1 hx hb).2 hx).1
    rwa [inf_comm, inf_sup_self] at this
  · intro y hy
    have := (h2 hy (h1 ha hy).1).2
    rwa [inf_comm, sup_inf_self] at this

/-- **Lemma 2.4.1**, transitivity (Topkis, p. 32): the induced set order is transitive on the
nonempty subsets of a lattice. Only the middle set has to be nonempty. -/
theorem lemma_2_4_1_trans {α : Type*} [Lattice α] {S T U : Set α} (hT : T.Nonempty)
    (h1 : InducedLE S T) (h2 : InducedLE T U) : InducedLE S U := by
  obtain ⟨y, hy⟩ := hT
  intro x hx z hz
  constructor
  · have h3 : (x ⊔ y) ⊓ z ∈ T := (h2 (h1 hx hy).2 hz).1
    have h4 := (h1 hx h3).1
    rwa [← inf_assoc, inf_sup_self] at h4
  · have h3 : x ⊔ (y ⊓ z) ∈ T := (h1 hx (h2 hy hz).1).2
    have h4 := (h2 h3 hz).2
    rwa [sup_assoc, sup_comm (y ⊓ z), inf_comm, sup_inf_self] at h4

/-- With the empty set included the induced set order is not antisymmetric: in every nonempty
lattice the whole space and the empty set are related both ways (Topkis, p. 33). -/
theorem claim_2_4_not_antisymm {α : Type*} [Lattice α] [Nonempty α] :
    ∃ S T : Set α, InducedLE S T ∧ InducedLE T S ∧ S ≠ T :=
  ⟨Set.univ, ∅, fun _ _ _ h => h.elim, fun _ h => h.elim, Set.univ_nonempty.ne_empty⟩

/-- With the empty set included the induced set order is not transitive, in every lattice with more
than one element (Topkis, p. 33). -/
theorem claim_2_4_not_transitive {α : Type*} [Lattice α] [Nontrivial α] :
    ∃ S T U : Set α, InducedLE S T ∧ InducedLE T U ∧ ¬ InducedLE S U := by
  have key : ∃ a b : α, ¬ a ≤ b := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    by_cases h : a ≤ b
    · exact ⟨b, a, fun h' => hab (le_antisymm h h')⟩
    · exact ⟨a, b, h⟩
  obtain ⟨a, b, hab⟩ := key
  exact ⟨{a}, ∅, {b}, fun _ _ _ h => h.elim, fun _ h => h.elim,
    fun h => hab ((claim_2_4_singleton a b).1 h)⟩

/-- The collection `𝓛(X)` of the nonempty sublattices of a lattice (Topkis, p. 32). -/
abbrev nonemptySublattices (α : Type*) [Lattice α] : Set (Set α) :=
  {S | S.Nonempty ∧ IsSublattice S}

/-- A set is a nonempty sublattice exactly when it is nonempty and related to itself, so the
nonempty sublattices are the largest collection of nonempty sets on which the induced set order is
reflexive (Topkis, p. 33). -/
theorem claim_2_4_reflexive_iff {α : Type*} [Lattice α] :
    (∀ S : Set α, S ∈ nonemptySublattices α ↔ S.Nonempty ∧ InducedLE S S) ∧
      ∀ 𝒞 : Set (Set α), (∀ S ∈ 𝒞, S.Nonempty) → (∀ S ∈ 𝒞, InducedLE S S) →
        𝒞 ⊆ nonemptySublattices α :=
  ⟨fun _ => and_congr_right fun _ => inducedLE_self_iff.symm,
    fun _ hne hrefl S hS => ⟨hne S hS, inducedLE_self_iff.1 (hrefl S hS)⟩⟩

/-- **Theorem 2.4.1**, first part (Topkis, p. 33): the nonempty sublattices of a lattice, with the
induced set order, are a partially ordered set. -/
abbrev inducedPartialOrder (α : Type*) [Lattice α] : PartialOrder (nonemptySublattices α) where
  le S T := InducedLE S.1 T.1
  lt S T := InducedLE S.1 T.1 ∧ ¬ InducedLE T.1 S.1
  le_refl S := inducedLE_self_iff.2 S.2.2
  le_trans _ T _ h1 h2 := lemma_2_4_1_trans T.2.1 h1 h2
  le_antisymm S T h1 h2 := Subtype.ext (lemma_2_4_1_antisymm S.2.1 T.2.1 h1 h2)

/-- **Theorem 2.4.1** (Topkis, p. 33). The induced set order is a partial order on the nonempty
sublattices of a lattice, and every collection of nonempty subsets on which it is a partial order
consists of sublattices. -/
theorem theorem_2_4_1 {α : Type*} [Lattice α] :
    IsPartialOrder (nonemptySublattices α) (fun S T => InducedLE S.1 T.1) ∧
      ∀ 𝒞 : Set (Set α), (∀ S ∈ 𝒞, S.Nonempty) →
        IsPartialOrder 𝒞 (fun S T => InducedLE S.1 T.1) → 𝒞 ⊆ nonemptySublattices α := by
  refine ⟨{ refl := (inducedPartialOrder α).le_refl
            trans := (inducedPartialOrder α).le_trans
            antisymm := (inducedPartialOrder α).le_antisymm }, fun 𝒞 hne h => ?_⟩
  exact claim_2_4_reflexive_iff.2 𝒞 hne fun S hS => h.refl ⟨S, hS⟩

/-- A correspondence with nonempty values is increasing on `D` in the sense of `IncreasingCorrOn`
exactly when it is an increasing function from `D` into the partially ordered set of nonempty
sublattices, which is the book's definition (Topkis, p. 33). -/
theorem claim_2_4_increasing_iff_monotone {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (hne : ∀ t ∈ D, (S t).Nonempty) :
    IncreasingCorrOn S D ↔ ∃ F : D → nonemptySublattices α, (∀ t, (F t).1 = S t) ∧
      ∀ s t, s ≤ t → (inducedPartialOrder α).le (F s) (F t) := by
  constructor
  · intro h
    exact ⟨fun t => ⟨S t, hne t t.2, h.isSublattice t.2⟩, fun _ => rfl,
      fun s t hst => h s.2 t.2 hst⟩
  · rintro ⟨F, hF, hmono⟩ s hs t ht hst
    have := hmono ⟨s, hs⟩ ⟨t, ht⟩ hst
    change InducedLE (F _).1 (F _).1 at this
    rwa [hF, hF] at this

/-- A correspondence that is increasing on `D` is increasing on every subset of `D`. -/
theorem IncreasingCorrOn.mono {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D E : Set τ} (h : IncreasingCorrOn S D) (hE : E ⊆ D) : IncreasingCorrOn S E :=
  fun _ hs _ ht hst => h (hE hs) (hE ht) hst

/-- A correspondence is decreasing exactly when it is increasing for the dual order of the
parameter. -/
theorem induced_decreasing_iff {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} : DecreasingCorrOn S D ↔
      IncreasingCorrOn (fun t : τᵒᵈ => S (OrderDual.ofDual t)) (OrderDual.ofDual ⁻¹' D) :=
  ⟨fun h _ hs _ ht hst => h ht hs hst, fun h _ hs _ ht hst => h ht hs hst⟩

/-- A function gives an increasing correspondence with one-point values exactly when it is
increasing. -/
theorem induced_singleton_corr {α τ : Type*} [Lattice α] [Preorder τ] {f : τ → α} {D : Set τ} :
    IncreasingCorrOn (fun t => {f t}) D ↔ MonotoneOn f D :=
  ⟨fun h _ hs _ ht hst => (claim_2_4_singleton _ _).1 (h hs ht hst),
    fun h _ hs _ ht hst => (claim_2_4_singleton _ _).2 (h hs ht hst)⟩

/-! ### Operations on increasing correspondences -/

/-- The induced set order is kept by intersections taken member by member. -/
theorem induced_iInter {α ι : Type*} [Lattice α] {S T : ι → Set α}
    (h : ∀ i, InducedLE (S i) (T i)) : InducedLE (⋂ i, S i) (⋂ i, T i) := by
  intro x hx y hy
  rw [Set.mem_iInter] at hx hy
  exact ⟨Set.mem_iInter.2 fun i => (h i (hx i) (hy i)).1,
    Set.mem_iInter.2 fun i => (h i (hx i) (hy i)).2⟩

/-- The induced set order is kept by the intersection of two pairs of sets. -/
theorem induced_inter {α : Type*} [Lattice α] {S T S' T' : Set α}
    (h : InducedLE S T) (h' : InducedLE S' T') : InducedLE (S ∩ S') (T ∩ T') :=
  fun _ hx _ hy => ⟨⟨(h hx.1 hy.1).1, (h' hx.2 hy.2).1⟩, ⟨(h hx.1 hy.1).2, (h' hx.2 hy.2).2⟩⟩

/-- **Theorem 2.4.2** (Topkis, p. 34). The intersection of any family of increasing correspondences
is an increasing correspondence. The book assumes that the intersections are nonempty; this only
serves to make them members of the collection of nonempty sublattices. -/
theorem theorem_2_4_2 {α τ ι : Type*} [Lattice α] [Preorder τ] {S : ι → τ → Set α} {D : Set τ}
    (h : ∀ i, IncreasingCorrOn (S i) D) : IncreasingCorrOn (fun t => ⋂ i, S i t) D :=
  fun _ hs _ ht hst => induced_iInter fun i => h i hs ht hst

/-- **Theorem 2.4.2** for two correspondences. -/
theorem theorem_2_4_2_inter {α τ : Type*} [Lattice α] [Preorder τ] {S S' : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) (h' : IncreasingCorrOn S' D) :
    IncreasingCorrOn (fun t => S t ∩ S' t) D :=
  fun _ hs _ ht hst => induced_inter (h hs ht hst) (h' hs ht hst)

/-- The closed interval `[x, ∞)` is increasing in `x` (Topkis, p. 34). -/
theorem claim_2_4_Ici_increasing {α : Type*} [Lattice α] :
    IncreasingCorrOn (fun x : α => Set.Ici x) Set.univ :=
  fun _ _ _ _ hst _ hx _ hy => ⟨le_inf hx (hst.trans hy), le_sup_of_le_right hy⟩

/-- The closed interval `(-∞, x]` is increasing in `x` (Topkis, p. 34). -/
theorem claim_2_4_Iic_increasing {α : Type*} [Lattice α] :
    IncreasingCorrOn (fun x : α => Set.Iic x) Set.univ :=
  fun _ _ _ _ hst _ hx _ hy => ⟨inf_le_of_left_le hx, sup_le (le_trans hx hst) hy⟩

/-- **Example 2.4.1**(a) (Topkis, p. 35). For a sublattice `S` the set `S ∩ [x, ∞)` is increasing in
`x` on the set of `x` for which it is nonempty. -/
theorem example_2_4_1_a {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S) :
    IncreasingCorrOn (fun x => S ∩ Set.Ici x) {x | (S ∩ Set.Ici x).Nonempty} :=
  fun _ _ _ _ hst => induced_inter (inducedLE_self_iff.2 hS)
    (claim_2_4_Ici_increasing trivial trivial hst)

/-- **Example 2.4.1**(b) (Topkis, p. 35). For a sublattice `S` the set `S ∩ (-∞, x]` is increasing
in `x` on the set of `x` for which it is nonempty. -/
theorem example_2_4_1_b {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S) :
    IncreasingCorrOn (fun x => S ∩ Set.Iic x) {x | (S ∩ Set.Iic x).Nonempty} :=
  fun _ _ _ _ hst => induced_inter (inducedLE_self_iff.2 hS)
    (claim_2_4_Iic_increasing trivial trivial hst)

/-- **Example 2.4.1**(c) (Topkis, p. 35). For a sublattice `S` the set `S ∩ [x', x'']` is increasing
in `(x', x'')` on the set of pairs for which it is nonempty. -/
theorem example_2_4_1_c {α : Type*} [Lattice α] {S : Set α} (hS : IsSublattice S) :
    IncreasingCorrOn (fun p : α × α => S ∩ Set.Icc p.1 p.2)
      {p | (S ∩ Set.Icc p.1 p.2).Nonempty} := by
  intro p _ q _ hpq
  exact induced_inter (inducedLE_self_iff.2 hS)
    (induced_inter (claim_2_4_Ici_increasing trivial trivial hpq.1)
      (claim_2_4_Iic_increasing trivial trivial hpq.2))

/-- **Example 2.4.2** (Topkis, p. 35). The direct product of increasing correspondences is an
increasing correspondence into the direct product of the lattices. -/
theorem example_2_4_2 {ι τ : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [Preorder τ]
    {S : ∀ i, τ → Set (X i)} {D : Set τ} (h : ∀ i, IncreasingCorrOn (S i) D) :
    IncreasingCorrOn (fun t => Set.univ.pi fun i => S i t) D :=
  fun _ hs _ ht hst _ hx _ hy => ⟨fun i _ => (h i hs ht hst (hx i trivial) (hy i trivial)).1,
    fun i _ => (h i hs ht hst (hx i trivial) (hy i trivial)).2⟩

/-! ### Increasing selections -/

/-- The function `x` is a **selection** from the correspondence `S` on the set `D` of parameters
(Topkis, p. 35). An increasing selection is one that is also `MonotoneOn` on `D`, a decreasing
selection one that is `AntitoneOn` on `D`. -/
def IsSelectionOn {α τ : Type*} (x : τ → α) (S : τ → Set α) (D : Set τ) : Prop :=
  ∀ t ∈ D, x t ∈ S t

/-- **Lemma 2.4.2**, suprema (Topkis, p. 35): `S ⊑ T` implies `sup S ≤ sup T` when both suprema
exist. Only `T` has to be nonempty. -/
theorem lemma_2_4_2_sup {α : Type*} [Lattice α] {S T : Set α} (hT : T.Nonempty)
    (h : InducedLE S T) {s t : α} (hs : IsLUB S s) (ht : IsLUB T t) : s ≤ t := by
  obtain ⟨y, hy⟩ := hT
  exact hs.2 fun x hx => le_trans le_sup_left (ht.1 (h hx hy).2)

/-- **Lemma 2.4.2**, infima (Topkis, p. 35): `S ⊑ T` implies `inf S ≤ inf T` when both infima exist.
Only `S` has to be nonempty. -/
theorem lemma_2_4_2_inf {α : Type*} [Lattice α] {S T : Set α} (hS : S.Nonempty)
    (h : InducedLE S T) {s t : α} (hs : IsGLB S s) (ht : IsGLB T t) : s ≤ t := by
  obtain ⟨x, hx⟩ := hS
  exact ht.2 fun y hy => le_trans (hs.1 (h hx hy).1) inf_le_right

/-- **Theorem 2.4.3**, greatest elements (Topkis, p. 35): if each value of an increasing
correspondence has a greatest element, then the greatest element is an increasing selection. -/
theorem theorem_2_4_3_greatest {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) {x : τ → α} (hx : ∀ t ∈ D, IsGreatest (S t) (x t)) :
    IsSelectionOn x S D ∧ MonotoneOn x D :=
  ⟨fun t ht => (hx t ht).1, fun s hs t ht hst =>
    lemma_2_4_2_sup ⟨_, (hx t ht).1⟩ (h hs ht hst) (hx s hs).isLUB (hx t ht).isLUB⟩

/-- **Theorem 2.4.3**, least elements (Topkis, p. 35): if each value of an increasing correspondence
has a least element, then the least element is an increasing selection. -/
theorem theorem_2_4_3_least {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) {x : τ → α} (hx : ∀ t ∈ D, IsLeast (S t) (x t)) :
    IsSelectionOn x S D ∧ MonotoneOn x D :=
  ⟨fun t ht => (hx t ht).1, fun s hs t ht hst =>
    lemma_2_4_2_inf ⟨_, (hx s hs).1⟩ (h hs ht hst) (hx s hs).isGLB (hx t ht).isGLB⟩

/-- **Theorem 2.4.3** for nonempty subcomplete values: each value has a greatest and a least
element, and the greatest and the least elements are increasing selections. The finite case and the
compact case of the theorem are instances. -/
theorem theorem_2_4_3_subcomplete {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hc : ∀ t ∈ D, IsSubcomplete (S t)) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → α, (∀ t ∈ D, IsGreatest (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → α, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  ⟨fun t ht => ⟨(hc t ht).exists_isGreatest (hne t ht), (hc t ht).exists_isLeast (hne t ht)⟩,
    fun _ hx => theorem_2_4_3_greatest h hx, fun _ hx => theorem_2_4_3_least h hx⟩

/-- **Theorem 2.4.3**, finite values (Topkis, pp. 35-36): if an increasing correspondence has finite
nonempty values, then each value has a greatest and a least element, and these are increasing
selections. -/
theorem theorem_2_4_3_finite {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hfin : ∀ t ∈ D, (S t).Finite) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → α, (∀ t ∈ D, IsGreatest (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → α, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  theorem_2_4_3_subcomplete h hne fun t ht =>
    claim_2_3_finite_subcomplete (h.isSublattice ht) (hfin t ht)

/-- **Theorem 2.4.3**, compact values in `R^n` (Topkis, pp. 35-36): if an increasing correspondence
has nonempty compact values in `R^n`, then each value has a greatest and a least element, and these
are increasing selections. -/
theorem theorem_2_4_3_compact {ι τ : Type*} [Preorder τ] {S : τ → Set (ι → ℝ)}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hc : ∀ t ∈ D, IsCompact (S t)) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → ι → ℝ, (∀ t ∈ D, IsGreatest (S t) (x t)) →
        IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → ι → ℝ, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  theorem_2_4_3_subcomplete h hne fun t ht => (theorem_2_3_1 (h.isSublattice ht)).2 (hc t ht)

/-- **Theorem 2.4.3**, compact values in a lattice with a topology in which the closed intervals are
closed. The book remarks (pp. 31-32) that the last part of the theorem extends beyond `R^n`. -/
theorem theorem_2_4_3_compact_general {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {S : τ → Set α}
    {D : Set τ} (h : IncreasingCorrOn S D) (hne : ∀ t ∈ D, (S t).Nonempty)
    (hc : ∀ t ∈ D, IsCompact (S t)) :
    (∀ t ∈ D, (∃ g, IsGreatest (S t) g) ∧ ∃ l, IsLeast (S t) l) ∧
      (∀ x : τ → α, (∀ t ∈ D, IsGreatest (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D) ∧
      ∀ x : τ → α, (∀ t ∈ D, IsLeast (S t) (x t)) → IsSelectionOn x S D ∧ MonotoneOn x D :=
  theorem_2_4_3_subcomplete h hne fun t ht =>
    topology_isSubcomplete_of_isCompact (h.isSublattice ht) (hc t ht)

/-- **Theorem 2.4.4**, suprema (Topkis, p. 36). Let `S` be an increasing correspondence and let the
lattice or the set of parameters be finite. For any selection `x`, increasing or not, the supremum
of the `x τ` with `τ ≤ t` exists and is an increasing selection. -/
theorem theorem_2_4_4_sup {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (hfin : Finite α ∨ D.Finite) (h : IncreasingCorrOn S D) {x : τ → α}
    (hx : IsSelectionOn x S D) :
    ∃ y : τ → α, (∀ t ∈ D, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (y t)) ∧
      IsSelectionOn y S D ∧ MonotoneOn y D := by
  classical
  have key : ∀ t ∈ D, ∃ y ∈ S t, IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) y := by
    intro t ht
    have hA : (x '' {s | s ∈ D ∧ s ≤ t}).Finite := by
      rcases hfin with hα | hD
      · exact Set.toFinite _
      · exact (hD.subset fun s hs => hs.1).image x
    have hind : ∃ y ∈ S t, IsLUB (insert (x t) (x '' {s | s ∈ D ∧ s ≤ t})) y := by
      refine Set.Finite.induction_on_subset
        (motive := fun F _ => ∃ y ∈ S t, IsLUB (insert (x t) F) y) _ hA ?_ ?_
      · exact ⟨x t, hx t ht, by simp⟩
      · rintro _ F ⟨s, ⟨hs, hst⟩, rfl⟩ _ _ ⟨y, hy, hl⟩
        exact ⟨x s ⊔ y, (h hs ht hst (hx s hs) hy).2, by rw [Set.insert_comm]; exact hl.insert _⟩
    rwa [Set.insert_eq_of_mem (Set.mem_image_of_mem x
      (show t ∈ {s | s ∈ D ∧ s ≤ t} from ⟨ht, le_rfl⟩))] at hind
  refine ⟨fun t => if ht : t ∈ D then (key t ht).choose else x t, ?_⟩
  have hl : ∀ t ∈ D, (if ht : t ∈ D then (key t ht).choose else x t) ∈ S t ∧
      IsLUB (x '' {s | s ∈ D ∧ s ≤ t}) (if ht : t ∈ D then (key t ht).choose else x t) := by
    intro t ht
    simpa [ht] using (key t ht).choose_spec
  refine ⟨fun t ht => (hl t ht).2, fun t ht => (hl t ht).1, fun s hs t ht hst => ?_⟩
  exact isLUB_le_iff (hl s hs).2 |>.2 fun a ha => (hl t ht).2.1
    (Set.image_mono (show {r | r ∈ D ∧ r ≤ s} ⊆ {r | r ∈ D ∧ r ≤ t} from
      fun _ hr => ⟨hr.1, hr.2.trans hst⟩) ha)

/-- **Theorem 2.4.4**, infima (Topkis, p. 36). Let `S` be an increasing correspondence and let the
lattice or the set of parameters be finite. For any selection `x`, increasing or not, the infimum
of the `x τ` with `t ≤ τ` exists and is an increasing selection. -/
theorem theorem_2_4_4_inf {α τ : Type*} [Lattice α] [Preorder τ] {S : τ → Set α} {D : Set τ}
    (hfin : Finite α ∨ D.Finite) (h : IncreasingCorrOn S D) {x : τ → α}
    (hx : IsSelectionOn x S D) :
    ∃ y : τ → α, (∀ t ∈ D, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (y t)) ∧
      IsSelectionOn y S D ∧ MonotoneOn y D := by
  classical
  have key : ∀ t ∈ D, ∃ y ∈ S t, IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) y := by
    intro t ht
    have hA : (x '' {s | s ∈ D ∧ t ≤ s}).Finite := by
      rcases hfin with hα | hD
      · exact Set.toFinite _
      · exact (hD.subset fun s hs => hs.1).image x
    have hind : ∃ y ∈ S t, IsGLB (insert (x t) (x '' {s | s ∈ D ∧ t ≤ s})) y := by
      refine Set.Finite.induction_on_subset
        (motive := fun F _ => ∃ y ∈ S t, IsGLB (insert (x t) F) y) _ hA ?_ ?_
      · exact ⟨x t, hx t ht, by simp⟩
      · rintro _ F ⟨s, ⟨hs, hst⟩, rfl⟩ _ _ ⟨y, hy, hl⟩
        exact ⟨x s ⊓ y, inf_comm (x s) y ▸ (h ht hs hst hy (hx s hs)).1, by
          rw [Set.insert_comm]; exact hl.insert _⟩
    rwa [Set.insert_eq_of_mem (Set.mem_image_of_mem x
      (show t ∈ {s | s ∈ D ∧ t ≤ s} from ⟨ht, le_rfl⟩))] at hind
  refine ⟨fun t => if ht : t ∈ D then (key t ht).choose else x t, ?_⟩
  have hl : ∀ t ∈ D, (if ht : t ∈ D then (key t ht).choose else x t) ∈ S t ∧
      IsGLB (x '' {s | s ∈ D ∧ t ≤ s}) (if ht : t ∈ D then (key t ht).choose else x t) := by
    intro t ht
    simpa [ht] using (key t ht).choose_spec
  refine ⟨fun t ht => (hl t ht).2, fun t ht => (hl t ht).1, fun s hs t ht hst => ?_⟩
  exact le_isGLB_iff (hl t ht).2 |>.2 fun a ha => (hl s hs).2.1
    (Set.image_mono (show {r | r ∈ D ∧ t ≤ r} ⊆ {r | r ∈ D ∧ s ≤ r} from
      fun _ hr => ⟨hr.1, hst.trans hr.2⟩) ha)

/-! ### Comparison with orders given by selections -/

/-- The induced set order is stronger than "there are ordered selections": nonempty sets with
`S ⊑ T` contain `a ∈ S` and `b ∈ T` with `a ≤ b` (Topkis, p. 32). -/
theorem claim_2_4_exists_ordered_selection {α : Type*} [Lattice α] {S T : Set α}
    (hS : S.Nonempty) (hT : T.Nonempty) (h : InducedLE S T) : ∃ a ∈ S, ∃ b ∈ T, a ≤ b := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hT
  exact ⟨a, ha, _, (h ha hb).2, le_sup_left⟩

/-- The induced set order is weaker than "all selections are ordered": if every element of `S` lies
below every element of `T`, then `S ⊑ T` (Topkis, p. 32). -/
theorem claim_2_4_all_selections_ordered {α : Type*} [Lattice α] {S T : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ T, a ≤ b) : InducedLE S T :=
  fun a ha b hb => ⟨by rwa [inf_eq_left.2 (h a ha b hb)], by rwa [sup_eq_right.2 (h a ha b hb)]⟩

/-- Both comparisons with the orders by selections are strict, for sublattices of a two-point chain
(Topkis, p. 32): `{0, 1}` and `{0}` have ordered selections but are not related by the induced set
order, and `{0, 1}` is related to itself but not all of its selections are ordered. -/
theorem claim_2_4_selection_orders_strict :
    ((∃ a ∈ ({0, 1} : Set (Fin 2)), ∃ b ∈ ({0} : Set (Fin 2)), a ≤ b) ∧
      ¬ InducedLE ({0, 1} : Set (Fin 2)) {0}) ∧
    (InducedLE ({0, 1} : Set (Fin 2)) {0, 1} ∧
      ¬ ∀ a ∈ ({0, 1} : Set (Fin 2)), ∀ b ∈ ({0, 1} : Set (Fin 2)), a ≤ b) := by
  refine ⟨⟨⟨0, by simp, 0, rfl, le_rfl⟩, fun h => ?_⟩, fun a _ b _ => ?_, fun h => ?_⟩
  · have := (h (show (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp) (Set.mem_singleton 0)).2
    simp at this
  · have key : ∀ c : Fin 2, c ∈ ({0, 1} : Set (Fin 2)) := by
      intro c; fin_cases c <;> simp
    exact ⟨key _, key _⟩
  · exact absurd (h 1 (by simp) 0 (by simp)) (by decide)

/-! ### Increasing correspondences and sublattices of a product -/

/-- **Theorem 2.4.5**(a) (Topkis, p. 37). The section `S_t` of a sublattice of `X × T` is increasing
in `t` on the projection of the sublattice on `T`, the set of `t` with a nonempty section. -/
theorem theorem_2_4_5_a {α τ : Type*} [Lattice α] [Lattice τ] {S : Set (α × τ)}
    (hS : IsSublattice S) : IncreasingCorrOn (sectionAt S) {t | (sectionAt S t).Nonempty} := by
  intro s _ t _ hst x hx y hy
  have h1 := hS.infClosed (mem_sectionAt.1 hx) (mem_sectionAt.1 hy)
  have h2 := hS.supClosed (mem_sectionAt.1 hx) (mem_sectionAt.1 hy)
  rw [Prod.mk_inf_mk, inf_eq_left.2 hst] at h1
  rw [Prod.mk_sup_mk, sup_eq_right.2 hst] at h2
  exact ⟨h1, h2⟩

/-- **Theorem 2.4.5**(b) (Topkis, p. 37). Let the parameters form a chain and let the correspondence
`S` be increasing on the set of `t` with `S t` nonempty. Then the graph `{(x, t) | x ∈ S t}` is a
sublattice of `X × T`. -/
theorem theorem_2_4_5_b {α τ : Type*} [Lattice α] [LinearOrder τ] {S : τ → Set α}
    (h : IncreasingCorrOn S {t | (S t).Nonempty}) :
    IsSublattice {p : α × τ | p.1 ∈ S p.2} := by
  have key : ∀ (x y : α) (s t : τ), x ∈ S s → y ∈ S t → s ≤ t →
      x ⊓ y ∈ S (s ⊓ t) ∧ x ⊔ y ∈ S (s ⊔ t) := by
    intro x y s t hx hy hst
    have := h ⟨x, hx⟩ ⟨y, hy⟩ hst hx hy
    rwa [inf_eq_left.2 hst, sup_eq_right.2 hst]
  constructor
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
    rcases le_total s t with hst | hst
    · exact (key x y s t hx hy hst).2
    · rw [sup_comm]; exact (key y x t s hy hx hst).2
  · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
    rcases le_total s t with hst | hst
    · exact (key x y s t hx hy hst).1
    · rw [inf_comm]; exact (key y x t s hy hx hst).1

/-- For a chain `T` of parameters, a correspondence with nonempty values is increasing if and only
if its values are the sections of a sublattice of `X × T` (Topkis, p. 36). -/
theorem claim_2_4_increasing_iff_sections {α τ : Type*} [Lattice α] [LinearOrder τ]
    {S : τ → Set α} (hne : ∀ t, (S t).Nonempty) :
    IncreasingCorrOn S Set.univ ↔
      ∃ P : Set (α × τ), IsSublattice P ∧ ∀ t, sectionAt P t = S t := by
  constructor
  · intro h
    exact ⟨_, theorem_2_4_5_b (h.mono (Set.subset_univ _)), fun t => rfl⟩
  · rintro ⟨P, hP, hsec⟩
    have h := theorem_2_4_5_a hP
    rw [show sectionAt P = S from funext hsec] at h
    exact h.mono fun t _ => hne t

/-- The set `{(0, (0, 0)), (1, (0, 1)), (1, (1, 0)), (2, (1, 1))}` of **Example 2.4.3**
(Topkis, p. 37). -/
abbrev example243Set : Set (Fin 3 × (Fin 2 × Fin 2)) :=
  {(0, (0, 0)), (1, (0, 1)), (1, (1, 0)), (2, (1, 1))}

/-- **Example 2.4.3** (Topkis, p. 37). With `X = {0, 1, 2}` and `T = {0, 1} × {0, 1}`, which is not
a chain, the sections of `example243Set` are nonempty and increasing in `t` on all of `T`, but the
set is not a sublattice of `X × T`; no sublattice has these sections. So part (b) of
Theorem 2.4.5 needs the parameters to form a chain. -/
theorem example_2_4_3 :
    (∀ t, (sectionAt example243Set t).Nonempty) ∧
      IncreasingCorrOn (sectionAt example243Set) Set.univ ∧
      ¬ IsSublattice example243Set ∧
      ¬ ∃ P : Set (Fin 3 × (Fin 2 × Fin 2)), IsSublattice P ∧
        ∀ t, sectionAt P t = sectionAt example243Set t := by
  let f : Fin 2 × Fin 2 → Fin 3 := fun t => ⟨t.1.1 + t.2.1, by omega⟩
  have hsec : ∀ t, sectionAt example243Set t = {f t} := by
    intro t
    ext x
    simp only [sectionAt, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x t
    decide
  have hnot : ¬ IsSublattice example243Set := by
    intro h
    have := h.supClosed (show ((1 : Fin 3), ((0 : Fin 2), (1 : Fin 2))) ∈ example243Set by simp)
      (show ((1 : Fin 3), ((1 : Fin 2), (0 : Fin 2))) ∈ example243Set by simp)
    revert this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  refine ⟨fun t => ⟨f t, by rw [hsec]; rfl⟩, ?_, hnot, ?_⟩
  · rw [show sectionAt example243Set = fun t => {f t} from funext hsec, induced_singleton_corr]
    intro s _ t _ hst
    revert s t
    decide
  · rintro ⟨P, hP, hPs⟩
    refine hnot ?_
    have : P = example243Set := by
      ext ⟨x, t⟩
      exact Set.ext_iff.1 (hPs t) x
    exact this ▸ hP

/-- **Lemma 2.4.3** (Topkis, p. 37). If the parameters form a chain, then the union of the values of
an increasing correspondence is a sublattice. -/
theorem lemma_2_4_3 {α τ : Type*} [Lattice α] [LinearOrder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) : IsSublattice (⋃ t ∈ D, S t) := by
  constructor
  · intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    rcases le_total s t with hst | hst
    · exact Set.mem_iUnion₂.2 ⟨t, ht, (h hs ht hst hxs hyt).2⟩
    · exact Set.mem_iUnion₂.2 ⟨s, hs, sup_comm x y ▸ (h ht hs hst hyt hxs).2⟩
  · intro x hx y hy
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    rcases le_total s t with hst | hst
    · exact Set.mem_iUnion₂.2 ⟨s, hs, (h hs ht hst hxs hyt).1⟩
    · exact Set.mem_iUnion₂.2 ⟨t, ht, inf_comm x y ▸ (h ht hs hst hyt hxs).1⟩

/-- **Theorem 2.4.6** (Topkis, p. 38). Let the parameters form a chain and let each value of the
increasing correspondence `S` have a greatest element `g t` and a least element `l t`. Then there is
one sublattice `X'`, the union of the values, with `S t = X' ∩ [l t, g t]` for each `t`. -/
theorem theorem_2_4_6 {α τ : Type*} [Lattice α] [LinearOrder τ] {S : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn S D) {g l : τ → α} (hg : ∀ t ∈ D, IsGreatest (S t) (g t))
    (hl : ∀ t ∈ D, IsLeast (S t) (l t)) :
    ∃ X' : Set α, IsSublattice X' ∧ (∀ t ∈ D, S t = X' ∩ Set.Icc (l t) (g t)) ∧
      X' = ⋃ t ∈ D, S t := by
  refine ⟨_, lemma_2_4_3 h, fun t ht => Set.Subset.antisymm ?_ ?_, rfl⟩
  · exact fun x hx => ⟨Set.mem_iUnion₂.2 ⟨t, ht, hx⟩, (hl t ht).2 hx, (hg t ht).2 hx⟩
  · rintro x ⟨hx, hlx, hxg⟩
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    rcases le_total t s with hts | hst
    · have := (h ht hs hts (hg t ht).1 hxs).1
      rwa [inf_eq_right.2 hxg] at this
    · have := (h hs ht hst hxs (hl t ht).1).2
      rwa [sup_eq_left.2 hlx] at this

/-! ### The weak induced set order -/

/-- The weak induced set order in terms of closed intervals (Topkis, p. 38). -/
theorem claim_2_4_weak_iff {α : Type*} [Preorder α] {S T : Set α} :
    WeakInducedLE S T ↔
      (∀ a ∈ S, (T ∩ Set.Ici a).Nonempty) ∧ ∀ b ∈ T, (S ∩ Set.Iic b).Nonempty :=
  Iff.rfl

/-- The weak induced set order is reflexive (Topkis, p. 38). -/
theorem claim_2_4_weak_refl {α : Type*} [Preorder α] (S : Set α) : WeakInducedLE S S :=
  ⟨fun a ha => ⟨a, ha, le_rfl⟩, fun a ha => ⟨a, ha, le_rfl⟩⟩

/-- The weak induced set order is transitive (Topkis, p. 38). -/
theorem claim_2_4_weak_trans {α : Type*} [Preorder α] {S T U : Set α} (h1 : WeakInducedLE S T)
    (h2 : WeakInducedLE T U) : WeakInducedLE S U := by
  constructor
  · intro a ha
    obtain ⟨b, hb, hab⟩ := h1.1 a ha
    obtain ⟨c, hc, hbc⟩ := h2.1 b hb
    exact ⟨c, hc, hab.trans hbc⟩
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := h2.2 c hc
    obtain ⟨a, ha, hab⟩ := h1.2 b hb
    exact ⟨a, ha, hab.trans hbc⟩

/-- The weak induced set order is not antisymmetric (Topkis, p. 38): `{0, 1, 3}` and `{0, 2, 3}` are
related both ways. -/
theorem claim_2_4_weak_not_antisymm :
    WeakInducedLE ({0, 1, 3} : Set ℕ) {0, 2, 3} ∧ WeakInducedLE ({0, 2, 3} : Set ℕ) {0, 1, 3} ∧
      ({0, 1, 3} : Set ℕ) ≠ {0, 2, 3} := by
  refine ⟨⟨fun a ha => ⟨3, by simp, ?_⟩, fun b _ => ⟨0, by simp, Nat.zero_le b⟩⟩,
    ⟨fun a ha => ⟨3, by simp, ?_⟩, fun b _ => ⟨0, by simp, Nat.zero_le b⟩⟩, fun h => ?_⟩
  · rcases ha with rfl | rfl | rfl <;> omega
  · rcases ha with rfl | rfl | rfl <;> omega
  · have : (1 : ℕ) ∈ ({0, 2, 3} : Set ℕ) := h ▸ (by simp)
    simp at this

/-- On nonempty sets the induced set order is stronger than the weak induced set order
(Topkis, p. 38). -/
theorem claim_2_4_induced_weak {α : Type*} [Lattice α] {S T : Set α} (hS : S.Nonempty)
    (hT : T.Nonempty) (h : InducedLE S T) : WeakInducedLE S T := by
  obtain ⟨a₀, ha₀⟩ := hS
  obtain ⟨b₀, hb₀⟩ := hT
  exact ⟨fun a ha => ⟨_, (h ha hb₀).2, le_sup_left⟩, fun b hb => ⟨_, (h ha₀ hb).1, inf_le_right⟩⟩

/-- The induced set order is strictly stronger than the weak one, also for sublattices: `{0, 1, 3}`
and `{0, 2, 3}` are related by the weak order but not by the induced set order (Topkis, p. 38). -/
theorem claim_2_4_weak_not_induced :
    WeakInducedLE ({0, 1, 3} : Set ℕ) {0, 2, 3} ∧ ¬ InducedLE ({0, 1, 3} : Set ℕ) {0, 2, 3} := by
  refine ⟨claim_2_4_weak_not_antisymm.1, fun h => ?_⟩
  have := (h (show (1 : ℕ) ∈ ({0, 1, 3} : Set ℕ) by simp)
    (show (0 : ℕ) ∈ ({0, 2, 3} : Set ℕ) by simp)).2
  simp at this

/-- **Theorem 2.4.7** (Topkis, p. 38). Let `S` and `T` be sublattices. If
`S ∩ [a, b] ⊑_w T ∩ [a, b]` for each interval `[a, b]` that meets both `S` and `T`, then `S ⊑ T`.
Nonemptiness of `S` and `T` is not needed. -/
theorem theorem_2_4_7 {α : Type*} [Lattice α] {S T : Set α} (hS : IsSublattice S)
    (hT : IsSublattice T)
    (h : ∀ a b, (S ∩ Set.Icc a b).Nonempty → (T ∩ Set.Icc a b).Nonempty →
      WeakInducedLE (S ∩ Set.Icc a b) (T ∩ Set.Icc a b)) : InducedLE S T := by
  intro x hx y hy
  have hx' : x ∈ S ∩ Set.Icc (x ⊓ y) (x ⊔ y) := ⟨hx, inf_le_left, le_sup_left⟩
  have hy' : y ∈ T ∩ Set.Icc (x ⊓ y) (x ⊔ y) := ⟨hy, inf_le_right, le_sup_right⟩
  have hw := h _ _ ⟨x, hx'⟩ ⟨y, hy'⟩
  constructor
  · obtain ⟨z, hz, hzy⟩ := hw.2 y hy'
    have : x ⊓ y = x ⊓ z :=
      le_antisymm (le_inf inf_le_left hz.2.1) (le_inf inf_le_left (inf_le_of_right_le hzy))
    exact this ▸ hS.infClosed hx hz.1
  · obtain ⟨z, hz, hxz⟩ := hw.1 x hx'
    have : x ⊔ y = z ⊔ y :=
      le_antisymm (sup_le (le_sup_of_le_left hxz) le_sup_right) (sup_le hz.2.2 le_sup_right)
    exact this ▸ hT.supClosed hz.1 hy

/-- The converse of **Theorem 2.4.7**, so that the theorem characterises the induced set order in
terms of the weak one, as the text says (Topkis, p. 38). -/
theorem theorem_2_4_7_iff {α : Type*} [Lattice α] {S T : Set α} (hS : IsSublattice S)
    (hT : IsSublattice T) :
    InducedLE S T ↔ ∀ a b, (S ∩ Set.Icc a b).Nonempty → (T ∩ Set.Icc a b).Nonempty →
      WeakInducedLE (S ∩ Set.Icc a b) (T ∩ Set.Icc a b) := by
  refine ⟨fun h a b hSn hTn => claim_2_4_induced_weak hSn hTn ?_, theorem_2_4_7 hS hT⟩
  exact fun x hx y hy => ⟨⟨(h hx.1 hy.1).1, le_inf hx.2.1 hy.2.1, inf_le_of_left_le hx.2.2⟩,
    ⟨(h hx.1 hy.1).2, le_sup_of_le_left hx.2.1, sup_le hx.2.2 hy.2.2⟩⟩

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Fixed points of increasing correspondences

Topkis, *Supermodularity and Complementarity*, Section 2.5, pp. 38-42: Zhou's fixed-point theorem
(Theorem 2.5.1), Tarski's (Corollary 2.5.1), an example whose fixed points are not a sublattice
(Example 2.5.1), and the comparison of fixed points across a parameter (Theorem 2.5.2 and
Corollary 2.5.2).

Each result has two forms.

* The names ending in `_on` are for a correspondence on a nonempty subcomplete sublattice `S` of a
  lattice `α`, with values contained in `S`. For `α = ι → ℝ` a sublattice is subcomplete exactly
  when it is compact (`theorem_2_3_1`).
* The names without `_on` are the book's statements for a complete lattice, a Mathlib
  `CompleteLattice` type; they are the case `S = Set.univ`.

A fixed point of the correspondence `Y` is an `x` with `x ∈ Y x`. "The set of fixed points is a
complete lattice" is `IsCompleteLatticeOn`: each nonempty set of fixed points has a least upper
bound and a greatest lower bound among the fixed points.
-/

namespace Topkis.Lattices

/-- For a correspondence with one-point values the fixed points of the correspondence and of the
function are the same (Topkis, p. 39). -/
theorem claim_2_5_fixed_point_singleton {α : Type*} (f : α → α) (x : α) :
    x ∈ ({f x} : Set α) ↔ f x = x :=
  eq_comm

/-! ### Zhou's theorem -/

/-- The greatest fixed point of an increasing correspondence on a nonempty subcomplete sublattice.
Of the values only the existence of a greatest element is used. -/
theorem fixedPoint_greatest {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hg : ∀ x ∈ S, ∃ g, IsGreatest (Y x) g) :
    ∃ g, IsLUB {x | x ∈ S ∧ (Y x ∩ Set.Ici x).Nonempty} g ∧ IsGreatest {x | x ∈ S ∧ x ∈ Y x} g := by
  obtain ⟨b, hbS, hb⟩ := hS.exists_isLeast hne
  obtain ⟨gb, hgb, -⟩ := hg b hbS
  obtain ⟨g, hgS, hl⟩ := hS.exists_isLUB {x | x ∈ S ∧ (Y x ∩ Set.Ici x).Nonempty}
    (fun x hx => hx.1) ⟨b, hbS, gb, hgb, hb (hYS b hbS hgb)⟩
  obtain ⟨y, hy, hymax⟩ := hg g hgS
  have hyS : y ∈ S := hYS g hgS hy
  have hgy : g ≤ y := hl.2 fun x hx => by
    obtain ⟨z, hz, hxz⟩ := hx.2
    exact le_trans hxz (le_trans le_sup_left (hymax (hY hx.1 hgS (hl.1 hx) hz hy).2))
  obtain ⟨z, hz, -⟩ := hg y hyS
  have hyg : y ≤ g := hl.1 ⟨hyS, _, (hY hgS hyS hgy hy hz).2, le_sup_left⟩
  have hEq : g = y := le_antisymm hgy hyg
  refine ⟨g, hl, ⟨hgS, ?_⟩, fun x hx => hl.1 ⟨hx.1, x, hx.2, le_rfl⟩⟩
  rw [← hEq] at hy
  exact hy

/-- The least fixed point of an increasing correspondence on a nonempty subcomplete sublattice. Of
the values only the existence of a least element is used. -/
theorem fixedPoint_least {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hg : ∀ x ∈ S, ∃ g, IsLeast (Y x) g) :
    ∃ g, IsGLB {x | x ∈ S ∧ (Y x ∩ Set.Iic x).Nonempty} g ∧ IsLeast {x | x ∈ S ∧ x ∈ Y x} g := by
  obtain ⟨b, hbS, hb⟩ := hS.exists_isGreatest hne
  obtain ⟨gb, hgb, -⟩ := hg b hbS
  obtain ⟨g, hgS, hl⟩ := hS.exists_isGLB {x | x ∈ S ∧ (Y x ∩ Set.Iic x).Nonempty}
    (fun x hx => hx.1) ⟨b, hbS, gb, hgb, hb (hYS b hbS hgb)⟩
  obtain ⟨y, hy, hymin⟩ := hg g hgS
  have hyS : y ∈ S := hYS g hgS hy
  have hgy : y ≤ g := hl.2 fun x hx => by
    obtain ⟨z, hz, hxz⟩ := hx.2
    exact le_trans (le_trans (hymin (hY hgS hx.1 (hl.1 hx) hy hz).1) inf_le_right) hxz
  obtain ⟨z, hz, -⟩ := hg y hyS
  have hyg : g ≤ y := hl.1 ⟨hyS, _, (hY hyS hgS hgy hz hy).1, inf_le_right⟩
  have hEq : g = y := le_antisymm hyg hgy
  refine ⟨g, hl, ⟨hgS, ?_⟩, fun x hx => hl.1 ⟨hx.1, x, hx.2, le_rfl⟩⟩
  rw [← hEq] at hy
  exact hy

/-- **Theorem 2.5.1**(a), greatest fixed point, on a subcomplete sublattice (Topkis, p. 39; Zhou
1994). Let `Y` be an increasing correspondence from a nonempty subcomplete sublattice `S` into its
nonempty subcomplete sublattices. Then the supremum of the `x ∈ S` for which `Y x ∩ [x, ∞)` is
nonempty exists and is the greatest fixed point. -/
theorem theorem_2_5_1_a_greatest_on {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hYne : ∀ x ∈ S, (Y x).Nonempty)
    (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) :
    ∃ g, IsLUB {x | x ∈ S ∧ (Y x ∩ Set.Ici x).Nonempty} g ∧ IsGreatest {x | x ∈ S ∧ x ∈ Y x} g :=
  fixedPoint_greatest hS hne hY hYS fun x hx => (hYc x hx).exists_isGreatest (hYne x hx)

/-- **Theorem 2.5.1**(a), least fixed point, on a subcomplete sublattice (Topkis, p. 39; Zhou 1994).
The infimum of the `x ∈ S` for which `Y x ∩ (-∞, x]` is nonempty exists and is the least fixed
point. -/
theorem theorem_2_5_1_a_least_on {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hYne : ∀ x ∈ S, (Y x).Nonempty)
    (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) :
    ∃ g, IsGLB {x | x ∈ S ∧ (Y x ∩ Set.Iic x).Nonempty} g ∧ IsLeast {x | x ∈ S ∧ x ∈ Y x} g :=
  fixedPoint_least hS hne hY hYS fun x hx => (hYc x hx).exists_isLeast (hYne x hx)

/-- **Theorem 2.5.1**(b) on a subcomplete sublattice (Topkis, p. 39; Zhou 1994). The set of fixed
points is nonempty and is a complete lattice in its own order. -/
theorem theorem_2_5_1_b_on {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hY : IncreasingCorrOn Y S)
    (hYS : ∀ x ∈ S, Y x ⊆ S) (hYne : ∀ x ∈ S, (Y x).Nonempty)
    (hYc : ∀ x ∈ S, IsSubcomplete (Y x)) :
    {x | x ∈ S ∧ x ∈ Y x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ S ∧ x ∈ Y x} := by
  refine ⟨?_, fun A hA hAne => ?_, fun A hA hAne => ?_⟩
  · obtain ⟨g, -, hg⟩ := theorem_2_5_1_a_greatest_on hS hne hY hYS hYne hYc
    exact ⟨g, hg.1⟩
  · obtain ⟨s, hsS, hs⟩ := hS.exists_isLUB A (fun x hx => (hA hx).1) hAne
    have hinc : IncreasingCorrOn (fun x => Y x ∩ Set.Ici s) (S ∩ Set.Ici s) :=
      fun x hx y hy hxy => induced_inter (hY hx.1 hy.1 hxy)
        (claim_2_4_Ici_increasing trivial trivial le_rfl)
    have hZne : ∀ x ∈ S ∩ Set.Ici s, (Y x ∩ Set.Ici s).Nonempty := by
      intro x hx
      obtain ⟨g, hg, hgmax⟩ := (hYc x hx.1).exists_isGreatest (hYne x hx.1)
      refine ⟨g, hg, hs.2 fun a ha => ?_⟩
      exact le_trans le_sup_left
        (hgmax (hY (hA ha).1 hx.1 (le_trans (hs.1 ha) hx.2) (hA ha).2 hg).2)
    obtain ⟨l, -, hl⟩ := theorem_2_5_1_a_least_on (claim_2_5_inter_Ici hS s) ⟨s, hsS, le_rfl⟩ hinc
      (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩) hZne
      (fun x hx => claim_2_5_inter_Ici (hYc x hx.1) s)
    refine ⟨l, ⟨fun a ha => le_trans (hs.1 ha) hl.1.1.2, hl.1.1.1, hl.1.2.1⟩, fun y hy => ?_⟩
    have hsy : s ≤ y := hs.2 hy.1
    exact hl.2 ⟨⟨hy.2.1, hsy⟩, hy.2.2, hsy⟩
  · obtain ⟨s, hsS, hs⟩ := hS.exists_isGLB A (fun x hx => (hA hx).1) hAne
    have hinc : IncreasingCorrOn (fun x => Y x ∩ Set.Iic s) (S ∩ Set.Iic s) :=
      fun x hx y hy hxy => induced_inter (hY hx.1 hy.1 hxy)
        (claim_2_4_Iic_increasing trivial trivial le_rfl)
    have hZne : ∀ x ∈ S ∩ Set.Iic s, (Y x ∩ Set.Iic s).Nonempty := by
      intro x hx
      obtain ⟨g, hg, hgmin⟩ := (hYc x hx.1).exists_isLeast (hYne x hx.1)
      refine ⟨g, hg, hs.2 fun a ha => ?_⟩
      exact le_trans (hgmin (hY hx.1 (hA ha).1 (le_trans hx.2 (hs.1 ha)) hg (hA ha).2).1)
        inf_le_right
    obtain ⟨l, -, hl⟩ := theorem_2_5_1_a_greatest_on (claim_2_5_inter_Iic hS s)
      ⟨s, hsS, le_rfl⟩ hinc (fun x hx y hy => ⟨hYS x hx.1 hy.1, hy.2⟩) hZne
      (fun x hx => claim_2_5_inter_Iic (hYc x hx.1) s)
    refine ⟨l, ⟨fun a ha => le_trans hl.1.1.2 (hs.1 ha), hl.1.1.1, hl.1.2.1⟩, fun y hy => ?_⟩
    have hsy : y ≤ s := hs.2 hy.1
    exact hl.2 ⟨⟨hy.2.1, hsy⟩, hy.2.2, hsy⟩

/-- **Theorem 2.5.1**(a) (Topkis, p. 39; Zhou 1994). Let `Y` be an increasing correspondence from a
complete lattice into its nonempty subcomplete sublattices. The set of fixed points is nonempty,
`sup {x | Y x ∩ [x, ∞) ≠ ∅}` is the greatest fixed point and `inf {x | Y x ∩ (-∞, x] ≠ ∅}` is the
least fixed point. -/
theorem theorem_2_5_1_a {α : Type*} [CompleteLattice α] {Y : α → Set α}
    (hY : IncreasingCorrOn Y Set.univ) (hYne : ∀ x, (Y x).Nonempty)
    (hYc : ∀ x, IsSubcomplete (Y x)) :
    {x | x ∈ Y x}.Nonempty ∧
      IsGreatest {x | x ∈ Y x} (sSup {x | (Y x ∩ Set.Ici x).Nonempty}) ∧
      IsLeast {x | x ∈ Y x} (sInf {x | (Y x ∩ Set.Iic x).Nonempty}) := by
  obtain ⟨g, hg, hg'⟩ := theorem_2_5_1_a_greatest_on completeness_univ Set.univ_nonempty hY
    (fun x _ => Set.subset_univ _) (fun x _ => hYne x) (fun x _ => hYc x)
  obtain ⟨l, hl, hl'⟩ := theorem_2_5_1_a_least_on completeness_univ Set.univ_nonempty hY
    (fun x _ => Set.subset_univ _) (fun x _ => hYne x) (fun x _ => hYc x)
  simp only [Set.mem_univ, true_and] at hg hg' hl hl'
  rw [hg.sSup_eq, hl.sInf_eq]
  exact ⟨⟨g, hg'.1⟩, hg', hl'⟩

/-- **Theorem 2.5.1**(b) (Topkis, p. 39; Zhou 1994). The set of fixed points of an increasing
correspondence from a complete lattice into its nonempty subcomplete sublattices is a nonempty
complete lattice. -/
theorem theorem_2_5_1_b {α : Type*} [CompleteLattice α] {Y : α → Set α}
    (hY : IncreasingCorrOn Y Set.univ) (hYne : ∀ x, (Y x).Nonempty)
    (hYc : ∀ x, IsSubcomplete (Y x)) :
    {x | x ∈ Y x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ Y x} := by
  have := theorem_2_5_1_b_on completeness_univ Set.univ_nonempty hY
    (fun x _ => Set.subset_univ _) (fun x _ => hYne x) (fun x _ => hYc x)
  simpa only [Set.mem_univ, true_and] using this

/-! ### Tarski's theorem -/

/-- **Corollary 2.5.1**(a) on a subcomplete sublattice (Topkis, p. 40; Tarski 1955). For an
increasing function `f` from a nonempty subcomplete sublattice `S` into itself, the supremum of
`{x ∈ S | x ≤ f x}` is the greatest fixed point and the infimum of `{x ∈ S | f x ≤ x}` is the least
fixed point. -/
theorem corollary_2_5_1_a_on {α : Type*} [Lattice α] {S : Set α} {f : α → α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hf : MonotoneOn f S) (hfS : Set.MapsTo f S S) :
    (∃ g, IsLUB {x | x ∈ S ∧ x ≤ f x} g ∧ IsGreatest {x | x ∈ S ∧ f x = x} g) ∧
      ∃ l, IsGLB {x | x ∈ S ∧ f x ≤ x} l ∧ IsLeast {x | x ∈ S ∧ f x = x} l := by
  have h1 := theorem_2_5_1_a_greatest_on (Y := fun x => {f x}) hS hne
    (induced_singleton_corr.2 hf) (fun x hx => Set.singleton_subset_iff.2 (hfS hx))
    (fun x _ => Set.singleton_nonempty _) (fun x _ => completeness_singleton _)
  have h2 := theorem_2_5_1_a_least_on (Y := fun x => {f x}) hS hne
    (induced_singleton_corr.2 hf) (fun x hx => Set.singleton_subset_iff.2 (hfS hx))
    (fun x _ => Set.singleton_nonempty _) (fun x _ => completeness_singleton _)
  simp only [Set.singleton_inter_nonempty, Set.mem_Ici, Set.mem_Iic,
    claim_2_5_fixed_point_singleton] at h1 h2
  exact ⟨h1, h2⟩

/-- **Corollary 2.5.1**(b) on a subcomplete sublattice (Topkis, p. 40; Tarski 1955). The set of
fixed points is a nonempty complete lattice in its own order. -/
theorem corollary_2_5_1_b_on {α : Type*} [Lattice α] {S : Set α} {f : α → α}
    (hS : IsSubcomplete S) (hne : S.Nonempty) (hf : MonotoneOn f S) (hfS : Set.MapsTo f S S) :
    {x | x ∈ S ∧ f x = x}.Nonempty ∧ IsCompleteLatticeOn {x | x ∈ S ∧ f x = x} := by
  have h := theorem_2_5_1_b_on (Y := fun x => {f x}) hS hne
    (induced_singleton_corr.2 hf) (fun x hx => Set.singleton_subset_iff.2 (hfS hx))
    (fun x _ => Set.singleton_nonempty _) (fun x _ => completeness_singleton _)
  simpa only [claim_2_5_fixed_point_singleton] using h

/-- **Corollary 2.5.1**(a) (Topkis, p. 40; Tarski 1955). For an increasing function `f` from a
complete lattice into itself the set of fixed points is nonempty, `sup {x | x ≤ f x}` is the
greatest fixed point and `inf {x | f x ≤ x}` is the least fixed point. -/
theorem corollary_2_5_1_a {α : Type*} [CompleteLattice α] {f : α → α} (hf : Monotone f) :
    {x | f x = x}.Nonempty ∧ IsGreatest {x | f x = x} (sSup {x | x ≤ f x}) ∧
      IsLeast {x | f x = x} (sInf {x | f x ≤ x}) := by
  obtain ⟨⟨g, hg, hg'⟩, l, hl, hl'⟩ := corollary_2_5_1_a_on completeness_univ Set.univ_nonempty
    (hf.monotoneOn _) (Set.mapsTo_univ f _)
  simp only [Set.mem_univ, true_and] at hg hg' hl hl'
  rw [hg.sSup_eq, hl.sInf_eq]
  exact ⟨⟨g, hg'.1⟩, hg', hl'⟩

/-- **Corollary 2.5.1**(b) (Topkis, p. 40; Tarski 1955). The set of fixed points of an increasing
function from a complete lattice into itself is a nonempty complete lattice. -/
theorem corollary_2_5_1_b {α : Type*} [CompleteLattice α] {f : α → α} (hf : Monotone f) :
    {x | f x = x}.Nonempty ∧ IsCompleteLatticeOn {x | f x = x} := by
  have h := corollary_2_5_1_b_on completeness_univ Set.univ_nonempty
    (hf.monotoneOn _) (Set.mapsTo_univ f _)
  simpa only [Set.mem_univ, true_and] using h

/-! ### The fixed points need not form a sublattice -/

/-- The function of **Example 2.5.1** (Topkis, p. 40): it fixes `(1, 2)` and `(2, 1)`, and sends the
other points to `(0, 0)` or `(3, 3)` as `x 0 + x 1` is below `3` or not. -/
noncomputable def example251Fun (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  open Classical in
  if x = ![1, 2] then ![1, 2] else if x = ![2, 1] then ![2, 1]
    else if x 0 + x 1 < 3 then ![0, 0] else ![3, 3]

/-- **Example 2.5.1** (Topkis, pp. 40-41). The interval `X = [(0, 0), (3, 3)]` of the plane is a
nonempty subcomplete sublattice, `example251Fun` is an increasing function from `X` into `X`, and
its set of fixed points `{(0, 0), (1, 2), (2, 1), (3, 3)}` is not a sublattice. -/
theorem example_2_5_1 :
    IsSubcomplete (Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3]) ∧
      (Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3]).Nonempty ∧
      MonotoneOn example251Fun (Set.Icc ![0, 0] ![3, 3]) ∧
      Set.MapsTo example251Fun (Set.Icc ![0, 0] ![3, 3]) (Set.Icc ![0, 0] ![3, 3]) ∧
      {x | x ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3] ∧ example251Fun x = x} =
        {![0, 0], ![1, 2], ![2, 1], ![3, 3]} ∧
      ¬ IsSublattice ({![0, 0], ![1, 2], ![2, 1], ![3, 3]} : Set (Fin 2 → ℝ)) := by
  have hle : ∀ a b c d : ℝ, a ≤ c → b ≤ d → (![a, b] : Fin 2 → ℝ) ≤ ![c, d] := by
    intro a b c d h1 h2 i
    fin_cases i
    · exact h1
    · exact h2
  have hinj : ∀ a b c d : ℝ, (![a, b] : Fin 2 → ℝ) = ![c, d] ↔ a = c ∧ b = d := by
    intro a b c d
    exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => by rw [h.1, h.2]⟩
  have hmem : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 3 → b ≤ 3 →
      (![a, b] : Fin 2 → ℝ) ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![3, 3] :=
    fun a b h1 h2 h3 h4 => ⟨hle _ _ _ _ h1 h2, hle _ _ _ _ h3 h4⟩
  have hv : ∀ (x : Fin 2 → ℝ) (a b : ℝ), x = ![a, b] ↔ x 0 = a ∧ x 1 = b := by
    intro x a b
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ?_⟩
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  refine ⟨?_, ⟨![0, 0], hmem _ _ ?_ ?_ ?_ ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine (theorem_2_3_1 ?_).2 isCompact_Icc
    exact ⟨fun x hx y hy => ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩,
      fun x hx y hy => ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩
  any_goals norm_num
  · intro x _ y _ hxy
    have h0 : x 0 ≤ y 0 := hxy 0
    have h1 : x 1 ≤ y 1 := hxy 1
    unfold example251Fun
    simp only [hv]
    clear hinj hmem hxy
    split_ifs <;>
      first
      | exact le_rfl
      | (exfalso; clear hle hv; grind)
      | exact hle _ _ _ _ (by norm_num) (by norm_num)
  · intro x _
    unfold example251Fun
    split_ifs <;> exact hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hx⟩
      unfold example251Fun at hx
      split_ifs at hx <;> simp [← hx]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun, hinj]⟩
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun]⟩
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun, hinj]⟩
      · exact ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num), by
          simp [example251Fun, hinj]⟩
  · intro h
    have h1 := h.supClosed (show (![1, 2] : Fin 2 → ℝ) ∈ _ by simp)
      (show (![2, 1] : Fin 2 → ℝ) ∈ _ by simp)
    have h2 : (![1, 2] ⊔ ![2, 1] : Fin 2 → ℝ) = ![2, 2] := by
      ext i
      fin_cases i <;> simp
    rw [h2] at h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj] at h1
    norm_num at h1

/-! ### Fixed points and a parameter -/

/-- For a fixed parameter `t ∈ D`, the correspondence of Theorem 2.5.2 is increasing in `x`. -/
theorem fixedPoint_corr_left {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D)) {t : τ}
    (ht : t ∈ D) : IncreasingCorrOn (fun x => Y x t) S :=
  fun x hx y hy hxy => hY (s := (x, t)) ⟨hx, ht⟩ (t := (y, t)) ⟨hy, ht⟩ ⟨hxy, le_rfl⟩

/-- **Theorem 2.5.2**(a) on a subcomplete sublattice (Topkis, p. 41). If `Y x t` is increasing in
`(x, t)` on `S × D` with nonempty subcomplete values contained in `S`, then for each `t ∈ D` there
are a greatest and a least fixed point. -/
theorem theorem_2_5_2_a_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t)) :
    ∀ t ∈ D, (∃ g, IsGreatest {x | x ∈ S ∧ x ∈ Y x t} g) ∧
      ∃ l, IsLeast {x | x ∈ S ∧ x ∈ Y x t} l := by
  intro t ht
  obtain ⟨g, -, hg⟩ := theorem_2_5_1_a_greatest_on hS hne (fixedPoint_corr_left hY ht)
    (fun x hx => hYS x hx t ht) (fun x hx => hYne x hx t ht) (fun x hx => hYc x hx t ht)
  obtain ⟨l, -, hl⟩ := theorem_2_5_1_a_least_on hS hne (fixedPoint_corr_left hY ht)
    (fun x hx => hYS x hx t ht) (fun x hx => hYne x hx t ht) (fun x hx => hYc x hx t ht)
  exact ⟨⟨g, hg⟩, l, hl⟩

/-- **Theorem 2.5.2**(b), greatest fixed point, on a subcomplete sublattice (Topkis, p. 41): the
greatest fixed point is increasing in the parameter. -/
theorem theorem_2_5_2_b_greatest_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t)) {g : τ → α}
    (hg : ∀ t ∈ D, IsGreatest {x | x ∈ S ∧ x ∈ Y x t} (g t)) : MonotoneOn g D := by
  intro s hs t ht hst
  obtain ⟨⟨hgS, hgY⟩, -⟩ := hg s hs
  obtain ⟨m, hm, hm'⟩ := theorem_2_5_1_a_greatest_on hS hne (fixedPoint_corr_left hY ht)
    (fun x hx => hYS x hx t ht) (fun x hx => hYne x hx t ht) (fun x hx => hYc x hx t ht)
  obtain ⟨z, hz⟩ := hYne _ hgS t ht
  rw [(hg t ht).unique hm']
  exact hm.1 ⟨hgS, _, (hY (s := (g s, s)) ⟨hgS, hs⟩ (t := (g s, t)) ⟨hgS, ht⟩ ⟨le_rfl, hst⟩
    hgY hz).2, le_sup_left⟩

/-- **Theorem 2.5.2**(b), least fixed point, on a subcomplete sublattice (Topkis, p. 41): the least
fixed point is increasing in the parameter. -/
theorem theorem_2_5_2_b_least_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t)) {l : τ → α}
    (hl : ∀ t ∈ D, IsLeast {x | x ∈ S ∧ x ∈ Y x t} (l t)) : MonotoneOn l D := by
  intro s hs t ht hst
  obtain ⟨⟨hgS, hgY⟩, -⟩ := hl t ht
  obtain ⟨m, hm, hm'⟩ := theorem_2_5_1_a_least_on hS hne (fixedPoint_corr_left hY hs)
    (fun x hx => hYS x hx s hs) (fun x hx => hYne x hx s hs) (fun x hx => hYc x hx s hs)
  obtain ⟨z, hz⟩ := hYne _ hgS s hs
  rw [(hl s hs).unique hm']
  exact hm.1 ⟨hgS, _, (hY (s := (l t, s)) ⟨hgS, hs⟩ (t := (l t, t)) ⟨hgS, ht⟩ ⟨le_rfl, hst⟩
    hz hgY).1, inf_le_right⟩

/-- The step of **Theorem 2.5.2**(c) (Topkis, p. 41): under its strictness hypothesis, fixed points
`x ≤ y` for parameters `s < t` satisfy `x < y`. -/
theorem fixedPoint_strict {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t))
    (hstrict : ∀ x ∈ S, ∀ s ∈ D, ∀ t ∈ D, s < t → ∀ a b, IsLUB (Y x s) a → IsGLB (Y x t) b →
      a < b) {s t : τ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) (hxs : x ∈ Y x s) (hyt : y ∈ Y y t) (hxy : x ≤ y) : x < y := by
  obtain ⟨a, -, ha⟩ := (hYc x hx s hs).exists_isLUB _ subset_rfl (hYne x hx s hs)
  obtain ⟨b, -, hb⟩ := (hYc x hx t ht).exists_isGLB _ subset_rfl (hYne x hx t ht)
  obtain ⟨c, -, hc⟩ := (hYc y hy t ht).exists_isGLB _ subset_rfl (hYne y hy t ht)
  calc x ≤ a := ha.1 hxs
    _ < b := hstrict x hx s hs t ht hst a b ha hb
    _ ≤ c := lemma_2_4_2_inf (hYne x hx t ht) (fixedPoint_corr_left hY ht hx hy hxy) hb hc
    _ ≤ y := hc.1 hyt

/-- **Theorem 2.5.2**(c) on a subcomplete sublattice (Topkis, p. 41). If in addition
`sup (Y x s) < inf (Y x t)` for all `x ∈ S` and `s < t` in `D`, then the greatest fixed point and
the least fixed point are strictly increasing in the parameter. -/
theorem theorem_2_5_2_c_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {Y : α → τ → Set α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) (S ×ˢ D))
    (hYS : ∀ x ∈ S, ∀ t ∈ D, Y x t ⊆ S) (hYne : ∀ x ∈ S, ∀ t ∈ D, (Y x t).Nonempty)
    (hYc : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete (Y x t))
    (hstrict : ∀ x ∈ S, ∀ s ∈ D, ∀ t ∈ D, s < t → ∀ a b, IsLUB (Y x s) a → IsGLB (Y x t) b →
      a < b) {g l : τ → α} (hg : ∀ t ∈ D, IsGreatest {x | x ∈ S ∧ x ∈ Y x t} (g t))
    (hl : ∀ t ∈ D, IsLeast {x | x ∈ S ∧ x ∈ Y x t} (l t)) :
    StrictMonoOn g D ∧ StrictMonoOn l D := by
  constructor
  · intro s hs t ht hst
    exact fixedPoint_strict hY hYne hYc hstrict hs ht hst (hg s hs).1.1 (hg t ht).1.1
      (hg s hs).1.2 (hg t ht).1.2
      (theorem_2_5_2_b_greatest_on hS hne hY hYS hYne hYc hg hs ht hst.le)
  · intro s hs t ht hst
    exact fixedPoint_strict hY hYne hYc hstrict hs ht hst (hl s hs).1.1 (hl t ht).1.1
      (hl s hs).1.2 (hl t ht).1.2
      (theorem_2_5_2_b_least_on hS hne hY hYS hYne hYc hl hs ht hst.le)

/-- **Theorem 2.5.2** (Topkis, p. 41). Let `Y x t` be an increasing correspondence from `X × T` into
the nonempty subcomplete sublattices of a complete lattice `X`.
(a) For each `t` there are a greatest fixed point `g t` and a least fixed point `l t`, given by the
formulas of Theorem 2.5.1. (b) Both are increasing in `t`. (c) If also
`sup (Y x s) < inf (Y x t)` for all `x` and `s < t`, both are strictly increasing in `t`. -/
theorem theorem_2_5_2 {α τ : Type*} [CompleteLattice α] [Preorder τ] {Y : α → τ → Set α}
    (hY : IncreasingCorrOn (fun p : α × τ => Y p.1 p.2) Set.univ)
    (hYne : ∀ x t, (Y x t).Nonempty) (hYc : ∀ x t, IsSubcomplete (Y x t)) :
    ∃ g l : τ → α, (∀ t, g t = sSup {x | (Y x t ∩ Set.Ici x).Nonempty}) ∧
      (∀ t, l t = sInf {x | (Y x t ∩ Set.Iic x).Nonempty}) ∧
      (∀ t, IsGreatest {x | x ∈ Y x t} (g t) ∧ IsLeast {x | x ∈ Y x t} (l t)) ∧
      (Monotone g ∧ Monotone l) ∧
      ((∀ x s t, s < t → sSup (Y x s) < sInf (Y x t)) → StrictMono g ∧ StrictMono l) := by
  rw [← Set.univ_prod_univ] at hY
  have h1 : ∀ t, IsGreatest {x | x ∈ Y x t} (sSup {x | (Y x t ∩ Set.Ici x).Nonempty}) ∧
      IsLeast {x | x ∈ Y x t} (sInf {x | (Y x t ∩ Set.Iic x).Nonempty}) := fun t =>
    (theorem_2_5_1_a (fixedPoint_corr_left hY (Set.mem_univ t)) (fun x => hYne x t)
      fun x => hYc x t).2
  refine ⟨_, _, fun t => rfl, fun t => rfl, h1, ⟨?_, ?_⟩, fun hstrict => ?_⟩
  · exact monotoneOn_univ.1 (theorem_2_5_2_b_greatest_on completeness_univ Set.univ_nonempty hY
      (fun _ _ _ _ => Set.subset_univ _) (fun x _ t _ => hYne x t) (fun x _ t _ => hYc x t)
      fun t _ => by simpa using (h1 t).1)
  · exact monotoneOn_univ.1 (theorem_2_5_2_b_least_on completeness_univ Set.univ_nonempty hY
      (fun _ _ _ _ => Set.subset_univ _) (fun x _ t _ => hYne x t) (fun x _ t _ => hYc x t)
      fun t _ => by simpa using (h1 t).2)
  · have := theorem_2_5_2_c_on completeness_univ Set.univ_nonempty hY
      (fun _ _ _ _ => Set.subset_univ _) (fun x _ t _ => hYne x t) (fun x _ t _ => hYc x t)
      (fun x _ s _ t _ hst a b ha hb => by
        rw [← ha.sSup_eq, ← hb.sInf_eq]; exact hstrict x s t hst)
      (fun t _ => by simpa using (h1 t).1) (fun t _ => by simpa using (h1 t).2)
    exact ⟨strictMonoOn_univ.1 this.1, strictMonoOn_univ.1 this.2⟩

/-- **Corollary 2.5.2** on a subcomplete sublattice (Topkis, p. 41; Milgrom and Roberts 1994). Let
`f x t` be increasing in `(x, t)` on `S × D` with values in `S`.
(a) For each `t ∈ D` there are a greatest and a least fixed point. (b) They are increasing in `t` on
`D`. (c) If also `f x t` is strictly increasing in `t` for each `x`, they are strictly
increasing. -/
theorem corollary_2_5_2_on {α τ : Type*} [Lattice α] [Preorder τ] {S : Set α} {D : Set τ}
    {f : α → τ → α} (hS : IsSubcomplete S) (hne : S.Nonempty)
    (hf : MonotoneOn (fun p : α × τ => f p.1 p.2) (S ×ˢ D))
    (hfS : ∀ x ∈ S, ∀ t ∈ D, f x t ∈ S) :
    (∀ t ∈ D, (∃ g, IsGreatest {x | x ∈ S ∧ f x t = x} g) ∧
      ∃ l, IsLeast {x | x ∈ S ∧ f x t = x} l) ∧
    ∀ g l : τ → α, (∀ t ∈ D, IsGreatest {x | x ∈ S ∧ f x t = x} (g t)) →
      (∀ t ∈ D, IsLeast {x | x ∈ S ∧ f x t = x} (l t)) →
      (MonotoneOn g D ∧ MonotoneOn l D) ∧
        ((∀ x ∈ S, StrictMonoOn (f x) D) → StrictMonoOn g D ∧ StrictMonoOn l D) := by
  have hY : IncreasingCorrOn (fun p : α × τ => ({f p.1 p.2} : Set α)) (S ×ˢ D) :=
    induced_singleton_corr.2 hf
  have hfix : ∀ t, {x | x ∈ S ∧ f x t = x} = {x | x ∈ S ∧ x ∈ ({f x t} : Set α)} := fun t => by
    ext x; exact and_congr_right fun _ => eq_comm
  simp only [hfix]
  have h1 : ∀ x ∈ S, ∀ t ∈ D, ({f x t} : Set α) ⊆ S := fun x hx t ht =>
    Set.singleton_subset_iff.2 (hfS x hx t ht)
  have h2 : ∀ x ∈ S, ∀ t ∈ D, ({f x t} : Set α).Nonempty := fun _ _ _ _ =>
    Set.singleton_nonempty _
  have h3 : ∀ x ∈ S, ∀ t ∈ D, IsSubcomplete ({f x t} : Set α) := fun _ _ _ _ =>
    completeness_singleton _
  refine ⟨theorem_2_5_2_a_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3, fun g l hg hl =>
    ⟨⟨theorem_2_5_2_b_greatest_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3 hg,
      theorem_2_5_2_b_least_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3 hl⟩, fun hs => ?_⟩⟩
  refine theorem_2_5_2_c_on (Y := fun x t => {f x t}) hS hne hY h1 h2 h3 ?_ hg hl
  intro x hx s hs' t ht hst a b ha hb
  rw [ha.unique isLUB_singleton, hb.unique isGLB_singleton]
  exact hs x hx hs' ht hst

/-- **Corollary 2.5.2** (Topkis, pp. 41-42; Milgrom and Roberts 1994). Let `f x t` be an increasing
function from `X × T` into the complete lattice `X`. (a) For each `t` there are a greatest fixed
point `g t` and a least fixed point `l t`. (b) Both are increasing in `t`. (c) If also `f x t` is
strictly increasing in `t` for each `x`, both are strictly increasing in `t`. -/
theorem corollary_2_5_2 {α τ : Type*} [CompleteLattice α] [Preorder τ] {f : α → τ → α}
    (hf : Monotone fun p : α × τ => f p.1 p.2) :
    ∃ g l : τ → α, (∀ t, g t = sSup {x | x ≤ f x t}) ∧ (∀ t, l t = sInf {x | f x t ≤ x}) ∧
      (∀ t, IsGreatest {x | f x t = x} (g t) ∧ IsLeast {x | f x t = x} (l t)) ∧
      (Monotone g ∧ Monotone l) ∧
      ((∀ x, StrictMono (f x)) → StrictMono g ∧ StrictMono l) := by
  have h1 : ∀ t, IsGreatest {x | f x t = x} (sSup {x | x ≤ f x t}) ∧
      IsLeast {x | f x t = x} (sInf {x | f x t ≤ x}) := fun t =>
    (corollary_2_5_1_a (f := fun x => f x t)
      fun x y hxy => hf (show ((x, t) : α × τ) ≤ (y, t) from ⟨hxy, le_rfl⟩)).2
  obtain ⟨⟨hg, hl⟩, hs⟩ := (corollary_2_5_2_on (S := Set.univ) (D := Set.univ) completeness_univ
    Set.univ_nonempty (hf.monotoneOn _) (fun _ _ _ _ => trivial)).2 _ _
    (fun t _ => by simpa using (h1 t).1) (fun t _ => by simpa using (h1 t).2)
  exact ⟨_, _, fun t => rfl, fun t => rfl, h1, ⟨monotoneOn_univ.1 hg, monotoneOn_univ.1 hl⟩,
    fun h => ⟨strictMonoOn_univ.1 (hs fun x _ => (h x).strictMonoOn _).1,
      strictMonoOn_univ.1 (hs fun x _ => (h x).strictMonoOn _).2⟩⟩

end Topkis.Lattices

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Davis's converse of Tarski's fixed-point theorem

Topkis, *Supermodularity and Complementarity*, p. 39, quotes Davis (1955): if every increasing
function from a lattice into itself has a fixed point, then the lattice is complete. The book gives
no proof. This module proves it (`claim_2_5_davis`), and with Corollary 2.5.1 the equivalence
`claim_2_5_davis_iff`.

Outline. If some set `A` has no supremum, Zorn's lemma gives a chain `C` of lower bounds of the
upper bounds of `A`, and then a chain `D` of upper bounds of `C`, such that no element lies between
`C` and `D`. After `C` is replaced by a well-ordered cofinal part and `D` by a dually well-ordered
coinitial part, the function that moves an element below all of `D` to the first element of `C` not
below it, and every other element to the first element of `D` not above it, is increasing and has no
fixed point.
-/

namespace Topkis.Lattices

/-- A chain has a well-ordered cofinal part: a subset `W` such that every property that holds
somewhere on `W` holds at a least place of `W`, and each element of the chain is below some element
of `W`. -/
theorem davis_wellOrdered_cofinal {α : Type*} [PartialOrder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) :
    ∃ W ⊆ C, (∀ c ∈ C, ∃ w ∈ W, c ≤ w) ∧
      ∀ P : α → Prop, (∃ w ∈ W, P w) → ∃ w ∈ W, P w ∧ ∀ v ∈ W, P v → w ≤ v := by
  have hwf : WellFounded (WellOrderingRel : α → α → Prop) :=
    WellOrderingRel.isWellOrder.wf
  refine ⟨{a | a ∈ C ∧ ∀ b ∈ C, WellOrderingRel b a → b ≤ a}, fun a ha => ha.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨w, ⟨hwC, hcw⟩, hmin⟩ := hwf.has_min {b | b ∈ C ∧ c ≤ b} ⟨c, hc, le_rfl⟩
    refine ⟨w, ⟨hwC, fun b hb hbw => ?_⟩, hcw⟩
    rcases hC.total hb hc with h | h
    · exact h.trans hcw
    · exact absurd hbw (hmin b ⟨hb, h⟩)
  · rintro P ⟨w₀, hw₀, hP₀⟩
    obtain ⟨w, ⟨hw, hPw⟩, hmin⟩ := hwf.has_min
      {a | (a ∈ C ∧ ∀ b ∈ C, WellOrderingRel b a → b ≤ a) ∧ P a} ⟨w₀, hw₀, hP₀⟩
    refine ⟨w, hw, hPw, fun v hv hPv => ?_⟩
    rcases trichotomous_of (WellOrderingRel : α → α → Prop) w v with h | h | h
    · exact hv.2 w hw.1 h
    · exact h.le
    · exact absurd h (hmin v ⟨hv, hPv⟩)

/-- If every increasing function from a lattice into itself has a fixed point, then every set, also
the empty one, has a supremum. -/
theorem davis_exists_isLUB {α : Type*} [Lattice α]
    (h : ∀ f : α → α, Monotone f → ∃ x, f x = x) (A : Set α) : ∃ s, IsLUB A s := by
  by_contra hA
  -- a chain without an upper bound among the lower bounds of the upper bounds of `A`
  have step1 : ∃ C ⊆ lowerBounds (upperBounds A), IsChain (· ≤ ·) C ∧
      ¬ ∃ u ∈ lowerBounds (upperBounds A), ∀ z ∈ C, z ≤ u := by
    by_contra hcon
    obtain ⟨m, hm⟩ := zorn_le₀ (lowerBounds (upperBounds A)) fun C hC hch => by
      by_contra hu
      exact hcon ⟨C, hC, hch, hu⟩
    refine hA ⟨m, fun a ha => ?_, fun u hu => hm.prop hu⟩
    have hma : m ⊔ a ∈ lowerBounds (upperBounds A) := fun u hu => sup_le (hm.prop hu) (hu ha)
    exact le_trans le_sup_right (hm.le_of_ge hma le_sup_left)
  obtain ⟨C, hCP, hC, hCu⟩ := step1
  -- a chain of upper bounds of `C` without a lower bound among the upper bounds of `C`
  obtain ⟨U, hU⟩ : ∃ U : Set α, U = upperBounds C := ⟨_, rfl⟩
  have hUmem : ∀ u, u ∈ U ↔ ∀ c ∈ C, c ≤ u := fun u => by rw [hU]; exact Iff.rfl
  have step2 : ∃ D ⊆ U, IsChain (· ≤ ·) D ∧ ¬ ∃ l ∈ U, ∀ z ∈ D, l ≤ z := by
    by_contra hcon
    obtain ⟨m, hm⟩ := zorn_le₀ (α := αᵒᵈ) U fun D hD hch => by
      by_contra hu
      exact hcon ⟨D, hD, hch.symm, hu⟩
    have hmU : OrderDual.ofDual m ∈ U := hm.prop
    have hleast : ∀ u ∈ U, OrderDual.ofDual m ≤ u := fun u hu => by
      have hmu : OrderDual.ofDual m ⊓ u ∈ U :=
        (hUmem _).2 fun c hc => le_inf ((hUmem _).1 hmU c hc) ((hUmem _).1 hu c hc)
      exact le_trans (hm.le_of_ge (y := OrderDual.toDual (OrderDual.ofDual m ⊓ u)) hmu
        (show OrderDual.ofDual m ⊓ u ≤ OrderDual.ofDual m from inf_le_left)) inf_le_right
    exact hCu ⟨OrderDual.ofDual m, fun v hv => hleast v ((hUmem _).2 fun c hc => hCP hc hv),
      (hUmem _).1 hmU⟩
  obtain ⟨D, hDC, hD, hDl⟩ := step2
  obtain ⟨W, hWC, hWcof, hWmin⟩ := davis_wellOrdered_cofinal hC
  obtain ⟨V, hVD, hVcof, hVmin⟩ : ∃ V : Set α, V ⊆ D ∧ (∀ d ∈ D, ∃ v ∈ V, v ≤ d) ∧
      ∀ P : α → Prop, (∃ v ∈ V, P v) → ∃ v ∈ V, P v ∧ ∀ u ∈ V, P u → u ≤ v :=
    davis_wellOrdered_cofinal (α := αᵒᵈ) (C := D) hD.symm
  have hgap : ∀ x : α, (∀ v ∈ V, x ≤ v) → ∃ w ∈ W, ¬ w ≤ x := by
    intro x hx
    by_contra hcon
    refine hDl ⟨x, (hUmem x).2 fun c hc => ?_, fun d hd => ?_⟩
    · obtain ⟨w, hw, hcw⟩ := hWcof c hc
      by_contra hcx
      exact hcon ⟨w, hw, fun hwx => hcx (hcw.trans hwx)⟩
    · obtain ⟨v, hv, hdv⟩ := hVcof d hd
      exact le_trans (hx v hv) hdv
  have key : ∀ x : α, ∃ y : α,
      ((∀ v ∈ V, x ≤ v) ∧ y ∈ W ∧ ¬ y ≤ x ∧ ∀ w ∈ W, ¬ w ≤ x → y ≤ w) ∨
        ((¬ ∀ v ∈ V, x ≤ v) ∧ y ∈ V ∧ ¬ x ≤ y ∧ ∀ v ∈ V, ¬ x ≤ v → v ≤ y) := by
    intro x
    by_cases hx : ∀ v ∈ V, x ≤ v
    · obtain ⟨w, hw, hwx, hmin⟩ := hWmin (fun w => ¬ w ≤ x) (hgap x hx)
      exact ⟨w, Or.inl ⟨hx, hw, hwx, hmin⟩⟩
    · have hex : ∃ v ∈ V, ¬ x ≤ v := by
        by_contra hcon
        exact hx fun v hv => by_contra fun hxv => hcon ⟨v, hv, hxv⟩
      obtain ⟨v, hv, hvx, hmin⟩ := hVmin (fun v => ¬ x ≤ v) hex
      exact ⟨v, Or.inr ⟨hx, hv, hvx, hmin⟩⟩
  choose f hf using key
  obtain ⟨x, hx⟩ := h f fun x y hxy => by
    rcases hf x with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rcases hf y with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
    · exact h4 _ k2 fun hle => k3 (hle.trans hxy)
    · exact (hUmem _).1 (hDC (hVD k2)) _ (hWC h2)
    · exact absurd (fun v hv => hxy.trans (k1 v hv)) h1
    · exact k4 _ h2 fun hle => h3 (hxy.trans hle)
  rcases hf x with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
  · exact h3 hx.le
  · exact h3 hx.ge

/-- **Davis (1955)**, quoted on p. 39 of Topkis (1998): if every increasing function from a lattice
into itself has a fixed point, then the lattice is complete. (The hypothesis also makes the lattice
nonempty.) -/
theorem claim_2_5_davis {α : Type*} [Lattice α]
    (h : ∀ f : α → α, Monotone f → ∃ x, f x = x) : IsSubcomplete (Set.univ : Set α) := by
  refine ⟨isSublattice_univ, fun A _ _ => ?_, fun A _ _ => ?_⟩
  · obtain ⟨s, hs⟩ := davis_exists_isLUB h A
    exact ⟨s, trivial, hs⟩
  · obtain ⟨s, hs⟩ := davis_exists_isLUB h (lowerBounds A)
    exact ⟨s, trivial, isLUB_lowerBounds.1 hs⟩

/-- **Tarski and Davis** (Topkis, p. 39): a nonempty lattice is complete if and only if every
increasing function from the lattice into itself has a fixed point. -/
theorem claim_2_5_davis_iff {α : Type*} [Lattice α] [Nonempty α] :
    IsSubcomplete (Set.univ : Set α) ↔ ∀ f : α → α, Monotone f → ∃ x, f x = x := by
  refine ⟨fun h f hf => ?_, claim_2_5_davis⟩
  obtain ⟨x, -, hx⟩ := (corollary_2_5_1_b_on h Set.univ_nonempty (hf.monotoneOn _)
    (Set.mapsTo_univ f _)).1
  exact ⟨x, hx⟩

end Topkis.Lattices

set_option linter.style.longLine false
#print axioms Topkis.Lattices.InducedLE
#print axioms Topkis.Lattices.WeakInducedLE
#print axioms Topkis.Lattices.IncreasingCorrOn
#print axioms Topkis.Lattices.DecreasingCorrOn
#print axioms Topkis.Lattices.sectionAt
#print axioms Topkis.Lattices.IsSubcomplete
#print axioms Topkis.Lattices.IsSubcomplete.mk
#print axioms Topkis.Lattices.IsSubcomplete.isSublattice
#print axioms Topkis.Lattices.IsSubcomplete.exists_isLUB
#print axioms Topkis.Lattices.IsSubcomplete.exists_isGLB
#print axioms Topkis.Lattices.inducedLE_self_iff
#print axioms Topkis.Lattices.IncreasingCorrOn.isSublattice
#print axioms Topkis.Lattices.mem_sectionAt
#print axioms Topkis.Lattices.claim_2_2_lt_iff
#print axioms Topkis.Lattices.claim_2_2_dual
#print axioms Topkis.Lattices.claim_2_2_covers_iff
#print axioms Topkis.Lattices.claim_2_2_chain_iff
#print axioms Topkis.Lattices.example_2_2_1_a
#print axioms Topkis.Lattices.example_2_2_1_c
#print axioms Topkis.Lattices.example_2_2_1_b
#print axioms Topkis.Lattices.indicatorVector
#print axioms Topkis.Lattices.example_2_2_1_d
#print axioms Topkis.Lattices.LexLE
#print axioms Topkis.Lattices.lexLE_iff_toLex_le
#print axioms Topkis.Lattices.example_2_2_1_e
#print axioms Topkis.Lattices.claim_2_2_maximal_iff
#print axioms Topkis.Lattices.claim_2_2_greatest_maximal
#print axioms Topkis.Lattices.claim_2_2_greatest_unique
#print axioms Topkis.Lattices.claim_2_2_any_number_of_maximal
#print axioms Topkis.Lattices.claim_2_2_maximal_unordered
#print axioms Topkis.Lattices.claim_2_2_finite_maximal
#print axioms Topkis.Lattices.example_2_2_2
#print axioms Topkis.Lattices.claim_2_2_increasing
#print axioms Topkis.Lattices.claim_2_2_nondecreasing_not_increasing
#print axioms Topkis.Lattices.claim_2_2_increasing_set_iff
#print axioms Topkis.Lattices.claim_2_2_increasing_set_indicator
#print axioms Topkis.Lattices.example_2_2_3_a
#print axioms Topkis.Lattices.example_2_2_3_b
#print axioms Topkis.Lattices.example_2_2_3_d
#print axioms Topkis.Lattices.example_2_2_3_d_apply
#print axioms Topkis.Lattices.example_2_2_3_c
#print axioms Topkis.Lattices.example_2_2_3_e
#print axioms Topkis.Lattices.claim_2_2_isSublattice_iff
#print axioms Topkis.Lattices.claim_2_2_sublattice_is_lattice
#print axioms Topkis.Lattices.claim_2_2_sublattice_trans
#print axioms Topkis.Lattices.fourPoints
#print axioms Topkis.Lattices.fourPoints_mem
#print axioms Topkis.Lattices.example_2_2_4
#print axioms Topkis.Lattices.example_2_2_5_b
#print axioms Topkis.Lattices.example_2_2_5_a
#print axioms Topkis.Lattices.example_2_2_5_c
#print axioms Topkis.Lattices.example_2_2_5_d
#print axioms Topkis.Lattices.example_2_2_5_e
#print axioms Topkis.Lattices.claim_2_2_closure
#print axioms Topkis.Lattices.continuousSup_continuousInf_pi
#print axioms Topkis.Lattices.claim_2_2_closure_real
#print axioms Topkis.Lattices.budgetSet
#print axioms Topkis.Lattices.cumulativeBudgetSet
#print axioms Topkis.Lattices.partialSums
#print axioms Topkis.Lattices.example_2_2_6_unit_vectors
#print axioms Topkis.Lattices.example_2_2_6_not_sublattice
#print axioms Topkis.Lattices.example_2_2_6_sublattice
#print axioms Topkis.Lattices.partialSums_eq_add
#print axioms Topkis.Lattices.partialSums_pred
#print axioms Topkis.Lattices.example_2_2_6_bijection
#print axioms Topkis.Lattices.claim_2_2_maximal_is_greatest
#print axioms Topkis.Lattices.lemma_2_2_1
#print axioms Topkis.Lattices.lemma_2_2_1_greatest
#print axioms Topkis.Lattices.claim_2_2_compact_maximal_of_strictMono
#print axioms Topkis.Lattices.claim_2_2_compact_maximal
#print axioms Topkis.Lattices.claim_2_2_no_greatest
#print axioms Topkis.Lattices.lemma_2_2_2
#print axioms Topkis.Lattices.claim_2_2_projection_eq
#print axioms Topkis.Lattices.lemma_2_2_3_a
#print axioms Topkis.Lattices.lemma_2_2_3_b
#print axioms Topkis.Lattices.lemma_2_2_3_b_fst
#print axioms Topkis.Lattices.lemma_2_2_3_a_fst
#print axioms Topkis.Lattices.isSublattice_image_eval
#print axioms Topkis.Lattices.isSublattice_image_pair
#print axioms Topkis.Lattices.claim_2_2_convex_analogues
#print axioms Topkis.Lattices.bivariateSet
#print axioms Topkis.Lattices.IsBivariateSet
#print axioms Topkis.Lattices.isSublattice_bivariateSet
#print axioms Topkis.Lattices.exists_apply_eq_pair
#print axioms Topkis.Lattices.claim_2_2_bivariate_sublattice_iff
#print axioms Topkis.Lattices.mem_of_forall_pair
#print axioms Topkis.Lattices.mem_iff_forall_pair
#print axioms Topkis.Lattices.lemma_2_2_4_projections
#print axioms Topkis.Lattices.card_unordered_pairs
#print axioms Topkis.Lattices.card_ordered_pairs
#print axioms Topkis.Lattices.out_fst_ne_out_snd
#print axioms Topkis.Lattices.forall_unordered_pairs_iff
#print axioms Topkis.Lattices.lemma_2_2_4
#print axioms Topkis.Lattices.bimonotoneHull₁
#print axioms Topkis.Lattices.bimonotoneHull₂
#print axioms Topkis.Lattices.mem_bimonotoneHull₁
#print axioms Topkis.Lattices.mem_bimonotoneHull₂
#print axioms Topkis.Lattices.subset_bimonotoneHull
#print axioms Topkis.Lattices.IsBimonotone
#print axioms Topkis.Lattices.claim_2_2_bimonotone_iff_hull
#print axioms Topkis.Lattices.claim_2_2_hull_bimonotone
#print axioms Topkis.Lattices.claim_2_2_hull_minimal
#print axioms Topkis.Lattices.claim_2_2_bimonotone_chains
#print axioms Topkis.Lattices.claim_2_2_hull_chains
#print axioms Topkis.Lattices.claim_2_2_hull_not_sublattice
#print axioms Topkis.Lattices.lemma_2_2_5_a
#print axioms Topkis.Lattices.lemma_2_2_5_b
#print axioms Topkis.Lattices.lemma_2_2_5_b_interval
#print axioms Topkis.Lattices.lemma_2_2_5_c
#print axioms Topkis.Lattices.IsBimonotoneSet
#print axioms Topkis.Lattices.isBimonotoneSet_iff
#print axioms Topkis.Lattices.IsBimonotoneSet.isSublattice
#print axioms Topkis.Lattices.mem_iff_forall_hull
#print axioms Topkis.Lattices.pairHull
#print axioms Topkis.Lattices.mem_pairHull
#print axioms Topkis.Lattices.pairHull_spec
#print axioms Topkis.Lattices.theorem_2_2_1_hulls
#print axioms Topkis.Lattices.theorem_2_2_1
#print axioms Topkis.Lattices.theorem_2_2_1_chains
#print axioms Topkis.Lattices.levelSet
#print axioms Topkis.Lattices.IsGeneralizedIndicator
#print axioms Topkis.Lattices.IsPointwiseInf
#print axioms Topkis.Lattices.isGeneralizedIndicator_ite
#print axioms Topkis.Lattices.claim_2_2_indicator
#print axioms Topkis.Lattices.claim_2_2_generalizedIndicator_levelSets
#print axioms Topkis.Lattices.claim_2_2_generalizedIndicator_levelSets_printed_false
#print axioms Topkis.Lattices.claim_2_2_levelSet_of_set
#print axioms Topkis.Lattices.IsSublatticeGenerating
#print axioms Topkis.Lattices.isSublatticeGenerating_iff_min_le
#print axioms Topkis.Lattices.isSublatticeGenerating_iff_lt
#print axioms Topkis.Lattices.claim_2_2_generalizedIndicator_sublattice
#print axioms Topkis.Lattices.IsPointwiseInf.levelSet_eq
#print axioms Topkis.Lattices.lemma_2_2_6_a
#print axioms Topkis.Lattices.lemma_2_2_6_b_necessity
#print axioms Topkis.Lattices.lemma_2_2_6_b
#print axioms Topkis.Lattices.IsUnivariate
#print axioms Topkis.Lattices.IsBivariate
#print axioms Topkis.Lattices.IsBimonotoneIn
#print axioms Topkis.Lattices.IsBimonotoneFun
#print axioms Topkis.Lattices.claim_2_2_dependsOn_iff
#print axioms Topkis.Lattices.claim_2_2_bimonotone_fun_iff
#print axioms Topkis.Lattices.IsBimonotoneFun.isBivariate
#print axioms Topkis.Lattices.claim_2_2_indicator_bivariate
#print axioms Topkis.Lattices.claim_2_2_indicator_bimonotone
#print axioms Topkis.Lattices.claim_2_2_levelSet_bimonotone
#print axioms Topkis.Lattices.theorem_2_2_2_c
#print axioms Topkis.Lattices.theorem_2_2_2_d
#print axioms Topkis.Lattices.theorem_2_2_2_e
#print axioms Topkis.Lattices.exists_isLUB_of_exists_isGLB
#print axioms Topkis.Lattices.exists_envelope
#print axioms Topkis.Lattices.theorem_2_2_2_a_explicit
#print axioms Topkis.Lattices.theorem_2_2_2_a
#print axioms Topkis.Lattices.theorem_2_2_2_b_explicit
#print axioms Topkis.Lattices.theorem_2_2_2_b
#print axioms Topkis.Lattices.theorem_2_2_2_f
#print axioms Topkis.Lattices.claim_2_2_generating_chains
#print axioms Topkis.Lattices.IsSeparable
#print axioms Topkis.Lattices.separable_sum_update_pair
#print axioms Topkis.Lattices.separable_pair_opposite
#print axioms Topkis.Lattices.lemma_2_2_7
#print axioms Topkis.Lattices.real_exists_isGLB
#print axioms Topkis.Lattices.IsBimonotoneTwo
#print axioms Topkis.Lattices.example_2_2_7_a_chains
#print axioms Topkis.Lattices.example_2_2_7_a
#print axioms Topkis.Lattices.example_2_2_7_a_converse
#print axioms Topkis.Lattices.example_2_2_7_a_system
#print axioms Topkis.Lattices.system_isSublattice_iff
#print axioms Topkis.Lattices.linear_isSublatticeGenerating_iff
#print axioms Topkis.Lattices.example_2_2_7_b
#print axioms Topkis.Lattices.example_2_2_7_c
#print axioms Topkis.Lattices.example_2_2_7_d
#print axioms Topkis.Lattices.CorrespondsTo
#print axioms Topkis.Lattices.IsIncreasable
#print axioms Topkis.Lattices.IsIncreasableCover
#print axioms Topkis.Lattices.IsIncreasableCover.eq_of_subset
#print axioms Topkis.Lattices.CorrespondsTo.apply_eq
#print axioms Topkis.Lattices.correspondsTo_setOf_lt
#print axioms Topkis.Lattices.isIncreasable_empty
#print axioms Topkis.Lattices.claim_2_2_increasableCover_iff_covBy
#print axioms Topkis.Lattices.claim_2_2_increasable_sublattice
#print axioms Topkis.Lattices.exists_increasableCover_subset
#print axioms Topkis.Lattices.IsIncreasableCover.eq_singleton
#print axioms Topkis.Lattices.isIncreasableCover_singleton
#print axioms Topkis.Lattices.isIncreasable_singleton
#print axioms Topkis.Lattices.theorem_2_2_3_a
#print axioms Topkis.Lattices.theorem_2_2_3_b
#print axioms Topkis.Lattices.theorem_2_2_3_c
#print axioms Topkis.Lattices.claim_2_2_cover_univ
#print axioms Topkis.Lattices.claim_2_2_cover_bivariate
#print axioms Topkis.Lattices.claim_2_2_cover_real
#print axioms Topkis.Lattices.claim_2_2_corresponds_not_covBy
#print axioms Topkis.Lattices.claim_2_2_cover_equal_components
#print axioms Topkis.Lattices.quadrantAndDiagonal
#print axioms Topkis.Lattices.claim_2_2_cover_depends_on_point
#print axioms Topkis.Lattices.IsCompleteLatticeOn
#print axioms Topkis.Lattices.IsCompleteLatticeOn.mk
#print axioms Topkis.Lattices.IsCompleteLatticeOn.exists_sup
#print axioms Topkis.Lattices.IsCompleteLatticeOn.exists_inf
#print axioms Topkis.Lattices.IsCompleteLatticeOn.exists_isGreatest
#print axioms Topkis.Lattices.IsCompleteLatticeOn.exists_isLeast
#print axioms Topkis.Lattices.IsSubcomplete.exists_isGreatest
#print axioms Topkis.Lattices.IsSubcomplete.exists_isLeast
#print axioms Topkis.Lattices.IsSubcomplete.isLUB_mem
#print axioms Topkis.Lattices.IsSubcomplete.isGLB_mem
#print axioms Topkis.Lattices.completeness_empty
#print axioms Topkis.Lattices.completeness_singleton
#print axioms Topkis.Lattices.IsSubcomplete.inter
#print axioms Topkis.Lattices.completeness_pi
#print axioms Topkis.Lattices.claim_2_3_finite_subcomplete
#print axioms Topkis.Lattices.claim_2_3_sublattice_of_finite
#print axioms Topkis.Lattices.claim_2_3_finite_complete
#print axioms Topkis.Lattices.completeness_univ
#print axioms Topkis.Lattices.completeness_univ_iff
#print axioms Topkis.Lattices.claim_2_3_complete_iff_completeLattice
#print axioms Topkis.Lattices.completeness_on_iff_subtype
#print axioms Topkis.Lattices.claim_2_3_complete_greatest_least
#print axioms Topkis.Lattices.claim_2_3_sup_eq
#print axioms Topkis.Lattices.claim_2_3_inf_eq
#print axioms Topkis.Lattices.claim_2_3_subcomplete_complete
#print axioms Topkis.Lattices.claim_2_5_inter_Ici
#print axioms Topkis.Lattices.claim_2_5_inter_Iic
#print axioms Topkis.Lattices.claim_2_5_inter_Icc
#print axioms Topkis.Lattices.claim_2_3_closed_interval
#print axioms Topkis.Lattices.claim_2_3_closed_interval_empty_printed_false
#print axioms Topkis.Lattices.claim_2_3_complete_not_subcomplete
#print axioms Topkis.Lattices.intervalSubbasis
#print axioms Topkis.Lattices.intervalTopology
#print axioms Topkis.Lattices.IsClosedInterval
#print axioms Topkis.Lattices.topology_isClosed_iff
#print axioms Topkis.Lattices.topology_isClosed_interval
#print axioms Topkis.Lattices.claim_2_3_interval_topology_closed
#print axioms Topkis.Lattices.claim_2_3_product_topology_closed
#print axioms Topkis.Lattices.topology_isClosed_of_interval
#print axioms Topkis.Lattices.claim_2_3_interval_topology_chain
#print axioms Topkis.Lattices.topology_isCompact_of_subbasis
#print axioms Topkis.Lattices.topology_exists_isLUB
#print axioms Topkis.Lattices.topology_isSubcomplete_of_isCompact
#print axioms Topkis.Lattices.claim_2_3_interval_subcomplete_iff_compact
#print axioms Topkis.Lattices.claim_2_3_frink
#print axioms Topkis.Lattices.claim_2_3_birkhoff
#print axioms Topkis.Lattices.topology_product_subbasis
#print axioms Topkis.Lattices.claim_2_3_product_subcomplete_iff_compact
#print axioms Topkis.Lattices.topology_subcomplete_iff_compact_chains
#print axioms Topkis.Lattices.theorem_2_3_1
#print axioms Topkis.Lattices.theorem_2_3_1_chain
#print axioms Topkis.Lattices.claim_2_3_compact_sup_inf_eq
#print axioms Topkis.Lattices.corollary_2_3_1_greatest
#print axioms Topkis.Lattices.corollary_2_3_1_least
#print axioms Topkis.Lattices.corollary_2_3_2
#print axioms Topkis.Lattices.claim_2_3_interval_closed_relatively_closed
#print axioms Topkis.Lattices.gapSet
#print axioms Topkis.Lattices.claim_2_3_gap_complete
#print axioms Topkis.Lattices.claim_2_3_gap_compact
#print axioms Topkis.Lattices.claim_2_3_gap_relatively_closed
#print axioms Topkis.Lattices.claim_2_3_interval_closed_product_closed
#print axioms Topkis.Lattices.claim_2_3_frink_product
#print axioms Topkis.Lattices.claim_2_3_half_plane
#print axioms Topkis.Lattices.claim_2_4_singleton
#print axioms Topkis.Lattices.lemma_2_4_1_antisymm
#print axioms Topkis.Lattices.lemma_2_4_1_trans
#print axioms Topkis.Lattices.claim_2_4_not_antisymm
#print axioms Topkis.Lattices.claim_2_4_not_transitive
#print axioms Topkis.Lattices.nonemptySublattices
#print axioms Topkis.Lattices.claim_2_4_reflexive_iff
#print axioms Topkis.Lattices.inducedPartialOrder
#print axioms Topkis.Lattices.theorem_2_4_1
#print axioms Topkis.Lattices.claim_2_4_increasing_iff_monotone
#print axioms Topkis.Lattices.IncreasingCorrOn.mono
#print axioms Topkis.Lattices.induced_decreasing_iff
#print axioms Topkis.Lattices.induced_singleton_corr
#print axioms Topkis.Lattices.induced_iInter
#print axioms Topkis.Lattices.induced_inter
#print axioms Topkis.Lattices.theorem_2_4_2
#print axioms Topkis.Lattices.theorem_2_4_2_inter
#print axioms Topkis.Lattices.claim_2_4_Ici_increasing
#print axioms Topkis.Lattices.claim_2_4_Iic_increasing
#print axioms Topkis.Lattices.example_2_4_1_a
#print axioms Topkis.Lattices.example_2_4_1_b
#print axioms Topkis.Lattices.example_2_4_1_c
#print axioms Topkis.Lattices.example_2_4_2
#print axioms Topkis.Lattices.IsSelectionOn
#print axioms Topkis.Lattices.lemma_2_4_2_sup
#print axioms Topkis.Lattices.lemma_2_4_2_inf
#print axioms Topkis.Lattices.theorem_2_4_3_greatest
#print axioms Topkis.Lattices.theorem_2_4_3_least
#print axioms Topkis.Lattices.theorem_2_4_3_subcomplete
#print axioms Topkis.Lattices.theorem_2_4_3_finite
#print axioms Topkis.Lattices.theorem_2_4_3_compact
#print axioms Topkis.Lattices.theorem_2_4_3_compact_general
#print axioms Topkis.Lattices.theorem_2_4_4_sup
#print axioms Topkis.Lattices.theorem_2_4_4_inf
#print axioms Topkis.Lattices.claim_2_4_exists_ordered_selection
#print axioms Topkis.Lattices.claim_2_4_all_selections_ordered
#print axioms Topkis.Lattices.claim_2_4_selection_orders_strict
#print axioms Topkis.Lattices.theorem_2_4_5_a
#print axioms Topkis.Lattices.theorem_2_4_5_b
#print axioms Topkis.Lattices.claim_2_4_increasing_iff_sections
#print axioms Topkis.Lattices.example243Set
#print axioms Topkis.Lattices.example_2_4_3
#print axioms Topkis.Lattices.lemma_2_4_3
#print axioms Topkis.Lattices.theorem_2_4_6
#print axioms Topkis.Lattices.claim_2_4_weak_iff
#print axioms Topkis.Lattices.claim_2_4_weak_refl
#print axioms Topkis.Lattices.claim_2_4_weak_trans
#print axioms Topkis.Lattices.claim_2_4_weak_not_antisymm
#print axioms Topkis.Lattices.claim_2_4_induced_weak
#print axioms Topkis.Lattices.claim_2_4_weak_not_induced
#print axioms Topkis.Lattices.theorem_2_4_7
#print axioms Topkis.Lattices.theorem_2_4_7_iff
#print axioms Topkis.Lattices.claim_2_5_fixed_point_singleton
#print axioms Topkis.Lattices.fixedPoint_greatest
#print axioms Topkis.Lattices.fixedPoint_least
#print axioms Topkis.Lattices.theorem_2_5_1_a_greatest_on
#print axioms Topkis.Lattices.theorem_2_5_1_a_least_on
#print axioms Topkis.Lattices.theorem_2_5_1_b_on
#print axioms Topkis.Lattices.theorem_2_5_1_a
#print axioms Topkis.Lattices.theorem_2_5_1_b
#print axioms Topkis.Lattices.corollary_2_5_1_a_on
#print axioms Topkis.Lattices.corollary_2_5_1_b_on
#print axioms Topkis.Lattices.corollary_2_5_1_a
#print axioms Topkis.Lattices.corollary_2_5_1_b
#print axioms Topkis.Lattices.example251Fun
#print axioms Topkis.Lattices.example_2_5_1
#print axioms Topkis.Lattices.fixedPoint_corr_left
#print axioms Topkis.Lattices.theorem_2_5_2_a_on
#print axioms Topkis.Lattices.theorem_2_5_2_b_greatest_on
#print axioms Topkis.Lattices.theorem_2_5_2_b_least_on
#print axioms Topkis.Lattices.fixedPoint_strict
#print axioms Topkis.Lattices.theorem_2_5_2_c_on
#print axioms Topkis.Lattices.theorem_2_5_2
#print axioms Topkis.Lattices.corollary_2_5_2_on
#print axioms Topkis.Lattices.corollary_2_5_2
#print axioms Topkis.Lattices.davis_wellOrdered_cofinal
#print axioms Topkis.Lattices.davis_exists_isLUB
#print axioms Topkis.Lattices.claim_2_5_davis
#print axioms Topkis.Lattices.claim_2_5_davis_iff
