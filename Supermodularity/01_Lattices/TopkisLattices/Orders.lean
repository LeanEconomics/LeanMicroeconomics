/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.Basics
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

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
