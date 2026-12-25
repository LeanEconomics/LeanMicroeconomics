/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiFechnerTransitivity.StochasticTransitivity
import StrzaleckiRandomUtility.SmallSets

/-!
# The triangle axiom

Strzalecki, *Stochastic Choice Theory*, Section 3.7 (p. 41): Axiom 3.33 and the text after it.

* Regularity, and hence random utility, implies the triangle axiom. So a `ρ` can satisfy weak
  stochastic transitivity without being a random utility model (p. 39).
* The triangle axiom does not suffice for random utility on binary menus. The counterexample has six
  alternatives `a₀, a₁, a₂, b₀, b₁, b₂`, with `ρ(aᵢ, bᵢ) = 1/2`, `ρ(aᵢ, bⱼ) = 1/20` for `i ≠ j`, and
  `1/2` for all pairs with the same letter.
* The same example refutes the statement on p. 41 that every `ρ` with the triangle axiom has an
  extension to all menus that satisfies Regularity. In the menu `{a₀, a₁, a₂, bᵢ}` Regularity bounds
  the probabilities of `bᵢ` by `1/2` and of `aⱼ`, `j ≠ i`, by `1/20`, so `aᵢ` has at least `2/5`;
  then each of `a₀, a₁, a₂` has at least `2/5` in the menu `{a₀, a₁, a₂}`.
* What is true: for every set `X`, the triangle axiom gives an extension that satisfies Regularity
  on all menus with at most three elements. So for `|X| ≤ 3` it characterizes random utility on
  binary menus.
-/

namespace Strzalecki.FechnerTransitivity

open Strzalecki.RandomUtility
open Strzalecki.StochasticRisk (StochPref WST SST)

universe u

variable {X : Type u}

/-- **Axiom 3.33, Triangle** (Strzalecki, p. 41): `ρ(x, y) + ρ(y, z) ≥ ρ(x, z)` for any three
distinct `x, y, z`. -/
def TriangleAxiom (ρ : SCF X) : Prop := ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
  ρ.binary x z ≤ ρ.binary x y + ρ.binary y z

/-! ### Necessity -/

/-- Under Regularity `ρ(x, A) ≤ ρ(x, y)` for all `y ∈ A`, `y ≠ x`. -/
theorem regularity_le_binary {ρ : SCF X} (h : Regularity ρ) {A : Finset X} {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) : ρ.P A x ≤ ρ.binary x y := by
  classical
  rw [ρ.binary_of_ne hxy]
  refine h {x, y} A ?_ x (by simp)
  simp [Finset.insert_subset_iff, hx, hy]

/-- Regularity implies the triangle axiom. -/
theorem claim_3_7_regularity_triangle {ρ : SCF X} (h : Regularity ρ) : TriangleAxiom ρ := by
  classical
  intro x y z hxy hyz hxz
  have h1 := ρ.sum_eq_one {x, y, z} (Finset.insert_nonempty _ _)
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at h1
  have h2 := regularity_le_binary h (A := {x, y, z}) (x := x) (y := y) (by simp) (by simp) hxy
  have h3 := regularity_le_binary h (A := {x, y, z}) (x := y) (y := z) (by simp) (by simp) hyz
  have h4 := regularity_le_binary h (A := {x, y, z}) (x := z) (y := x) (by simp) (by simp)
    (Ne.symm hxz)
  linarith [ρ.binary_add x z]

/-- **The triangle axiom is necessary for random utility on binary menus** (Strzalecki, p. 41): if
`ρ` agrees on all binary menus with some random utility model, then it satisfies the axiom. -/
theorem claim_3_7_triangle_necessary {ρ τ : SCF X} (hτ : HasRU τ)
    (h : ∀ x y, ρ.binary x y = τ.binary x y) : TriangleAxiom ρ := fun x y z hxy hyz hxz => by
  rw [h, h, h]
  exact claim_3_7_regularity_triangle (proposition_2_2 hτ) x y z hxy hyz hxz

/-- **Weak stochastic transitivity does not imply random utility** (Strzalecki, p. 39): with
`ρ(x, y) = ρ(y, z) = 1` and `ρ(x, z) = 3/5` weak transitivity holds, but no random utility model
agrees with `ρ` even on the binary menus. -/
theorem claim_3_7_wst_not_ru : ∃ ρ : SCF (Fin 3), WST ρ ∧ ¬ HasRU ρ ∧
    ¬ ∃ τ : SCF (Fin 3), HasRU τ ∧ ∀ x y, ρ.binary x y = τ.binary x y := by
  obtain ⟨ρ, h⟩ := exists_scf_threeTable (p := 1) (q := 1) (r := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : ¬ ∃ τ : SCF (Fin 3), HasRU τ ∧ ∀ x y, ρ.binary x y = τ.binary x y := by
    rintro ⟨τ, hτ, hρ⟩
    have h2 := claim_3_7_triangle_necessary hτ hρ 2 1 0 (by decide) (by decide) (by decide)
    rw [h, h, h] at h2
    norm_num [threeTable] at h2
  refine ⟨ρ, fun x y z => ?_, fun h2 => h1 ⟨ρ, h2, fun _ _ => rfl⟩, h1⟩
  unfold StochPref
  rw [h, h, h]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [threeTable]

/-! ### The counterexample -/

/-- The binary choice probabilities of the counterexample; `(i, true)` is `aᵢ` and `(i, false)` is
`bᵢ`. -/
noncomputable def fenceTable : Fin 3 × Bool → Fin 3 × Bool → ℝ
  | (_, true), (_, true) => 1 / 2
  | (_, false), (_, false) => 1 / 2
  | (i, true), (j, false) => if i = j then 1 / 2 else 1 / 20
  | (i, false), (j, true) => if j = i then 1 / 2 else 19 / 20

/-- A stochastic choice function with the binary choice probabilities `fenceTable`. All of them are
positive and the triangle axiom holds. -/
theorem exists_fence : ∃ ρ : SCF (Fin 3 × Bool), (∀ x y, ρ.binary x y = fenceTable x y) ∧
    (∀ x y, 0 < ρ.binary x y) ∧ TriangleAxiom ρ := by
  have hpos : ∀ x y, 0 < fenceTable x y := by
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp only [fenceTable] <;> (try split_ifs) <;> norm_num
  obtain ⟨ρ, h⟩ := exists_scf_of_binary fenceTable (fun x y => (hpos x y).le) (by
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp only [fenceTable] <;> (try split_ifs) <;> norm_num)
  refine ⟨ρ, h, fun x y => h x y ▸ hpos x y, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩ ⟨k, d⟩ - - -
  rw [h, h, h]
  cases b <;> cases c <;> cases d <;> simp only [fenceTable] <;> (try split_ifs) <;> norm_num

/-- No stochastic choice function with the binary choice probabilities `fenceTable` satisfies
Regularity. -/
theorem fence_not_regularity {τ : SCF (Fin 3 × Bool)} (h : ∀ x y, τ.binary x y = fenceTable x y) :
    ¬ Regularity τ := by
  intro hr
  let S : Finset (Fin 3 × Bool) := {(0, true), (1, true), (2, true)}
  have hS : ∀ i : Fin 3, (i, true) ∈ S := by decide
  have h1 : ∀ i : Fin 3, 2 / 5 ≤ τ.P S (i, true) := by
    intro i
    let A : Finset (Fin 3 × Bool) := insert (i, false) S
    have hA : ∀ j : Fin 3, (j, true) ∈ A := fun j => Finset.mem_insert_of_mem (hS j)
    have hb : (i, false) ∈ A := Finset.mem_insert_self _ _
    have hnot : ∀ i : Fin 3, (i, false) ∉ S := by decide
    have hsum := τ.sum_eq_one A ⟨_, hb⟩
    rw [Finset.sum_insert (hnot i), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      at hsum
    have b1 : τ.P A (i, false) ≤ 1 / 2 := by
      have h2 := regularity_le_binary hr hb (hA i) (by simp)
      rw [h] at h2
      simpa [fenceTable] using h2
    have b2 : ∀ j, j ≠ i → τ.P A (j, true) ≤ 1 / 20 := by
      intro j hj
      have h2 := regularity_le_binary hr (hA j) hb (by simp)
      rw [h] at h2
      simpa only [fenceTable, hj, ↓reduceIte] using h2
    have b3 : τ.P A (i, true) ≤ τ.P S (i, true) :=
      hr S A (Finset.subset_insert _ _) _ (hS i)
    refine le_trans ?_ b3
    have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases h3 with rfl | rfl | rfl
    · linarith [b2 1 (by decide), b2 2 (by decide)]
    · linarith [b2 0 (by decide), b2 2 (by decide)]
    · linarith [b2 0 (by decide), b2 1 (by decide)]
  have h2 := τ.sum_eq_one S ⟨_, hS 0⟩
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h2
  linarith [h1 0, h1 1, h1 2]

/-- **The triangle axiom is not sufficient for random utility on binary menus** (Strzalecki, p. 41):
some `ρ` with positive binary choice probabilities satisfies it, but no random utility model agrees
with `ρ` on the binary menus. -/
theorem claim_3_7_triangle_not_sufficient : ∃ ρ : SCF (Fin 3 × Bool), TriangleAxiom ρ ∧
    (∀ x y, 0 < ρ.binary x y) ∧ ¬ ∃ τ : SCF (Fin 3 × Bool), HasRU τ ∧
      ∀ x y, ρ.binary x y = τ.binary x y := by
  obtain ⟨ρ, h, hpos, ht⟩ := exists_fence
  refine ⟨ρ, ht, hpos, ?_⟩
  rintro ⟨τ, hτ, he⟩
  exact fence_not_regularity (fun x y => (he x y).symm.trans (h x y)) (proposition_2_2 hτ)

/-- **The extension statement on p. 41 is false as printed** (Strzalecki, who cites Sprumont): some
`ρ` satisfies the triangle axiom, but no stochastic choice function on all menus that agrees with
`ρ` on the binary menus satisfies Regularity. -/
theorem claim_3_7_regular_extension_printed_false : ∃ ρ : SCF (Fin 3 × Bool), TriangleAxiom ρ ∧
    (∀ x y, 0 < ρ.binary x y) ∧ ¬ ∃ τ : SCF (Fin 3 × Bool), Regularity τ ∧
      ∀ x y, ρ.binary x y = τ.binary x y := by
  obtain ⟨ρ, h, hpos, ht⟩ := exists_fence
  refine ⟨ρ, ht, hpos, ?_⟩
  rintro ⟨τ, hτ, he⟩
  exact fence_not_regularity (fun x y => (he x y).symm.trans (h x y)) hτ

/-! ### What is true: menus with three elements -/

/-- On a menu with three elements let `m(x)` be the smallest `ρ(x, y)`, `y ≠ x`. The triangle axiom
says that the sum of the `m(x)` is at least one. -/
theorem exists_trio_bounds {ρ : SCF X} (h : TriangleAxiom ρ) {A : Finset X} (hA : A.card = 3) :
    ∃ m : X → ℝ, (∀ x ∈ A, 0 ≤ m x) ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → m x ≤ ρ.binary x y) ∧
      1 ≤ ∑ x ∈ A, m x := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hA
  have key : ∀ x, ∃ t : ℝ, x ∈ ({a, b, c} : Finset X) → 0 ≤ t ∧
      (∀ y ∈ ({a, b, c} : Finset X), x ≠ y → t ≤ ρ.binary x y) ∧
        ∃ y ∈ ({a, b, c} : Finset X), x ≠ y ∧ t = ρ.binary x y := by
    intro x
    by_cases hne : (({a, b, c} : Finset X).erase x).Nonempty
    · obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (ρ.binary x) hne
      rw [Finset.mem_erase] at hy
      exact ⟨ρ.binary x y, fun _ => ⟨binary_nonneg ρ x y, fun z hz hxz =>
        hmin z (Finset.mem_erase.2 ⟨Ne.symm hxz, hz⟩), y, hy.2, Ne.symm hy.1, rfl⟩⟩
    · refine ⟨0, fun hx => absurd ?_ hne⟩
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hA]
      norm_num
  choose m hm using key
  refine ⟨m, fun x hx => (hm x hx).1, fun x hx => (hm x hx).2.1, ?_⟩
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  obtain ⟨y1, hy1, n1, e1⟩ := (hm a (by simp)).2.2
  obtain ⟨y2, hy2, n2, e2⟩ := (hm b (by simp)).2.2
  obtain ⟨y3, hy3, n3, e3⟩ := (hm c (by simp)).2.2
  have p1 := (hm a (by simp)).1
  have p2 := (hm b (by simp)).1
  have p3 := (hm c (by simp)).1
  have s1 := ρ.binary_add a b
  have s2 := ρ.binary_add a c
  have s3 := ρ.binary_add b c
  have t1 := h a b c hab hbc hac
  have t2 := h a c b hac (Ne.symm hbc) hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2 hy3
  rcases hy1 with rfl | rfl | rfl
  · exact absurd rfl n1
  · rcases hy2 with rfl | rfl | rfl
    · linarith
    · exact absurd rfl n2
    · rcases hy3 with rfl | rfl | rfl
      · linarith
      · linarith
      · exact absurd rfl n3
  · rcases hy3 with rfl | rfl | rfl
    · linarith
    · rcases hy2 with rfl | rfl | rfl
      · linarith
      · exact absurd rfl n2
      · linarith
    · exact absurd rfl n3

/-- **The extension statement of p. 41, corrected**: for every set `X`, if `ρ` satisfies the
triangle axiom, then some stochastic choice function agrees with `ρ` on the binary menus and
satisfies Regularity on all menus with at most three elements. -/
theorem claim_3_7_regular_extension {ρ : SCF X} (h : TriangleAxiom ρ) :
    ∃ τ : SCF X, (∀ x y, ρ.binary x y = τ.binary x y) ∧
      ∀ A B : Finset X, A ⊆ B → B.card ≤ 3 → ∀ x ∈ A, τ.P B x ≤ τ.P A x := by
  classical
  have key : ∀ A : Finset X, ∃ r : X → ℝ, (∀ x ∈ A, 0 ≤ r x) ∧ (A.Nonempty → ∑ x ∈ A, r x = 1) ∧
      (A.card ≠ 3 → r = ρ.P A) ∧
        (A.card = 3 → ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r x ≤ ρ.binary x y) := by
    intro A
    by_cases hA : A.card = 3
    · obtain ⟨m, h0, h1, h2⟩ := exists_trio_bounds h hA
      have h3 : 0 < ∑ x ∈ A, m x := one_pos.trans_le h2
      refine ⟨fun x => m x / ∑ z ∈ A, m z, fun x hx => div_nonneg (h0 x hx) h3.le, fun _ => ?_,
        fun h4 => absurd hA h4, fun _ x hx y hy hxy => ?_⟩
      · rw [← Finset.sum_div, div_self h3.ne']
      · exact (div_le_self (h0 x hx) h2).trans (h1 x hx y hy hxy)
    · exact ⟨ρ.P A, fun x _ => ρ.nonneg A x, ρ.sum_eq_one A, fun _ => rfl, fun h4 => absurd h4 hA⟩
  choose r h0 h1 h2 h3 using key
  let τ : SCF X := SCF.mk' r h0 h1
  have hτ : ∀ A : Finset X, ∀ x ∈ A, τ.P A x = r A x := fun A x hx => SCF.mk'_apply hx
  have hb : ∀ x y, ρ.binary x y = τ.binary x y := fun x y => by
    by_cases hxy : x = y
    · rw [hxy, ρ.binary_self, τ.binary_self]
    · rw [ρ.binary_of_ne hxy, τ.binary_of_ne hxy, hτ _ x (by simp),
        h2 _ (by rw [Finset.card_pair hxy]; norm_num)]
  refine ⟨τ, hb, fun A B hAB hB x hx => ?_⟩
  rcases hAB.eq_or_ssubset with rfl | hss
  · exact le_rfl
  have hlt := Finset.card_lt_card hss
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨x, hx⟩
  by_cases hA : A.card = 1
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hA
    rw [Finset.mem_singleton.1 hx, τ.singleton]
    exact τ.le_one B y
  · have hA2 : A.card = 2 := by omega
    have hB3 : B.card = 3 := by omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1
      (show (A.erase x).card = 1 by rw [Finset.card_erase_of_mem hx, hA2])
    have hy' : y ∈ A.erase x := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.1 hy'
    have hAe : A = {x, y} := by rw [← Finset.insert_erase hx, hy]
    have h4 : τ.P A x = ρ.binary x y := by rw [hb, τ.binary_of_ne (Ne.symm hyx), hAe]
    rw [h4, hτ B x (hAB hx)]
    exact h3 B hB3 x (hAB hx) y (hAB hyA) (Ne.symm hyx)

/-- **Marschak's conjecture is right for at most three alternatives** (Strzalecki, p. 41): if
`|X| ≤ 3`, then `ρ` satisfies the triangle axiom iff it agrees with some random utility model on the
binary menus. -/
theorem claim_3_7_triangle_three [Fintype X] (hX : Fintype.card X ≤ 3) (ρ : SCF X) :
    TriangleAxiom ρ ↔ ∃ τ : SCF X, HasRU τ ∧ ∀ x y, ρ.binary x y = τ.binary x y := by
  constructor
  · intro h
    obtain ⟨τ, h1, h2⟩ := claim_3_7_regular_extension h
    exact ⟨τ, (claim_2_2_three hX τ).2 fun A B hAB x hx =>
      h2 A B hAB ((Finset.card_le_univ B).trans hX) x hx, h1⟩
  · rintro ⟨τ, hτ, h⟩
    exact claim_3_7_triangle_necessary hτ h

end Strzalecki.FechnerTransitivity
