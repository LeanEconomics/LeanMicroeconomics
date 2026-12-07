/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.Convexification
import Mathlib.Data.Set.Card

/-!
# The 100-consumer example

Kreps, pp. 318–319. Repeating the two-point demand set of Figure 13.1 a hundred
times gives exactly 101 aggregate bundles. The per-capita set is the hundredth-step
grid between the two distinct individual bundles, and is still nonconvex.
-/

namespace Kreps.Aggregation

open scoped Pointwise

/-- Total consumption when `a` of the `n` consumers select `x` and the others select
`y`; real coefficients also describe the intervening segment. -/
def twoPointTotal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (x y : E) (a : ℝ) : E := a • x + ((n : ℝ) - a) • y

/-- Distinct endpoint bundles give an injective aggregate coefficient parameter. -/
theorem twoPointTotal_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {x y : E} (hxy : x ≠ y) : Function.Injective (twoPointTotal n x y) := by
  intro a b hab
  have hid : (a - b) • (x - y) = twoPointTotal n x y a - twoPointTotal n x y b := by
    unfold twoPointTotal
    module
  rw [hab, sub_self] at hid
  exact sub_eq_zero.mp ((smul_eq_zero.mp hid).resolve_right (sub_ne_zero.mpr hxy))

/-- A finite sum of identical two-point sets is exactly the integer coefficient grid. -/
theorem twoPoint_minkowski_eq_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (x y : E) :
    (∑ _i : Fin n, ({x, y} : Set E)) =
      Set.range (fun a : Fin (n + 1) => twoPointTotal n x y a) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hz
    let s : Finset (Fin n) := Finset.univ.filter fun i => w i = x
    have hs : s.card ≤ n := by simpa using s.card_le_univ
    refine ⟨⟨s.card, by omega⟩, ?_⟩
    have hrep : ∀ i, w i = if w i = x then x else y := by
      intro i
      have hwi : w i = x ∨ w i = y := by simpa using hw (Finset.mem_univ i)
      rcases hwi with h | h <;> simp [h]
    have hcard : (Finset.univ.filter fun i : Fin n => ¬ w i = x).card = n - s.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => w i = x)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      dsimp [s]
      omega
    rw [Finset.sum_congr rfl (fun i _ => hrep i), Finset.sum_ite,
      Finset.sum_const, Finset.sum_const, hcard]
    change twoPointTotal n x y (s.card : ℝ) = s.card • x + (n - s.card) • y
    rw [twoPointTotal, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub hs]
  · rintro ⟨a, rfl⟩
    have ha : a.val ≤ n := by omega
    apply (Set.mem_finsetSum _ _ _).mpr
    refine ⟨fun i : Fin n => if i.val < a.val then x else y, ?_, ?_⟩
    · intro i _
      dsimp
      split <;> simp
    · rw [Convexification.sum_fin_ite_lt ha, ← Nat.cast_smul_eq_nsmul ℝ,
        ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub ha]
      rfl

/-- Distinct endpoint bundles give exactly `n + 1` aggregate bundles. -/
theorem twoPoint_minkowski_ncard {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {x y : E} (hxy : x ≠ y) :
    (∑ _i : Fin n, ({x, y} : Set E)).ncard = n + 1 := by
  rw [twoPoint_minkowski_eq_range]
  have hinj : Function.Injective (fun a : Fin (n + 1) => twoPointTotal n x y (a : ℝ)) := by
    intro a b hab
    apply Fin.ext
    exact_mod_cast twoPointTotal_injective n hxy hab
  simpa using Set.ncard_range_of_injective hinj

/-- The literal count on p. 319: one hundred two-point demand sets yield 101 points. -/
theorem example_100_consumers_101_points {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y : E} (hxy : x ≠ y) :
    (∑ _i : Fin 100, ({x, y} : Set E)).ncard = 101 :=
  twoPoint_minkowski_ncard 100 hxy

/-- The literal per-capita demand grid on p. 319, including both endpoint bundles. -/
theorem example_100_consumers_perCapita {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) :
    (100 : ℝ)⁻¹ • (∑ _i : Fin 100, ({x, y} : Set E)) =
      Set.range (fun a : Fin 101 => ((a : ℝ) / 100) • x + (1 - (a : ℝ) / 100) • y) := by
  rw [twoPoint_minkowski_eq_range]
  ext z
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    unfold twoPointTotal
    norm_num
    module
  · rintro ⟨a, rfl⟩
    refine ⟨twoPointTotal 100 x y a, ⟨a, rfl⟩, ?_⟩
    unfold twoPointTotal
    norm_num
    module

/-- The integer coefficient gap persists in every finite nontrivial replication. -/
theorem twoPoint_minkowski_not_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) {x y : E} (hxy : x ≠ y) :
    ¬ Convex ℝ (∑ _i : Fin n, ({x, y} : Set E)) := by
  rw [twoPoint_minkowski_eq_range]
  intro hconv
  have h0 : twoPointTotal n x y 0 ∈
      Set.range (fun a : Fin (n + 1) => twoPointTotal n x y a) :=
    ⟨⟨0, by omega⟩, by simp⟩
  have h1 : twoPointTotal n x y 1 ∈
      Set.range (fun a : Fin (n + 1) => twoPointTotal n x y a) :=
    ⟨⟨1, by omega⟩, by simp⟩
  have hh := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • twoPointTotal n x y 0 +
      (1 / 2 : ℝ) • twoPointTotal n x y 1 = twoPointTotal n x y (1 / 2) := by
    unfold twoPointTotal
    module
  rw [heq] at hh
  obtain ⟨a, ha⟩ := hh
  have ha' : (a : ℝ) = 1 / 2 := twoPointTotal_injective n hxy ha
  have hcase : a.val = 0 ∨ 1 ≤ a.val := by omega
  rcases hcase with h | h
  · simp [h] at ha'
  · have hh : (1 : ℝ) ≤ a.val := by exact_mod_cast h
    linarith

/-- The per-capita set in the literal hundred-consumer example is still nonconvex. -/
theorem example_100_consumers_perCapita_not_convex {E : Type*} [AddCommGroup E]
    [Module ℝ E] {x y : E} (hxy : x ≠ y) :
    ¬ Convex ℝ ((100 : ℝ)⁻¹ • (∑ _i : Fin 100, ({x, y} : Set E))) := by
  intro h
  have hscaled := h.smul (100 : ℝ)
  rw [smul_smul, show (100 : ℝ) * (100 : ℝ)⁻¹ = 1 by norm_num, one_smul] at hscaled
  exact twoPoint_minkowski_not_convex (n := 100) (by norm_num) hxy hscaled

end Kreps.Aggregation
