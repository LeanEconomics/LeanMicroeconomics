/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.SeparableRationalization

/-!
# Theorem 4.4: the printed statement and examples

Chambers and Echenique, *Revealed Preference Theory*, §4.2.2 (p. 64) and §4.3 (pp. 69-70).

* `theorem_4_4_printed_false`: with "separable in `X₁`", as printed, statement (III) of Theorem 4.4
  does not imply (I) or (II).
* `theorem_4_4_instance`: data that satisfy the statements of Theorem 4.4.
* `claim_4_3_quah`: data with a separable, continuous and strictly increasing rationalization, but
  without one with concave aggregator and concave subutility. The book reports from Quah (2013) that
  such data exist; the example here is a new one.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand

/-- Data for one good in the first group and two goods in the second, with bundles `(a, b, c)` and
prices `(q, r, s)`. -/
def separableExample {n : ℕ} (a b c q r s : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) (hq : ∀ k, 0 < q k) (hr : ∀ k, 0 < r k) (hs : ∀ k, 0 < s k) :
    Dataset (Fin n) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}) where
  x := fun k => Sum.elim (fun _ => a k) ![b k, c k]
  p := fun k => Sum.elim (fun _ => q k) ![r k, s k]
  mem := fun k => ⟨fun _ => ha k, Fin.forall_fin_two.2 ⟨hb k, hc k⟩⟩
  price_pos := by
    rintro k (i | i)
    · exact hq k
    · fin_cases i
      exacts [hr k, hs k]

theorem separableExample_ineq {n : ℕ} {a b c q r s : Fin n → ℝ} {ha hb hc hq hr hs}
    {U V lam mu : Fin n → ℝ}
    (h : SeparableNumbers (separableExample a b c q r s ha hb hc hq hr hs) U V lam mu)
    (k l : Fin n) :
    U k ≤ U l + lam l * (q l * (a k - a l)) + lam l / mu l * (V k - V l) ∧
      V k ≤ V l + mu l * (r l * (b k - b l) + s l * (c k - c l)) := by
  have h1 := h.ineq_4_1 k l
  have h2 := h.ineq_4_2 k l
  simp only [separableExample, firstGoods, secondGoods, dotProduct, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  exact ⟨h1, h2⟩

theorem separableExample_budget {n : ℕ} {a b c q r s : Fin n → ℝ} {ha hb hc hq hr hs}
    (k : Fin n) (y : Fin 1 ⊕ Fin 2 → ℝ) :
    (separableExample a b c q r s ha hb hc hq hr hs).p k ⬝ᵥ y =
      q k * y (Sum.inl 0) + (r k * y (Sum.inr 0) + s k * y (Sum.inr 1)) := by
  simp only [separableExample, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The data that refute the printed Theorem 4.4: `x = (0; 0, 1)` at prices `(1; 1, 2)` and
`x = (10; 1, 0)` at prices `(1; 2, 1)`. -/
def printedSeparableData :
    Dataset (Fin 2) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}) :=
  separableExample ![0, 10] ![0, 1] ![1, 0] ![1, 1] ![1, 2] ![2, 1]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])

/-- **Theorem 4.4 is false as printed** (Chambers-Echenique, p. 64). With one good in the first
group every utility that is strictly increasing in it is separable in `X₁`. The data
`printedSeparableData` satisfy GARP, so they have a concave, continuous, strictly increasing
rationalization that is separable in `X₁`, and statement (III) as printed holds. But the data on the
second group violate GARP, and the inequalities (4.1), (4.2) have no solution: (I) and (II)
fail. -/
theorem theorem_4_4_printed_false :
    (∃ u : (Fin 1 ⊕ Fin 2 → ℝ) → ℝ, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      UtilitySeparableInFirst {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x} u ∧
      printedSeparableData.UtilityRationalizes u) ∧
    ¬ (secondData printedSeparableData).GARP ∧
    ¬ ∃ U V lam mu, SeparableNumbers printedSeparableData U V lam mu := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, h5, -⟩ := afriatUtility_spec printedSeparableData (U := ![1, 13])
      (lam := ![2, 1]) (by simp [Fin.forall_fin_succ]) (by
        simp only [Fin.forall_fin_two, dotProduct_sub, printedSeparableData,
          separableExample_budget]
        simp only [separableExample, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num)
    refine ⟨_, h1, h2, h3, ⟨fun x => x 0, fun y x₂ => afriatUtility printedSeparableData _ _
      (Sum.elim (fun _ => y) x₂), fun x₂ _ y _ y' _ hy => h3 ?_, fun x _ x₂ _ => ?_⟩, h5⟩
    · refine Pi.lt_def.2 ⟨?_, Sum.inl 0, hy⟩
      rintro (i | i)
      exacts [hy.le, le_rfl]
    · congr 2
      funext i
      rw [Subsingleton.elim i 0]
  · refine h.warp 0 1 ?_ ?_ <;>
    · simp only [secondData, printedSeparableData, separableExample, secondGoods, dotProduct,
        Fin.sum_univ_two, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rintro ⟨U, V, lam, mu, h⟩
    have h1 := (separableExample_ineq h 0 1).2
    have h2 := (separableExample_ineq h 1 0).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have := h.sub_mult_pos 0
    have := h.sub_mult_pos 1
    linarith

/-- An instance of the statements of Theorem 4.4: the bundles `(1; 2, 1)` at prices `(1; 1, 2)` and
`(2; 1, 2)` at prices `(1; 2, 1)`. -/
theorem theorem_4_4_instance :
    ∃ D : Dataset (Fin 2) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}),
      D.x 0 ≠ D.x 1 ∧ (∃ U V lam mu, SeparableNumbers D U V lam mu) ∧
        ∃ f g, SeparableRationalizes f g D := by
  let D := separableExample ![1, 2] ![2, 1] ![1, 2] ![1, 1] ![1, 2] ![2, 1]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
  have h : ∃ U V lam mu, SeparableNumbers D U V lam mu := by
    refine ⟨![1, 2], 1, 1, 1, by simp [Fin.forall_fin_succ], fun _ => one_pos, fun _ => one_pos,
      fun _ => one_pos, ?_, ?_⟩ <;>
    · simp only [Fin.forall_fin_two, D, separableExample, firstGoods, secondGoods, dotProduct,
        Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply]
      norm_num
  refine ⟨D, fun he => ?_, h, ((theorem_4_4 (isConsumptionSpace_nonneg _)
    (isConsumptionSpace_nonneg _) (convex_Ici 0) (convex_Ici 0) D).out 1 3).1 h⟩
  have := congrFun he (Sum.inl 0)
  simp [D, separableExample] at this

/-- Data for `claim_4_3_quah`: `(10; 0, 0)` at `(1; 3, 12)`, `(2; 0, 0)` at `(1; 3, 6)`,
`(0; 1, 0)` at `(1; 3, 12)` and `(0; 0, 1)` at `(1; 3, 12)`. -/
def quahData :
    Dataset (Fin 4) (productSpace {x : Fin 1 → ℝ | 0 ≤ x} {x : Fin 2 → ℝ | 0 ≤ x}) :=
  separableExample ![10, 2, 0, 0] ![0, 0, 1, 0] ![0, 0, 0, 1] ![1, 1, 1, 1] ![3, 3, 3, 3]
    ![12, 6, 12, 12]
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])

/-- **Concavity does not come for free with separability** (Chambers-Echenique, pp. 64 and 69-70,
from Quah). The data `quahData` are rationalized by the continuous and strictly increasing utility
`a + f (b, c)`, `f (b, c) = 3 b + 12 c²`, which is separable in the second group, but by no utility
as in Theorem 4.4 (III), with concave aggregator and concave subutility. -/
theorem claim_4_3_quah :
    (∃ (f : (Fin 2 → ℝ) → ℝ) (g : (Fin 1 → ℝ) → ℝ → ℝ), Continuous f ∧
      StrictMonoOn f {x : Fin 2 → ℝ | 0 ≤ x} ∧
      Continuous (fun q : (Fin 1 → ℝ) × ℝ => g q.1 q.2) ∧
      StrictMono (fun q : (Fin 1 → ℝ) × ℝ => g q.1 q.2) ∧
      quahData.UtilityRationalizes fun z => g (firstGoods z) (f (secondGoods z))) ∧
    ¬ ∃ f g, SeparableRationalizes f g quahData := by
  constructor
  · refine ⟨fun x => 3 * x 0 + 12 * x 1 ^ 2, fun x v => x 0 + v, by fun_prop, ?_, by fun_prop,
      ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
      have h0 := hle 0
      have h1 : x 1 ^ 2 ≤ y 1 ^ 2 := pow_le_pow_left₀ (hx 1) (hle 1) 2
      revert hi
      simp only
      fin_cases i <;> intro hi
      · have : x 0 < y 0 := hi
        linarith
      · have : x 1 ^ 2 < y 1 ^ 2 := pow_lt_pow_left₀ hi (hx 1) two_ne_zero
        linarith
    · intro q r hqr
      simp only
      rcases Prod.lt_iff.1 hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨-, i, hi⟩ := Pi.lt_def.1 h1
        rw [Subsingleton.elim i 0] at hi
        linarith
      · linarith [h1 0]
    · intro k y hy hp
      have a0 : 0 ≤ y (Sum.inl 0) := hy.1 0
      have b0 : 0 ≤ y (Sum.inr 0) := hy.2 0
      have c0 : 0 ≤ y (Sum.inr 1) := hy.2 1
      rw [quahData, separableExample_budget, separableExample_budget] at hp
      revert hp
      simp only [quahData, separableExample, firstGoods, secondGoods, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> intro hp <;> nlinarith
  · rintro ⟨f, g, h⟩
    obtain ⟨U, V, lam, mu, h⟩ := h.exists_numbers (isConsumptionSpace_productSpace
      (isConsumptionSpace_nonneg _) (isConsumptionSpace_nonneg _) (convex_Ici 0) (convex_Ici 0))
    have I := separableExample_ineq h
    have m : ∀ k, 0 < lam k / mu k := fun k => div_pos (h.mult_pos k) (h.sub_mult_pos k)
    have e : ∀ k, lam k = lam k / mu k * mu k := fun k =>
      (div_mul_cancel₀ _ (h.sub_mult_pos k).ne').symm
    have i1 := (I 0 1).2
    have i2 := (I 1 0).2
    have i3 := (I 2 0).2
    have i4 := (I 3 1).2
    have i5 := (I 0 3).2
    have i6 := (I 1 2).2
    have j1 := (I 3 0).1
    have j2 := (I 0 3).1
    have j3 := (I 2 1).1
    have j4 := (I 1 2).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at i1 i2 i3 i4 i5 i6
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at j1 j2 j3 j4
    have s1 := mul_le_mul_of_nonneg_left i5 (m 3).le
    have s2 := mul_le_mul_of_nonneg_left i6 (m 2).le
    have p0 := h.sub_mult_pos 0
    have p1 := h.sub_mult_pos 1
    have q2 := mul_pos (m 2) (h.sub_mult_pos 2)
    have q3 := mul_pos (m 3) (h.sub_mult_pos 3)
    have k1 : 0 < lam 0 / mu 0 * (V 3 - V 0 - 10 * mu 0) := by
      linarith [e 0, e 3]
    have k2 : 0 < lam 1 / mu 1 * (V 2 - V 1 - 2 * mu 1) := by
      linarith [e 1, e 2]
    have k1' := (mul_pos_iff_of_pos_left (m 0)).1 k1
    have k2' := (mul_pos_iff_of_pos_left (m 1)).1 k2
    linarith

end CE.DemandProduction
