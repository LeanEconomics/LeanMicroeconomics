/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.SonnenscheinMantelDebreu

/-!
# Theorem 9.2: decomposition on the whole price sphere

Chambers and Echenique, *Revealed Preference Theory*, pp. 131-132 (McFadden, Mas-Colell, Mantel and
Richter, 1974). A function `Z : S → ℝⁿ` with Walras' law is the sum of `n` functions with Walras'
law and the strong axiom (`theorem_9_2`). Continuity is not assumed, and the book's hypothesis that
`Z` is bounded below is not needed.

The book says that "arguments similar to those in Section 9.1.1" give a proof. The decomposition of
Section 9.1.1, `Zⁱ(p) = (Zᵢ(p) + f(p) pᵢ)(1ᵢ - pᵢ p)`, does work on `int S`, and more generally
where `Zᵢ(p) > 0` whenever `pᵢ = 0` (`theorem_9_2_projection`). It fails at prices with `pᵢ = 0` and
`Zᵢ(p) < 0`, whatever `f` is (`claim_9_2_projection_fails`, with the instance
`claim_9_2_projection_fails_instance`). We use other functions: with `s(p) = ∑ pₗ`,

`Zⁱ(p) = (c(p) - Zᵢ(p)) ((pᵢ / s(p)) 1 - 1ᵢ)`, where `c(p) > maxᵢ Zᵢ(p)`

(`leontiefZ`). The second factor is the excess demand function of a consumer who owns one unit of
good `i` and consumes all goods in equal amounts; it has the strong axiom on all of `S`, because
`q · Zⁱ(p) ≤ 0` means `pᵢ / s(p) ≤ qᵢ / s(q)`.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice
open MWG.PositiveEquilibriumTheory (debreuZ debreuZ_walras dot_debreuZ debreu_decomposition)

variable {n : ℕ}

/-- The excess demand `(pᵢ / ∑ pₗ) 1 - 1ᵢ` of a consumer who owns one unit of good `i` and consumes
all goods in equal amounts. -/
noncomputable def leontiefZ (i : Fin n) (p : Fin n → ℝ) : Fin n → ℝ :=
  (fun _ => p i / ∑ l, p l) - Pi.single i 1

theorem dot_leontiefZ (i : Fin n) (p q : Fin n → ℝ) :
    q ⬝ᵥ leontiefZ i p = p i / (∑ l, p l) * (∑ l, q l) - q i := by
  rw [leontiefZ, dotProduct_sub, dotProduct_single, mul_one, dotProduct, ← Finset.sum_mul, mul_comm]

theorem priceSphere_sum_pos {p : Fin n → ℝ} (hp : p ∈ priceSphere n) : 0 < ∑ l, p l := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => hp.1 l) fun h => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hp.1 l).1 h.symm
  have h2 := hp.2
  rw [dotProduct, Finset.sum_eq_zero fun l hl => by rw [h1 l hl, zero_mul]] at h2
  exact zero_ne_one h2

/-- `leontiefZ i` satisfies Walras' law and the strong axiom on the whole of `S`. -/
theorem leontiefZ_sarp (i : Fin n) :
    (∀ p ∈ priceSphere n, p ⬝ᵥ leontiefZ i p = 0) ∧ SARPOn (priceSphere n) (leontiefZ i) := by
  constructor
  · intro p hp
    rw [dot_leontiefZ, div_mul_cancel₀ _ (priceSphere_sum_pos hp).ne', sub_self]
  · refine sarpOn_of_level (fun p => -(p i / ∑ l, p l)) (fun p hp q _ h => ?_)
      fun p hp q _ h => ?_ <;> rw [dot_leontiefZ] at h
    · rw [neg_le_neg_iff, le_div_iff₀ (priceSphere_sum_pos hp)]
      linarith
    · rw [neg_lt_neg_iff, lt_div_iff₀ (priceSphere_sum_pos hp)]
      linarith

/-- The decomposition used for Theorem 9.2: if `p · w = 0` and `∑ pₗ ≠ 0` then
`∑ᵢ (c - wᵢ)((pᵢ / ∑ pₗ) 1 - 1ᵢ) = w`. -/
theorem leontief_decomposition {p w : Fin n → ℝ} (hs : ∑ l, p l ≠ 0) (hw : p ⬝ᵥ w = 0) (c : ℝ) :
    ∑ i, (c - w i) • leontiefZ i p = w := by
  funext l
  simp only [leontiefZ, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ i, (c - w i) * (p i / ∑ l, p l) = (c * ∑ l, p l - p ⬝ᵥ w) / ∑ l, p l := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hw, sub_zero, mul_div_assoc, div_self hs]
  ring

/-- **Theorem 9.2** (Chambers-Echenique, p. 131). Suppose `Z : S → ℝⁿ` satisfies Walras' law. Then
there are functions `Zⁱ : S → ℝⁿ`, `i = 1, …, n`, satisfying Walras' law and the strong axiom of
revealed preference, for which `Z = ∑ᵢ Zⁱ`. The book also assumes that `Z` is bounded below, which
is not needed. -/
theorem theorem_9_2 {Z : (Fin n → ℝ) → Fin n → ℝ} (hW : ∀ p ∈ priceSphere n, p ⬝ᵥ Z p = 0) :
    ∃ ζ : Fin n → (Fin n → ℝ) → Fin n → ℝ, (∀ i, ∀ p ∈ priceSphere n, p ⬝ᵥ ζ i p = 0) ∧
      (∀ i, SARPOn (priceSphere n) (ζ i)) ∧ ∀ p ∈ priceSphere n, Z p = ∑ i, ζ i p := by
  let c : (Fin n → ℝ) → ℝ := fun p => 1 + ∑ l, |Z p l|
  have hc : ∀ p i, 0 < c p - Z p i := fun p i => by
    have h1 := Finset.single_le_sum (f := fun l => |Z p l|) (fun l _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := le_abs_self (Z p i)
    simp only [c]
    linarith
  refine ⟨fun i p => (c p - Z p i) • leontiefZ i p, fun i p hp => ?_, fun i => ?_, fun p hp => ?_⟩
  · rw [dotProduct_smul, (leontiefZ_sarp i).1 p hp, smul_zero]
  · exact (claim_9_1_1_scaling (g := fun p => c p - Z p i) fun p _ => hc p i).2 (leontiefZ_sarp i).2
  · exact (leontief_decomposition (priceSphere_sum_pos hp).ne' (hW p hp) (c p)).symm

/-- The decomposition of Section 9.1.1 on a set `P ⊆ S` of prices, for `Z` neither continuous nor
bounded: it works if `Zᵢ(p) > 0` whenever `pᵢ = 0`; in particular for `P = int S`. -/
theorem theorem_9_2_projection {P : Set (Fin n → ℝ)} (hP : P ⊆ priceSphere n)
    {Z : (Fin n → ℝ) → Fin n → ℝ} (hW : ∀ p ∈ P, p ⬝ᵥ Z p = 0)
    (h0 : ∀ p ∈ P, ∀ i, p i = 0 → 0 < Z p i) :
    ∃ f : (Fin n → ℝ) → ℝ, (∀ p ∈ P, ∀ i, 0 < Z p i + f p * p i) ∧
      (∀ i, SARPOn P fun p => (Z p i + f p * p i) • debreuZ i p) ∧
      ∀ p ∈ P, Z p = ∑ i, (Z p i + f p * p i) • debreuZ i p := by
  have hpos : ∀ p ∈ P, ∀ i, 0 < Z p i + (∑ l, (|Z p l| + 1) / p l) * p i := by
    intro p hp i
    rcases ((hP hp).1 i).eq_or_lt with hi | hi
    · rw [← hi, mul_zero, add_zero]
      exact h0 p hp i hi.symm
    · have h1 := Finset.single_le_sum (f := fun l => (|Z p l| + 1) / p l)
        (fun l _ => div_nonneg (by positivity) ((hP hp).1 l)) (Finset.mem_univ i)
      have h2 := mul_le_mul_of_nonneg_right h1 hi.le
      rw [div_mul_cancel₀ _ hi.ne'] at h2
      have h3 := neg_abs_le (Z p i)
      linarith
  refine ⟨fun p => ∑ l, (|Z p l| + 1) / p l, hpos, fun i => ?_, fun p hp =>
    (debreu_decomposition (hP hp).2 (hW p hp) _).symm⟩
  refine (claim_9_1_1_scaling (g := fun p => Z p i + (∑ l, (|Z p l| + 1) / p l) * p i)
    fun p hp => hpos p hp i).2 ?_
  intro K p hp
  exact (claim_9_1_1_debreuZ i).2.2.2.2 K p fun k hk => hP (hp k hk)

/-- **The decomposition of Section 9.1.1 fails at the boundary of `S`**: if `pᵢ = 0` and
`Zᵢ(p) < 0` for some `p ∈ S`, then `(Zᵢ + f pᵢ)(1ᵢ - pᵢ p)` violates the weak axiom, for every `f`;
compare `p` with the unit vector `1ᵢ`. -/
theorem claim_9_2_projection_fails (i : Fin n) {Z : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ}
    (hp : p ∈ priceSphere n) (hpi : p i = 0) (hZ : Z p i < 0) (f : (Fin n → ℝ) → ℝ) :
    ¬ WARPOn (priceSphere n) fun p => (Z p i + f p * p i) • debreuZ i p := by
  have he : (Pi.single i 1 : Fin n → ℝ) ∈ priceSphere n := by
    refine ⟨fun l => ?_, by simp⟩
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  intro h
  refine h p hp _ he ⟨?_, ?_⟩
  · simp only [hpi, mul_zero, add_zero, dotProduct_smul, dot_debreuZ, zero_mul, sub_zero,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    exact hZ
  · simp only [(claim_9_3_zero_iff i he).1.2 rfl, smul_zero, dotProduct_zero, le_refl]

/-- Theorem 9.2 has instances to which the decomposition of Section 9.1.1 does not apply: with two
goods `Z(p) = (p₂, -p₁)` satisfies Walras' law and is bounded below, and `Z₂ < 0` at
`p = (1, 0)`. -/
theorem claim_9_2_projection_fails_instance :
    (∀ p ∈ priceSphere 2, p ⬝ᵥ (![p 1, -p 0] : Fin 2 → ℝ) = 0) ∧
      (∀ p ∈ priceSphere 2, ∀ i, -1 ≤ (![p 1, -p 0] : Fin 2 → ℝ) i) ∧
      ∀ f : (Fin 2 → ℝ) → ℝ, ¬ WARPOn (priceSphere 2) fun p =>
        ((![p 1, -p 0] : Fin 2 → ℝ) 1 + f p * p 1) • debreuZ 1 p := by
  refine ⟨fun p _ => ?_, fun p hp i => ?_, fun f => ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have h0 := priceSphere_le_one hp 0
    have h1 := hp.1 1
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  · refine claim_9_2_projection_fails (1 : Fin 2) (Z := fun p => ![p 1, -p 0]) (p := ![1, 0])
      ⟨fun l => ?_, by simp [dotProduct, Fin.sum_univ_two]⟩ (by simp) (by simp) f
    fin_cases l <;> simp

end CE.GeneralEquilibrium
