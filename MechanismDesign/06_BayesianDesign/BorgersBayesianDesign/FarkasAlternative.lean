/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGProduction.AppendixMM

/-!
# Farkas's alternative

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 6.5 (p. 123).

* `proposition_6_5`: Farkas's alternative in the form of the book, from the version proved in the
  project on MWG, Chapter 5 (`MWG.Production.farkas`).
* `affine_alternative`: the version for a finite system of linear equations and inequalities with
  arbitrary right-hand sides. It is used for Proposition 6.6.
-/

namespace Borgers.BayesianDesign

open Matrix

/-- **Proposition 6.5** (Farkas's Alternative; Börgers, p. 123). For an `n × m` matrix `A` and a
vector `b`, exactly one of two statements is true: `A x = b` has a solution `x ≥ 0`, or `yᵀ A ≥ 0`,
`yᵀ b < 0` has a solution `y`. -/
theorem proposition_6_5 {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n m ℝ) (b : n → ℝ) :
    Xor (∃ x : m → ℝ, 0 ≤ x ∧ A *ᵥ x = b) (∃ y : n → ℝ, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0) := by
  classical
  let e := Fintype.equivFin n
  have h := MWG.Production.farkas (fun (j : m) (k : Fin (Fintype.card n)) => A (e.symm k) j)
    (fun k => b (e.symm k))
  have h1 : (∃ lam : m → ℝ, 0 ≤ lam ∧ (fun k => b (e.symm k)) =
      ∑ j, lam j • fun k => A (e.symm k) j) ↔ ∃ x : m → ℝ, 0 ≤ x ∧ A *ᵥ x = b := by
    refine exists_congr fun x => and_congr_right fun _ => ?_
    constructor
    · intro hx
      funext i
      have := congrFun hx (e i)
      simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro hx
      funext k
      rw [← hx]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : (∃ y : Fin (Fintype.card n) → ℝ, (∀ j, (y ⬝ᵥ fun k => A (e.symm k) j) ≤ 0) ∧
      0 < y ⬝ᵥ fun k => b (e.symm k)) ↔ ∃ y : n → ℝ, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0 := by
    have hs : ∀ (y : n → ℝ) (c : n → ℝ),
        ((fun k => -y (e.symm k)) ⬝ᵥ fun k => c (e.symm k)) = -(y ⬝ᵥ c) := by
      intro y c
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]
      rw [e.symm.sum_comp fun i => y i * c i]
    have hs' : ∀ (y : Fin (Fintype.card n) → ℝ) (c : n → ℝ),
        (y ⬝ᵥ fun k => c (e.symm k)) = -((fun i => -y (e i)) ⬝ᵥ c) := by
      intro y c
      rw [← hs]
      simp
    constructor
    · rintro ⟨y, hy, hb⟩
      refine ⟨fun i => -y (e i), fun j => ?_, ?_⟩
      · exact neg_nonpos.1 ((hs' y fun i => A i j).symm.trans_le (hy j))
      · exact neg_pos.1 (hb.trans_eq (hs' y b))
    · rintro ⟨y, hy, hb⟩
      refine ⟨fun k => -y (e.symm k), fun j => ?_, ?_⟩
      · rw [hs _ fun i => A i j]
        exact neg_nonpos.2 (hy j)
      · rw [hs]
        exact neg_pos.2 hb
  rw [h1, h2] at h
  exact xor_iff_iff_not.2 h

/-- **The alternative for equations and inequalities with right-hand sides.** For linear functions
`e j`, `g j` on `ℝ^K`, either the system `e j x = d j`, `g j x ≥ c j` has a solution, or there are
multipliers `ρ` of any sign and `lam ≥ 0` for which the combination of the left-hand sides vanishes
identically and the combination of the right-hand sides is positive. -/
theorem affine_alternative {K E G : Type*} [Finite K] [Fintype E] [Fintype G]
    {e : E → (K → ℝ) → ℝ} (he : ∀ j, IsLinearMap ℝ (e j)) (d : E → ℝ)
    {g : G → (K → ℝ) → ℝ} (hg : ∀ j, IsLinearMap ℝ (g j)) (c : G → ℝ) :
    (∃ x, (∀ j, e j x = d j) ∧ ∀ j, c j ≤ g j x) ∨
      ∃ (ρ : E → ℝ) (lam : G → ℝ), (∀ j, 0 ≤ lam j) ∧
        (∀ x, ∑ j, ρ j * e j x + ∑ j, lam j * g j x = 0) ∧
        0 < ∑ j, ρ j * d j + ∑ j, lam j * c j := by
  classical
  have := Fintype.ofFinite K
  let δ : K → K → ℝ := fun k => Pi.single k 1
  have hlin : ∀ {f : (K → ℝ) → ℝ}, IsLinearMap ℝ f → ∀ x, f x = ∑ k, x k * f (δ k) := by
    intro f hf x
    have h1 := (hf.mk' f).pi_apply_eq_sum_univ x
    have h2 : ∀ k, (fun j => if k = j then (1 : ℝ) else 0) = δ k := fun k => by
      funext j; simp [δ, Pi.single_apply, eq_comm]
    simp only [IsLinearMap.mk'_apply, smul_eq_mul, h2] at h1
    exact h1
  let A : Matrix (Option K) (E ⊕ E ⊕ G) ℝ := fun r j =>
    match r, j with
    | some k, Sum.inl j => e j (δ k)
    | some k, Sum.inr (Sum.inl j) => -e j (δ k)
    | some k, Sum.inr (Sum.inr j) => g j (δ k)
    | none, Sum.inl j => -d j
    | none, Sum.inr (Sum.inl j) => d j
    | none, Sum.inr (Sum.inr j) => -c j
  let b : Option K → ℝ := fun r => match r with
    | some _ => 0
    | none => -1
  rcases Xor.or (proposition_6_5 A b) with ⟨x, hx, hxb⟩ | ⟨y, hy, hyb⟩
  · refine Or.inr ⟨fun j => x (Sum.inl j) - x (Sum.inr (Sum.inl j)),
      fun j => x (Sum.inr (Sum.inr j)), fun j => hx _, fun z => ?_, ?_⟩
    · have hk : ∀ k, ∑ j, (x (Sum.inl j) - x (Sum.inr (Sum.inl j))) * e j (δ k) +
          ∑ j, x (Sum.inr (Sum.inr j)) * g j (δ k) = 0 := by
        intro k
        have := congrFun hxb (some k)
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b, neg_mul,
          Finset.sum_neg_distrib] at this
        simp only [sub_mul, Finset.sum_sub_distrib]
        simp only [mul_comm (x _)]
        linarith
      have h1 : ∑ j, (x (Sum.inl j) - x (Sum.inr (Sum.inl j))) * e j z =
          ∑ k, z k * ∑ j, (x (Sum.inl j) - x (Sum.inr (Sum.inl j))) * e j (δ k) := by
        simp only [hlin (he _) z, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j, x (Sum.inr (Sum.inr j)) * g j z =
          ∑ k, z k * ∑ j, x (Sum.inr (Sum.inr j)) * g j (δ k) := by
        simp only [hlin (hg _) z, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ => by rw [← mul_add, hk, mul_zero]
    · have := congrFun hxb none
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b, neg_mul,
        Finset.sum_neg_distrib] at this
      simp only [sub_mul, Finset.sum_sub_distrib]
      simp only [mul_comm (x _)]
      linarith
  · have hs : 0 < y none := by
      simp only [dotProduct, Fintype.sum_option, b, mul_zero, Finset.sum_const_zero] at hyb
      linarith
    have hyA : ∀ j, 0 ≤ y none * A none j + ∑ k, y (some k) * A (some k) j := by
      intro j
      have := hy j
      simpa only [vecMul, dotProduct, Fintype.sum_option, Pi.zero_apply] using this
    have hdiv : ∀ {f : (K → ℝ) → ℝ}, IsLinearMap ℝ f →
        f (fun k => y (some k) / y none) = (∑ k, y (some k) * f (δ k)) / y none := by
      intro f hf
      rw [hlin hf, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine Or.inl ⟨fun k => y (some k) / y none, fun j => ?_, fun j => ?_⟩
    · have h1 := hyA (Sum.inl j)
      have h2 := hyA (Sum.inr (Sum.inl j))
      simp only [A, mul_neg, Finset.sum_neg_distrib] at h1 h2
      rw [hdiv (he j), div_eq_iff hs.ne']
      linarith
    · have h1 := hyA (Sum.inr (Sum.inr j))
      simp only [A, mul_neg] at h1
      rw [hdiv (hg j), le_div_iff₀ hs]
      linarith

end Borgers.BayesianDesign
