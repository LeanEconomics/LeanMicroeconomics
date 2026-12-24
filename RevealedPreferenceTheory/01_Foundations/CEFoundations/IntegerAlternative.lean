/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# Theorems of the alternative with rational data and integer certificates

Chambers and Echenique, *Revealed Preference Theory*, §1.5, pp. 12-13: Lemma 1.13 (Integer-Real
Farkas).

The data are rational and the unknowns lie in an ordered field `K`, for instance `ℝ`. A system is
then solvable in `K` iff no certificate with natural-number multipliers for the inequalities and
integer multipliers for the equations exists. The certificate does not mention `K`, so solvability
over `ℝ` and over `ℚ` are the same thing (`rational_solution_iff`, `rational_solution_affine_iff`).
-/

namespace CE.Foundations

variable {ι ι' ι'' κ τ : Type*} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype κ] [Fintype τ]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype τ] in
/-- Finitely many rational numbers have a common denominator. -/
theorem exists_int_scaling [Finite τ] (z : τ → ℚ) :
    ∃ (N : ℕ) (m : τ → ℤ), 0 < N ∧ ∀ t, (m t : ℚ) = N * z t := by
  classical
  cases nonempty_fintype τ
  refine ⟨∏ t, (z t).den, fun t => (z t).num * ∏ s ∈ Finset.univ.erase t, ((z s).den : ℤ),
    Finset.prod_pos fun t _ => (z t).den_pos, fun t => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun t => (z t).den) (Finset.mem_univ t)]
  push_cast
  rw [← Rat.mul_den_eq_num (z t)]
  ring

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- Scaling by a common denominator, for a certificate with two families of nonnegative multipliers
and one of unrestricted ones. -/
theorem exists_int_certificate [Finite ι] [Finite ι'] [Finite ι''] {η : ι → ℚ} {μ : ι' → ℚ}
    (ν : ι'' → ℚ) (hη : ∀ i, 0 ≤ η i) (hμ : ∀ j, 0 ≤ μ j) :
    ∃ (N : ℕ) (η' : ι → ℕ) (μ' : ι' → ℕ) (ν' : ι'' → ℤ), 0 < N ∧ (∀ i, (η' i : ℚ) = N * η i) ∧
      (∀ j, (μ' j : ℚ) = N * μ j) ∧ ∀ l, (ν' l : ℚ) = N * ν l := by
  obtain ⟨N, m, hN, hm⟩ := exists_int_scaling (Sum.elim η (Sum.elim μ ν))
  have key : ∀ (t : ι ⊕ ι' ⊕ ι'') (q : ℚ), 0 ≤ q → (m t : ℚ) = N * q →
      (((m t).toNat : ℕ) : ℚ) = N * q := by
    intro t q hq h
    have h0 : 0 ≤ m t := by
      have : (0 : ℚ) ≤ m t := h ▸ mul_nonneg (Nat.cast_nonneg N) hq
      exact_mod_cast this
    rw [← h]
    exact_mod_cast Int.toNat_of_nonneg h0
  exact ⟨N, fun i => (m (Sum.inl i)).toNat, fun j => (m (Sum.inr (Sum.inl j))).toNat,
    fun l => m (Sum.inr (Sum.inr l)), hN, fun i => key _ _ (hη i) (hm (Sum.inl i)),
    fun j => key _ _ (hμ j) (hm (Sum.inr (Sum.inl j))), fun l => hm (Sum.inr (Sum.inr l))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inner products of rational vectors are preserved by the embedding of `ℚ` into `K`. -/
theorem cast_dotProduct [CharZero K] (v θ : κ → ℚ) :
    (fun k => (v k : K)) ⬝ᵥ (fun k => (θ k : K)) = ((v ⬝ᵥ θ : ℚ) : K) := by
  simp [dotProduct]

/-- **Alternative with rational data and integer certificates**, homogeneous form: `A θ ≫ 0`,
`B θ ≥ 0`, `C θ = 0` with rational rows has a solution in the ordered field `K` iff there are no
natural `η ≠ 0`, `μ` and integers `ν` with `η A + μ B + ν C = 0`. -/
theorem integer_alternative (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) :
    (∃ θ : κ → K, (∀ i, 0 < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, 0 ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧ ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = 0) ↔
      ¬ ∃ (η : ι → ℕ) (μ : ι' → ℕ) (ν : ι'' → ℤ), (∃ i, 0 < η i) ∧
        ∀ k, ∑ i, (η i : ℚ) * A i k + ∑ j, (μ j : ℚ) * B j k + ∑ l, (ν l : ℚ) * C l k = 0 := by
  constructor
  · rintro h ⟨η, μ, ν, ⟨i, hi⟩, h0⟩
    refine (motzkin_alternative _ _ _).1 h ⟨fun i => (η i : K), fun j => (μ j : K),
      fun l => (ν l : K), fun i => Nat.cast_nonneg _, fun j => Nat.cast_nonneg _,
      ⟨i, Nat.cast_pos.2 hi⟩, fun k => ?_⟩
    have := congrArg (Rat.cast : ℚ → K) (h0 k)
    push_cast at this
    exact this
  · intro h
    by_contra hn
    have key := (motzkin_alternative A B C).not.1 (by
      rintro ⟨θ, hA, hB, hC⟩
      refine hn ⟨fun k => (θ k : K), fun i => ?_, fun j => ?_, fun l => ?_⟩
      · rw [cast_dotProduct]
        exact_mod_cast hA i
      · rw [cast_dotProduct]
        exact_mod_cast hB j
      · rw [cast_dotProduct]
        exact_mod_cast hC l)
    rw [not_not] at key
    obtain ⟨η, μ, ν, hη, hμ, ⟨i, hi⟩, h0⟩ := key
    obtain ⟨N, η', μ', ν', hN, h1, h2, h3⟩ := exists_int_certificate ν hη hμ
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    refine h ⟨η', μ', ν', ⟨i, ?_⟩, fun k => ?_⟩
    · have : (0 : ℚ) < η' i := h1 i ▸ mul_pos hN' hi
      exact_mod_cast this
    · simp only [h1, h2, h3, mul_assoc, ← Finset.mul_sum, ← mul_add, h0 k, mul_zero]

/-- **Alternative with rational data and integer certificates**, with constants on the right-hand
side: `A θ ≫ a`, `B θ ≥ b`, `C θ = c`. -/
theorem integer_affine (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) (a : ι → ℚ) (b : ι' → ℚ) (c : ι'' → ℚ) :
    (∃ θ : κ → K, (∀ i, (a i : K) < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, (b j : K) ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧
        ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = (c l : K)) ↔
      ¬ ∃ (η : ι → ℕ) (μ : ι' → ℕ) (ν : ι'' → ℤ),
        (∀ k, ∑ i, (η i : ℚ) * A i k + ∑ j, (μ j : ℚ) * B j k + ∑ l, (ν l : ℚ) * C l k = 0) ∧
        (0 < ∑ i, (η i : ℚ) * a i + ∑ j, (μ j : ℚ) * b j + ∑ l, (ν l : ℚ) * c l ∨
          (∃ i, 0 < η i) ∧
            0 ≤ ∑ i, (η i : ℚ) * a i + ∑ j, (μ j : ℚ) * b j + ∑ l, (ν l : ℚ) * c l) := by
  constructor
  · rintro h ⟨η, μ, ν, h0, hs⟩
    refine (motzkin_affine _ _ _ _ _ _).1 h ⟨fun i => (η i : K), fun j => (μ j : K),
      fun l => (ν l : K), fun i => Nat.cast_nonneg _, fun j => Nat.cast_nonneg _,
      fun k => ?_, ?_⟩
    · have := congrArg (Rat.cast : ℚ → K) (h0 k)
      push_cast at this
      exact this
    · rcases hs with hs | ⟨⟨i, hi⟩, hs⟩
      · have := (Rat.cast_pos (K := K)).2 hs
        push_cast at this
        exact Or.inl this
      · have := (Rat.cast_nonneg (K := K)).2 hs
        push_cast at this
        exact Or.inr ⟨⟨i, Nat.cast_pos.2 hi⟩, this⟩
  · intro h
    by_contra hn
    have key := (motzkin_affine A B C a b c).not.1 (by
      rintro ⟨θ, hA, hB, hC⟩
      refine hn ⟨fun k => (θ k : K), fun i => ?_, fun j => ?_, fun l => ?_⟩
      · rw [cast_dotProduct]
        exact_mod_cast hA i
      · rw [cast_dotProduct]
        exact_mod_cast hB j
      · rw [cast_dotProduct]
        exact_mod_cast hC l)
    rw [not_not] at key
    obtain ⟨η, μ, ν, hη, hμ, h0, hs⟩ := key
    obtain ⟨N, η', μ', ν', hN, h1, h2, h3⟩ := exists_int_certificate ν hη hμ
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    refine h ⟨η', μ', ν', fun k => ?_, ?_⟩
    · simp only [h1, h2, h3, mul_assoc, ← Finset.mul_sum, ← mul_add, h0 k, mul_zero]
    · simp only [h1, h2, h3, mul_assoc, ← Finset.mul_sum, ← mul_add]
      rcases hs with hs | ⟨⟨i, hi⟩, hs⟩
      · exact Or.inl (mul_pos hN' hs)
      · refine Or.inr ⟨⟨i, ?_⟩, mul_nonneg hN'.le hs⟩
        have : (0 : ℚ) < η' i := h1 i ▸ mul_pos hN' hi
        exact_mod_cast this

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- A homogeneous system with rational coefficients is solvable over `K`, for instance over `ℝ`, iff
it is solvable over `ℚ`. -/
theorem rational_solution_iff [Finite ι] [Finite ι'] [Finite ι'']
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) :
    (∃ θ : κ → K, (∀ i, 0 < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, 0 ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧ ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = 0) ↔
      ∃ θ : κ → ℚ, (∀ i, 0 < A i ⬝ᵥ θ) ∧ (∀ j, 0 ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = 0 := by
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  cases nonempty_fintype ι''
  rw [integer_alternative K A B C, ← integer_alternative ℚ A B C]
  simp only [Rat.cast_id]

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- A system with rational coefficients and constants is solvable over `K`, for instance over `ℝ`,
iff it is solvable over `ℚ`. -/
theorem rational_solution_affine_iff [Finite ι] [Finite ι'] [Finite ι'']
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ)
    (a : ι → ℚ) (b : ι' → ℚ) (c : ι'' → ℚ) :
    (∃ θ : κ → K, (∀ i, (a i : K) < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, (b j : K) ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧
        ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = (c l : K)) ↔
      ∃ θ : κ → ℚ, (∀ i, a i < A i ⬝ᵥ θ) ∧ (∀ j, b j ≤ B j ⬝ᵥ θ) ∧ ∀ l, C l ⬝ᵥ θ = c l := by
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  cases nonempty_fintype ι''
  rw [integer_affine K A B C a b c, ← integer_affine ℚ A B C a b c]
  simp only [Rat.cast_id]

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- A homogeneous system with rational coefficients that is solvable over `K` has a solution in
integers. -/
theorem integer_solution_iff [Finite ι] [Finite ι'] [Finite ι'']
    (A : ι → κ → ℚ) (B : ι' → κ → ℚ) (C : ι'' → κ → ℚ) :
    (∃ θ : κ → K, (∀ i, 0 < (fun k => (A i k : K)) ⬝ᵥ θ) ∧
      (∀ j, 0 ≤ (fun k => (B j k : K)) ⬝ᵥ θ) ∧ ∀ l, (fun k => (C l k : K)) ⬝ᵥ θ = 0) ↔
      ∃ θ : κ → ℤ, (∀ i, 0 < A i ⬝ᵥ fun k => (θ k : ℚ)) ∧ (∀ j, 0 ≤ B j ⬝ᵥ fun k => (θ k : ℚ)) ∧
        ∀ l, C l ⬝ᵥ (fun k => (θ k : ℚ)) = 0 := by
  rw [rational_solution_iff]
  constructor
  · rintro ⟨θ, hA, hB, hC⟩
    obtain ⟨N, m, hN, hm⟩ := exists_int_scaling θ
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    have he : (fun k => (m k : ℚ)) = (N : ℚ) • θ := funext fun k => by simp [hm k]
    refine ⟨m, fun i => ?_, fun j => ?_, fun l => ?_⟩
    · rw [he, dotProduct_smul, smul_eq_mul]
      exact mul_pos hN' (hA i)
    · rw [he, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hN'.le (hB j)
    · rw [he, dotProduct_smul, hC l, smul_zero]
  · rintro ⟨θ, h⟩
    exact ⟨fun k => (θ k : ℚ), h⟩

/-- **Integer-Real Farkas** for one family of rational rows, the strict ones being marked by a
predicate. -/
theorem integer_marked (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : ι → κ → ℚ) (s : ι → Prop) :
    (∃ θ : κ → K, (∀ i, ¬ s i → 0 ≤ (fun k => (B i k : K)) ⬝ᵥ θ) ∧
      ∀ i, s i → 0 < (fun k => (B i k : K)) ⬝ᵥ θ) ↔
      ¬ ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ ∃ i, s i ∧ 0 < z i := by
  constructor
  · rintro h ⟨z, h0, i, hsi, hi⟩
    refine (motzkin_marked _ s).1 h ⟨fun i => (z i : K), fun i => Nat.cast_nonneg _, fun k => ?_,
      i, hsi, Nat.cast_pos.2 hi⟩
    have := congrArg (Rat.cast : ℚ → K) (h0 k)
    push_cast at this
    exact this
  · intro h
    by_contra hn
    have key := (motzkin_marked B s).not.1 (by
      rintro ⟨θ, h1, h2⟩
      refine hn ⟨fun k => (θ k : K), fun i hi => ?_, fun i hi => ?_⟩
      · rw [cast_dotProduct]
        exact_mod_cast h1 i hi
      · rw [cast_dotProduct]
        exact_mod_cast h2 i hi)
    rw [not_not] at key
    obtain ⟨η, hη, h0, i, hsi, hi⟩ := key
    obtain ⟨N, z, _, _, hN, h1, -, -⟩ := exists_int_certificate (ι' := Empty) (ι'' := Empty)
      (μ := fun l => l.elim) (fun l => l.elim) hη fun l => l.elim
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    refine h ⟨z, fun k => ?_, i, hsi, ?_⟩
    · simp only [h1, mul_assoc, ← Finset.mul_sum, h0 k, mul_zero]
    · have : (0 : ℚ) < z i := h1 i ▸ mul_pos hN' hi
      exact_mod_cast this

/-- **Lemma 1.13**, Integer-Real Farkas (Chambers-Echenique, p. 12). For rational vectors
`A 1, …, A M`, exactly one of the following holds: (I) some real `y` has `A i · y ≥ 0` for `i ≤ L`
and `A i · y > 0` for `i > L`; (II) some integer `z ≥ 0` has `∑ z i A i = 0` and
`∑_{i > L} z i > 0`. -/
theorem lemma_1_13 {M n : ℕ} (L : ℕ) (A : Fin M → Fin n → ℚ) :
    Xor (∃ y : Fin n → ℝ, (∀ i, i.val < L → 0 ≤ (fun k => (A i k : ℝ)) ⬝ᵥ y) ∧
        ∀ i, L ≤ i.val → 0 < (fun k => (A i k : ℝ)) ⬝ᵥ y)
      (∃ z : Fin M → ℤ, (∀ i, 0 ≤ z i) ∧ (∀ k, ∑ i, (z i : ℚ) * A i k = 0) ∧
        0 < ∑ i with L ≤ i.val, z i) := by
  have h := integer_marked ℝ A fun i => L ≤ i.val
  simp only [not_le] at h
  rw [xor_iff_iff_not, h]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨z, h0, i, hi, hz⟩
    refine ⟨fun i => (z i : ℤ), fun i => Int.natCast_nonneg _, fun k => by simpa using h0 k, ?_⟩
    exact Finset.sum_pos' (fun i _ => Int.natCast_nonneg _)
      ⟨i, by simpa using hi, by exact_mod_cast hz⟩
  · rintro ⟨z, hz, h0, hs⟩
    obtain ⟨i, hi, hzi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ.filter fun i => L ≤ i.val)
      (f := fun _ : Fin M => (0 : ℤ)) (g := z) (by simpa using hs)
    have hc : ∀ i, (((z i).toNat : ℕ) : ℚ) = z i := fun i => by
      exact_mod_cast Int.toNat_of_nonneg (hz i)
    refine ⟨fun i => (z i).toNat, fun k => ?_, i, by simpa using hi, by simpa using hzi⟩
    simp only [hc]
    exact h0 k

omit [Fintype κ] in
/-- The remark in the proof of Lemma 1.13 (pp. 12-13): condition (II) holds for some nonnegative
rational vector iff it holds for some nonnegative integer vector. -/
theorem claim_1_5_rational_iff_integer [Finite κ] (B : ι → κ → ℚ) (s : ι → Prop) :
    (∃ η : ι → ℚ, (∀ i, 0 ≤ η i) ∧ (∀ k, ∑ i, η i * B i k = 0) ∧ ∃ i, s i ∧ 0 < η i) ↔
      ∃ z : ι → ℕ, (∀ k, ∑ i, (z i : ℚ) * B i k = 0) ∧ ∃ i, s i ∧ 0 < z i := by
  cases nonempty_fintype κ
  have h1 := motzkin_marked B s
  have h2 := integer_marked ℚ B s
  simp only [Rat.cast_id] at h2
  exact not_iff_not.1 (h1.symm.trans h2)

/-- Lemma 1.13 at work: `x / 2 - y / 3 > 0` and `y - 3 x / 2 ≥ 0` have no real solution, and
`3 · (1/2, -1/3) + (-3/2, 1) = 0` is an integer certificate. -/
theorem integer_marked_instance (B : Fin 2 → Fin 2 → ℚ)
    (hB : B = ![![1 / 2, -1 / 3], ![-3 / 2, 1]]) :
    ¬ ∃ θ : Fin 2 → ℝ, (∀ i, i ≠ 0 → 0 ≤ (fun k => (B i k : ℝ)) ⬝ᵥ θ) ∧
      ∀ i, i = 0 → 0 < (fun k => (B i k : ℝ)) ⬝ᵥ θ := by
  subst hB
  rw [integer_marked ℝ, not_not]
  refine ⟨![3, 1], fun k => ?_, 0, rfl, by simp⟩
  fin_cases k <;> norm_num [Fin.sum_univ_two]

end CE.Foundations
