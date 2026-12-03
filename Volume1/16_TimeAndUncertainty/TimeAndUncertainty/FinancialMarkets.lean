/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Securities, trading restrictions, and attainable transfers

Kreps I, Definitions 16.6(e) and 16.7, pp. 404–406. Holdings are measured after
trading; dividends accrue to inherited holdings. `none` is the predecessor of the root.
The linear results apply to every finite tree and every pattern of trading restrictions.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The financial market data of §16.4: predecessor, trading times, prices and dividends. -/
structure Securities (N S : Type*) where
  predecessor : N → Option N
  trades : N → S → Prop
  price : N → S → ℝ
  dividend : N → S → ℝ

/-- Holdings carried into a node; there are no initial security endowments. -/
def inherited (A : Securities N S) (y : N → S → ℝ) (n : N) (s : S) : ℝ :=
  (A.predecessor n).elim 0 (fun m => y m s)

/-- Definition 16.6(e): holdings can change only where the security trades. -/
def Legitimate (A : Securities N S) (y : N → S → ℝ) : Prop :=
  ∀ n s, ¬ A.trades n s → y n s = inherited A y n s

/-- Zero holdings respect every trading restriction. -/
theorem legitimate_zero (A : Securities N S) : Legitimate A 0 := by
  intro n s _
  unfold inherited
  cases A.predecessor n <;> rfl

/-- Trading restrictions are preserved by portfolio addition. -/
theorem legitimate_add (A : Securities N S) {y z : N → S → ℝ}
    (hy : Legitimate A y) (hz : Legitimate A z) : Legitimate A (y + z) := by
  intro n s h
  simp only [Pi.add_apply, hy n s h, hz n s h, inherited]
  cases A.predecessor n <;> simp

/-- Trading restrictions are preserved by arbitrary scalar multiplication. -/
theorem legitimate_smul (A : Securities N S) (a : ℝ) {y : N → S → ℝ}
    (hy : Legitimate A y) : Legitimate A (a • y) := by
  intro n s h
  simp only [Pi.smul_apply, smul_eq_mul, hy n s h, inherited]
  cases A.predecessor n <;> simp

/-- The linear space of legitimate trading plans. -/
def tradingSpace (A : Securities N S) : Submodule ℝ (N → S → ℝ) where
  carrier := {y | Legitimate A y}
  zero_mem' := legitimate_zero A
  add_mem' := legitimate_add A
  smul_mem' := legitimate_smul A

variable [Fintype S]

/-- Definition 16.7(a): cash released by net sales and inherited dividends. -/
def transfer (A : Securities N S) (y : N → S → ℝ) (n : N) : ℝ :=
  ∑ s, (A.price n s * (inherited A y n s - y n s) +
    inherited A y n s * A.dividend n s)

/-- The cash-flow operator is linear, including at the root. -/
def transferLinear (A : Securities N S) : (N → S → ℝ) →ₗ[ℝ] (N → ℝ) where
  toFun := transfer A
  map_add' y z := by
    funext n
    simp only [transfer, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [inherited]
    cases A.predecessor n <;> simp <;> ring
  map_smul' a y := by
    funext n
    simp only [transfer, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [inherited]
    cases A.predecessor n <;> simp <;> ring

/-- **Proposition 16.8(a):** feasible wealth transfers form a linear subspace. -/
def transferSpace (A : Securities N S) : Submodule ℝ (N → ℝ) :=
  (tradingSpace A).map (transferLinear A)

/-- The subspace construction has exactly Definition 16.7(a)'s portfolio interpretation. -/
theorem mem_transferSpace (A : Securities N S) (x : N → ℝ) :
    x ∈ transferSpace A ↔ ∃ y, Legitimate A y ∧ transfer A y = x := Iff.rfl

/-- **Proposition 16.8(a)** in the book's explicit linear-combination form. -/
theorem proposition_16_8a (A : Securities N S) {x z : N → ℝ}
    (hx : x ∈ transferSpace A) (hz : z ∈ transferSpace A) (a b : ℝ) :
    a • x + b • z ∈ transferSpace A :=
  (transferSpace A).add_mem ((transferSpace A).smul_mem a hx)
    ((transferSpace A).smul_mem b hz)

/-- Definition 16.7(b): the only nonnegative attainable wealth transfer is zero. -/
def NoArbitrage (M : Submodule ℝ (N → ℝ)) : Prop :=
  ∀ x ∈ M, (∀ n, 0 ≤ x n) → x = 0

variable [Fintype N]

/-- The strictly positive state-price functionals annihilating the transfer space. -/
def PricingVectors (M : Submodule ℝ (N → ℝ)) : Set (N → ℝ) :=
  {π | (∀ n, 0 < π n) ∧ ∀ x ∈ M, π ⬝ᵥ x = 0}

/-- A strictly positive pricing vector rules out every arbitrage opportunity. -/
theorem noArbitrage_of_pricing {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) : NoArbitrage M := by
  intro x hx hnonneg
  have hz := hπ.2 x hx
  funext n
  have hterm : π n * x n = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hπ.1 i).le (hnonneg i))).mp hz
      n (Finset.mem_univ n)
  exact (mul_eq_zero.mp hterm).resolve_left (hπ.1 n).ne'

/-- Positive linear combinations of pricing vectors remain pricing vectors, Proposition 16.8(c). -/
theorem pricing_cone {M : Submodule ℝ (N → ℝ)} {π ρ : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hρ : ρ ∈ PricingVectors M) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : a • π + b • ρ ∈ PricingVectors M := by
  refine ⟨fun n => add_pos (mul_pos ha (hπ.1 n)) (mul_pos hb (hρ.1 n)), ?_⟩
  intro x hx
  simp [add_dotProduct, smul_dotProduct, hπ.2 x hx, hρ.2 x hx]

end Kreps.TimeAndUncertainty
