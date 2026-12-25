/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.WeakRationalization
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Fin

/-!
# State-contingent consumption: definitions

Chambers and Echenique, *Revealed Preference Theory*, Sections 8.1.3 and 8.2.2 (pp. 116-123):
datasets of state-contingent consumption, expected utility rationalization with a known and with an
unknown probability measure, risk-neutral prices, balanced sequences, and the axioms SAREU and
SARSEU.

A dataset is a dataset of Chapter 3 whose goods are the states and whose bundles are nonnegative.
A utility function `u : ℝ₊ → ℝ` is a function on `ℝ` of which only the values on `[0, ∞)` matter.
A sequence of pairs of observed quantities is a sequence of pairs of indices
`((k, ω), (k', ω'))`, because the axioms count indices and not quantities.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

/-- The set `Δ(X)` of probability distributions over a finite set `X`, p. 114. -/
def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) := {μ | (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1}

/-- A dataset of state-contingent consumption (Chambers-Echenique, p. 117): bundles in `ℝ₊^Ω`
bought at strictly positive prices. -/
abbrev StateDataset (κ Ω : Type*) := Dataset κ {x : Ω → ℝ | 0 ≤ x}

/-- The utility functions over money of Section 8.1.3, p. 116: strictly increasing and concave
on `ℝ₊`. -/
structure IsRiskAverseUtility (u : ℝ → ℝ) : Prop where
  strictMono : StrictMonoOn u (Set.Ici 0)
  concave : ConcaveOn ℝ (Set.Ici 0) u

/-- Risk neutrality is an instance. -/
theorem isRiskAverseUtility_id : IsRiskAverseUtility fun z => z :=
  ⟨fun _ _ _ _ h => h, concaveOn_id (convex_Ici 0)⟩

variable {κ Ω : Type*}

/-- Expected utility `U(x) = ∑ μ_ω u(x_ω)`, p. 116. -/
def expectedUtility [Fintype Ω] (μ : Ω → ℝ) (u : ℝ → ℝ) (x : Ω → ℝ) : ℝ := ∑ ω, μ ω * u (x ω)

/-- `u` **weakly expected-utility rationalizes** the dataset for the probability measure `μ`
(p. 117). -/
def EURationalizes [Fintype Ω] (μ : Ω → ℝ) (u : ℝ → ℝ) (D : StateDataset κ Ω) : Prop :=
  IsRiskAverseUtility u ∧ D.UtilityRationalizes (expectedUtility μ u)

/-- The dataset is **weakly SEU rationalizable** (p. 122): some probability measure and some
utility function rationalize it. States of probability zero are allowed. -/
def SEURationalizable [Fintype Ω] (D : StateDataset κ Ω) : Prop :=
  ∃ μ ∈ probSimplex Ω, ∃ u, EURationalizes μ u D

/-- **Risk-neutral prices** `ρ_ω^k = p_ω^k / μ_ω`, p. 117. -/
noncomputable def riskNeutral (μ : Ω → ℝ) (D : StateDataset κ Ω) (k : κ) (ω : Ω) : ℝ :=
  D.p k ω / μ ω

/-- A sequence of pairs is **balanced** (p. 118): every observation is as often on the left as on
the right. -/
def Balanced {n : ℕ} (s : Fin n → (κ × Ω) × (κ × Ω)) : Prop :=
  ∀ k, Nat.card {i // (s i).1.1 = k} = Nat.card {i // (s i).2.1 = k}

/-- A sequence of pairs is **doubly balanced** (p. 122): it is balanced, and every state is as often
on the left as on the right. -/
def DoublyBalanced {n : ℕ} (s : Fin n → (κ × Ω) × (κ × Ω)) : Prop :=
  Balanced s ∧ ∀ ω, Nat.card {i // (s i).1.2 = ω} = Nat.card {i // (s i).2.2 = ω}

/-- In every pair consumption is larger on the left, p. 118. -/
def Descending (D : StateDataset κ Ω) {n : ℕ} (s : Fin n → (κ × Ω) × (κ × Ω)) : Prop :=
  ∀ i, D.x (s i).2.1 (s i).2.2 < D.x (s i).1.1 (s i).1.2

/-- The **Strong Axiom of Revealed Objective Expected Utility** (p. 118). -/
def SAREU (μ : Ω → ℝ) (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : Fin n → (κ × Ω) × (κ × Ω)), Balanced s → Descending D s →
    ∏ i, riskNeutral μ D (s i).1.1 (s i).1.2 / riskNeutral μ D (s i).2.1 (s i).2.2 ≤ 1

/-- The **Strong Axiom of Revealed Subjective Expected Utility** (pp. 122-123), for doubly balanced
sequences. The book's text omits this restriction, see `SARSEUPrinted`. -/
def SARSEU (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : Fin n → (κ × Ω) × (κ × Ω)), DoublyBalanced s → Descending D s →
    ∏ i, D.p (s i).1.1 (s i).1.2 / D.p (s i).2.1 (s i).2.2 ≤ 1

/-- SARSEU as printed on pp. 122-123, for all sequences, balanced or not. -/
def SARSEUPrinted (D : StateDataset κ Ω) : Prop :=
  ∀ (n : ℕ) (s : Fin n → (κ × Ω) × (κ × Ω)), Descending D s →
    ∏ i, D.p (s i).1.1 (s i).1.2 / D.p (s i).2.1 (s i).2.2 ≤ 1

/-- Two finite sequences in which every value occurs equally often have the same sums. -/
theorem sum_eq_of_card_eq {α : Type*} {n : ℕ} {a b : Fin n → α}
    (h : ∀ k, Nat.card {i // a i = k} = Nat.card {i // b i = k}) (f : α → ℝ) :
    ∑ i, f (a i) = ∑ i, f (b i) := by
  classical
  have hm : Finset.univ.val.map a = Finset.univ.val.map b := by
    ext k
    have key : ∀ c : Fin n → α,
        (Finset.univ.val.map c).count k = Nat.card {i // c i = k} := by
      intro c
      rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_def,
        Finset.filter_val]
      simp only [eq_comm]
    rw [key, key, h k]
  have h2 := congrArg (fun m => (Multiset.map f m).sum) hm
  simp only [Multiset.map_map] at h2
  exact h2

/-- The number of occurrences of a value as a sum of indicators. -/
theorem card_eq_sum_indicator {α : Type*} [DecidableEq α] {n : ℕ} (a : Fin n → α) (k : α) :
    (Nat.card {i // a i = k} : ℝ) = ∑ i, if a i = k then (1 : ℝ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- A product of ratios of positive numbers is at most one iff the sum of the logarithms of the
numerators is at most that of the denominators. -/
theorem prod_div_le_one_iff {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    ∏ i, a i / b i ≤ 1 ↔ ∑ i, Real.log (a i) ≤ ∑ i, Real.log (b i) := by
  rw [← Real.log_nonpos_iff (Finset.prod_nonneg fun i _ => (div_pos (ha i) (hb i)).le),
    Real.log_prod fun i _ => (div_pos (ha i) (hb i)).ne']
  simp only [fun i => Real.log_div (ha i).ne' (hb i).ne', Finset.sum_sub_distrib, sub_nonpos]

/-- Replacing two entries of a vector changes a separable sum in these two places only. -/
theorem sum_two_change [Fintype Ω] {ω ω' : Ω} (hne : ω ≠ ω') (F : Ω → ℝ → ℝ) {x y : Ω → ℝ}
    (h : ∀ i, i ≠ ω → i ≠ ω' → y i = x i) :
    ∑ i, F i (y i) - ∑ i, F i (x i) = (F ω (y ω) - F ω (x ω)) + (F ω' (y ω') - F ω' (x ω')) := by
  rw [← Finset.sum_sub_distrib]
  exact Fintype.sum_eq_add ω ω' hne fun i hi => by rw [h i hi.1 hi.2, sub_self]

/-- A vector with two new entries. -/
theorem exists_two_change {ω ω' : Ω} (hne : ω ≠ ω') (x : Ω → ℝ) (a b : ℝ) :
    ∃ y : Ω → ℝ, y ω = a ∧ y ω' = b ∧ ∀ i, i ≠ ω → i ≠ ω' → y i = x i := by
  classical
  refine ⟨Function.update (Function.update x ω a) ω' b, ?_, ?_, fun i h1 h2 => ?_⟩
  · rw [Function.update_of_ne hne, Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne h2, Function.update_of_ne h1]

end CE.Uncertainty
