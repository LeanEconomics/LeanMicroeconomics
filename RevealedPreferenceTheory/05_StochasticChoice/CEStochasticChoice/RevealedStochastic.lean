/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.LinearAlternative
import CEStochasticChoice.Cylinders
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The axiom of revealed stochastic preference

Chambers and Echenique, *Revealed Preference Theory*, §7.1, pp. 97 and 101-103: Theorem 7.2 of
McFadden and Richter and of Falmagne, the steps (7.8)-(7.10) of its proof, Remark 7.5 on arbitrary
families of budgets, the finite system of linear inequalities that decides the axiom, and an example
of a regular system of choice probabilities that is not rationalizable.

All results on the axiom are proved for an arbitrary family `B` of budgets.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- The matrix `W` (p. 101): the entry for the pair `(A, x)` and the preference `π` is one if `x` is
best in `A`, and zero otherwise. Rows with `A ∉ B` or `x ∉ A` are zero. -/
noncomputable def choiceMatrix (B : Set (Finset X)) (r : Finset X × X) (ω : StrictUtility X) : ℝ :=
  if (r.1 ∈ B ∧ r.2 ∈ r.1) ∧ ∀ y ∈ r.1, ω y ≤ ω r.2 then 1 else 0

open Classical in
/-- The vector `p` (p. 102) of the observed choice probabilities, with zeros for `A ∉ B` or
`x ∉ A`. -/
noncomputable def choiceVector (B : Set (Finset X)) (P : Finset X → X → ℝ) (r : Finset X × X) : ℝ :=
  if r.1 ∈ B ∧ r.2 ∈ r.1 then P r.1 r.2 else 0

/-- **The finite linear system** `p = W · ν`, `ν ≥ 0`, `ν · (1, …, 1) = 1` (p. 102): it is solvable
iff the data are rationalizable. -/
theorem rationalizes_iff_linear_system (B : Set (Finset X)) (P : Finset X → X → ℝ)
    (ν : StrictUtility X → ℝ) :
    Rationalizes B P ν ↔ (∀ ω, 0 ≤ ν ω) ∧ ν ⬝ᵥ (fun _ => 1) = 1 ∧
      ∀ r, choiceMatrix B r ⬝ᵥ ν = choiceVector B P r := by
  have h1 : ν ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ ω, ν ω := by simp [dotProduct]
  have h2 : ∀ A ∈ B, ∀ x ∈ A, choiceMatrix B (A, x) ⬝ᵥ ν =
      ∑ ω : StrictUtility X with ∀ y ∈ A, ω y ≤ ω x, ν ω := by
    intro A hA x hx
    simp only [dotProduct, choiceMatrix, hA, hx, true_and, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
  rw [Rationalizes, IsPreferenceDistribution, h1, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h A hA x hx => ?_⟩
  · rintro h ⟨A, x⟩
    by_cases hr : A ∈ B ∧ x ∈ A
    · rw [h2 A hr.1 x hr.2, choiceVector, ite_eq_left hr, h A hr.1 x hr.2]
    · rw [choiceVector, ite_eq_right hr]
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [choiceMatrix, ite_eq_right fun h => hr h.1, zero_mul]
  · rw [← h2 A hA x hx, h (A, x), choiceVector, ite_eq_left ⟨hA, hx⟩]

/-- **Equations (7.8)-(7.9)** (p. 102): by Farkas' lemma the data are not rationalizable iff there
are a vector `η` and a scalar `θ` with `η · W + θ (1, …, 1) ≤ 0` and `η · p + θ > 0`. -/
theorem equation_7_8_7_9 {B : Set (Finset X)} (D : BudgetData X B) :
    ¬ D.Rationalizable ↔ ∃ (η : Finset X × X → ℝ) (θ : ℝ),
      (∀ ω, ∑ r, η r * choiceMatrix B r ω + θ ≤ 0) ∧
        0 < ∑ r, η r * choiceVector B D.P r + θ := by
  have h := CE.Foundations.farkas_equations (K := ℝ)
    (fun (i : (Finset X × X) ⊕ Unit) (ω : StrictUtility X) =>
      Sum.elim (fun r => choiceMatrix B r ω) (fun _ => 1) i)
    (Sum.elim (choiceVector B D.P) fun _ => 1)
  have h1 : D.Rationalizable ↔ ∃ ν : StrictUtility X → ℝ, (∀ ω, 0 ≤ ν ω) ∧
      ∀ i : (Finset X × X) ⊕ Unit, (fun ω => Sum.elim (fun r => choiceMatrix B r ω)
        (fun _ => (1 : ℝ)) i) ⬝ᵥ ν = Sum.elim (choiceVector B D.P) (fun _ => 1) i := by
    refine exists_congr fun ν => ?_
    rw [rationalizes_iff_linear_system, Sum.forall]
    refine and_congr_right fun _ => ?_
    rw [and_comm]
    refine and_congr Iff.rfl ⟨fun h _ => ?_, fun h => ?_⟩
    · rw [dotProduct_comm]
      exact h
    · rw [dotProduct_comm]
      exact h ()
  rw [h1, h]
  push Not
  constructor
  · rintro ⟨y, hy, hlt⟩
    refine ⟨fun r => -y (Sum.inl r), -y (Sum.inr ()), fun ω => ?_, ?_⟩
    · have := hy ω
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one] at this
      simp only [neg_mul, Finset.sum_neg_distrib]
      change 0 ≤ _ + y (Sum.inr ()) at this
      linarith
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one] at hlt
      simp only [neg_mul, Finset.sum_neg_distrib]
      change _ + y (Sum.inr ()) < 0 at hlt
      linarith
  · rintro ⟨η, θ, hη, hpos⟩
    refine ⟨Sum.elim (fun r => -η r) fun _ => -θ, fun ω => ?_, ?_⟩
    · have := hη ω
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one, neg_mul, Finset.sum_neg_distrib]
      linarith
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
        Finset.sum_singleton, mul_one, neg_mul, Finset.sum_neg_distrib]
      linarith

/-- **Equation (7.10)** (pp. 102-103): a scalar `θ` that solves (7.8)-(7.9) together with `η` exists
iff `η · W^π < η · p` for every `π`; one may take `θ = - max_π η · W^π`. -/
theorem equation_7_10 (B : Set (Finset X)) (P : Finset X → X → ℝ) (η : Finset X × X → ℝ) :
    (∃ θ : ℝ, (∀ ω, ∑ r, η r * choiceMatrix B r ω + θ ≤ 0) ∧
        0 < ∑ r, η r * choiceVector B P r + θ) ↔
      ∀ ω, ∑ r, η r * choiceMatrix B r ω < ∑ r, η r * choiceVector B P r := by
  constructor
  · rintro ⟨θ, h1, h2⟩ ω
    linarith [h1 ω]
  · intro h
    obtain ⟨ρ, -, hρ⟩ := Finset.univ.exists_max_image
      (fun ω : StrictUtility X => ∑ r, η r * choiceMatrix B r ω)
      (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
    exact ⟨-∑ r, η r * choiceMatrix B r ρ, fun ω => by linarith [hρ ω (Finset.mem_univ _)],
      by linarith [h ρ]⟩

open Classical in
/-- Adding a constant `c A` to all weights of the budget `A` adds the same number to both sides of
(7.10), since the indicators and the probabilities both sum to one over `A` (p. 103). -/
theorem sum_add_budget_constant {B : Set (Finset X)} (D : BudgetData X B) (η : Finset X × X → ℝ)
    (c : Finset X → ℝ) (ω : StrictUtility X) :
    ∑ r : Finset X × X, (η r + c r.1) * choiceMatrix B r ω = ∑ r, η r * choiceMatrix B r ω +
        ∑ A : Finset X, (if A ∈ B ∧ A.Nonempty then c A else 0) ∧
      ∑ r : Finset X × X, (η r + c r.1) * choiceVector B D.P r = ∑ r, η r * choiceVector B D.P r +
        ∑ A : Finset X, (if A ∈ B ∧ A.Nonempty then c A else 0) := by
  have key : ∀ f : Finset X × X → ℝ,
      (∀ A, ∑ x, f (A, x) = if A ∈ B ∧ A.Nonempty then 1 else 0) →
      ∑ r : Finset X × X, (η r + c r.1) * f r = ∑ r, η r * f r +
        ∑ A : Finset X, (if A ∈ B ∧ A.Nonempty then c A else 0) := by
    intro f hf
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [← Finset.mul_sum, hf A, mul_ite, mul_one, mul_zero]
  constructor
  · refine key (fun r => choiceMatrix B r ω) fun A => ?_
    split_ifs with hA
    · rw [← sum_best_indicator ω hA.2, ← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (· ∈ A)]
      have h0 : ∑ x with x ∉ A, choiceMatrix B (A, x) ω = 0 := Finset.sum_eq_zero fun x hx =>
        ite_eq_right fun h => (Finset.mem_filter.1 hx).2 h.1.2
      rw [h0, add_zero, Finset.filter_univ_mem, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [choiceMatrix, hA.1, hx]
    · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hA ⟨h.1.1, x, h.1.2⟩
  · refine key (choiceVector B D.P) fun A => ?_
    split_ifs with hA
    · rw [← D.sum_eq_one A hA.1 hA.2]
      simp only [choiceVector, hA.1, true_and]
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hA ⟨h.1, x, h.2⟩

/-- **Removing a negative weight** (p. 103): if `η` satisfies (7.10) and `η(x̂, Â) < 0`, then
subtracting `η(x̂, Â)` from all the weights of `Â` gives weights `η' ≥ η` that satisfy (7.10) and
have `η'(x̂, Â) = 0`. -/
theorem claim_7_1_remove_negative {B : Set (Finset X)} (D : BudgetData X B)
    {η : Finset X × X → ℝ}
    (h : ∀ ω, ∑ r, η r * choiceMatrix B r ω < ∑ r, η r * choiceVector B D.P r)
    {A₀ : Finset X} {x₀ : X} (hneg : η (A₀, x₀) < 0) :
    ∃ η' : Finset X × X → ℝ, (∀ ω, ∑ r, η' r * choiceMatrix B r ω <
        ∑ r, η' r * choiceVector B D.P r) ∧ (∀ r, η r ≤ η' r) ∧ η' (A₀, x₀) = 0 := by
  classical
  refine ⟨fun r => η r + (if r.1 = A₀ then -η (A₀, x₀) else 0), fun ω => ?_, fun r => ?_, ?_⟩
  · have := sum_add_budget_constant D η (fun A => if A = A₀ then -η (A₀, x₀) else 0) ω
    rw [this.1, this.2]
    exact add_lt_add_left (h ω) _
  · dsimp only
    split_ifs <;> linarith
  · simp

/-- **Natural weights** (pp. 102-103): if (7.10) has a real solution, then it has one in natural
numbers. -/
theorem claim_7_1_natural_weights {B : Set (Finset X)} (D : BudgetData X B)
    {η : Finset X × X → ℝ}
    (h : ∀ ω, ∑ r, η r * choiceMatrix B r ω < ∑ r, η r * choiceVector B D.P r) :
    ∃ m : Finset X × X → ℕ, ∀ ω, ∑ r, (m r : ℝ) * choiceMatrix B r ω <
      ∑ r, (m r : ℝ) * choiceVector B D.P r := by
  classical
  have hW : ∀ r ω, 0 ≤ choiceMatrix B r ω := fun r ω => by
    unfold choiceMatrix
    split_ifs <;> norm_num
  have hV : ∀ r, 0 ≤ choiceVector B D.P r := fun r => by
    unfold choiceVector
    split_ifs with hr
    · exact D.nonneg _ hr.1 _ hr.2
    · exact le_rfl
  let ζ : Finset X × X → ℝ := fun r => η r + ∑ x, |η (r.1, x)|
  have hζ0 : ∀ r, 0 ≤ ζ r := by
    rintro ⟨A, x⟩
    have h1 : |η (A, x)| ≤ ∑ y, |η (A, y)| :=
      Finset.single_le_sum (f := fun y => |η (A, y)|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 := neg_abs_le (η (A, x))
    simp only [ζ]
    linarith
  have hζ : ∀ ω, ∑ r, ζ r * choiceMatrix B r ω < ∑ r, ζ r * choiceVector B D.P r := by
    intro ω
    have := sum_add_budget_constant D η (fun A => ∑ x, |η (A, x)|) ω
    simp only [ζ]
    rw [this.1, this.2]
    exact add_lt_add_left (h ω) _
  obtain ⟨ρ, -, hρ⟩ := Finset.univ.exists_max_image
    (fun ω : StrictUtility X => ∑ r, ζ r * choiceMatrix B r ω)
    (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ r, choiceVector B D.P r) /
    (∑ r, ζ r * choiceVector B D.P r - ∑ r, ζ r * choiceMatrix B r ρ))
  rw [div_lt_iff₀ (sub_pos.2 (hζ ρ))] at hn
  refine ⟨fun r => ⌊(n : ℝ) * ζ r⌋₊, fun ω => ?_⟩
  have h1 : ∑ r, (⌊(n : ℝ) * ζ r⌋₊ : ℝ) * choiceMatrix B r ω ≤
      n * ∑ r, ζ r * choiceMatrix B r ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hζ0 r))) (hW r ω)
  have h2 : n * ∑ r, ζ r * choiceVector B D.P r - ∑ r, choiceVector B D.P r ≤
      ∑ r, (⌊(n : ℝ) * ζ r⌋₊ : ℝ) * choiceVector B D.P r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h3 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((n : ℝ) * ζ r)).le (hV r)
    linarith
  have h4 : (n : ℝ) * ∑ r, ζ r * choiceMatrix B r ω ≤ n * ∑ r, ζ r * choiceMatrix B r ρ :=
    mul_le_mul_of_nonneg_left (hρ ω (Finset.mem_univ _)) (Nat.cast_nonneg n)
  rw [mul_sub] at hn
  linarith

/-- **(I) ⇒ (II) for a family of budgets** (p. 101): rationalizable data satisfy the axiom of
revealed stochastic preference, since an average is at most the maximum. -/
theorem revealedStochasticPreference_of_rationalizable {B : Set (Finset X)} {D : BudgetData X B}
    (h : D.Rationalizable) : RevealedStochasticPreference B D.P := by
  obtain ⟨ν, hν, hP⟩ := h
  intro n x A hA
  let c : StrictUtility X → ℝ := fun ω => ∑ i, if ∀ y ∈ A i, ω y ≤ ω (x i) then (1 : ℝ) else 0
  obtain ⟨ρ, -, hρ⟩ := Finset.univ.exists_max_image c
    (Finset.univ_nonempty_iff.2 strictUtility_nonempty)
  refine (Finset.le_sup'_iff _).2 ⟨ρ, Finset.mem_univ _, ?_⟩
  calc ∑ i, D.P (A i) (x i) = ∑ ω, ν ω * c ω := by
        simp only [c, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hP _ (hA i).1 _ (hA i).2, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
    _ ≤ ∑ ω, ν ω * c ρ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hρ ω (Finset.mem_univ _)) (hν.1 ω)
    _ = c ρ := by rw [← Finset.sum_mul, hν.2, one_mul]

/-- **A violation of the axiom from natural weights** (p. 102): natural weights that solve (7.10)
list a sequence of pairs that violates the axiom. -/
theorem claim_7_1_violation {B : Set (Finset X)} {P : Finset X → X → ℝ} {m : Finset X × X → ℕ}
    (h : ∀ ω, ∑ r, (m r : ℝ) * choiceMatrix B r ω < ∑ r, (m r : ℝ) * choiceVector B P r) :
    ¬ RevealedStochasticPreference B P := by
  classical
  intro hax
  let k : Finset X × X → ℕ := fun r => if r.1 ∈ B ∧ r.2 ∈ r.1 then m r else 0
  have hk : ∀ i : Σ r, Fin (k r), i.1.1 ∈ B ∧ i.1.2 ∈ i.1.1 := by
    rintro ⟨r, j⟩
    by_contra hr
    have : k r = 0 := ite_eq_right hr
    exact absurd j.isLt (by omega)
  obtain ⟨ω, hω⟩ := hax.exists_preference (fun i : Σ r, Fin (k r) => i.1.2)
    (fun i => i.1.1) hk
  have hsum : ∀ f : Finset X × X → ℝ, ∑ i : Σ r, Fin (k r), f i.1 = ∑ r, (k r : ℝ) * f r := by
    intro f
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => by simp
  rw [hsum fun r => P r.1 r.2, hsum fun r => if ∀ y ∈ r.1, ω y ≤ ω r.2 then (1 : ℝ) else 0] at hω
  have h1 : ∑ r, (k r : ℝ) * P r.1 r.2 = ∑ r, (m r : ℝ) * choiceVector B P r :=
    Finset.sum_congr rfl fun r _ => by
      by_cases hr : r.1 ∈ B ∧ r.2 ∈ r.1 <;> simp [k, choiceVector, hr]
  have h2 : ∑ r, (k r : ℝ) * (if ∀ y ∈ r.1, ω y ≤ ω r.2 then (1 : ℝ) else 0) =
      ∑ r, (m r : ℝ) * choiceMatrix B r ω := Finset.sum_congr rfl fun r _ => by
    by_cases hr : r.1 ∈ B ∧ r.2 ∈ r.1 <;> simp [k, choiceMatrix, hr]
  rw [h1, h2] at hω
  exact absurd (h ω) (not_lt.2 hω)

/-- **Remark 7.5** (Chambers-Echenique, p. 103): for an arbitrary family `B` of observed budgets the
axiom of revealed stochastic preference is necessary and sufficient for rationalizability. -/
theorem remark_7_5 {B : Set (Finset X)} (D : BudgetData X B) :
    D.Rationalizable ↔ RevealedStochasticPreference B D.P := by
  refine ⟨revealedStochasticPreference_of_rationalizable, fun h => ?_⟩
  by_contra hn
  obtain ⟨η, hη⟩ := (equation_7_8_7_9 D).1 hn
  obtain ⟨m, hm⟩ := claim_7_1_natural_weights D ((equation_7_10 B D.P η).1 hη)
  exact claim_7_1_violation hm h

/-- **The axiom is decided by a finite system of linear inequalities** (p. 97): it holds iff the
system `W ν = p`, `ν ≥ 0`, `ν · (1, …, 1) = 1` in the finitely many unknowns `ν(π)` has a
solution. -/
theorem claim_7_1_axiom_iff_linear_system {B : Set (Finset X)} (D : BudgetData X B) :
    RevealedStochasticPreference B D.P ↔ ∃ ν : StrictUtility X → ℝ, (∀ ω, 0 ≤ ν ω) ∧
      ν ⬝ᵥ (fun _ => 1) = 1 ∧ ∀ r, choiceMatrix B r ⬝ᵥ ν = choiceVector B D.P r := by
  rw [← remark_7_5]
  exact exists_congr fun ν => rationalizes_iff_linear_system B D.P ν

/-- **Theorem 7.2, (I) ⇔ (II)** (McFadden and Richter; Chambers-Echenique, p. 97). -/
theorem theorem_7_2_I_II (C : ChoiceProbabilities X) :
    C.Rationalizable ↔ RevealedStochasticPreference Set.univ C.P :=
  remark_7_5 (C.restrict Set.univ)

/-- **Theorem 7.2, (I) ⇔ (III)** (Falmagne; Chambers-Echenique, p. 97). -/
theorem theorem_7_2_I_III (C : ChoiceProbabilities X) :
    C.Rationalizable ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A := by
  constructor
  · rintro ⟨ν, hν⟩ A x hx
    rw [(proposition_7_3 C hν.1).1 hν A x hx]
    exact Finset.sum_nonneg fun ω _ => hν.1.1 ω
  · intro hK
    cases isEmpty_or_nonempty X with
    | inl h => exact ⟨_, uniform_isPreferenceDistribution, fun _ _ x => h.elim x⟩
    | inr h => exact ⟨_, theorem_7_2_III_I C hK⟩

/-- **Theorem 7.2** (Chambers-Echenique, p. 97): for a system of choice probabilities on a finite
set the following are equivalent: (I) it is rationalizable; (II) it satisfies the axiom of revealed
stochastic preference; (III) its Block-Marschak polynomials are nonnegative. -/
theorem theorem_7_2 (C : ChoiceProbabilities X) :
    List.TFAE [C.Rationalizable, RevealedStochasticPreference Set.univ C.P,
      ∀ A : Finset X, ∀ x ∈ Aᶜ, 0 ≤ blockMarschak C.P x A] := by
  tfae_have 1 ↔ 2 := theorem_7_2_I_II C
  tfae_have 1 ↔ 3 := theorem_7_2_I_III C
  tfae_finish

/-! ### Regularity does not characterize rationalizability -/

/-- Twice the choice probabilities of the example: on `{0, 1, 2, 3}` pairs are chosen from with
equal probabilities; from three or more alternatives `1` and `2` are chosen with probability one
half each if both are present, and otherwise the two alternatives different from `3` are. -/
def regularExampleWeight (A : Finset (Fin 4)) (x : Fin 4) : ℕ :=
  if x ∉ A then 0
  else if A.card = 1 then 2
  else if A.card = 2 then 1
  else if 1 ∈ A ∧ 2 ∈ A then (if x = 1 ∨ x = 2 then 1 else 0)
  else if x = 3 then 0 else 1

/-- The weights of the example sum to two over every nonempty set. -/
theorem sum_regularExampleWeight :
    ∀ A : Finset (Fin 4), A.Nonempty → ∑ x ∈ A, regularExampleWeight A x = 2 := by decide

/-- A regular system of choice probabilities on four alternatives. -/
noncomputable def regularExample : ChoiceProbabilities (Fin 4) where
  P A x := (regularExampleWeight A x : ℝ) / 2
  nonneg _ _ := by positivity
  eq_zero A x hx := by simp [regularExampleWeight, hx]
  sum_eq_one A hA := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_regularExampleWeight A hA]
    norm_num

/-- The weights of the example are monotone. -/
theorem regularExampleWeight_mono : ∀ A B : Finset (Fin 4), A ⊆ B → ∀ x ∈ A,
    regularExampleWeight B x ≤ regularExampleWeight A x := by decide

/-- **Regularity is too weak** (p. 96): a system of choice probabilities on four alternatives is
regular but `K_{0,{1,2}} = -1/2`, so it is not rationalizable. -/
theorem claim_7_1_regular_not_rationalizable :
    regularExample.Regular ∧ blockMarschak regularExample.P 0 {1, 2} = -1 / 2 ∧
      ¬ regularExample.Rationalizable := by
  have hK : blockMarschak regularExample.P 0 {1, 2} = -1 / 2 := by
    have hp : ({1, 2} : Finset (Fin 4)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
    have h0 : regularExampleWeight (∅ : Finset (Fin 4))ᶜ 0 = 0 := by decide
    have h1 : regularExampleWeight ({1} : Finset (Fin 4))ᶜ 0 = 1 := by decide
    have h2 : regularExampleWeight ({2} : Finset (Fin 4))ᶜ 0 = 1 := by decide
    have h3 : regularExampleWeight ({1, 2} : Finset (Fin 4))ᶜ 0 = 1 := by decide
    rw [blockMarschak_eq_sum_powerset, hp, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [regularExample, h0, h1, h2, h3]
    norm_num
  refine ⟨fun A B h x hx => ?_, hK, fun h => ?_⟩
  · have := regularExampleWeight_mono A B h x hx
    simp only [regularExample]
    gcongr
  · have := (theorem_7_2_I_III _).1 h {1, 2} 0 (by decide)
    rw [hK] at this
    norm_num at this

end CE.StochasticChoice
