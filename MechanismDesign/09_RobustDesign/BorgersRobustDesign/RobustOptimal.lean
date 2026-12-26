/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.BeliefRevelation

/-!
# Optimal mechanisms with a common prior

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.8 (pp. 189-190).

With quasi-linear utility and a finite type space with a common prior, which is also the belief of
the designer, an optimal mechanism is found in two steps: first solve the problem in which only the
incentive constraints between types with the same belief are imposed, then change the payments with
Proposition 10.6.

* `claim_10_8_two_steps`: the mechanism found in this way is optimal among all Bayesian
  incentive-compatible and individually rational mechanisms.
* `claim_10_8_belief_vectors`: in the first step it suffices that the constraints hold for every
  vector of belief types of the other agents separately.
* `claim_10_8_shared_beliefs`: the step from one mechanism to another with the same interim expected
  payments never changes the designer's expected revenue if and only if she shares the beliefs of
  the agents.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

variable {ι : Type*} [DecidableEq ι] {Θ T : ι → Type*} {A : Type*} {𝒯 : TypeSpace Θ T}

/-! ## The two steps -/

/-- The objective of a Bayesian designer with the belief `μ`: the expected value of a function `w`
of the alternative and the types, plus the expected transfers with the weights `c i`. Expected
revenue is the case `w = 0`, `c = 1`; for expected welfare `w` is the sum of the utilities. -/
noncomputable def designerObjective [Fintype ι] (μ : Lottery ((i : ι) → T i))
    (w : A → ((i : ι) → T i) → ℝ) (c : ι → ℝ) (q : ((i : ι) → T i) → A)
    (t : ι → ((i : ι) → T i) → ℝ) : ℝ :=
  expect μ (fun τ => w (q τ) τ) + ∑ i, c i * expect μ (t i)

/-- Bayesian incentive compatibility implies the constraints between types with the same belief. -/
theorem IsBayesianIC.payoffTypeIC {u : ι → A → ((i : ι) → Θ i) → ℝ} {q : ((i : ι) → T i) → A}
    {t : ι → ((i : ι) → T i) → ℝ} (h : IsBayesianIC u 𝒯 q t) : IsPayoffTypeIC u 𝒯 q t :=
  fun i x y _ => h i x y

/-- Section 10.8 (Börgers, p. 190): the construction of an optimal mechanism on a finite type space
with a common prior `μ`, under condition (i) of Proposition 10.6. Let `(q, t)` be optimal among the
individually rational mechanisms which satisfy the incentive constraints between types with the
same belief. Then for suitable transfers `t'` with the same interim expected payments the mechanism
`(q, t')` is Bayesian incentive-compatible and individually rational, gives the designer the same
expected value, and is optimal among all Bayesian incentive-compatible and individually rational
mechanisms. -/
theorem claim_10_8_two_steps [Fintype ι] [∀ i, Finite (T i)] (h𝒯 : 𝒯.BeliefsConvexlyIndependent)
    {μ : Lottery ((i : ι) → T i)} (hμ : 𝒯.IsCommonPrior μ) {u : ι → A → ((i : ι) → Θ i) → ℝ}
    (w : A → ((i : ι) → T i) → ℝ) (c : ι → ℝ) {q : ((i : ι) → T i) → A}
    {t : ι → ((i : ι) → T i) → ℝ} (hIC : IsPayoffTypeIC u 𝒯 q t) (hIR : IsInterimIR u 𝒯 q t)
    (hopt : ∀ q₁ t₁, IsPayoffTypeIC u 𝒯 q₁ t₁ → IsInterimIR u 𝒯 q₁ t₁ →
      designerObjective μ w c q₁ t₁ ≤ designerObjective μ w c q t) :
    ∃ t', IsBayesianIC u 𝒯 q t' ∧ IsInterimIR u 𝒯 q t' ∧
      (∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) ∧
      designerObjective μ w c q t' = designerObjective μ w c q t ∧
      ∀ q₁ t₁, IsBayesianIC u 𝒯 q₁ t₁ → IsInterimIR u 𝒯 q₁ t₁ →
        designerObjective μ w c q₁ t₁ ≤ designerObjective μ w c q t' := by
  obtain ⟨t', h1, h2⟩ := proposition_10_6 h𝒯 hIC
  have h3 : designerObjective μ w c q t' = designerObjective μ w c q t := by
    unfold designerObjective
    simp only [claim_10_7_expected_payment hμ h2]
  exact ⟨t', h1, (claim_10_7_utility_unchanged h2).2.2 hIR, h2, h3, fun q₁ t₁ h4 h5 =>
    (hopt q₁ t₁ h4.payoffTypeIC h5).trans_eq h3.symm⟩

/-- Section 10.8 (Börgers, p. 190): in the first step the mechanism can be constructed for each
vector of belief types separately. If for every vector `b` of belief types of the other agents no
type gains, on the event that the others have the belief types `b`, by the report of a type with the
same belief, then all constraints between types with the same belief hold. -/
theorem claim_10_8_belief_vectors {u : ι → A → ((i : ι) → Θ i) → ℝ} {q : ((i : ι) → T i) → A}
    {t : ι → ((i : ι) → T i) → ℝ}
    (h : ∀ i x y, 𝒯.belief i y = 𝒯.belief i x →
      ∀ b : (j : {j // j ≠ i}) → Lottery (Others T j.1),
      expect (𝒯.belief i x) ({η | ∀ j : {j // j ≠ i}, 𝒯.belief j (η j) = b j}.indicator fun η =>
        (u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i y η)) -
        (u i (q (combine i x η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i x η))) ≤ 0) :
    IsPayoffTypeIC u 𝒯 q t := by
  classical
  intro i x y hxy
  rw [← sub_nonpos, reportUtility, reportUtility, ← expect_sub]
  set g : Others T i → ℝ := fun η =>
    (u i (q (combine i y η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i y η)) -
    (u i (q (combine i x η)) (𝒯.payoffTypes (combine i x η)) - t i (combine i x η)) with hg
  let B : Others T i → (j : {j // j ≠ i}) → Lottery (Others T j.1) := fun η j => 𝒯.belief j (η j)
  have h1 : expect (𝒯.belief i x) g = ∑ b ∈ (𝒯.belief i x).weights.support.image B,
      expect (𝒯.belief i x)
        ({η | ∀ j : {j // j ≠ i}, 𝒯.belief j (η j) = b j}.indicator g) := by
    rw [← expect_sum]
    refine expect_congr fun η hη => ?_
    rw [Finset.sum_eq_single (B η)]
    · simp [B]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun hη' => hb (funext fun j => (hη' j).symm)) _
    · exact fun hb => absurd (Finset.mem_image_of_mem B hη) hb
  rw [h1]
  exact Finset.sum_nonpos fun b _ => h i x y hxy.symm b

/-- Section 10.8 (Börgers, p. 190): "why it is important that there is a common prior". Let `μ` be
the belief of the designer, with positive probability for every type of every agent. Expected
revenue is the same for all pairs of transfer rules with the same interim expected payments if and
only if `μ` is a common prior, that is, if the designer shares the beliefs of the agents. -/
theorem claim_10_8_shared_beliefs [Fintype ι] [∀ i, Finite (T i)] {μ : Lottery ((i : ι) → T i)}
    (hμ : ∀ i x, 0 < TypeSpace.marginal μ i x) :
    (∀ t t' : ι → ((i : ι) → T i) → ℝ,
      (∀ i x, interimPayment 𝒯 t' i x x = interimPayment 𝒯 t i x x) →
        ∑ i, expect μ (t' i) = ∑ i, expect μ (t i)) ↔ 𝒯.IsCommonPrior μ := by
  classical
  constructor
  · intro h
    refine ⟨hμ, fun i τ => ?_⟩
    set x := τ i with hx
    set p := (𝒯.belief i x).weights (others i τ) with hp
    -- agent `i` bets with the designer on `others i τ`, at odds which are fair for the type `x`
    let s : ι → ((i : ι) → T i) → ℝ := fun k ρ =>
      if k = i ∧ ρ i = x then (if others i ρ = others i τ then 1 else 0) - p else 0
    have h1 : ∀ k y, interimPayment 𝒯 s k y y = interimPayment 𝒯 (fun _ _ => 0) k y y := by
      intro k y
      simp only [interimPayment, expect_const]
      by_cases hk : k = i
      · subst hk
        by_cases hy : y = x
        · subst hy
          simp only [s, combine_same, and_self, ↓reduceIte, others_combine, expect_sub,
            expect_const, expect_single, sub_self, hp]
        · simp only [s, combine_same, hy, and_false, ↓reduceIte, expect_const]
      · simp only [s, hk, false_and, ↓reduceIte, expect_const]
    have h2 := h (fun _ _ => 0) s h1
    simp only [expect_const, Finset.sum_const_zero] at h2
    rw [Finset.sum_eq_single i
      (fun k _ hk => by simp only [s, hk, false_and, ↓reduceIte, expect_const])
      (fun hi => absurd (Finset.mem_univ i) hi)] at h2
    have h3 : expect μ (s i) = μ.weights τ - TypeSpace.marginal μ i x * p := by
      rw [← expect_single μ τ, TypeSpace.marginal, prob, mul_comm, ← expect_const_mul, ← expect_sub]
      refine expect_congr fun ρ _ => ?_
      by_cases hρ : ρ i = x
      · have h4 : others i ρ = others i τ ↔ ρ = τ := by
          refine ⟨fun e => ?_, fun e => by rw [e]⟩
          rw [← combine_self i ρ, e, hρ, hx, combine_self]
        simp [s, hρ, h4]
      · have h4 : ρ ≠ τ := fun e => hρ (by rw [e])
        simp [s, hρ, h4]
    rw [h3] at h2
    rw [eq_div_iff (hμ i x).ne']
    linarith
  · intro h t t' ht
    exact Finset.sum_congr rfl fun i _ => claim_10_7_expected_payment h ht i

end Borgers.RobustDesign
