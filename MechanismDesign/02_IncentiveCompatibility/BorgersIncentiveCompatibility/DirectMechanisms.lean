/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.Definitions
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Direct mechanisms, weak monotonicity and the example of Figure 5.1

Börgers, Sections 5.2 and 5.3 (pp. 95-99). The revelation principle for one agent, the claim that
deterministic payments are no restriction for a risk-neutral agent, Proposition 5.1, and the example
of Figure 5.1: a weakly monotone decision rule which no transfers make incentive-compatible. The
example is stated with a parameter `x`, because Problem (a) of Section 5.11 varies one entry.

The module also contains simple tools for later use: transfers depend only on the chosen
alternative, and implementability is preserved by restriction of the type space, by utility terms
which depend only on the type or only on the alternative, and by nonnegative combinations.

Displays (5.1) and (5.2) are printed identically; (5.2) must be the constraint of the second type.
-/

namespace Borgers.IncentiveCompatibility

open MeasureTheory

universe w

/-- **Revelation principle** for one agent (Börgers, p. 96): if the messages `σ θ` are optimal in a
mechanism with message set `S`, outcomes `g` and payments `p`, then the direct mechanism with the
same outcomes and payments is incentive-compatible. -/
theorem claim_5_2_revelation_principle {A Θ S : Type*} (u : A → Θ → ℝ) (g : S → A) (p : S → ℝ)
    (σ : Θ → S) (h : ∀ θ s, u (g s) θ - p s ≤ u (g (σ θ)) θ - p (σ θ)) :
    IsIncentiveCompatible u (fun θ => g (σ θ)) (fun θ => p (σ θ)) :=
  fun θ θ' => h θ (σ θ')

/-- The revelation principle as an equivalence (Börgers, p. 96): the pairs of outcomes and payments
which optimal behaviour in some mechanism generates are the incentive-compatible direct
mechanisms. -/
theorem claim_5_2_revelation_principle_iff {A : Type*} {Θ : Type w} (u : A → Θ → ℝ) (q : Θ → A)
    (t : Θ → ℝ) : IsIncentiveCompatible u q t ↔
      ∃ (S : Type w) (g : S → A) (p : S → ℝ) (σ : Θ → S),
        (∀ θ s, u (g s) θ - p s ≤ u (g (σ θ)) θ - p (σ θ)) ∧
          (∀ θ, g (σ θ) = q θ) ∧ ∀ θ, p (σ θ) = t θ := by
  constructor
  · exact fun h => ⟨Θ, q, t, id, h, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨S, g, p, σ, h, hq, ht⟩ θ θ'
    rw [← hq, ← hq, ← ht, ← ht]
    exact h θ (σ θ')

/-- Text after Definition 5.1 (Börgers, p. 96): **deterministic payments are without loss of
generality**. If the payment after report `θ` is random with law `μ θ` and finite mean, truthful
reports are optimal in expected utility exactly if the direct mechanism with the mean payments is
incentive-compatible. -/
theorem claim_5_2_deterministic_payments {A Θ : Type*} (u : A → Θ → ℝ) (q : Θ → A)
    (μ : Θ → Measure ℝ) [∀ θ, IsProbabilityMeasure (μ θ)]
    (hμ : ∀ θ, Integrable (fun s : ℝ => s) (μ θ)) :
    (∀ θ θ', ∫ s, (u (q θ') θ - s) ∂μ θ' ≤ ∫ s, (u (q θ) θ - s) ∂μ θ) ↔
      IsIncentiveCompatible u q (fun θ => ∫ s, s ∂μ θ) := by
  have key : ∀ θ θ', ∫ s, (u (q θ') θ - s) ∂μ θ' = u (q θ') θ - ∫ s, s ∂μ θ' := by
    intro θ θ'
    rw [integral_sub (integrable_const _) (hμ θ')]
    simp
  exact forall₂_congr fun θ θ' => by rw [key, key]

/-- Text of Section 5.2 (Börgers, p. 96), with alternative and payment random and possibly
correlated: only the lottery over the alternatives and the mean payment matter. The alternatives of
the resulting deterministic-payment mechanism are the lotteries, with the expected utility. -/
theorem claim_5_2_random_outcomes {A Θ : Type*} [MeasurableSpace A] (u : A → Θ → ℝ)
    (hu : ∀ θ, Measurable fun a => u a θ) (ν : Θ → Measure (A × ℝ))
    (hν : ∀ θ θ', Integrable (fun x : A × ℝ => u x.1 θ) (ν θ'))
    (hs : ∀ θ, Integrable (fun x : A × ℝ => x.2) (ν θ)) :
    (∀ θ θ', ∫ x, (u x.1 θ - x.2) ∂ν θ' ≤ ∫ x, (u x.1 θ - x.2) ∂ν θ) ↔
      IsIncentiveCompatible (fun (m : Measure A) θ => ∫ a, u a θ ∂m)
        (fun θ => (ν θ).map Prod.fst) (fun θ => ∫ x, x.2 ∂ν θ) := by
  have key : ∀ θ θ', ∫ x, (u x.1 θ - x.2) ∂ν θ' =
      ∫ a, u a θ ∂((ν θ').map Prod.fst) - ∫ x, x.2 ∂ν θ' := by
    intro θ θ'
    rw [integral_sub (hν θ θ') (hs θ'),
      integral_map measurable_fst.aemeasurable (hu θ).aestronglyMeasurable]
  exact forall₂_congr fun θ θ' => by rw [key, key]

variable {A Θ : Type*}

/-- **Display (5.1)** (Börgers, p. 97): the first type does not report the second one. -/
theorem equation_5_1 {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ} (h : IsIncentiveCompatible u q t)
    (θ₁ θ₂ : Θ) : t θ₁ - t θ₂ ≤ u (q θ₁) θ₁ - u (q θ₂) θ₁ := by
  linarith [h θ₁ θ₂]

/-- **Display (5.2)** (Börgers, p. 97), corrected: the second type does not report the first one.
The book prints (5.1) again. -/
theorem equation_5_2 {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ} (h : IsIncentiveCompatible u q t)
    (θ₁ θ₂ : Θ) : u (q θ₁) θ₂ - u (q θ₂) θ₂ ≤ t θ₁ - t θ₂ := by
  linarith [h θ₂ θ₁]

/-- **Proposition 5.1** (Börgers, p. 97). An implementable decision rule is weakly monotone. -/
theorem proposition_5_1 {u : A → Θ → ℝ} {q : Θ → A} (h : Implementable u q) :
    WeaklyMonotone u q := by
  obtain ⟨t, ht⟩ := h
  exact fun θ₁ θ₂ => (equation_5_2 ht θ₁ θ₂).trans (equation_5_1 ht θ₁ θ₂)

/-- The transfer of an incentive-compatible mechanism depends only on the chosen alternative. -/
theorem IsIncentiveCompatible.transfer_eq {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ}
    (h : IsIncentiveCompatible u q t) {θ θ' : Θ} (hq : q θ = q θ') : t θ = t θ' := by
  have h1 := h θ θ'
  have h2 := h θ' θ
  rw [hq] at h1 h2
  linarith

/-- Transfers "associated with" alternatives, as in the example of p. 98: a rule is implementable if
and only if there are prices of the alternatives at which every type weakly prefers the alternative
chosen for it to all others in the range of the rule. -/
theorem implementable_iff_prices {u : A → Θ → ℝ} {q : Θ → A} :
    Implementable u q ↔ ∃ p : A → ℝ, ∀ θ θ', u (q θ') θ - p (q θ') ≤ u (q θ) θ - p (q θ) := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun a => if h : ∃ θ, q θ = a then t h.choose else 0, fun θ θ' => ?_⟩
    have key : ∀ θ, (if h : ∃ θ₁, q θ₁ = q θ then t h.choose else 0) = t θ := by
      intro θ
      have h : ∃ θ₁, q θ₁ = q θ := ⟨θ, rfl⟩
      rw [dite_eq_left h]
      exact ht.transfer_eq h.choose_spec
    simp only [key]
    exact ht θ θ'
  · rintro ⟨p, hp⟩
    exact ⟨fun θ => p (q θ), hp⟩

/-- Adding a constant to all transfers preserves incentive compatibility. -/
theorem IsIncentiveCompatible.add_const {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ}
    (h : IsIncentiveCompatible u q t) (c : ℝ) :
    IsIncentiveCompatible u q (fun θ => t θ + c) :=
  fun θ θ' => by linarith [h θ θ']

/-- Text of p. 98 (Börgers): without loss of generality the transfer of one type is zero. -/
theorem claim_5_3_normalisation {u : A → Θ → ℝ} {q : Θ → A} (θ₀ : Θ) :
    Implementable u q ↔ ∃ t : Θ → ℝ, t θ₀ = 0 ∧ IsIncentiveCompatible u q t := by
  refine ⟨?_, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
  rintro ⟨t, ht⟩
  exact ⟨fun θ => t θ + -t θ₀, by ring, ht.add_const _⟩

/-- Text of p. 98 (Börgers): weak monotonicity says that **for every pair of types there are
transfers** such that neither of the two gains by reporting the other. Implementability has the
quantifiers in the opposite order. -/
theorem claim_5_3_pairwise_transfers {u : A → Θ → ℝ} {q : Θ → A} :
    WeaklyMonotone u q ↔ ∀ θ₁ θ₂, ∃ t : Θ → ℝ,
      u (q θ₂) θ₁ - t θ₂ ≤ u (q θ₁) θ₁ - t θ₁ ∧ u (q θ₁) θ₂ - t θ₁ ≤ u (q θ₂) θ₂ - t θ₂ := by
  constructor
  · intro h θ₁ θ₂
    refine ⟨fun θ => u (q θ) θ₁, by simp, ?_⟩
    linarith [h θ₁ θ₂]
  · intro h θ₁ θ₂
    obtain ⟨t, h1, h2⟩ := h θ₁ θ₂
    linarith

/-- A utility term which depends only on the type does not change the incentive constraints. -/
theorem isIncentiveCompatible_add_type (u : A → Θ → ℝ) (f : Θ → ℝ) (q : Θ → A) (t : Θ → ℝ) :
    IsIncentiveCompatible (fun a θ => u a θ + f θ) q t ↔ IsIncentiveCompatible u q t :=
  forall₂_congr fun _ _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- A utility term `g` which depends only on the alternative is offset by the transfer. -/
theorem isIncentiveCompatible_add_alternative (u : A → Θ → ℝ) (g : A → ℝ) (q : Θ → A)
    (t : Θ → ℝ) : IsIncentiveCompatible (fun a θ => u a θ + g a) q (fun θ => t θ + g (q θ)) ↔
      IsIncentiveCompatible u q t :=
  forall₂_congr fun _ _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Implementability is unchanged if a function of the type alone and a function of the alternative
alone are added to the utility. -/
theorem implementable_add_iff (u : A → Θ → ℝ) (f : Θ → ℝ) (g : A → ℝ) (q : Θ → A) :
    Implementable (fun a θ => u a θ + f θ + g a) q ↔ Implementable u q := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun θ => t θ - g (q θ), fun θ θ' => by linarith [ht θ θ']⟩
  · rintro ⟨t, ht⟩
    exact ⟨fun θ => t θ + g (q θ), fun θ θ' => by linarith [ht θ θ']⟩

/-- Restriction or reparametrisation of the type space preserves implementability. -/
theorem Implementable.comp {u : A → Θ → ℝ} {q : Θ → A} (h : Implementable u q) {Θ' : Type*}
    (f : Θ' → Θ) : Implementable (fun a θ => u a (f θ)) (fun θ => q (f θ)) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨fun θ => t (f θ), fun θ θ' => ht (f θ) (f θ')⟩

/-- A rule which is implementable for each of finitely many utility functions is implementable for
their nonnegative combinations. -/
theorem Implementable.sum {ι : Type*} (s : Finset ι) {u : ι → A → Θ → ℝ} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {q : Θ → A} (h : ∀ i ∈ s, Implementable (u i) q) :
    Implementable (fun a θ => ∑ i ∈ s, c i * u i a θ) q := by
  classical
  choose! t ht using h
  refine ⟨fun θ => ∑ i ∈ s, c i * t i θ, fun θ θ' => ?_⟩
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ht i hi θ θ') (hc i hi)

/-- A constant decision rule is implementable. -/
theorem implementable_const (u : A → Θ → ℝ) (a : A) : Implementable u (fun _ => a) :=
  ⟨fun _ => 0, fun _ _ => le_rfl⟩

/-- **Figure 5.1** (Börgers, p. 98) with the entry of alternative `a` and type `θ³` replaced by `x`,
as in Problem (a) of p. 112. Rows are the alternatives `a, b, c`, columns the three types; the
figure is the case `x = 1`. -/
def figureUtility (x : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, -1, x], ![1, 0, -1], ![-1, 1, 0]]

/-- The decision rule of p. 98: `a, b, c` for the three types, the middle alternative of each. -/
def middleRule : Fin 3 → Fin 3 := id

/-- In Figure 5.1 the rule gives each type an alternative which is neither its best nor its worst
one (Börgers, p. 98). -/
theorem claim_5_3_middle_alternative (θ : Fin 3) :
    ∃ a b, figureUtility 1 a θ < figureUtility 1 (middleRule θ) θ ∧
      figureUtility 1 (middleRule θ) θ < figureUtility 1 b θ := by
  fin_cases θ
  · exact ⟨2, 1, by norm_num [figureUtility, middleRule], by norm_num [figureUtility, middleRule]⟩
  · exact ⟨0, 2, by norm_num [figureUtility, middleRule], by norm_num [figureUtility, middleRule]⟩
  · exact ⟨1, 0, by norm_num [figureUtility, middleRule], by norm_num [figureUtility, middleRule]⟩

/-- The rule of the modified Figure 5.1 is weakly monotone exactly if `x ≤ 1`. -/
theorem figure_weaklyMonotone_iff (x : ℝ) :
    WeaklyMonotone (figureUtility x) middleRule ↔ x ≤ 1 := by
  constructor
  · intro h
    have := h 0 2
    norm_num [figureUtility, middleRule] at this
    linarith
  · intro h θ₁ θ₂
    fin_cases θ₁ <;> fin_cases θ₂ <;> norm_num [figureUtility, middleRule] <;> linarith

/-- The example of Figure 5.1 (Börgers, p. 98): the rule is weakly monotone. -/
theorem claim_5_3_example_weaklyMonotone : WeaklyMonotone (figureUtility 1) middleRule :=
  (figure_weaklyMonotone_iff 1).2 le_rfl

/-- **Displays (5.4)-(5.6)** (Börgers, p. 98): the six incentive constraints for transfers `0, x, y`
are equivalent to three equations. -/
theorem claim_5_3_transfer_equations (x y : ℝ) :
    ((1 - x ≤ 0 ∧ -1 - y ≤ 0) ∧ (-1 ≤ -x ∧ 1 - y ≤ -x) ∧ (1 ≤ -y ∧ -1 - x ≤ -y)) ↔
      x = 1 ∧ y = -1 ∧ x - y = -1 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2
    norm_num at h3

/-- The constraints (5.4)-(5.6) are the incentive constraints of the example (Börgers, p. 98). -/
theorem claim_5_3_example_constraints (x y : ℝ) :
    IsIncentiveCompatible (figureUtility 1) middleRule ![0, x, y] ↔
      ((1 - x ≤ 0 ∧ -1 - y ≤ 0) ∧ (-1 ≤ -x ∧ 1 - y ≤ -x) ∧ (1 ≤ -y ∧ -1 - x ≤ -y)) := by
  constructor
  · intro h
    have h1 := h 0 1
    have h2 := h 0 2
    have h3 := h 1 0
    have h4 := h 1 2
    have h5 := h 2 0
    have h6 := h 2 1
    simp [figureUtility, middleRule] at h1 h2 h3 h4 h5 h6
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ θ θ'
    fin_cases θ <;> fin_cases θ' <;> simp [figureUtility, middleRule] <;> linarith

/-- The example of Figure 5.1 (Börgers, p. 98): **no transfers make the rule
incentive-compatible**, so weak monotonicity is not sufficient for implementability. -/
theorem claim_5_3_example_not_implementable : ¬ Implementable (figureUtility 1) middleRule := by
  rw [claim_5_3_normalisation 0]
  rintro ⟨t, h0, ht⟩
  have e : t = ![0, t 1, t 2] := by
    funext i
    fin_cases i
    · exact h0
    · rfl
    · rfl
  rw [e, claim_5_3_example_constraints, claim_5_3_transfer_equations] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  rw [h1, h2] at h3
  norm_num at h3

end Borgers.IncentiveCompatibility
