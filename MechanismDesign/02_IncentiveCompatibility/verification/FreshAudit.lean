import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Affine
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Direct mechanisms for one agent

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 5.2-5.4 (pp. 95-99): the
setup with an arbitrary set `A` of alternatives, an arbitrary set `Θ` of types and the utility
`u a θ - t`; incentive compatibility, implementable decision rules, weak and cyclical monotonicity.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- **Definition 5.2** (Börgers, p. 96). The direct mechanism `(q, t)` is incentive-compatible:
no type gains by reporting another type. -/
def IsIncentiveCompatible (u : A → Θ → ℝ) (q : Θ → A) (t : Θ → ℝ) : Prop :=
  ∀ θ θ', u (q θ') θ - t θ' ≤ u (q θ) θ - t θ

/-- **Definition 5.3** (Börgers, p. 96). The decision rule `q` is implementable. -/
def Implementable (u : A → Θ → ℝ) (q : Θ → A) : Prop :=
  ∃ t : Θ → ℝ, IsIncentiveCompatible u q t

/-- **Definition 5.4** (Börgers, p. 97). The decision rule `q` is weakly monotone. -/
def WeaklyMonotone (u : A → Θ → ℝ) (q : Θ → A) : Prop :=
  ∀ θ₁ θ₂, u (q θ₁) θ₂ - u (q θ₂) θ₂ ≤ u (q θ₁) θ₁ - u (q θ₂) θ₁

/-- **Definition 5.5** (Börgers, p. 99). The decision rule `q` is cyclically monotone. The sequence
`θ 0, …, θ k` with `θ k = θ 0` is the book's sequence of length `k + 1`. -/
def CyclicallyMonotone (u : A → Θ → ℝ) (q : Θ → A) : Prop :=
  ∀ (k : ℕ) (θ : ℕ → Θ), θ k = θ 0 →
    ∑ i ∈ Finset.range k, (u (q (θ i)) (θ (i + 1)) - u (q (θ i)) (θ i)) ≤ 0

/-- Weak monotonicity in the form (5.7) of p. 99. -/
theorem weaklyMonotone_iff_sum {u : A → Θ → ℝ} {q : Θ → A} :
    WeaklyMonotone u q ↔ ∀ θ₁ θ₂,
      (u (q θ₁) θ₂ - u (q θ₁) θ₁) + (u (q θ₂) θ₁ - u (q θ₂) θ₂) ≤ 0 :=
  forall₂_congr fun _ _ => ⟨fun h => by linarith, fun h => by linarith⟩

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cyclical monotonicity and Rochet's theorem

Börgers, Section 5.4 (pp. 99-102). A decision rule is implementable if and only if it is cyclically
monotone, for arbitrary sets of alternatives and types. The proof follows the book: the indirect
utility `rochetValue u q θ₀ θ` is the supremum over all finite sequences of types from `θ₀` to `θ`
of the utility changes along the sequence; it is finite, vanishes at `θ₀`, and the transfer
`u (q θ) θ - rochetValue u q θ₀ θ` makes truthful reports optimal.

A sequence of the book's length `k + 1` is a function `s : ℕ → Θ` of which only `s 0, …, s k`
matter.

For later use the module also proves that sequences without repetitions suffice, a form with
permutations for finite type spaces, that implementability is a property of the finite subsets of
the type space, and that `rochetValue` is the smallest indirect utility which vanishes at `θ₀`.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- The sum of the utility changes when the type moves along `s 0, …, s k` and the alternative is
in each step the one chosen for the earlier type (Börgers, p. 99). -/
def pathSum (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (u (q (s i)) (s (i + 1)) - u (q (s i)) (s i))

/-- Cyclical monotonicity in terms of `pathSum`. -/
theorem cyclicallyMonotone_iff_pathSum {u : A → Θ → ℝ} {q : Θ → A} :
    CyclicallyMonotone u q ↔ ∀ (k : ℕ) (s : ℕ → Θ), s k = s 0 → pathSum u q s k ≤ 0 :=
  Iff.rfl

theorem pathSum_congr {u : A → Θ → ℝ} {q : Θ → A} {s s' : ℕ → Θ} {k : ℕ}
    (h : ∀ i ≤ k, s i = s' i) : pathSum u q s k = pathSum u q s' k := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [h i hi.le, h (i + 1) hi]

/-- Appending the type `θ` to a sequence. -/
theorem pathSum_append (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (k : ℕ) (θ : Θ) :
    pathSum u q (fun i => if i ≤ k then s i else θ) (k + 1) =
      pathSum u q s k + (u (q (s k)) θ - u (q (s k)) (s k)) := by
  unfold pathSum
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp [hi.le, Nat.succ_le_of_lt hi]
  · simp

/-- Text after Definition 5.5 (Börgers, p. 99): weak monotonicity is the condition of cyclical
monotonicity for sequences of length three. -/
theorem claim_5_4_length_three {u : A → Θ → ℝ} {q : Θ → A} :
    WeaklyMonotone u q ↔ ∀ s : ℕ → Θ, s 2 = s 0 → pathSum u q s 2 ≤ 0 := by
  rw [weaklyMonotone_iff_sum]
  constructor
  · intro h s hs
    have := h (s 0) (s 1)
    simp only [pathSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hs,
      Nat.reduceAdd]
    exact this
  · intro h θ₁ θ₂
    have := h (fun i => if i = 1 then θ₂ else θ₁) (by simp)
    simp [pathSum, Finset.sum_range_succ] at this
    linarith

/-- A cyclically monotone decision rule is weakly monotone (Börgers, p. 99). -/
theorem CyclicallyMonotone.weaklyMonotone {u : A → Θ → ℝ} {q : Θ → A}
    (h : CyclicallyMonotone u q) : WeaklyMonotone u q :=
  claim_5_4_length_three.2 fun s hs => h 2 s hs

/-- Along any sequence the sum of the utility changes is at most the change of the indirect utility
of an incentive-compatible mechanism: the sum of the inequalities (5.9) (Börgers, p. 100). -/
theorem pathSum_le_indirect {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ}
    (h : IsIncentiveCompatible u q t) (s : ℕ → Θ) (k : ℕ) :
    pathSum u q s k ≤ (u (q (s k)) (s k) - t (s k)) - (u (q (s 0)) (s 0) - t (s 0)) := by
  induction k with
  | zero => simp [pathSum]
  | succ k ih =>
    unfold pathSum at ih ⊢
    rw [Finset.sum_range_succ]
    linarith [h (s (k + 1)) (s k)]

/-- **Proposition 5.2**, necessity (Börgers, p. 100): an implementable rule is cyclically
monotone. -/
theorem proposition_5_2_necessity {u : A → Θ → ℝ} {q : Θ → A} (h : Implementable u q) :
    CyclicallyMonotone u q := by
  obtain ⟨t, ht⟩ := h
  intro k s hs
  have := pathSum_le_indirect ht s k
  rw [hs, sub_self] at this
  exact this

/-- The sums in the definition (5.12) of `V θ`: over the sequences with at least two members which
start at `θ₀` and end at `θ` (Börgers, p. 101). -/
def pathValues (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) : Set ℝ :=
  {w | ∃ (k : ℕ) (s : ℕ → Θ), 1 ≤ k ∧ s 0 = θ₀ ∧ s k = θ ∧ pathSum u q s k = w}

/-- **The function `V` of (5.12)** (Börgers, p. 101), for the fixed type `θ₀`. -/
noncomputable def rochetValue (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) : ℝ :=
  sSup (pathValues u q θ₀ θ)

/-- The sequence `(θ₀, θ)` contributes the utility change of its single step. -/
theorem direct_mem_pathValues (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) :
    u (q θ₀) θ - u (q θ₀) θ₀ ∈ pathValues u q θ₀ θ :=
  ⟨1, fun i => if i = 0 then θ₀ else θ, le_rfl, by simp, by simp, by simp [pathSum]⟩

/-- Extension of a sequence which ends at `θ'` by one more type `θ`. -/
theorem append_mem_pathValues {u : A → Θ → ℝ} {q : Θ → A} {θ₀ θ' : Θ} {w : ℝ}
    (hw : w ∈ pathValues u q θ₀ θ') (θ : Θ) :
    w + (u (q θ') θ - u (q θ') θ') ∈ pathValues u q θ₀ θ := by
  obtain ⟨k, s, hk, h0, h1, rfl⟩ := hw
  refine ⟨k + 1, fun i => if i ≤ k then s i else θ, by omega, by simpa using h0, by simp, ?_⟩
  rw [pathSum_append, h1]

/-- **Display (5.15)** (Börgers, p. 101): under cyclical monotonicity the sums which define `V θ`
are bounded above by `u (q θ) θ - u (q θ) θ₀`. -/
theorem equation_5_15 {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q) {θ₀ θ : Θ} {w : ℝ}
    (hw : w ∈ pathValues u q θ₀ θ) : w ≤ u (q θ) θ - u (q θ) θ₀ := by
  obtain ⟨k, s, -, h0, h1, h2⟩ := append_mem_pathValues hw θ₀
  have := h k s (h1.trans h0.symm)
  change pathSum u q s k ≤ 0 at this
  linarith

/-- The function `V` is well defined (Börgers, p. 101): the sums are bounded above. -/
theorem claim_5_4_value_finite {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q)
    (θ₀ θ : Θ) : (pathValues u q θ₀ θ).Nonempty ∧ BddAbove (pathValues u q θ₀ θ) :=
  ⟨⟨_, direct_mem_pathValues u q θ₀ θ⟩, ⟨_, fun _ hw => equation_5_15 h hw⟩⟩

/-- `V` vanishes at the fixed type (Börgers, p. 101). -/
theorem claim_5_4_value_zero {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q) (θ₀ : Θ) :
    rochetValue u q θ₀ θ₀ = 0 := by
  apply le_antisymm
  · refine csSup_le (claim_5_4_value_finite h θ₀ θ₀).1 fun w hw => ?_
    simpa using equation_5_15 h hw
  · refine le_csSup (claim_5_4_value_finite h θ₀ θ₀).2 ?_
    simpa using direct_mem_pathValues u q θ₀ θ₀

/-- **Display (5.17)** (Börgers, p. 102): the inequality of `V` which is equivalent to incentive
compatibility. -/
theorem equation_5_17 {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q) (θ₀ θ θ' : Θ) :
    rochetValue u q θ₀ θ' + u (q θ') θ - u (q θ') θ' ≤ rochetValue u q θ₀ θ := by
  have : rochetValue u q θ₀ θ' ≤ rochetValue u q θ₀ θ - (u (q θ') θ - u (q θ') θ') := by
    refine csSup_le (claim_5_4_value_finite h θ₀ θ').1 fun w hw => ?_
    have := le_csSup (claim_5_4_value_finite h θ₀ θ).2 (append_mem_pathValues hw θ)
    unfold rochetValue
    linarith
  linarith

/-- **The transfers (5.16)** of Rochet's proof (Börgers, p. 102). -/
noncomputable def rochetTransfer (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) : ℝ :=
  u (q θ) θ - rochetValue u q θ₀ θ

/-- With the transfers (5.16) the utility of a truthful report is `V θ` (Börgers, p. 102). -/
theorem equation_5_16 (u : A → Θ → ℝ) (q : Θ → A) (θ₀ θ : Θ) :
    u (q θ) θ - rochetTransfer u q θ₀ θ = rochetValue u q θ₀ θ := by
  unfold rochetTransfer
  ring

/-- **Proposition 5.2**, sufficiency with the book's transfers (Börgers, pp. 101-102): if `q` is
cyclically monotone, the transfers (5.16) make it incentive-compatible. -/
theorem proposition_5_2_sufficiency {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q)
    (θ₀ : Θ) : IsIncentiveCompatible u q (rochetTransfer u q θ₀) := by
  intro θ θ'
  have := equation_5_17 h θ₀ θ θ'
  unfold rochetTransfer
  linarith

/-- **Proposition 5.2** (Rochet; Börgers, p. 100). A decision rule is implementable if and only if
it is cyclically monotone. Nothing is assumed about the alternatives and the types. -/
theorem proposition_5_2 (u : A → Θ → ℝ) (q : Θ → A) :
    Implementable u q ↔ CyclicallyMonotone u q := by
  refine ⟨proposition_5_2_necessity, fun h => ?_⟩
  rcases isEmpty_or_nonempty Θ with _ | ⟨⟨θ₀⟩⟩
  · exact ⟨fun _ => 0, fun θ => isEmptyElim θ⟩
  · exact ⟨_, proposition_5_2_sufficiency h θ₀⟩

/-- The function `V` is the smallest indirect utility: in every incentive-compatible mechanism with
rule `q` the utility of `θ` exceeds that of `θ₀` by at least `V θ`. -/
theorem rochetValue_le {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ} (h : IsIncentiveCompatible u q t)
    (θ₀ θ : Θ) : rochetValue u q θ₀ θ ≤ (u (q θ) θ - t θ) - (u (q θ₀) θ₀ - t θ₀) := by
  refine csSup_le ⟨_, direct_mem_pathValues u q θ₀ θ⟩ ?_
  rintro w ⟨k, s, -, h0, h1, rfl⟩
  simpa only [h0, h1] using pathSum_le_indirect h s k

/-- The upper bound which corresponds to `rochetValue_le`, with the roles of the two types
exchanged. -/
theorem le_neg_rochetValue {u : A → Θ → ℝ} {q : Θ → A} {t : Θ → ℝ}
    (h : IsIncentiveCompatible u q t) (θ₀ θ : Θ) :
    (u (q θ) θ - t θ) - (u (q θ₀) θ₀ - t θ₀) ≤ -rochetValue u q θ θ₀ := by
  linarith [rochetValue_le h θ θ₀]

/-- **Display (5.8)** (Börgers, p. 100): in the example of Figure 5.1 the sum along the sequence
`θ¹, θ³, θ², θ¹` is `3`. -/
theorem equation_5_8 :
    pathSum (figureUtility 1) middleRule (fun i => ![0, 2, 1, 0] (Fin.ofNat 4 i)) 3 = 3 := by
  simp only [pathSum, Finset.sum_range_succ, Finset.sum_range_zero]
  change (0 : ℝ) + (1 - 0) + (1 - 0) + (1 - 0) = 3
  norm_num

/-- The rule of Figure 5.1 is not cyclically monotone (Börgers, p. 100). -/
theorem claim_5_4_example_not_cyclicallyMonotone :
    ¬ CyclicallyMonotone (figureUtility 1) middleRule := by
  intro h
  have := h 3 (fun i => ![0, 2, 1, 0] (Fin.ofNat 4 i)) rfl
  have h' := equation_5_8
  unfold pathSum at h'
  linarith

/-- If a sequence takes the same value at the positions `i` and `i + d`, its sum splits into the sum
of the shorter sequence without the detour and the sum of the detour. -/
theorem pathSum_split (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (i d r : ℕ) (h : s i = s (i + d)) :
    pathSum u q s (i + d + r) =
      pathSum u q (fun m => if m ≤ i then s m else s (m + d)) (i + r) +
        pathSum u q (fun m => s (i + m)) d := by
  unfold pathSum
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range i,
      (u (q ((fun m => if m ≤ i then s m else s (m + d)) x))
          ((fun m => if m ≤ i then s m else s (m + d)) (x + 1)) -
        u (q ((fun m => if m ≤ i then s m else s (m + d)) x))
          ((fun m => if m ≤ i then s m else s (m + d)) x)) =
      ∑ x ∈ Finset.range i, (u (q (s x)) (s (x + 1)) - u (q (s x)) (s x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    simp [hx.le, Nat.succ_le_of_lt hx]
  have h2 : ∀ x, (fun m => if m ≤ i then s m else s (m + d)) (i + x) = s (i + d + x) := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simpa using h
    · have : ¬ i + x ≤ i := by omega
      simp only [this, ite_false]
      congr 1
      omega
  have h3 : ∑ x ∈ Finset.range r,
      (u (q ((fun m => if m ≤ i then s m else s (m + d)) (i + x)))
          ((fun m => if m ≤ i then s m else s (m + d)) (i + x + 1)) -
        u (q ((fun m => if m ≤ i then s m else s (m + d)) (i + x)))
          ((fun m => if m ≤ i then s m else s (m + d)) (i + x))) =
      ∑ x ∈ Finset.range r,
        (u (q (s (i + d + x))) (s (i + d + x + 1)) - u (q (s (i + d + x))) (s (i + d + x))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h2 x, show i + x + 1 = i + (x + 1) by omega, h2 (x + 1)]
    rfl
  rw [h1, h3]
  simp only [Nat.add_assoc]
  ring

/-- **Cycles without repetitions suffice**: the inequality of cyclical monotonicity needs to be
checked only for sequences whose members, except the last one, are different. -/
theorem cyclicallyMonotone_iff_injective {u : A → Θ → ℝ} {q : Θ → A} :
    CyclicallyMonotone u q ↔ ∀ (k : ℕ) (s : ℕ → Θ), s k = s 0 →
      (∀ i < k, ∀ j < k, s i = s j → i = j) → pathSum u q s k ≤ 0 := by
  refine ⟨fun h k s hs _ => h k s hs, fun h k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    change pathSum u q s k ≤ 0
    by_cases hinj : ∀ i < k, ∀ j < k, s i = s j → i = j
    · exact h k s hs hinj
    push Not at hinj
    have : ∃ i j, i < j ∧ j < k ∧ s i = s j := by
      obtain ⟨i, hi, j, hj, he, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨i, j, hlt, hj, he⟩
      · exact ⟨j, i, hlt, hi, he.symm⟩
    obtain ⟨i, j, hij, hjk, he⟩ := this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have he' : s i = s (i + (d + 1)) := he
    have e : i + d + 1 + r + 1 = i + (d + 1) + (r + 1) := by omega
    rw [e, pathSum_split u q s i (d + 1) (r + 1) he']
    have h1 := ih (d + 1) (by omega) (fun m => s (i + m)) (by simpa using he'.symm)
    have h2 := ih (i + (r + 1)) (by omega) (fun m => if m ≤ i then s m else s (m + (d + 1))) (by
      have : ¬ i + (r + 1) ≤ i := by omega
      simp only [this, ite_false, Nat.zero_le, ite_true]
      rw [← hs]
      congr 1
      omega)
    exact add_nonpos h2 h1

/-- **Permutation form** for a finite type space: a rule is cyclically monotone if and only if no
permutation of the types increases the sum of the utilities of the assigned alternatives. -/
theorem cyclicallyMonotone_iff_perm [Fintype Θ] {u : A → Θ → ℝ} {q : Θ → A} :
    CyclicallyMonotone u q ↔
      ∀ σ : Equiv.Perm Θ, ∑ θ, u (q θ) (σ θ) ≤ ∑ θ, u (q θ) θ := by
  classical
  constructor
  · intro h σ
    obtain ⟨t, ht⟩ := (proposition_5_2 u q).2 h
    have h1 : ∑ θ, (u (q θ) (σ θ) - t θ) ≤ ∑ θ, (u (q (σ θ)) (σ θ) - t (σ θ)) :=
      Finset.sum_le_sum fun θ _ => ht (σ θ) θ
    rw [Equiv.sum_comp σ (fun θ => u (q θ) θ - t θ), Finset.sum_sub_distrib,
      Finset.sum_sub_distrib] at h1
    linarith
  · intro h
    rw [cyclicallyMonotone_iff_injective]
    intro k s hs hinj
    rcases k with _ | n
    · simp [pathSum]
    let e : Fin (n + 1) ↪ Θ := ⟨fun i => s i, fun i j hij => Fin.ext (hinj i i.2 j j.2 hij)⟩
    have hσ := h ((finRotate (n + 1)).viaEmbedding e)
    rw [← sub_nonpos, ← Finset.sum_sub_distrib] at hσ
    have key : pathSum u q s (n + 1) =
        ∑ θ, (u (q θ) ((finRotate (n + 1)).viaEmbedding e θ) - u (q θ) θ) := by
      unfold pathSum
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => u (q (s i)) (s (i + 1)) - u (q (s i)) (s i)) (n + 1)]
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro θ hθ
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hθ, sub_self]
      · intro i
        rw [Equiv.Perm.viaEmbedding_apply]
        have : s ((i : ℕ) + 1) = e (finRotate (n + 1) i) := by
          change _ = s (finRotate (n + 1) i : Fin (n + 1))
          rw [coe_finRotate]
          split_ifs with hi
          · rw [hi, Fin.val_last, hs]
          · rfl
        rw [this]
        rfl
    rw [key]
    exact hσ

/-- **Implementability is a property of the finite sets of types**: a rule is implementable if and
only if its restriction to every finite set of types is implementable. -/
theorem implementable_iff_finite_subsets {u : A → Θ → ℝ} {q : Θ → A} :
    Implementable u q ↔ ∀ F : Finset Θ, Implementable (fun a (θ : F) => u a θ) (fun θ => q θ) := by
  classical
  refine ⟨fun h F => h.comp Subtype.val, fun h => (proposition_5_2 u q).2 fun k s hs => ?_⟩
  let F : Finset Θ := (Finset.range (k + 1)).image s
  have hF : ∀ i, s (min i k) ∈ F := fun i =>
    Finset.mem_image_of_mem s (Finset.mem_range.2 (by omega))
  have h1 := (proposition_5_2 _ _).1 (h F) k (fun i => ⟨s (min i k), hF i⟩)
    (Subtype.ext (by simpa using hs))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h1
  have hi := Finset.mem_range.1 hi
  simp [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries as alternatives

Börgers, Section 5.5 (pp. 102-103). The alternatives are the lotteries over a finite set `ι` of
outcomes and a type is the vector of its Bernoulli utilities, so the utility is the scalar product.
Proposition 5.3: a rule on a convex type space is implementable if and only if it is a subgradient
of a convex function on the type space.

The book assumes that the type space is convex so that a convex function on it makes sense. Without
convexity the characterisation holds with a convex function on the convex hull of the type space,
for all rules with values in `ℝ^ι`, and for rules with bounded values, in particular lotteries, with
a finite convex function on the whole space. For unbounded values the whole space is not possible.

A function on the type space is represented by a function on `ι → ℝ` of which only the values on the
set in the statement matter.
-/

namespace Borgers.IncentiveCompatibility

variable {ι : Type*} [Fintype ι]

/-- The lotteries over the finite set `ι` of outcomes (Börgers, p. 102): the vectors of nonnegative
probabilities with sum one. -/
abbrev Lottery (ι : Type*) [Fintype ι] : Type _ := {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The utility `p · θ` of the alternative `p` for the type `θ` in the set `Θ` of vectors. -/
def linearUtility (Θ : Set (ι → ℝ)) (p : ι → ℝ) (θ : Θ) : ℝ := ∑ i, p i * θ.1 i

/-- The expected utility of the lottery `p` over the outcomes `ι` for the type `θ`, the vector of
Bernoulli utilities (Börgers, p. 102). -/
def lotteryUtility (Θ : Set (ι → ℝ)) (p : Lottery ι) (θ : Θ) : ℝ := ∑ i, p.1 i * θ.1 i

/-- The vector `g` is a subgradient at `x` of the function `f` with domain `S` (Börgers, p. 103,
after Rockafellar). -/
def IsSubgradientOn (f : (ι → ℝ) → ℝ) (S : Set (ι → ℝ)) (g x : ι → ℝ) : Prop :=
  ∀ z ∈ S, f x + ∑ i, g i * (z i - x i) ≤ f z

omit [Fintype ι] in
/-- **Display (5.18)** (Börgers, p. 102), for arbitrary alternatives and types: incentive
compatibility says that the utility of the truthful report is the maximum over all reports. -/
theorem equation_5_18 {A Θ : Type*} (u : A → Θ → ℝ) (q : Θ → A) (t : Θ → ℝ) :
    IsIncentiveCompatible u q t ↔
      ∀ θ, IsGreatest (Set.range fun θ' => u (q θ') θ - t θ') (u (q θ) θ - t θ) := by
  constructor
  · rintro h θ
    refine ⟨⟨θ, rfl⟩, ?_⟩
    rintro _ ⟨θ', rfl⟩
    exact h θ θ'
  · exact fun h θ θ' => (h θ).2 ⟨θ', rfl⟩

/-- **Display (5.19)** (Börgers, p. 103): with `U θ = q θ · θ - t θ`, incentive compatibility is
equivalent to the subgradient inequalities for `q`. -/
theorem equation_5_19 {Θ : Set (ι → ℝ)} (q : Θ → ι → ℝ) (t : Θ → ℝ) (U : (ι → ℝ) → ℝ)
    (hU : ∀ θ : Θ, U θ = ∑ i, q θ i * θ.1 i - t θ) :
    IsIncentiveCompatible (linearUtility Θ) q t ↔ ∀ θ : Θ, IsSubgradientOn U Θ (q θ) θ := by
  have key : ∀ θ θ' : Θ, U θ + ∑ i, q θ i * (θ'.1 i - θ.1 i) = ∑ i, q θ i * θ'.1 i - t θ := by
    intro θ θ'
    rw [hU θ]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  constructor
  · intro h θ z hz
    have h1 := key θ ⟨z, hz⟩
    have h2 := h ⟨z, hz⟩ θ
    have h3 := hU ⟨z, hz⟩
    simp only [linearUtility] at h1 h2 h3
    linarith
  · intro h θ θ'
    have h1 := key θ' θ
    have h2 := h θ' θ θ.2
    have h3 := hU θ
    simp only [linearUtility]
    linarith

/-- The transfers of the proof of Proposition 5.3 (Börgers, p. 103): if `q` is a subgradient of
`U` on the type space, then `t θ = q θ · θ - U θ` makes `q` incentive-compatible, and `U` is the
utility of a truthful report. Convexity is not used. -/
theorem proposition_5_3_transfer {Θ : Set (ι → ℝ)} (q : Θ → ι → ℝ) (U : (ι → ℝ) → ℝ)
    (h : ∀ θ : Θ, IsSubgradientOn U Θ (q θ) θ) :
    IsIncentiveCompatible (linearUtility Θ) q (fun θ => ∑ i, q θ i * θ.1 i - U θ) :=
  (equation_5_19 q _ U fun _ => by ring).2 h

/-- The supremum of the affine functions `z ↦ q θ · z - t θ` over all reports `θ`. On the type space
it is the utility of the agent (Börgers, pp. 102-103). -/
noncomputable def reportEnvelope {Θ : Set (ι → ℝ)} (q : Θ → ι → ℝ) (t : Θ → ℝ) (z : ι → ℝ) : ℝ :=
  ⨆ θ : Θ, (∑ i, q θ i * z i - t θ)

/-- The points at which the supremum in `reportEnvelope` is finite. -/
def envelopeDomain {Θ : Set (ι → ℝ)} (q : Θ → ι → ℝ) (t : Θ → ℝ) : Set (ι → ℝ) :=
  {z | BddAbove (Set.range fun θ : Θ => ∑ i, q θ i * z i - t θ)}

theorem affine_combination {a b : ℝ} (hab : a + b = 1) (g x y : ι → ℝ) (c : ℝ) :
    ∑ i, g i * (a • x + b • y) i - c =
      a * (∑ i, g i * x i - c) + b * (∑ i, g i * y i - c) := by
  have h1 : ∑ i, g i * (a • x + b • y) i = a * ∑ i, g i * x i + b * ∑ i, g i * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  linear_combination c * hab

/-- The supremum of affine functions is finite on a convex set and convex there (Börgers, p. 103:
a maximum of linear functions is convex). -/
theorem reportEnvelope_convexOn {Θ : Set (ι → ℝ)} [Nonempty Θ] (q : Θ → ι → ℝ) (t : Θ → ℝ) :
    ConvexOn ℝ (envelopeDomain q t) (reportEnvelope q t) := by
  have key : ∀ x ∈ envelopeDomain q t, ∀ y ∈ envelopeDomain q t, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → ∀ θ : Θ, ∑ i, q θ i * (a • x + b • y) i - t θ ≤
        a * reportEnvelope q t x + b * reportEnvelope q t y := by
    intro x hx y hy a b ha hb hab θ
    rw [affine_combination hab]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup hx θ) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup hy θ) hb)
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨a * reportEnvelope q t x + b * reportEnvelope q t y, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact key x hx y hy a b ha hb hab θ
  · intro x hx y hy a b ha hb hab
    exact ciSup_le fun θ => key x hx y hy a b ha hb hab θ

/-- In an incentive-compatible mechanism the supremum is finite on the type space and equals the
utility of a truthful report. -/
theorem reportEnvelope_eq {Θ : Set (ι → ℝ)} {q : Θ → ι → ℝ} {t : Θ → ℝ}
    (h : IsIncentiveCompatible (linearUtility Θ) q t) (θ : Θ) :
    θ.1 ∈ envelopeDomain q t ∧ reportEnvelope q t θ = ∑ i, q θ i * θ.1 i - t θ := by
  have h1 := (equation_5_18 _ _ _).1 h θ
  exact ⟨⟨_, h1.2⟩, h1.csSup_eq⟩

/-- The rule of an incentive-compatible mechanism is a subgradient of the supremum on the whole set
where this is finite. -/
theorem reportEnvelope_subgradient {Θ : Set (ι → ℝ)} {q : Θ → ι → ℝ} {t : Θ → ℝ}
    (h : IsIncentiveCompatible (linearUtility Θ) q t) (θ : Θ) :
    IsSubgradientOn (reportEnvelope q t) (envelopeDomain q t) (q θ) θ := by
  intro z hz
  have h1 : ∑ i, q θ i * z i - t θ ≤ reportEnvelope q t z := le_ciSup hz θ
  rw [(reportEnvelope_eq h θ).2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem IsSubgradientOn.mono {f : (ι → ℝ) → ℝ} {S S' : Set (ι → ℝ)} {g x : ι → ℝ}
    (h : IsSubgradientOn f S g x) (hS : S' ⊆ S) : IsSubgradientOn f S' g x :=
  fun z hz => h z (hS hz)

/-- The utility of truthful reports in an incentive-compatible mechanism is a convex function of the
type if the type space is convex (Börgers, p. 103). -/
theorem claim_5_5_utility_convex {Θ : Set (ι → ℝ)} (hΘ : Convex ℝ Θ) {q : Θ → ι → ℝ} {t : Θ → ℝ}
    (h : IsIncentiveCompatible (linearUtility Θ) q t) (U : (ι → ℝ) → ℝ)
    (hU : ∀ θ : Θ, U θ = ∑ i, q θ i * θ.1 i - t θ) : ConvexOn ℝ Θ U := by
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨convex_empty, by simp⟩
  have : Nonempty Θ := hne.to_subtype
  refine ((reportEnvelope_convexOn q t).subset (fun z hz => (reportEnvelope_eq h ⟨z, hz⟩).1)
    hΘ).congr fun z hz => ?_
  rw [(reportEnvelope_eq h ⟨z, hz⟩).2, hU ⟨z, hz⟩]

/-- **Proposition 5.3 for linear utility on an arbitrary type space.** For every set `Θ` of vectors
and every rule with values in `ℝ^ι`, the rule is implementable if and only if it is a subgradient of
a convex function on the convex hull of `Θ`. -/
theorem proposition_5_3_convexHull {Θ : Set (ι → ℝ)} (q : Θ → ι → ℝ) :
    Implementable (linearUtility Θ) q ↔ ∃ U : (ι → ℝ) → ℝ, ConvexOn ℝ (convexHull ℝ Θ) U ∧
      ∀ θ : Θ, IsSubgradientOn U (convexHull ℝ Θ) (q θ) θ := by
  constructor
  · rintro ⟨t, ht⟩
    rcases Θ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, convexOn_const 0 (convex_convexHull ℝ _), fun θ => θ.2.elim⟩
    have : Nonempty Θ := hne.to_subtype
    have hconv := reportEnvelope_convexOn q t
    have hsub : convexHull ℝ Θ ⊆ envelopeDomain q t :=
      convexHull_min (fun z hz => (reportEnvelope_eq ht ⟨z, hz⟩).1) hconv.1
    exact ⟨reportEnvelope q t, hconv.subset hsub (convex_convexHull ℝ _),
      fun θ => (reportEnvelope_subgradient ht θ).mono hsub⟩
  · rintro ⟨U, -, hU⟩
    exact ⟨_, proposition_5_3_transfer q U fun θ => (hU θ).mono (subset_convexHull ℝ Θ)⟩

/-- **Proposition 5.3 on the whole space**, for rules with bounded values and an arbitrary type
space: the rule is implementable if and only if it is a subgradient of a finite convex function on
`ℝ^ι`. -/
theorem proposition_5_3_univ {Θ : Set (ι → ℝ)} (q : Θ → ι → ℝ) {C : ℝ}
    (hq : ∀ θ i, |q θ i| ≤ C) :
    Implementable (linearUtility Θ) q ↔ ∃ U : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ U ∧
      ∀ θ : Θ, IsSubgradientOn U Set.univ (q θ) θ := by
  constructor
  · rintro ⟨t, ht⟩
    rcases Θ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, convexOn_const 0 convex_univ, fun θ => θ.2.elim⟩
    have : Nonempty Θ := hne.to_subtype
    obtain ⟨θ₀⟩ := this
    have hdom : envelopeDomain q t = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      refine ⟨∑ i, q θ₀ i * θ₀.1 i - t θ₀ + ∑ i, C * |z i - θ₀.1 i|, ?_⟩
      rintro _ ⟨θ, rfl⟩
      have h1 := ht θ₀ θ
      simp only [linearUtility] at h1
      have h2 : ∑ i, q θ i * z i - ∑ i, q θ i * θ₀.1 i ≤ ∑ i, C * |z i - θ₀.1 i| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hq θ i) (abs_nonneg _)
      change ∑ i, q θ i * z i - t θ ≤ _
      linarith
    have : Nonempty Θ := ⟨θ₀⟩
    exact ⟨reportEnvelope q t, hdom ▸ reportEnvelope_convexOn q t,
      fun θ => hdom ▸ reportEnvelope_subgradient ht θ⟩
  · rintro ⟨U, -, hU⟩
    exact ⟨_, proposition_5_3_transfer q U fun θ => (hU θ).mono (Set.subset_univ Θ)⟩

/-- **Proposition 5.3** (Börgers, p. 103). Let the alternatives be the lotteries over the finite set
`ι` of outcomes and let the type space be a convex set of vectors of Bernoulli utilities. A decision
rule is implementable if and only if there is a convex function `U` on the type space such that
`q θ` is a subgradient of `U` at `θ` for every type `θ`. -/
theorem proposition_5_3 {Θ : Set (ι → ℝ)} (hΘ : Convex ℝ Θ) (q : Θ → Lottery ι) :
    Implementable (lotteryUtility Θ) q ↔ ∃ U : (ι → ℝ) → ℝ, ConvexOn ℝ Θ U ∧
      ∀ θ : Θ, IsSubgradientOn U Θ (q θ).1 θ := by
  have h := proposition_5_3_convexHull (Θ := Θ) fun θ => (q θ).1
  rw [hΘ.convexHull_eq] at h
  exact h

/-- Proposition 5.3 without convexity of the type space: for lotteries the convex function can
always be chosen finite on the whole space of utility vectors. -/
theorem proposition_5_3_lotteries_univ {Θ : Set (ι → ℝ)} (q : Θ → Lottery ι) :
    Implementable (lotteryUtility Θ) q ↔ ∃ U : (ι → ℝ) → ℝ, ConvexOn ℝ Set.univ U ∧
      ∀ θ : Θ, IsSubgradientOn U Set.univ (q θ).1 θ := by
  refine proposition_5_3_univ (Θ := Θ) (fun θ => (q θ).1) (C := 1) fun θ i => ?_
  rw [abs_of_nonneg ((q θ).2.1 i)]
  exact (Finset.single_le_sum (fun j _ => (q θ).2.1 j) (Finset.mem_univ i)).trans_eq (q θ).2.2

/-- Text after Proposition 5.3 (Börgers, p. 103, Rockafellar's Theorem 24.8): on a convex type
space a rule is cyclically monotone for the scalar product if and only if it is a subgradient of a
convex function. -/
theorem claim_5_5_rockafellar {Θ : Set (ι → ℝ)} (hΘ : Convex ℝ Θ) (q : Θ → ι → ℝ) :
    CyclicallyMonotone (linearUtility Θ) q ↔ ∃ U : (ι → ℝ) → ℝ, ConvexOn ℝ Θ U ∧
      ∀ θ : Θ, IsSubgradientOn U Θ (q θ) θ := by
  have h := proposition_5_3_convexHull (Θ := Θ) q
  rw [hΘ.convexHull_eq] at h
  rw [← proposition_5_2, h]

/-- The type space `[0, 1)` of the example `unboundedRule`, as a set of vectors with one entry. -/
def halfOpenTypes : Set (Unit → ℝ) := {θ | 0 ≤ θ () ∧ θ () < 1}

/-- The rule `1 / (1 - θ)` on `[0, 1)`. -/
noncomputable def unboundedRule (θ : halfOpenTypes) : Unit → ℝ := fun _ => 1 / (1 - θ.1 ())

/-- For rules with unbounded values the convex function of `proposition_5_3_convexHull` need not
extend to a finite convex function on the whole space with the same subgradients: the rule
`1 / (1 - θ)` on `[0, 1)` is implementable, but no function on the whole space has it as a
subgradient. -/
theorem proposition_5_3_univ_needs_bounded :
    Implementable (linearUtility halfOpenTypes) unboundedRule ∧
      ¬ ∃ U : (Unit → ℝ) → ℝ, ∀ θ : halfOpenTypes,
        IsSubgradientOn U Set.univ (unboundedRule θ) θ := by
  constructor
  · refine ⟨fun θ => 1 / (1 - θ.1 ()) + Real.log (1 - θ.1 ()), fun θ θ' => ?_⟩
    have h1 : 0 < 1 - θ.1 () := by linarith [θ.2.2]
    have h2 : 0 < 1 - θ'.1 () := by linarith [θ'.2.2]
    have h3 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at h3
    have h4 : 1 / (1 - θ'.1 ()) * θ.1 () - 1 / (1 - θ'.1 ()) =
        -((1 - θ.1 ()) / (1 - θ'.1 ())) := by ring
    have h5 : 1 / (1 - θ.1 ()) * θ.1 () - 1 / (1 - θ.1 ()) = -1 := by
      field_simp
      ring
    simp only [linearUtility, unboundedRule, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit]
    linarith
  · rintro ⟨U, hU⟩
    let z : halfOpenTypes := ⟨fun _ => 0, by simp [halfOpenTypes]⟩
    have hz := hU z
    obtain ⟨n, hn⟩ := exists_nat_gt (U (fun _ => 2) - U (fun _ => 0))
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn1]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    let w : halfOpenTypes := ⟨fun _ => 1 - 1 / ((n : ℝ) + 1), by
      constructor
      · change 0 ≤ 1 - 1 / ((n : ℝ) + 1)
        linarith
      · change 1 - 1 / ((n : ℝ) + 1) < 1
        linarith⟩
    have h1 := hz w.1 (Set.mem_univ _)
    have h2 := hU w (fun _ => 2) (Set.mem_univ _)
    simp only [unboundedRule, Finset.univ_unique, Finset.sum_singleton,
      z, w, sub_sub_cancel, one_div_one_div, sub_zero, div_one, one_mul] at h1 h2
    have h3 : ((n : ℝ) + 1) * (2 - (1 - 1 / ((n : ℝ) + 1))) = n + 2 := by
      field_simp
      ring
    linarith

/-- The rule which gives a type with two Bernoulli utilities its better outcome for sure, the first
one in case of a tie. -/
noncomputable def betterOutcomeRule (θ : (Set.univ : Set (Fin 2 → ℝ))) : Lottery (Fin 2) :=
  if θ.1 1 ≤ θ.1 0 then ⟨![1, 0], by constructor <;> simp [Fin.forall_fin_two]⟩
  else ⟨![0, 1], by constructor <;> simp [Fin.forall_fin_two]⟩

/-- A concrete case of Proposition 5.3: the better outcome is implementable without transfers on the
convex set of all utility vectors, and it is a subgradient of a convex function there. -/
theorem proposition_5_3_instance :
    IsIncentiveCompatible (lotteryUtility Set.univ) betterOutcomeRule (fun _ => 0) ∧
      ∃ U : (Fin 2 → ℝ) → ℝ, ConvexOn ℝ Set.univ U ∧
        ∀ θ : (Set.univ : Set (Fin 2 → ℝ)),
          IsSubgradientOn U Set.univ (betterOutcomeRule θ).1 θ := by
  have h : IsIncentiveCompatible (lotteryUtility Set.univ) betterOutcomeRule (fun _ => 0) := by
    intro θ θ'
    have e : ∀ θ θ' : (Set.univ : Set (Fin 2 → ℝ)),
        lotteryUtility Set.univ (betterOutcomeRule θ') θ =
          if θ'.1 1 ≤ θ'.1 0 then θ.1 0 else θ.1 1 := by
      intro θ θ'
      unfold lotteryUtility betterOutcomeRule
      split_ifs <;> simp [Fin.sum_univ_two]
    rw [e, e]
    split_ifs <;> linarith
  exact ⟨h, (proposition_5_3 convex_univ _).1 ⟨_, h⟩⟩

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One-dimensional type spaces

Börgers, Section 5.6 (pp. 103-106). An order `R` on the set of alternatives induces the order
`HigherType u R` of the types; a type space is one-dimensional if any two different types are
comparable. The module contains Definitions 5.6-5.9, Propositions 5.4 and 5.5 and the claims of the
text about the order of types: it is transitive but often incomplete, monotone decision rules need
not be weakly monotone when it is incomplete, and a one-dimensional type space is embedded in the
real line by the utility difference of any two strictly ordered alternatives.

The set of types and the set of alternatives are arbitrary. A complete relation is reflexive, so the
book's "complete and transitive order" is a total preorder, in which ties are allowed.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- The relation `R` on the alternatives is complete and transitive (Börgers, p. 104). -/
structure IsCompleteTransitive (R : A → A → Prop) : Prop where
  complete : ∀ a b, R a b ∨ R b a
  transitive : ∀ a b c, R a b → R b c → R a c

/-- The strict part `P` of the order `R` (Börgers, p. 104). -/
def StrictPart (R : A → A → Prop) (a b : A) : Prop := R a b ∧ ¬ R b a

/-- The indifference part `I` of the order `R` (Börgers, p. 104). -/
def IndiffPart (R : A → A → Prop) (a b : A) : Prop := R a b ∧ R b a

/-- **Definition 5.6** (Börgers, p. 104). The type `θ` is higher than `θ'` relative to `R`: it
values every strictly higher alternative more relative to a lower one, and both types are
indifferent between alternatives which `R` ranks equally. -/
def HigherType (u : A → Θ → ℝ) (R : A → A → Prop) (θ θ' : Θ) : Prop :=
  (∀ a a', StrictPart R a a' → u a θ' - u a' θ' < u a θ - u a' θ) ∧
    ∀ a a', IndiffPart R a a' →
      u a θ - u a' θ = u a θ' - u a' θ' ∧ u a θ' - u a' θ' = 0

/-- **Definition 5.7** (Börgers, p. 105). The decision rule `q` is monotone with respect to `R`. -/
def MonotoneWrt (u : A → Θ → ℝ) (R : A → A → Prop) (q : Θ → A) : Prop :=
  ∀ θ θ', HigherType u R θ θ' → R (q θ) (q θ')

/-- **Definition 5.8** (Börgers, p. 105). The type space is one-dimensional with respect to `R`. -/
def OneDimensional (u : A → Θ → ℝ) (R : A → A → Prop) : Prop :=
  ∀ θ θ', θ ≠ θ' → HigherType u R θ θ' ∨ HigherType u R θ' θ

/-- **Definition 5.9** (Börgers, p. 106). The type space is bounded. -/
def BoundedTypeSpace (u : A → Θ → ℝ) : Prop :=
  ∃ c > 0, ∀ a a' θ, -c < u a' θ - u a θ ∧ u a' θ - u a θ < c

/-- In a complete order, an alternative which is not weakly higher is strictly lower. -/
theorem IsCompleteTransitive.strict_of_not {R : A → A → Prop} (hR : IsCompleteTransitive R)
    {a b : A} (h : ¬ R a b) : StrictPart R b a :=
  ⟨(hR.complete a b).resolve_left h, h⟩

/-- A complete relation is reflexive. -/
theorem IsCompleteTransitive.refl {R : A → A → Prop} (hR : IsCompleteTransitive R) (a : A) :
    R a a :=
  (hR.complete a a).elim id id

/-- The order induced on the alternatives by a real function is complete and transitive. -/
theorem isCompleteTransitive_of_function (f : A → ℝ) :
    IsCompleteTransitive (fun a b => f b ≤ f a) :=
  ⟨fun a b => le_total (f b) (f a), fun _ _ _ h₁ h₂ => h₂.trans h₁⟩

/-- The usual order of a linearly ordered set of alternatives is complete and transitive. -/
theorem isCompleteTransitive_ge {X : Type*} [LinearOrder X] :
    IsCompleteTransitive (fun a b : X => b ≤ a) :=
  ⟨fun a b => le_total b a, fun _ _ _ h₁ h₂ => h₂.trans h₁⟩

/-- **Proposition 5.4** (Börgers, p. 105). For every complete and transitive order `R` of the
alternatives, a weakly monotone decision rule is monotone with respect to `R`. -/
theorem proposition_5_4 {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    {q : Θ → A} (hq : WeaklyMonotone u q) : MonotoneWrt u R q := by
  intro θ θ' h
  by_contra hn
  have h1 := h.1 _ _ (hR.strict_of_not hn)
  have h2 := hq θ θ'
  linarith

/-- The step (5.21)-(5.22) of the proof of Proposition 5.5 (Börgers, p. 106): if `θ` is higher than
`θ'` and `a` is weakly higher than `a'`, then `θ` gains weakly more from `a` instead of `a'`. -/
theorem HigherType.diff_le {u : A → Θ → ℝ} {R : A → A → Prop} {θ θ' : Θ}
    (h : HigherType u R θ θ') {a a' : A} (ha : R a a') :
    u a θ' - u a' θ' ≤ u a θ - u a' θ := by
  by_cases h' : R a' a
  · exact (h.2 a a' ⟨ha, h'⟩).1.ge
  · exact (h.1 a a' ⟨ha, h'⟩).le

/-- **Proposition 5.5** (Börgers, p. 106). On a type space which is one-dimensional with respect to
`R`, a decision rule is weakly monotone if and only if it is monotone with respect to `R`. -/
theorem proposition_5_5 {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) (q : Θ → A) : WeaklyMonotone u q ↔ MonotoneWrt u R q := by
  refine ⟨proposition_5_4 hR, fun hq θ θ' => ?_⟩
  rcases eq_or_ne θ θ' with rfl | hne
  · exact le_rfl
  rcases hΘ θ θ' hne with h | h
  · exact h.diff_le (hq _ _ h)
  · have := h.diff_le (hq _ _ h)
    linarith

/-- The order of types is transitive (Börgers, p. 104: it is an order of the types). -/
theorem HigherType.trans {u : A → Θ → ℝ} {R : A → A → Prop} {θ₁ θ₂ θ₃ : Θ}
    (h : HigherType u R θ₁ θ₂) (h' : HigherType u R θ₂ θ₃) : HigherType u R θ₁ θ₃ :=
  ⟨fun a a' ha => (h'.1 a a' ha).trans (h.1 a a' ha), fun a a' ha =>
    ⟨(h.2 a a' ha).1.trans (h'.2 a a' ha).1, (h'.2 a a' ha).2⟩⟩

/-- The words "or both" in Definition 5.8 (Börgers, p. 105): two types are each higher than the
other only if `R` has no strictly ordered pair of alternatives. -/
theorem claim_5_6_or_both {u : A → Θ → ℝ} {R : A → A → Prop} {θ θ' : Θ}
    (h : HigherType u R θ θ') (h' : HigherType u R θ' θ) : ∀ a a', ¬ StrictPart R a a' :=
  fun a a' ha => lt_asymm (h.1 a a' ha) (h'.1 a a' ha)

/-- Text after Definition 5.8 (Börgers, pp. 105-106): on a one-dimensional type space the utility
difference of one strictly ordered pair of alternatives determines the order of the types. -/
theorem claim_5_6_marginal_utility_order {u : A → Θ → ℝ} {R : A → A → Prop}
    (hΘ : OneDimensional u R) {a a' : A} (ha : StrictPart R a' a) (θ θ' : Θ) :
    HigherType u R θ θ' ↔ u a' θ' - u a θ' < u a' θ - u a θ := by
  refine ⟨fun h => h.1 _ _ ha, fun h => ?_⟩
  have hne : θ ≠ θ' := by
    rintro rfl
    exact lt_irrefl _ h
  exact (hΘ θ θ' hne).resolve_right fun h' => lt_asymm h (h'.1 _ _ ha)

/-- Text after Definition 5.8 (Börgers, pp. 105-106): the utility difference of a strictly ordered
pair of alternatives is an injective map from a one-dimensional type space to the real line. -/
theorem claim_5_6_embedding {u : A → Θ → ℝ} {R : A → A → Prop}
    (hΘ : OneDimensional u R) {a a' : A} (ha : StrictPart R a' a) :
    Function.Injective fun θ => u a' θ - u a θ := by
  intro θ θ' h
  by_contra hne
  rcases hΘ θ θ' hne with h' | h'
  · exact absurd h (h'.1 _ _ ha).ne'
  · exact absurd h (h'.1 _ _ ha).ne

/-- Text after Definition 5.8 (Börgers, p. 106): on a one-dimensional type space, if one marginal
utility of `θ` is larger than that of `θ'`, then so are all marginal utilities. -/
theorem claim_5_6_all_marginal_utilities {u : A → Θ → ℝ} {R : A → A → Prop}
    (hΘ : OneDimensional u R) {a a' : A} (ha : StrictPart R a' a) {θ θ' : Θ}
    (h : u a' θ' - u a θ' < u a' θ - u a θ) :
    ∀ b b', StrictPart R b' b → u b' θ' - u b θ' < u b' θ - u b θ :=
  fun _ _ hb => ((claim_5_6_marginal_utility_order hΘ ha θ θ').2 h).1 _ _ hb

/-- If the order `R` ranks all alternatives equally, a type space with two types is one-dimensional
only if every type is indifferent between all alternatives. No embedding by utility differences is
possible then, so the text after Definition 5.8 needs a strictly ordered pair of alternatives. -/
theorem oneDimensional_of_no_strict_pair [Nontrivial Θ] {u : A → Θ → ℝ} {R : A → A → Prop}
    (hR : ∀ a b, R a b) : OneDimensional u R ↔ ∀ a a' θ, u a θ = u a' θ := by
  constructor
  · intro h a a' θ
    obtain ⟨θ', hne⟩ := exists_ne θ
    rcases h θ θ' hne.symm with h | h
    · have := h.2 a a' ⟨hR _ _, hR _ _⟩
      linarith [this.1, this.2]
    · have := h.2 a a' ⟨hR _ _, hR _ _⟩
      linarith [this.1, this.2]
  · intro h θ θ' _
    refine Or.inl ⟨fun a a' ha => absurd (hR _ _) ha.2, fun a a' _ => ?_⟩
    rw [h a a' θ, h a a' θ']
    simp

/-- A utility function with three alternatives and two types which the usual order of the
alternatives does not compare: only the first type gains from the middle alternative. -/
def incomparableUtility : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 0]]

/-- Text after Definition 5.6 (Börgers, p. 104): the order of the types can be incomplete, also when
`R` is a linear order of the alternatives. -/
theorem claim_5_6_order_incomplete :
    ¬ HigherType incomparableUtility (fun a b => b ≤ a) 0 1 ∧
      ¬ HigherType incomparableUtility (fun a b => b ≤ a) 1 0 := by
  constructor
  · intro h
    have h' : (0 : ℝ) - 0 < 0 - 1 := h.1 2 1 ⟨by decide, by decide⟩
    linarith
  · intro h
    have h' : (1 : ℝ) - 0 < 0 - 0 := h.1 1 0 ⟨by decide, by decide⟩
    linarith

/-- Text after Proposition 5.4 (Börgers, p. 105): without one-dimensionality the converse of
Proposition 5.4 fails. The rule gives the middle alternative to the wrong type. -/
theorem claim_5_6_converse_fails :
    IsCompleteTransitive (fun a b : Fin 3 => b ≤ a) ∧
      MonotoneWrt incomparableUtility (fun a b => b ≤ a) ![0, 1] ∧
      ¬ WeaklyMonotone incomparableUtility ![0, 1] := by
  refine ⟨isCompleteTransitive_ge, ?_, ?_⟩
  · intro θ θ' h
    fin_cases θ <;> fin_cases θ'
    · exact le_rfl
    · exact absurd h claim_5_6_order_incomplete.1
    · exact absurd h claim_5_6_order_incomplete.2
    · exact le_rfl
  · intro h
    have h' : (0 : ℝ) - 0 ≤ 0 - 1 := h 0 1
    linarith

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Implementability on one-dimensional type spaces

Börgers, Section 5.6 (pp. 106-108), Proposition 5.6: on a one-dimensional type space every monotone
decision rule is implementable. The module follows the book's payment scheme: the range of the rule
is a ladder `a 0, …, a n` of strictly increasing alternatives, the step `τ` from `a k` to `a (k+1)`
is the infimum of its value to the types which receive `a (k+1)`, and a type pays the sum of the
steps up to its own alternative.

The book simplifies by assuming that no two alternatives in the range are indifferent. Here the
ladder contains one member of each indifference class, so no simplification is needed. The scheme
does not need the boundedness of the type space (Definition 5.9): every infimum is bounded below by
the value of the step to any type on the rung below. The restriction to finite sets of alternatives
is not needed for the proposition either, because implementability is a property of the finite sets
of types; see `proposition_5_6_general`.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- The range of the rule `q`, up to indifference, is the ladder `a 0, …, a n` of strictly
increasing alternatives, and `κ θ` is the rung of the type `θ` (Börgers, p. 107, where the ladder is
`a¹, …, aⁿ`). -/
structure IsLadder (R : A → A → Prop) (q : Θ → A) (n : ℕ) (a : ℕ → A) (κ : Θ → ℕ) : Prop where
  strict : ∀ i j, i < j → j ≤ n → StrictPart R (a j) (a i)
  attained : ∀ k ≤ n, ∃ θ, κ θ = k
  index_le : ∀ θ, κ θ ≤ n
  indiff : ∀ θ, IndiffPart R (q θ) (a (κ θ))

/-- A nonempty finite set has a lowest member in a complete and transitive order. -/
theorem IsCompleteTransitive.exists_lowest {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (S : Finset A) (hS : S.Nonempty) : ∃ m ∈ S, ∀ s ∈ S, R s m := by
  classical
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image (fun x => (S.filter fun b => R x b).card) hS
  refine ⟨m, hm, fun s hs => ?_⟩
  by_contra h
  have hms := hR.strict_of_not h
  refine absurd (hmin s hs) (not_le.2 (Finset.card_lt_card ?_))
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨m, Finset.mem_filter.2 ⟨hm, hR.refl m⟩, fun h' => h (Finset.mem_filter.1 h').2⟩
  · intro b hb
    have hb := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨hb.1, hR.transitive _ _ _ hms.1 hb.2⟩

/-- Every nonempty finite set of alternatives is, up to indifference, a strictly increasing list. -/
theorem IsCompleteTransitive.exists_list {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (S : Finset A) (hS : S.Nonempty) : ∃ (n : ℕ) (a : ℕ → A), (∀ k ≤ n, a k ∈ S) ∧
      (∀ i j, i < j → j ≤ n → StrictPart R (a j) (a i)) ∧
        ∀ s ∈ S, ∃ k ≤ n, IndiffPart R s (a k) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨m, hm, hlow⟩ := hR.exists_lowest S hS
    by_cases hT : (S.filter fun s => ¬ R m s).Nonempty
    · have hsub : (S.filter fun s => ¬ R m s) ⊂ S :=
        Finset.filter_ssubset.2 ⟨m, hm, fun h => h (hR.refl m)⟩
      obtain ⟨n, a, ha, hstr, hcov⟩ := ih _ hsub hT
      have hmem : ∀ k ≤ n, a k ∈ S ∧ ¬ R m (a k) := fun k hk => Finset.mem_filter.1 (ha k hk)
      refine ⟨n + 1, fun k => if k = 0 then m else a (k - 1), ?_, ?_, ?_⟩
      · intro k hk
        by_cases h0 : k = 0
        · simpa [h0] using hm
        · simpa [h0] using (hmem (k - 1) (by omega)).1
      · intro i j hij hj
        have hj0 : j ≠ 0 := by omega
        by_cases h0 : i = 0
        · have := hmem (j - 1) (by omega)
          simpa [h0, hj0] using ⟨hlow _ this.1, this.2⟩
        · simpa [h0, hj0] using hstr (i - 1) (j - 1) (by omega) (by omega)
      · intro s hs
        by_cases h : R m s
        · exact ⟨0, by omega, by simpa using ⟨hlow s hs, h⟩⟩
        · obtain ⟨k, hk, hk'⟩ := hcov s (Finset.mem_filter.2 ⟨hs, h⟩)
          exact ⟨k + 1, by omega, by simpa using hk'⟩
    · refine ⟨0, fun _ => m, fun _ _ => hm, fun i j hij hj => by omega, fun s hs => ?_⟩
      refine ⟨0, le_rfl, hlow s hs, ?_⟩
      by_contra h
      exact hT ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩

/-- Every rule with finite range has a ladder. -/
theorem exists_ladder [Nonempty Θ] {R : A → A → Prop} (hR : IsCompleteTransitive R) (q : Θ → A)
    (hq : (Set.range q).Finite) : ∃ n a κ, IsLadder R q n a κ := by
  obtain ⟨n, a, ha, hstr, hcov⟩ := hR.exists_list hq.toFinset (by
    obtain ⟨θ⟩ := ‹Nonempty Θ›
    exact ⟨q θ, by simp⟩)
  have h1 : ∀ θ, ∃ k ≤ n, IndiffPart R (q θ) (a k) := fun θ => hcov (q θ) (by simp)
  choose κ hκ hκ' using h1
  refine ⟨n, a, κ, hstr, fun k hk => ?_, hκ, hκ'⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, q θ = a k := by simpa using ha k hk
  refine ⟨θ, ?_⟩
  have h2 := hκ' θ
  rw [hθ] at h2
  rcases lt_trichotomy (κ θ) k with h | h | h
  · exact absurd h2.2 (hstr _ _ h hk).2
  · exact h
  · exact absurd h2.1 (hstr _ _ h (hκ θ)).2

/-- **The step (5.26)** (Börgers, p. 107): the infimum, over the types on rung `k + 1`, of the value
of `a (k + 1)` instead of `a k`. -/
noncomputable def ladderStep (u : A → Θ → ℝ) (a : ℕ → A) (κ : Θ → ℕ) (k : ℕ) : ℝ :=
  sInf {x | ∃ θ, κ θ = k + 1 ∧ x = u (a (k + 1)) θ - u (a k) θ}

/-- **The transfers (5.28)** (Börgers, p. 107): the sum of the steps up to the own rung. -/
noncomputable def ladderTransfer (u : A → Θ → ℝ) (a : ℕ → A) (κ : Θ → ℕ) (θ : Θ) : ℝ :=
  ∑ k ∈ Finset.range (κ θ), ladderStep u a κ k

/-- **Display (5.25)** (Börgers, p. 107): types on higher rungs are higher types. -/
theorem equation_5_25 {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {θ θ' : Θ} (h : κ θ < κ θ') : HigherType u R θ' θ := by
  have hne : θ' ≠ θ := by
    rintro rfl
    exact lt_irrefl _ h
  refine (hΘ θ' θ hne).resolve_right fun h' => ?_
  refine (hL.strict _ _ h (hL.index_le θ')).2 ?_
  exact hR.transitive _ _ _ (hL.indiff θ).2 (hR.transitive _ _ _ (hq _ _ h') (hL.indiff θ').1)

/-- The infimum in (5.26) is over a nonempty set which is bounded below. The bound is the value of
the step to a type on the rung below; the book uses the boundedness of the type space instead. -/
theorem ladderStep_wellDefined {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {k : ℕ} (hk : k < n) :
    {x | ∃ θ, κ θ = k + 1 ∧ x = u (a (k + 1)) θ - u (a k) θ}.Nonempty ∧
      BddBelow {x | ∃ θ, κ θ = k + 1 ∧ x = u (a (k + 1)) θ - u (a k) θ} := by
  obtain ⟨θ₁, h₁⟩ := hL.attained (k + 1) hk
  obtain ⟨θ₀, h₀⟩ := hL.attained k hk.le
  refine ⟨⟨_, θ₁, h₁, rfl⟩, u (a (k + 1)) θ₀ - u (a k) θ₀, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact ((equation_5_25 hR hΘ hq hL (by omega : κ θ₀ < κ θ)).1 _ _
    (hL.strict _ _ (Nat.lt_succ_self k) hk)).le

/-- **Display (5.27)**, first line (Börgers, p. 107): types on lower rungs value the step at most at
its price. -/
theorem equation_5_27_a {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {k : ℕ} (hk : k < n) {θ : Θ} (hθ : κ θ < k + 1) :
    u (a (k + 1)) θ - u (a k) θ ≤ ladderStep u a κ k := by
  refine le_csInf (ladderStep_wellDefined hR hΘ hq hL hk).1 ?_
  rintro _ ⟨θ', hθ', rfl⟩
  exact ((equation_5_25 hR hΘ hq hL (by omega : κ θ < κ θ')).1 _ _
    (hL.strict _ _ (Nat.lt_succ_self k) hk)).le

/-- **Display (5.27)**, second line (Börgers, p. 107): types on the same or higher rungs value the
step at least at its price. -/
theorem equation_5_27_b {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {k : ℕ} (hk : k < n) {θ : Θ} (hθ : k + 1 ≤ κ θ) :
    ladderStep u a κ k ≤ u (a (k + 1)) θ - u (a k) θ := by
  have hw := ladderStep_wellDefined hR hΘ hq hL hk
  rcases hθ.eq_or_lt with h | h
  · exact csInf_le hw.2 ⟨θ, h.symm, rfl⟩
  · obtain ⟨θ₁, h₁⟩ := hL.attained (k + 1) hk
    refine (csInf_le hw.2 ⟨θ₁, h₁, rfl⟩).trans ?_
    exact ((equation_5_25 hR hΘ hq hL (by omega : κ θ₁ < κ θ)).1 _ _
      (hL.strict _ _ (Nat.lt_succ_self k) hk)).le

/-- **Display (5.29)** (Börgers, p. 108), both directions: among the rungs of the ladder, with the
sums of the steps as prices, the own rung is optimal for every type. -/
theorem equation_5_29 {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) (θ : Θ) {m : ℕ} (hm : m ≤ n) :
    u (a m) θ - ∑ k ∈ Finset.range m, ladderStep u a κ k ≤
      u (a (κ θ)) θ - ∑ k ∈ Finset.range (κ θ), ladderStep u a κ k := by
  rcases le_total (κ θ) m with h | h
  · induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hκ ih =>
      have h1 := ih (by omega)
      have h2 := equation_5_27_a hR hΘ hq hL (by omega : m < n) (by omega : κ θ < m + 1)
      rw [Finset.sum_range_succ]
      linarith
  · have key : ∀ j, m ≤ j → j ≤ κ θ → u (a m) θ - ∑ k ∈ Finset.range m, ladderStep u a κ k ≤
        u (a j) θ - ∑ k ∈ Finset.range j, ladderStep u a κ k := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hmj ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := equation_5_27_b hR hΘ hq hL
          (by have := hL.index_le θ; omega : j < n) (by omega : j + 1 ≤ κ θ)
        rw [Finset.sum_range_succ]
        linarith
    exact key _ h le_rfl

/-- **The payment scheme of Proposition 5.6** (Börgers, pp. 107-108): for a monotone rule on a
one-dimensional type space, the transfers (5.28) along any ladder of the rule make it
incentive-compatible. Neither boundedness nor strict rankings in the range of the rule are used. -/
theorem proposition_5_6_transfer {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) :
    IsIncentiveCompatible u q (ladderTransfer u a κ) := by
  intro θ θ'
  rcases eq_or_ne θ θ' with rfl | hne
  · exact le_rfl
  have hI : ∀ b b', IndiffPart R b b' → u b θ = u b' θ := by
    intro b b' hb
    rcases hΘ θ θ' hne with h | h
    · linarith [(h.2 b b' hb).1, (h.2 b b' hb).2]
    · linarith [(h.2 b b' hb).2]
  rw [hI _ _ (hL.indiff θ), hI _ _ (hL.indiff θ')]
  exact equation_5_29 hR hΘ hq hL θ (hL.index_le θ')

/-- The case `n = 1` of the proof of Proposition 5.6 (Börgers, p. 107): if the ladder has a single
rung, the transfers are zero. -/
theorem claim_5_6_single_rung {u : A → Θ → ℝ} {R : A → A → Prop} {q : Θ → A} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q 0 a κ) (θ : Θ) : ladderTransfer u a κ θ = 0 := by
  have := hL.index_le θ
  simp [ladderTransfer, Nat.le_zero.1 this]

/-- The proof of Proposition 5.6 for rules with finite range: a ladder exists, and its transfers
implement the rule. -/
theorem proposition_5_6_scheme [Nonempty Θ] {u : A → Θ → ℝ} {R : A → A → Prop}
    (hR : IsCompleteTransitive R) (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q)
    (hfin : (Set.range q).Finite) :
    ∃ n a κ, IsLadder R q n a κ ∧ IsIncentiveCompatible u q (ladderTransfer u a κ) := by
  obtain ⟨n, a, κ, hL⟩ := exists_ladder hR q hfin
  exact ⟨n, a, κ, hL, proposition_5_6_transfer hR hΘ hq hL⟩

/-- **Proposition 5.6 without finiteness and boundedness** (Börgers, p. 107; the text on p. 106
announces the case of infinitely many alternatives): on every type space which is one-dimensional
with respect to `R`, a rule which is monotone with respect to `R` is implementable. -/
theorem proposition_5_6_general {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) : Implementable u q := by
  refine implementable_iff_finite_subsets.2 fun F => ?_
  rcases isEmpty_or_nonempty F with _ | _
  · exact ⟨fun _ => 0, fun θ => isEmptyElim θ⟩
  have hΘ' : OneDimensional (fun a (θ : F) => u a θ) R :=
    fun θ θ' hne => hΘ θ θ' fun h => hne (Subtype.ext h)
  have hq' : MonotoneWrt (fun a (θ : F) => u a θ) R (fun θ => q θ) := fun θ θ' h => hq θ θ' h
  obtain ⟨n, a, κ, -, h⟩ := proposition_5_6_scheme hR hΘ' hq' (Set.finite_range _)
  exact ⟨_, h⟩

/-- **Proposition 5.6** (Börgers, p. 107). Let the set of alternatives be finite and let the type
space be bounded and one-dimensional with respect to the complete and transitive order `R`. Then
every decision rule which is monotone with respect to `R` is implementable. The hypotheses of
finiteness and boundedness are those of the book; `proposition_5_6_general` does without them. -/
theorem proposition_5_6 [Finite A] {u : A → Θ → ℝ} {R : A → A → Prop}
    (hR : IsCompleteTransitive R) (_hb : BoundedTypeSpace u) (hΘ : OneDimensional u R) {q : Θ → A}
    (hq : MonotoneWrt u R q) : Implementable u q :=
  proposition_5_6_general hR hΘ hq

/-- Text after Proposition 5.5 (Börgers, p. 106) and on pp. 103-104: on a one-dimensional type space
implementability, cyclical monotonicity, weak monotonicity and monotonicity with respect to `R` are
equivalent. -/
theorem claim_5_6_equivalences {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) (q : Θ → A) :
    (Implementable u q ↔ MonotoneWrt u R q) ∧ (CyclicallyMonotone u q ↔ MonotoneWrt u R q) ∧
      (WeaklyMonotone u q ↔ MonotoneWrt u R q) := by
  have h : Implementable u q ↔ MonotoneWrt u R q :=
    ⟨fun h => proposition_5_4 hR (proposition_5_1 h), proposition_5_6_general hR hΘ⟩
  exact ⟨h, by rw [← proposition_5_2, h], proposition_5_5 hR hΘ q⟩

/-- If the utilities of all types lie between two common bounds, the type space is bounded in the
sense of Definition 5.9 (Börgers, p. 106). -/
theorem boundedTypeSpace_of_abs_le {u : A → Θ → ℝ} {C : ℝ} (h : ∀ a θ, |u a θ| ≤ C) :
    BoundedTypeSpace u := by
  refine ⟨2 * |C| + 1, by positivity, fun a a' θ => ?_⟩
  have h1 := abs_le.1 ((h a θ).trans (le_abs_self C))
  have h2 := abs_le.1 ((h a' θ).trans (le_abs_self C))
  exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One-dimensional models: linear utility and single crossing

Börgers, Section 5.6 (pp. 103-104 and 108) and Problem (e) of Section 5.11 (p. 112). The models of
Chapters 2-4 are one-dimensional: the type is a real number `θ` and the utility is `θ * f a`, where
`f a` is the probability of the good, the value of the quantity, or minus the probability of a sale.
In these models a rule is implementable if and only if `f (q θ)` is increasing. More generally every
utility with strictly increasing differences has a one-dimensional type space.

The module also contains concrete cases of all hypotheses of Proposition 5.6, one with indifferent
alternatives in the range of the rule, and one with infinitely many alternatives and an unbounded
type space.
-/

namespace Borgers.IncentiveCompatibility

variable {A : Type*}

/-- The utility `θ * f a` of a type `θ` in the set `Θ` of real numbers. -/
def scaledUtility (Θ : Set ℝ) (f : A → ℝ) (a : A) (θ : Θ) : ℝ := θ.1 * f a

/-- A larger parameter is a higher type relative to the order of the alternatives by `f`. -/
theorem scaledUtility_higherType {Θ : Set ℝ} {f : A → ℝ} {θ θ' : Θ} (h : θ'.1 < θ.1) :
    HigherType (scaledUtility Θ f) (fun a b => f b ≤ f a) θ θ' := by
  constructor
  · intro a a' ha
    have h1 : f a' < f a := not_le.1 ha.2
    have := mul_pos (sub_pos.2 h) (sub_pos.2 h1)
    simp only [scaledUtility]
    linarith
  · intro a a' ha
    have h1 : f a = f a' := le_antisymm ha.2 ha.1
    simp [scaledUtility, h1]

/-- **Text of Section 5.6** (Börgers, pp. 103 and 108): a set of real types with utility `θ * f a`
is a one-dimensional type space. -/
theorem claim_5_6_linear_oneDimensional (Θ : Set ℝ) (f : A → ℝ) :
    OneDimensional (scaledUtility Θ f) (fun a b => f b ≤ f a) := by
  intro θ θ' hne
  rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h) : θ.1 ≠ θ'.1) with h | h
  · exact Or.inr (scaledUtility_higherType h)
  · exact Or.inl (scaledUtility_higherType h)

/-- **Text of Section 5.6** (Börgers, p. 104): for real types with utility `θ * f a`, monotonicity
with respect to the order of the alternatives says that `f (q θ)` is increasing in `θ`. -/
theorem claim_5_6_linear_monotone {Θ : Set ℝ} {f : A → ℝ} {q : Θ → A} :
    MonotoneWrt (scaledUtility Θ f) (fun a b => f b ≤ f a) q ↔ Monotone fun θ => f (q θ) := by
  constructor
  · intro h θ' θ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact h θ θ' (scaledUtility_higherType hlt)
  · intro h θ θ' hh
    by_contra hn
    have hn : f (q θ) < f (q θ') := not_le.1 hn
    have h1 := hh.1 (q θ') (q θ) ⟨hn.le, not_le.2 hn⟩
    simp only [scaledUtility] at h1
    have h2 : 0 < (θ.1 - θ'.1) * (f (q θ') - f (q θ)) := by linarith
    have h3 : θ'.1 < θ.1 := sub_pos.1 (pos_of_mul_pos_left h2 (sub_pos.2 hn).le)
    exact absurd (h h3.le) (not_le.2 hn)

/-- **Text after Proposition 5.6** (Börgers, p. 108): in the models with utility `θ * f a` a rule is
implementable if and only if `f (q θ)` is increasing. The set of alternatives may be infinite and
the set of types unbounded. -/
theorem claim_5_6_linear_implementable {Θ : Set ℝ} {f : A → ℝ} {q : Θ → A} :
    Implementable (scaledUtility Θ f) q ↔ Monotone fun θ => f (q θ) := by
  rw [← claim_5_6_linear_monotone]
  exact (claim_5_6_equivalences (isCompleteTransitive_of_function f)
    (claim_5_6_linear_oneDimensional Θ f) q).1

/-- The model of Section 2.2, a buyer in an auction, and a contributor to a public good (Börgers,
pp. 103 and 108): the utility is `θ` times a probability; a rule is implementable if and only if the
probability is increasing in the type. -/
theorem claim_5_6_probability_model {Θ : Set ℝ} (q : Θ → Set.Icc (0 : ℝ) 1) :
    OneDimensional (scaledUtility Θ fun p : Set.Icc (0 : ℝ) 1 => p.1) (fun p p' => p' ≤ p) ∧
      (Implementable (scaledUtility Θ fun p : Set.Icc (0 : ℝ) 1 => p.1) q ↔ Monotone q) :=
  ⟨claim_5_6_linear_oneDimensional Θ _, claim_5_6_linear_implementable⟩

/-- The seller in the bilateral trade model (Börgers, p. 108): the utility is minus the cost `θ`
times the probability of a sale; a smaller probability is a higher alternative, and a rule is
implementable if and only if the probability is decreasing in the cost. -/
theorem claim_5_6_seller_model {Θ : Set ℝ} (q : Θ → Set.Icc (0 : ℝ) 1) :
    OneDimensional (scaledUtility Θ fun p : Set.Icc (0 : ℝ) 1 => -p.1) (fun p p' => p ≤ p') ∧
      (Implementable (scaledUtility Θ fun p : Set.Icc (0 : ℝ) 1 => -p.1) q ↔ Antitone q) := by
  constructor
  · have h := claim_5_6_linear_oneDimensional Θ fun p : Set.Icc (0 : ℝ) 1 => -p.1
    simpa only [neg_le_neg_iff, Subtype.coe_le_coe] using h
  · rw [claim_5_6_linear_implementable]
    refine forall₂_congr fun θ θ' => imp_congr_right fun _ => ?_
    exact neg_le_neg_iff.trans Iff.rfl

/-- **Problem (e)** of Section 5.11 (Börgers, p. 112): the type space of the nonlinear pricing model
of Section 2.3 is one-dimensional with respect to the usual order of the quantities. The utility of
the quantity `x ≥ 0` is `θ * ν x` with `ν` strictly increasing; the other assumptions on `ν` in
Section 2.3 are not needed. -/
theorem problem_5_e {ν : ℝ → ℝ} (hν : StrictMonoOn ν (Set.Ici 0)) (lo hi : ℝ) :
    OneDimensional (scaledUtility (Set.Icc lo hi) fun x : Set.Ici (0 : ℝ) => ν x)
      (fun x x' => x' ≤ x) := by
  have h := claim_5_6_linear_oneDimensional (Set.Icc lo hi) fun x : Set.Ici (0 : ℝ) => ν x
  have e : (fun x x' : Set.Ici (0 : ℝ) => ν x' ≤ ν x) = fun x x' => x' ≤ x := by
    funext x x'
    exact propext (hν.le_iff_le x'.2 x.2)
  rwa [e] at h

/-- Consequence of Problem (e) (Börgers, pp. 19 and 112): in the nonlinear pricing model a quantity
rule is implementable if and only if it is increasing. -/
theorem problem_5_e_implementable {ν : ℝ → ℝ} (hν : StrictMonoOn ν (Set.Ici 0)) {lo hi : ℝ}
    (q : Set.Icc lo hi → Set.Ici (0 : ℝ)) :
    Implementable (scaledUtility (Set.Icc lo hi) fun x : Set.Ici (0 : ℝ) => ν x) q ↔
      Monotone q := by
  rw [claim_5_6_linear_implementable]
  exact forall₂_congr fun θ θ' => imp_congr_right fun _ => hν.le_iff_le (q θ).2 (q θ').2

/-- **Single crossing** (Börgers, p. 104: a higher type has larger marginal values): if types and
alternatives are linearly ordered and the utility has strictly increasing differences, the type
space is one-dimensional, so a rule is implementable if and only if it is monotone. -/
theorem claim_5_6_single_crossing {X Θ : Type*} [LinearOrder X] [LinearOrder Θ] {u : X → Θ → ℝ}
    (hu : ∀ x x' θ θ', x' < x → θ' < θ → u x θ' - u x' θ' < u x θ - u x' θ) :
    OneDimensional u (fun x x' => x' ≤ x) ∧
      ∀ q : Θ → X, Monotone q → Implementable u q := by
  have key : ∀ θ θ', θ' < θ → HigherType u (fun x x' => x' ≤ x) θ θ' := by
    refine fun θ θ' h => ⟨fun x x' hx => hu x x' θ θ' (not_le.1 hx.2) h, fun x x' hx => ?_⟩
    have : x = x' := le_antisymm hx.2 hx.1
    simp [this]
  have h1 : OneDimensional u (fun x x' => x' ≤ x) := by
    intro θ θ' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (key _ _ h)
    · exact Or.inl (key _ _ h)
  refine ⟨h1, fun q hq => proposition_5_6_general isCompleteTransitive_ge h1 fun θ θ' h => ?_⟩
  rcases le_total θ' θ with hle | hle
  · exact hq hle
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · by_contra hn
      have hs : StrictPart (fun x x' : X => x' ≤ x) (q θ') (q θ) :=
        ⟨(not_le.1 hn).le, hn⟩
      exact lt_asymm (h.1 _ _ hs) ((key _ _ hlt).1 _ _ hs)

/-- Under strictly increasing differences and with at least two alternatives, an implementable rule
is monotone in the type: the converse part of `claim_5_6_single_crossing`. -/
theorem claim_5_6_single_crossing_necessity {X Θ : Type*} [LinearOrder X] [LinearOrder Θ]
    {u : X → Θ → ℝ}
    (hu : ∀ x x' θ θ', x' < x → θ' < θ → u x θ' - u x' θ' < u x θ - u x' θ) {q : Θ → X}
    (hq : Implementable u q) : Monotone q := by
  intro θ' θ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra hn
  have h1 := hu (q θ') (q θ) θ θ' (not_le.1 hn) hlt
  have h2 := proposition_5_1 hq θ θ'
  linarith

/-- The product of type and alternative has strictly increasing differences, so the hypothesis of
`claim_5_6_single_crossing` holds for it. -/
theorem claim_5_6_single_crossing_instance (x x' θ θ' : ℝ) (hx : x' < x) (hθ : θ' < θ) :
    θ' * x - θ' * x' < θ * x - θ * x' := by
  linarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hθ)]

/-- Qualities of three alternatives of which the last two are equally good. -/
def tieQuality : Fin 3 → ℝ := ![0, 1, 1]

/-- A rule on `[0, 1]` whose range contains the two equally good alternatives. -/
noncomputable def tieRule (θ : Set.Icc (0 : ℝ) 1) : Fin 3 :=
  if θ.1 < 1 / 2 then 0 else if θ.1 < 3 / 4 then 1 else 2

/-- A concrete case of all hypotheses of Proposition 5.6 in which the range of the rule contains
indifferent alternatives, the case which the book's proof leaves to the reader (p. 107): a finite
set of alternatives, a bounded one-dimensional type space and a monotone rule. -/
theorem proposition_5_6_instance :
    IsCompleteTransitive (fun a b => tieQuality b ≤ tieQuality a) ∧
      BoundedTypeSpace (scaledUtility (Set.Icc 0 1) tieQuality) ∧
      OneDimensional (scaledUtility (Set.Icc 0 1) tieQuality)
        (fun a b => tieQuality b ≤ tieQuality a) ∧
      MonotoneWrt (scaledUtility (Set.Icc 0 1) tieQuality)
        (fun a b => tieQuality b ≤ tieQuality a) tieRule ∧
      IndiffPart (fun a b => tieQuality b ≤ tieQuality a) 1 2 ∧
      Function.Surjective tieRule ∧
      Implementable (scaledUtility (Set.Icc 0 1) tieQuality) tieRule := by
  have h0 := isCompleteTransitive_of_function tieQuality
  have h1 : BoundedTypeSpace (scaledUtility (Set.Icc 0 1) tieQuality) := by
    refine boundedTypeSpace_of_abs_le (C := 1) fun a θ => ?_
    have hθ := θ.2
    have ha : 0 ≤ tieQuality a ∧ tieQuality a ≤ 1 := by
      fin_cases a <;> simp [tieQuality]
    unfold scaledUtility
    rw [abs_of_nonneg (mul_nonneg hθ.1 ha.1)]
    linarith [mul_nonneg hθ.1 (sub_nonneg.2 ha.2), hθ.2]
  have h2 := claim_5_6_linear_oneDimensional (Set.Icc 0 1) tieQuality
  have e : ∀ θ, tieQuality (tieRule θ) = if θ.1 < 1 / 2 then 0 else 1 := by
    intro θ
    unfold tieRule
    split_ifs <;> rfl
  have h3 : MonotoneWrt (scaledUtility (Set.Icc 0 1) tieQuality)
      (fun a b => tieQuality b ≤ tieQuality a) tieRule := by
    rw [claim_5_6_linear_monotone]
    intro θ θ' hle
    have hle : θ.1 ≤ θ'.1 := hle
    simp only [e]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · linarith
    · exact le_rfl
  refine ⟨h0, h1, h2, h3, ⟨le_rfl, le_rfl⟩, ?_, proposition_5_6 h0 h1 h2 h3⟩
  intro a
  fin_cases a
  · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num [tieRule]⟩
  · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num [tieRule]⟩
  · exact ⟨⟨1, by norm_num, by norm_num⟩, by norm_num [tieRule]⟩

/-- Boundedness and finiteness are not necessary for the conclusion of Proposition 5.6 (Börgers,
pp. 106-107): with all real numbers as alternatives and types and utility `θ * a`, the type space is
not bounded, and the rule `q θ = θ` is implementable. -/
theorem claim_5_6_unbounded_example :
    ¬ BoundedTypeSpace (scaledUtility Set.univ fun a : ℝ => a) ∧
      Implementable (scaledUtility Set.univ fun a : ℝ => a) (fun θ => θ.1) := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 : (1 : ℝ) * c - 1 * 0 < c := (h 0 c ⟨1, trivial⟩).2
    linarith
  · exact claim_5_6_linear_implementable.2 fun _ _ h => h

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problems (a)-(d) of Section 5.11

Börgers, p. 112. Problem (a): the modified example of Figure 5.1 is cyclically monotone exactly if
the entry `x` is at most `-2`. Problem (b): the function `V` of Rochet's proof for these values.
Problem (d): the type space with two marginal values is never one-dimensional.

Problem (c) asks to replace the "inf" in the definition of `V` by a "min" if the set of alternatives
is finite. The definition (5.12) has a supremum, so a maximum is meant. The statement is false for
finitely many alternatives and infinitely many types, see `problem_5_c_printed_false`; the infimum
in the payments (5.26) need not be attained either. The supremum is a maximum if the set of types is
finite, or if the set of alternatives is finite and, for each pair of alternatives, a least utility
difference is attained among the types which receive the second one.

Problem (e) is in the module `AppliedModels`.
-/

namespace Borgers.IncentiveCompatibility

/-- The transfers `0, 1, 2` implement the rule of the modified Figure 5.1 if `x ≤ -2`. -/
theorem figure_transfers {x : ℝ} (hx : x ≤ -2) :
    IsIncentiveCompatible (figureUtility x) middleRule ![0, 1, 2] := by
  intro θ θ'
  fin_cases θ <;> fin_cases θ' <;> simp [figureUtility, middleRule] <;> linarith

/-- **Problem (a)** of Section 5.11 (Börgers, p. 112): if the entry of alternative `a` and type `θ³`
in Figure 5.1 is `x`, the decision rule of Section 5.3 is cyclically monotone if and only if
`x ≤ -2`. -/
theorem problem_5_a (x : ℝ) : CyclicallyMonotone (figureUtility x) middleRule ↔ x ≤ -2 := by
  constructor
  · intro h
    have h1 := h 3 (fun i => ![0, 2, 1, 0] (Fin.ofNat 4 i)) rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    have h2 : (0 : ℝ) + (x - 0) + (1 - 0) + (1 - 0) ≤ 0 := h1
    linarith
  · exact fun hx => proposition_5_2_necessity ⟨_, figure_transfers hx⟩

/-- For `-2 < x ≤ 1` the rule of the modified example is weakly but not cyclically monotone. -/
theorem problem_5_a_weakly_not_cyclically {x : ℝ} (h1 : -2 < x) (h2 : x ≤ 1) :
    WeaklyMonotone (figureUtility x) middleRule ∧
      ¬ CyclicallyMonotone (figureUtility x) middleRule :=
  ⟨(figure_weaklyMonotone_iff x).2 h2, fun h => absurd ((problem_5_a x).1 h) (not_le.2 h1)⟩

/-- **Problem (b)** of Section 5.11 (Börgers, p. 112): for the values `x ≤ -2` of Problem (a) the
function `V` of the proof of Proposition 5.2 is `V θʲ = i - j` if the fixed type is `θⁱ`. It does
not depend on `x`. -/
theorem problem_5_b {x : ℝ} (hx : x ≤ -2) (i j : Fin 3) :
    rochetValue (figureUtility x) middleRule i j = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
  have hc := (problem_5_a x).2 hx
  have h0 : ∀ i, rochetValue (figureUtility x) middleRule i i = 0 := claim_5_4_value_zero hc
  have up : ∀ i j, rochetValue (figureUtility x) middleRule i j ≤
      (0 - (![0, 1, 2] : Fin 3 → ℝ) j) - (0 - (![0, 1, 2] : Fin 3 → ℝ) i) := by
    intro i j
    have h := rochetValue_le (figure_transfers hx) i j
    have e : ∀ k, figureUtility x (middleRule k) k = 0 := by
      intro k
      fin_cases k <;> rfl
    rwa [e, e] at h
  have s01 : ∀ i, rochetValue (figureUtility x) middleRule i 0 + (-1) - 0 ≤
      rochetValue (figureUtility x) middleRule i 1 := fun i => equation_5_17 hc i 1 0
  have s12 : ∀ i, rochetValue (figureUtility x) middleRule i 1 + (-1) - 0 ≤
      rochetValue (figureUtility x) middleRule i 2 := fun i => equation_5_17 hc i 2 1
  have s10 : ∀ i, rochetValue (figureUtility x) middleRule i 1 + 1 - 0 ≤
      rochetValue (figureUtility x) middleRule i 0 := fun i => equation_5_17 hc i 0 1
  have s21 : ∀ i, rochetValue (figureUtility x) middleRule i 2 + 1 - 0 ≤
      rochetValue (figureUtility x) middleRule i 1 := fun i => equation_5_17 hc i 1 2
  have hi := h0 i
  have a := s01 i
  have b := s12 i
  have c := s10 i
  have d := s21 i
  have hu := up i j
  fin_cases i <;> fin_cases j <;> simp at hi a b c d hu ⊢ <;> linarith

/-- Problem (b), the transfers (5.16) which belong to the function `V` with fixed type `θ¹`: the
three types pay `0, 1, 2` (Börgers, pp. 102 and 112). -/
theorem problem_5_b_transfers {x : ℝ} (hx : x ≤ -2) (j : Fin 3) :
    rochetTransfer (figureUtility x) middleRule 0 j = ((j : ℕ) : ℝ) := by
  have e : figureUtility x (middleRule j) j = 0 := by
    fin_cases j <;> rfl
  rw [rochetTransfer, problem_5_b hx, e]
  simp

variable {A Θ : Type*}

/-- Under cyclical monotonicity, a sequence of types can be replaced by one with at most
`card Θ` steps, the same ends and at least the same sum. -/
theorem exists_short_path [Fintype Θ] {u : A → Θ → ℝ} {q : Θ → A} (h : CyclicallyMonotone u q)
    (k : ℕ) (s : ℕ → Θ) : ∃ k' ≤ Fintype.card Θ, ∃ s' : ℕ → Θ,
      s' 0 = s 0 ∧ s' k' = s k ∧ pathSum u q s k ≤ pathSum u q s' k' := by
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    by_cases hk : k ≤ Fintype.card Θ
    · exact ⟨k, hk, s, rfl, rfl, le_rfl⟩
    have : ∃ i j : ℕ, i < j ∧ j ≤ k ∧ s i = s j := by
      obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (k + 1) => s i) (by rw [Fintype.card_fin]; omega)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨i, j, hlt, by omega, he⟩
      · exact ⟨j, i, hlt, by omega, he.symm⟩
    obtain ⟨i, j, hij, hjk, he⟩ := this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have hsplit := pathSum_split u q s i d r he
    have hcyc : pathSum u q (fun m => s (i + m)) d ≤ 0 := h d _ (by simpa using he.symm)
    obtain ⟨k', hk', s', h0, h1, h2⟩ :=
      ih (i + r) (by omega) (fun m => if m ≤ i then s m else s (m + d))
    refine ⟨k', hk', s', by simpa using h0, ?_, by linarith⟩
    rw [h1]
    by_cases hr : r = 0
    · subst hr
      simpa using he
    · have : ¬ i + r ≤ i := by omega
      simp only [this, ite_false]
      congr 1
      omega

/-- **Problem (c)** of Section 5.11 (Börgers, p. 112), corrected version for finitely many types: if
the type space is finite and the rule is cyclically monotone, the supremum in the definition (5.12)
of `V θ` is a maximum. -/
theorem problem_5_c_finite_types [Finite Θ] {u : A → Θ → ℝ} {q : Θ → A}
    (h : CyclicallyMonotone u q) (θ₀ θ : Θ) :
    IsGreatest (pathValues u q θ₀ θ) (rochetValue u q θ₀ θ) := by
  classical
  have := Fintype.ofFinite Θ
  let N := Fintype.card Θ + 1
  let B : Set ℝ := {w | ∃ k ≤ N, ∃ s : ℕ → Θ, 1 ≤ k ∧ s 0 = θ₀ ∧ s k = θ ∧ pathSum u q s k = w}
  have hfin : B.Finite := by
    refine (Set.finite_range fun p : Fin (N + 1) × (Fin (N + 1) → Θ) =>
      pathSum u q (fun i => p.2 ⟨min i N, by omega⟩) p.1).subset ?_
    rintro w ⟨k, hk, s, -, -, -, rfl⟩
    refine ⟨(⟨k, by omega⟩, fun i => s i), pathSum_congr fun i hi => ?_⟩
    simp [min_eq_left (hi.trans hk)]
  have hne : B.Nonempty :=
    ⟨_, 1, by omega, fun i => if i = 0 then θ₀ else θ, le_rfl, by simp, by simp, rfl⟩
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image B id hfin hne
  have hgr : IsGreatest (pathValues u q θ₀ θ) m := by
    constructor
    · obtain ⟨k, -, s, h1⟩ := hm
      exact ⟨k, s, h1⟩
    · rintro _ ⟨k, s, -, h0, h1, rfl⟩
      obtain ⟨k', hk', s', h0', h1', h2⟩ := exists_short_path h k s
      refine h2.trans ?_
      rcases Nat.eq_zero_or_pos k' with rfl | hpos
      · have he : θ₀ = θ := by rw [← h0, ← h1, ← h1', h0']
        refine le_trans ?_ (hmax _ ⟨1, by omega, fun _ => θ, le_rfl, he.symm, rfl, rfl⟩)
        simp [pathSum]
      · exact hmax _ ⟨k', by omega, s', hpos, h0'.trans h0, h1'.trans h1, rfl⟩
  have e : rochetValue u q θ₀ θ = m := hgr.csSup_eq
  rwa [e]

/-- The sum along a sequence, ordered by the types at which the alternative changes. -/
theorem pathSum_succ_eq (u : A → Θ → ℝ) (q : Θ → A) (s : ℕ → Θ) (n : ℕ) :
    pathSum u q s (n + 1) = u (q (s n)) (s (n + 1)) - u (q (s 0)) (s 0) +
      ∑ i ∈ Finset.range n,
        (u (q (s i)) (s (i + 1)) - u (q (s (i + 1))) (s (i + 1))) := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    unfold pathSum at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Problem (c)** of Section 5.11 (Börgers, p. 112), corrected version for finitely many
alternatives: the supremum in the definition (5.12) of `V θ` is a maximum if, in addition, for all
alternatives `a` and `b` in the range of the rule some type with alternative `b` has the least
utility difference between `b` and `a` among all types with alternative `b`. -/
theorem problem_5_c_finite_alternatives [Finite A] {u : A → Θ → ℝ} {q : Θ → A}
    (h : CyclicallyMonotone u q)
    (hatt : ∀ a ∈ Set.range q, ∀ b ∈ Set.range q, ∃ θ', q θ' = b ∧
      ∀ θ'', q θ'' = b → u b θ' - u a θ' ≤ u b θ'' - u a θ'') (θ₀ θ : Θ) :
    IsGreatest (pathValues u q θ₀ θ) (rochetValue u q θ₀ θ) := by
  classical
  have hatt' : ∀ p : Set.range q × Set.range q, ∃ θ', q θ' = p.2 ∧
      ∀ θ'', q θ'' = p.2 → u p.2 θ' - u p.1 θ' ≤ u p.2 θ'' - u p.1 θ'' :=
    fun p => hatt p.1 p.1.2 p.2 p.2.2
  choose r hr hr' using hatt'
  let F : Set Θ := insert θ₀ (insert θ (Set.range r))
  have hF : F.Finite := ((Set.finite_range r).insert θ).insert θ₀
  have : Finite F := hF.to_subtype
  have hcF : CyclicallyMonotone (fun a (θ : F) => u a θ) (fun θ => q θ) :=
    fun k s hs => h k (fun i => s i) (congrArg Subtype.val hs)
  let t₀ : F := ⟨θ₀, by simp [F]⟩
  let t₁ : F := ⟨θ, by simp [F]⟩
  have hm := problem_5_c_finite_types hcF t₀ t₁
  have hgr : IsGreatest (pathValues u q θ₀ θ)
      (rochetValue (fun a (θ : F) => u a θ) (fun θ => q θ) t₀ t₁) := by
    constructor
    · obtain ⟨k, s, hk, h0, h1, h2⟩ := hm.1
      exact ⟨k, fun i => s i, hk, congrArg Subtype.val h0, congrArg Subtype.val h1, h2⟩
    · rintro _ ⟨k, s, hk, h0, h1, rfl⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      let s' : ℕ → F := fun i => if i = 0 then t₀ else if n + 1 ≤ i then t₁ else
        ⟨r (⟨q (s (i - 1)), s (i - 1), rfl⟩, ⟨q (s i), s i, rfl⟩), by simp [F]⟩
      have e0 : (s' 0 : Θ) = s 0 := by simp [s', t₀, h0]
      have e1 : (s' (n + 1) : Θ) = s (n + 1) := by simp [s', t₁, h1]
      have e2 : ∀ i < n, s' (i + 1) =
          ⟨r (⟨q (s i), s i, rfl⟩, ⟨q (s (i + 1)), s (i + 1), rfl⟩), by simp [F]⟩ := by
        intro i hi
        have : ¬ n ≤ i := by omega
        simp [s', this]
      have eq : ∀ i ≤ n, q (s' i) = q (s i) := by
        intro i hi
        rcases i with _ | i
        · rw [e0]
        · rw [e2 i hi]
          exact hr _
      have h3 : pathSum (fun a (θ : F) => u a θ) (fun θ => q θ) s' (n + 1) ∈
          pathValues (fun a (θ : F) => u a θ) (fun θ => q θ) t₀ t₁ :=
        ⟨n + 1, s', hk, by simp [s'], by simp [s'], rfl⟩
      refine le_trans ?_ (hm.2 h3)
      rw [pathSum_succ_eq, pathSum_succ_eq]
      simp only [e0, e1, eq n le_rfl]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [eq i hi.le, eq (i + 1) hi, e2 i hi]
      have := hr' (⟨q (s i), s i, rfl⟩, ⟨q (s (i + 1)), s (i + 1), rfl⟩) (s (i + 1)) rfl
      simp only at this ⊢
      linarith
  have e := hgr.csSup_eq
  change rochetValue u q θ₀ θ = _ at e
  rwa [e]

/-- A rule on infinitely many types with two alternatives: `1` for the types in `[1/2, 1]`. -/
noncomputable def upperHalfRule (θ : Set.Icc (0 : ℝ) 1) : Fin 2 := if θ.1 < 1 / 2 then 0 else 1

/-- A utility for which only the half of `[0, 1]` in which the type lies matters. -/
noncomputable def upperHalfUtility (a : Fin 2) (θ : Set.Icc (0 : ℝ) 1) : ℝ :=
  ((a : ℕ) : ℝ) * ((upperHalfRule θ : ℕ) : ℝ)

/-- A concrete case of the hypotheses of `problem_5_c_finite_alternatives` with infinitely many
types, in which both alternatives are chosen. -/
theorem problem_5_c_finite_alternatives_instance :
    CyclicallyMonotone upperHalfUtility upperHalfRule ∧ Function.Surjective upperHalfRule ∧
      ∀ a ∈ Set.range upperHalfRule, ∀ b ∈ Set.range upperHalfRule, ∃ θ', upperHalfRule θ' = b ∧
        ∀ θ'', upperHalfRule θ'' = b → upperHalfUtility b θ' - upperHalfUtility a θ' ≤
          upperHalfUtility b θ'' - upperHalfUtility a θ'' := by
  refine ⟨proposition_5_2_necessity ⟨fun _ => 0, fun θ θ' => ?_⟩, fun a => ?_, ?_⟩
  · unfold upperHalfUtility
    generalize upperHalfRule θ = a
    generalize upperHalfRule θ' = b
    fin_cases a <;> fin_cases b <;> simp
  · fin_cases a
    · exact ⟨⟨0, by norm_num, by norm_num⟩, by norm_num [upperHalfRule]⟩
    · exact ⟨⟨1, by norm_num, by norm_num⟩, by norm_num [upperHalfRule]⟩
  · rintro a - _ ⟨θ, rfl⟩
    refine ⟨θ, rfl, fun θ' h => ?_⟩
    unfold upperHalfUtility
    rw [h]

/-- The utility `a θ` of the alternatives `0` and `1` for types in `[0, 1]`. -/
def unitUtility (a : Fin 2) (θ : Set.Icc (0 : ℝ) 1) : ℝ := ((a : ℕ) : ℝ) * θ.1

/-- The rule which gives the alternative `1` to all types except `0`. -/
noncomputable def positiveRule (θ : Set.Icc (0 : ℝ) 1) : Fin 2 := if θ.1 = 0 then 0 else 1

theorem positiveRule_ic : IsIncentiveCompatible unitUtility positiveRule fun _ => 0 := by
  intro θ θ'
  have h := θ.2.1
  by_cases h1 : θ.1 = 0
  · simp [unitUtility, h1]
  · by_cases h2 : θ'.1 = 0 <;> simp [unitUtility, positiveRule, h1, h2, h]

/-- Along a sequence of types which starts at `0`, the sum of the utility changes stays below the
current type, strictly if this type is positive. -/
theorem positiveRule_pathSum (s : ℕ → Set.Icc (0 : ℝ) 1) (h0 : (s 0).1 = 0) (k : ℕ) :
    ((s k).1 = 0 ∧ pathSum unitUtility positiveRule s k ≤ 0) ∨
      (0 < (s k).1 ∧ pathSum unitUtility positiveRule s k < (s k).1) := by
  induction k with
  | zero => exact Or.inl ⟨h0, by simp [pathSum]⟩
  | succ k ih =>
    have e : pathSum unitUtility positiveRule s (k + 1) = pathSum unitUtility positiveRule s k +
        (unitUtility (positiveRule (s k)) (s (k + 1)) -
          unitUtility (positiveRule (s k)) (s k)) := by
      unfold pathSum
      rw [Finset.sum_range_succ]
    have hnn := (s (k + 1)).2.1
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e' : unitUtility (positiveRule (s k)) (s (k + 1)) -
          unitUtility (positiveRule (s k)) (s k) = 0 := by
        simp [unitUtility, positiveRule, h1]
      rw [e, e', add_zero]
      rcases hnn.eq_or_lt with h3 | h3
      · exact Or.inl ⟨h3.symm, h2⟩
      · exact Or.inr ⟨h3, h2.trans_lt h3⟩
    · have e' : unitUtility (positiveRule (s k)) (s (k + 1)) -
          unitUtility (positiveRule (s k)) (s k) = (s (k + 1)).1 - (s k).1 := by
        simp [unitUtility, positiveRule, h1.ne']
      rw [e, e']
      rcases hnn.eq_or_lt with h3 | h3
      · exact Or.inl ⟨h3.symm, by linarith⟩
      · exact Or.inr ⟨h3, by linarith⟩

/-- **Problem (c)** of Section 5.11 (Börgers, p. 112) **is false as printed**: there are two
alternatives and a cyclically monotone rule for which the supremum in the definition (5.12) of `V`
is not a maximum. The types are the numbers in `[0, 1]`, the utility is `a θ` for `a = 0, 1`, and
all types except `0` receive `1`; the sum along `0, ε, 1` is `1 - ε`, and no sum reaches `1`. -/
theorem problem_5_c_printed_false :
    CyclicallyMonotone unitUtility positiveRule ∧
      ¬ ∃ m, IsGreatest (pathValues unitUtility positiveRule ⟨0, by simp⟩ ⟨1, by simp⟩) m := by
  refine ⟨proposition_5_2_necessity ⟨_, positiveRule_ic⟩, ?_⟩
  rintro ⟨m, ⟨k, s, -, h0, h1, hm⟩, hmax⟩
  have hlt : m < 1 := by
    rcases positiveRule_pathSum s (by rw [h0]) k with h | h
    · rw [h1] at h
      exact absurd h.1 one_ne_zero
    · rw [h1, hm] at h
      exact h.2
  have h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1 - ε ≤ m := by
    intro ε hε hε1
    have h3 := append_mem_pathValues
      (direct_mem_pathValues unitUtility positiveRule ⟨0, by simp⟩ ⟨ε, hε.le, hε1⟩) ⟨1, by simp⟩
    have h4 := hmax h3
    simpa [unitUtility, positiveRule, hε.ne'] using h4
  have h5 := h2 1 one_pos le_rfl
  have h6 := h2 ((1 - m) / 2) (by linarith) (by linarith)
  linarith

/-- In the example of `problem_5_c_printed_false` the value `V 1` is `1`, the bound which no
sequence attains. -/
theorem problem_5_c_counterexample_value :
    rochetValue unitUtility positiveRule ⟨0, by simp⟩ ⟨1, by simp⟩ = 1 := by
  have hc := problem_5_c_printed_false.1
  apply le_antisymm
  · refine (rochetValue_le positiveRule_ic _ _).trans ?_
    simp [unitUtility, positiveRule]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hm : 0 < min ε 1 := lt_min hε one_pos
    have h3 := append_mem_pathValues
      (direct_mem_pathValues unitUtility positiveRule ⟨0, by simp⟩
        ⟨min ε 1, hm.le, min_le_right _ _⟩) ⟨1, by simp⟩
    have e : unitUtility (positiveRule ⟨0, by simp⟩) ⟨min ε 1, hm.le, min_le_right _ _⟩ -
        unitUtility (positiveRule ⟨0, by simp⟩) ⟨0, by simp⟩ +
          (unitUtility (positiveRule ⟨min ε 1, hm.le, min_le_right _ _⟩) ⟨1, by simp⟩ -
            unitUtility (positiveRule ⟨min ε 1, hm.le, min_le_right _ _⟩)
              ⟨min ε 1, hm.le, min_le_right _ _⟩) = 1 - min ε 1 := by
      simp [unitUtility, positiveRule, hm.ne']
    rw [e] at h3
    have h4 : 1 - min ε 1 ≤ rochetValue unitUtility positiveRule ⟨0, by simp⟩ ⟨1, by simp⟩ :=
      le_csSup (claim_5_4_value_finite hc _ _).2 h3
    linarith [min_le_left ε 1]

/-- The other reading of Problem (c) (Börgers, pp. 107 and 112) also fails: the infimum (5.26) in
the payment scheme of Proposition 5.6 need not be attained if the set of alternatives is finite. In
the same example the infimum of the values of `1` instead of `0` to the types with alternative `1`
is not attained. -/
theorem problem_5_c_payment_infimum :
    ¬ ∃ m, IsLeast {x | ∃ θ, positiveRule θ = 1 ∧ x = unitUtility 1 θ - unitUtility 0 θ} m := by
  have key : ∀ θ, positiveRule θ = 1 ↔ θ.1 ≠ 0 := by
    intro θ
    by_cases h : θ.1 = 0 <;> simp [positiveRule, h]
  rintro ⟨m, ⟨θ, hθ, rfl⟩, hmin⟩
  have h1 : 0 < θ.1 := lt_of_le_of_ne θ.2.1 ((key θ).1 hθ).symm
  have h2 := hmin ⟨⟨θ.1 / 2, by linarith, by linarith [θ.2.2]⟩,
    (key _).2 (by simpa using h1.ne'), rfl⟩
  simp [unitUtility] at h2
  linarith

/-- The utility of Problem (d): the alternatives are pairs of numbers in `{1, 2, 3}`, the type is a
pair of marginal values (Börgers, p. 112). -/
def twoGoodUtility (Θ : Set (ℝ × ℝ)) (x : Fin 3 × Fin 3) (θ : Θ) : ℝ :=
  θ.1.1 * (((x.1 : ℕ) : ℝ) + 1) + θ.1.2 * (((x.2 : ℕ) : ℝ) + 1)

/-- If two comparable types value a change of the alternative equally, they are indifferent. -/
theorem HigherType.diff_eq_zero {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    {θ θ' : Θ} (h : HigherType u R θ θ') {a a' : A}
    (he : u a θ - u a' θ = u a θ' - u a' θ') : u a θ - u a' θ = 0 := by
  by_cases h1 : R a a'
  · by_cases h2 : R a' a
    · rw [he]
      exact (h.2 _ _ ⟨h1, h2⟩).2
    · exact absurd he (h.1 _ _ ⟨h1, h2⟩).ne'
  · have := h.1 _ _ (hR.strict_of_not h1)
    linarith

/-- **Problem (d)** of Section 5.11 (Börgers, p. 112), with degenerate intervals allowed: the type
space is one-dimensional with respect to some order of the alternatives if and only if both
intervals are single points. -/
theorem problem_5_d_iff {la ha lb hb : ℝ} (hla : 0 < la) (hab : la ≤ ha) (hlb : 0 < lb)
    (hbb : lb ≤ hb) :
    (∃ R : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Prop, IsCompleteTransitive R ∧
      OneDimensional (twoGoodUtility (Set.Icc la ha ×ˢ Set.Icc lb hb)) R) ↔
        la = ha ∧ lb = hb := by
  constructor
  · rintro ⟨R, hR, h1⟩
    let p : ↥(Set.Icc la ha ×ˢ Set.Icc lb hb) := ⟨(la, lb), ⟨le_rfl, hab⟩, le_rfl, hbb⟩
    let p₁ : ↥(Set.Icc la ha ×ˢ Set.Icc lb hb) := ⟨(ha, lb), ⟨hab, le_rfl⟩, le_rfl, hbb⟩
    let p₂ : ↥(Set.Icc la ha ×ˢ Set.Icc lb hb) := ⟨(la, hb), ⟨le_rfl, hab⟩, hbb, le_rfl⟩
    constructor
    · by_contra hne
      have hp : p ≠ p₁ := fun h => hne (congrArg (fun z => z.1.1) h)
      rcases h1 p p₁ hp with h | h
      · have := h.diff_eq_zero hR (a := (0, 1)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₁])
        simp [twoGoodUtility, p] at this
        linarith
      · have := h.diff_eq_zero hR (a := (0, 1)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₁])
        simp [twoGoodUtility, p₁] at this
        linarith
    · by_contra hne
      have hp : p ≠ p₂ := fun h => hne (congrArg (fun z => z.1.2) h)
      rcases h1 p p₂ hp with h | h
      · have := h.diff_eq_zero hR (a := (1, 0)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₂])
        simp [twoGoodUtility, p] at this
        linarith
      · have := h.diff_eq_zero hR (a := (1, 0)) (a' := (0, 0)) (by simp [twoGoodUtility, p, p₂])
        simp [twoGoodUtility, p₂] at this
        linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ _ => True, ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩, ?_⟩
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ hne
    refine absurd (Subtype.ext (Prod.ext ?_ ?_)) hne
    · exact (le_antisymm h.1.2 h.1.1).trans (le_antisymm h'.1.2 h'.1.1).symm
    · exact (le_antisymm h.2.2 h.2.1).trans (le_antisymm h'.2.2 h'.2.1).symm

/-- **Problem (d)** of Section 5.11 (Börgers, p. 112): for `0 < θ_a < θ̄_a` and `0 < θ_b < θ̄_b`, as
in the problem, the type space is one-dimensional for no values of the bounds, whatever the order of
the alternatives. -/
theorem problem_5_d {la ha lb hb : ℝ} (hla : 0 < la) (hab : la < ha) (hlb : 0 < lb) (hbb : lb < hb)
    (R : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Prop) (hR : IsCompleteTransitive R) :
    ¬ OneDimensional (twoGoodUtility (Set.Icc la ha ×ˢ Set.Icc lb hb)) R :=
  fun h => hab.ne ((problem_5_d_iff hla hab.le hlb hbb.le).1 ⟨R, hR, h⟩).1

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rich type spaces: weak monotonicity suffices

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.7 (pp. 108-109):
Definition 5.10 and Proposition 5.7 (Bikhchandani, Chatterji, Lavi, Mu'alem, Nisan and Sen 2006).

* `proposition_5_7_printed_false`: with Definition 5.10 as printed the proposition is false, because
  the definition allows types whose utility does not represent the order `R`.
* `proposition_5_7`: the proposition holds if the utility functions of the types are exactly the
  functions representing `R`. The book gives no proof. The one below is direct: from a cycle of
  types violating cyclical monotonicity it builds one utility function representing `R` at which no
  alternative at all can be chosen without violating weak monotonicity.
* `proposition_5_7_dense`: it is enough that the types come uniformly close, up to additive
  constants, to every function representing `R`. This covers types that represent `R` strictly
  (`proposition_5_7_strict`) and types normalised to be zero at one alternative
  (`proposition_5_7_normalized`).

Departure: the book assumes `A` finite; the proof does not need it.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-! ## Rochet's theorem in the form needed here -/

/-! ## Definition 5.10 -/

/-- The utility function `v` represents the possibly incomplete order `R` in the sense of
Definition 5.10 (p. 108): `a R b` implies `v a ≥ v b`. Strict preference in `R` need not be strict
in `v`, and `R`-indifferent alternatives have the same utility. -/
def Represents (R : A → A → Prop) (v : A → ℝ) : Prop :=
  ∀ a b, R a b → v b ≤ v a

/-- **Definition 5.10** (Börgers, p. 108), for a given order `R`: every utility function that
represents `R` is the utility function of some type. -/
def IsRichFor (u : A → Θ → ℝ) (R : A → A → Prop) : Prop :=
  ∀ v : A → ℝ, Represents R v → ∃ θ, ∀ a, u a θ = v a

/-- **Definition 5.10** (Börgers, p. 108), as printed. The type space is rich: for some reflexive
and transitive `R` every utility function representing `R` occurs. -/
def IsRich (u : A → Θ → ℝ) : Prop :=
  ∃ R : A → A → Prop, (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ IsRichFor u R

/-- Definition 5.10 as it must be read for Proposition 5.7: for some reflexive and transitive `R`
the utility functions of the types are *exactly* those that represent `R`. -/
def IsRichDomain (u : A → Θ → ℝ) : Prop :=
  ∃ R : A → A → Prop, (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧
    IsRichFor u R ∧ ∀ θ, Represents R (fun a => u a θ)

/-- A rich domain is rich in the printed sense. -/
theorem IsRichDomain.isRich {u : A → Θ → ℝ} (h : IsRichDomain u) : IsRich u :=
  let ⟨R, h1, h2, h3, _⟩ := h
  ⟨R, h1, h2, h3⟩

/-- **Section 5.7** (Börgers, p. 109). Dropping comparisons from the order makes the richness
condition more restrictive: if `R'` contains fewer comparisons than `R`, then every function
representing `R` represents `R'`, and richness for `R'` implies richness for `R`. -/
theorem claim_5_7_fewer_comparisons {u : A → Θ → ℝ} {R R' : A → A → Prop}
    (hR : ∀ a b, R' a b → R a b) :
    (∀ v, Represents R v → Represents R' v) ∧ (IsRichFor u R' → IsRichFor u R) :=
  ⟨fun _ hv a b hab => hv a b (hR a b hab),
    fun h v hv => h v fun a b hab => hv a b (hR a b hab)⟩

/-- The converse of the preceding claim fails: constant utilities are rich for universal
indifference but not for equality on a set with two elements. -/
theorem claim_5_7_fewer_comparisons_strict :
    IsRichFor (fun (_ : Bool) (θ : ℝ) => θ) (fun _ _ => True) ∧
      ¬ IsRichFor (fun (_ : Bool) (θ : ℝ) => θ) (fun a b => a = b) := by
  refine ⟨fun v hv => ⟨v true, fun a => le_antisymm (hv a true trivial) (hv true a trivial)⟩,
    fun h => ?_⟩
  obtain ⟨θ, hθ⟩ := h (fun b => if b then 1 else 0) (by rintro a b rfl; exact le_rfl)
  have h1 := hθ true
  have h2 := hθ false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  linarith

/-! ## The main argument -/

/-- The construction behind Proposition 5.7. If the types of a cycle represent `R` and violate
cyclical monotonicity, then there is a function `v` representing `R` such that a weakly monotone
rule can choose nothing at a type whose utility is within `η` of `v` up to a constant. -/
theorem rich_blocking_utility {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hrep : ∀ θ, Represents R (fun a => u a θ)) (hq : WeaklyMonotone u q)
    {k : ℕ} {c : ℕ → Θ} (hk : c k = c 0)
    (hpos : 0 < ∑ i ∈ Finset.range k, (u (q (c i)) (c (i + 1)) - u (q (c i)) (c i))) :
    ∃ v : A → ℝ, Represents R v ∧ ∃ η > 0, ¬ ∃ (θ : Θ) (d : ℝ), ∀ a, |u a θ - (v a + d)| ≤ η := by
  classical
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hpos
    · exact h
  -- what type `c (i+1)` would gain from the alternative of `c i` instead of its own
  let D : ℕ → ℝ := fun i => u (q (c i)) (c (i + 1)) - u (q (c (i + 1))) (c (i + 1))
  have hD : ∑ i ∈ Finset.range k, D i
      = ∑ i ∈ Finset.range k, (u (q (c i)) (c (i + 1)) - u (q (c i)) (c i)) := by
    have h0 : ∑ i ∈ Finset.range k, (u (q (c (i + 1))) (c (i + 1)) - u (q (c i)) (c i)) = 0 := by
      rw [Finset.sum_range_sub (fun i => u (q (c i)) (c i)), hk, sub_self]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← h0]
    exact Finset.sum_congr rfl fun i _ => by simp only [D]; ring
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  obtain ⟨ε, hε, hεk⟩ : ∃ ε > 0, ∑ i ∈ Finset.range k, D i = k * ε :=
    ⟨(∑ i ∈ Finset.range k, D i) / k, div_pos (hD ▸ hpos) hkR, by field_simp⟩
  let V : ℕ → ℝ := fun i => -∑ l ∈ Finset.range i, (D l - ε)
  have hV0 : V 0 = 0 := by simp [V]
  have hVk : V k = 0 := by
    simp only [V, Finset.sum_sub_distrib, hεk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_self, neg_zero]
  have hVs : ∀ i, V i - V (i + 1) = D i - ε := fun i => by
    simp only [V, Finset.sum_range_succ]; ring
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.2 hk0⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ Finset.range k, m ≤ V i :=
    ⟨(Finset.range k).inf' hne V, fun i hi => Finset.inf'_le _ hi⟩
  let K : ℝ := u (q (c 0)) (c 0) + ε
  let low : A → ℝ := fun x => min (u x (c 0) - K) m
  let f : A → ℕ → ℝ := fun x i => if R x (q (c i)) then V i else low x
  let v : A → ℝ := fun x => (Finset.range k).sup' hne (f x)
  have hvrep : Represents R v := by
    intro x y hxy
    refine Finset.sup'_le hne _ fun i hi => le_trans ?_ (Finset.le_sup' (f x) hi)
    simp only [f]
    by_cases hy : R y (q (c i))
    · simp only [hy, htrans _ _ _ hxy hy, ↓reduceIte, le_refl]
    · simp only [hy, ↓reduceIte]
      split_ifs
      · exact (min_le_right _ _).trans (hm i hi)
      · exact min_le_min (sub_le_sub_right (hrep (c 0) x y hxy) K) le_rfl
  have hva : ∀ i ∈ Finset.range k, V i ≤ v (q (c i)) := fun i hi => by
    have := Finset.le_sup' (f (q (c i))) hi
    simpa only [f, hrefl, ↓reduceIte] using this
  have hva' : ∀ i ∈ Finset.range k, V (i + 1) ≤ v (q (c (i + 1))) := fun i hi => by
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · exact hva _ (Finset.mem_range.2 h)
    · have h1 : i + 1 = k := le_antisymm (Finset.mem_range.1 hi) h
      have h2 := hva 0 (Finset.mem_range.2 hk0)
      rw [h1, hVk, hk, ← hV0]
      exact h2
  refine ⟨v, hvrep, ε / 4, by positivity, ?_⟩
  rintro ⟨θ, d, hθ⟩
  obtain ⟨i, hi, hvi⟩ := Finset.exists_mem_eq_sup' hne (f (q θ))
  have hvi : v (q θ) = f (q θ) i := hvi
  have hb := abs_le.1 (hθ (q θ))
  by_cases hR : R (q θ) (q (c i))
  · -- the alternative lies above one of the cycle: compare with the next type of the cycle
    simp only [f, hR, ↓reduceIte] at hvi
    have h1 := hq (c (i + 1)) θ
    have h2 := hrep (c (i + 1)) _ _ hR
    have h3 := hva' i hi
    have h4 := hVs i
    have h5 := abs_le.1 (hθ (q (c (i + 1))))
    simp only [D] at h4 h2
    linarith [hb.1, hb.2, h5.1, h5.2]
  · -- the alternative lies above none: its utility is too low
    simp only [f, hR, ↓reduceIte] at hvi
    have h1 := hq (c 0) θ
    have h2 : low (q θ) ≤ u (q θ) (c 0) - K := min_le_left _ _
    have h3 := hva 0 (Finset.mem_range.2 hk0)
    have h5 := abs_le.1 (hθ (q (c 0)))
    simp only [K] at h2
    linarith [hb.1, hb.2, h5.1, h5.2]

/-! ## Proposition 5.7 -/

/-- **Proposition 5.7** (Börgers, p. 109), a general form. Every type represents the reflexive and
transitive relation `R`, and every function representing `R` is approximated by types, uniformly
on `A` and up to an additive constant. Then every weakly monotone decision rule is implementable.
`A` need not be finite. -/
theorem proposition_5_7_dense {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hrep : ∀ θ, Represents R (fun a => u a θ))
    (hdense : ∀ v, Represents R v → ∀ η > 0, ∃ (θ : Θ) (d : ℝ), ∀ a, |u a θ - (v a + d)| ≤ η)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  refine (proposition_5_2 u q).2 fun k c hk => ?_
  by_contra hpos
  obtain ⟨v, hv, η, hη, hno⟩ := rich_blocking_utility hrefl htrans hrep hq hk (not_le.1 hpos)
  exact hno (hdense v hv η hη)

/-- **Proposition 5.7** (Börgers, p. 109; Bikhchandani et al. 2006, Theorem 1), corrected. If the
utility functions of the types are exactly those that represent some reflexive and transitive
order of `A`, then every weakly monotone decision rule is implementable. -/
theorem proposition_5_7 {u : A → Θ → ℝ} {q : Θ → A} (hu : IsRichDomain u)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  obtain ⟨R, hrefl, htrans, hrich, hrep⟩ := hu
  refine proposition_5_7_dense hrefl htrans hrep (fun v hv η hη => ?_) hq
  obtain ⟨θ, hθ⟩ := hrich v hv
  exact ⟨θ, 0, fun a => by simpa [hθ a] using hη.le⟩

/-- **Section 5.7** (Börgers, p. 108). On a rich domain weak monotonicity, cyclical monotonicity and
implementability are equivalent. -/
theorem claim_5_7_equivalence {u : A → Θ → ℝ} (hu : IsRichDomain u) (q : Θ → A) :
    (WeaklyMonotone u q ↔ Implementable u q) ∧
      (WeaklyMonotone u q ↔ CyclicallyMonotone u q) :=
  ⟨⟨proposition_5_7 hu, proposition_5_1⟩,
    ⟨fun h => (proposition_5_2 _ _).1 (proposition_5_7 hu h),
      fun h => proposition_5_1 ((proposition_5_2 _ _).2 h)⟩⟩

/-- The unrestricted domain, in which every function on `A` is the utility function of a type, is
rich (take equality for `R`), so weak monotonicity suffices there. -/
theorem proposition_5_7_unrestricted {u : A → Θ → ℝ} (hu : ∀ v : A → ℝ, ∃ θ, ∀ a, u a θ = v a)
    {q : Θ → A} (hq : WeaklyMonotone u q) : Implementable u q :=
  proposition_5_7 ⟨fun a b => a = b, fun _ => rfl, fun _ _ _ h h' => h.trans h',
    fun v _ => hu v, fun _ _ _ h => by subst h; exact le_rfl⟩ hq

/-- Proposition 5.7 when "represents" is read strictly: the types are the functions that represent
`R` and are strictly larger at `a` than at `b` whenever `a R b` but not `b R a`. -/
theorem proposition_5_7_strict {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hu : ∀ v : A → ℝ, (Represents R v ∧ ∀ a b, R a b → ¬ R b a → v b < v a) ↔
      ∃ θ, ∀ a, u a θ = v a)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · exact ⟨fun _ => 0, fun θ => (hΘ.false θ).elim⟩
  have hs : ∀ θ, Represents R (fun a => u a θ) ∧ ∀ a b, R a b → ¬ R b a → u b θ < u a θ :=
    fun θ => (hu fun a => u a θ).2 ⟨θ, fun _ => rfl⟩
  refine proposition_5_7_dense hrefl htrans (fun θ => (hs θ).1) (fun v hv η hη => ?_) hq
  -- add a small strictly increasing and bounded function of the utility of one type
  obtain ⟨θ, hθ⟩ := (hu fun a => v a + η / 2 * Real.arctan (u a θ₀)).1
    ⟨fun a b hab => add_le_add (hv a b hab) (mul_le_mul_of_nonneg_left
        (Real.arctan_strictMono.monotone ((hs θ₀).1 a b hab)) (by positivity)),
      fun a b hab hba => add_lt_add_of_le_of_lt (hv a b hab) (mul_lt_mul_of_pos_left
        (Real.arctan_strictMono ((hs θ₀).2 a b hab hba)) (by positivity))⟩
  refine ⟨θ, 0, fun a => ?_⟩
  have h1 := Real.arctan_lt_pi_div_two (u a θ₀)
  have h2 := Real.neg_pi_div_two_lt_arctan (u a θ₀)
  have h3 := Real.pi_le_four
  rw [hθ a, abs_le]
  constructor <;> nlinarith

/-- Proposition 5.7 for normalised utilities: the types are the functions that represent `R` and
vanish at the alternative `a₀`. -/
theorem proposition_5_7_normalized {u : A → Θ → ℝ} {q : Θ → A} {R : A → A → Prop} (a₀ : A)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hu : ∀ v : A → ℝ, (Represents R v ∧ v a₀ = 0) ↔ ∃ θ, ∀ a, u a θ = v a)
    (hq : WeaklyMonotone u q) : Implementable u q := by
  refine proposition_5_7_dense hrefl htrans
    (fun θ => ((hu fun a => u a θ).2 ⟨θ, fun _ => rfl⟩).1) (fun v hv η hη => ?_) hq
  obtain ⟨θ, hθ⟩ := (hu fun a => v a - v a₀).1
    ⟨fun a b hab => sub_le_sub_right (hv a b hab) _, sub_self _⟩
  refine ⟨θ, -v a₀, fun a => ?_⟩
  rw [hθ a, ← sub_eq_add_neg, sub_self, abs_zero]
  exact hη.le

/-! ## The printed statement fails -/

/-- Utilities of the counterexample to the printed Proposition 5.7. The alternatives `0, 1, 2` and
the first three types are Figure 5.1 (p. 98); alternative `3` is very bad for these types; the
remaining types are indifferent between all alternatives. -/
def richCounterUtility (a : Fin 4) : Fin 3 ⊕ ℝ → ℝ
  | Sum.inl i => (![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0], ![-10, -10, -10]] :
      Fin 4 → Fin 3 → ℝ) a i
  | Sum.inr x => x

/-- The decision rule of the counterexample: type `i` of Figure 5.1 gets alternative `i`, the
indifferent types get alternative `3`. -/
def richCounterRule : Fin 3 ⊕ ℝ → Fin 4
  | Sum.inl i => i.castSucc
  | Sum.inr _ => 3

/-- The type space of the counterexample is rich in the printed sense, for universal
indifference. -/
theorem richCounter_isRich : IsRich richCounterUtility :=
  ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial, fun v hv =>
    ⟨Sum.inr (v 0), fun a => le_antisymm (hv a 0 trivial) (hv 0 a trivial)⟩⟩

/-- The rule of the counterexample is weakly monotone. -/
theorem richCounter_weaklyMonotone : WeaklyMonotone richCounterUtility richCounterRule := by
  rintro (i | x) (j | y)
  · fin_cases i <;> fin_cases j <;> norm_num [richCounterUtility, richCounterRule]
  · fin_cases i <;> norm_num [richCounterUtility, richCounterRule]
  · fin_cases j <;> norm_num [richCounterUtility, richCounterRule]
  · simp [richCounterUtility]

/-- The rule of the counterexample is not implementable. -/
theorem richCounter_not_implementable : ¬ Implementable richCounterUtility richCounterRule := by
  rintro ⟨t, ht⟩
  have h1 := ht (Sum.inl 1) (Sum.inl 0)
  have h2 := ht (Sum.inl 2) (Sum.inl 1)
  have h3 := ht (Sum.inl 0) (Sum.inl 2)
  norm_num [richCounterUtility, richCounterRule] at h1 h2 h3
  linarith

/-- **Proposition 5.7** (Börgers, p. 109) is false as printed: on a finite set of alternatives and a
type space that is rich in the sense of Definition 5.10, a weakly monotone rule need not be
implementable. -/
theorem proposition_5_7_printed_false :
    ¬ ∀ (A Θ : Type) [Finite A] (u : A → Θ → ℝ) (q : Θ → A),
      IsRich u → WeaklyMonotone u q → Implementable u q :=
  fun h => richCounter_not_implementable
    (h _ _ _ _ richCounter_isRich richCounter_weaklyMonotone)

/-! ## An instance -/

/-- The types of the instance: utility functions on three alternatives of which `1` and `2` are both
at least as good as `0`, while `1` and `2` are not comparable. -/
def RichInstanceType : Type :=
  {v : Fin 3 → ℝ // v 0 ≤ v 1 ∧ v 0 ≤ v 2}

/-- The type space of the instance is a rich domain for an incomplete order. -/
theorem richInstance_isRichDomain :
    IsRichDomain (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a) := by
  refine ⟨fun a b => a = b ∨ b = 0, fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro a b c (rfl | rfl) (rfl | rfl) <;> simp
  · exact fun v hv => ⟨⟨v, hv 1 0 (Or.inr rfl), hv 2 0 (Or.inr rfl)⟩, fun _ => rfl⟩
  · rintro ⟨v, h1, h2⟩ a b (rfl | rfl)
    · exact le_rfl
    · fin_cases a
      · exact le_rfl
      · exact h1
      · exact h2

open Classical in
/-- A non-constant decision rule on the instance: alternative `1` if it is worth at least one unit
more than alternative `0`, otherwise alternative `0`. -/
noncomputable def richInstanceRule (θ : RichInstanceType) : Fin 3 :=
  if 1 ≤ θ.1 1 - θ.1 0 then 1 else 0

/-- The rule of the instance takes two values, is weakly monotone, and is therefore implementable by
Proposition 5.7. -/
theorem richInstance_implementable :
    (∃ θ, richInstanceRule θ = 1) ∧ (∃ θ, richInstanceRule θ = 0) ∧
      WeaklyMonotone (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a) richInstanceRule ∧
      Implementable (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a) richInstanceRule := by
  have hW : WeaklyMonotone (fun (a : Fin 3) (θ : RichInstanceType) => θ.1 a)
      richInstanceRule := by
    intro θ θ'
    simp only [richInstanceRule]
    split_ifs with h h'
    · linarith
    · linarith
    · linarith
    · linarith
  refine ⟨⟨⟨![0, 1, 0], by simp⟩, by simp [richInstanceRule]⟩,
    ⟨⟨![0, 0, 0], by simp⟩, by simp [richInstanceRule]⟩, hW,
    proposition_5_7 richInstance_isRichDomain hW⟩

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weak monotonicity does not suffice for lotteries

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.7 (p. 109): Proposition 5.7
does not apply if the alternatives are lotteries. The set of all lotteries over three outcomes and
the type space of *all* vectors of Bernoulli utilities admit a decision rule that is weakly monotone
and not implementable. What fails is richness and not finiteness: expected utility is linear in the
lottery, whereas `proposition_5_7` holds for infinite sets of alternatives too.

The rule depends on the two utility differences `x₁ = θ₁ - θ₀`, `x₂ = θ₂ - θ₀`, cut off at `±1`, and
adds a small rotation to the identity.
-/

namespace Borgers.IncentiveCompatibility

/-- The lotteries over a finite set of outcomes. -/
abbrev RichLottery (ι : Type*) [Fintype ι] : Type _ :=
  {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Expected utility of the lottery `p` for the vector `θ` of Bernoulli utilities. -/
def richExpectedUtility {ι : Type*} [Fintype ι] (p : RichLottery ι) (θ : ι → ℝ) : ℝ :=
  ∑ i, p.1 i * θ i

/-- A real number cut off at `-1` and `1`. -/
noncomputable def richClip (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- First coordinate of the rotated identity on the square. -/
noncomputable def richTwist₁ (a b : ℝ) : ℝ := a - (1 - a ^ 2) * b / 3

/-- Second coordinate of the rotated identity on the square. -/
noncomputable def richTwist₂ (a b : ℝ) : ℝ := b + (1 - b ^ 2) * a / 3

/-- The cut-off is in `[-1, 1]` and is `1` or `-1` where it changes the number. -/
theorem richClip_spec (x : ℝ) : -1 ≤ richClip x ∧ richClip x ≤ 1 ∧
    (richClip x = x ∨ (richClip x = 1 ∧ 1 ≤ x) ∨ (richClip x = -1 ∧ x ≤ -1)) := by
  unfold richClip
  rcases le_total x 1 with h | h
  · rcases le_total x (-1) with h' | h'
    · rw [min_eq_right h, max_eq_left h']
      exact ⟨le_rfl, by norm_num, Or.inr (Or.inr ⟨rfl, h'⟩)⟩
    · rw [min_eq_right h, max_eq_right h']
      exact ⟨h', h, Or.inl rfl⟩
  · rw [min_eq_left h, max_eq_right (by norm_num)]
    exact ⟨by norm_num, le_rfl, Or.inr (Or.inl ⟨rfl, h⟩)⟩

/-- The cut-off does not change numbers in `[-1, 1]`. -/
theorem richClip_of_mem {x : ℝ} (h : -1 ≤ x) (h' : x ≤ 1) : richClip x = x := by
  rw [richClip, min_eq_right h', max_eq_right h]

/-- The twist maps the square into `[-1, 1]` (first coordinate). -/
theorem richTwist₁_mem {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    -1 ≤ richTwist₁ a b ∧ richTwist₁ a b ≤ 1 := by
  have h1 : 0 ≤ (1 - a) * (1 + a) := mul_nonneg (by linarith) (by linarith)
  unfold richTwist₁
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hb')]
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 + b)]

/-- The twist maps the square into `[-1, 1]` (second coordinate). -/
theorem richTwist₂_mem {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    -1 ≤ richTwist₂ a b ∧ richTwist₂ a b ≤ 1 := by
  have h1 : 0 ≤ (1 - b) * (1 + b) := mul_nonneg (by linarith) (by linarith)
  unfold richTwist₂
  constructor
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 + a)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 ha')]

/-- The twist is a monotone map of the square. -/
theorem richTwist_monotone {a b a' b' : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (ha' : -1 ≤ a' ∧ a' ≤ 1) (hb' : -1 ≤ b' ∧ b' ≤ 1) :
    0 ≤ (richTwist₁ a b - richTwist₁ a' b') * (a - a')
      + (richTwist₂ a b - richTwist₂ a' b') * (b - b') := by
  -- `d₁, d₂` are the differences and `m`, `r` symmetric expressions bounded by one
  have sq : ∀ {x : ℝ}, -1 ≤ x ∧ x ≤ 1 → x ^ 2 ≤ 1 := fun h => by nlinarith [h.1, h.2]
  have hid : (richTwist₁ a b - richTwist₁ a' b') * (a - a')
      + (richTwist₂ a b - richTwist₂ a' b') * (b - b')
      = (a - a') ^ 2 * (1 + (a + a') * (b + b') / 6) + (b - b') ^ 2 * (1 - (a + a') * (b + b') / 6)
        + (a - a') * (b - b') * ((a ^ 2 + a' ^ 2) / 2 - (b ^ 2 + b' ^ 2) / 2) / 3 := by
    unfold richTwist₁ richTwist₂; ring
  have h1 : |(a + a') * (b + b')| ≤ 4 := by
    rw [abs_mul]
    have h2 : |a + a'| ≤ 2 := abs_le.2 ⟨by linarith [ha.1, ha'.1], by linarith [ha.2, ha'.2]⟩
    have h3 : |b + b'| ≤ 2 := abs_le.2 ⟨by linarith [hb.1, hb'.1], by linarith [hb.2, hb'.2]⟩
    nlinarith [abs_nonneg (a + a'), abs_nonneg (b + b')]
  have h4 : |(a ^ 2 + a' ^ 2) / 2 - (b ^ 2 + b' ^ 2) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [sq ha, sq ha', sq hb, sq hb', sq_nonneg a, sq_nonneg a',
      sq_nonneg b, sq_nonneg b']
  have h5 : |(a - a') * (b - b') * ((a ^ 2 + a' ^ 2) / 2 - (b ^ 2 + b' ^ 2) / 2)|
      ≤ ((a - a') ^ 2 + (b - b') ^ 2) / 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) h4).trans (abs_le.2 ⟨?_, ?_⟩)
    · nlinarith [sq_nonneg (a - a' + (b - b'))]
    · nlinarith [sq_nonneg (a - a' - (b - b'))]
  rw [hid]
  have h1' := abs_le.1 h1
  have h5' := abs_le.1 h5
  have h6 : (a - a') ^ 2 * (1 / 3) ≤ (a - a') ^ 2 * (1 + (a + a') * (b + b') / 6) :=
    mul_le_mul_of_nonneg_left (by linarith [h1'.1]) (sq_nonneg _)
  have h7 : (b - b') ^ 2 * (1 / 3) ≤ (b - b') ^ 2 * (1 - (a + a') * (b + b') / 6) :=
    mul_le_mul_of_nonneg_left (by linarith [h1'.2]) (sq_nonneg _)
  linarith [h5'.1, sq_nonneg (a - a'), sq_nonneg (b - b')]

/-- If `f` and `f'` are values in `[-1, 1]` that equal `±1` where the cut-off binds, then replacing
the numbers by their cut-offs lowers the product of differences. -/
theorem richClip_mul_le {x x' f f' : ℝ} (hf : -1 ≤ f ∧ f ≤ 1) (hf' : -1 ≤ f' ∧ f' ≤ 1)
    (h1 : richClip x = 1 → f = 1) (h2 : richClip x = -1 → f = -1)
    (h1' : richClip x' = 1 → f' = 1) (h2' : richClip x' = -1 → f' = -1) :
    (f - f') * (richClip x - richClip x') ≤ (f - f') * (x - x') := by
  have key : ∀ {y g g' : ℝ}, (-1 ≤ g' ∧ g' ≤ 1) → (richClip y = 1 → g = 1) →
      (richClip y = -1 → g = -1) → 0 ≤ (g - g') * (y - richClip y) := by
    intro y g g' hg' k1 k2
    rcases (richClip_spec y).2.2 with h | ⟨h, hy⟩ | ⟨h, hy⟩
    · rw [h, sub_self, mul_zero]
    · rw [k1 h, h]
      exact mul_nonneg (by linarith [hg'.2]) (by linarith)
    · rw [k2 h, h]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hg'.1]) (by linarith)
  nlinarith [key (y := x) hf' h1 h2, key (y := x') hf h1' h2']

/-- First coordinate of the decision rule before rescaling. -/
noncomputable def richField₁ (θ : Fin 3 → ℝ) : ℝ :=
  richTwist₁ (richClip (θ 1 - θ 0)) (richClip (θ 2 - θ 0))

/-- Second coordinate of the decision rule before rescaling. -/
noncomputable def richField₂ (θ : Fin 3 → ℝ) : ℝ :=
  richTwist₂ (richClip (θ 1 - θ 0)) (richClip (θ 2 - θ 0))

/-- The first coordinate lies in `[-1, 1]`. -/
theorem richField₁_mem (θ : Fin 3 → ℝ) : -1 ≤ richField₁ θ ∧ richField₁ θ ≤ 1 :=
  richTwist₁_mem (richClip_spec _).1 (richClip_spec _).2.1 (richClip_spec _).1
    (richClip_spec _).2.1

/-- The second coordinate lies in `[-1, 1]`. -/
theorem richField₂_mem (θ : Fin 3 → ℝ) : -1 ≤ richField₂ θ ∧ richField₂ θ ≤ 1 :=
  richTwist₂_mem (richClip_spec _).1 (richClip_spec _).2.1 (richClip_spec _).1
    (richClip_spec _).2.1

/-- The decision rule: outcomes `1` and `2` get the rescaled coordinates as probabilities. -/
noncomputable def richLotteryRule (θ : Fin 3 → ℝ) : RichLottery (Fin 3) :=
  ⟨![1 - (richField₁ θ + 1) / 4 - (richField₂ θ + 1) / 4, (richField₁ θ + 1) / 4,
      (richField₂ θ + 1) / 4], by
    have h1 := richField₁_mem θ
    have h2 := richField₂_mem θ
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ 1 - (richField₁ θ + 1) / 4 - (richField₂ θ + 1) / 4
        linarith [h1.2, h2.2]
      · change 0 ≤ (richField₁ θ + 1) / 4
        linarith [h1.1]
      · change 0 ≤ (richField₂ θ + 1) / 4
        linarith [h2.1]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring⟩

/-- Expected utility from the report `θ'` in terms of utility differences. -/
theorem richExpectedUtility_rule (θ θ' : Fin 3 → ℝ) :
    richExpectedUtility (richLotteryRule θ') θ = θ 0
      + ((richField₁ θ' + 1) * (θ 1 - θ 0) + (richField₂ θ' + 1) * (θ 2 - θ 0)) / 4 := by
  simp only [richExpectedUtility, richLotteryRule, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The rule is weakly monotone on the set of all Bernoulli utility vectors. -/
theorem richLotteryRule_weaklyMonotone :
    WeaklyMonotone richExpectedUtility richLotteryRule := by
  intro θ θ'
  simp only [richExpectedUtility_rule]
  have h1 := richTwist_monotone
    ⟨(richClip_spec (θ 1 - θ 0)).1, (richClip_spec (θ 1 - θ 0)).2.1⟩
    ⟨(richClip_spec (θ 2 - θ 0)).1, (richClip_spec (θ 2 - θ 0)).2.1⟩
    ⟨(richClip_spec (θ' 1 - θ' 0)).1, (richClip_spec (θ' 1 - θ' 0)).2.1⟩
    ⟨(richClip_spec (θ' 2 - θ' 0)).1, (richClip_spec (θ' 2 - θ' 0)).2.1⟩
  have h2 := richClip_mul_le (x := θ 1 - θ 0) (x' := θ' 1 - θ' 0) (richField₁_mem θ)
    (richField₁_mem θ') (fun h => by simp [richField₁, richTwist₁, h])
    (fun h => by simp [richField₁, richTwist₁, h])
    (fun h => by simp [richField₁, richTwist₁, h])
    (fun h => by simp [richField₁, richTwist₁, h])
  have h3 := richClip_mul_le (x := θ 2 - θ 0) (x' := θ' 2 - θ' 0) (richField₂_mem θ)
    (richField₂_mem θ') (fun h => by simp [richField₂, richTwist₂, h])
    (fun h => by simp [richField₂, richTwist₂, h])
    (fun h => by simp [richField₂, richTwist₂, h])
    (fun h => by simp [richField₂, richTwist₂, h])
  have h4 : 0 ≤ (richField₁ θ - richField₁ θ') * ((θ 1 - θ 0) - (θ' 1 - θ' 0))
      + (richField₂ θ - richField₂ θ') * ((θ 2 - θ 0) - (θ' 2 - θ' 0)) :=
    h1.trans (add_le_add h2 h3)
  linarith

/-- The rule is not implementable: a cycle of twelve types around the origin gains in total. -/
theorem richLotteryRule_not_implementable :
    ¬ Implementable richExpectedUtility richLotteryRule := by
  rintro ⟨t, ht⟩
  have key : ∀ a b a' b' : ℝ, (-1 ≤ a ∧ a ≤ 1) → (-1 ≤ b ∧ b ≤ 1) → (-1 ≤ a' ∧ a' ≤ 1) →
      (-1 ≤ b' ∧ b' ≤ 1) →
      ((richTwist₁ a b + 1) * a' + (richTwist₂ a b + 1) * b') / 4 - t ![0, a, b]
        ≤ ((richTwist₁ a' b' + 1) * a' + (richTwist₂ a' b' + 1) * b') / 4 - t ![0, a', b'] := by
    intro a b a' b' ha hb ha' hb'
    have h := ht ![0, a', b'] ![0, a, b]
    simp only [richExpectedUtility_rule, richField₁, richField₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_add, richClip_of_mem ha.1 ha.2,
      richClip_of_mem hb.1 hb.2, richClip_of_mem ha'.1 ha'.2, richClip_of_mem hb'.1 hb'.2] at h
    exact h
  have h1 := key (7 / 50) (2 / 50) (5 / 50) (5 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := key (5 / 50) (5 / 50) (2 / 50) (7 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := key (2 / 50) (7 / 50) (-2 / 50) (7 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h4 := key (-2 / 50) (7 / 50) (-5 / 50) (5 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h5 := key (-5 / 50) (5 / 50) (-7 / 50) (2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h6 := key (-7 / 50) (2 / 50) (-7 / 50) (-2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h7 := key (-7 / 50) (-2 / 50) (-5 / 50) (-5 / 50) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := key (-5 / 50) (-5 / 50) (-2 / 50) (-7 / 50) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := key (-2 / 50) (-7 / 50) (2 / 50) (-7 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h10 := key (2 / 50) (-7 / 50) (5 / 50) (-5 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h11 := key (5 / 50) (-5 / 50) (7 / 50) (-2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h12 := key (7 / 50) (-2 / 50) (7 / 50) (2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [richTwist₁, richTwist₂] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  linarith

/-- **Section 5.7** (Börgers, p. 109). Weak monotonicity does not imply implementability when the
alternatives are the lotteries over three outcomes, even if every vector of Bernoulli utilities is a
type. -/
theorem claim_5_7_lotteries :
    ∃ q : (Fin 3 → ℝ) → RichLottery (Fin 3),
      WeaklyMonotone richExpectedUtility q ∧ ¬ Implementable richExpectedUtility q :=
  ⟨richLotteryRule, richLotteryRule_weaklyMonotone, richLotteryRule_not_implementable⟩

/-- The type space of all Bernoulli utilities on lotteries is rich in the printed sense of
Definition 5.10, because it contains the constant utilities, but it is not a rich domain: the
utilities of the types are not all the functions representing any order of the lotteries. -/
theorem claim_5_7_lotteries_not_richDomain :
    IsRich (richExpectedUtility (ι := Fin 3)) ∧
      ¬ IsRichDomain (richExpectedUtility (ι := Fin 3)) := by
  refine ⟨⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial, fun v hv => ?_⟩,
    fun h => richLotteryRule_not_implementable
      (proposition_5_7 h richLotteryRule_weaklyMonotone)⟩
  refine ⟨fun _ => v (richLotteryRule 0), fun p => ?_⟩
  rw [richExpectedUtility, ← Finset.sum_mul, p.2.2, one_mul]
  exact le_antisymm (hv _ _ trivial) (hv _ _ trivial)

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An envelope theorem for suprema of convex functions on an interval

Tools for Proposition 5.8 (Börgers, *An Introduction to the Theory of Mechanism Design*, p. 109).
`W` is the value of a family of convex continuous functions `φ z` on `[0, 1]`, with `φ z` optimal at
`z`. No bound on slopes is assumed, so `W` need not be Lipschitz; it is continuous up to the end
points because it is convex and the family is continuous. Then `W 1 - W 0` is the integral of any
selection of subgradients of the optimal functions, in particular of their right derivatives.
-/

namespace Borgers.IncentiveCompatibility

/-- If `W` is differentiable with derivative `g` off a countable set and `σ (W r - c r)` is monotone
for `σ = 1` or `σ = -1`, then `g` is integrable. -/
theorem revenue_integrable_of_monotone {W g : ℝ → ℝ} {a b σ c : ℝ} (hab : a ≤ b) {C : Set ℝ}
    (hC : C.Countable) (hd : ∀ x ∈ Set.Ioo a b \ C, HasDerivAt W (g x) x) (hσ : σ * σ = 1)
    (hm : MonotoneOn (fun r => σ * (W r - c * r)) (Set.Icc a b)) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  rw [← Set.uIcc_of_le hab] at hm
  have h1 := ((hm.intervalIntegrable_deriv).const_mul σ).add
    (intervalIntegrable_const (c := c) (μ := MeasureTheory.volume))
  refine h1.congr_ae ?_
  rw [Set.uIoc_of_le hab]
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [(hC.union (Set.countable_singleton b)).ae_notMem MeasureTheory.volume]
    with x hx hxI
  have hxb : x ≠ b := fun h => hx (Or.inr h)
  have hxC : x ∉ C := fun h => hx (Or.inl h)
  have h2 := ((hd x ⟨⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩, hxC⟩).sub
    ((hasDerivAt_id x).const_mul c)).const_mul σ
  have h3 : deriv (fun r => σ * (W r - c * r)) x = σ * (g x - c * 1) := h2.deriv
  simp only [h3]
  linear_combination (g x - c) * hσ

/-- A continuous function on `[0, 1]` is the integral of any selection of its subgradients at the
interior points. The selection may be unbounded near the end points. -/
theorem revenue_integral_of_subgradient {W g : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc 0 1))
    (hg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, W s + g s * (r - s) ≤ W r) :
    IntervalIntegrable g MeasureTheory.volume 0 1 ∧ ∫ s in (0 : ℝ)..1, g s = W 1 - W 0 := by
  have hsub : ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 :=
    fun h => Set.Ioo_subset_Icc_self h
  have hmono : MonotoneOn g (Set.Ioo 0 1) := by
    intro s hs r hr hsr
    rcases hsr.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h1 := hg s hs r (hsub hr)
    have h2 := hg r hr s (hsub hs)
    by_contra h
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) (sub_pos.2 hlt)]
  let C : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Set.Ioo 0 1) x}
  have hC : C.Countable := hmono.countable_not_continuousWithinAt
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ C, HasDerivAt W (g x) x := by
    rintro x ⟨hx, hxC⟩
    have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have hc : ContinuousAt g x := by
      by_contra h
      exact hxC ⟨hx, fun h' => h (h'.continuousAt hnhds)⟩
    have hc' : Filter.Tendsto g (nhdsWithin x {x}ᶜ) (nhds (g x)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmin := (tendsto_const_nhds (x := g x)).min hc'
    have hmax := (tendsto_const_nhds (x := g x)).max hc'
    rw [min_self] at hmin
    rw [max_self] at hmax
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : ∀ᶠ r in nhdsWithin x {x}ᶜ,
        min (g x) (g r) ≤ slope W x r ∧ slope W x r ≤ max (g x) (g r) := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with r hr hne
      have h1 := hg x hx r (hsub hr)
      have h2 := hg r hr x (hsub hx)
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (show r ≠ x from hne) with hlt | hlt
      · have h3 : r - x < 0 := sub_neg.2 hlt
        refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_left _ _)⟩
        · rw [le_div_iff_of_neg h3]; linarith
        · rw [div_le_iff_of_neg h3]; linarith
      · have h3 : 0 < r - x := sub_pos.2 hlt
        refine ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
        · rw [le_div_iff₀ h3]; linarith
        · rw [div_le_iff₀ h3]; linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax (hev.mono fun _ h => h.1)
      (hev.mono fun _ h => h.2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hI1 : IntervalIntegrable g MeasureTheory.volume 0 (1 / 2) := by
    refine revenue_integrable_of_monotone (σ := -1) (c := g (1 / 2)) (by norm_num) hC
      (fun x hx => hd x ⟨⟨hx.1.1, hx.1.2.trans hhalf.2⟩, hx.2⟩) (by norm_num) ?_
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hyI : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hlt, hy.2.trans_lt hhalf.2⟩
    have h1 := hg y hyI x ⟨hx.1, hx.2.trans hhalf.2.le⟩
    have h2 := hmono hyI hhalf hy.2
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hxy)]
  have hI2 : IntervalIntegrable g MeasureTheory.volume (1 / 2) 1 := by
    refine revenue_integrable_of_monotone (σ := 1) (c := g (1 / 2)) (by norm_num) hC
      (fun x hx => hd x ⟨⟨hhalf.1.trans hx.1.1, hx.1.2⟩, hx.2⟩) (by norm_num) ?_
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hhalf.1.trans_le hx.1, hlt.trans_le hy.2⟩
    have h1 := hg x hxI y ⟨hhalf.1.le.trans hy.1, hy.2⟩
    have h2 := hmono hhalf hxI hx.1
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hxy)]
  exact ⟨hI1.trans hI2, MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le W g
    zero_le_one hC hW hd (hI1.trans hI2)⟩

/-- The right derivative of a convex function on `[0, 1]` at an interior point is a subgradient. -/
theorem revenue_rightDeriv_subgradient {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {s r : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    f s + derivWithin f (Set.Ioi s) s * (r - s) ≤ f r := by
  have hsi : s ∈ interior (Set.Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  rcases lt_trichotomy s r with h | rfl | h
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hsi hr h
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 := (hf.slope_le_leftDeriv_of_mem_interior hr hsi h).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hsi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- The upper envelope `W` of a family of convex continuous functions on `[0, 1]`, attained by `φ z`
at `z`, is convex and continuous on the closed interval. -/
theorem revenue_envelope_continuousOn {W : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hconv : ∀ z ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Icc 0 1) (φ z))
    (hcont : ∀ z ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (φ z) (Set.Icc 0 1))
    (heq : ∀ z ∈ Set.Icc (0 : ℝ) 1, φ z z = W z)
    (hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, φ z r ≤ W r) :
    ConvexOn ℝ (Set.Icc 0 1) W ∧ ContinuousOn W (Set.Icc 0 1) := by
  have hW : ConvexOn ℝ (Set.Icc 0 1) W := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    rw [← heq _ hz]
    exact ((hconv _ hz).2 hx hy ha hb hab).trans
      (add_le_add (smul_le_smul_of_nonneg_left (hle _ hz x hx) ha)
        (smul_le_smul_of_nonneg_left (hle _ hz y hy) hb))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hchord : ∀ r ∈ Set.Icc (0 : ℝ) 1, W r ≤ (1 - r) * W 0 + r * W 1 := by
    intro r hr
    have h := hW.2 h0 h1 (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using h
  -- at an end point `W` lies between the optimal function there and the chord
  have hend : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 - x) * W 0 + x * W 1 = W x →
      ContinuousWithinAt W (Set.Icc 0 1) x := by
    intro x hx hxe
    have hl : Filter.Tendsto (φ x) (nhdsWithin x (Set.Icc 0 1)) (nhds (W x)) :=
      heq x hx ▸ hcont x hx x hx
    have hu : Filter.Tendsto (fun r : ℝ => (1 - r) * W 0 + r * W 1)
        (nhdsWithin x (Set.Icc 0 1)) (nhds (W x)) := by
      have h : Continuous fun r : ℝ => (1 - r) * W 0 + r * W 1 := by fun_prop
      exact hxe ▸ h.continuousWithinAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (eventually_nhdsWithin_of_forall fun r hr => hle x hx r hr)
      (eventually_nhdsWithin_of_forall hchord)
  refine ⟨hW, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact hend 0 h0 (by ring)
  rcases hx.2.eq_or_lt with rfl | hx1
  · exact hend 1 h1 (by ring)
  have hi := hW.continuousOn_interior
  rw [interior_Icc] at hi
  exact (hi.continuousAt (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩)).continuousWithinAt

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue equivalence with convex type spaces and convex utility

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.8 (pp. 109-110):
Proposition 5.8 (Krishna and Maenner 2001) and the claims of the text.

* `proposition_5_8_printed_false`: as printed the proposition is false, because a convex function
  can jump at the boundary of its domain.
* `proposition_5_8`: it is true if utility is also continuous in the type. The set of alternatives
  is arbitrary and the type space is a convex subset of any real topological vector space.
  Continuity along line segments suffices (`proposition_5_8_segment`), and no continuity needs to
  be assumed if the type space is open (`proposition_5_8_isOpen`) or if every segment can be
  prolonged in it (`proposition_5_8_prolong`), as in a relatively open convex set.
* `claim_5_8_envelope`: the payoff difference of two types is the integral of the right directional
  derivatives of the utility of the chosen alternatives along the segment between them. No bound on
  the slopes is needed, also when there are infinitely many alternatives.
-/

namespace Borgers.IncentiveCompatibility

variable {A : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The type at the point `s` of the segment from `x` to `y`, constant outside `[0, 1]`. -/
noncomputable def revenueSegment {S : Set E} (hS : Convex ℝ S) (x y : S) (s : ℝ) : S :=
  ⟨AffineMap.lineMap (x : E) (y : E) (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ),
    hS.lineMap_mem x.2 y.2 (Set.projIcc (0 : ℝ) 1 zero_le_one s).2⟩

/-- On `[0, 1]` the segment is the usual affine map. -/
theorem revenueSegment_coe {S : Set E} (hS : Convex ℝ S) (x y : S) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (revenueSegment hS x y s : E) = AffineMap.lineMap (x : E) (y : E) s := by
  simp only [revenueSegment, Set.projIcc_of_mem zero_le_one hs]

/-- A convex function on `S` is convex along segments in `S`. -/
theorem revenue_convexOn_segment {S : Set E} (hS : Convex ℝ S) {f : E → ℝ}
    (hf : ConvexOn ℝ S f) (x y : S) :
    ConvexOn ℝ (Set.Icc 0 1) (fun r : ℝ => f (AffineMap.lineMap (x : E) (y : E) r)) :=
  (hf.comp_affineMap (AffineMap.lineMap (x : E) (y : E))).subset
    (fun _ hr => hS.lineMap_mem x.2 y.2 hr) (convex_Icc 0 1)

/-- The envelope formula along a segment for any selection `g` of subgradients: `g s` is a
subgradient at `s` of the utility of the alternative chosen at the point `s` of the segment. -/
theorem revenue_segment_integral {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a)) {q : S → A} {t : S → ℝ}
    (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t) (x y : S)
    (hcont : ∀ a, ContinuousOn (fun r : ℝ => u a (AffineMap.lineMap (x : E) (y : E) r))
      (Set.Icc 0 1))
    {g : ℝ → ℝ} (hg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      u (q (revenueSegment hS x y s)) (AffineMap.lineMap (x : E) (y : E) s) + g s * (r - s)
        ≤ u (q (revenueSegment hS x y s)) (AffineMap.lineMap (x : E) (y : E) r)) :
    IntervalIntegrable g MeasureTheory.volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, g s = (u (q y) y - t y) - (u (q x) x - t x) := by
  let p : ℝ → S := revenueSegment hS x y
  let W : ℝ → ℝ := fun s => u (q (p s)) (p s) - t (p s)
  let φ : ℝ → ℝ → ℝ := fun z r => u (q (p z)) (AffineMap.lineMap (x : E) (y : E) r) - t (p z)
  have hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, (p s : E) = AffineMap.lineMap (x : E) (y : E) s :=
    fun s hs => revenueSegment_coe hS x y hs
  have heq : ∀ z ∈ Set.Icc (0 : ℝ) 1, φ z z = W z := fun z hz => by simp only [φ, W, hp z hz]
  have hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, φ z r ≤ W r := by
    intro z _ r hr
    have h := hIC (p r) (p z)
    simp only [φ, W]
    rw [← hp r hr]
    exact h
  have hW := (revenue_envelope_continuousOn
    (fun z _ => (revenue_convexOn_segment hS (hconv (q (p z))) x y).add_const (-t (p z)))
    (fun z _ => (hcont (q (p z))).sub continuousOn_const) heq hle).2
  have key := revenue_integral_of_subgradient hW (g := g) (fun s hs r hr => by
    have hs' := Set.Ioo_subset_Icc_self hs
    have h1 := hg s hs r hr
    have h2 := hle s hs' r hr
    rw [← heq s hs']
    simp only [φ] at h2 ⊢
    linarith)
  have e0 : p 0 = x :=
    Subtype.ext (by rw [hp 0 ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero])
  have e1 : p 1 = y :=
    Subtype.ext (by rw [hp 1 ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one])
  simpa only [W, e0, e1] using key

/-- **Section 5.8** (Börgers, pp. 109-110): the envelope formula behind Proposition 5.8. In an
incentive-compatible mechanism the payoff difference between the types `y` and `x` is the integral
over the segment between them of the right directional derivative of the utility of the alternative
chosen at each point. The right side does not depend on the transfers. -/
theorem claim_5_8_envelope {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a)) {q : S → A} {t : S → ℝ}
    (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t) (x y : S)
    (hcont : ∀ a, ContinuousOn (fun r : ℝ => u a (AffineMap.lineMap (x : E) (y : E) r))
      (Set.Icc 0 1)) :
    (u (q y) y - t y) - (u (q x) x - t x) = ∫ s in (0 : ℝ)..1,
      derivWithin (fun r : ℝ => u (q (revenueSegment hS x y s))
        (AffineMap.lineMap (x : E) (y : E) r)) (Set.Ioi s) s :=
  (revenue_segment_integral hS hconv hIC x y hcont fun _ hs _ hr =>
    revenue_rightDeriv_subgradient (revenue_convexOn_segment hS (hconv _) x y) hs hr).2.symm

/-- Adding a constant to the transfers preserves incentive compatibility, for any type space. -/
theorem revenue_translate {Θ : Type*} {u : A → Θ → ℝ} {q : Θ → A} {t t' : Θ → ℝ} {τ : ℝ}
    (hIC : IsIncentiveCompatible u q t) (h : ∀ θ, t' θ = t θ + τ) :
    IsIncentiveCompatible u q t' :=
  fun θ θ' => by rw [h, h]; linarith [hIC θ θ']

/-- **Proposition 5.8** (Börgers, p. 109; Krishna and Maenner 2001), corrected, in the form with the
weakest continuity assumption: `Θ` is a convex subset of a real vector space, and utility is convex
in the type and continuous along each segment in `Θ`. The set of alternatives is arbitrary. -/
theorem proposition_5_8_segment {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a))
    (hcont : ∀ a, ∀ x ∈ S, ∀ y ∈ S,
      ContinuousOn (fun r : ℝ => u a (AffineMap.lineMap x y r)) (Set.Icc 0 1))
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ := by
  refine ⟨fun hIC' => ?_, fun ⟨_, hτ⟩ => revenue_translate hIC hτ⟩
  rcases isEmpty_or_nonempty S with hE | ⟨⟨x⟩⟩
  · exact ⟨0, fun θ => (hE.false θ).elim⟩
  refine ⟨t' x - t x, fun y => ?_⟩
  have h1 := claim_5_8_envelope hS hconv hIC x y fun a => hcont a x x.2 y y.2
  have h2 := claim_5_8_envelope hS hconv hIC' x y fun a => hcont a x x.2 y y.2
  linarith

/-- **Proposition 5.8** (Börgers, p. 109; Krishna and Maenner 2001), corrected. `Θ` is a convex
subset of a real topological vector space, for example a Euclidean space, and `u(a, θ)` is a convex
and *continuous* function of `θ`. If `(q, t)` is incentive-compatible, then `(q, t')` is
incentive-compatible if and only if `t'` and `t` differ by a constant. -/
theorem proposition_5_8 [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ} (hconv : ∀ a, ConvexOn ℝ S (u a))
    (hcont : ∀ a, ContinuousOn (u a) S)
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ :=
  proposition_5_8_segment hS hconv (fun a _ hx _ hy => (hcont a).comp
    AffineMap.lineMap_continuous.continuousOn fun _ hr => hS.lineMap_mem hx hy hr) hIC t'

/-- Proposition 5.8 without a continuity assumption, if every segment in the type space can be
prolonged a little within it. Relatively open convex sets have this property. -/
theorem proposition_5_8_prolong {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a))
    (hopen : ∀ x ∈ S, ∀ y ∈ S, ∃ ε > (0 : ℝ), AffineMap.lineMap x y (-ε) ∈ S)
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ := by
  refine proposition_5_8_segment hS hconv (fun a x hx y hy => ?_) hIC t'
  have hf := (hconv a).comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
  refine hf.continuousOn_interior.mono ?_
  obtain ⟨ε, hε, h1⟩ := hopen x hx y hy
  obtain ⟨δ, hδ, h2⟩ := hopen y hy x hx
  have h3 : AffineMap.lineMap x y (1 + δ) ∈ S := by
    rw [← AffineMap.lineMap_apply_one_sub]
    convert h2 using 2
    ring
  have hsub : Set.Icc (-ε) (1 + δ) ⊆ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) ⁻¹' S :=
    hf.1.ordConnected.out h1 h3
  exact fun r hr => mem_interior.2 ⟨Set.Ioo (-ε) (1 + δ),
    Set.Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, by linarith [hr.1], by linarith [hr.2]⟩

/-- Proposition 5.8 holds as printed, without continuity, if the convex type space is open. -/
theorem proposition_5_8_isOpen [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S) (hO : IsOpen S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a))
    {q : S → A} {t : S → ℝ} (hIC : IsIncentiveCompatible (fun a (θ : S) => u a θ) q t)
    (t' : S → ℝ) :
    IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ := by
  refine proposition_5_8_prolong hS hconv (fun x hx y _ => ?_) hIC t'
  have hc : Continuous fun r : ℝ => AffineMap.lineMap x y (-r) :=
    AffineMap.lineMap_continuous.comp continuous_neg
  have hev : ∀ᶠ r in nhds (0 : ℝ), AffineMap.lineMap x y (-r) ∈ S := by
    refine hc.continuousAt.eventually_mem (hO.mem_nhds ?_)
    rwa [neg_zero, AffineMap.lineMap_apply_zero]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, half_pos hε, h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- **Section 5.8** (Börgers, p. 110). The transfer rules that implement `q` are one function and
all its translations by constants. -/
theorem claim_5_8_parallel_translations [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S) {u : A → E → ℝ}
    (hconv : ∀ a, ConvexOn ℝ S (u a)) (hcont : ∀ a, ContinuousOn (u a) S) {q : S → A}
    (hq : Implementable (fun a (θ : S) => u a θ) q) :
    ∃ t : S → ℝ, {t' | IsIncentiveCompatible (fun a (θ : S) => u a θ) q t'}
      = Set.range fun (τ : ℝ) (θ : S) => t θ + τ := by
  obtain ⟨t, ht⟩ := hq
  refine ⟨t, Set.ext fun t' => (proposition_5_8 hS hconv hcont ht t').trans ?_⟩
  exact exists_congr fun τ => ⟨fun h => funext fun θ => (h θ).symm, fun h θ => (congrFun h θ).symm⟩

/-- **Section 5.8** (Börgers, p. 109). If the alternatives are the lotteries over a finite set of
outcomes and a type is the vector of Bernoulli utilities, then utility is linear in the type, hence
convex and continuous. -/
theorem claim_5_8_lotteries_convex {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (p : RichLottery ι) :
    (∀ (a b : ℝ) (θ θ' : ι → ℝ), richExpectedUtility p (a • θ + b • θ')
        = a * richExpectedUtility p θ + b * richExpectedUtility p θ') ∧
      ConvexOn ℝ S (richExpectedUtility p) ∧ Continuous (richExpectedUtility p) := by
  have hlin : ∀ (a b : ℝ) (θ θ' : ι → ℝ), richExpectedUtility p (a • θ + b • θ')
      = a * richExpectedUtility p θ + b * richExpectedUtility p θ' := by
    intro a b θ θ'
    simp only [richExpectedUtility, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hlin, ⟨hS, fun x _ y _ a b _ _ _ => (hlin a b x y).le⟩, ?_⟩
  unfold richExpectedUtility
  fun_prop

/-- **Section 5.8** (Börgers, p. 109). Revenue equivalence for lotteries: for every convex set of
vectors of Bernoulli utilities the transfers are determined up to a constant. -/
theorem claim_5_8_lotteries {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    {q : S → RichLottery ι} {t : S → ℝ}
    (hIC : IsIncentiveCompatible (fun p (θ : S) => richExpectedUtility p θ) q t) (t' : S → ℝ) :
    IsIncentiveCompatible (fun p (θ : S) => richExpectedUtility p θ) q t' ↔
      ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ :=
  proposition_5_8 hS (fun p => (claim_5_8_lotteries_convex hS p).2.1)
    (fun p => (claim_5_8_lotteries_convex hS p).2.2.continuousOn) hIC t'

/-! ## The printed statement fails -/

open Classical in
/-- Utilities of the counterexample to the printed Proposition 5.8: alternative `false` is worth
nothing, alternative `true` is worth one unit to type `1` only. -/
noncomputable def revenueJumpUtility (a : Bool) (θ : ℝ) : ℝ :=
  if a = true ∧ 1 ≤ θ then 1 else 0

/-- The utilities of the counterexample are convex functions on `[0, 1]`. -/
theorem revenueJumpUtility_convexOn (a : Bool) :
    ConvexOn ℝ (Set.Icc 0 1) (revenueJumpUtility a) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy b c hb hc hbc => ?_⟩
  have h0 : ∀ z, 0 ≤ revenueJumpUtility a z := fun z => by
    unfold revenueJumpUtility; split_ifs <;> norm_num
  simp only [smul_eq_mul]
  by_cases h : a = true ∧ 1 ≤ b * x + c * y
  · have e1 : b * (1 - x) = 0 := le_antisymm (by nlinarith [mul_nonneg hc (sub_nonneg.2 hy.2)])
      (mul_nonneg hb (sub_nonneg.2 hx.2))
    have e2 : c * (1 - y) = 0 := le_antisymm (by nlinarith [mul_nonneg hb (sub_nonneg.2 hx.2)])
      (mul_nonneg hc (sub_nonneg.2 hy.2))
    have f1 : b * revenueJumpUtility a x = b := by
      rcases mul_eq_zero.1 e1 with e | e
      · rw [e, zero_mul]
      · have : (1 : ℝ) ≤ x := by linarith
        simp [revenueJumpUtility, h.1, this]
    have f2 : c * revenueJumpUtility a y = c := by
      rcases mul_eq_zero.1 e2 with e | e
      · rw [e, zero_mul]
      · have : (1 : ℝ) ≤ y := by linarith
        simp [revenueJumpUtility, h.1, this]
    have f3 : revenueJumpUtility a (b * x + c * y) = 1 := by simp [revenueJumpUtility, h]
    rw [f1, f2, f3, hbc]
  · have f3 : revenueJumpUtility a (b * x + c * y) = 0 := by simp only [revenueJumpUtility, h,
      ↓reduceIte]
    rw [f3]
    exact add_nonneg (mul_nonneg hb (h0 x)) (mul_nonneg hc (h0 y))

open Classical in
/-- In the counterexample, the rule that chooses `true` for type `1` only is implemented by every
price for `true` between zero and one. -/
theorem revenueJump_incentiveCompatible {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    IsIncentiveCompatible (fun a (θ : Set.Icc (0 : ℝ) 1) => revenueJumpUtility a θ)
      (fun θ => decide (1 ≤ (θ : ℝ))) (fun θ => if 1 ≤ (θ : ℝ) then c else 0) := by
  intro θ θ'
  by_cases h : 1 ≤ (θ : ℝ) <;> by_cases h' : 1 ≤ (θ' : ℝ) <;>
    simp [revenueJumpUtility, h, h', hc, hc']

/-- **Proposition 5.8** (Börgers, p. 109) is false as printed: with types in `[0, 1]`, two
alternatives and utilities that are convex in the type, two transfer schemes that implement the same
rule need not differ by a constant. -/
theorem proposition_5_8_printed_false :
    ¬ ∀ (A : Type) [Finite A] (S : Set ℝ) (u : A → ℝ → ℝ) (q : S → A) (t t' : S → ℝ),
      Convex ℝ S → (∀ a, ConvexOn ℝ S (u a)) →
      IsIncentiveCompatible (fun a (θ : S) => u a θ) q t →
      (IsIncentiveCompatible (fun a (θ : S) => u a θ) q t' ↔ ∃ τ : ℝ, ∀ θ, t' θ = t θ + τ) := by
  intro h
  obtain ⟨τ, hτ⟩ := (h Bool (Set.Icc 0 1) revenueJumpUtility _ _ _ (convex_Icc 0 1)
    revenueJumpUtility_convexOn (revenueJump_incentiveCompatible le_rfl zero_le_one)).1
    (revenueJump_incentiveCompatible zero_le_one le_rfl)
  have h0 := hτ ⟨0, le_rfl, zero_le_one⟩
  have h1 := hτ ⟨1, zero_le_one, le_rfl⟩
  norm_num at h0 h1
  linarith

/-! ## The assumptions of Section 5.8 and an instance -/

/-- **Section 5.8** (Börgers, p. 109, with note 3): on a finite type space transfers need not be
unique up to a constant. Two types, and a good that only the type `true` values: every price
between zero and one implements the same rule. -/
theorem claim_5_8_finite_types :
    let u : Bool → Bool → ℝ := fun a θ => if a = true ∧ θ = true then 1 else 0
    (∀ c : ℝ, 0 ≤ c → c ≤ 1 → IsIncentiveCompatible u id fun θ => if θ = true then c else 0) ∧
      ¬ ∃ τ : ℝ, ∀ θ : Bool, (if θ = true then (1 : ℝ) else 0)
        = (if θ = true then (0 : ℝ) else 0) + τ := by
  intro u
  refine ⟨fun c hc hc' θ θ' => ?_, ?_⟩
  · cases θ <;> cases θ' <;> simp [u, hc, hc']
  · rintro ⟨τ, h⟩
    have h1 := h true
    have h2 := h false
    norm_num at h1 h2
    linarith

/-- **Section 5.8** (Börgers, p. 109): convexity of the type space alone is not enough, even if
utility is Lipschitz continuous in the type. With `u(a, θ) = -|a - θ|` on `[0, 1]` the rule
`q θ = θ` is implemented by the transfers `0` and by the transfers `θ`. -/
theorem claim_5_8_convex_types_not_enough :
    let u : ℝ → Set.Icc (0 : ℝ) 1 → ℝ := fun a θ => -|a - θ|
    (∀ a θ θ', |u a θ - u a θ'| ≤ |(θ : ℝ) - θ'|) ∧
      IsIncentiveCompatible u (fun θ => θ) (fun _ => 0) ∧
      IsIncentiveCompatible u (fun θ => θ) (fun θ => θ) ∧
      ¬ ∃ τ : ℝ, ∀ θ : Set.Icc (0 : ℝ) 1, (θ : ℝ) = 0 + τ := by
  intro u
  refine ⟨fun a θ θ' => ?_, fun θ θ' => ?_, fun θ θ' => ?_, ?_⟩
  · have h := abs_abs_sub_abs_le (a - θ') (a - θ)
    have e : (a - θ' - (a - θ) : ℝ) = θ - θ' := by ring
    rw [e] at h
    have e' : u a θ - u a θ' = |a - θ'| - |a - θ| := by simp only [u]; ring
    rwa [e']
  · simp only [u, sub_self, abs_zero, neg_zero, sub_zero]
    exact neg_nonpos.2 (abs_nonneg _)
  · simp only [u, sub_self, abs_zero, neg_zero]
    linarith [neg_abs_le ((θ' : ℝ) - θ)]
  · rintro ⟨τ, h⟩
    have h0 := h ⟨0, le_rfl, zero_le_one⟩
    have h1 := h ⟨1, zero_le_one, le_rfl⟩
    simp only at h0 h1
    linarith

/-- An instance of the hypotheses of Proposition 5.8 with infinitely many alternatives: types in
`[0, 1]`, quantities `a`, utility `a θ` and the rule `q θ = θ`. The transfers that implement the
rule are exactly the functions `θ ^ 2 / 2 + τ`. -/
theorem revenue_instance (t' : Set.Icc (0 : ℝ) 1 → ℝ) :
    IsIncentiveCompatible (fun (a : ℝ) (θ : Set.Icc (0 : ℝ) 1) => a * θ) (fun θ => θ) t' ↔
      ∃ τ : ℝ, ∀ θ, t' θ = (θ : ℝ) ^ 2 / 2 + τ :=
  proposition_5_8 (convex_Icc (0 : ℝ) 1) (u := fun a θ => a * θ)
    (fun a => ⟨convex_Icc 0 1, fun x _ y _ b c _ _ _ => by
      simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩)
    (fun a => (continuous_const.mul continuous_id).continuousOn)
    (fun θ θ' => by nlinarith [sq_nonneg ((θ : ℝ) - θ')]) t'

end Borgers.IncentiveCompatibility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Individual rationality through the lowest type

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.9 (pp. 110-111):
Definition 5.11, Proposition 5.9 and the special cases of earlier chapters to which the text refers.

Proposition 5.9 needs only that every other type is higher than the lowest one and that the outside
option is the worst alternative. Completeness and transitivity of the order, and comparability of
the other types with each other, are not used and are not assumed.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- **Definition 5.11** (Börgers, p. 110). The direct mechanism `(q, t)` is individually rational
with outside option `a`. -/
def IsIndividuallyRational (u : A → Θ → ℝ) (q : Θ → A) (t : Θ → ℝ) (a : A) : Prop :=
  ∀ θ, u a θ ≤ u (q θ) θ - t θ

/-- **Proposition 5.9** (Börgers, pp. 110-111). Let `θlow` be the lowest type and `alow` the worst
alternative in the order `R`. An incentive-compatible mechanism is individually rational with
outside option `alow` if and only if it is so for the type `θlow`. -/
theorem proposition_5_9 {u : A → Θ → ℝ} {R : A → A → Prop} {q : Θ → A} {t : Θ → ℝ}
    {θlow : Θ} {alow : A} (hlow : ∀ θ, θ ≠ θlow → HigherType u R θ θlow)
    (hworst : ∀ b, b ≠ alow → R b alow) (hIC : IsIncentiveCompatible u q t) :
    IsIndividuallyRational u q t alow ↔ u alow θlow ≤ u (q θlow) θlow - t θlow := by
  refine ⟨fun h => h θlow, fun h θ => ?_⟩
  by_cases hθ : θ = θlow
  · exact hθ ▸ h
  have hle : u (q θlow) θlow - u alow θlow ≤ u (q θlow) θ - u alow θ := by
    by_cases hq : q θlow = alow
    · rw [hq, sub_self, sub_self]
    · exact (hlow θ hθ).diff_le (hworst _ hq)
  linarith [hIC θ θlow]

/-- The lowest type exists in the sense of Proposition 5.9 as soon as the type space is
one-dimensional and no type is lower than `θlow`. -/
theorem participation_lowest_of_oneDimensional {u : A → Θ → ℝ} {R : A → A → Prop} {θlow : Θ}
    (h1 : OneDimensional u R) (hmin : ∀ θ, θ ≠ θlow → ¬ HigherType u R θlow θ) :
    ∀ θ, θ ≠ θlow → HigherType u R θ θlow :=
  fun θ hθ => (h1 θ θlow hθ).resolve_right (hmin θ hθ)

/-- **Section 5.9** (Börgers, p. 110): the buyer of Chapters 2-4. The alternatives are quantities
(or probabilities of obtaining the good) `x ≥ 0`, the types are valuations in `[lo, hi]`, and the
outside option is not obtaining the good. Individual rationality is the constraint of `lo`. -/
theorem claim_5_9_buyer {lo hi : ℝ} (h : lo ≤ hi) {q : Set.Icc lo hi → Set.Ici (0 : ℝ)}
    {t : Set.Icc lo hi → ℝ}
    (hIC : IsIncentiveCompatible (fun (x : Set.Ici (0 : ℝ)) (θ : Set.Icc lo hi) =>
      (θ : ℝ) * x) q t) :
    IsIndividuallyRational (fun (x : Set.Ici (0 : ℝ)) (θ : Set.Icc lo hi) => (θ : ℝ) * x) q t
        ⟨0, Set.mem_Ici.2 le_rfl⟩ ↔
      0 ≤ lo * q ⟨lo, le_rfl, h⟩ - t ⟨lo, le_rfl, h⟩ := by
  have key := proposition_5_9 (R := fun a b => b ≤ a) (θlow := ⟨lo, le_rfl, h⟩)
    (alow := ⟨0, Set.mem_Ici.2 le_rfl⟩) (fun θ hθ => ?_) (fun b _ => b.2) hIC
  · rw [key]; simp only [mul_zero]
  · have hlt : lo < θ := lt_of_le_of_ne θ.2.1 fun e => hθ (Subtype.ext e.symm)
    refine ⟨fun a a' ha => ?_, fun a a' ha => ?_⟩
    · have ha' : (a' : ℝ) < a := lt_of_not_ge ha.2
      simp only
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 ha')]
    · have : a = a' := le_antisymm ha.2 ha.1
      subst this
      simp

/-- **Section 5.9** (Börgers, p. 110): the seller in bilateral trade. The alternatives are the
quantities sold `x ≥ 0`, the types are costs in `[lo, hi]`, and the outside option is no trade. The
lowest type in the order of Section 5.6 is the *highest* cost, and individual rationality is its
constraint. -/
theorem claim_5_9_seller {lo hi : ℝ} (h : lo ≤ hi) {q : Set.Icc lo hi → Set.Ici (0 : ℝ)}
    {t : Set.Icc lo hi → ℝ}
    (hIC : IsIncentiveCompatible (fun (x : Set.Ici (0 : ℝ)) (c : Set.Icc lo hi) =>
      -((c : ℝ) * x)) q t) :
    IsIndividuallyRational (fun (x : Set.Ici (0 : ℝ)) (c : Set.Icc lo hi) => -((c : ℝ) * x)) q t
        ⟨0, Set.mem_Ici.2 le_rfl⟩ ↔
      0 ≤ -(hi * q ⟨hi, h, le_rfl⟩) - t ⟨hi, h, le_rfl⟩ := by
  have key := proposition_5_9 (R := fun a b => b ≤ a) (θlow := ⟨hi, h, le_rfl⟩)
    (alow := ⟨0, Set.mem_Ici.2 le_rfl⟩) (fun c hc => ?_) (fun b _ => b.2) hIC
  · rw [key]; simp only [mul_zero, neg_zero]
  · have hlt : (c : ℝ) < hi := lt_of_le_of_ne c.2.2 fun e => hc (Subtype.ext e)
    refine ⟨fun a a' ha => ?_, fun a a' ha => ?_⟩
    · have ha' : (a' : ℝ) < a := lt_of_not_ge ha.2
      simp only
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 ha')]
    · have : a = a' := le_antisymm ha.2 ha.1
      subst this
      simp

/-- An instance of the hypotheses of Proposition 5.9 with a non-constant rule: a buyer with
valuation in `[1, 2]` who gets one unit at price `3/2` if the valuation is at least `3/2`. The
mechanism is incentive-compatible and individually rational. -/
theorem participation_instance :
    let u : Set.Ici (0 : ℝ) → Set.Icc (1 : ℝ) 2 → ℝ := fun x θ => (θ : ℝ) * x
    let q : Set.Icc (1 : ℝ) 2 → Set.Ici (0 : ℝ) := fun θ =>
      if (3 / 2 : ℝ) ≤ θ then ⟨1, Set.mem_Ici.2 zero_le_one⟩ else ⟨0, Set.mem_Ici.2 le_rfl⟩
    let t : Set.Icc (1 : ℝ) 2 → ℝ := fun θ => if (3 / 2 : ℝ) ≤ θ then 3 / 2 else 0
    IsIncentiveCompatible u q t ∧ IsIndividuallyRational u q t ⟨0, Set.mem_Ici.2 le_rfl⟩ := by
  intro u q t
  have hIC : IsIncentiveCompatible u q t := by
    intro θ θ'
    simp only [u, q, t]
    split_ifs with h h' <;> norm_num at * <;> linarith
  refine ⟨hIC, (claim_5_9_buyer (by norm_num) hIC).2 ?_⟩
  norm_num [q, t]

/-- The outside option must be the worst alternative in Proposition 5.9. With types in `[0, 1]`,
utility `θ x` and outside option one unit, the mechanism that never gives anything and charges
nothing satisfies the constraint of the lowest type but not that of the others. -/
theorem claim_5_9_worst_needed :
    let u : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := fun x θ => (θ : ℝ) * x
    let q : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, le_rfl, zero_le_one⟩
    let one : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let low : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    IsIncentiveCompatible u q (fun _ => 0) ∧ u one low ≤ u (q low) low - 0 ∧
      ¬ IsIndividuallyRational u q (fun _ => 0) one := by
  intro u q one low
  refine ⟨fun _ _ => le_rfl, by simp [u, low], fun h => ?_⟩
  have := h one
  norm_num [u, q, one] at this

end Borgers.IncentiveCompatibility

set_option linter.style.longLine false
#print axioms Borgers.IncentiveCompatibility.IsIncentiveCompatible
#print axioms Borgers.IncentiveCompatibility.Implementable
#print axioms Borgers.IncentiveCompatibility.WeaklyMonotone
#print axioms Borgers.IncentiveCompatibility.CyclicallyMonotone
#print axioms Borgers.IncentiveCompatibility.weaklyMonotone_iff_sum
#print axioms Borgers.IncentiveCompatibility.claim_5_2_revelation_principle
#print axioms Borgers.IncentiveCompatibility.claim_5_2_revelation_principle_iff
#print axioms Borgers.IncentiveCompatibility.claim_5_2_deterministic_payments
#print axioms Borgers.IncentiveCompatibility.claim_5_2_random_outcomes
#print axioms Borgers.IncentiveCompatibility.equation_5_1
#print axioms Borgers.IncentiveCompatibility.equation_5_2
#print axioms Borgers.IncentiveCompatibility.proposition_5_1
#print axioms Borgers.IncentiveCompatibility.IsIncentiveCompatible.transfer_eq
#print axioms Borgers.IncentiveCompatibility.implementable_iff_prices
#print axioms Borgers.IncentiveCompatibility.IsIncentiveCompatible.add_const
#print axioms Borgers.IncentiveCompatibility.claim_5_3_normalisation
#print axioms Borgers.IncentiveCompatibility.claim_5_3_pairwise_transfers
#print axioms Borgers.IncentiveCompatibility.isIncentiveCompatible_add_type
#print axioms Borgers.IncentiveCompatibility.isIncentiveCompatible_add_alternative
#print axioms Borgers.IncentiveCompatibility.implementable_add_iff
#print axioms Borgers.IncentiveCompatibility.Implementable.comp
#print axioms Borgers.IncentiveCompatibility.Implementable.sum
#print axioms Borgers.IncentiveCompatibility.implementable_const
#print axioms Borgers.IncentiveCompatibility.figureUtility
#print axioms Borgers.IncentiveCompatibility.middleRule
#print axioms Borgers.IncentiveCompatibility.claim_5_3_middle_alternative
#print axioms Borgers.IncentiveCompatibility.figure_weaklyMonotone_iff
#print axioms Borgers.IncentiveCompatibility.claim_5_3_example_weaklyMonotone
#print axioms Borgers.IncentiveCompatibility.claim_5_3_transfer_equations
#print axioms Borgers.IncentiveCompatibility.claim_5_3_example_constraints
#print axioms Borgers.IncentiveCompatibility.claim_5_3_example_not_implementable
#print axioms Borgers.IncentiveCompatibility.pathSum
#print axioms Borgers.IncentiveCompatibility.cyclicallyMonotone_iff_pathSum
#print axioms Borgers.IncentiveCompatibility.pathSum_congr
#print axioms Borgers.IncentiveCompatibility.pathSum_append
#print axioms Borgers.IncentiveCompatibility.claim_5_4_length_three
#print axioms Borgers.IncentiveCompatibility.CyclicallyMonotone.weaklyMonotone
#print axioms Borgers.IncentiveCompatibility.pathSum_le_indirect
#print axioms Borgers.IncentiveCompatibility.proposition_5_2_necessity
#print axioms Borgers.IncentiveCompatibility.pathValues
#print axioms Borgers.IncentiveCompatibility.rochetValue
#print axioms Borgers.IncentiveCompatibility.direct_mem_pathValues
#print axioms Borgers.IncentiveCompatibility.append_mem_pathValues
#print axioms Borgers.IncentiveCompatibility.equation_5_15
#print axioms Borgers.IncentiveCompatibility.claim_5_4_value_finite
#print axioms Borgers.IncentiveCompatibility.claim_5_4_value_zero
#print axioms Borgers.IncentiveCompatibility.equation_5_17
#print axioms Borgers.IncentiveCompatibility.rochetTransfer
#print axioms Borgers.IncentiveCompatibility.equation_5_16
#print axioms Borgers.IncentiveCompatibility.proposition_5_2_sufficiency
#print axioms Borgers.IncentiveCompatibility.proposition_5_2
#print axioms Borgers.IncentiveCompatibility.rochetValue_le
#print axioms Borgers.IncentiveCompatibility.le_neg_rochetValue
#print axioms Borgers.IncentiveCompatibility.equation_5_8
#print axioms Borgers.IncentiveCompatibility.claim_5_4_example_not_cyclicallyMonotone
#print axioms Borgers.IncentiveCompatibility.pathSum_split
#print axioms Borgers.IncentiveCompatibility.cyclicallyMonotone_iff_injective
#print axioms Borgers.IncentiveCompatibility.cyclicallyMonotone_iff_perm
#print axioms Borgers.IncentiveCompatibility.implementable_iff_finite_subsets
#print axioms Borgers.IncentiveCompatibility.Lottery
#print axioms Borgers.IncentiveCompatibility.linearUtility
#print axioms Borgers.IncentiveCompatibility.lotteryUtility
#print axioms Borgers.IncentiveCompatibility.IsSubgradientOn
#print axioms Borgers.IncentiveCompatibility.equation_5_18
#print axioms Borgers.IncentiveCompatibility.equation_5_19
#print axioms Borgers.IncentiveCompatibility.proposition_5_3_transfer
#print axioms Borgers.IncentiveCompatibility.reportEnvelope
#print axioms Borgers.IncentiveCompatibility.envelopeDomain
#print axioms Borgers.IncentiveCompatibility.affine_combination
#print axioms Borgers.IncentiveCompatibility.reportEnvelope_convexOn
#print axioms Borgers.IncentiveCompatibility.reportEnvelope_eq
#print axioms Borgers.IncentiveCompatibility.reportEnvelope_subgradient
#print axioms Borgers.IncentiveCompatibility.IsSubgradientOn.mono
#print axioms Borgers.IncentiveCompatibility.claim_5_5_utility_convex
#print axioms Borgers.IncentiveCompatibility.proposition_5_3_convexHull
#print axioms Borgers.IncentiveCompatibility.proposition_5_3_univ
#print axioms Borgers.IncentiveCompatibility.proposition_5_3
#print axioms Borgers.IncentiveCompatibility.proposition_5_3_lotteries_univ
#print axioms Borgers.IncentiveCompatibility.claim_5_5_rockafellar
#print axioms Borgers.IncentiveCompatibility.halfOpenTypes
#print axioms Borgers.IncentiveCompatibility.unboundedRule
#print axioms Borgers.IncentiveCompatibility.proposition_5_3_univ_needs_bounded
#print axioms Borgers.IncentiveCompatibility.betterOutcomeRule
#print axioms Borgers.IncentiveCompatibility.proposition_5_3_instance
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.mk
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.complete
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.transitive
#print axioms Borgers.IncentiveCompatibility.StrictPart
#print axioms Borgers.IncentiveCompatibility.IndiffPart
#print axioms Borgers.IncentiveCompatibility.HigherType
#print axioms Borgers.IncentiveCompatibility.MonotoneWrt
#print axioms Borgers.IncentiveCompatibility.OneDimensional
#print axioms Borgers.IncentiveCompatibility.BoundedTypeSpace
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.strict_of_not
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.refl
#print axioms Borgers.IncentiveCompatibility.isCompleteTransitive_of_function
#print axioms Borgers.IncentiveCompatibility.isCompleteTransitive_ge
#print axioms Borgers.IncentiveCompatibility.proposition_5_4
#print axioms Borgers.IncentiveCompatibility.HigherType.diff_le
#print axioms Borgers.IncentiveCompatibility.proposition_5_5
#print axioms Borgers.IncentiveCompatibility.HigherType.trans
#print axioms Borgers.IncentiveCompatibility.claim_5_6_or_both
#print axioms Borgers.IncentiveCompatibility.claim_5_6_marginal_utility_order
#print axioms Borgers.IncentiveCompatibility.claim_5_6_embedding
#print axioms Borgers.IncentiveCompatibility.claim_5_6_all_marginal_utilities
#print axioms Borgers.IncentiveCompatibility.oneDimensional_of_no_strict_pair
#print axioms Borgers.IncentiveCompatibility.incomparableUtility
#print axioms Borgers.IncentiveCompatibility.claim_5_6_order_incomplete
#print axioms Borgers.IncentiveCompatibility.claim_5_6_converse_fails
#print axioms Borgers.IncentiveCompatibility.IsLadder
#print axioms Borgers.IncentiveCompatibility.IsLadder.mk
#print axioms Borgers.IncentiveCompatibility.IsLadder.strict
#print axioms Borgers.IncentiveCompatibility.IsLadder.attained
#print axioms Borgers.IncentiveCompatibility.IsLadder.index_le
#print axioms Borgers.IncentiveCompatibility.IsLadder.indiff
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.exists_lowest
#print axioms Borgers.IncentiveCompatibility.IsCompleteTransitive.exists_list
#print axioms Borgers.IncentiveCompatibility.exists_ladder
#print axioms Borgers.IncentiveCompatibility.ladderStep
#print axioms Borgers.IncentiveCompatibility.ladderTransfer
#print axioms Borgers.IncentiveCompatibility.equation_5_25
#print axioms Borgers.IncentiveCompatibility.ladderStep_wellDefined
#print axioms Borgers.IncentiveCompatibility.equation_5_27_a
#print axioms Borgers.IncentiveCompatibility.equation_5_27_b
#print axioms Borgers.IncentiveCompatibility.equation_5_29
#print axioms Borgers.IncentiveCompatibility.proposition_5_6_transfer
#print axioms Borgers.IncentiveCompatibility.claim_5_6_single_rung
#print axioms Borgers.IncentiveCompatibility.proposition_5_6_scheme
#print axioms Borgers.IncentiveCompatibility.proposition_5_6_general
#print axioms Borgers.IncentiveCompatibility.proposition_5_6
#print axioms Borgers.IncentiveCompatibility.claim_5_6_equivalences
#print axioms Borgers.IncentiveCompatibility.boundedTypeSpace_of_abs_le
#print axioms Borgers.IncentiveCompatibility.scaledUtility
#print axioms Borgers.IncentiveCompatibility.scaledUtility_higherType
#print axioms Borgers.IncentiveCompatibility.claim_5_6_linear_oneDimensional
#print axioms Borgers.IncentiveCompatibility.claim_5_6_linear_monotone
#print axioms Borgers.IncentiveCompatibility.claim_5_6_linear_implementable
#print axioms Borgers.IncentiveCompatibility.claim_5_6_probability_model
#print axioms Borgers.IncentiveCompatibility.claim_5_6_seller_model
#print axioms Borgers.IncentiveCompatibility.problem_5_e
#print axioms Borgers.IncentiveCompatibility.problem_5_e_implementable
#print axioms Borgers.IncentiveCompatibility.claim_5_6_single_crossing
#print axioms Borgers.IncentiveCompatibility.claim_5_6_single_crossing_necessity
#print axioms Borgers.IncentiveCompatibility.claim_5_6_single_crossing_instance
#print axioms Borgers.IncentiveCompatibility.tieQuality
#print axioms Borgers.IncentiveCompatibility.tieRule
#print axioms Borgers.IncentiveCompatibility.proposition_5_6_instance
#print axioms Borgers.IncentiveCompatibility.claim_5_6_unbounded_example
#print axioms Borgers.IncentiveCompatibility.figure_transfers
#print axioms Borgers.IncentiveCompatibility.problem_5_a
#print axioms Borgers.IncentiveCompatibility.problem_5_a_weakly_not_cyclically
#print axioms Borgers.IncentiveCompatibility.problem_5_b
#print axioms Borgers.IncentiveCompatibility.problem_5_b_transfers
#print axioms Borgers.IncentiveCompatibility.exists_short_path
#print axioms Borgers.IncentiveCompatibility.problem_5_c_finite_types
#print axioms Borgers.IncentiveCompatibility.pathSum_succ_eq
#print axioms Borgers.IncentiveCompatibility.problem_5_c_finite_alternatives
#print axioms Borgers.IncentiveCompatibility.upperHalfRule
#print axioms Borgers.IncentiveCompatibility.upperHalfUtility
#print axioms Borgers.IncentiveCompatibility.problem_5_c_finite_alternatives_instance
#print axioms Borgers.IncentiveCompatibility.unitUtility
#print axioms Borgers.IncentiveCompatibility.positiveRule
#print axioms Borgers.IncentiveCompatibility.positiveRule_ic
#print axioms Borgers.IncentiveCompatibility.positiveRule_pathSum
#print axioms Borgers.IncentiveCompatibility.problem_5_c_printed_false
#print axioms Borgers.IncentiveCompatibility.problem_5_c_counterexample_value
#print axioms Borgers.IncentiveCompatibility.problem_5_c_payment_infimum
#print axioms Borgers.IncentiveCompatibility.twoGoodUtility
#print axioms Borgers.IncentiveCompatibility.HigherType.diff_eq_zero
#print axioms Borgers.IncentiveCompatibility.problem_5_d_iff
#print axioms Borgers.IncentiveCompatibility.problem_5_d
#print axioms Borgers.IncentiveCompatibility.Represents
#print axioms Borgers.IncentiveCompatibility.IsRichFor
#print axioms Borgers.IncentiveCompatibility.IsRich
#print axioms Borgers.IncentiveCompatibility.IsRichDomain
#print axioms Borgers.IncentiveCompatibility.IsRichDomain.isRich
#print axioms Borgers.IncentiveCompatibility.claim_5_7_fewer_comparisons
#print axioms Borgers.IncentiveCompatibility.claim_5_7_fewer_comparisons_strict
#print axioms Borgers.IncentiveCompatibility.rich_blocking_utility
#print axioms Borgers.IncentiveCompatibility.proposition_5_7_dense
#print axioms Borgers.IncentiveCompatibility.proposition_5_7
#print axioms Borgers.IncentiveCompatibility.claim_5_7_equivalence
#print axioms Borgers.IncentiveCompatibility.proposition_5_7_unrestricted
#print axioms Borgers.IncentiveCompatibility.proposition_5_7_strict
#print axioms Borgers.IncentiveCompatibility.proposition_5_7_normalized
#print axioms Borgers.IncentiveCompatibility.richCounterUtility
#print axioms Borgers.IncentiveCompatibility.richCounterRule
#print axioms Borgers.IncentiveCompatibility.richCounter_isRich
#print axioms Borgers.IncentiveCompatibility.richCounter_weaklyMonotone
#print axioms Borgers.IncentiveCompatibility.richCounter_not_implementable
#print axioms Borgers.IncentiveCompatibility.proposition_5_7_printed_false
#print axioms Borgers.IncentiveCompatibility.RichInstanceType
#print axioms Borgers.IncentiveCompatibility.richInstance_isRichDomain
#print axioms Borgers.IncentiveCompatibility.richInstanceRule
#print axioms Borgers.IncentiveCompatibility.richInstance_implementable
#print axioms Borgers.IncentiveCompatibility.RichLottery
#print axioms Borgers.IncentiveCompatibility.richExpectedUtility
#print axioms Borgers.IncentiveCompatibility.richClip
#print axioms Borgers.IncentiveCompatibility.richTwist₁
#print axioms Borgers.IncentiveCompatibility.richTwist₂
#print axioms Borgers.IncentiveCompatibility.richClip_spec
#print axioms Borgers.IncentiveCompatibility.richClip_of_mem
#print axioms Borgers.IncentiveCompatibility.richTwist₁_mem
#print axioms Borgers.IncentiveCompatibility.richTwist₂_mem
#print axioms Borgers.IncentiveCompatibility.richTwist_monotone
#print axioms Borgers.IncentiveCompatibility.richClip_mul_le
#print axioms Borgers.IncentiveCompatibility.richField₁
#print axioms Borgers.IncentiveCompatibility.richField₂
#print axioms Borgers.IncentiveCompatibility.richField₁_mem
#print axioms Borgers.IncentiveCompatibility.richField₂_mem
#print axioms Borgers.IncentiveCompatibility.richLotteryRule
#print axioms Borgers.IncentiveCompatibility.richExpectedUtility_rule
#print axioms Borgers.IncentiveCompatibility.richLotteryRule_weaklyMonotone
#print axioms Borgers.IncentiveCompatibility.richLotteryRule_not_implementable
#print axioms Borgers.IncentiveCompatibility.claim_5_7_lotteries
#print axioms Borgers.IncentiveCompatibility.claim_5_7_lotteries_not_richDomain
#print axioms Borgers.IncentiveCompatibility.revenue_integrable_of_monotone
#print axioms Borgers.IncentiveCompatibility.revenue_integral_of_subgradient
#print axioms Borgers.IncentiveCompatibility.revenue_rightDeriv_subgradient
#print axioms Borgers.IncentiveCompatibility.revenue_envelope_continuousOn
#print axioms Borgers.IncentiveCompatibility.revenueSegment
#print axioms Borgers.IncentiveCompatibility.revenueSegment_coe
#print axioms Borgers.IncentiveCompatibility.revenue_convexOn_segment
#print axioms Borgers.IncentiveCompatibility.revenue_segment_integral
#print axioms Borgers.IncentiveCompatibility.claim_5_8_envelope
#print axioms Borgers.IncentiveCompatibility.revenue_translate
#print axioms Borgers.IncentiveCompatibility.proposition_5_8_segment
#print axioms Borgers.IncentiveCompatibility.proposition_5_8
#print axioms Borgers.IncentiveCompatibility.proposition_5_8_prolong
#print axioms Borgers.IncentiveCompatibility.proposition_5_8_isOpen
#print axioms Borgers.IncentiveCompatibility.claim_5_8_parallel_translations
#print axioms Borgers.IncentiveCompatibility.claim_5_8_lotteries_convex
#print axioms Borgers.IncentiveCompatibility.claim_5_8_lotteries
#print axioms Borgers.IncentiveCompatibility.revenueJumpUtility
#print axioms Borgers.IncentiveCompatibility.revenueJumpUtility_convexOn
#print axioms Borgers.IncentiveCompatibility.revenueJump_incentiveCompatible
#print axioms Borgers.IncentiveCompatibility.proposition_5_8_printed_false
#print axioms Borgers.IncentiveCompatibility.claim_5_8_finite_types
#print axioms Borgers.IncentiveCompatibility.claim_5_8_convex_types_not_enough
#print axioms Borgers.IncentiveCompatibility.revenue_instance
#print axioms Borgers.IncentiveCompatibility.IsIndividuallyRational
#print axioms Borgers.IncentiveCompatibility.proposition_5_9
#print axioms Borgers.IncentiveCompatibility.participation_lowest_of_oneDimensional
#print axioms Borgers.IncentiveCompatibility.claim_5_9_buyer
#print axioms Borgers.IncentiveCompatibility.claim_5_9_seller
#print axioms Borgers.IncentiveCompatibility.participation_instance
#print axioms Borgers.IncentiveCompatibility.claim_5_9_worst_needed
