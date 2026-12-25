/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.Definitions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Basic
import Mathlib.Tactic.FinCases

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
