/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.PaymentScheme
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Positivity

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
