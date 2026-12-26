/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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
