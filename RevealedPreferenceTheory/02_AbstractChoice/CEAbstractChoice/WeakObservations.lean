/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.WeakRationalization
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.UpperLower.Basic

/-!
# Weak rationalization of families of observations

Chambers and Echenique, *Revealed Preference Theory*, §2.3, pp. 25-27, in the form used for demand
data (p. 36): a family of observations `(x k, B k)`, with an arbitrary index set, is a choice
function, and Theorem 2.19 is restated for it. The module also identifies which orders on Euclidean
space satisfy the hypotheses of Theorem 2.19: both `⟨≥, >⟩` and `⟨≥, ≫⟩` are acyclic order pairs
with `x > y ≥ z → x > z`; the countable order-dense set of the utility representation exists for
`⟨≥, ≫⟩` but not for `⟨≥, >⟩` when there are two goods.
-/

namespace CE.AbstractChoice

open CE.Foundations Relation

variable {X K : Type*}

/-- The choice function of a family of observations `x k ∈ B k` (p. 36): the budgets are the sets
`B k`, and `c(S)` consists of the `x k` with `B k = S`. -/
def ChoiceFunction.ofObservations (x : K → X) (B : K → Set X) (h : ∀ k, x k ∈ B k) :
    ChoiceFunction X where
  budgets := Set.range B
  choice S := {a | ∃ k, B k = S ∧ x k = a}
  budget_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, h k⟩
  choice_nonempty := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, k, rfl, rfl⟩
  choice_subset := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, hl, rfl⟩
    exact hl ▸ h l

variable {x : K → X} {B : K → Set X} {h : ∀ k, x k ∈ B k} {R ge gt : X → X → Prop}

/-- `a ≽ᴿ b` for a family of observations: `a = x k` and `b ∈ B k` for some `k`. -/
theorem weak_revealed_ofObservations {a b : X} :
    (ChoiceFunction.ofObservations x B h).Revealed a b ↔ ∃ k, x k = a ∧ b ∈ B k := by
  constructor
  · rintro ⟨_, _, _, hb, k, rfl, hk⟩
    exact ⟨k, hk, hb⟩
  · rintro ⟨k, rfl, hb⟩
    exact ⟨B k, ⟨k, rfl⟩, h k, hb, k, rfl, rfl⟩

/-- `a ≻ᴿ b` for a family of observations: `a = x k`, `b ∈ B k` and some `z ∈ B k` is `> b`. -/
theorem weak_strictlyRevealed_ofObservations {a b : X} :
    (ChoiceFunction.ofObservations x B h).StrictlyRevealedWrt gt a b ↔
      ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, gt z b := by
  constructor
  · rintro ⟨_, _, _, hb, ⟨k, rfl, hk⟩, hz⟩
    exact ⟨k, hk, hb, hz⟩
  · rintro ⟨k, rfl, hb, hz⟩
    exact ⟨B k, ⟨k, rfl⟩, h k, hb, ⟨k, rfl, rfl⟩, hz⟩

/-- Weak rationalization of a family of observations: every `x k` is a best element of `B k`. -/
theorem weak_rationalizes_ofObservations :
    ChoiceFunction.WeaklyRationalizes R (ChoiceFunction.ofObservations x B h) ↔
      ∀ k, ∀ y ∈ B k, R (x k) y := by
  constructor
  · exact fun hw k y hy => (hw (B k) ⟨k, rfl⟩ ⟨k, rfl, rfl⟩).2 y hy
  · rintro hw _ ⟨k, rfl⟩ _ ⟨l, hl, rfl⟩
    exact ⟨hl ▸ h l, fun y hy => hw l y (hl ▸ hy)⟩

/-- The strict part of the relation of a utility function. -/
theorem weak_strictPart_utility (u : X → ℝ) (a b : X) :
    StrictPart (fun x y => u y ≤ u x) a b ↔ u b < u a := lt_iff_le_not_ge.symm

/-- Theorem 2.19 (p. 26) for a family of observations with an arbitrary index set. -/
theorem theorem_2_19_observations (h : ∀ k, x k ∈ B k) (hp : IsOrderPair ge gt)
    (ha : AcyclicPair ge gt) (ht : StrictWeakTrans ge gt) (hB : ∀ k, Comprehensive ge (B k)) :
    (∃ R : X → X → Prop, IsPreference R ∧ MonotonicWrt R ge gt ∧ ∀ k, ∀ y ∈ B k, R (x k) y) ↔
      AcyclicPair (fun a b => ∃ k, x k = a ∧ b ∈ B k)
        (fun a b => ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, gt z b) := by
  have h1 := theorem_2_19 (c := ChoiceFunction.ofObservations x B h) hp ha ht
    (by rintro _ ⟨k, rfl⟩; exact hB k)
  simpa only [weak_rationalizes_ofObservations, ChoiceFunction.GeneralizedAxiom, AcyclicPair,
    weak_strictlyRevealed_ofObservations, funext₂ fun a b =>
      propext (weak_revealed_ofObservations (x := x) (B := B) (h := h) (a := a) (b := b))] using h1

/-- Theorem 2.19 (p. 26) for a family of observations, utility representation. -/
theorem theorem_2_19_observations_utility (h : ∀ k, x k ∈ B k) (hp : IsOrderPair ge gt)
    (ha : AcyclicPair ge gt) (ht : StrictWeakTrans ge gt) (hB : ∀ k, Comprehensive ge (B k))
    {Y : Set X} (hY : Y.Countable) (hd : ∀ x z, gt x z → ∃ y ∈ Y, gt x y ∧ gt y z) :
    (∃ u : X → ℝ, (∀ a b, ge a b → u b ≤ u a) ∧ (∀ a b, gt a b → u b < u a) ∧
        ∀ k, ∀ y ∈ B k, u y ≤ u (x k)) ↔
      AcyclicPair (fun a b => ∃ k, x k = a ∧ b ∈ B k)
        (fun a b => ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, gt z b) := by
  have h1 := theorem_2_19_utility (c := ChoiceFunction.ofObservations x B h) hp ha ht
    (by rintro _ ⟨k, rfl⟩; exact hB k) hY hd
  simpa only [weak_rationalizes_ofObservations, ChoiceFunction.GeneralizedAxiom, AcyclicPair,
    weak_strictlyRevealed_ofObservations, MonotonicWrt, OrderPairExtends, weak_strictPart_utility,
    and_assoc, funext₂ fun a b =>
      propext (weak_revealed_ofObservations (x := x) (B := B) (h := h) (a := a) (b := b))] using h1

/-! ### Orders that satisfy the hypotheses -/

/-- On a preordered type, `≥` with any relation contained in `>` is an acyclic order pair. -/
theorem weak_preorder_pair [Preorder X] (hgt : ∀ a b : X, gt a b → b < a) :
    IsOrderPair (fun a b : X => b ≤ a) gt ∧ AcyclicPair (fun a b : X => b ≤ a) gt := by
  refine ⟨fun a b hab => (hgt a b hab).le, fun a b hab hba => ?_⟩
  have := reflTransGen_eq_of_refl_trans (R := fun a b : X => b ≤ a) (fun _ => le_rfl)
    (fun _ _ _ h1 h2 => h2.trans h1) hab
  exact (hgt b a hba).not_ge this

/-- `⟨≥, >⟩` on a preordered type satisfies the hypotheses of Theorem 2.19. In particular this holds
for every set of consumption bundles. -/
theorem claim_2_3_ge_gt [Preorder X] :
    IsOrderPair (fun a b : X => b ≤ a) (fun a b => b < a) ∧
      AcyclicPair (fun a b : X => b ≤ a) (fun a b => b < a) ∧
      StrictWeakTrans (fun a b : X => b ≤ a) (fun a b => b < a) :=
  ⟨(weak_preorder_pair fun _ _ => id).1, (weak_preorder_pair fun _ _ => id).2,
    fun _ _ _ h1 h2 => h2.trans_lt h1⟩

/-- `⟨≥, ≫⟩` on a set `S` of consumption bundles satisfies the hypotheses of Theorem 2.19. -/
theorem claim_2_3_ge_strong {ι : Type*} [Nonempty ι] (S : Set (ι → ℝ)) :
    IsOrderPair (fun a b : S => b ≤ a) (fun a b => StrongLT b.1 a.1) ∧
      AcyclicPair (fun a b : S => b ≤ a) (fun a b => StrongLT b.1 a.1) ∧
      StrictWeakTrans (fun a b : S => b ≤ a) (fun a b => StrongLT b.1 a.1) := by
  have := weak_preorder_pair (X := S) (gt := fun a b => StrongLT b.1 a.1)
    fun _ _ h1 => lt_of_strongLT h1
  exact ⟨this.1, this.2, fun _ _ _ h1 h2 i => (h2 i).trans_lt (h1 i)⟩

/-- On an upward closed set of consumption bundles with finitely many goods, for instance all of
Euclidean space or its nonnegative orthant, a countable set lies `≫`-between any two bundles
`x ≫ z`: the countability hypothesis of Theorem 2.19 holds for `⟨≥, ≫⟩`. -/
theorem claim_2_3_countable_dense_strong {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : IsUpperSet S) :
    ∃ Y : Set S, Y.Countable ∧ ∀ a b : S, StrongLT b.1 a.1 →
      ∃ y ∈ Y, StrongLT y.1 a.1 ∧ StrongLT b.1 y.1 := by
  refine ⟨Subtype.val ⁻¹' Set.range fun (q : ι → ℚ) i => (q i : ℝ),
    (Set.countable_range _).preimage Subtype.val_injective, fun a b hab => ?_⟩
  choose q hq using fun i => exists_rat_btwn (hab i)
  exact ⟨⟨fun i => (q i : ℝ), hS (fun i => (hq i).1.le) b.2⟩, ⟨q, rfl⟩, fun i => (hq i).2,
    fun i => (hq i).1⟩

/-- Theorem 2.19 (p. 26) for demand data, with any number of observations. Let `S` be an upward
closed set of consumption bundles with finitely many goods, and let each `x k` be chosen from a
comprehensive budget `B k ⊆ S`. Some utility function that is weakly increasing in `≥` and strictly
increasing in `≫` makes every `x k` a best element of `B k` iff the revealed preference pair for
`⟨≥, ≫⟩` is acyclic. No continuity of the utility is claimed. -/
theorem theorem_2_19_euclidean {ι : Type*} [Finite ι] [Nonempty ι] {S : Set (ι → ℝ)}
    (hS : IsUpperSet S) (x : K → S) (B : K → Set S) (h : ∀ k, x k ∈ B k)
    (hB : ∀ k, Comprehensive (fun a b : S => b ≤ a) (B k)) :
    (∃ u : S → ℝ, Monotone u ∧ (∀ a b : S, StrongLT b.1 a.1 → u b < u a) ∧
        ∀ k, ∀ y ∈ B k, u y ≤ u (x k)) ↔
      AcyclicPair (fun a b => ∃ k, x k = a ∧ b ∈ B k)
        (fun a b => ∃ k, x k = a ∧ b ∈ B k ∧ ∃ z ∈ B k, StrongLT b.1 z.1) := by
  obtain ⟨hp, ha, ht⟩ := claim_2_3_ge_strong S
  obtain ⟨Y, hY, hd⟩ := claim_2_3_countable_dense_strong hS
  rw [← theorem_2_19_observations_utility h hp ha ht hB hY hd]
  exact exists_congr fun u => and_congr_left fun _ => ⟨fun hu a b hab => hu hab,
    fun hu a b hab => hu b a hab⟩

/-- For `⟨≥, >⟩` on the plane there is no such countable set: `(t, 1) > y > (t, 0)` forces
`y₁ = t`. The utility statement of Theorem 2.19 applies to `≫` only. -/
theorem claim_2_3_no_countable_dense_gt :
    ¬ ∃ Y : Set (Fin 2 → ℝ), Y.Countable ∧ ∀ a b : Fin 2 → ℝ, b < a →
      ∃ y ∈ Y, y < a ∧ b < y := by
  rintro ⟨Y, hY, hd⟩
  refine Cardinal.not_countable_real ((hY.image fun y => y 0).mono fun t _ => ?_)
  have hlt : (![t, 0] : Fin 2 → ℝ) < ![t, 1] := by
    refine Pi.lt_def.2 ⟨fun i => ?_, 1, by simp⟩
    fin_cases i <;> simp
  obtain ⟨y, hy, h1, h2⟩ := hd _ _ hlt
  exact ⟨y, hy, le_antisymm (by simpa using h1.le 0) (by simpa using h2.le 0)⟩

end CE.AbstractChoice
