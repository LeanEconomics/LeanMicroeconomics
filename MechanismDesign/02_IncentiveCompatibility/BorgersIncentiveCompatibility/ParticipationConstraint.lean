/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.OrderedTypes
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.NormNum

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
