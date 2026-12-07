/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CostDuality

/-!
# Observed input choices at a fixed output

Kreps, the unnumbered Afriat analogue on p. 226. Nonnegative inputs and pairwise
observed cost inequalities characterize rationalization. The identified-set bounds
are exact, and finite data admit a closed convex upward-comprehensive rationalizer.
Its explicit comprehensive hull is minimal among convex comprehensive rationalizers.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand
open scoped Pointwise

/-- A nonnegative input-requirement set rationalizes every observed cost-minimizing choice. -/
def RationalizesInputs {I : Type*} {k : ℕ} (V : Set (Fin k → ℝ))
    (r x : I → Fin k → ℝ) : Prop :=
  NonnegativeInputs V ∧ ∀ i, x i ∈ supportArgmin V (r i)

/-- The largest nonnegative input set permitted by all observed cost inequalities. -/
def InputDataUpperSet {I : Type*} {k : ℕ} (r x : I → Fin k → ℝ) : Set (Fin k → ℝ) :=
  {w | 0 ≤ w ∧ ∀ i, r i ⬝ᵥ x i ≤ r i ⬝ᵥ w}

/-- Exact identified-set bounds for every fixed-output input rationalizer. -/
theorem input_data_bounds {I : Type*} {k : ℕ} (V : Set (Fin k → ℝ))
    (r x : I → Fin k → ℝ) :
    RationalizesInputs V r x ↔ Set.range x ⊆ V ∧ V ⊆ InputDataUpperSet r x := by
  constructor
  · rintro ⟨hV, h⟩
    exact ⟨by rintro _ ⟨i, rfl⟩; exact (h i).1,
      fun w hw => ⟨hV hw, fun i => (h i).2 w hw⟩⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨fun w hw => (hhi hw).1,
      fun i => ⟨hlo ⟨i, rfl⟩, fun w hw => (hhi hw).2 i⟩⟩

/-- The fixed-output Afriat analogue: nonnegative observations and pairwise cost inequalities. -/
theorem input_data_rationalization {I : Type*} {k : ℕ} (r x : I → Fin k → ℝ) :
    (∃ V, RationalizesInputs V r x) ↔
      (∀ i, 0 ≤ x i) ∧ ∀ i j, r i ⬝ᵥ x i ≤ r i ⬝ᵥ x j := by
  constructor
  · rintro ⟨V, hV, h⟩
    exact ⟨fun i => hV (h i).1, fun i j => (h i).2 (x j) (h j).1⟩
  · rintro ⟨hpos, h⟩
    refine ⟨Set.range x, ?_, fun i => ⟨⟨i, rfl⟩, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩; exact hpos i
    · rintro _ ⟨j, rfl⟩; exact h i j

/-- Nonnegative prices preserve cost lower bounds through the comprehensive convex hull. -/
theorem input_cost_bound_comprehensiveHull {k : ℕ} {V : Set (Fin k → ℝ)}
    {r : Fin k → ℝ} (hr : 0 ≤ r) {c : ℝ} (h : ∀ x ∈ V, c ≤ r ⬝ᵥ x) :
    ∀ x ∈ ComprehensiveHull V, c ≤ r ⬝ᵥ x := by
  have hc : Convex ℝ {x : Fin k → ℝ | c ≤ r ⬝ᵥ x} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (r ⬝ᵥ x) + b * (r ⬝ᵥ y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rintro x ⟨w, hw, hwx⟩
  have hb : c ≤ r ⬝ᵥ w := convexHull_min h hc hw
  exact hb.trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwx i) (hr i))

/-- Finite consistent data have the explicit closed convex comprehensive input rationalizer. -/
theorem finite_input_data_rationalization {I : Type*} [Finite I] {k : ℕ}
    (r x : I → Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, 0 ≤ x i)
    (hdata : ∀ i j, r i ⬝ᵥ x i ≤ r i ⬝ᵥ x j) :
    RationalizesInputs (ComprehensiveHull (Set.range x)) r x ∧
      IsClosed (ComprehensiveHull (Set.range x)) ∧
      Convex ℝ (ComprehensiveHull (Set.range x)) ∧
      (∀ v ∈ ComprehensiveHull (Set.range x), ∀ w, v ≤ w →
        w ∈ ComprehensiveHull (Set.range x)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Set.Subset.trans subset_closure
    apply nonnegative_closed_comprehensiveHull
    rintro _ ⟨i, rfl⟩; exact hx i
  · intro i
    refine ⟨⟨x i, subset_convexHull ℝ _ ⟨i, rfl⟩, le_rfl⟩, ?_⟩
    apply input_cost_bound_comprehensiveHull (hr i)
    rintro _ ⟨j, rfl⟩; exact hdata i j
  · rw [comprehensiveHull_eq_neg]
    exact (isClosed_freeDisposalHull (Set.finite_range x).neg).neg
  · rw [comprehensiveHull_eq_neg]
    exact (convex_freeDisposalHull _).neg
  · rintro v ⟨u, hu, huv⟩ w hvw
    exact ⟨u, hu, huv.trans hvw⟩

/-- The constructed input hull is contained in every convex comprehensive rationalizer. -/
theorem comprehensive_input_data_minimal {I : Type*} {k : ℕ}
    {V : Set (Fin k → ℝ)} {r x : I → Fin k → ℝ}
    (hV : RationalizesInputs V r x) (hc : Convex ℝ V)
    (hu : ∀ v ∈ V, ∀ w, v ≤ w → w ∈ V) : ComprehensiveHull (Set.range x) ⊆ V := by
  rintro w ⟨v, hv, hvw⟩
  exact hu v (convexHull_min ((input_data_bounds V r x).mp hV).1 hc hv) w hvw

end Kreps.CompetitiveFirms
