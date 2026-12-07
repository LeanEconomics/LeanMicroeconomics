/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Production.ProductionProperties
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/FiniteProductionData.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Observed production choices

Kreps, Propositions 9.10–9.11, pp. 207–210, and Problem 9.6, pp. 230–231.
The rationalization criterion works for any index type, and finite data admit a closed
convex free-disposal rationalizer.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice
open scoped Pointwise

variable {k : ℕ} {I : Type*}

/-- The observed plans maximize profits at their respective observed prices. -/
def RationalizesProduction (Z : Set (Fin k → ℝ)) (p z : I → Fin k → ℝ) : Prop :=
  ∀ i, z i ∈ supply Z (p i)

/-- The inequalities (9.1), preserving ties in observed production choices. -/
def ProductionInequalities (p z : I → Fin k → ℝ) : Prop :=
  ∀ i j, p i ⬝ᵥ z j ≤ p i ⬝ᵥ z i

/-- The upper identified technology in (9.2). -/
def ProductionUpperSet (p z : I → Fin k → ℝ) : Set (Fin k → ℝ) :=
  {w | ∀ i, p i ⬝ᵥ w ≤ p i ⬝ᵥ z i}

/-- Proposition 9.10: exact lower and upper set bounds on every rationalizing technology. -/
theorem proposition_9_10_bounds (Z : Set (Fin k → ℝ)) (p z : I → Fin k → ℝ) :
    RationalizesProduction Z p z ↔ Set.range z ⊆ Z ∧ Z ⊆ ProductionUpperSet p z := by
  constructor
  · intro h
    exact ⟨by rintro _ ⟨i, rfl⟩; exact (h i).1,
      fun w hw i => (h i).2 w hw⟩
  · rintro ⟨hl, hu⟩ i
    exact ⟨hl ⟨i, rfl⟩, fun w hw => hu hw i⟩

/-- Proposition 9.10: the observed profit inequalities characterize rationalizability. -/
theorem proposition_9_10 (p z : I → Fin k → ℝ) :
    (∃ Z, RationalizesProduction Z p z) ↔ ProductionInequalities p z := by
  constructor
  · rintro ⟨Z, hZ⟩ i j
    exact (hZ i).2 (z j) (hZ j).1
  · intro h
    refine ⟨Set.range z, fun i => ⟨⟨i, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, rfl⟩
    exact h i j

/-- Definition 9.15: the free-disposal convex hull. -/
def FreeDisposalHull (Z : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {z | ∃ w ∈ convexHull ℝ Z, z ≤ w}

/-- The original production set is contained in its free-disposal convex hull. -/
theorem subset_freeDisposalHull (Z : Set (Fin k → ℝ)) : Z ⊆ FreeDisposalHull Z :=
  fun z hz => ⟨z, subset_convexHull ℝ Z hz, le_rfl⟩

/-- A free-disposal convex hull satisfies free disposal. -/
theorem freeDisposal_freeDisposalHull (Z : Set (Fin k → ℝ)) :
    FreeDisposal (FreeDisposalHull Z) := by
  rintro z ⟨w, hw, hzw⟩ z' hz'
  exact ⟨w, hw, hz'.trans hzw⟩

/-- A free-disposal convex hull is convex. -/
theorem convex_freeDisposalHull (Z : Set (Fin k → ℝ)) :
    Convex ℝ (FreeDisposalHull Z) := by
  rintro z ⟨w, hw, hzw⟩ z' ⟨w', hw', hz'w'⟩ a b ha hb hab
  refine ⟨a • w + b • w', convex_convexHull ℝ Z hw hw' ha hb hab, ?_⟩
  intro j
  exact add_le_add (mul_le_mul_of_nonneg_left (hzw j) ha)
    (mul_le_mul_of_nonneg_left (hz'w' j) hb)

/-- The hull is the smallest convex free-disposal set containing its argument. -/
theorem freeDisposalHull_min {Z W : Set (Fin k → ℝ)} (hsub : Z ⊆ W)
    (hc : Convex ℝ W) (hfd : FreeDisposal W) : FreeDisposalHull Z ⊆ W := by
  rintro z ⟨w, hw, hzw⟩
  exact hfd w (convexHull_min hsub hc hw) z hzw

/-- The hull is the sum of the ordinary convex hull and the negative orthant. -/
theorem freeDisposalHull_eq_add (Z : Set (Fin k → ℝ)) :
    FreeDisposalHull Z = convexHull ℝ Z + Set.Iic 0 := by
  ext z
  constructor
  · rintro ⟨w, hw, hzw⟩
    exact ⟨w, hw, z - w, sub_nonpos.mpr hzw, by abel⟩
  · rintro ⟨w, hw, d, hd, rfl⟩
    exact ⟨w, hw, add_le_of_nonpos_right hd⟩

/-- A finite data set has a closed free-disposal convex hull. -/
theorem isClosed_freeDisposalHull {Z : Set (Fin k → ℝ)} (hZ : Z.Finite) :
    IsClosed (FreeDisposalHull Z) := by
  rw [freeDisposalHull_eq_add]
  exact isClosed_Iic.add_left_of_isCompact (hZ.isCompact_convexHull ℝ)

/-- Nonnegative prices preserve upper profit bounds when taking the hull. -/
theorem profit_bound_freeDisposalHull {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : 0 ≤ p) {c : ℝ} (hc : ∀ z ∈ Z, p ⬝ᵥ z ≤ c) :
    ∀ z ∈ FreeDisposalHull Z, p ⬝ᵥ z ≤ c := by
  have hconv : Convex ℝ {z : Fin k → ℝ | p ⬝ᵥ z ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
    calc a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y) ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hbound := convexHull_min (show Z ⊆ {z | p ⬝ᵥ z ≤ c} from hc) hconv
  rintro z ⟨w, hw, hzw⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzw i) (hp i)).trans
    (hbound hw)

/-- Proposition 9.11: the explicitly constructed hull rationalizes consistent data. -/
theorem proposition_9_11_rationalizes (p z : I → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hdata : ProductionInequalities p z) :
    RationalizesProduction (FreeDisposalHull (Set.range z)) p z := by
  intro i
  refine ⟨subset_freeDisposalHull _ ⟨i, rfl⟩, ?_⟩
  apply profit_bound_freeDisposalHull (hp i)
  rintro _ ⟨j, rfl⟩
  exact hdata i j

/-- Proposition 9.11: finite consistent data have a closed convex free-disposal rationalizer. -/
theorem proposition_9_11 [Finite I] (p z : I → Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hdata : ProductionInequalities p z) :
    RationalizesProduction (FreeDisposalHull (Set.range z)) p z ∧
      IsClosed (FreeDisposalHull (Set.range z)) ∧
      Convex ℝ (FreeDisposalHull (Set.range z)) ∧
      FreeDisposal (FreeDisposalHull (Set.range z)) :=
  ⟨proposition_9_11_rationalizes p z hp hdata,
    isClosed_freeDisposalHull (Set.finite_range z), convex_freeDisposalHull _,
    freeDisposal_freeDisposalHull _⟩

/-- Proposition 9.11: the constructed hull is contained in every convex disposal rationalizer. -/
theorem proposition_9_11_minimal {Z : Set (Fin k → ℝ)} {p z : I → Fin k → ℝ}
    (hr : RationalizesProduction Z p z) (hc : Convex ℝ Z) (hfd : FreeDisposal Z) :
    FreeDisposalHull (Set.range z) ⊆ Z :=
  freeDisposalHull_min ((proposition_9_10_bounds Z p z).mp hr).1 hc hfd

/-- Problem 9.6: expanding technologies are characterized by comparisons with earlier plans. -/
theorem problem_9_6 {T : Type*} [Preorder T] (p z : T → Fin k → ℝ) :
    (∃ Z : T → Set (Fin k → ℝ), Monotone Z ∧ ∀ t, z t ∈ supply (Z t) (p t)) ↔
      ∀ t s, s ≤ t → p t ⬝ᵥ z s ≤ p t ⬝ᵥ z t := by
  constructor
  · rintro ⟨Z, hmono, hopt⟩ t s hst
    exact (hopt t).2 (z s) (hmono hst (hopt s).1)
  · intro h
    refine ⟨fun t => z '' Set.Iic t, ?_, ?_⟩
    · intro t u htu
      exact Set.image_mono (Set.Iic_subset_Iic.mpr htu)
    · intro t
      refine ⟨⟨t, le_rfl, rfl⟩, ?_⟩
      rintro _ ⟨s, hst, rfl⟩
      exact h t s hst

end Kreps.ProducerConsumerSurplus.Production
