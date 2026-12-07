/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProductionProperties
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Extended profit domains and continuity

Kreps, pp. 217–218 and Problem 9.10(b–c), pp. 231–232.
Finite-domain convexity, interior continuity and conjugate recession directions.
-/

namespace Kreps.CompetitiveFirms
open ConsumerChoice ClassicalDemand Filter Topology
variable {k : ℕ}

/-- The finite domain of a function taking values in the reals together with infinity. -/
def FiniteValueDomain (f : (Fin k → ℝ) → EReal) : Set (Fin k → ℝ) := {p | f p < ⊤}

/-- Extended convexity implies convexity of the finite domain. -/
theorem finiteValueDomain_convex (f : (Fin k → ℝ) → EReal)
    (hbot : ∀ p, f p ≠ ⊥)
    (hc : ∀ p q (a : ℝ), 0 ≤ a → a ≤ 1 →
      f (a • p + (1 - a) • q) ≤ (a : EReal) * f p + ((1 - a : ℝ) : EReal) * f q) :
    Convex ℝ (FiniteValueDomain f) := by
  intro p hp q hq a b ha hb hab
  have h := hc p q a ha (by linarith)
  have he : b = 1 - a := by linarith
  subst b
  rw [← EReal.coe_toReal hp.ne (hbot p), ← EReal.coe_toReal hq.ne (hbot q)] at h
  apply h.trans_lt
  simp only [← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_lt_top _

/-- Problem 9.10(b): the finite domain of a convex degree-one function is a convex cone. -/
theorem problem_9_10b (f : (Fin k → ℝ) → EReal) (hbot : ∀ p, f p ≠ ⊥)
    (hc : ∀ p q (a : ℝ), 0 ≤ a → a ≤ 1 →
      f (a • p + (1 - a) • q) ≤ (a : EReal) * f p + ((1 - a : ℝ) : EReal) * f q)
    (hh : ∀ p (a : ℝ), 0 ≤ a → f (a • p) = (a : EReal) * f p) :
    Convex ℝ (FiniteValueDomain f) ∧ (0 : Fin k → ℝ) ∈ FiniteValueDomain f ∧
      ∀ p ∈ FiniteValueDomain f, ∀ a : ℝ, 0 ≤ a → a • p ∈ FiniteValueDomain f := by
  refine ⟨finiteValueDomain_convex f hbot hc, ?_, ?_⟩
  · have h := hh 0 0 le_rfl
    simp only [zero_smul, EReal.coe_zero, zero_mul] at h
    change f 0 < ⊤
    rw [h]; exact EReal.coe_lt_top 0
  · intro p hp a ha
    change f (a • p) < ⊤
    rw [hh p a ha, ← EReal.coe_toReal hp.ne (hbot p), ← EReal.coe_mul]
    exact EReal.coe_lt_top _

/-- Extended profit is lower semicontinuous as a supremum of continuous linear functions. -/
theorem profitFn_lowerSemicontinuous (Z : Set (Fin k → ℝ)) :
    LowerSemicontinuous (profitFn Z) := by
  apply lowerSemicontinuous_iSup
  intro z
  apply lowerSemicontinuous_iSup
  intro _
  exact (continuous_coe_real_ereal.comp
    (by fun_prop : Continuous fun p => p ⬝ᵥ z)).lowerSemicontinuous

/-- A nonempty technology has no negative-infinite profit value. -/
theorem profitFn_not_bot {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) (p : Fin k → ℝ) :
    profitFn Z p ≠ ⊥ := by
  obtain ⟨z, hz⟩ := hne
  intro h
  have hb := le_profitFn (p := p) hz
  rw [h] at hb
  exact (EReal.bot_lt_coe _).not_ge hb

/-- Real profit is convex on the domain where the extended supremum is finite. -/
theorem profit_convexOn_finiteDomain {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ConvexOn ℝ (FiniteValueDomain (profitFn Z)) (profit Z) := by
  have hc := finiteValueDomain_convex (profitFn Z) (profitFn_not_bot hne)
    (fun p q a ha ha1 => proposition_9_3_convex Z p q ha ha1)
  refine ⟨hc, ?_⟩
  intro p hp q hq a b ha hb hab
  have h := proposition_9_3_convex Z p q ha (by linarith)
  have hm := hc hp hq ha hb hab
  have he : b = 1-a := by linarith
  subst b
  rw [profitFn_eq_coe hne (profitFn_lt_top_iff.mp hm),
    profitFn_eq_coe hne (profitFn_lt_top_iff.mp hp),
    profitFn_eq_coe hne (profitFn_lt_top_iff.mp hq)] at h
  simp only [← EReal.coe_mul, ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h

/-- Problem 9.10(c): real profit is continuous on the interior of its finite domain. -/
theorem profit_continuousOn_interior_domain {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ContinuousOn (profit Z) (interior (FiniteValueDomain (profitFn Z))) :=
  (profit_convexOn_finiteDomain hne).continuousOn_interior

/-- Outside the closure of the finite domain, extended profit is constantly infinity. -/
theorem profitFn_continuousOn_interior_complement (Z : Set (Fin k → ℝ)) :
    ContinuousOn (profitFn Z) (interior ((FiniteValueDomain (profitFn Z))ᶜ)) := by
  apply (continuousOn_const : ContinuousOn (fun _ : Fin k → ℝ => (⊤ : EReal)) _).congr
  intro p hp
  have hn : ¬profitFn Z p < ⊤ := interior_subset hp
  exact top_unique (le_of_not_gt hn)

/-- Lower semicontinuity implies continuity at every infinite-profit price. -/
theorem profitFn_continuousAt_top (Z : Set (Fin k → ℝ)) {p : Fin k → ℝ}
    (hp : profitFn Z p = ⊤) : ContinuousAt (profitFn Z) p := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact profitFn_lowerSemicontinuous Z p a ha
  · intro b hb
    rw [hp] at hb
    exact False.elim ((not_lt_of_ge le_top) hb)

/-- Extended profit is continuous on the interior of its finite domain. -/
theorem profitFn_continuousOn_interior_domain {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty) :
    ContinuousOn (profitFn Z) (interior (FiniteValueDomain (profitFn Z))) := by
  apply (continuous_coe_real_ereal.comp_continuousOn
    (profit_continuousOn_interior_domain hne)).congr
  intro p hp
  have hp' : p ∈ FiniteValueDomain (profitFn Z) := interior_subset hp
  exact profitFn_eq_coe hne (profitFn_lt_top_iff.mp hp')

/-- Directions with nonpositive value at every finite-domain price (pp. 217–218). -/
def NegativeFiniteDomainCone (f : (Fin k → ℝ) → EReal) : Set (Fin k → ℝ) :=
  {d | ∀ p ∈ FiniteValueDomain f, p ⬝ᵥ d ≤ 0}

/-- The intersection of all extended support inequalities, including infinite values. -/
def RecoveredExtendedTechnology (f : (Fin k → ℝ) → EReal) : Set (Fin k → ℝ) :=
  {z | ∀ p, ((p ⬝ᵥ z : ℝ) : EReal) ≤ f p}

/-- The conjugate direction set is a convex cone containing zero. -/
theorem negativeFiniteDomainCone_geometry (f : (Fin k → ℝ) → EReal) :
    Convex ℝ (NegativeFiniteDomainCone f) ∧ (0 : Fin k → ℝ) ∈ NegativeFiniteDomainCone f ∧
      ∀ d ∈ NegativeFiniteDomainCone f, ∀ a : ℝ, 0 ≤ a → a • d ∈ NegativeFiniteDomainCone f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb _ p hp
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx p hp))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy p hp))
  · intro p _; simp
  · intro d hd a ha p hp
    simp only [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hd p hp)

/-- Adding a conjugate-cone direction preserves every recovered production plan. -/
theorem recoveredExtendedTechnology_add_direction {f : (Fin k → ℝ) → EReal}
    {z d : Fin k → ℝ} (hz : z ∈ RecoveredExtendedTechnology f)
    (hd : d ∈ NegativeFiniteDomainCone f) : z + d ∈ RecoveredExtendedTechnology f := by
  intro p
  by_cases hp : f p < ⊤
  · have hb : ((p ⬝ᵥ (z+d) : ℝ) : EReal) ≤ ((p ⬝ᵥ z : ℝ) : EReal) := by
      apply EReal.coe_le_coe_iff.mpr
      rw [dotProduct_add]
      linarith [hd p hp]
    exact hb.trans (hz p)
  · have he : f p = ⊤ := top_unique (le_of_not_gt hp)
    rw [he]; exact le_top

end Kreps.CompetitiveFirms
