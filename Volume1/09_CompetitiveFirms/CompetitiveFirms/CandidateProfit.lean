/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProductionDuality

/-!
# Constructing technology from a candidate profit function

Kreps, Proposition 9.14, p. 212. Convexity and degree-one homogeneity on positive
prices imply that the supporting halfspaces form a closed convex disposal technology
with the proposed finite profit function. Continuity and attainment are derived.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- The technology reconstructed from all positive-price bounds in Proposition 9.14. -/
def RecoveredTechnology (π : (Fin k → ℝ) → ℝ) : Set (Fin k → ℝ) :=
  {z | ∀ p : posPrices k, p.val ⬝ᵥ z ≤ π p.val}

/-- The reconstructed technology is closed. -/
theorem recoveredTechnology_closed (π : (Fin k → ℝ) → ℝ) :
    IsClosed (RecoveredTechnology π) := by
  have heq : RecoveredTechnology π = ⋂ p : posPrices k, {z | p.val ⬝ᵥ z ≤ π p.val} := by
    ext z
    simp [RecoveredTechnology]
  rw [heq]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

/-- The reconstructed technology is convex. -/
theorem recoveredTechnology_convex (π : (Fin k → ℝ) → ℝ) :
    Convex ℝ (RecoveredTechnology π) := by
  intro z hz w hw a b ha hb hab p
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  calc a * (p.val ⬝ᵥ z) + b * (p.val ⬝ᵥ w) ≤ a * π p.val + b * π p.val :=
        add_le_add (mul_le_mul_of_nonneg_left (hz p) ha) (mul_le_mul_of_nonneg_left (hw p) hb)
    _ = π p.val := by rw [← add_mul, hab, one_mul]

/-- The reconstructed technology allows free disposal. -/
theorem recoveredTechnology_disposal (π : (Fin k → ℝ) → ℝ) :
    FreeDisposal (RecoveredTechnology π) := by
  intro z hz w hw p
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (p.property i).le).trans
    (hz p)

/-- A positive-domain affine subgradient of a homogeneous function has zero intercept. -/
theorem homogeneous_subgradient_linear {π : (Fin k → ℝ) → ℝ} (hh : HD1OnPos π)
    {p z : Fin k → ℝ} (hp : StrictlyPositive p)
    (hz : ∀ q, StrictlyPositive q → π p + z ⬝ᵥ (q - p) ≤ π q) :
    p ⬝ᵥ z = π p ∧ z ∈ RecoveredTechnology π := by
  have hp2 : StrictlyPositive ((2 : ℝ) • p) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hp i]
  have hph : StrictlyPositive ((1 / 2 : ℝ) • p) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [hp i]
  have h2 := hz _ hp2
  have hhf := hz _ hph
  rw [hh p hp 2 (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
  rw [hh p hp (1 / 2) (by norm_num), dotProduct_sub, dotProduct_smul, smul_eq_mul] at hhf
  have heq : z ⬝ᵥ p = π p := by linarith
  refine ⟨by rwa [dotProduct_comm], fun q => ?_⟩
  have hq := hz q.val q.property
  rw [dotProduct_sub, heq, add_sub_cancel] at hq
  rwa [dotProduct_comm] at hq

/-- Every convex homogeneous candidate attains its value on the reconstructed technology. -/
theorem recoveredTechnology_attainment {π : (Fin k → ℝ) → ℝ}
    (hc : ConvexOn ℝ (posPrices k) π) (hh : HD1OnPos π)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ z ∈ supply (RecoveredTechnology π) p, p ⬝ᵥ z = π p := by
  have hconc : ConcaveOn ℝ (posPrices k) (-π) := hc.neg
  obtain ⟨g, hg⟩ := integ_exists_supergradient hconc
    (hconc.continuousOn (relations_isOpen_strictlyPositive k)) hp
  have hsupport : ∀ q, StrictlyPositive q → π p + (-g) ⬝ᵥ (q - p) ≤ π q := by
    intro q hq
    have h := hg q hq
    simp only [Pi.neg_apply] at h
    rw [neg_dotProduct]
    linarith
  obtain ⟨heq, hmem⟩ := homogeneous_subgradient_linear hh hp hsupport
  refine ⟨-g, ⟨hmem, fun z hz => ?_⟩, heq⟩
  rw [heq]
  exact hz ⟨p, hp⟩

/-- Proposition 9.14: the candidate generates a closed convex disposal technology, its
finite profit is attained at every positive price, and it has the recession property. -/
theorem proposition_9_14 {π : (Fin k → ℝ) → ℝ}
    (hc : ConvexOn ℝ (posPrices k) π) (hh : HD1OnPos π) :
    IsClosed (RecoveredTechnology π) ∧ Convex ℝ (RecoveredTechnology π) ∧
      FreeDisposal (RecoveredTechnology π) ∧ RecessionProperty (RecoveredTechnology π) ∧
      ∀ p : Fin k → ℝ, StrictlyPositive p →
        (supply (RecoveredTechnology π) p).Nonempty ∧
          profitFn (RecoveredTechnology π) p = (π p : EReal) := by
  refine ⟨recoveredTechnology_closed π, recoveredTechnology_convex π,
    recoveredTechnology_disposal π, ?_, ?_⟩
  · apply recession_of_finitePositiveProfit
    intro p hp
    exact ⟨π p, by rintro _ ⟨z, hz, rfl⟩; exact hz ⟨p, hp⟩⟩
  · intro p hp
    obtain ⟨z, hz, heq⟩ := recoveredTechnology_attainment hc hh hp
    exact ⟨⟨z, hz⟩, by rw [profitFn_eq_of_mem_supply hz, heq]⟩

end Kreps.CompetitiveFirms
