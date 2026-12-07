/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.InputGeometry

/-!
# The negative claims in Proposition 9.23

Kreps, Proposition 9.23c–e and Problem 9.11, pp. 224, 232. Comprehensive or
convex fibers do not suffice for disposal or joint convexity. A closed technology
can have a nonclosed feasible output domain.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice Consumer Filter Topology

/-- Only outputs zero and two are feasible, each with any nonnegative input. -/
def DisconnectedRequirements (y : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {x | (y = 0 ∨ y = 2) ∧ 0 ≤ x}

/-- Comprehensive input fibers alone do not ensure disposal of outputs. -/
theorem proposition_9_23_c_counterexample :
    (∀ y, ∀ x ∈ DisconnectedRequirements y, ∀ x', x ≤ x' →
      x' ∈ DisconnectedRequirements y) ∧ ¬ InputDisposal DisconnectedRequirements := by
  refine ⟨fun _ _ hx _ hxx => ⟨hx.1, hx.2.trans hxx⟩, ?_⟩
  intro h
  have hbad := h 2 0 (by exact ⟨Or.inr rfl, le_rfl⟩) 1 0
    (by norm_num) (by norm_num) le_rfl
  have hone : (1 : Fin 1 → ℝ) = 0 ∨ (1 : Fin 1 → ℝ) = 2 := hbad.1
  rcases hone with h0 | h2
  · have := congrFun h0 0
    norm_num at this
  · have := congrFun h2 0
    norm_num at this

/-- Convex input fibers alone do not ensure joint convexity of production possibilities. -/
theorem proposition_9_23_d_counterexample :
    (∀ y, Convex ℝ (DisconnectedRequirements y)) ∧
      ¬ Convex ℝ (SignedInputGraph DisconnectedRequirements) := by
  refine ⟨?_, ?_⟩
  · intro y x hx x' hx' a b ha hb _
    exact ⟨hx.1, add_nonneg (smul_nonneg ha hx.2) (smul_nonneg hb hx'.2)⟩
  · intro h
    have hc := (inputGraph_convex_iff_signed DisconnectedRequirements).mpr h
    have h0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈
        InputGraph DisconnectedRequirements := ⟨Or.inl rfl, le_rfl⟩
    have h2 : ((2 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈
        InputGraph DisconnectedRequirements := ⟨Or.inr rfl, le_rfl⟩
    have hm := hc h0 h2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • 2 = 1 := by
      ext i
      norm_num
    have hh : (1 : Fin 1 → ℝ) = 0 ∨ (1 : Fin 1 → ℝ) = 2 := by
      have hh := hm.1
      change ((1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • 2 = 0 ∨
        (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) + (1 / 2 : ℝ) • 2 = 2) at hh
      rwa [heq] at hh
    rcases hh with hh | hh <;> have he := congrFun hh 0 <;> norm_num at he

/-- A unit product requires arbitrarily large inputs as positive output tends to zero. -/
def HyperbolicRequirements (y : Fin 1 → ℝ) : Set (Fin 1 → ℝ) :=
  {x | 0 ≤ y ∧ 0 ≤ x ∧ 1 ≤ y 0 * x 0}

/-- The hyperbolic technology is closed. -/
theorem hyperbolicRequirements_closed : IsClosed (InputGraph HyperbolicRequirements) := by
  change IsClosed ({z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ z.1} ∩
    ({z | 0 ≤ z.2} ∩ {z | 1 ≤ z.1 0 * z.2 0}))
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (by fun_prop)))

/-- Its feasible output domain is the strictly positive ray. -/
theorem hyperbolicRequirements_domain :
    FeasibleOutputs HyperbolicRequirements = {y | 0 < y 0} := by
  ext y
  constructor
  · rintro ⟨x, hy, hx, hprod⟩
    have hy0 := hy 0
    have hx0 := hx 0
    by_contra hn
    have : y 0 = 0 := le_antisymm (not_lt.mp hn) hy0
    rw [this, zero_mul] at hprod
    norm_num at hprod
  · intro hy
    change 0 < y 0 at hy
    refine ⟨fun _ => (y 0)⁻¹, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      exact hy.le
    · intro _
      exact inv_nonneg.mpr hy.le
    · simp [mul_inv_cancel₀ hy.ne']

/-- Proposition 9.23e: closed joint possibilities need not have closed feasible outputs. -/
theorem proposition_9_23_e_counterexample :
    IsClosed (SignedInputGraph HyperbolicRequirements) ∧
      ¬ IsClosed (FeasibleOutputs HyperbolicRequirements) := by
  refine ⟨(inputGraph_closed_iff_signed HyperbolicRequirements).mp
    hyperbolicRequirements_closed, ?_⟩
  intro hcl
  rw [hyperbolicRequirements_domain] at hcl
  have ht : Tendsto (fun j : ℕ => fun _ : Fin 1 => (1 : ℝ) / (j + 1)) atTop
      (𝓝 (0 : Fin 1 → ℝ)) := tendsto_pi_nhds.mpr fun _ =>
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero := hcl.mem_of_tendsto ht (Eventually.of_forall fun j => by
    change (0 : ℝ) < 1 / (j + 1)
    positivity)
  exact (lt_irrefl (0 : ℝ)) hzero

end Kreps.CompetitiveFirms
