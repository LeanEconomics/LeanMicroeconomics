/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.UtilityPossibilities
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-!
# Why a welfare selector may have to be discontinuous

Kreps I, p. 178. The origin is efficient in the utility set containing the origin
and the vertical half-line `(1,t)` for `t < 0`. Its closure contains `(1,0)`,
which strictly dominates the origin. Consequently no continuous strictly
increasing welfare functional can attain its maximum at the origin on this set.
-/

namespace Kreps.SocialChoiceEfficiency

open Filter
open scoped Topology

/-- An efficient origin with a strictly dominating point in the closure of the domain. -/
def DiscontinuousSelectionDomain : Set (Fin 2 → ℝ) :=
  {v | v = 0 ∨ (v 0 = 1 ∧ v 1 < 0)}

/-- The example is an infinite domain, so it does not contradict the finite-menu result. -/
theorem discontinuous_selection_infinite : DiscontinuousSelectionDomain.Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (![1, -((n : ℝ) + 1)] : Fin 2 → ℝ))
  · intro n m he
    have he₁ := congrFun he 1
    have hreal : (n : ℝ) = m := by simpa using he₁
    exact_mod_cast hreal
  · intro n
    exact Or.inr ⟨by simp, by
      change -((n : ℝ) + 1) < 0
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- The origin is efficient: every other feasible point has a negative coordinate. -/
theorem discontinuous_selection_efficient :
    ParetoEfficient (fun h => UtilityPref (fun v : Fin 2 → ℝ => v h))
      DiscontinuousSelectionDomain 0 := by
  refine ⟨Or.inl rfl, ?_⟩
  intro v hv hdom
  rcases hv with rfl | hv
  · obtain ⟨h, hh⟩ := hdom.2
    exact hh.2 hh.1
  · exact (not_le.mpr hv.2) (hdom.1 1)

/-- No continuous strictly increasing welfare functional selects this efficient origin. -/
theorem no_continuous_welfare_selector (W : (Fin 2 → ℝ) → ℝ)
    (hc : Continuous W) (hm : StrictMono W) :
    ¬∀ v ∈ DiscontinuousSelectionDomain, W v ≤ W 0 := by
  intro hmax
  have hcurve : Continuous (fun t : ℝ => W (![1, -t] : Fin 2 → ℝ)) :=
    hc.comp (by fun_prop)
  have hc₀ : ContinuousAt (fun t : ℝ => W (![1, -t] : Fin 2 → ℝ)) 0 :=
    hcurve.continuousAt
  have hlim : Tendsto (fun t : ℝ => W (![1, -t] : Fin 2 → ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (W (![1, 0] : Fin 2 → ℝ))) := by
    simpa using hc₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hle : W (![1, 0] : Fin 2 → ℝ) ≤ W 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : (0 : ℝ) < t := ht
    exact hmax ![1, -t] (Or.inr ⟨by simp, by simpa using neg_neg_of_pos htpos⟩)
  have hlt : (0 : Fin 2 → ℝ) < ![1, 0] := by
    apply lt_of_le_not_ge
    · intro h
      fin_cases h <;> norm_num
    · intro h
      have he := h 0
      norm_num at he
  exact (not_le.mpr (hm hlt)) hle

end Kreps.SocialChoiceEfficiency
