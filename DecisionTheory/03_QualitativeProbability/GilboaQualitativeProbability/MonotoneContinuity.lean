/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.LebesgueMeasures
import GilboaQualitativeProbability.QualitativeBasics

/-!
# A condition on the relation that gives σ-additivity

Gilboa, Section 11.4.1, p. 153: one may add conditions that imply that the measure obtained is
σ-additive (Villegas, 1964). The condition is monotone continuity of the comparison of events: if
`A` is at least as likely as each event of an increasing sequence, it is at least as likely as their
union. For a non-atomic probability that represents the comparison it is necessary and sufficient.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology
open scoped unitInterval

variable {S : Type*} {𝒜 : Set (Set S)} {μ : Set S → ℝ} {r : Set S → Set S → Prop}

/-- Monotone continuity (Villegas): if `A` is at least as likely as every event of an increasing
sequence, then it is at least as likely as their union. -/
def MonotoneContinuity (𝒜 : Set (Set S)) (r : Set S → Set S → Prop) : Prop :=
  ∀ A ∈ 𝒜, ∀ B : ℕ → Set S, (∀ n, B n ∈ 𝒜) → Monotone B → (∀ n, r A (B n)) → r A (⋃ n, B n)

/-- **Monotone continuity is the condition for σ-additivity** (Gilboa, p. 153, after Villegas): on a
σ-algebra, a non-atomic probability that represents the comparison of events is σ-additive if and
only if the comparison is monotonely continuous. -/
theorem claim_11_4_monotone_continuity (hσ : IsSigmaAlgebra 𝒜) (h : IsFiniteProb 𝒜 μ)
    (hn : IsNonAtomic 𝒜 μ) (hr : RepresentsEvents 𝒜 r μ) :
    SigmaAdditive 𝒜 μ ↔ MonotoneContinuity 𝒜 r := by
  rw [claim_11_4_sigma_additivity_iff_continuity hσ h]
  constructor
  · intro hc A hA B hB hm hle
    exact (hr A hA _ (hσ.iUnion_mem B hB)).2
      (le_of_tendsto' (hc B hB hm) fun n => (hr A hA _ (hB n)).1 (hle n))
  · intro hM B hB hm
    have hU := hσ.iUnion_mem B hB
    have hmono : Monotone fun n => μ (B n) := fun m n hmn =>
      h.mono hσ.alg (hB m) (hB n) (hm hmn)
    have hle : ∀ n, μ (B n) ≤ μ (⋃ n, B n) := fun n =>
      h.mono hσ.alg (hB n) hU (Set.subset_iUnion B n)
    have hbdd : BddAbove (Set.range fun n => μ (B n)) := ⟨_, by
      rintro _ ⟨n, rfl⟩
      exact hle n⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have hL : ⨆ n, μ (B n) ≤ μ (⋃ n, B n) := ciSup_le hle
    rcases hL.eq_or_lt with he | hlt
    · rwa [he] at hlim
    · exfalso
      have h0 : 0 ≤ ⨆ n, μ (B n) := (h.nonneg _ (hB 0)).trans (le_ciSup hbdd 0)
      have hpos : 0 < μ (⋃ n, B n) := h0.trans_lt hlt
      obtain ⟨A, hA, -, hAe⟩ := hn _ hU hpos ((⨆ n, μ (B n)) / μ (⋃ n, B n))
        ⟨div_nonneg h0 hpos.le, (div_le_one hpos).2 hL⟩
      rw [div_mul_cancel₀ _ hpos.ne'] at hAe
      have h1 := hM A hA B hB hm fun n => (hr A hA _ (hB n)).2 (hAe ▸ le_ciSup hbdd n)
      have h2 := (hr A hA _ hU).1 h1
      linarith

/-- Lebesgue measure on the unit interval meets all the hypotheses, so the comparison of Borel sets
by their length is monotonely continuous. -/
theorem monotoneContinuity_lebesgue :
    MonotoneContinuity {A : Set I | MeasurableSet A} (rankBy (volume : Measure I).real) :=
  (claim_11_4_monotone_continuity isSigmaAlgebra_measurable (isFiniteProb_measure _)
    claim_11_4_lebesgue_nonAtomic fun _ _ _ _ => Iff.rfl).1 (sigmaAdditive_measure _)

end Gilboa.QualitativeProbability
