/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import StrzaleckiRandomUtility.StochasticChoice

/-!
# Social surplus

Strzalecki, *Stochastic Choice Theory*, Section 1.8 (p. 18): the social surplus
`V(A) = E max_{x ∈ A} U(x)` of a random utility, its form for additive random utility, and the
measure `V(A) = ∑_{x ∈ A} v(x) ρ(x, A)` for an agent whose shocks are mistakes.

Integrability of the utilities, which the book does not mention, is an explicit hypothesis.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory

variable {X : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- The **social surplus** `V(A) = E max_{x ∈ A} U(x)` of the menu `A` (Strzalecki, p. 18). -/
noncomputable def socialSurplus (P : Measure Ω) (U : Ω → X → ℝ) (A : Menu X) : ℝ :=
  ∫ ω, A.1.sup' A.2 (U ω) ∂P

/-- The value `V(A) = ∑_{x ∈ A} v(x) ρ(x, A)` of a menu for an agent with utility `v` whose choices
`ρ` contain mistakes (Strzalecki, p. 18). -/
def mistakeValue (v : X → ℝ) (ρ : SCF X) (A : Menu X) : ℝ := ∑ x ∈ A.1, v x * ρ.P A.1 x

/-- The maximum of finitely many integrable utilities is integrable, so that the social surplus is a
well-defined number. -/
theorem claim_1_8_integrable {P : Measure Ω} {U : Ω → X → ℝ} (A : Menu X)
    (hU : ∀ x ∈ A.1, Integrable (fun ω => U ω x) P) :
    Integrable (fun ω => A.1.sup' A.2 (U ω)) P := by
  classical
  obtain ⟨A, hA⟩ := A
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hU a (by simp)
  | cons a s ha hs ih =>
    have h0 := (Finset.forall_mem_cons ha _).1 hU
    have h2 := h0.1.sup (ih h0.2)
    refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (Finset.sup'_cons (hb := ha) hs (U ω)).symm

/-- **The social surplus for additive random utility**, `V(A) = E max_{x ∈ A} (v(x) + ε(x))`
(Strzalecki, p. 18). -/
theorem claim_1_8_aru (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ) (A : Menu X) :
    socialSurplus P (fun ω x => v x + ε ω x) A =
      ∫ ω, A.1.sup' A.2 (fun x => v x + ε ω x) ∂P := rfl

/-- **The social surplus is the expected utility of the chosen alternative** (Strzalecki, p. 18):
`V(A) = ∑_{x ∈ A} E[U(x); x is chosen from A]`, if `U` represents a stochastic choice function. -/
theorem claim_1_8_best_item {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ)
    (A : Menu X) (hU : ∀ x ∈ A.1, Integrable (fun ω => U ω x) P) :
    socialSurplus P U A = ∑ x ∈ A.1, ∫ ω in argmaxEvent U A.1 x, U ω x ∂P := by
  classical
  have h1 : ∀ x, MeasurableSet (argmaxEvent U A.1 x) := measurableSet_argmaxEvent h.measurable A.1
  simp only [← integral_indicator (h1 _)]
  rw [← integral_finsetSum _ fun x hx => (hU x hx).indicator (h1 x)]
  refine integral_congr_ae ?_
  filter_upwards [h.isProper A.1 A.2] with ω hω
  obtain ⟨z, ⟨hz, hmax⟩, huniq⟩ := hω
  have h2 : ∀ x ∈ A.1, x ≠ z → (argmaxEvent U A.1 x).indicator (fun ω => U ω x) ω = 0 :=
    fun x hx hne => Set.indicator_of_notMem
      (fun hm : ω ∈ argmaxEvent U A.1 x => hne (huniq x ⟨hx, hm⟩)) _
  rw [Finset.sum_eq_single_of_mem z hz h2,
    Set.indicator_of_mem (show ω ∈ argmaxEvent U A.1 z from hmax)]
  exact le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (U ω) hz)

/-- A larger menu has a larger social surplus. -/
theorem claim_1_8_mono {P : Measure Ω} {U : Ω → X → ℝ} {A B : Menu X} (hAB : A.1 ⊆ B.1)
    (hU : ∀ x ∈ B.1, Integrable (fun ω => U ω x) P) : socialSurplus P U A ≤ socialSurplus P U B :=
  integral_mono (claim_1_8_integrable A fun x hx => hU x (hAB hx)) (claim_1_8_integrable B hU)
    fun ω => Finset.sup'_mono (U ω) hAB A.2

/-- **The value with mistakes is the expected undistorted utility of the chosen alternative**
(Strzalecki, p. 18): `∑_{x ∈ A} v(x) ρ(x, A) = ∑_{x ∈ A} E[v(x); x is chosen from A]`. -/
theorem claim_1_8_mistakes {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : ARURep P v ε ρ) (A : Menu X) : mistakeValue v ρ A =
      ∑ x ∈ A.1, ∫ _ in argmaxEvent (fun ω x => v x + ε ω x) A.1 x, v x ∂P := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm, h.ru.prob_eq A.1 x hx]

/-- **The two measures of welfare differ by the expected shock of the chosen alternative**: the
social surplus counts the shocks, the value with mistakes does not (Strzalecki, p. 18). -/
theorem claim_1_8_difference {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : ARURep P v ε ρ) (A : Menu X) (hε : ∀ x ∈ A.1, Integrable (fun ω => ε ω x) P) :
    socialSurplus P (fun ω x => v x + ε ω x) A = mistakeValue v ρ A +
      ∑ x ∈ A.1, ∫ ω in argmaxEvent (fun ω x => v x + ε ω x) A.1 x, ε ω x ∂P := by
  have := h.ru.isProb
  rw [claim_1_8_best_item h.ru A fun x hx => (integrable_const (v x)).add (hε x hx),
    claim_1_8_mistakes h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx =>
    integral_add (integrable_const (v x)) (hε x hx).integrableOn

end Strzalecki.RandomUtility
