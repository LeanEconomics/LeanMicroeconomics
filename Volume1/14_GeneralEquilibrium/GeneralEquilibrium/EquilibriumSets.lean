/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Prescribing the zeros of an excess-demand function

Kreps I, Problem 14.10, p. 357. This is the literal distance-times-ratio construction requested
in the problem. It proves the indicated mathematical step toward Mas-Colell's theorem; it does
not assume or claim the economic realization theorem (Proposition 14.13).
-/

namespace Kreps.GeneralEquilibrium

open scoped BigOperators

/-- The nonnegative unit price simplex. -/
def priceSimplex (k : ℕ) : Set (Fin k → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Each unit-coordinate price vector belongs to the closed price simplex. -/
theorem priceSimplex_vertex {k : ℕ} (i : Fin k) :
    Pi.single i (1 : ℝ) ∈ priceSimplex k := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

/-- The relative interior of the price simplex, described by strictly positive coordinates. -/
def openPriceSimplex (k : ℕ) : Set (Fin k → ℝ) := {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

/-- Euclidean distance from a commodity vector to a set, using the canonical `ℓ²`
realization of the finite coordinate space rather than its default sup norm. -/
noncomputable def euclideanDistanceTo {k : ℕ} (p : Fin k → ℝ)
    (Q : Set (Fin k → ℝ)) : ℝ :=
  Metric.infDist ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm p)
    ((PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm '' Q)

/-- Euclidean distance to a fixed set is a continuous function of the commodity vector. -/
theorem euclideanDistanceTo_continuous {k : ℕ} (Q : Set (Fin k → ℝ)) :
    Continuous (fun p => euclideanDistanceTo p Q) :=
  (Metric.continuous_infDist_pt _).comp (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous

/-- Euclidean distance vanishes at points of the set. -/
theorem euclideanDistanceTo_of_mem {k : ℕ} {Q : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hp : p ∈ Q) : euclideanDistanceTo p Q = 0 :=
  Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hp)

/-- For a nonempty closed set, Euclidean distance is zero precisely on that set. -/
theorem euclideanDistanceTo_zero_iff {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : IsClosed Q) (hne : Q.Nonempty) (p : Fin k → ℝ) :
    euclideanDistanceTo p Q = 0 ↔ p ∈ Q := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm
  constructor
  · intro hz
    have hi : e p ∈ e '' Q := ((e.isClosedMap Q hQ).mem_iff_infDist_zero
      (hne.image e)).mpr hz
    obtain ⟨q, hq, heq⟩ := hi
    have hqp : q = p := e.injective heq
    simpa only [hqp] using hq
  · exact euclideanDistanceTo_of_mem

/-- The literal construction in Problem 14.10, using distance to the chosen closed set. -/
noncomputable def prescribedExcessDemand {k : ℕ} (Q : Set (Fin k → ℝ))
    (q p : Fin k → ℝ) : Fin k → ℝ := fun i => euclideanDistanceTo p Q * (q i / p i - 1)

/-- The construction is continuous away from zero prices, including the full simplex interior. -/
theorem prescribedExcessDemand_continuous {k : ℕ} (Q : Set (Fin k → ℝ)) (q : Fin k → ℝ) :
    ContinuousOn (prescribedExcessDemand Q q) (openPriceSimplex k) := by
  apply continuousOn_pi.mpr
  intro i
  exact (euclideanDistanceTo_continuous Q).continuousOn.mul
    ((continuousOn_const.div (continuous_apply i).continuousOn
      (fun p hp => (hp.1 i).ne')).sub continuousOn_const)

/-- The prescribed excess demand satisfies Walras' law exactly. -/
theorem prescribedExcessDemand_walras {k : ℕ} {Q : Set (Fin k → ℝ)} {q p : Fin k → ℝ}
    (hq : q ∈ priceSimplex k) (hp : p ∈ openPriceSimplex k) :
    p ⬝ᵥ prescribedExcessDemand Q q p = 0 := by
  have hterm : ∀ i, p i * prescribedExcessDemand Q q p i =
      euclideanDistanceTo p Q * (q i - p i) := by
    intro i
    unfold prescribedExcessDemand
    field_simp [(hp.1 i).ne']
  simp only [dotProduct, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hq.2, hp.2,
    sub_self, mul_zero]

/-- Problem 14.10: the zero set is exactly the prescribed nonempty closed set. -/
theorem prescribedExcessDemand_zero_iff {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : IsClosed Q) {q p : Fin k → ℝ} (hq : q ∈ Q) (hp : p ∈ openPriceSimplex k) :
    prescribedExcessDemand Q q p = 0 ↔ p ∈ Q := by
  constructor
  · intro hz
    by_contra hn
    have hd : euclideanDistanceTo p Q ≠ 0 :=
      fun hz => hn ((euclideanDistanceTo_zero_iff hQ ⟨q, hq⟩ p).mp hz)
    have hpq : p = q := by
      ext i
      have hi := congrFun hz i
      change euclideanDistanceTo p Q * (q i / p i - 1) = 0 at hi
      have hr := (mul_eq_zero.mp hi).resolve_left hd
      have hratio : q i / p i = 1 := sub_eq_zero.mp hr
      exact ((div_eq_one_iff_eq (hp.1 i).ne').mp hratio).symm
    exact hn (hpq ▸ hq)
  · intro hpQ
    ext i
    simp [prescribedExcessDemand, euclideanDistanceTo_of_mem hpQ]

/-- Positive prices and Walras' law exclude strictly negative excess demand in any good
when all excess demands are nonpositive. -/
theorem nonpositive_excessDemand_eq_zero {k : ℕ} {p v : Fin k → ℝ}
    (hp : ∀ i, 0 < p i) (hw : p ⬝ᵥ v = 0) (hv : ∀ i, v i ≤ 0) : v = 0 := by
  have hterms : ∀ i ∈ Finset.univ, p i * v i ≤ 0 :=
    fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (hv i)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hterms).mp hw
  ext i
  exact (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left (hp i).ne'

/-- Problem 14.10's last question: nonpositive excess demand gives the same price set as
zero excess demand, so no additional equilibria are introduced. -/
theorem prescribedExcessDemand_nonpositive_iff {k : ℕ} {Q : Set (Fin k → ℝ)}
    (hQ : IsClosed Q) {q p : Fin k → ℝ} (hqQ : q ∈ Q) (hq : q ∈ priceSimplex k)
    (hp : p ∈ openPriceSimplex k) :
    (∀ i, prescribedExcessDemand Q q p i ≤ 0) ↔ p ∈ Q := by
  constructor
  · intro hv
    exact (prescribedExcessDemand_zero_iff hQ hqQ hp).mp
      (nonpositive_excessDemand_eq_zero hp.1 (prescribedExcessDemand_walras hq hp) hv)
  · intro hpQ i
    rw [(prescribedExcessDemand_zero_iff hQ hqQ hp).mpr hpQ]
    exact le_rfl

end Kreps.GeneralEquilibrium
