import ChoiceUnderUncertainty.LotteryEvaluation
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval
import CEFoundations.Relations
import ChoiceUnderUncertainty.AffineUniqueness
import ChoiceUnderUncertainty.AlternativeRepresentation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Combination
import StrzaleckiRandomUtility.Regularity
import StrzaleckiRandomUtility.StochasticChoice
import CEStochasticChoice.RandomContinuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import StrzaleckiRandomUtility.TieBreaking
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import CEStochasticChoice.IndependentUtility
import StrzaleckiRandomUtility.IndependentShocks
import CEStochasticChoice.Luce
import StrzaleckiRandomUtility.AdditiveUtility
import CEStochasticChoice.ExpectedSufficiency
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.VectorMeasure.Operations
import CEFoundations.OrderPairs
import Mathlib.Topology.Compactness.Compact
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries, mixtures, expected utility and dominance

Strzalecki, *Stochastic Choice Theory*, Section 4.1 (pp. 47-50): the definitions that the rest of
the chapter uses.

* A lottery on an arbitrary set `Z` of prizes is a probability distribution with finite support. The
  type is `SimpleLottery` of the formalisation of Kreps, *Microeconomic Foundations I*, that is
  Mathlib's `Convexity.StdSimplex ℝ Z`; `p.weights z` is the book's `p(z)`.
* `mix a p q` is `a p + (1 - a) q`, with `a` in the unit interval, and `mixMenus a A B` is the menu
  `a A + (1 - a) B` of all mixtures of an element of `A` with one of `B`.
* `EU u p` is the expected utility of `p` for the Bernoulli utility `u`.
* For monetary prizes, `Z : Set ℝ`, there are the mean of a lottery, concavity of a utility on `Z`
  (Definition 4.7) and the three dominance relations of p. 50.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*}

/-! ### Lotteries and mixtures -/

/-- The set of **simple lotteries** over the set `Z` of prizes (Strzalecki, p. 47): probability
distributions with finite support. -/
abbrev Lottery (Z : Type*) := Kreps.ChoiceUnderUncertainty.SimpleLottery Z

/-- The lottery `δ_z` that gives the prize `z` for sure (p. 49). -/
noncomputable abbrev pointMass (z : Z) : Lottery Z := Kreps.ChoiceUnderUncertainty.PureLottery z

/-- The **mixture** `a p + (1 - a) q` of two lotteries (p. 47). -/
noncomputable abbrev mix (a : unitInterval) (p q : Lottery Z) : Lottery Z :=
  Kreps.ChoiceUnderUncertainty.Mix a p q

/-- **Definition 4.1** (Strzalecki, p. 47). The **expected utility** `U(p) = ∑ z, u(z) p(z)` of the
lottery `p` for the Bernoulli utility `u`. -/
noncomputable abbrev EU (u : Z → ℝ) (p : Lottery Z) : ℝ :=
  Kreps.ChoiceUnderUncertainty.ExpectedUtility u p

/-- **Definition 4.1** (Strzalecki, p. 47): `U` is an **expected utility function** if `U = EU u`
for some Bernoulli utility `u`. -/
def IsEUFunction (U : Lottery Z → ℝ) : Prop := ∃ u : Z → ℝ, U = EU u

/-- The mixture attaches to each prize the weighted average of the two probabilities (p. 48). -/
theorem mix_weights (a : unitInterval) (p q : Lottery Z) (z : Z) :
    (mix a p q).weights z = a * p.weights z + (1 - a) * q.weights z :=
  Kreps.ChoiceUnderUncertainty.lottery_mix_weight a p q z

theorem pointMass_weights [DecidableEq Z] (z x : Z) :
    (pointMass z).weights x = if z = x then 1 else 0 := by
  change (Finsupp.single z (1 : ℝ)) x = _
  rw [Finsupp.single_apply]

/-- Two lotteries with the same probabilities are equal. -/
theorem lottery_ext {p q : Lottery Z} (h : ∀ z, p.weights z = q.weights z) : p = q :=
  Convexity.StdSimplex.ext (Finsupp.ext h)

theorem pointMass_injective : Function.Injective (pointMass (Z := Z)) :=
  Convexity.StdSimplex.single_injective

theorem mix_one (p q : Lottery Z) : mix 1 p q = p := Kreps.ChoiceUnderUncertainty.mix_one p q

theorem mix_zero (p q : Lottery Z) : mix 0 p q = q := Kreps.ChoiceUnderUncertainty.mix_zero p q

theorem mix_self (a : unitInterval) (p : Lottery Z) : mix a p p = p :=
  Kreps.ChoiceUnderUncertainty.mix_self a p

theorem mix_left_injective {a : unitInterval} (h0 : 0 < (a : ℝ)) {p p' q : Lottery Z}
    (h : mix a p q = mix a p' q) : p = p' := by
  refine lottery_ext fun z => ?_
  have h1 := congrArg (fun r : Lottery Z => r.weights z) h
  simp only [mix_weights] at h1
  exact mul_left_cancel₀ h0.ne' (by linarith)

theorem mix_right_injective {a : unitInterval} (h1 : (a : ℝ) < 1) {p q q' : Lottery Z}
    (h : mix a p q = mix a p q') : q = q' := by
  refine lottery_ext fun z => ?_
  have h2 := congrArg (fun r : Lottery Z => r.weights z) h
  simp only [mix_weights] at h2
  exact mul_left_cancel₀ (sub_pos.2 h1).ne' (by linarith)

/-- Mixtures of two different lotteries with different weights are different. -/
theorem mix_weight_injective {p q : Lottery Z} (hpq : p ≠ q) :
    Function.Injective fun a : unitInterval => mix a p q := by
  intro a b h
  by_contra hab
  refine hpq (lottery_ext fun z => ?_)
  have h1 := congrArg (fun r : Lottery Z => r.weights z) h
  simp only [mix_weights] at h1
  have h2 : ((a : ℝ) - b) * (p.weights z - q.weights z) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (Subtype.ext (by linarith)) hab
  · linarith

/-- **Compound lotteries** (Strzalecki, p. 48): the two-stage lottery that gives the lottery `p`
with probability `a` and the lottery `q` with probability `1 - a` is an element of `Δ(Δ(Z))`; if its
probabilities are multiplied out, the result is `a p + (1 - a) q`. -/
theorem claim_4_1_compound (a : unitInterval) (p q : Lottery Z) (z : Z) :
    ((mix a (pointMass p) (pointMass q) : Lottery (Lottery Z)).weights.sum
      fun r t => t * r.weights z) = (mix a p q).weights z := by
  rw [mix_weights]
  have h := Kreps.ChoiceUnderUncertainty.expectedUtility_affine
    (fun r : Lottery Z => r.weights z) a (pointMass p) (pointMass q)
  rwa [Kreps.ChoiceUnderUncertainty.expectedUtility_pure,
    Kreps.ChoiceUnderUncertainty.expectedUtility_pure] at h

/-! ### Expected utility -/

/-- **Equation (4.1)** (Strzalecki, p. 48): expected utility is linear in probabilities. -/
theorem EU_mix (u : Z → ℝ) (a : unitInterval) (p q : Lottery Z) :
    EU u (mix a p q) = a * EU u p + (1 - a) * EU u q :=
  Kreps.ChoiceUnderUncertainty.expectedUtility_affine u a p q

theorem EU_pointMass (u : Z → ℝ) (z : Z) : EU u (pointMass z) = u z :=
  Kreps.ChoiceUnderUncertainty.expectedUtility_pure u z

/-- **A function on lotteries is an expected utility function iff it is linear in probabilities**
(Strzalecki, p. 48, left to the reader). -/
theorem claim_4_1_linear (U : Lottery Z → ℝ) : IsEUFunction U ↔
    ∀ (a : unitInterval) (p q : Lottery Z), U (mix a p q) = a * U p + (1 - a) * U q := by
  constructor
  · rintro ⟨u, rfl⟩ a p q
    exact EU_mix u a p q
  · intro h
    exact ⟨fun z => U (pointMass z), funext fun p =>
      Kreps.ChoiceUnderUncertainty.affineInMix_eq_expectedUtility h p⟩

/-- Expected utility is a sum over the support. -/
theorem EU_eq_support (u : Z → ℝ) (p : Lottery Z) :
    EU u p = ∑ z ∈ p.weights.support, p.weights z * u z := rfl

/-- Expected utility as a sum over any finite set that contains the support. -/
theorem EU_eq_sum (u : Z → ℝ) {p : Lottery Z} {F : Finset Z} (h : p.weights.support ⊆ F) :
    EU u p = ∑ z ∈ F, p.weights z * u z := by
  rw [EU_eq_support]
  refine Finset.sum_subset h fun z _ hz => ?_
  rw [Finsupp.notMem_support_iff.1 hz, zero_mul]

theorem EU_eq_fintype [Fintype Z] (u : Z → ℝ) (p : Lottery Z) :
    EU u p = ∑ z, p.weights z * u z := EU_eq_sum u (Finset.subset_univ _)

theorem weights_sum_eq_one {p : Lottery Z} {F : Finset Z} (h : p.weights.support ⊆ F) :
    ∑ z ∈ F, p.weights z = 1 := by
  rw [← Finset.sum_subset h fun z _ hz => Finsupp.notMem_support_iff.1 hz]
  exact p.total

/-- Expected utility after a positive affine transformation, and more generally any affine one. -/
theorem EU_affine (u : Z → ℝ) (c d : ℝ) (p : Lottery Z) :
    EU (fun z => c * u z + d) p = c * EU u p + d := by
  rw [EU_eq_support, EU_eq_support, Finset.mul_sum]
  have h : d = ∑ z ∈ p.weights.support, p.weights z * d := by
    rw [← Finset.sum_mul, weights_sum_eq_one (Finset.Subset.refl _), one_mul]
  conv_rhs => rw [h]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem EU_add (u v : Z → ℝ) (p : Lottery Z) :
    EU (fun z => u z + v z) p = EU u p + EU v p := by
  simp only [EU_eq_support, mul_add, Finset.sum_add_distrib]

theorem EU_const (d : ℝ) (p : Lottery Z) : EU (fun _ => d) p = d := by
  have h := EU_affine (fun _ : Z => (0 : ℝ)) 0 d p
  simpa using h

/-- Expected utility is monotone in the utility on the support of the lottery. -/
theorem EU_mono {u v : Z → ℝ} {p : Lottery Z} (h : ∀ z ∈ p.weights.support, u z ≤ v z) :
    EU u p ≤ EU v p :=
  Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (p.weights_nonneg z)

/-- Strict version of `EU_mono`. -/
theorem EU_lt {u v : Z → ℝ} {p : Lottery Z} (h : ∀ z ∈ p.weights.support, u z ≤ v z) {x : Z}
    (hx : x ∈ p.weights.support) (hlt : u x < v x) : EU u p < EU v p :=
  Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left (h z hz) (p.weights_nonneg z))
    ⟨x, hx, mul_lt_mul_of_pos_left hlt
      (lt_of_le_of_ne (p.weights_nonneg x) (Finsupp.mem_support_iff.1 hx).symm)⟩

theorem EU_congr {u v : Z → ℝ} {p : Lottery Z} (h : ∀ z ∈ p.weights.support, u z = v z) :
    EU u p = EU v p :=
  Finset.sum_congr rfl fun z hz => congrArg (p.weights z * ·) (h z hz)

/-- Lotteries with the same expected utility for all Bernoulli utilities are equal. -/
theorem lottery_ext_EU {p q : Lottery Z} (h : ∀ u : Z → ℝ, EU u p = EU u q) : p = q := by
  classical
  refine lottery_ext fun z => ?_
  have h1 : ∀ r : Lottery Z, EU (fun x => if x = z then 1 else 0) r = r.weights z := by
    intro r
    rw [EU_eq_sum _ (Finset.subset_insert z r.weights.support)]
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_insert_self _ _) fun x _ hx => by simp [hx]]
    simp
  rw [← h1 p, ← h1 q, h]

/-! ### Mixtures of menus -/

open Classical in
/-- The **mixture of two menus** `a A + (1 - a) B = {a p + (1 - a) q : p ∈ A, q ∈ B}` (Strzalecki,
pp. 53, 55-56). The menu `a A + (1 - a) r` of p. 53 is `mixMenus a A {r}`. -/
noncomputable def mixMenus (a : unitInterval) (A B : Finset (Lottery Z)) : Finset (Lottery Z) :=
  (A ×ˢ B).image fun s => mix a s.1 s.2

theorem mem_mixMenus {a : unitInterval} {A B : Finset (Lottery Z)} {r : Lottery Z} :
    r ∈ mixMenus a A B ↔ ∃ p ∈ A, ∃ q ∈ B, mix a p q = r := by
  classical
  simp only [mixMenus, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq⟩, h⟩
    exact ⟨p, hp, q, hq, h⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, q, ⟨hp, hq⟩, h⟩

theorem mix_mem_mixMenus (a : unitInterval) {A B : Finset (Lottery Z)} {p q : Lottery Z}
    (hp : p ∈ A) (hq : q ∈ B) : mix a p q ∈ mixMenus a A B :=
  mem_mixMenus.2 ⟨p, hp, q, hq, rfl⟩

theorem mixMenus_nonempty (a : unitInterval) {A B : Finset (Lottery Z)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (mixMenus a A B).Nonempty := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨q, hq⟩ := hB
  exact ⟨_, mix_mem_mixMenus a hp hq⟩

/-! ### Monetary prizes -/

variable {S : Set ℝ}

/-- The **expected monetary value** of a lottery with prizes in the set `S` of real numbers, the
book's `p̄` (p. 49). It need not be an element of `S`. -/
noncomputable def mean (p : Lottery S) : ℝ := EU (fun z : S => (z : ℝ)) p

/-- **Definition 4.7** (Strzalecki, p. 49). A function `u` on a set `S` of real numbers is
**concave** if `u(a x + (1 - a) y) ≥ a u(x) + (1 - a) u(y)` for all `x, y ∈ S` and `a ∈ (0, 1)` such
that `a x + (1 - a) y ∈ S`. The set `S` need not be convex. -/
def ConcaveOnPrizes (u : S → ℝ) : Prop :=
  ∀ (x y m : S) (a : ℝ), 0 < a → a < 1 → (m : ℝ) = a * x + (1 - a) * y →
    a * u x + (1 - a) * u y ≤ u m

/-- **First-order stochastic dominance** `p ≥_FOSD q` (Strzalecki, p. 50): every expected utility
preference with an increasing (that is, nondecreasing) Bernoulli utility likes `p` at least as much
as `q`. -/
def FOSD (p q : Lottery S) : Prop := ∀ u : S → ℝ, Monotone u → EU u q ≤ EU u p

/-- **The concave order** `p ≥_cv q` (Strzalecki, p. 50): every expected utility preference with a
concave Bernoulli utility likes `p` at least as much as `q`. -/
def ConcaveOrder (p q : Lottery S) : Prop := ∀ u : S → ℝ, ConcaveOnPrizes u → EU u q ≤ EU u p

/-- **Second-order stochastic dominance** `p ≥_SOSD q` (Strzalecki, p. 50): every expected utility
preference with an increasing and concave Bernoulli utility likes `p` at least as much as `q`. -/
def SOSD (p q : Lottery S) : Prop :=
  ∀ u : S → ℝ, Monotone u → ConcaveOnPrizes u → EU u q ≤ EU u p

theorem mean_mix (a : unitInterval) (p q : Lottery S) :
    mean (mix a p q) = a * mean p + (1 - a) * mean q := EU_mix _ a p q

theorem mean_pointMass (z : S) : mean (pointMass z) = z := EU_pointMass _ z

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The expected utility theorem

Strzalecki, *Stochastic Choice Theory*, Sections 4.1.1-4.1.2 (pp. 47-49): vNM independence
(Axiom 4.2), Archimedean continuity (4.3), mixture continuity (4.4) and the theorem of von Neumann
and Morgenstern (4.5) with either continuity axiom, for an arbitrary set of prizes. The
representation and its uniqueness are taken from the formalisation of Kreps, *Microeconomic
Foundations I* (Propositions 5.3 and 5.11); new here are the axioms in the form of the book, the
version with mixture continuity, and footnote 2 on ordinal and cardinal uniqueness.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*}

/-- `U` **represents** the relation `R` (Strzalecki, p. 47): `U(p) ≥ U(q)` iff `p ≽ q`. -/
def RepresentsPref (U : Lottery Z → ℝ) (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ p q, R p q ↔ U q ≤ U p

/-- The relation `R` **has an EU representation** (Strzalecki, p. 47). -/
def HasEURep (R : Lottery Z → Lottery Z → Prop) : Prop := ∃ u : Z → ℝ, RepresentsPref (EU u) R

/-- **Axiom 4.2, vNM independence** (Strzalecki, p. 48): for all `a ∈ (0, 1)` and all lotteries `r`,
`p ≽ q` iff `a p + (1 - a) r ≽ a q + (1 - a) r`. -/
def VNMIndependence (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 → ∀ p q r,
    R p q ↔ R (mix a p r) (mix a q r)

/-- **Axiom 4.3, Archimedean continuity** (Strzalecki, p. 48): if `p ≻ q ≻ r`, then there are
`a, b ∈ (0, 1)` with `a p + (1 - a) r ≻ q ≻ b p + (1 - b) r`. -/
def ArchimedeanContinuity (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ p q r, CE.Foundations.StrictPart R p q → CE.Foundations.StrictPart R q r →
    ∃ a b : unitInterval, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ (0 < (b : ℝ) ∧ (b : ℝ) < 1) ∧
      CE.Foundations.StrictPart R (mix a p r) q ∧ CE.Foundations.StrictPart R q (mix b p r)

/-- **Axiom 4.4, mixture continuity** of a preference (Strzalecki, p. 48): for all `p, q, r` the two
sets of all `a ∈ [0, 1]` with `a p + (1 - a) q ≽ r` and with `a p + (1 - a) q ≼ r` are closed. -/
def MixtureContinuousPref (R : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ p q r, IsClosed {a : unitInterval | R (mix a p q) r} ∧
    IsClosed {a : unitInterval | R r (mix a p q)}

variable {R : Lottery Z → Lottery Z → Prop}

theorem RepresentsPref.isPreference {U : Lottery Z → ℝ} (h : RepresentsPref U R) :
    CE.Foundations.IsPreference R :=
  ⟨fun p q => by rw [h, h]; exact le_total _ _, fun p q r h1 h2 => by
    rw [h] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem RepresentsPref.strict_iff {U : Lottery Z → ℝ} (h : RepresentsPref U R) (p q : Lottery Z) :
    CE.Foundations.StrictPart R p q ↔ U q < U p := by
  rw [CE.Foundations.StrictPart, h, h, not_le]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h1.le, h1⟩⟩

/-- An expected utility preference satisfies independence. -/
theorem RepresentsPref.vnmIndependence {u : Z → ℝ} (h : RepresentsPref (EU u) R) :
    VNMIndependence R := by
  intro a h0 _ p q r
  rw [h, h, EU_mix, EU_mix, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

theorem eu_continuous_mix (u : Z → ℝ) (p q : Lottery Z) :
    Continuous fun a : unitInterval => EU u (mix a p q) := by
  simp only [EU_mix]
  fun_prop

/-- An expected utility preference satisfies mixture continuity. -/
theorem RepresentsPref.mixtureContinuousPref {u : Z → ℝ} (h : RepresentsPref (EU u) R) :
    MixtureContinuousPref R := by
  intro p q r
  simp only [h _ _]
  exact ⟨isClosed_le continuous_const (eu_continuous_mix u p q),
    isClosed_le (eu_continuous_mix u p q) continuous_const⟩

/-- Near the end `0` of the unit interval an open condition that holds at `0` holds at some interior
point. -/
theorem exists_interior_near_zero {s : Set unitInterval} (hs : IsOpen s) (h0 : 0 ∈ s) :
    ∃ a ∈ s, 0 < (a : ℝ) ∧ (a : ℝ) < 1 := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hs 0 h0
  have h1 : 0 < min (ε / 2) (1 / 2) := by positivity
  have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h3 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  refine ⟨⟨min (ε / 2) (1 / 2), h1.le, by linarith⟩, h ?_, h1, by
    change min (ε / 2) (1 / 2) < 1
    linarith⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |min (ε / 2) (1 / 2) - 0| < ε
  rw [sub_zero, abs_of_pos h1]
  linarith

/-- Near the end `1` of the unit interval an open condition that holds at `1` holds at some interior
point. -/
theorem exists_interior_near_one {s : Set unitInterval} (hs : IsOpen s) (h1 : 1 ∈ s) :
    ∃ a ∈ s, 0 < (a : ℝ) ∧ (a : ℝ) < 1 := by
  obtain ⟨a, ha, h2, h3⟩ := exists_interior_near_zero
    (hs.preimage unitInterval.continuous_symm) (by simpa using h1)
  refine ⟨unitInterval.symm a, ha, ?_, ?_⟩ <;> rw [unitInterval.coe_symm_eq] <;> linarith

/-- For a preference, mixture continuity implies Archimedean continuity; independence is not
needed. -/
theorem MixtureContinuousPref.archimedean (hR : CE.Foundations.IsPreference R)
    (h : MixtureContinuousPref R) : ArchimedeanContinuity R := by
  intro p q r hpq hqr
  have e1 : {a : unitInterval | CE.Foundations.StrictPart R (mix a p r) q} =
      {a : unitInterval | R q (mix a p r)}ᶜ := by
    ext a
    exact hR.complete.strictPart_iff
  have e2 : {a : unitInterval | CE.Foundations.StrictPart R q (mix a p r)} =
      {a : unitInterval | R (mix a p r) q}ᶜ := by
    ext a
    exact hR.complete.strictPart_iff
  obtain ⟨a, ha, ha'⟩ := exists_interior_near_one
    (s := {a : unitInterval | CE.Foundations.StrictPart R (mix a p r) q})
    (e1 ▸ (h p r q).2.isOpen_compl) (by
      change CE.Foundations.StrictPart R (mix 1 p r) q
      rwa [mix_one])
  obtain ⟨b, hb, hb'⟩ := exists_interior_near_zero
    (s := {a : unitInterval | CE.Foundations.StrictPart R q (mix a p r)})
    (e2 ▸ (h p r q).1.isOpen_compl) (by
      change CE.Foundations.StrictPart R q (mix 0 p r)
      rwa [mix_zero])
  exact ⟨a, b, ha', hb', ha, hb⟩

/-- An expected utility preference satisfies Archimedean continuity. -/
theorem RepresentsPref.archimedean {u : Z → ℝ} (h : RepresentsPref (EU u) R) :
    ArchimedeanContinuity R := h.mixtureContinuousPref.archimedean h.isPreference

/-- **Theorem 4.5, sufficiency with Archimedean continuity** (Strzalecki, p. 49). -/
theorem hasEURep_of_axioms (hR : CE.Foundations.IsPreference R) (hi : VNMIndependence R)
    (hc : ArchimedeanContinuity R) : HasEURep R := by
  have hr : Kreps.ChoiceUnderUncertainty.Rational R := ⟨hR.complete, hR.trans⟩
  have h1 := (Kreps.ChoiceUnderUncertainty.proposition_5_11 hr).2
    ⟨fun p q h a h0 h1 r => ⟨(hi a h0 h1 p q r).1 h.1, fun h2 => h.2 ((hi a h0 h1 q p r).2 h2)⟩,
      hc⟩
  exact Kreps.ChoiceUnderUncertainty.proposition_5_3.1 ⟨hr, h1.1, h1.2⟩

/-- **Theorem 4.5, von Neumann and Morgenstern** (Strzalecki, p. 49), with Archimedean continuity: a
preference on the simple lotteries over an arbitrary set `Z` has an EU representation iff it
satisfies vNM independence and Archimedean continuity. -/
theorem theorem_4_5 (hR : CE.Foundations.IsPreference R) :
    HasEURep R ↔ VNMIndependence R ∧ ArchimedeanContinuity R :=
  ⟨fun ⟨_, h⟩ => ⟨h.vnmIndependence, h.archimedean⟩, fun h => hasEURep_of_axioms hR h.1 h.2⟩

/-- **Theorem 4.5** (Strzalecki, p. 49), with mixture continuity in place of Archimedean
continuity. -/
theorem theorem_4_5_mixture (hR : CE.Foundations.IsPreference R) :
    HasEURep R ↔ VNMIndependence R ∧ MixtureContinuousPref R :=
  ⟨fun ⟨_, h⟩ => ⟨h.vnmIndependence, h.mixtureContinuousPref⟩,
    fun h => hasEURep_of_axioms hR h.1 (h.2.archimedean hR)⟩

/-- **Theorem 4.5, cardinal uniqueness** (Strzalecki, p. 49): if `u₁` and `u₂` represent the same
preference, then `u₂ = a u₁ + b` for some `a > 0` and `b`. -/
theorem theorem_4_5_unique {u₁ u₂ : Z → ℝ} (h1 : RepresentsPref (EU u₁) R)
    (h2 : RepresentsPref (EU u₂) R) : ∃ a > 0, ∃ b : ℝ, ∀ z, u₂ z = a * u₁ z + b :=
  Kreps.ChoiceUnderUncertainty.proposition_5_3_unique h1 h2

/-- The converse of cardinal uniqueness: positive affine transformations of the Bernoulli utility
represent the same preference (Strzalecki, p. 49). -/
theorem theorem_4_5_affine {u : Z → ℝ} (h : RepresentsPref (EU u) R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    RepresentsPref (EU fun z => a * u z + b) R := by
  intro p q
  rw [h, EU_affine, EU_affine, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ ha).symm

/-- **Footnote 2, cardinal uniqueness of the vNM utility** (Strzalecki, p. 49): two expected utility
functions that represent the same preference are positive affine transformations of each other. -/
theorem claim_4_1_cardinal {U₁ U₂ : Lottery Z → ℝ} (e1 : IsEUFunction U₁) (e2 : IsEUFunction U₂)
    (h1 : RepresentsPref U₁ R) (h2 : RepresentsPref U₂ R) :
    ∃ a > 0, ∃ b : ℝ, ∀ p, U₂ p = a * U₁ p + b := by
  obtain ⟨u₁, rfl⟩ := e1
  obtain ⟨u₂, rfl⟩ := e2
  obtain ⟨a, ha, b, h⟩ := theorem_4_5_unique h1 h2
  refine ⟨a, ha, b, fun p => ?_⟩
  rw [← EU_affine]
  exact EU_congr fun z _ => h z

/-- **Footnote 2, ordinal uniqueness** (Strzalecki, p. 49): for a function `φ` that is strictly
increasing on the range of the expected utility function `U`, the function `φ ∘ U` represents the
same preference, and `φ ∘ U` is an expected utility function iff `φ` is affine on the range of
`U`. -/
theorem claim_4_1_ordinal {u : Z → ℝ} (h : RepresentsPref (EU u) R) {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.range (EU u))) :
    RepresentsPref (fun p => φ (EU u p)) R ∧
      (IsEUFunction (fun p => φ (EU u p)) ↔
        ∃ a > 0, ∃ b : ℝ, ∀ t ∈ Set.range (EU u), φ t = a * t + b) := by
  have h1 : RepresentsPref (fun p => φ (EU u p)) R := fun p q => by
    rw [h]
    exact (hφ.le_iff_le ⟨q, rfl⟩ ⟨p, rfl⟩).symm
  refine ⟨h1, fun h2 => ?_, fun ⟨a, _, b, h2⟩ => ?_⟩
  · obtain ⟨a, ha, b, h3⟩ := claim_4_1_cardinal ⟨u, rfl⟩ h2 h h1
    refine ⟨a, ha, b, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact h3 p
  · refine ⟨fun z => a * u z + b, funext fun p => ?_⟩
    rw [EU_affine]
    exact h2 _ ⟨p, rfl⟩

/-- **An instance**: every Bernoulli utility defines a preference that satisfies all axioms. -/
theorem claim_4_1_instance (u : Z → ℝ) :
    CE.Foundations.IsPreference (fun p q : Lottery Z => EU u q ≤ EU u p) ∧
      VNMIndependence (fun p q : Lottery Z => EU u q ≤ EU u p) ∧
      ArchimedeanContinuity (fun p q : Lottery Z => EU u q ≤ EU u p) ∧
      MixtureContinuousPref (fun p q : Lottery Z => EU u q ≤ EU u p) := by
  have h : RepresentsPref (EU u) (fun p q : Lottery Z => EU u q ≤ EU u p) := fun _ _ => Iff.rfl
  exact ⟨h.isPreference, h.vnmIndependence, h.archimedean, h.mixtureContinuousPref⟩

/-! ### Nontrivial indifference -/

/-- **An expected utility preference with at least three prizes has nontrivial indifference curves**
(Strzalecki, p. 55): two different lotteries are indifferent. -/
theorem claim_4_3_indifference (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z) (u : Z → ℝ) :
    ∃ p q : Lottery Z, p ≠ q ∧ EU u p = EU u q := by
  classical
  -- a prize `m` between two others is indifferent to a mixture of them
  have key : ∀ x m y : Z, x ≠ m → m ≠ y → u x ≤ u m → u m ≤ u y →
      ∃ p q : Lottery Z, p ≠ q ∧ EU u p = EU u q := by
    intro x m y hxm hmy h1 h2
    by_cases he : u x = u y
    · exact ⟨pointMass x, pointMass m, fun h => hxm (pointMass_injective h), by
        rw [EU_pointMass, EU_pointMass]
        linarith⟩
    have hlt : 0 < u y - u x := sub_pos.2 (lt_of_le_of_ne (h1.trans h2) he)
    let a : unitInterval := ⟨(u y - u m) / (u y - u x), div_nonneg (by linarith) hlt.le,
      (div_le_one hlt).2 (by linarith)⟩
    refine ⟨pointMass m, mix a (pointMass x) (pointMass y), fun h => ?_, ?_⟩
    · have h4 := congrArg (fun r : Lottery Z => r.weights m) h
      simp only [mix_weights, pointMass_weights, ↓reduceIte, hxm, hmy.symm, mul_zero,
        add_zero] at h4
      exact one_ne_zero h4
    · rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
      change u m = (u y - u m) / (u y - u x) * u x + (1 - (u y - u m) / (u y - u x)) * u y
      field_simp
      ring
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h3
  rcases le_total (u x) (u y) with h1 | h1 <;> rcases le_total (u y) (u z) with h2 | h2 <;>
    rcases le_total (u x) (u z) with h3 | h3
  · exact key x y z hxy hyz h1 h2
  · exact key x y z hxy hyz h1 h2
  · exact key x z y hxz hyz.symm h3 h2
  · exact key z x y hxz.symm hxy h3 h1
  · exact key y x z hxy.symm hxz h1 h3
  · exact key y z x hyz hxz.symm h2 h3
  · exact key z y x hyz.symm hxy.symm h2 h1
  · exact key z y x hyz.symm hxy.symm h2 h1

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.1.3 (pp. 49-50): risk aversion (Definition 4.6),
Proposition 4.8 (an expected utility preference is risk averse iff the Bernoulli utility is
concave), comparative risk aversion (Definition 4.9) and Proposition 4.10.

The set `S` of monetary prizes is an arbitrary set of real numbers, as in the book, so the mean of a
lottery need not be a prize. Definition 4.6 is therefore read as a condition on the lotteries whose
mean is a prize; with this reading Proposition 4.8 is true for every `S`. Proposition 4.10 is proved
for an arbitrary set of prizes, monetary or not. For intervals see also `proposition_6_C_1` and
`proposition_6_C_2` in the formalisation of Mas-Colell, Whinston and Green.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*} {S : Set ℝ}

/-- **Definition 4.6** (Strzalecki, p. 49). A preference on lotteries with monetary prizes is
**risk averse** if `δ_{p̄} ≽ p` for all lotteries `p` whose mean `p̄` is a prize. It need not be an
expected utility preference. -/
def RiskAverse (R : Lottery S → Lottery S → Prop) : Prop :=
  ∀ (p : Lottery S) (h : mean p ∈ S), R (pointMass ⟨mean p, h⟩) p

/-- **Definition 4.9** (Strzalecki, p. 50). `R₁` is **more risk averse** than `R₂` if
`δ_z ≽₂ p` implies `δ_z ≽₁ p` and `δ_z ≻₂ p` implies `δ_z ≻₁ p`, for all prizes `z` and lotteries
`p`. -/
def MoreRiskAverse (R₁ R₂ : Lottery Z → Lottery Z → Prop) : Prop :=
  ∀ (z : Z) (p : Lottery Z), (R₂ (pointMass z) p → R₁ (pointMass z) p) ∧
    (CE.Foundations.StrictPart R₂ (pointMass z) p → CE.Foundations.StrictPart R₁ (pointMass z) p)

/-- **The mean of a lottery need not be a prize**, so that `δ_{p̄}` in Definition 4.6 (Strzalecki,
p. 49) is not always defined: with the prizes `0` and `1` the fair coin has mean `1/2`. -/
theorem claim_4_1_mean_outside : ∃ p : Lottery ({0, 1} : Set ℝ), mean p ∉ ({0, 1} : Set ℝ) := by
  refine ⟨mix ⟨1 / 2, by norm_num, by norm_num⟩ (pointMass ⟨0, by simp⟩)
    (pointMass ⟨1, by simp⟩), ?_⟩
  rw [mean_mix, mean_pointMass, mean_pointMass]
  norm_num

/-- For a convex set of prizes every mean is a prize. -/
theorem mean_mem_of_convex (hS : Convex ℝ S) (p : Lottery S) : mean p ∈ S := by
  have h := hS.sum_mem (t := p.weights.support) (w := fun z => p.weights z)
    (z := fun z => (z : ℝ)) (fun z _ => p.weights_nonneg z) p.total fun z _ => z.2
  simp only [smul_eq_mul] at h
  exact h

/-- Definition 4.7 agrees with the usual definition of a concave function if the set of prizes is
convex. -/
theorem concaveOnPrizes_iff (hS : Convex ℝ S) (u : ℝ → ℝ) :
    ConcaveOnPrizes (fun z : S => u z) ↔ ConcaveOn ℝ S u := by
  constructor
  · intro h
    refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simp [hab]
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      simp [hab]
    have e : b = 1 - a := by linarith
    subst e
    exact h ⟨x, hx⟩ ⟨y, hy⟩ ⟨a * x + (1 - a) * y, hS hx hy ha hb hab⟩ a ha' (by linarith) rfl
  · intro h x y m a h0 h1 hm
    have h2 := h.2 x.2 y.2 h0.le (sub_pos.2 h1).le (by ring)
    simp only [smul_eq_mul] at h2
    rwa [← hm] at h2

/-- The restriction of a concave function to a smaller set of prizes is concave. -/
theorem concaveOnPrizes_of_concaveOn {T : Set ℝ} (hST : S ⊆ T) {u : ℝ → ℝ}
    (h : ConcaveOn ℝ T u) : ConcaveOnPrizes (fun z : S => u z) := by
  intro x y m a h0 h1 hm
  have h2 := h.2 (hST x.2) (hST y.2) h0.le (sub_pos.2 h1).le (by ring)
  simp only [smul_eq_mul] at h2
  rwa [← hm] at h2

/-- Concavity in the form of slopes: `(u(y) - u(m)) (m - x) ≤ (u(m) - u(x)) (y - m)` for prizes
`x < m < y`. -/
theorem ConcaveOnPrizes.slope {u : S → ℝ} (h : ConcaveOnPrizes u) {x m y : S}
    (h1 : (x : ℝ) < m) (h2 : (m : ℝ) < y) :
    (u y - u m) * ((m : ℝ) - x) ≤ (u m - u x) * ((y : ℝ) - m) := by
  have h3 : (0 : ℝ) < y - x := by linarith
  have h4 := h x y m (((y : ℝ) - m) / (y - x)) (div_pos (by linarith) h3)
    ((div_lt_one h3).2 (by linarith)) (by field_simp; ring)
  have h5 : ((y : ℝ) - m) / (y - x) * u x + (1 - ((y : ℝ) - m) / (y - x)) * u y =
      (((y : ℝ) - m) * u x + ((m : ℝ) - x) * u y) / (y - x) := by
    field_simp
    ring
  rw [h5, div_le_iff₀ h3] at h4
  linarith

/-- Conversely the slope condition gives concavity. -/
theorem concaveOnPrizes_of_slope {u : S → ℝ} (h : ∀ x m y : S, (x : ℝ) < m → (m : ℝ) < y →
    (u y - u m) * ((m : ℝ) - x) ≤ (u m - u x) * ((y : ℝ) - m)) : ConcaveOnPrizes u := by
  -- the case `x < y`
  have key : ∀ (x y m : S) (a : ℝ), 0 < a → a < 1 → (m : ℝ) = a * x + (1 - a) * y →
      (x : ℝ) < y → a * u x + (1 - a) * u y ≤ u m := by
    intro x y m a h0 h1 hm hxy
    have e1 : (m : ℝ) - x = (1 - a) * (y - x) := by rw [hm]; ring
    have e2 : (y : ℝ) - m = a * (y - x) := by rw [hm]; ring
    have h2 : (0 : ℝ) < y - x := by linarith
    have h3 := h x m y (by have := mul_pos (sub_pos.2 h1) h2; linarith)
      (by have := mul_pos h0 h2; linarith)
    rw [e1, e2] at h3
    have h4 : ((1 - a) * (u y - u m) - a * (u m - u x)) * (y - x) ≤ 0 := by linarith
    have h5 := nonpos_of_mul_nonpos_left h4 h2
    linarith
  intro x y m a h0 h1 hm
  rcases lt_trichotomy (x : ℝ) y with hxy | hxy | hxy
  · exact key x y m a h0 h1 hm hxy
  · have e1 : x = y := Subtype.ext hxy
    have e2 : m = y := Subtype.ext (by rw [hm, hxy]; ring)
    rw [e1, e2]
    linarith
  · have h2 := key y x m (1 - a) (by linarith) (by linarith) (by rw [hm]; ring) hxy
    linarith

/-- **A supporting line** for a concave function on a set of real numbers with gaps: for a point `m`
and finitely many other points there is a line through `(m, φ(m))` that lies above the graph at
these points. Its slope is positive if `φ` is strictly increasing. -/
theorem ConcaveOnPrizes.exists_line {φ : S → ℝ} (h : ConcaveOnPrizes φ) (F : Finset S) (m : S) :
    ∃ c : ℝ, (StrictMono φ → 0 < c) ∧ ∀ v ∈ F, φ v ≤ φ m + c * ((v : ℝ) - m) := by
  classical
  let s : S → ℝ := fun v => (φ v - φ m) / ((v : ℝ) - m)
  have hs : ∀ v : S, (v : ℝ) ≠ m → φ v - φ m = s v * ((v : ℝ) - m) := fun v hv =>
    (div_mul_cancel₀ _ (sub_ne_zero.2 hv)).symm
  have hcmp : ∀ x y : S, (x : ℝ) < m → (m : ℝ) < y → s y ≤ s x := by
    intro x y hx hy
    have h1 := h.slope hx hy
    have e : s x = (φ m - φ x) / ((m : ℝ) - x) := by
      change (φ x - φ m) / ((x : ℝ) - m) = _
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [e]
    exact (div_le_div_iff₀ (sub_pos.2 hy) (sub_pos.2 hx)).2 h1
  have hpos : StrictMono φ → ∀ v : S, (v : ℝ) ≠ m → 0 < s v := by
    intro hm v hv
    rcases lt_or_gt_of_ne hv with h1 | h1
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hm h1)) (sub_neg.2 h1)
    · exact div_pos (sub_pos.2 (hm h1)) (sub_pos.2 h1)
  by_cases hR : (F.filter fun v : S => (m : ℝ) < v).Nonempty
  · obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ s hR
    have hy' := (Finset.mem_filter.1 hy).2
    refine ⟨s y, fun hm => hpos hm y hy'.ne', fun v hv => ?_⟩
    rcases lt_trichotomy (v : ℝ) m with h1 | h1 | h1
    · have := mul_le_mul_of_nonpos_right (hcmp v y h1 hy') (sub_neg.2 h1).le
      have := hs v h1.ne
      linarith
    · rw [Subtype.ext h1]
      simp
    · have := mul_le_mul_of_nonneg_right (hmax v (Finset.mem_filter.2 ⟨hv, h1⟩))
        (sub_pos.2 h1).le
      have := hs v h1.ne'
      linarith
  · have hR' : ∀ v ∈ F, (v : ℝ) ≤ m := fun v hv => not_lt.1 fun h1 =>
      hR ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩⟩
    by_cases hL : (F.filter fun v : S => (v : ℝ) < m).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ s hL
      have hx' := (Finset.mem_filter.1 hx).2
      refine ⟨s x, fun hm => hpos hm x hx'.ne, fun v hv => ?_⟩
      rcases (hR' v hv).lt_or_eq with h1 | h1
      · have := mul_le_mul_of_nonpos_right (hmin v (Finset.mem_filter.2 ⟨hv, h1⟩))
          (sub_neg.2 h1).le
        have := hs v h1.ne
        linarith
      · rw [Subtype.ext h1]
        simp
    · refine ⟨1, fun _ => one_pos, fun v hv => ?_⟩
      have h1 : (v : ℝ) = m := le_antisymm (hR' v hv) (not_lt.1 fun h1 =>
        hL ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩⟩)
      rw [Subtype.ext h1]
      simp

/-- **Jensen's inequality with a slope**, for a concave function on a set of real numbers with
gaps. -/
theorem ConcaveOnPrizes.jensen {φ : S → ℝ} (h : ConcaveOnPrizes φ) (f : Z → S) (p : Lottery Z)
    (m : S) : ∃ c : ℝ, (StrictMono φ → 0 < c) ∧
      EU (fun z => φ (f z)) p ≤ φ m + c * (EU (fun z => (f z : ℝ)) p - m) := by
  classical
  obtain ⟨c, hc, h1⟩ := h.exists_line (p.weights.support.image f) m
  refine ⟨c, hc, ?_⟩
  have h2 : EU (fun z => φ (f z)) p ≤ EU (fun z => c * (f z : ℝ) + (φ m - c * m)) p :=
    EU_mono fun z hz => by
      have := h1 (f z) (Finset.mem_image_of_mem f hz)
      linarith
  rw [EU_affine] at h2
  linarith

/-- **Proposition 4.8** (Strzalecki, p. 49). Let the preference `R` have an EU representation with
Bernoulli utility `u` on an arbitrary set `S` of real numbers. Then `R` is risk averse iff `u` is
concave. -/
theorem proposition_4_8 {R : Lottery S → Lottery S → Prop} {u : S → ℝ}
    (h : RepresentsPref (EU u) R) : RiskAverse R ↔ ConcaveOnPrizes u := by
  constructor
  · intro hr x y m a h0 h1 hm
    have h2 : mean (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y)) = m := by
      rw [mean_mix, mean_pointMass, mean_pointMass, hm]
    have h3 := hr (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y)) (h2 ▸ m.2)
    have h4 : (⟨_, h2 ▸ m.2⟩ : S) = m := Subtype.ext h2
    rw [h4, h, EU_mix, EU_pointMass, EU_pointMass, EU_pointMass] at h3
    exact h3
  · intro hu p hp
    rw [h, EU_pointMass]
    obtain ⟨c, -, h1⟩ := hu.jensen id p ⟨mean p, hp⟩
    have h2 : EU (fun z : S => ((id z : S) : ℝ)) p = mean p := rfl
    rw [h2, sub_self, mul_zero, add_zero] at h1
    exact h1

/-- **Proposition 4.10** (Strzalecki, p. 50). Let `R₁` and `R₂` have EU representations with
Bernoulli utilities `u₁` and `u₂` on an arbitrary set of prizes. Then `R₁` is more risk averse than
`R₂` iff `u₁ = φ ∘ u₂` for a strictly increasing and concave function `φ` on the range of `u₂`. The
range may have gaps, and `φ` is concave in the sense of Definition 4.7. -/
theorem proposition_4_10 {R₁ R₂ : Lottery Z → Lottery Z → Prop} {u₁ u₂ : Z → ℝ}
    (h₁ : RepresentsPref (EU u₁) R₁) (h₂ : RepresentsPref (EU u₂) R₂) :
    MoreRiskAverse R₁ R₂ ↔ ∃ φ : Set.range u₂ → ℝ, StrictMono φ ∧ ConcaveOnPrizes φ ∧
      ∀ z, u₁ z = φ ⟨u₂ z, z, rfl⟩ := by
  constructor
  · intro h
    have hle : ∀ (z : Z) (p : Lottery Z), EU u₂ p ≤ u₂ z → EU u₁ p ≤ u₁ z := by
      intro z p h1
      have h2 := (h z p).1
      rw [h₁, h₂, EU_pointMass, EU_pointMass] at h2
      exact h2 h1
    have hlt : ∀ (z : Z) (p : Lottery Z), EU u₂ p < u₂ z → EU u₁ p < u₁ z := by
      intro z p h1
      have h2 := (h z p).2
      rw [h₁.strict_iff, h₂.strict_iff, EU_pointMass, EU_pointMass] at h2
      exact h2 h1
    have heq : ∀ z z' : Z, u₂ z = u₂ z' → u₁ z = u₁ z' := by
      intro z z' he
      have h1 := hle z (pointMass z')
      have h2 := hle z' (pointMass z)
      rw [EU_pointMass, EU_pointMass] at h1 h2
      exact le_antisymm (h2 he.le) (h1 he.ge)
    have hφ : ∀ z, u₁ (Classical.choose (⟨z, rfl⟩ : u₂ z ∈ Set.range u₂)) = u₁ z := fun z =>
      heq _ _ (Classical.choose_spec (⟨z, rfl⟩ : u₂ z ∈ Set.range u₂))
    refine ⟨fun t => u₁ (Classical.choose t.2), ?_, ?_, fun z => (hφ z).symm⟩
    · rintro ⟨_, z, rfl⟩ ⟨_, z', rfl⟩ hzz
      have h1 := hlt z' (pointMass z)
      rw [EU_pointMass, EU_pointMass] at h1
      dsimp only
      rw [hφ, hφ]
      exact h1 hzz
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ⟨_, z, rfl⟩ a h0 h1 hm
      dsimp only at hm ⊢
      rw [hφ, hφ, hφ]
      have h2 := hle z (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y))
      rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, EU_pointMass] at h2
      exact h2 hm.ge
  · rintro ⟨φ, hm, hc, hu⟩ z p
    obtain ⟨c, hc0, h1⟩ := hc.jensen (fun x => (⟨u₂ x, x, rfl⟩ : Set.range u₂)) p ⟨u₂ z, z, rfl⟩
    have hc1 := hc0 hm
    have e : EU (fun x => φ ⟨u₂ x, x, rfl⟩) p = EU u₁ p := EU_congr fun x _ => (hu x).symm
    rw [e, ← hu z] at h1
    rw [h₁.strict_iff, h₂.strict_iff, h₁, h₂, EU_pointMass, EU_pointMass]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have := mul_nonpos_of_nonneg_of_nonpos hc1.le (sub_nonpos.2 h2)
      linarith
    · have := mul_neg_of_pos_of_neg hc1 (sub_neg.2 h2)
      linarith

/-- **An instance of Propositions 4.8 and 4.10**: on all of `ℝ` the utility `-exp(-z)` is risk
averse and more risk averse than the linear utility. -/
theorem proposition_4_10_instance :
    ConcaveOnPrizes (fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ))) ∧
      MoreRiskAverse
        (fun p q : Lottery (Set.univ : Set ℝ) =>
          EU (fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ))) q ≤
            EU (fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ))) p)
        (fun p q : Lottery (Set.univ : Set ℝ) => mean q ≤ mean p) := by
  have hc : ∀ x y m a : ℝ, 0 < a → a < 1 → m = a * x + (1 - a) * y →
      a * -Real.exp (-x) + (1 - a) * -Real.exp (-y) ≤ -Real.exp (-m) := by
    intro x y m a h0 h1 hm
    have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) h0.le (sub_pos.2 h1).le
      (by ring)
    simp only [smul_eq_mul] at h
    have e : a * -x + (1 - a) * -y = -m := by rw [hm]; ring
    rw [e] at h
    linarith
  refine ⟨fun x y m a h0 h1 hm => hc x y m a h0 h1 hm, ?_⟩
  refine (proposition_4_10 (u₁ := fun z : (Set.univ : Set ℝ) => -Real.exp (-(z : ℝ)))
    (u₂ := fun z : (Set.univ : Set ℝ) => (z : ℝ)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).2
    ⟨fun t => -Real.exp (-(t : ℝ)), fun s t hst => ?_, fun x y m a h0 h1 hm =>
      hc x y m a h0 h1 hm, fun _ => rfl⟩
  exact neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg hst))

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stochastic dominance

Strzalecki, *Stochastic Choice Theory*, Section 4.1.4 (p. 50): first-order stochastic dominance, the
concave order and second-order stochastic dominance for simple lotteries over an arbitrary set `S`
of real numbers, and their characterizations by distribution functions, which the book cites from
Shaked and Shanthikumar. The proofs are direct: on a finite set of prizes an increasing function is
a constant minus a positive combination of indicators `1{z ≤ k}`, and a concave function is an
affine function minus a positive combination of the functions `max (k - z) 0`.

The module also has the strict forms that are used for stochastic risk aversion (pp. 58-59): a
strictly increasing utility strictly prefers a dominating lottery, and a strictly concave utility
strictly prefers a lottery to a mean-preserving spread.
-/

namespace Strzalecki.StochasticRisk

variable {S : Set ℝ}

theorem EU_sum {Z ι : Type*} (F : Finset ι) (b : ι → ℝ) (f : ι → Z → ℝ) (p : Lottery Z) :
    EU (fun z => ∑ k ∈ F, b k * f k z) p = ∑ k ∈ F, b k * EU (f k) p := by
  simp only [EU_eq_support, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring

/-- The **distribution function** `F_p(x)` of a lottery: the probability of a prize `z ≤ x`
(Strzalecki, p. 50). -/
noncomputable def lotteryCDF (p : Lottery S) (x : ℝ) : ℝ :=
  EU (fun z : S => if (z : ℝ) ≤ x then 1 else 0) p

/-- The expected value of `max (x - z) 0`; it is the integral of the distribution function up to `x`
(`integral_lotteryCDF`). -/
noncomputable def expectedShortfall (p : Lottery S) (x : ℝ) : ℝ :=
  EU (fun z : S => max (x - z) 0) p

/-- `∫_{-∞}^x F_p(t) dt` is the expected value of `max (x - z) 0`. -/
theorem integral_lotteryCDF (p : Lottery S) (x : ℝ) :
    ∫ t in Set.Iic x, lotteryCDF p t = expectedShortfall p x := by
  have h1 : ∀ z : S, ∀ t : ℝ, p.weights z * (if (z : ℝ) ≤ t then (1 : ℝ) else 0) =
      (Set.Ici (z : ℝ)).indicator (fun _ => p.weights z) t := by
    intro z t
    by_cases h : (z : ℝ) ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 h)]
      simp [h]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ici.1 h'))]
      simp [h]
  have h2 : ∀ z : S, (MeasureTheory.volume.restrict (Set.Iic x)).restrict (Set.Ici (z : ℝ)) =
      MeasureTheory.volume.restrict (Set.Icc (z : ℝ) x) := fun z => by
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ici, Set.Ici_inter_Iic]
  simp only [lotteryCDF, expectedShortfall, EU_eq_support, h1]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [MeasureTheory.integral_indicator measurableSet_Ici, h2, MeasureTheory.integral_const,
      MeasureTheory.measureReal_restrict_apply_univ, Real.volume_real_Icc, smul_eq_mul, mul_comm]
  · intro z _
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ici, MeasureTheory.IntegrableOn, h2]
    exact MeasureTheory.integrable_const _

/-! ### Increasing and concave functions on a finite set of prizes -/

/-- An increasing function on a finite set of prizes is a constant minus a positive combination of
the indicators `1{z ≤ k}`. -/
theorem exists_step_form {u : S → ℝ} {G : Finset S}
    (hu : ∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) (F : Finset S) (hF : F ⊆ G) :
    ∃ (b : S → ℝ) (c : ℝ), (∀ k, 0 ≤ b k) ∧
      ∀ z ∈ F, u z = c - ∑ k ∈ F, b k * (if (z : ℝ) ≤ k then 1 else 0) := by
  classical
  induction F using Finset.induction_on_min with
  | empty => exact ⟨fun _ => 0, 0, fun _ => le_rfl, by simp⟩
  | insert t F ht ih =>
    obtain ⟨b, c, hb, h⟩ := ih fun x hx => hF (Finset.mem_insert_of_mem hx)
    have htF : t ∉ F := fun h => (ht t h).false
    by_cases hne : F.Nonempty
    · set β := c - ∑ k ∈ F, b k - u t with hβ
      have h0 : 0 ≤ β := by
        obtain ⟨m, hm, hmin⟩ := F.exists_min_image (fun z => z) hne
        have h1 := h m hm
        rw [Finset.sum_congr rfl fun k hk => by
          rw [ite_eq_left (show (m : ℝ) ≤ k from hmin k hk), mul_one]] at h1
        have h2 := hu t (hF (Finset.mem_insert_self _ _)) m (hF (Finset.mem_insert_of_mem hm))
          (ht m hm).le
        linarith
      refine ⟨fun k => if k = t then β else b k, c, fun k => ?_, fun z hz => ?_⟩
      · dsimp only
        split_ifs
        exacts [h0, hb k]
      · have h3 : ∀ z : S, ∑ k ∈ F, (if k = t then β else b k) *
            (if (z : ℝ) ≤ k then (1 : ℝ) else 0) =
            ∑ k ∈ F, b k * (if (z : ℝ) ≤ k then 1 else 0) := fun z =>
          Finset.sum_congr rfl fun k hk => by
            rw [ite_eq_right fun e : k = t => htF (e ▸ hk)]
        rw [Finset.sum_insert htF, h3]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [Finset.sum_congr rfl fun k hk => by
            rw [ite_eq_left (show (z : ℝ) ≤ k from (ht k hk).le), mul_one]]
          simp only [↓reduceIte, le_refl, mul_one]
          linarith
        · rw [ite_eq_right (c := (z : ℝ) ≤ t) (not_le.2 (ht z hz)), mul_zero, zero_add]
          exact h z hz
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => 0, u t, fun _ => le_rfl, by simp⟩

/-- The slope condition for concavity on a finite set of prizes. -/
def ConcaveOnFinset (u : S → ℝ) (G : Finset S) : Prop :=
  ∀ x ∈ G, ∀ m ∈ G, ∀ y ∈ G, (x : ℝ) < m → (m : ℝ) < y →
    (u y - u m) * ((m : ℝ) - x) ≤ (u m - u x) * ((y : ℝ) - m)

/-- A concave function on a finite set of prizes with largest element `m` is an affine function
minus a positive combination of the functions `max (k - z) 0`. -/
theorem exists_kink_form {u : S → ℝ} {G : Finset S} (hu : ConcaveOnFinset u G) {m : S}
    (hm : m ∈ G) (hmax : ∀ z ∈ G, z ≤ m) :
    ∃ (a : S → ℝ) (b : ℝ), (∀ k, 0 ≤ a k) ∧
      ((∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) → 0 ≤ b) ∧
      ∀ z ∈ G, u z = u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0 := by
  classical
  -- a line through the last point above the graph
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, ((∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) → 0 ≤ b) ∧
      ∀ z ∈ G, u z ≤ u m + b * ((z : ℝ) - m) := by
    by_cases hne : (G.erase m).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _
        (fun z : S => (u m - u z) / ((m : ℝ) - z)) hne
      have hlt : ∀ z ∈ G.erase m, (z : ℝ) < m := fun z hz =>
        lt_of_le_of_ne (hmax z (Finset.mem_of_mem_erase hz))
          fun e => Finset.ne_of_mem_erase hz (Subtype.ext e)
      refine ⟨(u m - u x) / ((m : ℝ) - x), fun h => div_nonneg
        (sub_nonneg.2 (h x (Finset.mem_of_mem_erase hx) m hm (hlt x hx).le))
        (sub_pos.2 (hlt x hx)).le, fun z hz => ?_⟩
      by_cases hzm : z = m
      · rw [hzm]
        simp
      · have h1 := hmin z (Finset.mem_erase.2 ⟨hzm, hz⟩)
        have h2 := sub_pos.2 (hlt z (Finset.mem_erase.2 ⟨hzm, hz⟩))
        rw [le_div_iff₀ h2] at h1
        linarith
    · refine ⟨0, fun _ => le_rfl, fun z hz => ?_⟩
      have h1 : z = m := by_contra fun h => hne ⟨z, Finset.mem_erase.2 ⟨h, hz⟩⟩
      rw [h1]
      simp
  -- add the points one by one, from the right to the left
  suffices H : ∀ F : Finset S, F ⊆ G → (∀ z ∈ F, z < m) → ∃ (a : S → ℝ) (k₁ : S),
      (∀ k, 0 ≤ a k) ∧ k₁ ∈ insert m F ∧ (∀ k ∈ insert m F, k₁ ≤ k) ∧
      (∀ k ∉ insert m F, a k = 0) ∧
      (∀ z ∈ insert m F,
        u z = u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0) ∧
      ∀ z ∈ G, z < k₁ →
        u z ≤ u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0 by
    obtain ⟨a, -, h1, -, -, -, h2, -⟩ := H (G.erase m) (Finset.erase_subset _ _) fun z hz =>
      lt_of_le_of_ne (hmax z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)
    rw [Finset.insert_erase hm] at h2
    exact ⟨a, b, h1, hb0, h2⟩
  intro F
  induction F using Finset.induction_on_min with
  | empty =>
    intro _ _
    exact ⟨fun _ => 0, m, fun _ => le_rfl, by simp, by simp, fun _ _ => rfl, by simp,
      fun z hz _ => by simpa using hb z hz⟩
  | insert t F ht ih =>
    intro hF hFm
    obtain ⟨a, k₁, ha, hk, hkmin, hsupp, heq, hle⟩ := ih
      (fun x hx => hF (Finset.mem_insert_of_mem hx)) fun x hx => hFm x (Finset.mem_insert_of_mem hx)
    have htG : t ∈ G := hF (Finset.mem_insert_self _ _)
    have hall : ∀ k ∈ insert m F, t < k := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [hFm t (Finset.mem_insert_self _ _), ht k hk]
    have htk : (t : ℝ) < k₁ := hall k₁ hk
    have hkG : k₁ ∈ G := by
      rcases Finset.mem_insert.1 hk with h | h
      exacts [h ▸ hm, hF (Finset.mem_insert_of_mem h)]
    set g : S → ℝ := fun z => u m + b * ((z : ℝ) - m) - ∑ k ∈ G, a k * max ((k : ℝ) - z) 0
      with hg
    -- left of `k₁` the function `g` is affine
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, ∀ z : S, z ≤ k₁ → g z = A + B * (z : ℝ) := by
      refine ⟨u m - b * m - ∑ k ∈ G, a k * (k : ℝ), b + ∑ k ∈ G, a k, fun z hz => ?_⟩
      have h1 : ∀ k ∈ G, a k * max ((k : ℝ) - z) 0 = a k * (k : ℝ) - a k * z := by
        intro k _
        by_cases hk' : k ∈ insert m F
        · have h2 : (z : ℝ) ≤ k := hz.trans (hkmin k hk')
          rw [max_eq_left (by linarith)]
          ring
        · rw [hsupp k hk']
          ring
      rw [hg]
      dsimp only
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    set α := (g t - u t) / ((k₁ : ℝ) - t) with hα
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.2 (hle t htG htk)) (sub_pos.2 htk).le
    have hαt : α * ((k₁ : ℝ) - t) = g t - u t := div_mul_cancel₀ _ (sub_pos.2 htk).ne'
    have hnew : ∀ z : S, u m + b * ((z : ℝ) - m) -
        ∑ k ∈ G, (a k + if k = k₁ then α else 0) * max ((k : ℝ) - z) 0 =
          g z - α * max ((k₁ : ℝ) - z) 0 := by
      intro z
      have h1 : ∑ k ∈ G, (a k + if k = k₁ then α else 0) * max ((k : ℝ) - z) 0 =
          ∑ k ∈ G, a k * max ((k : ℝ) - z) 0 + α * max ((k₁ : ℝ) - z) 0 := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hkG,
          ↓reduceIte]
      rw [h1, hg]
      ring
    refine ⟨fun k => a k + if k = k₁ then α else 0, t, fun k => ?_, by simp, fun k hk' => ?_,
      fun k hk' => ?_, fun z hz => ?_, fun z hz hzt => ?_⟩
    · refine add_nonneg (ha k) ?_
      split_ifs
      exacts [hα0, le_rfl]
    · rw [Finset.insert_comm] at hk'
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      exacts [le_rfl, (hall k hk').le]
    · rw [Finset.insert_comm, Finset.mem_insert, not_or] at hk'
      dsimp only
      rw [hsupp k hk'.2, ite_eq_right fun e : k = k₁ => hk'.2 (e ▸ hk), add_zero]
    · rw [Finset.insert_comm] at hz
      rw [hnew z]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [max_eq_left (sub_pos.2 htk).le, hαt]
        ring
      · have h1 : (k₁ : ℝ) ≤ z := hkmin z hz
        rw [max_eq_right (by linarith), mul_zero, sub_zero]
        exact heq z hz
    · rw [hnew z]
      have h1 : (z : ℝ) < t := hzt
      rw [max_eq_left (by linarith), hAB z (h1.trans htk).le]
      have h2 := hu z hz t htG k₁ hkG h1 htk
      have h3 : u k₁ = g k₁ := heq k₁ hk
      rw [hAB t htk.le] at hαt
      rw [hAB k₁ le_rfl] at h3
      have h4 : 0 < (k₁ : ℝ) - t := sub_pos.2 htk
      refine le_of_mul_le_mul_right ?_ h4
      have h5 : (A + B * (z : ℝ) - α * ((k₁ : ℝ) - z)) * ((k₁ : ℝ) - t) =
          (A + B * (z : ℝ)) * ((k₁ : ℝ) - t) - (A + B * (t : ℝ) - u t) * ((k₁ : ℝ) - z) := by
        rw [← hαt]
        ring
      rw [h5]
      rw [h3] at h2
      nlinarith [h2]

/-! ### First-order stochastic dominance -/

/-- If the distribution function of `p` is below the one of `q`, then `p` is better for all
functions that are increasing on the prizes in question. -/
theorem EU_le_of_cdf_le {p q : Lottery S} {G : Finset S} (hp : p.weights.support ⊆ G)
    (hq : q.weights.support ⊆ G) {u : S → ℝ} (hu : ∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y)
    (h : ∀ z : S, lotteryCDF p z ≤ lotteryCDF q z) : EU u q ≤ EU u p := by
  obtain ⟨b, c, hb, h1⟩ := exists_step_form hu G (Finset.Subset.refl G)
  have h2 : ∀ r : Lottery S, r.weights.support ⊆ G →
      EU u r = c - ∑ k ∈ G, b k * lotteryCDF r k := by
    intro r hr
    have h3 : EU u r = EU (fun z : S =>
        (-1) * (∑ k ∈ G, b k * (if (z : ℝ) ≤ k then 1 else 0)) + c) r :=
      EU_congr fun z hz => by rw [h1 z (hr hz)]; ring
    rw [h3, EU_affine, EU_sum G b fun (k : S) (z : S) => if (z : ℝ) ≤ k then (1 : ℝ) else 0]
    change -1 * (∑ k ∈ G, b k * lotteryCDF r k) + c = _
    ring
  rw [h2 p hp, h2 q hq]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ G) => mul_le_mul_of_nonneg_left (h k) (hb k)
  linarith

/-- **First-order stochastic dominance by distribution functions** (Strzalecki, p. 50):
`p ≥_FOSD q` iff `F_p(z) ≤ F_q(z)` for all prizes `z`. -/
theorem claim_4_1_fosd_iff (p q : Lottery S) :
    FOSD p q ↔ ∀ z : S, lotteryCDF p z ≤ lotteryCDF q z := by
  classical
  constructor
  · intro h z
    have h1 := h (fun x => (-1) * (if (x : ℝ) ≤ z then 1 else 0) + 0) fun x y hxy => by
      have hxy' : (x : ℝ) ≤ y := hxy
      dsimp only
      split_ifs with h2 h3 h3
      · exact le_rfl
      · norm_num
      · exact absurd (hxy'.trans h3) h2
      · exact le_rfl
    rw [EU_affine, EU_affine] at h1
    change -1 * lotteryCDF q z + 0 ≤ -1 * lotteryCDF p z + 0 at h1
    linarith
  · intro h u hu
    exact EU_le_of_cdf_le (Finset.subset_union_left (s₂ := q.weights.support))
      Finset.subset_union_right (fun x _ y _ hxy => hu hxy) h

/-- First-order stochastic dominance in terms of upper tails (Strzalecki, p. 50): the probability of
getting at least `z` is higher under `p` than under `q`, for any prize `z`. -/
theorem claim_4_1_fosd_tails {p q : Lottery S} (h : FOSD p q) (z : S) :
    EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) q ≤
      EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) p :=
  h _ fun x y hxy => by
    have hxy' : (x : ℝ) ≤ y := hxy
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h2.trans hxy') h3
    · norm_num
    · exact le_rfl

/-- **Upper tails characterize first-order stochastic dominance** (Strzalecki, p. 50, "in other
words"): `p ≥_FOSD q` iff for every prize `z` the probability of getting at least `z` is higher
under `p`. -/
theorem claim_4_1_fosd_tails_iff (p q : Lottery S) :
    FOSD p q ↔ ∀ z : S, EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) q ≤
      EU (fun x : S => if (z : ℝ) ≤ x then 1 else 0) p := by
  classical
  refine ⟨claim_4_1_fosd_tails, fun h => (claim_4_1_fosd_iff p q).2 fun z => ?_⟩
  set G := p.weights.support ∪ q.weights.support with hG
  have hp : p.weights.support ⊆ G := Finset.subset_union_left
  have hq : q.weights.support ⊆ G := Finset.subset_union_right
  by_cases hne : (G.filter fun x : S => (z : ℝ) < x).Nonempty
  · -- the next prize after `z`
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun x : S => x) hne
    have hy' := (Finset.mem_filter.1 hy).2
    have h1 : ∀ r : Lottery S, r.weights.support ⊆ G → lotteryCDF r z =
        (-1) * EU (fun x : S => if (y : ℝ) ≤ x then (1 : ℝ) else 0) r + 1 := by
      intro r hr
      rw [← EU_affine]
      refine EU_congr fun x hx => ?_
      by_cases h2 : (x : ℝ) ≤ z
      · rw [ite_eq_left h2, ite_eq_right (not_le.2 (h2.trans_lt hy'))]
        norm_num
      · have h3 : (y : ℝ) ≤ x := hmin x (Finset.mem_filter.2 ⟨hr hx, not_le.1 h2⟩)
        rw [ite_eq_right h2, ite_eq_left h3]
        norm_num
    rw [h1 p hp, h1 q hq]
    linarith [h y]
  · have h1 : ∀ r : Lottery S, r.weights.support ⊆ G → lotteryCDF r z = 1 := by
      intro r hr
      rw [← EU_const 1 r]
      refine EU_congr fun x hx => ite_eq_left ?_
      by_contra h2
      exact hne ⟨x, Finset.mem_filter.2 ⟨hr hx, not_le.1 h2⟩⟩
    rw [h1 p hp, h1 q hq]

/-! ### The concave order and second-order stochastic dominance -/

/-- If the integrated distribution function of `p` is below the one of `q`, then `p` is better for
all functions that are concave on the prizes in question, provided that the means are equal or that
the function is increasing. -/
theorem EU_le_of_shortfall_le {p q : Lottery S} {G : Finset S} (hp : p.weights.support ⊆ G)
    (hq : q.weights.support ⊆ G) {u : S → ℝ} (hu : ConcaveOnFinset u G)
    (h : ∀ x : S, expectedShortfall p x ≤ expectedShortfall q x)
    (hm : mean p = mean q ∨
      (∀ x ∈ G, ∀ y ∈ G, x ≤ y → u x ≤ u y) ∧ mean q ≤ mean p) : EU u q ≤ EU u p := by
  obtain ⟨m, hmG, hmax⟩ := G.exists_max_image (fun z => z) (p.support_weights_nonempty.mono hp)
  obtain ⟨a, b, ha, hb, h1⟩ := exists_kink_form hu hmG hmax
  have h2 : ∀ r : Lottery S, r.weights.support ⊆ G →
      EU u r = u m + b * (mean r - m) - ∑ k ∈ G, a k * expectedShortfall r k := by
    intro r hr
    have h3 : EU u r = EU (fun z : S => (b * (z : ℝ) + (u m - b * m)) +
        ((-1) * (∑ k ∈ G, a k * max ((k : ℝ) - z) 0) + 0)) r :=
      EU_congr fun z hz => by rw [h1 z (hr hz)]; ring
    rw [h3, EU_add, EU_affine, EU_affine, EU_sum G a fun (k : S) (z : S) => max ((k : ℝ) - z) 0]
    change b * mean r + (u m - b * m) + (-1 * (∑ k ∈ G, a k * expectedShortfall r k) + 0) = _
    ring
  rw [h2 p hp, h2 q hq]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ G) => mul_le_mul_of_nonneg_left (h k) (ha k)
  rcases hm with hm | ⟨hm1, hm2⟩
  · rw [hm]
    linarith
  · have := mul_le_mul_of_nonneg_left hm2 (hb hm1)
    linarith

theorem concaveOnPrizes_shortfall (x : ℝ) :
    ConcaveOnPrizes fun z : S => (-1) * max (x - (z : ℝ)) 0 + 0 := by
  intro y y' m a h0 h1 hm
  have h2 : max (x - (m : ℝ)) 0 ≤ a * max (x - (y : ℝ)) 0 + (1 - a) * max (x - (y' : ℝ)) 0 := by
    have e1 := mul_le_mul_of_nonneg_left (le_max_left (x - (y : ℝ)) 0) h0.le
    have e2 := mul_le_mul_of_nonneg_left (le_max_left (x - (y' : ℝ)) 0) (sub_pos.2 h1).le
    have e3 := mul_nonneg h0.le (le_max_right (x - (y : ℝ)) 0)
    have e4 := mul_nonneg (sub_pos.2 h1).le (le_max_right (x - (y' : ℝ)) 0)
    refine max_le ?_ (by linarith)
    rw [hm]
    linarith
  linarith

theorem monotone_shortfall (x : ℝ) : Monotone fun z : S => (-1) * max (x - (z : ℝ)) 0 + 0 := by
  intro y y' h
  have h1 : (y : ℝ) ≤ y' := h
  have h2 : max (x - (y' : ℝ)) 0 ≤ max (x - (y : ℝ)) 0 := max_le_max_right 0 (by linarith)
  dsimp only
  linarith

/-- For large `x` the expected shortfall is `x` minus the mean. -/
theorem exists_shortfall_eq_mean (p q : Lottery S) : ∃ x : ℝ,
    expectedShortfall p x = x - mean p ∧ expectedShortfall q x = x - mean q := by
  classical
  obtain ⟨m, -, hmax⟩ := (p.weights.support ∪ q.weights.support).exists_max_image (fun z => z)
    (p.support_weights_nonempty.mono Finset.subset_union_left)
  have h1 : ∀ r : Lottery S, r.weights.support ⊆ p.weights.support ∪ q.weights.support →
      expectedShortfall r m = m - mean r := by
    intro r hr
    have h2 : expectedShortfall r m = EU (fun z : S => (-1) * (z : ℝ) + m) r :=
      EU_congr fun z hz => by
        have h3 : (z : ℝ) ≤ m := hmax z (hr hz)
        rw [max_eq_left (by linarith)]
        ring
    rw [h2, EU_affine]
    change -1 * mean r + m = _
    ring
  exact ⟨m, h1 p Finset.subset_union_left, h1 q Finset.subset_union_right⟩

/-- **The concave order implies equal expectations** (Strzalecki, p. 50, "why?"): the functions `z`
and `-z` are both concave. -/
theorem claim_4_1_concave_order_mean {p q : Lottery S} (h : ConcaveOrder p q) :
    mean p = mean q := by
  have hc : ∀ c : ℝ, ConcaveOnPrizes fun z : S => c * (z : ℝ) + 0 := by
    intro c x y m a _ _ hm
    dsimp only
    rw [hm]
    exact le_of_eq (by ring)
  have h1 := h _ (hc 1)
  have h2 := h _ (hc (-1))
  rw [EU_affine, EU_affine] at h1 h2
  change 1 * mean q + 0 ≤ 1 * mean p + 0 at h1
  change -1 * mean q + 0 ≤ -1 * mean p + 0 at h2
  linarith

theorem ConcaveOrder.shortfall_le {p q : Lottery S} (h : ConcaveOrder p q) (x : ℝ) :
    expectedShortfall p x ≤ expectedShortfall q x := by
  have h1 := h _ (concaveOnPrizes_shortfall x)
  rw [EU_affine, EU_affine] at h1
  change -1 * expectedShortfall q x + 0 ≤ -1 * expectedShortfall p x + 0 at h1
  linarith

/-- **The concave order by distribution functions** (Strzalecki, p. 50): for lotteries with the same
mean `p ≥_cv q` iff `∫_{-∞}^x F_p(t) dt ≤ ∫_{-∞}^x F_q(t) dt` for all `x`. -/
theorem claim_4_1_concave_order_iff {p q : Lottery S} (hm : mean p = mean q) :
    ConcaveOrder p q ↔
      ∀ x : ℝ, ∫ t in Set.Iic x, lotteryCDF p t ≤ ∫ t in Set.Iic x, lotteryCDF q t := by
  classical
  simp only [integral_lotteryCDF]
  refine ⟨fun h => h.shortfall_le, fun h u hu => ?_⟩
  exact EU_le_of_shortfall_le (Finset.subset_union_left (s₂ := q.weights.support))
    Finset.subset_union_right (fun _ _ _ _ _ _ h1 h2 => hu.slope h1 h2) (fun x => h x) (Or.inl hm)

/-- **Second-order stochastic dominance by distribution functions** (Strzalecki, p. 50): for any two
lotteries `p ≥_SOSD q` iff `∫_{-∞}^x F_p(t) dt ≤ ∫_{-∞}^x F_q(t) dt` for all `x`. -/
theorem claim_4_1_sosd_iff (p q : Lottery S) :
    SOSD p q ↔ ∀ x : ℝ, ∫ t in Set.Iic x, lotteryCDF p t ≤ ∫ t in Set.Iic x, lotteryCDF q t := by
  classical
  simp only [integral_lotteryCDF]
  constructor
  · intro h x
    have h1 := h _ (monotone_shortfall x) (concaveOnPrizes_shortfall x)
    rw [EU_affine, EU_affine] at h1
    change -1 * expectedShortfall q x + 0 ≤ -1 * expectedShortfall p x + 0 at h1
    linarith
  · intro h u hu hc
    obtain ⟨x, h1, h2⟩ := exists_shortfall_eq_mean p q
    have h3 := h x
    rw [h1, h2] at h3
    exact EU_le_of_shortfall_le (Finset.subset_union_left (s₂ := q.weights.support))
      Finset.subset_union_right (fun _ _ _ _ _ _ h1 h2 => hc.slope h1 h2) (fun x => h x)
      (Or.inr ⟨fun x _ y _ hxy => hu hxy, by linarith⟩)

/-- First-order dominance and the concave order both imply second-order dominance (Strzalecki,
p. 50, from the definitions). -/
theorem claim_4_1_sosd_of {p q : Lottery S} (h : FOSD p q ∨ ConcaveOrder p q) : SOSD p q :=
  fun u hu hc => h.elim (fun h => h u hu) fun h => h u hc

/-- **The three dominance relations are transitive** (Strzalecki, p. 50); they are also
reflexive. -/
theorem claim_4_1_dominance_transitive :
    (∀ p q r : Lottery S, FOSD p q → FOSD q r → FOSD p r) ∧
      (∀ p q r : Lottery S, ConcaveOrder p q → ConcaveOrder q r → ConcaveOrder p r) ∧
      (∀ p q r : Lottery S, SOSD p q → SOSD q r → SOSD p r) ∧
      ∀ p : Lottery S, FOSD p p ∧ ConcaveOrder p p ∧ SOSD p p :=
  ⟨fun _ _ _ h1 h2 u hu => (h2 u hu).trans (h1 u hu),
    fun _ _ _ h1 h2 u hu => (h2 u hu).trans (h1 u hu),
    fun _ _ _ h1 h2 u hu hc => (h2 u hu hc).trans (h1 u hu hc),
    fun _ => ⟨fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl⟩⟩

/-- **The three dominance relations are incomplete** (Strzalecki, p. 50): for prizes in `ℝ` there
are pairs of lotteries that are not ordered. -/
theorem claim_4_1_dominance_incomplete :
    (∃ p q : Lottery (Set.univ : Set ℝ), ¬ FOSD p q ∧ ¬ FOSD q p) ∧
      (∃ p q : Lottery (Set.univ : Set ℝ), ¬ ConcaveOrder p q ∧ ¬ ConcaveOrder q p) ∧
      ∃ p q : Lottery (Set.univ : Set ℝ), ¬ SOSD p q ∧ ¬ SOSD q p := by
  let d : ℝ → Lottery (Set.univ : Set ℝ) := fun x => pointMass ⟨x, trivial⟩
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hh : (h : ℝ) = 1 / 2 := rfl
  have hstep : ∀ c : ℝ,
      Monotone fun z : (Set.univ : Set ℝ) => if c ≤ (z : ℝ) then (1 : ℝ) else 0 := by
    intro c x y hxy
    have hxy' : (x : ℝ) ≤ y := hxy
    dsimp only
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd (h2.trans hxy') h3
    · norm_num
    · exact le_rfl
  refine ⟨⟨d 1, mix h (d 0) (d 2), fun h1 => ?_, fun h1 => ?_⟩, ⟨d 0, d 1, fun h1 => ?_,
    fun h1 => ?_⟩, ⟨d 1, mix h (d 0) (d 10), fun h1 => ?_, fun h1 => ?_⟩⟩
  · have h2 := h1 _ (hstep 2)
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2
  · have h2 := h1 _ (hstep 1)
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2
  · have h2 := claim_4_1_concave_order_mean h1
    rw [mean_pointMass, mean_pointMass] at h2
    norm_num at h2
  · have h2 := claim_4_1_concave_order_mean h1
    rw [mean_pointMass, mean_pointMass] at h2
    norm_num at h2
  · have h2 := h1 (fun z => (z : ℝ)) (fun _ _ h => h) fun x y m a _ _ hm => hm.ge
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2
  · have h2 := h1 _ (monotone_shortfall 1) (concaveOnPrizes_shortfall 1)
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, hh] at h2
    norm_num at h2

/-! ### Strict comparisons -/

/-- If all small perturbations of `u` are weakly better under `p`, then `u` is strictly better,
unless the lotteries are equal. -/
theorem EU_lt_of_perturb {p q : Lottery S} (hpq : p ≠ q) {u : S → ℝ}
    (h : ∀ g : S → ℝ, ∃ e > 0, EU (fun z => u z + e * g z) q ≤ EU (fun z => u z + e * g z) p) :
    EU u q < EU u p := by
  have key : ∀ g : S → ℝ, ∃ e > 0, EU u q + e * EU g q ≤ EU u p + e * EU g p := by
    intro g
    obtain ⟨e, he, h1⟩ := h g
    have h2 : ∀ r : Lottery S, EU (fun z => u z + e * g z) r = EU u r + e * EU g r := by
      intro r
      have h3 := EU_affine g e 0 r
      simp only [add_zero] at h3
      rw [EU_add, h3]
    rw [h2, h2] at h1
    exact ⟨e, he, h1⟩
  have hle : EU u q ≤ EU u p := by
    obtain ⟨e, -, h1⟩ := key fun _ => 0
    rw [EU_const, EU_const] at h1
    linarith
  refine lt_of_le_of_ne hle fun he => hpq (lottery_ext_EU fun g => ?_)
  have h3 : ∀ g : S → ℝ, EU g q ≤ EU g p := by
    intro g
    obtain ⟨e, he', h1⟩ := key g
    rw [he] at h1
    exact le_of_mul_le_mul_left (by linarith) he'
  have h4 := h3 fun z => (-1) * g z + 0
  rw [EU_affine, EU_affine] at h4
  linarith [h3 g]

/-- **A strictly increasing utility strictly prefers a dominating lottery** (used on p. 58). -/
theorem FOSD.EU_lt {p q : Lottery S} (h : FOSD p q) (hpq : p ≠ q) {u : S → ℝ}
    (hu : StrictMono u) : EU u q < EU u p := by
  classical
  refine EU_lt_of_perturb hpq fun g => ?_
  set G := p.weights.support ∪ q.weights.support with hG
  have h1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ x ∈ G, ∀ y ∈ G,
      x ≤ y → u x + e * g x ≤ u y + e * g y := by
    refine (Filter.eventually_all_finset G).2 fun x _ => (Filter.eventually_all_finset G).2
      fun y _ => ?_
    by_cases hxy : x < y
    · have h2 : Filter.Tendsto (fun e : ℝ => u y + e * g y - (u x + e * g x)) (nhds 0)
          (nhds (u y + 0 * g y - (u x + 0 * g x))) :=
        (Continuous.tendsto (by fun_prop) 0)
      have h3 : 0 < u y + 0 * g y - (u x + 0 * g x) := by
        have := hu hxy
        linarith
      exact ((h2.mono_left nhdsWithin_le_nhds).eventually_const_lt h3).mono fun e he _ => by
        linarith
    · refine Filter.Eventually.of_forall fun e hle => ?_
      rw [le_antisymm hle (not_lt.1 hxy)]
  obtain ⟨e, h2, he⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, he, EU_le_of_cdf_le Finset.subset_union_left Finset.subset_union_right h2
    ((claim_4_1_fosd_iff p q).1 h)⟩

/-- Strict concavity on a set of prizes, in the form of slopes. -/
def StrictConcaveOnPrizes (u : S → ℝ) : Prop :=
  ∀ x m y : S, (x : ℝ) < m → (m : ℝ) < y →
    (u y - u m) * ((m : ℝ) - x) < (u m - u x) * ((y : ℝ) - m)

/-- **A strictly concave utility strictly prefers a lottery to a mean-preserving spread** (used on
p. 59). -/
theorem ConcaveOrder.EU_lt {p q : Lottery S} (h : ConcaveOrder p q) (hpq : p ≠ q) {u : S → ℝ}
    (hu : StrictConcaveOnPrizes u) : EU u q < EU u p := by
  classical
  refine EU_lt_of_perturb hpq fun g => ?_
  set G := p.weights.support ∪ q.weights.support with hG
  have h1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), ConcaveOnFinset (fun z => u z + e * g z) G := by
    refine (Filter.eventually_all_finset G).2 fun x _ => (Filter.eventually_all_finset G).2
      fun m _ => (Filter.eventually_all_finset G).2 fun y _ => ?_
    by_cases hxy : (x : ℝ) < m ∧ (m : ℝ) < y
    · have h2 : Filter.Tendsto (fun e : ℝ => (u m + e * g m - (u x + e * g x)) * ((y : ℝ) - m) -
          (u y + e * g y - (u m + e * g m)) * ((m : ℝ) - x)) (nhds 0)
          (nhds ((u m + 0 * g m - (u x + 0 * g x)) * ((y : ℝ) - m) -
            (u y + 0 * g y - (u m + 0 * g m)) * ((m : ℝ) - x))) :=
        (Continuous.tendsto (by fun_prop) 0)
      have h3 : 0 < (u m + 0 * g m - (u x + 0 * g x)) * ((y : ℝ) - m) -
            (u y + 0 * g y - (u m + 0 * g m)) * ((m : ℝ) - x) := by
        have := hu x m y hxy.1 hxy.2
        simp only [zero_mul, add_zero]
        linarith
      exact ((h2.mono_left nhdsWithin_le_nhds).eventually_const_lt h3).mono fun e he _ _ => by
        linarith
    · exact Filter.Eventually.of_forall fun e h4 h5 => absurd ⟨h4, h5⟩ hxy
  obtain ⟨e, h2, he⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, he, EU_le_of_shortfall_le Finset.subset_union_left Finset.subset_union_right h2
    (fun x => h.shortfall_le x) (Or.inl (claim_4_1_concave_order_mean h))⟩

/-- **Mean-preserving spreads exist**: a lottery over two prizes, compared with its mean. -/
theorem claim_4_1_spread_instance {x y m : S} {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (hm : (m : ℝ) = a * x + (1 - a) * y) :
    ConcaveOrder (pointMass m) (mix ⟨a, h0.le, h1.le⟩ (pointMass x) (pointMass y)) := by
  intro u hu
  rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
  exact hu x y m a h0 h1 hm

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constant absolute and constant relative risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.1.5 (p. 51): the two parametric families of
Bernoulli utilities, their invariance (CARA under adding wealth, CRRA under scaling), and the claim
that a higher parameter `θ` means more risk aversion, in the sense of Definition 4.9. CRRA utilities
are used for positive payoffs only.

For a mean-preserving spread `p` of `q` the comparison depends only on the sign of `θ`:
`E_p u_θ ≥ E_q u_θ` iff `θ ≤ 0` (`cara_spread_iff`, `crra_spread_iff`).
-/

namespace Strzalecki.StochasticRisk

variable {S : Set ℝ}

/-- The **CARA** utility with parameter `θ` (Strzalecki, p. 51): `-exp(-θ z)/θ` for `θ ≠ 0` and `z`
for `θ = 0`. -/
noncomputable def cara (θ z : ℝ) : ℝ := if θ = 0 then z else -(Real.exp (-θ * z) / θ)

/-- The **CRRA** utility with parameter `θ` (Strzalecki, p. 51): `(z^(1-θ) - 1)/(1 - θ)` for `θ ≠ 1`
and `ln z` for `θ = 1`. -/
noncomputable def crra (θ z : ℝ) : ℝ :=
  if θ = 1 then Real.log z else (z ^ (1 - θ) - 1) / (1 - θ)

theorem hasDerivAt_cara (θ z : ℝ) : HasDerivAt (cara θ) (Real.exp (-θ * z)) z := by
  by_cases h : θ = 0
  · subst h
    have e : cara 0 = fun z => z := funext fun z => ite_eq_left rfl
    rw [e]
    refine (hasDerivAt_id z).congr_deriv ?_
    simp
  · have e : cara θ = fun z => -(Real.exp (-θ * z) / θ) := funext fun z => ite_eq_right h
    rw [e]
    have h1 := (((hasDerivAt_id z).const_mul (-θ)).exp.div_const θ).neg
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp

theorem hasDerivAt_crra (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (crra θ) (z ^ (-θ)) z := by
  by_cases h : θ = 1
  · subst h
    have e : crra 1 = Real.log := funext fun z => ite_eq_left rfl
    rw [e, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hz.ne'
  · have e : crra θ = fun z => (z ^ (1 - θ) - 1) / (1 - θ) := funext fun z => ite_eq_right h
    rw [e]
    have h0 : 1 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hz.ne')).sub_const 1).div_const
      (1 - θ)
    refine h1.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ h0]
    congr 1
    ring

theorem strictMono_cara (θ : ℝ) : StrictMono (cara θ) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_cara θ) fun _ => Real.exp_pos _

/-! ### Comparing slopes with derivatives -/

/-- For two increasing functions the ratios of the slopes over two adjacent intervals are ordered in
the same way as the ratios of the derivatives. -/
theorem slope_le_of_deriv_ratio {I : Set ℝ} (hI : I.OrdConnected) {u v u' v' : ℝ → ℝ}
    (hu : ∀ z ∈ I, HasDerivAt u (u' z) z) (hv : ∀ z ∈ I, HasDerivAt v (v' z) z)
    (hpos : ∀ z ∈ I, 0 < v' z) {x m y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h1 : x < m) (h2 : m < y) :
    0 < v m - v x ∧ 0 < v y - v m ∧ ∃ s ∈ Set.Ioo x m, ∃ t ∈ Set.Ioo m y,
      u m - u x = u' s / v' s * (v m - v x) ∧ u y - u m = u' t / v' t * (v y - v m) := by
  have hsub1 : Set.Icc x m ⊆ I := fun z hz => hI.out hx hy ⟨hz.1, hz.2.trans h2.le⟩
  have hsub2 : Set.Icc m y ⊆ I := fun z hz => hI.out hx hy ⟨h1.le.trans hz.1, hz.2⟩
  have key : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I → 0 < v b - v a ∧
      ∃ s ∈ Set.Ioo a b, u b - u a = u' s / v' s * (v b - v a) := by
    intro a b hab hsub
    have hs : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans hsub
    obtain ⟨r, hr, e1⟩ := exists_hasDerivAt_eq_slope v v' hab
      (fun z hz => (hv z (hsub hz)).continuousAt.continuousWithinAt) fun z hz => hv z (hs hz)
    have h3 : 0 < v b - v a := by
      have h4 := hpos r (hs hr)
      rw [e1] at h4
      exact (div_pos_iff_of_pos_right (sub_pos.2 hab)).1 h4
    obtain ⟨s, hs', e2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope u u' hab
      (fun z hz => (hu z (hsub hz)).continuousAt.continuousWithinAt) (fun z hz => hu z (hs hz)) v v'
      (fun z hz => (hv z (hsub hz)).continuousAt.continuousWithinAt) fun z hz => hv z (hs hz)
    refine ⟨h3, s, hs', ?_⟩
    have h5 := (hpos s (hs hs')).ne'
    field_simp
    linarith
  obtain ⟨p1, s, hs, e1⟩ := key x m h1 hsub1
  obtain ⟨p2, t, ht, e2⟩ := key m y h2 hsub2
  exact ⟨p1, p2, s, hs, t, ht, e1, e2⟩

/-- **More risk averse by marginal utilities** (used for p. 51): if `u'/v'` is decreasing on an
interval that contains all prizes, then the expected utility preference with `u` is more risk averse
than the one with `v`. -/
theorem moreRiskAverse_of_deriv {I : Set ℝ} (hI : I.OrdConnected) (hS : S ⊆ I) {u v u' v' : ℝ → ℝ}
    (hu : ∀ z ∈ I, HasDerivAt u (u' z) z) (hv : ∀ z ∈ I, HasDerivAt v (v' z) z)
    (hu0 : ∀ z ∈ I, 0 < u' z) (hv0 : ∀ z ∈ I, 0 < v' z)
    (hr : ∀ s ∈ I, ∀ t ∈ I, s < t → u' t / v' t ≤ u' s / v' s) :
    MoreRiskAverse (fun p q : Lottery S => EU (fun z : S => u z) q ≤ EU (fun z : S => u z) p)
      (fun p q : Lottery S => EU (fun z : S => v z) q ≤ EU (fun z : S => v z) p) := by
  have hmono : ∀ f f' : ℝ → ℝ, (∀ z ∈ I, HasDerivAt f (f' z) z) → (∀ z ∈ I, 0 < f' z) →
      ∀ x y : S, (x : ℝ) < y → f x < f y := by
    intro f f' hf hf' x y hxy
    have hsub : Set.Icc (x : ℝ) y ⊆ I := hI.out (hS x.2) (hS y.2)
    obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (fun z hz => (hf z (hsub hz)).continuousAt.continuousWithinAt)
      fun z hz => hf z (hsub (Set.Ioo_subset_Icc_self hz))
    have h4 := hf' r (hsub (Set.Ioo_subset_Icc_self hr))
    rw [e] at h4
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hxy)).1 h4)
  have hinj : ∀ x y : S, v x < v y → (x : ℝ) < y := by
    intro x y h
    by_contra h1
    rcases (not_lt.1 h1).lt_or_eq with h2 | h2
    · exact absurd (hmono v v' hv hv0 y x h2) (not_lt.2 h.le)
    · rw [h2] at h
      exact h.false
  have hch : ∀ z : S, Classical.choose (⟨z, rfl⟩ : v z ∈ Set.range fun z : S => v z) = z := by
    intro z
    have h := Classical.choose_spec (⟨z, rfl⟩ : v z ∈ Set.range fun z : S => v z)
    dsimp only at h
    by_contra hne
    rcases lt_or_gt_of_ne fun h' => hne (Subtype.ext h') with h1 | h1
    · exact (hmono v v' hv hv0 _ _ h1).ne h
    · exact (hmono v v' hv hv0 _ _ h1).ne' h
  refine (proposition_4_10 (u₁ := fun z : S => u z) (u₂ := fun z : S => v z) (fun _ _ => Iff.rfl)
    fun _ _ => Iff.rfl).2 ⟨fun t => u (Classical.choose t.2 : S), ?_, ?_, fun z => ?_⟩
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy
    dsimp only
    rw [hch, hch]
    exact hmono u u' hu hu0 x y (hinj x y hxy)
  · refine concaveOnPrizes_of_slope ?_
    rintro ⟨_, x, rfl⟩ ⟨_, m, rfl⟩ ⟨_, y, rfl⟩ h1 h2
    dsimp only at h1 h2 ⊢
    rw [hch, hch, hch]
    have h3 := hinj x m h1
    have h4 := hinj m y h2
    obtain ⟨p1, p2, s, hs, t, ht, e1, e2⟩ :=
      slope_le_of_deriv_ratio hI hu hv hv0 (hS x.2) (hS y.2) h3 h4
    have h5 := hr s (hI.out (hS x.2) (hS y.2) ⟨hs.1.le, hs.2.le.trans h4.le⟩) t
      (hI.out (hS x.2) (hS y.2) ⟨h3.le.trans ht.1.le, ht.2.le⟩) (hs.2.trans ht.1)
    rw [e1, e2]
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_pos p1 p2).le
    linarith
  · dsimp only
    rw [hch]

/-- Strict concavity by strictly decreasing derivative. -/
theorem strictConcaveOnPrizes_of_deriv {I : Set ℝ} (hI : I.OrdConnected) (hS : S ⊆ I)
    {u u' : ℝ → ℝ} (hu : ∀ z ∈ I, HasDerivAt u (u' z) z)
    (hr : ∀ s ∈ I, ∀ t ∈ I, s < t → u' t < u' s) :
    StrictConcaveOnPrizes fun z : S => u z := by
  intro x m y h1 h2
  obtain ⟨p1, p2, s, hs, t, ht, e1, e2⟩ := slope_le_of_deriv_ratio hI (v := fun z => z)
    (v' := fun _ => 1) hu (fun z _ => hasDerivAt_id z) (fun _ _ => one_pos) (hS x.2) (hS y.2) h1 h2
  have h5 := hr s (hI.out (hS x.2) (hS y.2) ⟨hs.1.le, hs.2.le.trans h2.le⟩) t
    (hI.out (hS x.2) (hS y.2) ⟨h1.le.trans ht.1.le, ht.2.le⟩) (hs.2.trans ht.1)
  dsimp only at p1 p2 e1 e2 ⊢
  rw [e1, e2, div_one, div_one]
  have h6 := mul_lt_mul_of_pos_right h5 (mul_pos p1 p2)
  linarith

/-! ### Higher `θ` means more risk aversion -/

/-- **A higher CARA parameter means more risk aversion** (Strzalecki, p. 51), for any set of
monetary prizes. -/
theorem claim_4_1_cara_more_risk_averse {θ θ' : ℝ} (h : θ ≤ θ') :
    MoreRiskAverse
      (fun p q : Lottery S => EU (fun z : S => cara θ' z) q ≤ EU (fun z : S => cara θ' z) p)
      (fun p q : Lottery S => EU (fun z : S => cara θ z) q ≤ EU (fun z : S => cara θ z) p) := by
  refine moreRiskAverse_of_deriv Set.ordConnected_univ (Set.subset_univ S)
    (fun z _ => hasDerivAt_cara θ' z) (fun z _ => hasDerivAt_cara θ z) (fun _ _ => Real.exp_pos _)
    (fun _ _ => Real.exp_pos _) fun s _ t _ hst => ?_
  rw [← Real.exp_sub, ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hst.le (sub_nonneg.2 h)
  linarith

/-- **A higher CRRA parameter means more risk aversion** (Strzalecki, p. 51), for any set of
positive prizes. -/
theorem claim_4_1_crra_more_risk_averse (hS : S ⊆ Set.Ioi 0) {θ θ' : ℝ} (h : θ ≤ θ') :
    MoreRiskAverse
      (fun p q : Lottery S => EU (fun z : S => crra θ' z) q ≤ EU (fun z : S => crra θ' z) p)
      (fun p q : Lottery S => EU (fun z : S => crra θ z) q ≤ EU (fun z : S => crra θ z) p) := by
  refine moreRiskAverse_of_deriv Set.ordConnected_Ioi hS (fun z hz => hasDerivAt_crra θ' hz)
    (fun z hz => hasDerivAt_crra θ hz) (fun z hz => Real.rpow_pos_of_pos hz _)
    (fun z hz => Real.rpow_pos_of_pos hz _) fun s hs t ht hst => ?_
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  rw [← Real.rpow_sub ht', ← Real.rpow_sub hs']
  exact Real.rpow_le_rpow_of_nonpos hs' hst.le (by linarith)

theorem strictMonoOn_crra (hS : S ⊆ Set.Ioi 0) (θ : ℝ) : StrictMono fun z : S => crra θ z := by
  intro x y hxy
  have hxy' : (x : ℝ) < y := hxy
  have hsub : Set.Icc (x : ℝ) y ⊆ Set.Ioi 0 := fun z hz => lt_of_lt_of_le (hS x.2) hz.1
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope (crra θ) (fun z => z ^ (-θ)) hxy'
    (fun z hz => (hasDerivAt_crra θ (hsub hz)).continuousAt.continuousWithinAt)
    fun z hz => hasDerivAt_crra θ (hsub (Set.Ioo_subset_Icc_self hz))
  have h4 : 0 < r ^ (-θ) := Real.rpow_pos_of_pos (hsub (Set.Ioo_subset_Icc_self hr)) _
  rw [e] at h4
  exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hxy')).1 h4)

/-! ### Invariance -/

theorem EU_map {Z W : Type*} (u : W → ℝ) (f : Z → W) (p : Lottery Z) :
    EU u (p.map f) = EU (fun z => u (f z)) p := by
  change (p.weights.mapDomain f).sum (fun x a => a * u x) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  rfl

/-- **CARA is shift-invariant** (Strzalecki, p. 51): adding the same wealth `w` to all prizes does
not change the ranking of lotteries. -/
theorem claim_4_1_cara_shift (θ w : ℝ) (p q : Lottery ℝ) :
    EU (cara θ) (q.map fun z => z + w) ≤ EU (cara θ) (p.map fun z => z + w) ↔
      EU (cara θ) q ≤ EU (cara θ) p := by
  have h : ∃ c d : ℝ, 0 < c ∧ ∀ z, cara θ (z + w) = c * cara θ z + d := by
    by_cases h : θ = 0
    · exact ⟨1, w, one_pos, fun z => by simp [cara, h]⟩
    · refine ⟨Real.exp (-θ * w), 0, Real.exp_pos _, fun z => ?_⟩
      simp only [cara, h, ↓reduceIte]
      rw [mul_add, Real.exp_add]
      ring
  obtain ⟨c, d, hc, h⟩ := h
  rw [EU_map, EU_map]
  simp only [h]
  rw [EU_affine, EU_affine, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ hc

/-- **CRRA is scale-invariant** (Strzalecki, p. 51): multiplying all prizes by the same positive
number `k` does not change the ranking of lotteries over positive prizes. -/
theorem claim_4_1_crra_scale (θ : ℝ) {k : ℝ} (hk : 0 < k) (p q : Lottery (Set.Ioi (0 : ℝ))) :
    EU (fun z : Set.Ioi (0 : ℝ) => crra θ z)
        (q.map fun z : Set.Ioi (0 : ℝ) => (⟨k * z, mul_pos hk z.2⟩ : Set.Ioi (0 : ℝ))) ≤
      EU (fun z : Set.Ioi (0 : ℝ) => crra θ z)
        (p.map fun z : Set.Ioi (0 : ℝ) => (⟨k * z, mul_pos hk z.2⟩ : Set.Ioi (0 : ℝ))) ↔
      EU (fun z : Set.Ioi (0 : ℝ) => crra θ z) q ≤ EU (fun z : Set.Ioi (0 : ℝ) => crra θ z) p := by
  have h : ∀ z : Set.Ioi (0 : ℝ), crra θ (k * z) = k ^ (1 - θ) * crra θ z + crra θ k := by
    intro z
    have hz : (0 : ℝ) < z := z.2
    by_cases h : θ = 1
    · simp only [crra, h, ↓reduceIte, sub_self, Real.rpow_zero, one_mul]
      rw [Real.log_mul hk.ne' hz.ne', add_comm]
    · have h0 : 1 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      simp only [crra, h, ↓reduceIte]
      rw [Real.mul_rpow hk.le hz.le]
      field_simp
      ring
  rw [EU_map, EU_map]
  simp only [h]
  rw [EU_affine, EU_affine, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hk _)

/-! ### Mean-preserving spreads -/

/-- The comparison of a lottery with a mean-preserving spread, for a utility `f` that is strictly
concave, affine or strictly convex. -/
theorem spread_iff_of_shape {f : S → ℝ} {θ : ℝ} (h1 : 0 < θ → StrictConcaveOnPrizes f)
    (h2 : θ < 0 → StrictConcaveOnPrizes fun z => (-1) * f z + 0)
    (h0 : θ = 0 → ∃ d : ℝ, ∀ z : S, f z = 1 * (z : ℝ) + d) {p q : Lottery S}
    (h : ConcaveOrder q p) (hpq : p ≠ q) : EU f q ≤ EU f p ↔ θ ≤ 0 := by
  constructor
  · intro h3
    by_contra h4
    exact absurd h3 (not_le.2 (h.EU_lt hpq.symm (h1 (not_le.1 h4))))
  · intro h3
    rcases h3.lt_or_eq with h4 | h4
    · have h5 := h.EU_lt hpq.symm (h2 h4)
      rw [EU_affine, EU_affine] at h5
      linarith
    · obtain ⟨d, hd⟩ := h0 h4
      have h5 : ∀ r : Lottery S, EU f r = 1 * mean r + d := fun r => by
        rw [mean, ← EU_affine]
        exact EU_congr fun z _ => hd z
      rw [h5, h5, claim_4_1_concave_order_mean h]

/-- For a mean-preserving spread `p` of `q`, an agent with CARA utility weakly prefers `p` iff
`θ ≤ 0`. -/
theorem cara_spread_iff {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) (θ : ℝ) :
    EU (fun z : S => cara θ z) q ≤ EU (fun z : S => cara θ z) p ↔ θ ≤ 0 := by
  refine spread_iff_of_shape (fun hθ => ?_) (fun hθ => ?_) (fun hθ => ⟨0, fun z => ?_⟩) h hpq
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_univ (Set.subset_univ S)
      (fun z _ => hasDerivAt_cara θ z) fun s _ t _ hst => Real.exp_lt_exp.2 ?_
    have := mul_lt_mul_of_pos_left hst hθ
    linarith
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_univ (Set.subset_univ S)
      (u := fun z => (-1) * cara θ z + 0)
      (fun z _ => ((hasDerivAt_cara θ z).const_mul (-1)).add_const 0) fun s _ t _ hst => ?_
    have h1 : Real.exp (-θ * s) < Real.exp (-θ * t) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hst (neg_pos.2 hθ))
    linarith
  · simp [cara, hθ]

/-- For a mean-preserving spread `p` of `q` with positive prizes, an agent with CRRA utility weakly
prefers `p` iff `θ ≤ 0`. -/
theorem crra_spread_iff (hS : S ⊆ Set.Ioi 0) {p q : Lottery S} (h : ConcaveOrder q p)
    (hpq : p ≠ q) (θ : ℝ) :
    EU (fun z : S => crra θ z) q ≤ EU (fun z : S => crra θ z) p ↔ θ ≤ 0 := by
  refine spread_iff_of_shape (fun hθ => ?_) (fun hθ => ?_) (fun hθ => ⟨-1, fun z => ?_⟩) h hpq
  · exact strictConcaveOnPrizes_of_deriv Set.ordConnected_Ioi hS
      (fun z hz => hasDerivAt_crra θ hz) fun s hs t _ hst =>
        Real.rpow_lt_rpow_of_neg hs hst (neg_neg_of_pos hθ)
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_Ioi hS
      (u := fun z => (-1) * crra θ z + 0)
      (fun z hz => ((hasDerivAt_crra θ hz).const_mul (-1)).add_const 0) fun s hs t _ hst => ?_
    have hs' : 0 < s := hs
    have h1 : s ^ (-θ) < t ^ (-θ) := Real.rpow_lt_rpow hs'.le hst (neg_pos.2 hθ)
    linarith
  · simp only [crra, hθ, zero_ne_one, ↓reduceIte, sub_zero, Real.rpow_one, div_one, one_mul]
    ring

/-- The CARA utility is a measurable function of the parameter. -/
theorem measurable_cara (z : ℝ) : Measurable fun θ => cara θ z := by
  unfold cara
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- The CRRA utility is a measurable function of the parameter. -/
theorem measurable_crra (z : ℝ) : Measurable fun θ => crra θ z := by
  unfold crra
  exact Measurable.ite (measurableSet_singleton 1) measurable_const (by fun_prop)

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility

Strzalecki, *Stochastic Choice Theory*, Sections 4.2-4.3 (pp. 52-55): random expected utility
(Definition 4.12), the axioms Linearity (4.14) and Extremeness (4.15), and the necessity of
Regularity, Linearity and Extremeness, for an arbitrary set `Z` of prizes.

* A random expected utility is a random utility on lotteries that is an expected utility function
  with probability one. Equivalently there is a random Bernoulli utility, or a distribution over
  Bernoulli utilities (`hasREU_iff_bernoulli`, `hasREU_iff_law`). It is automatically proper,
  because a random utility that represents a stochastic choice function has no ties.
* `bernoulliEvent A p` is the event `N(p, A)`, as a set of Bernoulli utilities.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Definition 4.12 -/

/-- **Definition 4.12** (Strzalecki, p. 52): the random utility `U` on lotteries is a **random
expected utility** representation of `ρ`: it represents `ρ`, and with probability one the realized
utility is an expected utility function. That `U` is proper is a consequence
(`RURep.isProper`). -/
structure REURep (P : Measure Ω) (U : Ω → Lottery Z → ℝ) (ρ : SCF (Lottery Z)) : Prop where
  ru : RURep P U ρ
  eu : ∀ᵐ ω ∂P, IsEUFunction (U ω)

/-- **Definition 4.12** (Strzalecki, p. 52): `ρ` has a random expected utility representation, the
book's `ρ ∼ REU`. -/
def HasREU (ρ : SCF (Lottery Z)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → Lottery Z → ℝ), REURep P U ρ

/-- The event `N(p, A)` as a set of Bernoulli utilities: `p` has the largest expected utility in
`A` (Strzalecki, p. 53). -/
def bernoulliEvent (A : Finset (Lottery Z)) (p : Lottery Z) : Set (Z → ℝ) :=
  {u | ∀ q ∈ A, EU u q ≤ EU u p}

/-- Expected utility is a measurable function of the Bernoulli utility. -/
theorem measurable_EU {v : Ω → Z → ℝ} (hv : Measurable v) :
    Measurable fun ω (p : Lottery Z) => EU (v ω) p := by
  refine measurable_pi_iff.2 fun p => ?_
  simp only [EU_eq_support]
  exact Finset.measurable_fun_sum _ fun z _ => (measurable_pi_iff.1 hv z).const_mul _

theorem measurableSet_bernoulliEvent (A : Finset (Lottery Z)) (p : Lottery Z) :
    MeasurableSet (bernoulliEvent A p) :=
  measurableSet_argmaxEvent (measurable_EU measurable_id) A p

/-- The Bernoulli utility of a random expected utility. -/
theorem REURep.bernoulli {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {ρ : SCF (Lottery Z)}
    (h : REURep P U ρ) : Measurable (fun ω z => U ω (pointMass z)) ∧
      ∀ᵐ ω ∂P, U ω = EU fun z => U ω (pointMass z) := by
  refine ⟨measurable_pi_iff.2 fun z => measurable_pi_iff.1 h.ru.measurable _, ?_⟩
  filter_upwards [h.eu] with ω hω
  obtain ⟨u, hu⟩ := hω
  rw [hu]
  congr 1
  funext z
  exact (EU_pointMass u z).symm

/-- A distribution over Bernoulli utilities from a random expected utility. -/
theorem REURep.law {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {ρ : SCF (Lottery Z)}
    (h : REURep P U ρ) : IsProbabilityMeasure (P.map fun ω z => U ω (pointMass z)) ∧
      ∀ A : Finset (Lottery Z), ∀ p ∈ A,
        ρ.P A p = (P.map fun ω z => U ω (pointMass z)).real (bernoulliEvent A p) := by
  have := h.ru.isProb
  refine ⟨inferInstance, fun A p hp => ?_⟩
  rw [map_measureReal_apply h.bernoulli.1 (measurableSet_bernoulliEvent A p), h.ru.prob_eq A p hp]
  refine measureReal_congr ?_
  filter_upwards [h.bernoulli.2] with ω hω
  refine propext ?_
  change (∀ q ∈ A, U ω q ≤ U ω p) ↔
    ∀ q ∈ A, EU (fun z => U ω (pointMass z)) q ≤ EU (fun z => U ω (pointMass z)) p
  rw [← hω]

/-- A distribution over Bernoulli utilities with the right choice probabilities is a random expected
utility. -/
theorem reuRep_of_law {μ : Measure (Z → ℝ)} [IsProbabilityMeasure μ] {ρ : SCF (Lottery Z)}
    (h : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = μ.real (bernoulliEvent A p)) :
    REURep μ (fun u => EU u) ρ :=
  ⟨⟨inferInstance, measurable_EU measurable_id, h⟩, Filter.Eventually.of_forall fun u => ⟨u, rfl⟩⟩

/-- **Random expected utility is a distribution over Bernoulli utilities** (Strzalecki, p. 52): the
law `μ` satisfies `ρ(p, A) = μ(N(p, A))`. -/
theorem hasREU_iff_law (ρ : SCF (Lottery Z)) : HasREU ρ ↔
    ∃ μ : Measure (Z → ℝ), IsProbabilityMeasure μ ∧
      ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = μ.real (bernoulliEvent A p) :=
  ⟨fun ⟨_, _, _, _, h⟩ => ⟨_, h.law⟩,
    fun ⟨μ, _, h2⟩ => ⟨Z → ℝ, inferInstance, μ, fun u => EU u, reuRep_of_law h2⟩⟩

/-- A random expected utility on a probability space in any universe gives `HasREU`. -/
theorem REURep.hasREU {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {ρ : SCF (Lottery Z)}
    (h : REURep P U ρ) : HasREU ρ := (hasREU_iff_law ρ).2 ⟨_, h.law⟩

/-- **Random expected utility is a random Bernoulli utility** (Strzalecki, p. 52). -/
theorem hasREU_iff_bernoulli (ρ : SCF (Lottery Z)) : HasREU ρ ↔
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : Ω → Z → ℝ), Measurable v ∧
      RURep P (fun ω => EU (v ω)) ρ :=
  ⟨fun h => by
    obtain ⟨μ, h1, h2⟩ := (hasREU_iff_law ρ).1 h
    exact ⟨Z → ℝ, inferInstance, μ, fun u => u, measurable_id, (reuRep_of_law h2).ru⟩,
    fun ⟨Ω, m, P, v, _, h⟩ => ⟨Ω, m, P, _, h, Filter.Eventually.of_forall fun ω => ⟨v ω, rfl⟩⟩⟩

/-- **REU is a special case of RU** (Strzalecki, p. 52). -/
theorem HasREU.hasRU {ρ : SCF (Lottery Z)} : HasREU ρ → HasRU ρ :=
  fun ⟨Ω, m, P, U, h⟩ => ⟨Ω, m, P, U, h.ru⟩

/-- **The stochastic choice function of a random Bernoulli utility without ties.** -/
theorem exists_reuRep (P : Measure Ω) [IsProbabilityMeasure P] {v : Ω → Z → ℝ}
    (hv : Measurable v) (h : ∀ p q : Lottery Z, p ≠ q → ∀ᵐ ω ∂P, EU (v ω) p ≠ EU (v ω) q) :
    ∃ ρ : SCF (Lottery Z), REURep P (fun ω => EU (v ω)) ρ :=
  ⟨_, ruRep_scfOfProper P _ (measurable_EU hv) (isProper_iff.2 h),
    Filter.Eventually.of_forall fun ω => ⟨v ω, rfl⟩⟩

/-! ### The events `N(p, A)` and mixtures -/

/-- **The event `N` for a mixture of two menus** (Strzalecki, p. 55): for `a ∈ (0, 1)`,
`N(a p + (1 - a) q, a A + (1 - a) B) = N(p, A) ∩ N(q, B)`. -/
theorem claim_4_3_event_mix {a : unitInterval} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A) (hq : q ∈ B) :
    bernoulliEvent (mixMenus a A B) (mix a p q) = bernoulliEvent A p ∩ bernoulliEvent B q := by
  ext u
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have := h _ (mix_mem_mixMenus a hr hq)
      rw [EU_mix, EU_mix] at this
      exact le_of_mul_le_mul_left (by linarith) h0
    · have := h _ (mix_mem_mixMenus a hp hr)
      rw [EU_mix, EU_mix] at this
      exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1)
  · rintro ⟨h2, h3⟩ r hr
    obtain ⟨p', hp', q', hq', rfl⟩ := mem_mixMenus.1 hr
    rw [EU_mix, EU_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 _ hp') h0.le)
      (mul_le_mul_of_nonneg_left (h3 _ hq') (sub_pos.2 h1).le)

/-- **The event `N` is not changed by mixing with a lottery** (Strzalecki, p. 53):
`N(p, A) = N(a p + (1 - a) r, a A + (1 - a) r)`. -/
theorem claim_4_3_event_linear {a : unitInterval} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    {A : Finset (Lottery Z)} {p : Lottery Z} (hp : p ∈ A) (r : Lottery Z) :
    bernoulliEvent (mixMenus a A {r}) (mix a p r) = bernoulliEvent A p := by
  rw [claim_4_3_event_mix h0 h1 hp (Finset.mem_singleton_self r)]
  refine Set.inter_eq_left.2 fun u _ q hq => ?_
  rw [Finset.mem_singleton.1 hq]

/-- **Mixtures determine joint probabilities** (Strzalecki, p. 55): the probability that `p` is
better than `q` and `p'` is better than `q'` is the probability that `p/2 + p'/2` is chosen from
the menu of the four mixtures. -/
theorem claim_4_3_joint {μ : Measure (Z → ℝ)} {ρ : SCF (Lottery Z)}
    (h : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = μ.real (bernoulliEvent A p))
    [DecidableEq (Lottery Z)] (p q p' q' : Lottery Z) {a : unitInterval} (ha : (a : ℝ) = 1 / 2) :
    ρ.P {mix a p p', mix a p q', mix a q p', mix a q q'} (mix a p p') =
      μ.real {u | EU u q ≤ EU u p ∧ EU u q' ≤ EU u p'} := by
  have e : ({mix a p p', mix a p q', mix a q p', mix a q q'} : Finset (Lottery Z)) =
      mixMenus a {p, q} {p', q'} := by
    ext r
    simp only [mem_mixMenus, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨p, Or.inl rfl, p', Or.inl rfl, rfl⟩, ⟨p, Or.inl rfl, q', Or.inr rfl, rfl⟩,
        ⟨q, Or.inr rfl, p', Or.inl rfl, rfl⟩, ⟨q, Or.inr rfl, q', Or.inr rfl, rfl⟩]
    · rintro ⟨s, rfl | rfl, t, rfl | rfl, rfl⟩ <;> simp
  rw [e, h _ _ (mix_mem_mixMenus a (by simp) (by simp)),
    claim_4_3_event_mix (by rw [ha]; norm_num) (by rw [ha]; norm_num) (by simp) (by simp)]
  congr 1
  ext u
  simp [bernoulliEvent]

/-! ### Linearity and Extremeness -/

/-- **Axiom 4.14, Linearity** (Strzalecki, p. 53): for `a ∈ (0, 1)`, `p ∈ A` and every lottery `r`,
`ρ(p, A) = ρ(a p + (1 - a) r, a A + (1 - a) r)`. -/
def Linearity (ρ : SCF (Lottery Z)) : Prop :=
  ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 → ∀ A : Finset (Lottery Z), ∀ p ∈ A,
    ∀ r : Lottery Z, ρ.P A p = ρ.P (mixMenus a A {r}) (mix a p r)

/-- `p` is an **extreme point** of the menu `A` (Strzalecki, p. 53): an element of `A` that is not a
convex combination of the other lotteries in `A`. -/
def IsExtremeIn (A : Finset (Lottery Z)) (p : Lottery Z) : Prop :=
  p ∈ A ∧ p.weights ∉ convexHull ℝ
    ((fun q : Lottery Z => q.weights) '' {q : Lottery Z | q ∈ A ∧ q ≠ p})

open Classical in
/-- **Axiom 4.15, Extremeness** (Strzalecki, p. 53): `ρ(ext A, A) = 1` for every menu `A`. -/
def Extremeness (ρ : SCF (Lottery Z)) : Prop :=
  ∀ A : Finset (Lottery Z), A.Nonempty → ∑ p ∈ A with IsExtremeIn A p, ρ.P A p = 1

/-- Extremeness means that lotteries that are not extreme points are never chosen. -/
theorem extremeness_iff (ρ : SCF (Lottery Z)) :
    Extremeness ρ ↔ ∀ A : Finset (Lottery Z), ∀ p ∈ A, ¬ IsExtremeIn A p → ρ.P A p = 0 := by
  classical
  constructor
  · intro h A p hp hne
    have h1 := h A ⟨p, hp⟩
    have h2 := Finset.sum_filter_add_sum_filter_not A (IsExtremeIn A) (ρ.P A)
    rw [ρ.sum_eq_one A ⟨p, hp⟩] at h2
    have h3 : ∑ p ∈ A with ¬ IsExtremeIn A p, ρ.P A p = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => ρ.nonneg A q).1 h3 p
      (Finset.mem_filter.2 ⟨hp, hne⟩)
  · intro h A hA
    rw [Finset.sum_filter_of_ne, ρ.sum_eq_one A hA]
    intro p hp hne
    by_contra h'
    exact hne (h A p hp h')

/-- Expected utility as a linear functional of the probabilities. -/
theorem EU_eq_linear (u : Z → ℝ) (p : Lottery Z) :
    EU u p = Finsupp.linearCombination ℝ u p.weights := rfl

/-- A lottery that is strictly better than all others is an extreme point. -/
theorem isExtremeIn_of_strict {A : Finset (Lottery Z)} {p : Lottery Z} (hp : p ∈ A) {u : Z → ℝ}
    (h : ∀ q ∈ A, q ≠ p → EU u q < EU u p) : IsExtremeIn A p := by
  refine ⟨hp, fun hc => ?_⟩
  have h1 : convexHull ℝ ((fun q : Lottery Z => q.weights) '' {q : Lottery Z | q ∈ A ∧ q ≠ p}) ⊆
      {w | Finsupp.linearCombination ℝ u w < EU u p} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (Finsupp.linearCombination ℝ u).isLinear _)
    rintro _ ⟨q, hq, rfl⟩
    exact h q hq.1 hq.2
  exact lt_irrefl (EU u p) (h1 hc)

variable {P : Measure Ω} {U : Ω → Lottery Z → ℝ} {ρ : SCF (Lottery Z)}

/-- **Regularity is necessary** (Strzalecki, pp. 53, 55). -/
theorem REURep.regularity (h : REURep P U ρ) : Regularity ρ := by
  have := h.ru.isProb
  intro A B hAB p hp
  rw [h.ru.prob_eq A p hp, h.ru.prob_eq B p (hAB hp)]
  exact measureReal_mono fun ω hω q hq => hω q (hAB hq)

/-- **Linearity is necessary** (Strzalecki, p. 53). -/
theorem REURep.linearity (h : REURep P U ρ) : Linearity ρ := by
  intro a h0 h1 A p hp r
  rw [h.law.2 A p hp, h.law.2 _ _ (mix_mem_mixMenus a hp (Finset.mem_singleton_self r)),
    claim_4_3_event_linear h0 h1 hp r]

/-- **Extremeness is necessary** (Strzalecki, p. 53): it is a consequence of the linearity of the
vNM utility and of the absence of ties. -/
theorem REURep.extremeness (h : REURep P U ρ) : Extremeness ρ := by
  refine (extremeness_iff ρ).2 fun A p hp hne => ?_
  rw [h.ru.prob_eq A p hp, h.ru.isProper.real_argmaxEvent hp, measureReal_def,
    ENNReal.toReal_eq_zero_iff]
  refine Or.inl (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h.bernoulli.2] with ω hω hmem
  refine hne (isExtremeIn_of_strict hp (u := fun z => U ω (pointMass z)) fun q hq hqp => ?_)
  rw [← hω]
  exact hmem q hq hqp

/-- **Every single preference has probability zero** (Strzalecki, p. 55): with three or more prizes,
a random expected utility that represents a stochastic choice function agrees with any given
preference `R` with probability zero. -/
theorem claim_4_3_null_preference (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z)
    (h : REURep P U ρ) (R : Lottery Z → Lottery Z → Prop) : ∀ᵐ ω ∂P, ¬ RepresentsPref (U ω) R := by
  by_cases hR : HasEURep R
  · obtain ⟨u, hu⟩ := hR
    obtain ⟨p, q, hpq, he⟩ := claim_4_3_indifference h3 u
    filter_upwards [isProper_iff.1 h.ru.isProper p q hpq] with ω hω hr
    exact hω (le_antisymm ((hr q p).1 ((hu q p).2 he.le)) ((hr p q).1 ((hu p q).2 he.ge)))
  · filter_upwards [h.eu] with ω hω hr
    obtain ⟨u, hu⟩ := hω
    exact hR ⟨u, hu ▸ hr⟩

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lotteries over a finite set of prizes

Strzalecki, *Stochastic Choice Theory*, Sections 4.3-4.4 (pp. 53, 56): the continuity axioms, which
need a topology on lotteries, and the translation between the axioms of this chapter and those of
Chambers and Echenique, *Revealed Preference Theory*, Section 7.3.

* `ProbVector Z` is the set of probability vectors, a subset of `Z → ℝ` with its usual topology;
  `lotteryEquiv` identifies it with the set of lotteries, and `ceRule ρ` is the stochastic choice
  function on probability vectors that corresponds to `ρ`.
* `menuLaw ρ A` is `ρ(·, A)` as a Borel probability measure on probability vectors.
* `Continuity` (Axiom 4.16) is continuity from menus with the Hausdorff metric to probability
  measures with the topology of weak convergence. `MixtureContinuity` is Axiom 4.18.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} [Fintype Z]

/-! ### Probability vectors -/

/-- Probability vectors on the finite set `Z`, with the topology of `Z → ℝ`. -/
abbrev ProbVector (Z : Type*) [Fintype Z] : Type _ := CE.StochasticChoice.Lottery Z

/-- Lotteries over a finite set are the same as probability vectors. -/
noncomputable def lotteryEquiv : Lottery Z ≃ ProbVector Z where
  toFun p := ⟨fun z => p.weights z, p.weights_nonneg,
    weights_sum_eq_one (Finset.subset_univ p.weights.support)⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm x.1, fun z => x.2.1 z, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact x.2.2⟩
  left_inv p := lottery_ext fun _ => rfl
  right_inv x := Subtype.ext rfl

theorem lotteryEquiv_apply (p : Lottery Z) (z : Z) : (lotteryEquiv p).1 z = p.weights z := rfl

theorem lotteryEquiv_mix (a : unitInterval) (p q : Lottery Z) :
    lotteryEquiv (mix a p q) = CE.StochasticChoice.mix a (lotteryEquiv p) (lotteryEquiv q) := by
  refine Subtype.ext (funext fun z => ?_)
  rw [CE.StochasticChoice.mix_apply, lotteryEquiv_apply, mix_weights, lotteryEquiv_apply,
    lotteryEquiv_apply]

open Matrix in
theorem EU_eq_dot (u : Z → ℝ) (p : Lottery Z) : EU u p = u ⬝ᵥ (lotteryEquiv p).1 := by
  rw [EU_eq_fintype]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- The menu of probability vectors that corresponds to a menu of lotteries. -/
noncomputable def vecMenu (A : Finset (Lottery Z)) : Finset (ProbVector Z) :=
  A.map lotteryEquiv.toEmbedding

theorem mem_vecMenu {A : Finset (Lottery Z)} {p : Lottery Z} :
    lotteryEquiv p ∈ vecMenu A ↔ p ∈ A :=
  Finset.mem_map' lotteryEquiv.toEmbedding

theorem mem_vecMenu_iff {A : Finset (Lottery Z)} {x : ProbVector Z} :
    x ∈ vecMenu A ↔ lotteryEquiv.symm x ∈ A := by
  rw [← mem_vecMenu, Equiv.apply_symm_apply]

theorem exists_vecMenu (B : Finset (ProbVector Z)) : ∃ A, vecMenu A = B :=
  ⟨B.map lotteryEquiv.symm.toEmbedding, by ext x; simp [mem_vecMenu_iff]⟩

theorem vecMenu_nonempty {A : Finset (Lottery Z)} : (vecMenu A).Nonempty ↔ A.Nonempty :=
  Finset.map_nonempty

theorem sum_vecMenu (A : Finset (Lottery Z)) (f : ProbVector Z → ℝ) :
    ∑ x ∈ vecMenu A, f x = ∑ p ∈ A, f (lotteryEquiv p) := Finset.sum_map _ _ _

theorem vecMenu_mix (a : unitInterval) (A B : Finset (Lottery Z)) :
    vecMenu (mixMenus a A B) = CE.StochasticChoice.mixSet a (vecMenu A) (vecMenu B) := by
  ext x
  obtain ⟨r, rfl⟩ := lotteryEquiv.surjective x
  rw [mem_vecMenu, mem_mixMenus, CE.StochasticChoice.mem_mixSet]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨_, mem_vecMenu.2 hp, _, mem_vecMenu.2 hq, (lotteryEquiv_mix a p q).symm⟩
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
    rw [← lotteryEquiv_mix] at h
    exact ⟨p, mem_vecMenu.1 hx, q, mem_vecMenu.1 hy, lotteryEquiv.injective h⟩

theorem vecMenu_singleton (r : Lottery Z) : vecMenu {r} = {lotteryEquiv r} :=
  Finset.map_singleton _ _

/-- The stochastic choice function on probability vectors that corresponds to `ρ`. -/
noncomputable def ceRule (ρ : SCF (Lottery Z)) : SCF (ProbVector Z) where
  P A x := ρ.P (A.map lotteryEquiv.symm.toEmbedding) (lotteryEquiv.symm x)
  nonneg _ _ := ρ.nonneg _ _
  eq_zero A x hx := ρ.eq_zero _ _ fun h => hx ((Finset.mem_map' _).1 h)
  sum_eq_one A hA := by
    rw [← ρ.sum_eq_one _ (Finset.map_nonempty.2 hA), Finset.sum_map]
    rfl

theorem ceRule_vecMenu (ρ : SCF (Lottery Z)) (A : Finset (Lottery Z)) (p : Lottery Z) :
    (ceRule ρ).P (vecMenu A) (lotteryEquiv p) = ρ.P A p := by
  change ρ.P ((A.map _).map _) (lotteryEquiv.symm (lotteryEquiv p)) = ρ.P A p
  rw [Equiv.symm_apply_apply, Finset.map_map]
  congr 1
  ext q
  simp

theorem bernoulliEvent_eq (A : Finset (Lottery Z)) (p : Lottery Z) :
    bernoulliEvent A p = CE.StochasticChoice.optSet (vecMenu A) (lotteryEquiv p) := by
  ext u
  constructor
  · intro h x hx
    obtain ⟨q, rfl⟩ := lotteryEquiv.surjective x
    rw [← EU_eq_dot, ← EU_eq_dot]
    exact h q (mem_vecMenu.1 hx)
  · intro h q hq
    rw [EU_eq_dot, EU_eq_dot]
    exact h _ (mem_vecMenu.2 hq)

/-! ### Translation of the axioms -/

theorem regular_ceRule (ρ : SCF (Lottery Z)) : (ceRule ρ).Regular ↔ Regularity ρ := by
  constructor
  · intro h A B hAB p hp
    rw [← ceRule_vecMenu, ← ceRule_vecMenu]
    exact h _ _ (Finset.map_subset_map.2 hAB) _ (mem_vecMenu.2 hp)
  · intro h A B hAB x hx
    exact h _ _ (Finset.map_subset_map.2 hAB) _ ((Finset.mem_map' _).2 hx)

theorem linearRule_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.LinearRule (ceRule ρ) ↔ Linearity ρ := by
  constructor
  · intro h a h0 h1 A p hp r
    have := h a h0 h1 (vecMenu A) _ (mem_vecMenu.2 hp) (lotteryEquiv r)
    rw [← vecMenu_singleton, ← vecMenu_mix, ← lotteryEquiv_mix, ceRule_vecMenu,
      ceRule_vecMenu] at this
    exact this.symm
  · intro h a h0 h1 B x hx y
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    obtain ⟨r, rfl⟩ := lotteryEquiv.surjective y
    rw [← vecMenu_singleton, ← vecMenu_mix, ← lotteryEquiv_mix, ceRule_vecMenu, ceRule_vecMenu]
    exact (h a h0 h1 A p (mem_vecMenu.1 hx) r).symm

/-- The extreme points of a menu are the elements of the menu that are extreme points of its convex
hull. -/
theorem isExtremeIn_iff {A : Finset (Lottery Z)} {p : Lottery Z} (hp : p ∈ A) :
    IsExtremeIn A p ↔
      (lotteryEquiv p).1 ∈ (CE.StochasticChoice.hull (vecMenu A)).extremePoints ℝ := by
  classical
  let T : Set (Lottery Z) := {q | q ∈ A ∧ q ≠ p}
  let f : (Z →₀ ℝ) →ₗ[ℝ] (Z → ℝ) := (Finsupp.linearEquivFunOnFinite ℝ ℝ Z).toLinearMap
  have hf : Function.Injective f := (Finsupp.linearEquivFunOnFinite ℝ ℝ Z).injective
  have h1 : p.weights ∈ convexHull ℝ ((fun q : Lottery Z => q.weights) '' T) ↔
      (lotteryEquiv p).1 ∈ convexHull ℝ ((fun q : Lottery Z => (lotteryEquiv q).1) '' T) := by
    have e : (fun q : Lottery Z => (lotteryEquiv q).1) '' T =
        f '' ((fun q : Lottery Z => q.weights) '' T) := by
      rw [Set.image_image]
      rfl
    rw [e, ← f.image_convexHull]
    exact (hf.mem_set_image (a := p.weights)).symm
  change (p ∈ A ∧ p.weights ∉ _) ↔ _
  rw [h1]
  constructor
  · rintro ⟨-, h⟩
    have hfin : T.Finite := (Finset.finite_toSet A).subset fun q hq => hq.1
    obtain ⟨g, c, h2, h3⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((hfin.image _).isClosed_convexHull ℝ) h
    refine CE.StochasticChoice.extreme_of_mem_cell (mem_vecMenu.2 hp)
      (u := fun z => g (Pi.single z 1)) ?_
    have hg : ∀ x : ProbVector Z, dotProduct (fun z => g (Pi.single z 1)) x.1 = g x.1 := by
      intro x
      conv_rhs => rw [← Finset.univ_sum_single x.1, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : (Pi.single z (x.1 z) : Z → ℝ) = x.1 z • Pi.single z 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    intro y hy hne
    obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
    rw [hg, hg]
    exact (h2 _ (subset_convexHull ℝ _
      ⟨q, ⟨mem_vecMenu.1 hy, fun e => hne (by rw [e])⟩, rfl⟩)).trans h3
  · intro h
    refine ⟨hp, fun hc => ?_⟩
    rw [CE.StochasticChoice.hull,
      (convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at h
    refine h.2 (convexHull_mono ?_ hc)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨subset_convexHull ℝ _ ⟨_, mem_vecMenu.2 hq.1, rfl⟩,
      fun e => hq.2 (lotteryEquiv.injective (Subtype.ext e))⟩

theorem extremeRule_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.ExtremeRule (ceRule ρ) ↔ Extremeness ρ := by
  rw [extremeness_iff]
  constructor
  · intro h A p hp hne
    rw [← ceRule_vecMenu]
    exact h.eq_zero (mem_vecMenu.2 hp) fun h' => hne ((isExtremeIn_iff hp).2 h')
  · intro h
    refine CE.StochasticChoice.extremeRule_of_eq_zero fun B x hx hne => ?_
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    rw [ceRule_vecMenu]
    exact h A p (mem_vecMenu.1 hx) fun h' => hne ((isExtremeIn_iff (mem_vecMenu.1 hx)).1 h')

/-! ### Continuity -/

/-- The choice frequencies `ρ(·, A)` as a Borel measure on probability vectors (Strzalecki,
p. 53). -/
noncomputable def menuMeasure (ρ : SCF (Lottery Z)) (A : Finset (Lottery Z)) :
    Measure (ProbVector Z) :=
  ∑ p ∈ A, ENNReal.ofReal (ρ.P A p) • Measure.dirac (lotteryEquiv p)

theorem isProbabilityMeasure_menuMeasure (ρ : SCF (Lottery Z)) {A : Finset (Lottery Z)}
    (hA : A.Nonempty) : IsProbabilityMeasure (menuMeasure ρ A) := by
  refine ⟨?_⟩
  rw [menuMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => ρ.nonneg A p, ρ.sum_eq_one A hA, ENNReal.ofReal_one]

/-- The choice frequencies `ρ(·, A)` as an element of the space of Borel probability measures on
probability vectors, with the topology of weak convergence (Strzalecki, p. 53). -/
noncomputable def menuLaw (ρ : SCF (Lottery Z)) (A : Menu (Lottery Z)) :
    ProbabilityMeasure (ProbVector Z) :=
  ⟨menuMeasure ρ A.1, isProbabilityMeasure_menuMeasure ρ A.2⟩

theorem integral_menuLaw (ρ : SCF (Lottery Z)) (A : Menu (Lottery Z)) (f : ProbVector Z → ℝ) :
    ∫ x, f x ∂(menuLaw ρ A : Measure (ProbVector Z)) =
      CE.StochasticChoice.expect (ceRule ρ) (vecMenu A.1) f := by
  change ∫ x, f x ∂(menuMeasure ρ A.1) = _
  rw [menuMeasure, integral_finsetSum_measure fun p _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
    CE.StochasticChoice.expect, sum_vecMenu]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac, ceRule_vecMenu, ENNReal.toReal_ofReal (ρ.nonneg _ _),
    smul_eq_mul]

/-- The Hausdorff distance between two menus of lotteries (Strzalecki, p. 53). -/
noncomputable def menuDist (A B : Finset (Lottery Z)) : ℝ :=
  Metric.hausdorffDist (vecMenu A : Set (ProbVector Z)) (vecMenu B : Set (ProbVector Z))

/-- **Axiom 4.16, Continuity** (Strzalecki, p. 53): the function `A ↦ ρ(·, A)`, from menus with the
Hausdorff metric to Borel probability measures with the topology of weak convergence, is
continuous. -/
def Continuity (ρ : SCF (Lottery Z)) : Prop :=
  ∀ A : Menu (Lottery Z), Filter.Tendsto (menuLaw ρ)
    (Filter.comap (fun B : Menu (Lottery Z) => menuDist A.1 B.1) (nhds 0)) (nhds (menuLaw ρ A))

/-- **Axiom 4.18, Mixture Continuity** (Strzalecki, p. 56): for all menus `A` and `B`, the function
`a ↦ ρ(·, a A + (1 - a) B)` is continuous on `[0, 1]`. -/
def MixtureContinuity (ρ : SCF (Lottery Z)) : Prop :=
  ∀ A B : Menu (Lottery Z), Continuous fun a : unitInterval =>
    menuLaw ρ ⟨mixMenus a A.1 B.1, mixMenus_nonempty a A.2 B.2⟩

theorem compactSpace_probVector : CompactSpace (ProbVector Z) := by
  have hI : IsCompact (Set.Icc (0 : Z → ℝ) 1) := isCompact_Icc
  refine isCompact_iff_compactSpace.1 (hI.of_isClosed_subset ?_ fun x hx => ⟨hx.1, fun z => ?_⟩)
  · refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    change IsClosed {x : Z → ℝ | ∀ i, 0 ≤ x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · rw [Pi.one_apply, ← hx.2]
    exact Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ z)

theorem menuDist_nonneg (A B : Finset (Lottery Z)) : 0 ≤ menuDist A B :=
  Metric.hausdorffDist_nonneg

/-- Weak convergence of choice frequencies is convergence of the expected values of continuous
functions. -/
theorem tendsto_menuLaw_iff {ι : Type*} {F : Filter ι} (ρ : SCF (Lottery Z))
    {B : ι → Menu (Lottery Z)} {A : Menu (Lottery Z)} :
    Filter.Tendsto (fun i => menuLaw ρ (B i)) F (nhds (menuLaw ρ A)) ↔
      ∀ f : ProbVector Z → ℝ, Continuous f → Filter.Tendsto
        (fun i => CE.StochasticChoice.expect (ceRule ρ) (vecMenu (B i).1) f) F
        (nhds (CE.StochasticChoice.expect (ceRule ρ) (vecMenu A.1) f)) := by
  have := compactSpace_probVector (Z := Z)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [integral_menuLaw]
  exact ⟨fun h f hf => h (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩),
    fun h f => h f f.continuous⟩

theorem setContinuous_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.SetContinuous (ceRule ρ) ↔ Continuity ρ := by
  constructor
  · intro h A
    rw [tendsto_menuLaw_iff]
    intro f hf
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := h _ (vecMenu_nonempty.2 A.2) f hf ε hε
    have hev : ∀ᶠ t : ℝ in nhds 0, t < δ := eventually_lt_nhds hδ
    filter_upwards [Filter.tendsto_comap.eventually hev] with B hB
    have hfin : Metric.hausdorffEDist (vecMenu A.1 : Set (ProbVector Z)) (vecMenu B.1) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (vecMenu_nonempty.2 A.2)
        (vecMenu_nonempty.2 B.2) (Finset.finite_toSet _).isBounded (Finset.finite_toSet _).isBounded
    refine hd _ (vecMenu_nonempty.2 B.2) (fun a ha => ?_) fun b hb => ?_
    · exact Metric.exists_dist_lt_of_hausdorffDist_lt ha hB hfin
    · obtain ⟨a, ha, h'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hB hfin
      exact ⟨a, ha, h'⟩
  · intro h B hB f hf ε hε
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    have h1 := (tendsto_menuLaw_iff ρ).1 (h ⟨A, vecMenu_nonempty.1 hB⟩) f hf
    have h2 := (Metric.tendsto_nhds.1 h1) ε hε
    rw [Filter.eventually_comap] at h2
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨δ / 2, half_pos hδ, fun D hD h4 h5 => ?_⟩
    obtain ⟨B, rfl⟩ := exists_vecMenu D
    refine h3 (y := menuDist A B) ?_ ⟨B, vecMenu_nonempty.1 hD⟩ rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (menuDist_nonneg A B)]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hδ).le (fun x hx => ?_)
      fun y hy => ?_) (half_lt_self hδ)
    · obtain ⟨b, hb, h6⟩ := h4 x hx
      exact ⟨b, hb, h6.le⟩
    · obtain ⟨a, ha, h6⟩ := h5 y hy
      exact ⟨a, ha, by rw [dist_comm]; exact h6.le⟩

theorem mixtureContinuous_ceRule (ρ : SCF (Lottery Z)) :
    CE.StochasticChoice.MixtureContinuous (ceRule ρ) ↔ MixtureContinuity ρ := by
  constructor
  · intro h A B
    refine continuous_iff_continuousAt.2 fun t => (tendsto_menuLaw_iff ρ).2 fun f hf => ?_
    simp only [vecMenu_mix]
    exact (h _ _ (vecMenu_nonempty.2 A.2) (vecMenu_nonempty.2 B.2) f hf).continuousAt
  · intro h A' B' hA hB f hf
    obtain ⟨A, rfl⟩ := exists_vecMenu A'
    obtain ⟨B, rfl⟩ := exists_vecMenu B'
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := (tendsto_menuLaw_iff ρ).1 (continuous_iff_continuousAt.1
      (h ⟨A, vecMenu_nonempty.1 hA⟩ ⟨B, vecMenu_nonempty.1 hB⟩) t) f hf
    simp only [vecMenu_mix] at h1
    exact h1

/-- Continuity implies Mixture Continuity (Strzalecki, p. 56: Axiom 4.18 relaxes Axiom 4.16). -/
theorem claim_4_4_continuity_implies (ρ : SCF (Lottery Z)) (h : Continuity ρ) :
    MixtureContinuity ρ :=
  (mixtureContinuous_ceRule ρ).1 ((setContinuous_ceRule ρ).2 h).mixtureContinuous

/-! ### Laws with a density -/

/-- **A smooth distribution over Bernoulli utilities has no ties** (Strzalecki, p. 55): for finite
`Z`, every probability measure on `Z → ℝ` that is absolutely continuous with respect to Lebesgue
measure is the law of a random expected utility. -/
theorem claim_4_3_smooth_law {μ : Measure (Z → ℝ)} [IsProbabilityMeasure μ] (h : μ ≪ volume) :
    ∃ ρ : SCF (Lottery Z), REURep μ (fun u => EU u) ρ := by
  refine exists_reuRep μ (v := fun u => u) measurable_id fun p q hpq => ?_
  refine h.ae_le ?_
  have := CE.StochasticChoice.volume_indifference (fun e => hpq (lotteryEquiv.injective e))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with u hu he
  refine hu ?_
  rw [EU_eq_dot, EU_eq_dot] at he
  exact he

omit [Fintype Z] in
/-- **Random expected utility exists** (Strzalecki, p. 55), for every finite set of prizes, and it
can choose every extreme point of every menu with positive probability: draw the Bernoulli utility
uniformly from the unit cube. -/
theorem claim_4_3_reu_exists [Finite Z] : ∃ ρ : SCF (Lottery Z), HasREU ρ ∧
    ∀ A : Finset (Lottery Z), ∀ p, IsExtremeIn A p → 0 < ρ.P A p := by
  have := Fintype.ofFinite Z
  have h1 : IsProbabilityMeasure ((volume : Measure (Z → ℝ)).restrict (Set.Icc 0 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp
  obtain ⟨C, -, hC⟩ := CE.StochasticChoice.claim_7_3_uniform_instance Z
  obtain ⟨ρ, h⟩ := claim_4_3_smooth_law (μ := (volume : Measure (Z → ℝ)).restrict (Set.Icc 0 1))
    Measure.restrict_le_self.absolutelyContinuous
  refine ⟨ρ, h.hasREU, fun A p hp => ?_⟩
  obtain ⟨h2, h3⟩ := hC (vecMenu A) _ (mem_vecMenu.2 hp.1)
  have h4 := h3 ((isExtremeIn_iff hp.1).1 hp)
  rw [h2] at h4
  rw [h.ru.prob_eq A p hp.1, measureReal_def]
  change 0 < (((volume : Measure (Z → ℝ)).restrict (Set.Icc 0 1)) (bernoulliEvent A p)).toReal
  rwa [Measure.restrict_apply (measurableSet_bernoulliEvent A p), bernoulliEvent_eq]

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The theorem of Gul and Pesendorfer

Strzalecki, *Stochastic Choice Theory*, Theorem 4.17 (p. 55): for a finite set of prizes the axioms
Regularity, Linearity, Extremeness and Continuity characterize random expected utility, and the
distribution over normalized Bernoulli utilities is unique on the Borel σ-algebra.

* `normalizedUtilities z₀` is the book's set of twice-normalized Bernoulli utilities.
* `measurable_of_events`: a random normalized Bernoulli utility is Borel measurable as soon as all
  events `N(p, A)` are measurable. Hence these events, which are closed under intersections by
  mixing, generate the Borel σ-algebra.
* With a single prize there is no normalized utility, and the uniqueness part of the theorem does
  not apply (`theorem_4_17_single_prize`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} [Fintype Z]

/-! ### Normalized Bernoulli utilities -/

/-- The **twice-normalized Bernoulli utilities** (Strzalecki, p. 55):
`{u : Z → ℝ | u(z₀) = 0, ∑ z, u(z)² = 1}`. -/
def normalizedUtilities (z₀ : Z) : Set (Z → ℝ) := {u | u z₀ = 0 ∧ ∑ z, u z ^ 2 = 1}

theorem measurableSet_normalizedUtilities (z₀ : Z) : MeasurableSet (normalizedUtilities z₀) :=
  (measurableSet_eq_fun (measurable_pi_apply z₀) measurable_const).inter
    (measurableSet_eq_fun (Finset.measurable_fun_sum _ fun z _ =>
      (measurable_pi_apply z).pow_const 2) measurable_const)

/-- The normalization of a Bernoulli utility: subtract the utility of `z₀` and divide by the
Euclidean norm. Constant utilities become zero. -/
noncomputable def normalizeUtility (z₀ : Z) (u : Z → ℝ) : Z → ℝ :=
  fun z => (√(∑ x, (u x - u z₀) ^ 2))⁻¹ * (u z - u z₀)

theorem normalizeUtility_base (z₀ : Z) (u : Z → ℝ) : normalizeUtility z₀ u z₀ = 0 := by
  simp [normalizeUtility]

theorem sum_sq_eq_zero_iff {z₀ : Z} {u : Z → ℝ} :
    ∑ x, (u x - u z₀) ^ 2 = 0 ↔ ∀ x, u x = u z₀ := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _]
  simp [sub_eq_zero]

theorem normalizeUtility_sum_sq (z₀ : Z) (u : Z → ℝ) (h : ¬ ∀ x, u x = u z₀) :
    ∑ z, normalizeUtility z₀ u z ^ 2 = 1 := by
  have h0 : 0 ≤ ∑ x, (u x - u z₀) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h1 : ∑ x, (u x - u z₀) ^ 2 ≠ 0 := fun e => h (sum_sq_eq_zero_iff.1 e)
  simp only [normalizeUtility, mul_pow, ← Finset.mul_sum]
  rw [inv_pow, Real.sq_sqrt h0, inv_mul_cancel₀ h1]

theorem normalizeUtility_sum_sq_or (z₀ : Z) (u : Z → ℝ) :
    ∑ z, normalizeUtility z₀ u z ^ 2 = 0 ∨ ∑ z, normalizeUtility z₀ u z ^ 2 = 1 := by
  by_cases h : ∀ x, u x = u z₀
  · left
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [normalizeUtility, h z]
  · exact Or.inr (normalizeUtility_sum_sq z₀ u h)

/-- Normalization does not change choices. -/
theorem normalizeUtility_mem (z₀ : Z) (u : Z → ℝ) (A : Finset (Lottery Z)) (p : Lottery Z) :
    normalizeUtility z₀ u ∈ bernoulliEvent A p ↔ u ∈ bernoulliEvent A p := by
  set k : ℝ := (√(∑ x, (u x - u z₀) ^ 2))⁻¹ with hk
  have e : ∀ q : Lottery Z, EU (normalizeUtility z₀ u) q = k * EU u q + -(k * u z₀) := by
    intro q
    rw [← EU_affine]
    congr 1
    funext z
    simp only [normalizeUtility, ← hk]
    ring
  by_cases h : ∀ x, u x = u z₀
  · have h1 : ∀ q : Lottery Z, EU u q = u z₀ := fun q => by
      rw [show u = fun _ => u z₀ from funext h, EU_const]
    refine ⟨fun _ q _ => by rw [h1, h1], fun _ q _ => by rw [e, e, h1, h1]⟩
  · have h0 : 0 < ∑ x, (u x - u z₀) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _)
        fun e => h (sum_sq_eq_zero_iff.1 e.symm)
    have hk0 : 0 < k := inv_pos.2 (Real.sqrt_pos.2 h0)
    refine forall₂_congr fun q _ => ?_
    rw [e, e, add_le_add_iff_right]
    exact mul_le_mul_iff_right₀ hk0

/-! ### The events `N(p, A)` determine the normalized utility -/

/-- Finitely many directions with total mass zero are, up to a common positive factor, differences
between lotteries and one fixed lottery. -/
theorem exists_directions [Nonempty Z] {ι : Type*} [Finite ι] {w : ι → Z → ℝ}
    (hw : ∀ i, ∑ z, w i z = 0) : ∃ (p : ι → Lottery Z) (q : Lottery Z) (t : ℝ), 0 < t ∧
      ∀ i z, (p i).weights z - q.weights z = t * w i z := by
  have := Fintype.ofFinite ι
  have hn : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hs : ∀ i, 0 ≤ ∑ z, |w i z| := fun i => Finset.sum_nonneg fun z _ => abs_nonneg _
  set K : ℝ := ∑ i, ∑ z, |w i z| + 1 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ i, ∑ z, |w i z| := Finset.sum_nonneg fun i _ => hs i
    linarith
  have hwK : ∀ i z, |w i z| ≤ K := fun i z => by
    have h1 := Finset.single_le_sum (fun x _ => abs_nonneg (w i x)) (Finset.mem_univ z)
    have h2 := Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
    linarith
  let t : ℝ := (Fintype.card Z : ℝ)⁻¹ * K⁻¹
  have ht : 0 < t := mul_pos (inv_pos.2 hn) (inv_pos.2 hK0)
  let q : ProbVector Z := ⟨fun _ => (Fintype.card Z : ℝ)⁻¹, fun _ => (inv_pos.2 hn).le, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']⟩
  let p : ι → ProbVector Z := fun i => ⟨fun z => (Fintype.card Z : ℝ)⁻¹ + t * w i z, fun z => by
    have h1 : t * -K = -(Fintype.card Z : ℝ)⁻¹ := by
      simp only [t]
      field_simp
    have h2 : t * -K ≤ t * w i z :=
      mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (w i z), hwK i z]) ht.le
    linarith, by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_zero, add_zero]
    exact q.2.2⟩
  refine ⟨fun i => lotteryEquiv.symm (p i), lotteryEquiv.symm q, t, ht, fun i z => ?_⟩
  rw [← lotteryEquiv_apply, ← lotteryEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (Fintype.card Z : ℝ)⁻¹ + t * w i z - (Fintype.card Z : ℝ)⁻¹ = _
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the events `N(p, A)` are measurable for a random Bernoulli utility with `W(z₀) = 0`, then so
is every half-space event. -/
theorem measurableSet_halfSpace {z₀ : Z} {W : Ω → Z → ℝ} (h0 : ∀ ω, W ω z₀ = 0)
    (h : ∀ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A →
      MeasurableSet {ω | W ω ∈ bernoulliEvent A p}) (w : Z → ℝ) :
    MeasurableSet {ω | 0 ≤ ∑ z, w z * W ω z} := by
  classical
  have : Nonempty Z := ⟨z₀⟩
  let w' : Z → ℝ := fun z => w z - if z = z₀ then ∑ x, w x else 0
  have hw' : ∑ z, w' z = 0 := by simp [w', Finset.sum_sub_distrib]
  obtain ⟨p', q, t, ht, hpq'⟩ := exists_directions (ι := Unit) (w := fun _ => w') fun _ => hw'
  let p := p' ()
  have hpq : ∀ z, p.weights z - q.weights z = t * w' z := hpq' ()
  have e : {ω | 0 ≤ ∑ z, w z * W ω z} = {ω | W ω ∈ bernoulliEvent {p, q} p} := by
    ext ω
    have h1 : ∑ z, w' z * W ω z = ∑ z, w z * W ω z := by
      simp [w', sub_mul, Finset.sum_sub_distrib, h0]
    have h2 : EU (W ω) p - EU (W ω) q = t * ∑ z, w z * W ω z := by
      rw [EU_eq_fintype, EU_eq_fintype, ← Finset.sum_sub_distrib, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← sub_mul, hpq, mul_assoc]
    simp only [Set.mem_ofPred_eq, bernoulliEvent, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, le_refl, true_and]
    rw [← sub_nonneg (b := EU (W ω) q), h2, mul_nonneg_iff_of_pos_left ht]
  rw [e]
  exact h _ _ (Finset.mem_insert_self _ _)

/-- **The events `N(p, A)` determine a normalized Bernoulli utility**: if `W(z₀) = 0`, the Euclidean
norm of `W` is zero or one, and all events `W ∈ N(p, A)` are measurable, then `W` is measurable. -/
theorem measurable_of_events {z₀ : Z} {W : Ω → Z → ℝ} (h0 : ∀ ω, W ω z₀ = 0)
    (h1 : ∀ ω, ∑ z, W ω z ^ 2 = 0 ∨ ∑ z, W ω z ^ 2 = 1)
    (h : ∀ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A →
      MeasurableSet {ω | W ω ∈ bernoulliEvent A p}) : Measurable W := by
  classical
  have key : ∀ (c d : ℝ) (x y : Z), MeasurableSet {ω | 0 ≤ c * W ω x + d * W ω y} := by
    intro c d x y
    have := measurableSet_halfSpace h0 h fun z =>
      (if z = x then c else 0) + if z = y then d else 0
    simpa [add_mul, Finset.sum_add_distrib] using this
  have hneg : ∀ z, MeasurableSet {ω | W ω z < 0} := fun z => by
    have := (key 1 0 z z).compl
    simpa [Set.compl_ofPred] using this
  have hpos : ∀ z, MeasurableSet {ω | 0 < W ω z} := fun z => by
    have := (key (-1) 0 z z).compl
    simpa [Set.compl_ofPred] using this
  have hratio : ∀ x z, Measurable fun ω => W ω x / W ω z := by
    intro x z
    refine measurable_of_Iic fun c => ?_
    have e : (fun ω => W ω x / W ω z) ⁻¹' Set.Iic c =
        ({ω | 0 < W ω z} ∩ {ω | 0 ≤ c * W ω z + -1 * W ω x}) ∪
          (({ω | W ω z < 0} ∩ {ω | 0 ≤ -c * W ω z + 1 * W ω x}) ∪
            (({ω | 0 < W ω z} ∪ {ω | W ω z < 0})ᶜ ∩ {_ω | 0 ≤ c})) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases lt_trichotomy (W ω z) 0 with hz | hz | hz
      · rw [div_le_iff_of_neg hz]
        constructor
        · exact fun h' => Or.inr (Or.inl ⟨hz, by linarith⟩)
        · rintro (⟨h', -⟩ | ⟨-, h'⟩ | ⟨h', -⟩)
          · exact absurd h' hz.asymm
          · linarith
          · exact absurd (Or.inr hz) h'
      · simp [hz]
      · rw [div_le_iff₀ hz]
        constructor
        · exact fun h' => Or.inl ⟨hz, by linarith⟩
        · rintro (⟨-, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩)
          · linarith
          · exact absurd h' hz.asymm
          · exact absurd (Or.inl hz) h'
    rw [e]
    exact ((hpos z).inter (key _ _ _ _)).union (((hneg z).inter (key _ _ _ _)).union
      (((hpos z).union (hneg z)).compl.inter (MeasurableSet.const _)))
  refine measurable_pi_iff.2 fun z => ?_
  have e : (fun ω => W ω z) = fun ω =>
      (if 0 < W ω z then (1 : ℝ) else if W ω z < 0 then -1 else 0) *
      (√(∑ x, (W ω x / W ω z) ^ 2))⁻¹ := by
    funext ω
    by_cases hz : W ω z = 0
    · simp [hz]
    have hS : ∑ x, W ω x ^ 2 = 1 := by
      refine (h1 ω).resolve_left fun e => hz ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).1 e z (Finset.mem_univ z)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h2 : ∑ x, (W ω x / W ω z) ^ 2 = (W ω z ^ 2)⁻¹ := by
      simp only [div_pow, ← Finset.sum_div, hS, one_div]
    rw [h2, Real.sqrt_inv, inv_inv, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · simp [hz', hz'.asymm, abs_of_neg hz']
    · simp [hz', abs_of_pos hz']
  rw [e]
  refine Measurable.mul (Measurable.ite (hpos z) measurable_const
    (Measurable.ite (hneg z) measurable_const measurable_const)) (Measurable.inv
      (Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun x _ =>
        (hratio x z).pow_const 2)))

omit [Fintype Z] in
/-- A random expected utility from a random Bernoulli utility for which only the events `N(p, A)`
are known to be measurable. -/
theorem hasREU_of_events [Finite Z] (z₀ : Z) (P : Measure Ω) [IsProbabilityMeasure P]
    {V : Ω → Z → ℝ} {ρ : SCF (Lottery Z)} (h : ∀ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A →
      MeasurableSet {ω | V ω ∈ bernoulliEvent A p})
    (heq : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = P.real {ω | V ω ∈ bernoulliEvent A p}) :
    HasREU ρ := by
  have := Fintype.ofFinite Z
  have hm : Measurable fun ω => normalizeUtility z₀ (V ω) := by
    refine measurable_of_events (z₀ := z₀) (fun ω => normalizeUtility_base _ _)
      (fun ω => normalizeUtility_sum_sq_or _ _) fun A p hp => ?_
    simp only [normalizeUtility_mem]
    exact h A p hp
  refine (hasREU_iff_law ρ).2 ⟨P.map fun ω => normalizeUtility z₀ (V ω),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun A p hp => ?_⟩
  rw [map_measureReal_apply hm (measurableSet_bernoulliEvent A p), heq A p hp]
  congr 1
  ext ω
  exact (normalizeUtility_mem z₀ (V ω) A p).symm

/-! ### Theorem 4.17 -/

omit [Fintype Z] in
/-- With at most one prize there is at most one lottery. -/
theorem lottery_subsingleton [Subsingleton Z] (p q : Lottery Z) : p = q := by
  have := Fintype.ofFinite Z
  refine lottery_ext fun z => ?_
  have h : ∀ r : Lottery Z, r.weights z = 1 := fun r => by
    rw [← weights_sum_eq_one (Finset.subset_univ r.weights.support)]
    exact (Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
      fun x _ hx => absurd (Subsingleton.elim x z) hx).symm
  rw [h, h]

omit [Fintype Z] in
/-- With at most one prize every stochastic choice function is a random expected utility. -/
theorem hasREU_of_subsingleton [Subsingleton Z] (ρ : SCF (Lottery Z)) : HasREU ρ := by
  refine (hasREU_iff_law ρ).2 ⟨Measure.dirac 0, inferInstance, fun A p hp => ?_⟩
  have h1 : A = {p} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hp, fun q _ => lottery_subsingleton q p⟩
  have h2 : bernoulliEvent A p = Set.univ := Set.eq_univ_of_forall fun u q _ => by
    rw [lottery_subsingleton q p]
  have h3 := ρ.sum_eq_one A ⟨p, hp⟩
  rw [h1, Finset.sum_singleton] at h3
  rw [h2, h1, h3, probReal_univ]

/-- **Continuity is necessary** (Strzalecki, p. 55). -/
theorem HasREU.continuity {ρ : SCF (Lottery Z)} (h : HasREU ρ) : Continuity ρ := by
  obtain ⟨μ, hμ, h1⟩ := (hasREU_iff_law ρ).1 h
  have hru := (reuRep_of_law h1).ru
  obtain ⟨m, hm⟩ : CE.StochasticChoice.CountablyRationalizable (ceRule ρ) := by
    refine CE.StochasticChoice.countablyRationalizable_of_borel (μ := μ) measure_univ
      (fun B x hx => ?_) fun B hB => ?_
    · obtain ⟨A, rfl⟩ := exists_vecMenu B
      obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
      rw [ceRule_vecMenu, h1 A p (mem_vecMenu.1 hx), bernoulliEvent_eq]
      rfl
    · have h2 : ∀ᵐ u ∂μ, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dotProduct u x.1 ≠ dotProduct u y.1 := by
        refine (Filter.eventually_all_finset B).2 fun x _ => (Filter.eventually_all_finset B).2
          fun y _ => ?_
        by_cases hxy : x = y
        · exact Filter.Eventually.of_forall fun u h => absurd hxy h
        obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
        obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
        filter_upwards [isProper_iff.1 hru.isProper p q fun e => hxy (by rw [e])] with u hu _
        rwa [EU_eq_dot, EU_eq_dot] at hu
      have h3 : ∀ᵐ u ∂μ, u ∈ CE.StochasticChoice.uniqueMax B := by
        filter_upwards [h2] with u hu
        exact CE.StochasticChoice.mem_uniqueMax_of_ne hB hu
      exact (measure_congr (Filter.eventuallyEqSet_univ.2 h3)).trans measure_univ
  exact (setContinuous_ceRule ρ).1 hm.setContinuous

/-- **Theorem 4.17** (Strzalecki, p. 55; Gul and Pesendorfer, 2006): for a finite set of prizes, a
stochastic choice function on lotteries satisfies Regularity, Linearity, Extremeness and Continuity
iff it has a random expected utility representation. -/
theorem theorem_4_17 (ρ : SCF (Lottery Z)) :
    (Regularity ρ ∧ Linearity ρ ∧ Extremeness ρ ∧ Continuity ρ) ↔ HasREU ρ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases subsingleton_or_nontrivial Z with hZ | ⟨⟨z₀, -⟩⟩
    · exact hasREU_of_subsingleton ρ
    obtain ⟨μ, hμ⟩ := (CE.StochasticChoice.theorem_7_9_countably_additive (ceRule ρ)).2
      ⟨(regular_ceRule ρ).2 h1, (linearRule_ceRule ρ).2 h2, (extremeRule_ceRule ρ).2 h3,
        (setContinuous_ceRule ρ).2 h4⟩
    refine @hasREU_of_events Z (Z → ℝ) (CE.StochasticChoice.optSigma Z) _ z₀ μ
      (@IsProbabilityMeasure.mk _ (CE.StochasticChoice.optSigma Z) μ hμ.prob) (fun u => u) ρ
      (fun A p hp => ?_) fun A p hp => ?_
    · rw [bernoulliEvent_eq]
      exact MeasurableSpace.measurableSet_generateFrom ⟨_, _, mem_vecMenu.2 hp, rfl⟩
    · rw [← ceRule_vecMenu, hμ.eq _ _ (mem_vecMenu.2 hp), bernoulliEvent_eq]
      rfl
  · intro h
    obtain ⟨Ω, _, P, U, hU⟩ := h
    exact ⟨hU.regularity, hU.linearity, hU.extremeness, hU.hasREU.continuity⟩

/-- The events `N(p, A)` as subsets of the set of normalized utilities. -/
def normalizedEvents (z₀ : Z) : Set (Set (normalizedUtilities z₀)) :=
  {S | ∃ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A ∧ S = {u | u.1 ∈ bernoulliEvent A p}}

/-- The events `N(p, A)` generate the Borel σ-algebra of the set of normalized utilities. -/
theorem generateFrom_normalizedEvents (z₀ : Z) :
    MeasurableSpace.generateFrom (normalizedEvents z₀) =
      (inferInstance : MeasurableSpace (normalizedUtilities z₀)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨A, p, -, rfl⟩
    exact measurable_subtype_coe (measurableSet_bernoulliEvent A p)
  · exact Measurable.comap_le (@measurable_of_events Z _ (normalizedUtilities z₀)
      (MeasurableSpace.generateFrom (normalizedEvents z₀)) z₀ Subtype.val (fun u => u.2.1)
      (fun u => Or.inr u.2.2) fun A p hp =>
        MeasurableSpace.measurableSet_generateFrom ⟨A, p, hp, rfl⟩)

/-- Mixing makes the events `N(p, A)` closed under intersections. -/
theorem isPiSystem_normalizedEvents (z₀ : Z) : IsPiSystem (normalizedEvents z₀) := by
  rintro _ ⟨A, p, hp, rfl⟩ _ ⟨B, q, hq, rfl⟩ -
  refine ⟨_, _, mix_mem_mixMenus CE.StochasticChoice.half hp hq, ?_⟩
  rw [claim_4_3_event_mix CE.StochasticChoice.half_pos' CE.StochasticChoice.half_lt_one' hp hq]
  rfl

/-- **Theorem 4.17, uniqueness** (Strzalecki, p. 55, footnote 6): with two or more prizes, a
stochastic choice function with a random expected utility representation has exactly one
representing probability measure on the Borel σ-algebra of the set
`{u : Z → ℝ | u(z₀) = 0, ∑ z, u(z)² = 1}` of twice-normalized Bernoulli utilities. -/
theorem theorem_4_17_unique [Nontrivial Z] (z₀ : Z) {ρ : SCF (Lottery Z)} (h : HasREU ρ) :
    ∃! μ : Measure (normalizedUtilities z₀), IsProbabilityMeasure μ ∧
      ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = μ.real {u | u.1 ∈ bernoulliEvent A p} := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨ν, hν, h1⟩ := (hasREU_iff_law ρ).1 h
    have hm : Measurable (normalizeUtility z₀) := by
      refine measurable_of_events (z₀ := z₀) (fun ω => normalizeUtility_base _ _)
        (fun ω => normalizeUtility_sum_sq_or _ _) fun A p _ => ?_
      simp only [normalizeUtility_mem]
      exact measurableSet_bernoulliEvent A p
    have hν' : IsProbabilityMeasure (ν.map (normalizeUtility z₀)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hν
    -- constant utilities have probability zero
    obtain ⟨x, hx⟩ := exists_ne z₀
    have hS : ∀ᵐ u ∂ν.map (normalizeUtility z₀), u ∈ normalizedUtilities z₀ := by
      refine (ae_map_iff hm.aemeasurable (measurableSet_normalizedUtilities z₀)).2 ?_
      filter_upwards [isProper_iff.1 (reuRep_of_law h1).ru.isProper _ _
        (pointMass_injective.ne hx)] with u hu
      rw [EU_pointMass, EU_pointMass] at hu
      exact ⟨normalizeUtility_base _ _, normalizeUtility_sum_sq _ _ fun h' => hu (h' x)⟩
    have hap : ∀ S : Set (Z → ℝ), (Measure.comap (Subtype.val : normalizedUtilities z₀ → Z → ℝ)
        (ν.map (normalizeUtility z₀))) {u | u.1 ∈ S} = ν.map (normalizeUtility z₀) S := by
      intro S
      rw [(MeasurableEmbedding.subtype_coe (measurableSet_normalizedUtilities z₀)).comap_apply]
      refine measure_congr ?_
      filter_upwards [hS] with u hu
      exact propext ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun h' => ⟨⟨u, hu⟩, h', rfl⟩⟩
    refine ⟨Measure.comap Subtype.val (ν.map (normalizeUtility z₀)), ⟨?_⟩, fun A p hp => ?_⟩
    · have := hap Set.univ
      simpa using this
    · rw [measureReal_def, hap, h1 A p hp, ← measureReal_def,
        map_measureReal_apply hm (measurableSet_bernoulliEvent A p)]
      congr 1
      ext u
      exact (normalizeUtility_mem z₀ u A p).symm
  · rintro μ₁ μ₂ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ext_of_generate_finite _ (generateFrom_normalizedEvents z₀).symm
      (isPiSystem_normalizedEvents z₀) ?_ (by rw [measure_univ, measure_univ])
    rintro _ ⟨A, p, hp, rfl⟩
    have := (h2 A p hp).symm.trans (h4 A p hp)
    exact (measureReal_eq_measureReal_iff).1 this

/-- **Theorem 4.17 with one prize**: the set of twice-normalized Bernoulli utilities is empty, so it
carries no probability measure, although the (only) stochastic choice function is a random expected
utility. The uniqueness statement needs two prizes. -/
theorem theorem_4_17_single_prize [Subsingleton Z] (z₀ : Z) (ρ : SCF (Lottery Z)) :
    HasREU ρ ∧ normalizedUtilities z₀ = ∅ ∧
      ¬ ∃ μ : Measure (normalizedUtilities z₀), IsProbabilityMeasure μ := by
  have h : normalizedUtilities z₀ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_
    have h1 : ∀ z, u z = 0 := fun z => by rw [Subsingleton.elim z z₀, hu.1]
    have h2 := hu.2
    simp [h1] at h2
  refine ⟨hasREU_of_subsingleton ρ, h, fun ⟨μ, hμ⟩ => ?_⟩
  have : IsEmpty (normalizedUtilities z₀) := Set.isEmpty_coe_sort.2 h
  have h1 := hμ.measure_univ
  rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
  exact zero_ne_one h1

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Finitely additive random expected utility

Strzalecki, *Stochastic Choice Theory*, Section 4.4 (p. 56): Theorem 4.19 (i), and the reason why
tie-breakers need finitely additive probabilities.

* `bernoulliAlgebra Z` is the algebra of sets of Bernoulli utilities generated by the events
  `N(p, A)`. A finitely additive probability on it is a `CE.StochasticChoice.IsFinAddProb`.
* `FinAddREURep m ρ`: the finitely additive probability `m` is a proper random expected utility
  representation of `ρ`.
* `FinAddTieBreakerRep m t ρ`: first maximize a utility drawn from `m`, which need not be proper,
  and break the ties with an independent draw from the proper random expected utility `t`.
* `claim_4_4_not_countably_additive`: tie-breaking for a single nonconstant utility is never a
  countably additive proper random expected utility if there are three prizes.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u}

/-! ### Finitely additive representations -/

/-- The **algebra generated by the sets `N(p, A)`** (Strzalecki, p. 56). -/
def bernoulliAlgebra (Z : Type*) : Set (Set (Z → ℝ)) :=
  generateSetAlgebra
    {S | ∃ (A : Finset (Lottery Z)) (p : Lottery Z), p ∈ A ∧ S = bernoulliEvent A p}

theorem isSetAlgebra_bernoulliAlgebra (Z : Type*) : IsSetAlgebra (bernoulliAlgebra Z) :=
  isSetAlgebra_generateSetAlgebra

theorem bernoulliEvent_mem {A : Finset (Lottery Z)} {p : Lottery Z} (hp : p ∈ A) :
    bernoulliEvent A p ∈ bernoulliAlgebra Z := self_subset_generateSetAlgebra ⟨A, p, hp, rfl⟩

theorem measurableSet_of_mem_algebra {S : Set (Z → ℝ)} (h : S ∈ bernoulliAlgebra Z) :
    MeasurableSet S := by
  induction h using generateSetAlgebra_induction with
  | base S hS =>
    obtain ⟨A, p, -, rfl⟩ := hS
    exact measurableSet_bernoulliEvent A p
  | empty => exact MeasurableSet.empty
  | compl S _ ih => exact ih.compl
  | union S T _ _ ihS ihT => exact ihS.union ihT

/-- The utilities that are indifferent between `p` and `q`. -/
def tieSet (p q : Lottery Z) : Set (Z → ℝ) := {u | EU u p = EU u q}

theorem tieSet_mem (p q : Lottery Z) : tieSet p q ∈ bernoulliAlgebra Z := by
  classical
  have e : tieSet p q = bernoulliEvent {p, q} p ∩ bernoulliEvent {p, q} q := by
    ext u
    simp only [tieSet, bernoulliEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and, and_true]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  rw [e]
  exact (isSetAlgebra_bernoulliAlgebra Z).inter_mem (bernoulliEvent_mem (by simp))
    (bernoulliEvent_mem (by simp))

/-- A **finitely additive random expected utility** representation (Strzalecki, p. 56): `m` is a
finitely additive probability on the algebra generated by the sets `N(p, A)` with
`ρ(p, A) = m(N(p, A))`, and ties between different lotteries have probability zero. -/
structure FinAddREURep (m : Set (Z → ℝ) → ℝ) (ρ : SCF (Lottery Z)) : Prop where
  prob : CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) m
  prob_eq : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = m (bernoulliEvent A p)
  proper : ∀ p q : Lottery Z, p ≠ q → m (tieSet p q) = 0

/-- A probability measure is a finitely additive probability on the algebra. -/
theorem isFinAddProb_of_measure (μ : Measure (Z → ℝ)) [IsProbabilityMeasure μ] :
    CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) μ.real :=
  ⟨fun _ _ => measureReal_nonneg, probReal_univ, fun _ _ _ hT hd =>
    measureReal_union hd (measurableSet_of_mem_algebra hT)⟩

/-- A random expected utility representation is a finitely additive one. -/
theorem HasREU.finAdd {ρ : SCF (Lottery Z)} (h : HasREU ρ) : ∃ m, FinAddREURep m ρ := by
  obtain ⟨μ, hμ, h1⟩ := (hasREU_iff_law ρ).1 h
  refine ⟨μ.real, isFinAddProb_of_measure μ, h1, fun p q hpq => ?_⟩
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  exact Or.inl (measure_eq_zero_iff_ae_notMem.2
    (isProper_iff.1 (reuRep_of_law h1).ru.isProper p q hpq))

variable [Fintype Z]

theorem bernoulliAlgebra_eq : bernoulliAlgebra Z = CE.StochasticChoice.optAlgebra Z := by
  rw [bernoulliAlgebra, CE.StochasticChoice.optAlgebra]
  congr 1
  ext S
  constructor
  · rintro ⟨A, p, hp, rfl⟩
    exact ⟨_, _, mem_vecMenu.2 hp, bernoulliEvent_eq A p⟩
  · rintro ⟨B, x, hx, rfl⟩
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    exact ⟨A, p, mem_vecMenu.1 hx, (bernoulliEvent_eq A p).symm⟩

/-- **Ties have probability zero automatically**: a finitely additive probability with
`ρ(p, A) = m(N(p, A))` for a stochastic choice function `ρ` is proper. -/
theorem finAddREURep_iff {m : Set (Z → ℝ) → ℝ} {ρ : SCF (Lottery Z)} :
    FinAddREURep m ρ ↔ CE.StochasticChoice.FinAddRationalizes (ceRule ρ) m := by
  constructor
  · intro h
    refine CE.StochasticChoice.claim_7_3_regular_automatic (bernoulliAlgebra_eq (Z := Z) ▸ h.prob)
      fun B x hx => ?_
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
    rw [ceRule_vecMenu, h.prob_eq A p (mem_vecMenu.1 hx), bernoulliEvent_eq]
  · intro h
    have hp : CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) m :=
      (bernoulliAlgebra_eq (Z := Z)).symm ▸ h.prob
    refine ⟨hp, fun A p hp => ?_, fun p q hpq => ?_⟩
    · rw [← ceRule_vecMenu, h.eq _ _ (mem_vecMenu.2 hp), bernoulliEvent_eq]
    · classical
      have hal := isSetAlgebra_bernoulliAlgebra Z
      have hU : CE.StochasticChoice.uniqueMax (vecMenu {p, q}) ∈ bernoulliAlgebra Z := by
        rw [bernoulliAlgebra_eq]
        exact CE.StochasticChoice.uniqueMax_mem _
      have h1 : tieSet p q ⊆ (CE.StochasticChoice.uniqueMax (vecMenu {p, q}))ᶜ := by
        rintro u hu ⟨x, -, hx⟩
        have h2 : u ∈ bernoulliEvent {p, q} p ∧ u ∈ bernoulliEvent {p, q} q := by
          have hu' : EU u p = EU u q := hu
          simp [bernoulliEvent, hu']
        rw [bernoulliEvent_eq, bernoulliEvent_eq] at h2
        have h3 := hx _ ⟨mem_vecMenu.2 (by simp), h2.1⟩
        have h4 := hx _ ⟨mem_vecMenu.2 (by simp), h2.2⟩
        exact hpq (lotteryEquiv.injective (h3.trans h4.symm))
      have h2 := hp.mono hal (tieSet_mem p q) (hal.compl_mem hU) h1
      rw [hp.compl hal hU, h.regular _ (vecMenu_nonempty.2 ⟨p, by simp⟩), sub_self] at h2
      exact le_antisymm h2 (hp.nonneg _ (tieSet_mem p q))

/-- **Theorem 4.19 (i)** (Strzalecki, p. 56; Gul and Pesendorfer, 2006): for a finite set of prizes,
a stochastic choice function has a finitely additive proper random expected utility representation
iff it satisfies Regularity, Linearity, Extremeness and Mixture Continuity. -/
theorem theorem_4_19_i (ρ : SCF (Lottery Z)) : (∃ m, FinAddREURep m ρ) ↔
    Regularity ρ ∧ Linearity ρ ∧ Extremeness ρ ∧ MixtureContinuity ρ := by
  rw [← regular_ceRule, ← linearRule_ceRule, ← extremeRule_ceRule, ← mixtureContinuous_ceRule,
    ← CE.StochasticChoice.theorem_7_9]
  exact exists_congr fun m => finAddREURep_iff

omit [Fintype Z] in
/-- **Theorem 4.19 (i), uniqueness** (Strzalecki, p. 56): the finitely additive probability is
unique on the algebra generated by the sets `N(p, A)`. -/
theorem theorem_4_19_i_unique [Finite Z] [Nonempty Z] {ρ : SCF (Lottery Z)} {m m' : Set (Z → ℝ) → ℝ}
    (h : FinAddREURep m ρ) (h' : FinAddREURep m' ρ) : ∀ S ∈ bernoulliAlgebra Z, m S = m' S := by
  have := Fintype.ofFinite Z
  rw [bernoulliAlgebra_eq]
  exact CE.StochasticChoice.theorem_7_9_unique (finAddREURep_iff.1 h) (finAddREURep_iff.1 h')

/-! ### Tie-breakers -/

omit [Fintype Z] in
/-- The utilities for which `B` is the set of maximizers in `A`. -/
theorem maximizers_event_mem {A B : Finset (Lottery Z)} :
    {u : Z → ℝ | maximizers (EU u) A = B} ∈ bernoulliAlgebra Z := by
  classical
  have hal := isSetAlgebra_bernoulliAlgebra Z
  by_cases hB : B ⊆ A
  · have e : {u : Z → ℝ | maximizers (EU u) A = B} =
        ⋂ p ∈ A, if p ∈ B then bernoulliEvent A p else (bernoulliEvent A p)ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro rfl p hp
        split_ifs with h
        · exact (mem_maximizers.1 h).2
        · exact fun h' => h (mem_maximizers.2 ⟨hp, h'⟩)
      · intro h
        ext p
        rw [mem_maximizers]
        constructor
        · rintro ⟨hp, hu⟩
          by_contra hpB
          have := h p hp
          rw [ite_eq_right hpB] at this
          exact this hu
        · intro hpB
          have := h p (hB hpB)
          rw [ite_eq_left hpB] at this
          exact ⟨hB hpB, this⟩
    rw [e]
    refine hal.biInter_mem A fun p hp => ?_
    split_ifs
    · exact bernoulliEvent_mem hp
    · exact hal.compl_mem (bernoulliEvent_mem hp)
  · have e : {u : Z → ℝ | maximizers (EU u) A = B} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u (hu : maximizers (EU u) A = B) =>
        hB (hu ▸ fun p hp => (mem_maximizers.1 hp).1)
    rw [e]
    exact hal.empty_mem

open Classical in
/-- **A finitely additive random expected utility with a tie-breaker** (Strzalecki, pp. 55-56, in
the sense of Gul and Pesendorfer): a Bernoulli utility is drawn from the finitely additive
probability `m`, which may give positive probability to ties; the ties are broken by an independent
draw from the finitely additive probability `t`, which gives probability zero to ties. Hence
`ρ(p, A) = ∑ m{u : M(u, A) = B} t(N(p, B))`, where `M(u, A)` is the set of maximizers of `u` in `A`
and the sum is over the subsets `B` of `A` that contain `p`. -/
structure FinAddTieBreakerRep (m t : Set (Z → ℝ) → ℝ) (ρ : SCF (Lottery Z)) : Prop where
  prob : CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) m
  tie_prob : CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) t
  tie_proper : ∀ p q : Lottery Z, p ≠ q → t (tieSet p q) = 0
  prob_eq : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p =
    ∑ B ∈ A.powerset with p ∈ B, m {u | maximizers (EU u) A = B} * t (bernoulliEvent B p)

omit [Fintype Z] in
/-- **Why tie-breakers need finite additivity** (Strzalecki, p. 56): suppose that `u` is a
nonconstant Bernoulli utility, there are at least three prizes, and `ρ` chooses the better of two
lotteries for sure, as every procedure does that maximizes `u` first and then breaks ties. Then `ρ`
has no (countably additive, proper) random expected utility representation. -/
theorem claim_4_4_not_countably_additive (h3 : ∃ x y z : Z, x ≠ y ∧ y ≠ z ∧ x ≠ z) {u : Z → ℝ}
    (hu : ∃ x y, u x < u y) {ρ : SCF (Lottery Z)}
    (h : ∀ A : Finset (Lottery Z), ∀ p ∈ A, (∀ q ∈ A, q ≠ p → EU u q < EU u p) → ρ.P A p = 1) :
    ¬ HasREU ρ := by
  classical
  intro hρ
  obtain ⟨μ, hμ, h1⟩ := (hasREU_iff_law ρ).1 hρ
  obtain ⟨p, q, hpq, he⟩ := claim_4_3_indifference h3 u
  -- strict preference is respected with probability one
  have hs : ∀ r s : Lottery Z, EU u s < EU u r → ∀ᵐ v ∂μ, EU v s ≤ EU v r := by
    intro r s hrs
    have h2 := h {r, s} r (by simp) fun q hq hne => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd rfl hne
      · rwa [Finset.mem_singleton.1 hq]
    rw [h1 _ _ (by simp)] at h2
    have h4 := (prob_compl_eq_zero_iff (measurableSet_bernoulliEvent {r, s} r)).2 (by
      rw [measureReal_def] at h2
      rw [← ENNReal.toReal_eq_one_iff]
      exact h2)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with v hv
    have hv' := not_not.1 hv
    exact hv' s (by simp)
  -- indifferent lotteries are ordered both ways
  have key : ∀ r s : Lottery Z, EU u r = EU u s → ∀ᵐ v ∂μ, EU v s ≤ EU v r := by
    intro r s hrs
    obtain ⟨x, y, hxy⟩ := hu
    let a : ℕ → unitInterval := fun n =>
      ⟨1 / ((n : ℝ) + 2), by positivity, by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have ha : ∀ n, 0 < (a n : ℝ) := fun n => by
      change (0 : ℝ) < 1 / ((n : ℝ) + 2)
      positivity
    have h5 : ∀ n, ∀ᵐ v ∂μ,
        EU v (mix (a n) (pointMass x) s) ≤ EU v (mix (a n) (pointMass y) r) := by
      intro n
      refine hs _ _ ?_
      rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass, hrs]
      have := mul_lt_mul_of_pos_left hxy (ha n)
      linarith
    have ht : Filter.Tendsto (fun n => (a n : ℝ)) Filter.atTop (nhds 0) := by
      have h6 := (Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ))
      refine h6.congr fun n => ?_
      change _ = 1 / ((n : ℝ) + 2)
      push_cast
      ring_nf
    filter_upwards [ae_all_iff.2 h5] with v hv
    have h7 : ∀ c d : ℝ, Filter.Tendsto (fun n => (a n : ℝ) * c + (1 - a n) * d) Filter.atTop
        (nhds d) := by
      intro c d
      have := (ht.mul_const c).add ((ht.const_sub 1).mul_const d)
      simpa using this
    refine le_of_tendsto_of_tendsto' (h7 (v x) (EU v s)) (h7 (v y) (EU v r)) fun n => ?_
    have := hv n
    rwa [EU_mix, EU_mix, EU_pointMass, EU_pointMass] at this
  have h8 := isProper_iff.1 (reuRep_of_law h1).ru.isProper p q hpq
  have h9 : ∀ᵐ _v ∂μ, False := by
    filter_upwards [h8, key p q he, key q p he.symm] with v h1 h2 h3
    exact h1 (le_antisymm h3 h2)
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h9
  exact IsProbabilityMeasure.ne_zero μ h9

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility with tie-breakers

Strzalecki, *Stochastic Choice Theory*, Theorem 4.19 (ii) (p. 56): a stochastic choice function has
a finitely additive, possibly improper random expected utility representation with a tie-breaker in
the sense of Gul and Pesendorfer iff it has a finitely additive proper one.

The proof that a representation with a tie-breaker satisfies the axioms uses
`exists_finite_support`: on finitely many sets, a finitely additive probability agrees with a
probability with finite support. For finitely many menus the stochastic choice function is therefore
a finite average of the procedures "maximize `u`, then use the tie-breaker", and each of these
satisfies the axioms.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u}

/-! ### Finite support -/

open Classical in
/-- On finitely many sets of an algebra, a finitely additive probability agrees with a probability
that has finite support. -/
theorem exists_finite_support {Ω : Type*} {𝒜 : Set (Set Ω)} {m : Set Ω → ℝ}
    (hm : CE.StochasticChoice.IsFinAddProb 𝒜 m) (hal : IsSetAlgebra 𝒜) (F : Finset (Set Ω))
    (hF : ∀ S ∈ F, S ∈ 𝒜) : ∃ (s : Finset Ω) (c : Ω → ℝ), (∀ ω ∈ s, 0 ≤ c ω) ∧ ∑ ω ∈ s, c ω = 1 ∧
      ∀ S ∈ F, m S = ∑ ω ∈ s with ω ∈ S, c ω := by
  classical
  -- add the whole space to the family
  let G := insert Set.univ F
  have hG : ∀ S ∈ G, S ∈ 𝒜 := fun S hS => by
    rcases Finset.mem_insert.1 hS with rfl | hS
    exacts [hal.univ_mem, hF S hS]
  let φ : Ω → Finset (Set Ω) := fun ω => G.filter fun S => ω ∈ S
  let cell : Finset (Set Ω) → Set Ω := fun J => {ω | φ ω = J}
  have hcell : ∀ J, cell J ∈ 𝒜 := by
    intro J
    by_cases hJ : J ⊆ G
    · have e : cell J = ⋂ S ∈ G, if S ∈ J then S else Sᶜ := by
        ext ω
        simp only [cell, φ, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro rfl S hS
          split_ifs with h
          · exact (Finset.mem_filter.1 h).2
          · exact fun h' => h (Finset.mem_filter.2 ⟨hS, h'⟩)
        · intro h
          ext S
          rw [Finset.mem_filter]
          constructor
          · rintro ⟨hS, hω⟩
            by_contra hSJ
            have := h S hS
            rw [ite_eq_right hSJ] at this
            exact this hω
          · intro hSJ
            have := h S (hJ hSJ)
            rw [ite_eq_left hSJ] at this
            exact ⟨hJ hSJ, this⟩
      rw [e]
      refine hal.biInter_mem G fun S hS => ?_
      split_ifs
      exacts [hG S hS, hal.compl_mem (hG S hS)]
    · have e : cell J = ∅ := Set.eq_empty_of_forall_notMem fun ω (hω : φ ω = J) =>
        hJ (hω ▸ Finset.filter_subset _ _)
      rw [e]
      exact hal.empty_mem
  let N := G.powerset.filter fun J => (cell J).Nonempty
  have hN : ∀ J ∈ N, (cell J).Nonempty := fun J hJ => (Finset.mem_filter.1 hJ).2
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra hΩ
    have h1 : (Set.univ : Set Ω) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω _ => hΩ ⟨ω⟩
    have h2 := hm.univ
    rw [h1, hm.empty hal] at h2
    exact zero_ne_one h2
  have : Nonempty Ω := ⟨ω₀⟩
  choose! r hr using hN
  have hφr : ∀ J ∈ N, φ (r J) = J := hr
  have hinj : Set.InjOn r N := fun J hJ K hK h => by
    rw [← hφr J hJ, ← hφr K hK, h]
  have hmem : ∀ ω, φ ω ∈ N := fun ω =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ω, rfl⟩
  have key : ∀ S ∈ G, m S = ∑ ω ∈ N.image r with ω ∈ S, m (cell (φ ω)) := by
    intro S hS
    have e : S = ⋃ J ∈ N.filter fun J => S ∈ J, cell J := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · exact fun h => ⟨φ ω, ⟨hmem ω, Finset.mem_filter.2 ⟨hS, h⟩⟩, rfl⟩
      · rintro ⟨J, ⟨-, hSJ⟩, hω⟩
        have hω' : φ ω = J := hω
        rw [← hω'] at hSJ
        exact (Finset.mem_filter.1 hSJ).2
    conv_lhs => rw [e]
    rw [hm.sum_biUnion hal _ _ (fun J _ => hcell J) fun J _ K _ hJK =>
      Set.disjoint_left.2 fun ω h1 h2 => hJK ((show φ ω = J from h1).symm.trans h2),
      Finset.sum_filter (fun J => S ∈ J), Finset.sum_filter (fun ω => ω ∈ S),
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [hφr J hJ]
    have : S ∈ J ↔ r J ∈ S := by
      conv_lhs => rw [← hφr J hJ]
      exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hS, h⟩⟩
    simp only [this]
  refine ⟨N.image r, fun ω => m (cell (φ ω)), fun ω _ => hm.nonneg _ (hcell _), ?_,
    fun S hS => key S (Finset.mem_insert_of_mem hS)⟩
  rw [← hm.univ, key _ (Finset.mem_insert_self _ _)]
  simp

/-! ### Maximizers of expected utility -/

/-- A mixture maximizes expected utility in a mixture of two menus iff its components do. -/
theorem mix_mem_maximizers {a : unitInterval} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A) (hq : q ∈ B) (u : Z → ℝ) :
    mix a p q ∈ maximizers (EU u) (mixMenus a A B) ↔
      p ∈ maximizers (EU u) A ∧ q ∈ maximizers (EU u) B := by
  have h := Set.ext_iff.1 (claim_4_3_event_mix h0 h1 hp hq) u
  rw [mem_maximizers, mem_maximizers, mem_maximizers]
  exact ⟨fun h' => ⟨⟨hp, (h.1 h'.2).1⟩, hq, (h.1 h'.2).2⟩,
    fun h' => ⟨mix_mem_mixMenus a hp hq, h.2 ⟨h'.1.2, h'.2.2⟩⟩⟩

theorem maximizers_mixMenus {a : unitInterval} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)
    (A B : Finset (Lottery Z)) (u : Z → ℝ) : maximizers (EU u) (mixMenus a A B) =
      mixMenus a (maximizers (EU u) A) (maximizers (EU u) B) := by
  ext r
  constructor
  · intro hr
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_mixMenus.1 (mem_maximizers.1 hr).1
    obtain ⟨h2, h3⟩ := (mix_mem_maximizers h0 h1 hp hq u).1 hr
    exact mix_mem_mixMenus a h2 h3
  · intro hr
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_mixMenus.1 hr
    exact (mix_mem_maximizers h0 h1 (mem_maximizers.1 hp).1 (mem_maximizers.1 hq).1 u).2 ⟨hp, hq⟩

theorem maximizers_singleton (u : Z → ℝ) (r : Lottery Z) : maximizers (EU u) {r} = {r} := by
  ext q
  rw [mem_maximizers]
  exact ⟨fun h => h.1, fun h => ⟨h, fun s hs => by
    rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 hs]⟩⟩

theorem mix_half_comm (p q : Lottery Z) :
    mix CE.StochasticChoice.half p q = mix CE.StochasticChoice.half q p := by
  refine lottery_ext fun z => ?_
  have h : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  rw [mix_weights, mix_weights, h]
  ring

theorem mixMenus_half_comm (A B : Finset (Lottery Z)) :
    mixMenus CE.StochasticChoice.half A B = mixMenus CE.StochasticChoice.half B A := by
  ext r
  rw [mem_mixMenus, mem_mixMenus]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ => ⟨q, hq, p, hp, by rw [mix_half_comm, h]⟩,
    fun ⟨p, hp, q, hq, h⟩ => ⟨q, hq, p, hp, by rw [mix_half_comm, h]⟩⟩

variable [Finite Z]

/-- **A finitely additive proper random expected utility defines a stochastic choice function**. -/
theorem exists_finAddREURep {t : Set (Z → ℝ) → ℝ}
    (ht : CE.StochasticChoice.IsFinAddProb (bernoulliAlgebra Z) t)
    (hp : ∀ p q : Lottery Z, p ≠ q → t (tieSet p q) = 0) :
    ∃ τ : SCF (Lottery Z), FinAddREURep t τ := by
  have := Fintype.ofFinite Z
  classical
  have hal := isSetAlgebra_bernoulliAlgebra Z
  have ht' : CE.StochasticChoice.IsFinAddProb (CE.StochasticChoice.optAlgebra Z) t :=
    bernoulliAlgebra_eq (Z := Z) ▸ ht
  have hr : ∀ B : Finset (ProbVector Z), B.Nonempty →
      t (CE.StochasticChoice.uniqueMax B) = 1 := by
    intro B hB
    obtain ⟨A, rfl⟩ := exists_vecMenu B
    have hU : CE.StochasticChoice.uniqueMax (vecMenu A) ∈ bernoulliAlgebra Z := by
      rw [bernoulliAlgebra_eq]
      exact CE.StochasticChoice.uniqueMax_mem _
    have hsub : (CE.StochasticChoice.uniqueMax (vecMenu A))ᶜ ⊆
        ⋃ s ∈ A.offDiag, tieSet s.1 s.2 := by
      intro u hu
      by_contra hn
      refine hu (CE.StochasticChoice.mem_uniqueMax_of_ne hB fun x hx y hy hxy he => hn ?_)
      obtain ⟨p, rfl⟩ := lotteryEquiv.surjective x
      obtain ⟨q, rfl⟩ := lotteryEquiv.surjective y
      refine Set.mem_biUnion (x := (p, q)) (Finset.mem_offDiag.2
        ⟨mem_vecMenu.1 hx, mem_vecMenu.1 hy, fun e => hxy (congrArg lotteryEquiv e)⟩) ?_
      change EU u p = EU u q
      rw [EU_eq_dot, EU_eq_dot]
      exact he
    have h1 := ht.mono hal (hal.compl_mem hU) (hal.biUnion_mem _ fun s _ => tieSet_mem s.1 s.2) hsub
    have h2 := ht.biUnion_le hal A.offDiag (fun s => tieSet s.1 s.2) fun s _ => tieSet_mem s.1 s.2
    rw [Finset.sum_eq_zero fun s hs => hp _ _ (Finset.mem_offDiag.1 hs).2.2] at h2
    rw [ht.compl hal hU] at h1
    have h3 := ht.mono hal hU hal.univ_mem (Set.subset_univ _)
    rw [ht.univ] at h3
    linarith
  let C := CE.StochasticChoice.ofProb t ht' hr
  let τ : SCF (Lottery Z) :=
    { P := fun A p => C.P (vecMenu A) (lotteryEquiv p)
      nonneg := fun _ _ => C.nonneg _ _
      eq_zero := fun A p hp => C.eq_zero _ _ fun h => hp (mem_vecMenu.1 h)
      sum_eq_one := fun A hA => by
        rw [← C.sum_eq_one _ (vecMenu_nonempty.2 hA), sum_vecMenu] }
  refine ⟨τ, ht, fun A p hp => ?_, hp⟩
  rw [bernoulliEvent_eq]
  exact CE.StochasticChoice.ofProb_apply ht' hr (mem_vecMenu.2 hp)

omit [Finite Z] in
/-- For finitely many menus, a stochastic choice function with a tie-breaker is a finite average of
the procedures "maximize `u`, then choose with the tie-breaker `τ` among the maximizers". -/
theorem FinAddTieBreakerRep.finite_average {m t : Set (Z → ℝ) → ℝ} {ρ τ : SCF (Lottery Z)}
    (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) (V : Finset (Finset (Lottery Z))) :
    ∃ (s : Finset (Z → ℝ)) (c : (Z → ℝ) → ℝ), (∀ u ∈ s, 0 ≤ c u) ∧
      ∀ A ∈ V, ∀ p ∈ A, ρ.P A p = ∑ u ∈ s, c u * τ.P (maximizers (EU u) A) p := by
  classical
  obtain ⟨s, c, h0, -, h1⟩ := exists_finite_support h.prob (isSetAlgebra_bernoulliAlgebra Z)
    (V.biUnion fun A => A.powerset.image fun B => {u : Z → ℝ | maximizers (EU u) A = B})
    fun S hS => by
      obtain ⟨A, -, hS⟩ := Finset.mem_biUnion.1 hS
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hS
      exact maximizers_event_mem
  refine ⟨s, c, h0, fun A hA p hp => ?_⟩
  rw [h.prob_eq A p hp]
  have h2 : ∀ B ∈ A.powerset.filter (p ∈ ·), m {u | maximizers (EU u) A = B} *
      t (bernoulliEvent B p) = ∑ u ∈ s, if maximizers (EU u) A = B then c u * τ.P B p else 0 := by
    intro B hB
    obtain ⟨hB, hpB⟩ := Finset.mem_filter.1 hB
    rw [h1 _ (Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_image.2 ⟨B, hB, rfl⟩⟩), ← hτ.prob_eq B p hpB,
      Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h3
  · rfl
  · have h4 : p ∉ maximizers (EU u) A := fun h' => h3 (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 fun q hq => (mem_maximizers.1 hq).1, h'⟩)
    rw [τ.eq_zero _ _ h4, mul_zero]

variable {m t : Set (Z → ℝ) → ℝ} {ρ τ : SCF (Lottery Z)}

omit [Finite Z] in
/-- Regularity of the procedure for one utility. -/
theorem maximizers_regular (hτ : Regularity τ) (u : Z → ℝ) {A B : Finset (Lottery Z)} (hAB : A ⊆ B)
    {p : Lottery Z} (hp : p ∈ A) :
    τ.P (maximizers (EU u) B) p ≤ τ.P (maximizers (EU u) A) p := by
  by_cases h : p ∈ maximizers (EU u) B
  · have hpA : p ∈ maximizers (EU u) A :=
      mem_maximizers.2 ⟨hp, fun q hq => (mem_maximizers.1 h).2 q (hAB hq)⟩
    refine hτ _ _ (fun q hq => mem_maximizers.2 ⟨hAB (mem_maximizers.1 hq).1, fun r hr => ?_⟩) p hpA
    exact ((mem_maximizers.1 h).2 r hr).trans ((mem_maximizers.1 hq).2 p hp)
  · rw [τ.eq_zero _ _ h]
    exact τ.nonneg _ _

/-- Extremeness of the procedure for one utility: move the utility a little in the direction of a
utility for which `p` is the unique best of the maximizers. -/
theorem maximizers_extreme (hτ : FinAddREURep t τ) (u : Z → ℝ) {A : Finset (Lottery Z)}
    {p : Lottery Z} (hne : τ.P (maximizers (EU u) A) p ≠ 0) : IsExtremeIn A p := by
  have := Fintype.ofFinite Z
  classical
  have hpM : p ∈ maximizers (EU u) A := by
    by_contra h
    exact hne (τ.eq_zero _ _ h)
  obtain ⟨hpA, hmax⟩ := mem_maximizers.1 hpM
  have hC := finAddREURep_iff.1 hτ
  obtain ⟨w, hw⟩ : (CE.StochasticChoice.cell (vecMenu (maximizers (EU u) A))
      (lotteryEquiv p)).Nonempty := by
    by_contra h
    refine hne ?_
    rw [← ceRule_vecMenu, ← hC.cell_eq (mem_vecMenu.2 hpM), Set.not_nonempty_iff_eq_empty.1 h,
      hC.prob.empty (CE.StochasticChoice.isSetAlgebra_optAlgebra Z)]
  have hw' : ∀ q ∈ maximizers (EU u) A, q ≠ p → EU w q < EU w p := fun q hq hqp => by
    rw [EU_eq_dot, EU_eq_dot]
    exact hw _ (mem_vecMenu.2 hq) fun e => hqp (lotteryEquiv.injective e)
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ q ∈ A, q ∉ maximizers (EU u) A →
      ε * (EU w q - EU w p) < EU u p - EU u q := by
    refine (Filter.eventually_all_finset A).2 fun q hq => ?_
    by_cases hqM : q ∈ maximizers (EU u) A
    · exact Filter.Eventually.of_forall fun ε h => absurd hqM h
    have hlt : EU u q < EU u p := by
      by_contra h
      exact hqM (mem_maximizers.2 ⟨hq, fun r hr => (hmax r hr).trans (not_lt.1 h)⟩)
    have hc : Filter.Tendsto (fun ε : ℝ => ε * (EU w q - EU w p)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have h1 : Continuous fun ε : ℝ => ε * (EU w q - EU w p) := by fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h2
    filter_upwards [hc.eventually (eventually_lt_nhds (sub_pos.2 hlt))] with ε hε _
    exact hε
  obtain ⟨ε, h1, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have e : ∀ q : Lottery Z, EU (fun z => u z + (ε * w z + 0)) q = EU u q + ε * EU w q := fun q => by
    rw [EU_add u (fun z => ε * w z + 0) q, EU_affine, add_zero]
  refine isExtremeIn_of_strict hpA (u := fun z => u z + (ε * w z + 0)) fun q hq hqp => ?_
  rw [e, e]
  by_cases hqM : q ∈ maximizers (EU u) A
  · have h2 := mul_lt_mul_of_pos_left (hw' q hqM hqp) hε0
    linarith [hmax q hq]
  · have h2 := h1 q hq hqM
    linarith

omit [Finite Z] in
theorem maximizers_mix_apply (hτ : FinAddREURep t τ) {a : unitInterval} (h0 : 0 < (a : ℝ))
    (h1 : (a : ℝ) < 1) (u : Z → ℝ) {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A)
    (hq : q ∈ B) [Decidable (p ∈ maximizers (EU u) A ∧ q ∈ maximizers (EU u) B)] :
    τ.P (maximizers (EU u) (mixMenus a A B)) (mix a p q) =
      if p ∈ maximizers (EU u) A ∧ q ∈ maximizers (EU u) B then
        t (bernoulliEvent (maximizers (EU u) A) p ∩ bernoulliEvent (maximizers (EU u) B) q)
      else 0 := by
  split_ifs with h
  · rw [maximizers_mixMenus h0 h1, hτ.prob_eq _ _ (mix_mem_mixMenus a h.1 h.2),
      claim_4_3_event_mix h0 h1 h.1 h.2]
  · exact τ.eq_zero _ _ fun h' => h ((mix_mem_maximizers h0 h1 hp hq u).1 h')

namespace FinAddTieBreakerRep

omit [Finite Z] in
/-- The joint probabilities do not depend on the weight of the mixture. -/
theorem mix_apply (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) {a b : unitInterval}
    (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1) (h2 : 0 < (b : ℝ)) (h3 : (b : ℝ) < 1)
    {A B : Finset (Lottery Z)} {p q : Lottery Z} (hp : p ∈ A) (hq : q ∈ B) :
    ρ.P (mixMenus a A B) (mix a p q) = ρ.P (mixMenus b A B) (mix b p q) := by
  classical
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {mixMenus a A B, mixMenus b A B}
  rw [hc _ (by simp) _ (mix_mem_mixMenus a hp hq), hc _ (by simp) _ (mix_mem_mixMenus b hp hq)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [maximizers_mix_apply hτ h0 h1 u hp hq, maximizers_mix_apply hτ h2 h3 u hp hq]

/-- The marginal of the joint probabilities. -/
theorem sum_half (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ)
    {A B : Finset (Lottery Z)} (hB : B.Nonempty) {p : Lottery Z} (hp : p ∈ A) :
    ∑ q ∈ B, ρ.P (mixMenus CE.StochasticChoice.half A B) (mix CE.StochasticChoice.half p q) =
      ρ.P A p := by
  have := Fintype.ofFinite Z
  classical
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {A, mixMenus CE.StochasticChoice.half A B}
  rw [hc A (by simp) p hp, Finset.sum_congr rfl fun q hq =>
    hc _ (by simp) _ (mix_mem_mixMenus CE.StochasticChoice.half hp hq), Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun q hq => maximizers_mix_apply hτ CE.StochasticChoice.half_pos'
    CE.StochasticChoice.half_lt_one' u hp hq]
  by_cases hpM : p ∈ maximizers (EU u) A
  · simp only [hpM, true_and]
    rw [← Finset.sum_filter]
    have e : B.filter (· ∈ maximizers (EU u) B) = maximizers (EU u) B := by
      ext q
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_maximizers.1 h).1, h⟩⟩
    rw [e, hτ.prob_eq _ _ hpM]
    have h1 := (finAddREURep_iff.1 hτ).sum_inter
      (bernoulliAlgebra_eq (Z := Z) ▸ bernoulliEvent_mem hpM)
      (vecMenu_nonempty.2 (maximizers_nonempty (EU u) hB))
    rw [sum_vecMenu] at h1
    simp only [bernoulliEvent_eq] at h1 ⊢
    exact h1
  · simp only [hpM, false_and, ↓reduceIte, Finset.sum_const_zero]
    exact (τ.eq_zero _ _ hpM).symm

theorem regularity (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) : Regularity ρ := by
  have := Fintype.ofFinite Z
  classical
  intro A B hAB p hp
  obtain ⟨s, c, h0, hc⟩ := h.finite_average hτ {A, B}
  rw [hc A (by simp) p hp, hc B (by simp) p (hAB hp)]
  exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
    (maximizers_regular ((theorem_4_19_i τ).1 ⟨t, hτ⟩).1 u hAB hp) (h0 u hu)

theorem linearity (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) : Linearity ρ := by
  have := Fintype.ofFinite Z
  classical
  intro a h0 h1 A p hp r
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {A, mixMenus a A {r}}
  have hr := Finset.mem_singleton_self r
  rw [hc A (by simp) p hp, hc _ (by simp) _ (mix_mem_mixMenus a hp hr)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  by_cases hpM : p ∈ maximizers (EU u) A
  · rw [maximizers_mixMenus h0 h1, maximizers_singleton]
    exact ((theorem_4_19_i τ).1 ⟨t, hτ⟩).2.1 a h0 h1 _ p hpM r
  · rw [τ.eq_zero _ _ hpM, τ.eq_zero _ _ fun h' =>
      hpM ((mix_mem_maximizers h0 h1 hp hr u).1 h').1]

theorem extremeness (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) : Extremeness ρ := by
  have := Fintype.ofFinite Z
  classical
  refine (extremeness_iff ρ).2 fun A p hp hne => ?_
  obtain ⟨s, c, -, hc⟩ := h.finite_average hτ {A}
  rw [hc A (by simp) p hp]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_contra h'
  exact hne (maximizers_extreme hτ u (right_ne_zero_of_mul h'))

omit [Finite Z] in
theorem mixtureContinuity [Fintype Z] (h : FinAddTieBreakerRep m t ρ) (hτ : FinAddREURep t τ) :
    MixtureContinuity ρ := by
  classical
  rw [← mixtureContinuous_ceRule]
  intro A' B' hA' hB' f hf
  obtain ⟨A, rfl⟩ := exists_vecMenu A'
  obtain ⟨B, rfl⟩ := exists_vecMenu B'
  have hA := vecMenu_nonempty.1 hA'
  have hB := vecMenu_nonempty.1 hB'
  let K : Lottery Z → Lottery Z → ℝ := fun p q =>
    ρ.P (mixMenus CE.StochasticChoice.half A B) (mix CE.StochasticChoice.half p q)
  have key : ∀ a : unitInterval, CE.StochasticChoice.expect (ceRule ρ)
      (CE.StochasticChoice.mixSet a (vecMenu A) (vecMenu B)) f =
        ∑ p ∈ A, ∑ q ∈ B, K p q * f (CE.StochasticChoice.mix a (lotteryEquiv p)
          (lotteryEquiv q)) := by
    intro a
    rcases a.2.1.eq_or_lt with h0 | h0
    · have e : a = 0 := Subtype.ext h0.symm
      subst e
      rw [CE.StochasticChoice.mixSet_zero hA', Finset.sum_comm, CE.StochasticChoice.expect,
        sum_vecMenu]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [CE.StochasticChoice.mix_zero]
      rw [← Finset.sum_mul, ceRule_vecMenu, ← h.sum_half hτ hA hq]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mixMenus_half_comm, mix_half_comm]
    rcases a.2.2.eq_or_lt with h1 | h1
    · have e : a = 1 := Subtype.ext h1
      subst e
      rw [CE.StochasticChoice.mixSet_one _ hB', CE.StochasticChoice.expect, sum_vecMenu]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [CE.StochasticChoice.mix_one]
      rw [← Finset.sum_mul, ceRule_vecMenu, h.sum_half hτ hB hp]
    · have he := (extremeRule_ceRule ρ).2 (h.extremeness hτ)
      rw [CE.StochasticChoice.expect, he.sum_mixSet h0 h1, sum_vecMenu]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [sum_vecMenu]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← vecMenu_mix, ← lotteryEquiv_mix, ceRule_vecMenu, h.mix_apply hτ h0 h1
        CE.StochasticChoice.half_pos' CE.StochasticChoice.half_lt_one' hp hq]
  simp only [key]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
    continuous_const.mul (hf.comp (CE.StochasticChoice.continuous_mix _ _))

end FinAddTieBreakerRep

omit [Finite Z] in
/-- Every finitely additive proper random expected utility is the tie-breaker of a random expected
utility that is as improper as possible: total indifference with probability one. -/
theorem FinAddREURep.tieBreaker_indifference (h : FinAddREURep m ρ) :
    FinAddTieBreakerRep (Measure.dirac (0 : Z → ℝ)).real m ρ ∧
      ∀ p q : Lottery Z, (Measure.dirac (0 : Z → ℝ)).real (tieSet p q) = 1 := by
  classical
  have hmax : ∀ A : Finset (Lottery Z), maximizers (EU (0 : Z → ℝ)) A = A := fun A => by
    ext p
    rw [mem_maximizers]
    have h0 : ∀ q : Lottery Z, EU (0 : Z → ℝ) q = 0 := fun q => EU_const 0 q
    exact ⟨fun h => h.1, fun h => ⟨h, fun q _ => by rw [h0, h0]⟩⟩
  have hd : ∀ S ∈ bernoulliAlgebra Z, (Measure.dirac (0 : Z → ℝ)).real S =
      if (0 : Z → ℝ) ∈ S then 1 else 0 := fun S hS => by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_of_mem_algebra hS),
      Set.indicator_apply]
    split_ifs <;> simp
  refine ⟨⟨isFinAddProb_of_measure _, h.prob, h.proper, fun A p hp => ?_⟩, fun p q => ?_⟩
  · rw [Finset.sum_eq_single_of_mem A (by simp [hp]) fun B _ hBA => ?_,
      hd _ maximizers_event_mem, h.prob_eq A p hp]
    · simp [hmax]
    · rw [hd _ maximizers_event_mem]
      simp [hmax, hBA.symm]
  · rw [hd _ (tieSet_mem p q)]
    simp [tieSet, EU_eq_support]

/-- **Theorem 4.19 (ii)** (Strzalecki, p. 56; Gul and Pesendorfer, 2006): for a finite set of
prizes, a stochastic choice function has a finitely additive, not necessarily proper random expected
utility representation with a tie-breaker iff it has a finitely additive proper random expected
utility representation. -/
theorem theorem_4_19_ii (ρ : SCF (Lottery Z)) :
    (∃ m t, FinAddTieBreakerRep m t ρ) ↔ ∃ m, FinAddREURep m ρ := by
  have := Fintype.ofFinite Z
  constructor
  · rintro ⟨m, t, h⟩
    obtain ⟨τ, hτ⟩ := exists_finAddREURep h.tie_prob h.tie_proper
    exact (theorem_4_19_i ρ).2 ⟨h.regularity hτ, h.linearity hτ, h.extremeness hτ,
      h.mixtureContinuity hτ⟩
  · rintro ⟨m, h⟩
    exact ⟨_, m, h.tieBreaker_indifference.1⟩

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Improper random expected utility

Strzalecki, *Stochastic Choice Theory*, Section 4.4 (pp. 55-56): random expected utilities that
give positive probability to ties.

* Footnote 7: with uniform tie-breaking, Linearity holds, and Extremeness holds iff there are no
  ties (`claim_4_4_uniform_linearity`, `claim_4_4_uniform_extremeness_iff`).
* `claim_4_4_countably_additive_tie`: countably additive random expected utilities with a
  countably additive tie-breaker are a special case of Theorem 4.19 (ii).
* `claim_4_4_separating_menu`: the separating menus of Ahn and Sarver. The book speaks of the
  utilities in the support of `μ`; they have to be nonconstant and no two of them may represent the
  same preference, as is the case for normalized utilities.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory RandomUtility

universe u

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Lottery Z → ℝ}
  {ρ : SCF (Lottery Z)}

/-! ### Uniform tie-breaking -/

/-- **Uniform tie-breaking satisfies Linearity** (Strzalecki, p. 55, footnote 7). -/
theorem claim_4_4_uniform_linearity (h : UniformTieRep P U ρ) (hU : ∀ᵐ ω ∂P, IsEUFunction (U ω)) :
    Linearity ρ := by
  classical
  intro a h0 h1 A p hp r
  have hr := Finset.mem_singleton_self r
  rw [h.prob_eq A p hp, h.prob_eq _ _ (mix_mem_mixMenus a hp hr)]
  refine integral_congr_ae ?_
  filter_upwards [hU] with ω hω
  obtain ⟨u, hu⟩ := hω
  have h2 : maximizers (U ω) (mixMenus a A {r}) =
      (maximizers (U ω) A).image fun q => mix a q r := by
    rw [hu, maximizers_mixMenus h0 h1, maximizers_singleton]
    ext q
    simp [mem_mixMenus]
  have h3 : ((maximizers (U ω) A).image fun q => mix a q r).card = (maximizers (U ω) A).card :=
    Finset.card_image_of_injective _ fun q q' h => mix_left_injective h0 h
  have h4 : mix a p r ∈ (maximizers (U ω) A).image (fun q => mix a q r) ↔
      p ∈ maximizers (U ω) A := by
    constructor
    · intro h
      obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
      rwa [← mix_left_injective h0 e]
    · exact fun h => Finset.mem_image_of_mem _ h
  simp only [uniformChoice, h2, h3, h4]

/-- The midpoint of two different lotteries is not an extreme point of the menu of the three. -/
theorem midpoint_not_extreme [DecidableEq (Lottery Z)] {p q : Lottery Z} (hpq : p ≠ q) :
    ¬ IsExtremeIn {p, q, mix CE.StochasticChoice.half p q} (mix CE.StochasticChoice.half p q) := by
  have hc : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  have hp : p ≠ mix CE.StochasticChoice.half p q := fun e => hpq (by
    refine lottery_ext fun z => ?_
    have := congrArg (fun r : Lottery Z => r.weights z) e
    simp only [mix_weights, hc] at this
    linarith)
  have hq : q ≠ mix CE.StochasticChoice.half p q := fun e => hpq (by
    refine lottery_ext fun z => ?_
    have := congrArg (fun r : Lottery Z => r.weights z) e
    simp only [mix_weights, hc] at this
    linarith)
  intro h
  refine h.2 ?_
  have e : (mix CE.StochasticChoice.half p q).weights =
      (1 / 2 : ℝ) • p.weights + (1 / 2 : ℝ) • q.weights := by
    ext z
    rw [mix_weights, hc, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [e]
  have hmem : ∀ s : Lottery Z, s ∈ ({p, q, mix CE.StochasticChoice.half p q} : Finset (Lottery Z)) →
      s ≠ mix CE.StochasticChoice.half p q → s.weights ∈ (fun q : Lottery Z => q.weights) ''
        {r : Lottery Z | r ∈ ({p, q, mix CE.StochasticChoice.half p q} : Finset (Lottery Z)) ∧
          r ≠ mix CE.StochasticChoice.half p q} := fun s h1 h2 => ⟨s, ⟨h1, h2⟩, rfl⟩
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (hmem p (by simp) hp))
    (subset_convexHull ℝ _ (hmem q (by simp) hq)) (by norm_num) (by norm_num) (by norm_num)

/-- **Uniform tie-breaking violates Extremeness if there are ties** (Strzalecki, p. 55, footnote 7,
"why?"): if the random expected utility is indifferent between two different lotteries with positive
probability, then their midpoint is chosen with positive probability from the menu of the three.
Hence Extremeness holds iff the random expected utility is proper. -/
theorem claim_4_4_uniform_extremeness_iff (h : UniformTieRep P U ρ)
    (hU : ∀ᵐ ω ∂P, IsEUFunction (U ω)) : Extremeness ρ ↔ IsProper P U := by
  classical
  have := h.isProb
  constructor
  · intro he
    refine isProper_iff.2 fun p q hpq => ?_
    let r := mix CE.StochasticChoice.half p q
    let A : Finset (Lottery Z) := {p, q, r}
    have hr : r ∈ A := by simp [A]
    have h1 := (extremeness_iff ρ).1 he A r hr (midpoint_not_extreme hpq)
    rw [h.prob_eq A r hr, integral_eq_zero_iff_of_nonneg (fun ω => uniformChoice_nonneg _ _ _)
      (integrable_uniformChoice h.measurable A r)] at h1
    filter_upwards [h1, hU] with ω hω hu heq
    obtain ⟨u, hu⟩ := hu
    have h2 : r ∈ maximizers (U ω) A := by
      refine mem_maximizers.2 ⟨hr, fun s hs => ?_⟩
      have h3 : U ω r = U ω p := by
        have hc : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
        rw [hu] at heq ⊢
        rw [EU_mix, ← heq, hc]
        ring
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact h3.ge
      · rw [h3, heq]
      · exact le_rfl
    have h4 : uniformChoice (U ω) A r = 0 := hω
    rw [uniformChoice, ite_eq_left h2, inv_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h4
    rw [h4] at h2
    exact absurd h2 (Finset.notMem_empty _)
  · intro hp
    have hru := ruRep_scfOfProper P U h.measurable hp
    have e : ρ = scfOfProper P U h.measurable hp := SCF.ext_of_mem fun A p hpA => by
      rw [h.prob_eq A p hpA, hru.uniformTieRep.prob_eq A p hpA]
    rw [e]
    exact (REURep.mk hru hU).extremeness

/-- An improper random expected utility exists as soon as there are two prizes: total indifference.
With uniform tie-breaking it satisfies Linearity and violates Extremeness. -/
theorem claim_4_4_uniform_instance [Nontrivial Z] :
    ∃ (ρ : SCF (Lottery Z)) (U : Unit → Lottery Z → ℝ), UniformTieRep (Measure.dirac ()) U ρ ∧
      (∀ ω, IsEUFunction (U ω)) ∧ Linearity ρ ∧ ¬ Extremeness ρ := by
  have hm : Measurable fun (_ : Unit) => EU (fun _ : Z => (0 : ℝ)) := measurable_const
  obtain ⟨ρ, h⟩ := claim_1_6_uniform_well_defined (Measure.dirac ()) hm
  have hU : ∀ᵐ ω ∂(Measure.dirac ()), IsEUFunction ((fun (_ : Unit) =>
      EU (fun _ : Z => (0 : ℝ))) ω) := Filter.Eventually.of_forall fun _ => ⟨_, rfl⟩
  refine ⟨ρ, _, h, fun _ => ⟨_, rfl⟩, claim_4_4_uniform_linearity h hU, fun he => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have h1 := isProper_iff.1 ((claim_4_4_uniform_extremeness_iff h hU).1 he) _ _
    (pointMass_injective.ne hxy)
  rw [ae_dirac_eq] at h1
  exact h1 (by simp only [EU_const])

/-! ### Countably additive tie-breakers -/

/-- **Countably additive tie-breakers** (Strzalecki, p. 55): a random expected utility with a
tie-breaker in the sense of Section 1.6, where both are countably additive, is a special case of a
finitely additive random expected utility with a tie-breaker. -/
theorem claim_4_4_countably_additive_tie {Ψ : Type*} [MeasurableSpace Ψ]
    {Q : Measure Ψ} {W : Ψ → Lottery Z → ℝ} (h : TieBreakerRep P Q U W ρ)
    (hU : ∀ᵐ ω ∂P, IsEUFunction (U ω)) (hW : ∀ᵐ ψ ∂Q, IsEUFunction (W ψ)) :
    ∃ m t, FinAddTieBreakerRep m t ρ := by
  classical
  have := h.isProb
  have := h.isProb_tie
  let v : Ω → Z → ℝ := fun ω z => U ω (pointMass z)
  let w : Ψ → Z → ℝ := fun ψ z => W ψ (pointMass z)
  have hv : Measurable v := measurable_pi_iff.2 fun z => measurable_pi_iff.1 h.measurable _
  have hw : Measurable w := measurable_pi_iff.2 fun z => measurable_pi_iff.1 h.measurable_tie _
  have aux : ∀ V : Lottery Z → ℝ, IsEUFunction V → V = EU fun z => V (pointMass z) := by
    rintro _ ⟨u, rfl⟩
    congr 1
    funext z
    exact (EU_pointMass u z).symm
  refine ⟨(P.map v).real, (Q.map w).real, isFinAddProb_of_measure _, isFinAddProb_of_measure _,
    fun p q hpq => ?_, fun A p hp => ?_⟩
  · rw [map_measureReal_apply hw (measurableSet_of_mem_algebra (tieSet_mem p q)), measureReal_def,
      ENNReal.toReal_eq_zero_iff]
    refine Or.inl (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [isProper_iff.1 h.proper p q hpq, hW] with ψ h1 h2 h3
    refine h1 ?_
    rw [aux _ h2]
    exact h3
  · rw [h.prob_eq A p hp, real_tieEvent h.measurable h.measurable_tie]
    have h1 : ∀ᵐ ω ∂P, Q.real {ψ | (ω, ψ) ∈ tieEvent U W A p} =
        ∑ B ∈ A.powerset with p ∈ B, ({ω | maximizers (EU (v ω)) A = B} : Set Ω).indicator
          (fun _ => (Q.map w).real (bernoulliEvent B p)) ω := by
      filter_upwards [hU] with ω hω
      have e : maximizers (U ω) A = maximizers (EU (v ω)) A := by rw [aux _ hω]
      have h2 : ∀ B, ({ω | maximizers (EU (v ω)) A = B} : Set Ω).indicator
          (fun _ => (Q.map w).real (bernoulliEvent B p)) ω =
            if maximizers (EU (v ω)) A = B then (Q.map w).real (bernoulliEvent B p) else 0 :=
        fun B => Set.indicator_apply _ _ _
      simp only [h2]
      rw [Finset.sum_ite_eq]
      split_ifs with h3
      · have hpM := (Finset.mem_filter.1 h3).2
        rw [map_measureReal_apply hw (measurableSet_bernoulliEvent _ p)]
        refine measureReal_congr ?_
        filter_upwards [hW] with ψ hψ
        refine propext ?_
        change (p ∈ maximizers (U ω) A ∧ ∀ q ∈ maximizers (U ω) A, W ψ q ≤ W ψ p) ↔
          ∀ q ∈ maximizers (EU (v ω)) A, EU (w ψ) q ≤ EU (w ψ) p
        rw [e, aux _ hψ]
        exact ⟨fun h => h.2, fun h => ⟨hpM, h⟩⟩
      · have hpM : p ∉ maximizers (EU (v ω)) A := fun h' => h3 (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 fun q hq => (mem_maximizers.1 hq).1, h'⟩)
        have h4 : {ψ | (ω, ψ) ∈ tieEvent U W A p} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ψ hψ => hpM (e ▸ hψ.1)
        rw [h4, measureReal_empty]
    have hS : ∀ B, MeasurableSet {ω | maximizers (EU (v ω)) A = B} := fun B =>
      hv (measurableSet_of_mem_algebra (maximizers_event_mem (Z := Z) (A := A) (B := B)))
    rw [integral_congr_ae h1, integral_finsetSum _ fun B _ =>
      (integrable_const _).indicator (hS B)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [integral_indicator_const _ (hS B), smul_eq_mul, map_measureReal_apply hv
      (measurableSet_of_mem_algebra maximizers_event_mem)]
    rfl

/-! ### Separating menus -/

/-- **Separating menus** (Strzalecki, p. 56; Ahn and Sarver, 2013): for finitely many nonconstant
Bernoulli utilities `u i`, no two of which represent the same preference, there are lotteries `p i`
such that `p i` is the unique best element of the menu `{p j : j}` for the utility `u i`. -/
theorem claim_4_4_separating_menu [Finite Z] {ι : Type*} [Finite ι] (u : ι → Z → ℝ)
    (h1 : ∀ i, ∃ x y, u i x ≠ u i y)
    (h2 : ∀ i j, i ≠ j → ¬ ∃ k > 0, ∃ c, ∀ z, u i z = k * u j z + c) :
    ∃ p : ι → Lottery Z, ∀ i j, j ≠ i → EU (u i) (p j) < EU (u i) (p i) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have := Fintype.ofFinite Z
  have hZ : Nonempty Z := ⟨(h1 i₀).choose⟩
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- centred utilities and their norms
  let b : ι → ℝ := fun i => (∑ z, u i z) / Fintype.card Z
  let v : ι → Z → ℝ := fun i z => u i z - b i
  have hv : ∀ i, ∑ z, v i z = 0 := fun i => by
    simp only [v, b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hN : ∀ i, 0 < ∑ z, v i z ^ 2 := fun i => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun z _ => sq_nonneg _) fun e => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (v i z)).1 e.symm
    obtain ⟨x, y, hxy⟩ := h1 i
    have hx := pow_eq_zero_iff two_ne_zero |>.1 (h3 x (Finset.mem_univ x))
    have hy := pow_eq_zero_iff two_ne_zero |>.1 (h3 y (Finset.mem_univ y))
    exact hxy (by simp only [v] at hx hy; linarith)
  let n : ι → ℝ := fun i => √(∑ z, v i z ^ 2)
  have hn0 : ∀ i, 0 < n i := fun i => Real.sqrt_pos.2 (hN i)
  have hn2 : ∀ i, ∑ z, v i z ^ 2 = n i ^ 2 := fun i => (Real.sq_sqrt (hN i).le).symm
  let w : ι → Z → ℝ := fun i z => (n i)⁻¹ * v i z
  have hw : ∀ i, ∑ z, w i z = 0 := fun i => by
    simp only [w, ← Finset.mul_sum, hv, mul_zero]
  have hw2 : ∀ i, ∑ z, w i z ^ 2 = 1 := fun i => by
    simp only [w, mul_pow, ← Finset.mul_sum, hn2]
    rw [← mul_pow, inv_mul_cancel₀ (hn0 i).ne', one_pow]
  obtain ⟨p, q, t, ht, hp⟩ := exists_directions hw
  refine ⟨p, fun i j hji => ?_⟩
  -- the utility gain over the common lottery
  have hEU : ∀ k, EU (u i) (p k) = EU (u i) q + t * (n i * ∑ z, w i z * w k z) := by
    intro k
    have h3 : ∑ z, u i z * w k z = n i * ∑ z, w i z * w k z := by
      have h4 : ∀ z, u i z * w k z = n i * (w i z * w k z) + b i * w k z := fun z => by
        have h5 : n i * w i z = u i z - b i := by
          simp only [w]
          rw [← mul_assoc, mul_inv_cancel₀ (hn0 i).ne', one_mul]
        linear_combination -(w k z) * h5
      rw [Finset.sum_congr rfl fun z _ => h4 z, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hw, mul_zero, add_zero]
    rw [← h3, EU_eq_fintype, EU_eq_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := hp k z
    have h5 : (p k).weights z = q.weights z + t * w k z := by linarith
    rw [h5]
    ring
  have hself : ∑ z, w i z * w i z = 1 := by
    rw [← hw2 i]
    exact Finset.sum_congr rfl fun z _ => (sq _).symm
  -- the scalar product of two different unit vectors is less than one
  have hlt : ∑ z, w i z * w j z < 1 := by
    have h3 : ∑ z, (w i z - w j z) ^ 2 = 2 - 2 * ∑ z, w i z * w j z := by
      have h4 : ∀ z, (w i z - w j z) ^ 2 = w i z ^ 2 + w j z ^ 2 - 2 * (w i z * w j z) :=
        fun z => by ring
      rw [Finset.sum_congr rfl fun z _ => h4 z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hw2, hw2, ← Finset.mul_sum]
      norm_num
    have h4 : 0 ≤ ∑ z, (w i z - w j z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    refine lt_of_le_of_ne (by linarith) fun e => h2 i j hji.symm ?_
    rw [e] at h3
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (w i z - w j z)).1
      (h3.trans (by norm_num))
    refine ⟨n i * (n j)⁻¹, mul_pos (hn0 i) (inv_pos.2 (hn0 j)), b i - n i * (n j)⁻¹ * b j,
      fun z => ?_⟩
    have h6 : w i z = w j z := by
      have := pow_eq_zero_iff two_ne_zero |>.1 (h5 z (Finset.mem_univ z))
      linarith
    have h7 : v i z = n i * w i z := by
      simp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ (hn0 i).ne', one_mul]
    have h8 : u i z = v i z + b i := by simp [v]
    rw [h8, h7, h6]
    simp only [w, v]
    ring
  rw [hEU, hEU, hself]
  have h3 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (hn0 i)) ht
  linarith

open Classical in
/-- **A separating menu reveals the probability of each utility** (Strzalecki, p. 56): if the
utility `u i` has probability `c i`, then `ρ(p i, {p j : j}) = c i`, whatever the tie-breaker is. -/
theorem claim_4_4_separating_probability [Finite Z] {ι : Type*} [Fintype ι]
    {u : ι → Z → ℝ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {t : Set (Z → ℝ) → ℝ} (h : FinAddTieBreakerRep
      (Measure.sum fun i => ENNReal.ofReal (c i) • Measure.dirac (u i)).real t ρ)
    {p : ι → Lottery Z} (hp : ∀ i j, j ≠ i → EU (u i) (p j) < EU (u i) (p i)) (i : ι) :
    ρ.P (Finset.univ.image p) (p i) = c i := by
  let A : Finset (Lottery Z) := Finset.univ.image p
  have hA : ∀ j, p j ∈ A := fun j => Finset.mem_image_of_mem p (Finset.mem_univ j)
  have hinj : Function.Injective p := fun j k e => by
    by_contra hjk
    have := hp j k (Ne.symm hjk)
    rw [e] at this
    exact lt_irrefl _ this
  have hmax : ∀ j, maximizers (EU (u j)) A = {p j} := fun j => by
    ext q
    rw [mem_maximizers, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hq'⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      by_contra hne
      exact absurd (hq' _ (hA j)) (not_le.2 (hp j k fun e => hne (by rw [e])))
    · rintro rfl
      refine ⟨hA j, fun q hq => ?_⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      by_cases hk : k = j
      · rw [hk]
      · exact (hp j k hk).le
  have hm : ∀ B, (Measure.sum fun i => ENNReal.ofReal (c i) • Measure.dirac (u i)).real
      {v | maximizers (EU v) A = B} = ∑ j, if {p j} = B then c j else 0 := by
    intro B
    have hS := measurableSet_of_mem_algebra (maximizers_event_mem (Z := Z) (A := A) (B := B))
    rw [measureReal_def, Measure.sum_apply _ hS, tsum_fintype]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ hS, Set.indicator_apply,
      Set.mem_ofPred_eq, hmax, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [ENNReal.toReal_sum fun j _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ENNReal.toReal_ofReal (hc j)
    · rfl
  have ht : t (bernoulliEvent {p i} (p i)) = 1 := by
    have e : bernoulliEvent {p i} (p i) = Set.univ := Set.eq_univ_of_forall fun v q hq => by
      rw [Finset.mem_singleton.1 hq]
    rw [e, h.tie_prob.univ]
  rw [h.prob_eq A _ (hA i), Finset.sum_eq_single_of_mem {p i} (by simp [hA]) fun B hB hne => ?_, hm,
    ht, mul_one, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_]
  · simp
  · rw [ite_eq_right]
    exact fun e => hj (hinj (Finset.singleton_injective e))
  · rw [hm, Finset.sum_eq_zero fun j _ => ?_, zero_mul]
    rw [ite_eq_right]
    rintro rfl
    have h3 := Finset.mem_singleton.1 (Finset.mem_filter.1 hB).2
    exact hne (by rw [h3])

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The difference of two independent shocks

Background for Strzalecki, *Stochastic Choice Theory*, Sections 4.5-4.6 (pp. 56-59). In an additive
random expected utility with i.i.d. shocks, the probability that `p` is chosen over `q` is a
function of the difference `d = E_p v - E_q v`: it is the probability `gap ν d` that the difference
of two independent draws from the distribution `ν` of the shocks is at most `d`.

For every distribution without atoms, `gap ν` is continuous and increasing, `gap ν 0 = 1/2`,
`gap ν d + gap ν (-d) = 1`, and `gap ν d > 1/2` for every `d > 0`, however large the gaps in the
support of `ν` are. If every open interval has positive probability, then `gap ν` is strictly
increasing and its values are strictly between zero and one.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

/-- The probability that the difference of two independent draws from `ν` is at most `d`. -/
noncomputable def gap (ν : Measure ℝ) (d : ℝ) : ℝ := (ν.prod ν).real {x | x.2 - x.1 ≤ d}

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem measurableSet_gap (d : ℝ) : MeasurableSet {x : ℝ × ℝ | x.2 - x.1 ≤ d} :=
  measurableSet_le (measurable_snd.sub measurable_fst) measurable_const

theorem gap_mono : Monotone (gap ν) := fun _ _ h =>
  measureReal_mono fun _ (hx : _ ≤ _) => hx.trans h

omit [IsProbabilityMeasure ν] in
theorem gap_nonneg (d : ℝ) : 0 ≤ gap ν d := measureReal_nonneg

theorem gap_le_one (d : ℝ) : gap ν d ≤ 1 := measureReal_le_one

/-- The increase of `gap` is the probability of a strip. -/
theorem gap_sub_gap {d d' : ℝ} (h : d ≤ d') :
    gap ν d' - gap ν d = (ν.prod ν).real {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} := by
  have e : {x : ℝ × ℝ | x.2 - x.1 ≤ d'} =
      {x | x.2 - x.1 ≤ d} ∪ {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      rcases le_or_gt (x.2 - x.1) d with h' | h'
      exacts [Or.inl h', Or.inr ⟨h', hx⟩]
    · rintro (hx | hx)
      exacts [hx.trans h, hx.2]
  have hd : Disjoint {x : ℝ × ℝ | x.2 - x.1 ≤ d} {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} :=
    Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1)
  have hm : MeasurableSet {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} :=
    (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)).inter
      (measurableSet_gap d')
  rw [gap, gap, e, measureReal_union hd hm, add_sub_cancel_left]

/-- Lines of slope one have probability zero if there are no atoms. -/
theorem prod_line_null [NullSingletonClass ν] (d : ℝ) : (ν.prod ν) {x | x.2 - x.1 = d} = 0 := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.2 - x.1 = d} :=
    measurableSet_eq_fun (measurable_snd.sub measurable_fst) measurable_const
  rw [Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have e : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 = d} = {x + d} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  change ν (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 = d}) = 0
  rw [e, measure_singleton]

/-- The difference of two independent draws has a symmetric distribution. -/
theorem gap_add_neg [NullSingletonClass ν] (d : ℝ) : gap ν d + gap ν (-d) = 1 := by
  have h1 : gap ν (-d) = (ν.prod ν).real {x | d ≤ x.2 - x.1} := by
    have hm : MeasurableSet {x : ℝ × ℝ | d ≤ x.2 - x.1} :=
      measurableSet_le measurable_const (measurable_snd.sub measurable_fst)
    rw [gap]
    conv_rhs => rw [← Measure.prod_swap, map_measureReal_apply measurable_swap hm]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap]
    constructor <;> intro h <;> linarith
  have h2 : (ν.prod ν).real {x | d ≤ x.2 - x.1} =
      (ν.prod ν).real {x : ℝ × ℝ | x.2 - x.1 ≤ d}ᶜ := by
    refine measureReal_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (prod_line_null ν d)] with x hx
    refine propext ?_
    change d ≤ x.2 - x.1 ↔ ¬ x.2 - x.1 ≤ d
    rw [not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => hx e.symm, le_of_lt⟩
  rw [h1, h2, gap, probReal_compl_eq_one_sub (measurableSet_gap d)]
  ring

theorem gap_zero [NullSingletonClass ν] : gap ν 0 = 1 / 2 := by
  have := gap_add_neg ν 0
  rw [neg_zero] at this
  linarith

/-- **Two independent draws are close to each other with positive probability**, for every
distribution: some interval of length `d` has positive probability. -/
theorem prod_near_pos {d : ℝ} (hd : 0 < d) : 0 < (ν.prod ν).real {x | |x.2 - x.1| < d} := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ν (Set.Ico (n • d) ((n + 1) • d)) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := measure_iUnion_null h
    rw [iUnion_Ico_zsmul hd, measure_univ] at h1
    exact one_ne_zero h1
  have hsub : Set.Ico (n • d) ((n + 1) • d) ×ˢ Set.Ico (n • d) ((n + 1) • d) ⊆
      {x : ℝ × ℝ | |x.2 - x.1| < d} := by
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    have e : (n + 1) • d = n • d + d := by rw [add_smul, one_smul]
    rw [e] at h2 h4
    change |y - x| < d
    rw [abs_lt]
    constructor <;> linarith
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨lt_of_lt_of_le ?_ (measure_mono hsub), measure_lt_top _ _⟩
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.2 (mul_ne_zero hn hn)

/-- **The better alternative is chosen with probability more than one half**, for every
distribution without atoms. -/
theorem gap_gt_half [NullSingletonClass ν] {d : ℝ} (hd : 0 < d) : 1 / 2 < gap ν d := by
  have h1 := gap_sub_gap ν (show -d ≤ d by linarith)
  have h2 : (ν.prod ν).real {x | |x.2 - x.1| < d} ≤
      (ν.prod ν).real {x | -d < x.2 - x.1 ∧ x.2 - x.1 ≤ d} :=
    measureReal_mono fun x (hx : |x.2 - x.1| < d) => ⟨(abs_lt.1 hx).1, (abs_lt.1 hx).2.le⟩
  have h3 := prod_near_pos ν hd
  have h4 := gap_add_neg ν d
  linarith

theorem half_le_gap_iff [NullSingletonClass ν] {d : ℝ} : 1 / 2 ≤ gap ν d ↔ 0 ≤ d := by
  constructor
  · intro h
    by_contra hd
    have h1 := gap_gt_half ν (show 0 < -d by linarith)
    have h2 := gap_add_neg ν d
    linarith
  · intro h
    rw [← gap_zero ν]
    exact gap_mono ν h

/-- The probability is a continuous function of the difference. -/
theorem continuous_gap [NullSingletonClass ν] : Continuous (gap ν) := by
  refine continuous_iff_continuousAt.2 fun d₀ => ?_
  have e : gap ν = fun d => ∫ x, ({x | x.2 - x.1 ≤ d} : Set (ℝ × ℝ)).indicator 1 x ∂ν.prod ν :=
    funext fun d => (integral_indicator_one (measurableSet_gap d)).symm
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun d =>
      (measurable_one.indicator (measurableSet_gap d)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun d => Filter.Eventually.of_forall fun x => ?_
    refine (norm_indicator_le_norm_self _ _).trans ?_
    simp
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (prod_line_null ν d₀)] with x hx
    have hne : x.2 - x.1 ≠ d₀ := hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [lt_mem_nhds h] with d hd
      rw [Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.2 - x.1 ≤ d₀} from h.le),
        Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.2 - x.1 ≤ d} from hd.le)]
    · filter_upwards [gt_mem_nhds h] with d hd
      rw [Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | x.2 - x.1 ≤ d₀} from not_le.2 h),
        Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | x.2 - x.1 ≤ d} from not_le.2 hd)]

/-- With full support the probability is strictly increasing in the difference. -/
theorem gap_strictMono [ν.IsOpenPosMeasure] : StrictMono (gap ν) := by
  intro d d' h
  have ho : IsOpen {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
      (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)
  have hne : ({x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, (d + d') / 2), by
      change d < (d + d') / 2 - 0 ∧ (d + d') / 2 - 0 < d'
      constructor <;> linarith⟩
  have h1 : 0 < (ν.prod ν).real {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨ho.measure_pos _ hne, measure_lt_top _ _⟩
  have h2 := gap_sub_gap ν h.le
  have h3 : (ν.prod ν).real {x : ℝ × ℝ | d < x.2 - x.1 ∧ x.2 - x.1 < d'} ≤
      (ν.prod ν).real {x | d < x.2 - x.1 ∧ x.2 - x.1 ≤ d'} :=
    measureReal_mono fun x hx => ⟨hx.1, hx.2.le⟩
  linarith

theorem gap_pos [ν.IsOpenPosMeasure] (d : ℝ) : 0 < gap ν d :=
  lt_of_le_of_lt (gap_nonneg ν (d - 1)) (gap_strictMono ν (by linarith))

theorem gap_lt_one [ν.IsOpenPosMeasure] (d : ℝ) : gap ν d < 1 :=
  lt_of_lt_of_le (gap_strictMono ν (show d < d + 1 by linarith)) (gap_le_one ν (d + 1))

/-- If the support of the shocks has length at most `d`, a difference of `d` decides for sure. -/
theorem gap_eq_one {a b d : ℝ} (h : ν (Set.Icc a b) = 1) (hd : b - a ≤ d) : gap ν d = 1 := by
  have h1 : (ν.prod ν) (Set.Icc a b ×ˢ Set.Icc a b) = 1 := by rw [Measure.prod_prod, h, one_mul]
  have h2 : (ν.prod ν) {x | x.2 - x.1 ≤ d} = 1 := by
    refine le_antisymm prob_le_one (h1 ▸ measure_mono ?_)
    rintro ⟨x, y⟩ ⟨⟨h3, -⟩, -, h4⟩
    change y - x ≤ d
    have h3' : a ≤ x := h3
    have h4' : y ≤ b := h4
    linarith
  rw [gap, measureReal_def, h2, ENNReal.toReal_one]

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Additive random expected utility

Strzalecki, *Stochastic Choice Theory*, Definition 4.13 (p. 52) and Section 4.5 (pp. 56-57):
expected utility plus a shock that is i.i.d. across lotteries.

* `IIDAREURep P v ε ν ρ`: the utility of the lottery `p` is `E_p v + ε(p)`, the shocks `ε(p)` are
  independent with the common distribution `ν`, and they are smooth. Such a representation exists
  for every `v` and every distribution `ν` with a density.
* `IIDAREURep.binary_eq`: the binary choice probabilities are `gap ν (E_p v - E_q v)`. Hence the
  stochastic preference `p ≽* q :⇔ ρ(p, q) ≥ 1/2` is the expected utility preference of `v`, which
  gives Axioms 4.20 and 4.21, and strong stochastic transitivity.
* `StochPref`, `WST`, `SST` are defined for an arbitrary set of alternatives (Sections 3.7 and 4.6).
* Positivity needs shocks with full support (`IIDAREURep.positivity`): without it, it can fail
  (`claim_4_6_positivity_printed_false`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

/-! ### Stochastic preference and stochastic transitivity -/

variable {X : Type u}

/-- The **stochastic preference** (Strzalecki, p. 56): `x ≽* y` iff `ρ(x, y) ≥ 1/2`. -/
def StochPref (ρ : SCF X) (x y : X) : Prop := 1 / 2 ≤ ρ.binary x y

/-- **Weak stochastic transitivity** (Strzalecki, p. 58): the stochastic preference is
transitive. -/
def WST (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z → StochPref ρ x z

/-- **Strong stochastic transitivity** (Strzalecki, p. 58): if `ρ(x, y) ≥ 1/2` and `ρ(y, z) ≥ 1/2`,
then `ρ(x, z) ≥ max (ρ(x, y), ρ(y, z))`. -/
def SST (ρ : SCF X) : Prop := ∀ x y z, StochPref ρ x y → StochPref ρ y z →
  max (ρ.binary x y) (ρ.binary y z) ≤ ρ.binary x z

theorem SST.wst {ρ : SCF X} (h : SST ρ) : WST ρ := fun x y z h1 h2 =>
  (h1.trans (le_max_left _ _)).trans (h x y z h1 h2)

/-! ### Definition 4.13 -/

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Z → ℝ}
  {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} {ρ : SCF (Lottery Z)}

variable (P v ε ν ρ) in
/-- **Definition 4.13** (Strzalecki, p. 52): `ρ` is represented by the **additive random expected
utility** `U(p) = E_p v + ε(p)`, where the smooth shocks `ε(p)` are independent across lotteries
with the common distribution `ν`. -/
structure IIDAREURep : Prop where
  aru : ARURep P (EU v) ε ρ
  indep : iIndepFun (fun p ω => ε ω p) P
  law : ∀ p, P.map (fun ω => ε ω p) = ν

/-- **Definition 4.13** (Strzalecki, p. 52): `ρ` has an i.i.d. additive random expected utility
representation, the book's `ρ ∼ i.i.d. AREU`. -/
def HasIIDAREU (ρ : SCF (Lottery Z)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : Z → ℝ) (ε : Ω → Lottery Z → ℝ)
    (ν : Measure ℝ), IIDAREURep P v ε ν ρ

/-- **I.i.d. AREU is a special case of ARU, and hence of RU** (Strzalecki, p. 52). -/
theorem HasIIDAREU.hasRU : HasIIDAREU ρ → HasRU ρ :=
  fun ⟨Ω, m, P, _, _, _, h⟩ => ⟨Ω, m, P, _, h.aru.ru⟩

/-- **I.i.d. additive random expected utilities exist** for every Bernoulli utility `v` and every
distribution `ν` of the shocks that has a density. -/
theorem exists_iidAREURep (v : Z → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ν ≪ volume) :
    ∃ ρ : SCF (Lottery Z), IIDAREURep (Measure.infinitePi fun _ : Lottery Z => ν) v
      (fun e => e) ν ρ := by
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := Lottery Z) ν
  obtain ⟨ρ, hρ⟩ := exists_aruRep (Measure.infinitePi fun _ : Lottery Z => ν)
    (ε := fun e : Lottery Z → ℝ => e) measurable_id
    (isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by rwa [hlaw x]) (EU v)
  exact ⟨ρ, hρ, hind, hlaw⟩

namespace IIDAREURep

theorem measurable_shock (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) :
    Measurable fun ω => ε ω p := measurable_pi_iff.1 h.aru.measurable p

/-- There is at least one lottery, because the shocks have a distribution. -/
theorem isProbabilityMeasure (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) :
    IsProbabilityMeasure ν := by
  have := h.aru.ru.isProb
  rw [← h.law p]
  exact (Measure.isProbabilityMeasure_map_iff (h.measurable_shock p).aemeasurable).2 inferInstance

/-- The distribution of the shocks has a density. -/
theorem absolutelyContinuous (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) : ν ≪ volume := by
  let A : Finset (Lottery Z) := {p}
  have hp : p ∈ A := Finset.mem_singleton_self p
  have h1 := (h.aru.smooth A).map (measurable_pi_apply (⟨p, hp⟩ : A))
  have h2 : Measurable fun ω (x : A) => ε ω x := measurable_pi_iff.2 fun x => h.measurable_shock x
  rw [Measure.map_map (measurable_pi_apply _) h2] at h1
  rw [← h.law p]
  refine h1.trans ?_
  rw [volume_pi]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : A => (volume : Measure ℝ))
    ⟨p, hp⟩).absolutelyContinuous

theorem nullSingletonClass (h : IIDAREURep P v ε ν ρ) (p : Lottery Z) : NullSingletonClass ν :=
  ⟨fun x => h.absolutelyContinuous p (measure_singleton x)⟩

/-- The joint distribution of the shocks of two different lotteries. -/
theorem map_pair (h : IIDAREURep P v ε ν ρ) {p q : Lottery Z} (hpq : p ≠ q) :
    P.map (fun ω => (ε ω p, ε ω q)) = ν.prod ν := by
  have := h.aru.ru.isProb
  rw [(indepFun_iff_map_prod_eq_prod_map_map (h.measurable_shock p).aemeasurable
    (h.measurable_shock q).aemeasurable).1 (h.indep.indepFun hpq), h.law, h.law]

/-- **Binary choice probabilities depend on the difference of the expected utilities**: `ρ(p, q)` is
the probability that the difference of two independent shocks is at most `E_p v - E_q v`. -/
theorem binary_eq (h : IIDAREURep P v ε ν ρ) (p q : Lottery Z) :
    ρ.binary p q = gap ν (EU v p - EU v q) := by
  classical
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  by_cases hpq : p = q
  · rw [hpq, SCF.binary_self, sub_self, gap_zero]
  · rw [ρ.binary_of_ne hpq, h.aru.ru.prob_eq _ p (by simp), gap, ← h.map_pair hpq,
      map_measureReal_apply ((h.measurable_shock p).prodMk (h.measurable_shock q))
        (measurableSet_gap _)]
    congr 1
    ext ω
    simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, true_and]
    constructor <;> intro h <;> linarith

/-- **The stochastic preference is the expected utility preference of `v`**. -/
theorem representsPref (h : IIDAREURep P v ε ν ρ) : RepresentsPref (EU v) (StochPref ρ) := by
  intro p q
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  rw [StochPref, h.binary_eq, half_le_gap_iff, sub_nonneg]

/-- **Axiom 4.20, Stochastic Independence** (Strzalecki, p. 56), holds in every i.i.d. AREU: the
stochastic preference satisfies the vNM Independence axiom 4.2. -/
theorem claim_4_5_stochastic_independence (h : IIDAREURep P v ε ν ρ) :
    VNMIndependence (StochPref ρ) := h.representsPref.vnmIndependence

/-- **Axiom 4.21, Stochastic Continuity** (Strzalecki, p. 56), holds in every i.i.d. AREU: the
stochastic preference satisfies the Archimedean axiom 4.3. -/
theorem claim_4_5_stochastic_continuity (h : IIDAREURep P v ε ν ρ) :
    ArchimedeanContinuity (StochPref ρ) := h.representsPref.archimedean

/-- **I.i.d. AREU satisfies strong stochastic transitivity** (Strzalecki, p. 58, Table 4.1). -/
theorem claim_4_6_sst (h : IIDAREURep P v ε ν ρ) : SST ρ := by
  intro p q r h1 h2
  have := h.isProbabilityMeasure p
  rw [h.representsPref] at h1 h2
  rw [h.binary_eq, h.binary_eq, h.binary_eq]
  exact max_le (gap_mono ν (by linarith)) (gap_mono ν (by linarith))

/-- **Positivity of i.i.d. AREU** (Strzalecki, p. 58, Table 4.1), if every open interval has
positive probability under the distribution of the shocks. -/
theorem positivity [ν.IsOpenPosMeasure] (h : IIDAREURep P v ε ν ρ) : Positivity ρ := by
  classical
  intro A p hp
  have := h.isProbabilityMeasure p
  have hm : Measurable fun ω (x : A) => ε ω x := measurable_pi_iff.2 fun x => h.measurable_shock x
  have hmap : P.map (fun ω (x : A) => ε ω x) = Measure.pi fun _ : A => ν := by
    rw [map_restrict_independent h.indep h.measurable_shock A]
    simp only [h.law]
  let O : Set (A → ℝ) := {e | ∀ q : A, q ≠ ⟨p, hp⟩ → EU v q + e q < EU v p + e ⟨p, hp⟩}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)
  have hne : O.Nonempty := by
    refine ⟨fun q => if q = ⟨p, hp⟩ then 1 else EU v p - EU v q, fun q hq => ?_⟩
    simp only [hq, ↓reduceIte]
    linarith
  have h1 := hO.measure_pos (Measure.pi fun _ : A => ν) hne
  rw [← hmap, Measure.map_apply hm hO.measurableSet] at h1
  have := h.aru.ru.isProb
  rw [h.aru.ru.prob_eq A p hp, measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨h1.trans_le (measure_mono fun ω hω q hq => ?_), measure_lt_top _ _⟩
  by_cases hqp : q = p
  · rw [hqp]
  · exact (hω ⟨q, hq⟩ fun e => hqp (congrArg Subtype.val e)).le

end IIDAREURep

/-! ### Instances -/

/-- The uniform distribution on the unit interval, a distribution of shocks with a density but
without full support. -/
noncomputable abbrev uniformShock : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem uniformShock_facts : IsProbabilityMeasure uniformShock ∧ uniformShock ≪ volume ∧
    uniformShock (Set.Icc 0 1) = 1 := by
  have h1 : uniformShock (Set.Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    simp
  refine ⟨⟨?_⟩, Measure.restrict_le_self.absolutelyContinuous, h1⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- A probability distribution with a density and full support exists: the Gumbel distribution. -/
theorem fullSupport_instance : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧
    ν.IsOpenPosMeasure :=
  ⟨CE.StochasticChoice.gumbelMeasure 1, CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos,
    gumbel_absolutelyContinuous, volume_absolutelyContinuous_gumbel.isOpenPosMeasure⟩

/-- **I.i.d. AREU with Positivity** exist for every Bernoulli utility `v`. -/
theorem claim_4_6_positivity_instance (v : Z → ℝ) : ∃ (ν : Measure ℝ) (ρ : SCF (Lottery Z)),
    IsProbabilityMeasure ν ∧ IIDAREURep (Measure.infinitePi fun _ : Lottery Z => ν) v (fun e => e)
      ν ρ ∧ HasIIDAREU ρ ∧ Positivity ρ := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨ρ, h⟩ := exists_iidAREURep v ν h2
  exact ⟨ν, ρ, h1, h, ⟨_, _, _, _, _, _, h⟩, h.positivity⟩

/-- **Positivity can fail in i.i.d. AREU** (Strzalecki, p. 58, Table 4.1): if the shocks are
uniformly distributed on the unit interval and the prize `x` has a Bernoulli utility that is larger
by one than that of `y`, then `y` is never chosen over `x`. -/
theorem claim_4_6_positivity_printed_false {x y : Z} (hxy : x ≠ y) :
    ∃ ρ : SCF (Lottery Z), HasIIDAREU ρ ∧ ¬ Positivity ρ := by
  classical
  obtain ⟨h1, h2, h3⟩ := uniformShock_facts
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z => if z = x then (1 : ℝ) else 0) uniformShock h2
  refine ⟨ρ, ⟨_, _, _, _, _, _, h⟩, fun hp => ?_⟩
  have hne : pointMass x ≠ pointMass y := pointMass_injective.ne hxy
  have h4 : ρ.binary (pointMass x) (pointMass y) = 1 := by
    rw [h.binary_eq, EU_pointMass, EU_pointMass]
    exact gap_eq_one _ h3 (by simp [hxy.symm])
  have h5 := hp {pointMass y, pointMass x} (pointMass y) (by simp)
  have h6 := ρ.binary_add (pointMass x) (pointMass y)
  rw [ρ.binary_of_ne hne.symm] at h6
  linarith

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Luce expected utility

Strzalecki, *Stochastic Choice Theory*, Definition 4.22 and Proposition 4.23 (pp. 56-57), with the
proof of Appendix A.4.1. The set `Z` of prizes is arbitrary.

* `HasLEU ρ`: `ρ` is a Luce model with weights `w(p) = h(E_p v)`, where `h` is positive, and
  strictly increasing on the convex hull of the range of `v`.
* `proposition_4_23`: this holds iff `ρ` satisfies Positivity, Luce's IIA, Stochastic Independence
  and Stochastic Continuity.
* `claim_4_5_exponential`: for `h = exp` it is the i.i.d. additive random expected utility with
  Gumbel shocks.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {Z : Type u} {ρ : SCF (Lottery Z)}

/-- The expected utilities of lotteries fill the convex hull of the range of the Bernoulli
utility. -/
theorem range_EU (v : Z → ℝ) : Set.range (EU v) = convexHull ℝ (Set.range v) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨p, rfl⟩
    rw [EU_eq_support]
    exact (convex_convexHull ℝ _).sum_mem (fun z _ => p.weights_nonneg z)
      (weights_sum_eq_one (Finset.Subset.refl _)) fun z _ => subset_convexHull ℝ _ ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨pointMass z, EU_pointMass v z⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
    refine ⟨mix ⟨a, ha, by linarith⟩ p q, ?_⟩
    rw [EU_mix, smul_eq_mul, smul_eq_mul]
    change a * _ + (1 - a) * _ = _
    rw [← hab, add_sub_cancel_left]

/-- **Definition 4.22, Luce expected utility** (Strzalecki, p. 56), with the Bernoulli utility `v`
and the function `h`: `ρ(p, A) = h(E_p v) / ∑_{q ∈ A} h(E_q v)`. -/
structure LEURep (v : Z → ℝ) (h : ℝ → ℝ) (ρ : SCF (Lottery Z)) : Prop where
  pos : ∀ t, 0 < h t
  strictMono : StrictMonoOn h (convexHull ℝ (Set.range v))
  prob_eq : ∀ A : Finset (Lottery Z), ∀ p ∈ A, ρ.P A p = h (EU v p) / ∑ q ∈ A, h (EU v q)

/-- **Definition 4.22** (Strzalecki, p. 56): `ρ` has a Luce expected utility representation, the
book's `ρ ∼ LEU`. -/
def HasLEU (ρ : SCF (Lottery Z)) : Prop := ∃ v h, LEURep v h ρ

/-- In a Luce model, `x ≽* y` iff the weight of `x` is at least the weight of `y`. -/
theorem stochPref_luce {X : Type u} {ρ : SCF X} {w : X → ℝ}
    (h : CE.StochasticChoice.LuceIndex ρ w) (x y : X) : StochPref ρ x y ↔ w y ≤ w x := by
  classical
  have hw := CE.StochasticChoice.luce_index_pos h
  rw [StochPref]
  by_cases hxy : x = y
  · rw [hxy, ρ.binary_self]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · rw [ρ.binary_of_ne hxy, h.2 _ x (by simp), Finset.sum_pair hxy,
      div_le_div_iff₀ two_pos (add_pos (hw x) (hw y))]
    constructor <;> intro h' <;> linarith

theorem LEURep.luceIndex {v : Z → ℝ} {h : ℝ → ℝ} (H : LEURep v h ρ) :
    CE.StochasticChoice.LuceIndex ρ fun p => h (EU v p) :=
  ⟨fun _ => (H.pos _).le, H.prob_eq⟩

/-- The stochastic preference of a Luce expected utility is the expected utility preference. -/
theorem LEURep.representsPref {v : Z → ℝ} {h : ℝ → ℝ} (H : LEURep v h ρ) :
    RepresentsPref (EU v) (StochPref ρ) := by
  intro p q
  rw [stochPref_luce H.luceIndex]
  exact H.strictMono.le_iff_le (range_EU v ▸ Set.mem_range_self q)
    (range_EU v ▸ Set.mem_range_self p)

/-- **Proposition 4.23** (Strzalecki, p. 57; Dagsvik, 2008; proof in Appendix A.4.1): `ρ` has a Luce
expected utility representation iff it satisfies Positivity, Luce's IIA, Stochastic Independence
(Axiom 4.20) and Stochastic Continuity (Axiom 4.21). -/
theorem proposition_4_23 [DecidableEq (Lottery Z)] (ρ : SCF (Lottery Z)) : HasLEU ρ ↔
    (Positivity ρ ∧ ρ.LIIA) ∧ VNMIndependence (StochPref ρ) ∧
      ArchimedeanContinuity (StochPref ρ) := by
  classical
  constructor
  · rintro ⟨v, h, H⟩
    obtain ⟨h1, h2⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).1 ⟨_, H.luceIndex⟩
    exact ⟨⟨h2, h1⟩, H.representsPref.vnmIndependence, H.representsPref.archimedean⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨w, hw⟩ := (CE.StochasticChoice.claim_7_2_luce_iff_liia ρ).2 ⟨h2, h1⟩
    have hpos := CE.StochasticChoice.luce_index_pos hw
    have hrep : RepresentsPref w (StochPref ρ) := fun p q => stochPref_luce hw p q
    obtain ⟨v, hv⟩ := hasEURep_of_axioms hrep.isPreference h3 h4
    have hwv : ∀ p q, w q ≤ w p ↔ EU v q ≤ EU v p := fun p q => (hrep p q).symm.trans (hv p q)
    let h : ℝ → ℝ := fun t => if ht : ∃ p : Lottery Z, EU v p = t then w ht.choose else 1
    have hh : ∀ p, h (EU v p) = w p := by
      intro p
      have ht : ∃ q : Lottery Z, EU v q = EU v p := ⟨p, rfl⟩
      have e : h (EU v p) = w ht.choose := dite_eq_left ht
      rw [e]
      exact le_antisymm ((hwv _ _).2 ht.choose_spec.le) ((hwv _ _).2 ht.choose_spec.ge)
    refine ⟨v, h, fun t => ?_, ?_, fun A p hp => ?_⟩
    · by_cases ht : ∃ p : Lottery Z, EU v p = t
      · obtain ⟨p, rfl⟩ := ht
        rw [hh]
        exact hpos p
      · have e : h t = 1 := dite_eq_right ht
        rw [e]
        exact one_pos
    · rw [← range_EU]
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq
      rw [hh, hh]
      exact not_le.1 fun h' => absurd ((hwv _ _).1 h') (not_le.2 hpq)
    · rw [hh, hw.2 A p hp]
      simp only [hh]

/-- **Luce expected utility with the exponential function is an i.i.d. additive random expected
utility** (Strzalecki, p. 57), namely the one with Gumbel shocks. -/
theorem claim_4_5_exponential {v : Z → ℝ} (H : LEURep v Real.exp ρ) : HasIIDAREU ρ := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨ρ', h⟩ := exists_iidAREURep v (CE.StochasticChoice.gumbelMeasure 1)
    gumbel_absolutelyContinuous
  have hG : ∀ (p : Lottery Z) (t : ℝ), (Measure.infinitePi fun _ : Lottery Z =>
      CE.StochasticChoice.gumbelMeasure 1).real {e | e p ≤ t} = Real.exp (-Real.exp (-t)) := by
    intro p t
    have h1 := map_measureReal_apply (μ := Measure.infinitePi fun _ : Lottery Z =>
      CE.StochasticChoice.gumbelMeasure 1) (measurable_pi_apply p) (measurableSet_Iic (a := t))
    rw [h.law p, CE.StochasticChoice.gumbel_real_Iic one_pos, neg_one_mul] at h1
    exact h1.symm
  have e : ρ = ρ' := SCF.ext_of_mem fun A p hp => by
    rw [H.prob_eq A p hp, claim_1_7_logit_formula h.aru h.indep hG hp]
  rw [e]
  exact ⟨_, _, _, _, _, _, h⟩

/-- Luce expected utilities exist for every Bernoulli utility and every positive, strictly
increasing `h`; for example `h = exp`. -/
theorem claim_4_5_leu_exists (v : Z → ℝ) {h : ℝ → ℝ} (h0 : ∀ t, 0 < h t) (h1 : StrictMono h) :
    ∃ ρ, LEURep v h ρ := by
  classical
  exact ⟨CE.StochasticChoice.luceSystem (fun p => h (EU v p)) fun p => h0 _, h0, h1.strictMonoOn _,
    (CE.StochasticChoice.luceSystem_index _ _).2⟩

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The realized preference of an additive random expected utility

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 57-58), Table 4.1, rows 1, 4 and 5: in an
i.i.d. additive random expected utility the realized utility represents, with probability one, a
preference that violates the vNM Independence axiom, and that is not monotone with respect to the
concave order or first-order stochastic dominance.

The book considers two lotteries with the same expected utility and uses an exact law of large
numbers for a continuum of mixtures, or a grid of mixtures. With two prizes and a nonconstant `v`
different lotteries never have the same expected utility. Here a sequence of pairs of mixtures is
used whose expected utilities come close to each other (`exists_reversal`): the shocks of different
pairs are independent, and in every pair the better lottery loses with probability at least `1/4`.
This works for every `v` as soon as there are two prizes.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent pairs: if each event has probability at most `c`, then the first `N` events occur
together with probability at most `c ^ N`. -/
theorem real_forall_lt_le {f : ℕ × Bool → Ω → ℝ} (hind : iIndepFun f P)
    (hf : ∀ k, Measurable (f k)) (d : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n, P.real {ω | f (n, false) ω - f (n, true) ω ≤ d n} ≤ c) (N : ℕ) :
    P.real {ω | ∀ n < N, f (n, false) ω - f (n, true) ω ≤ d n} ≤ c ^ N := by
  classical
  have := hind.isProbabilityMeasure
  induction N with
  | zero => simp
  | succ N ih =>
    let S : Finset (ℕ × Bool) := Finset.range N ×ˢ Finset.univ
    let T : Finset (ℕ × Bool) := {N} ×ˢ Finset.univ
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      rintro ⟨n, b⟩ h1 h2
      have h3 := Finset.mem_range.1 (Finset.mem_product.1 h1).1
      have h4 := Finset.mem_singleton.1 (Finset.mem_product.1 h2).1
      simp only at h3 h4
      omega
    have hS : ∀ n < N, ∀ b, (n, b) ∈ S := fun n hn b =>
      Finset.mem_product.2 ⟨Finset.mem_range.2 hn, Finset.mem_univ b⟩
    have hT : ∀ b, (N, b) ∈ T := fun b =>
      Finset.mem_product.2 ⟨Finset.mem_singleton_self N, Finset.mem_univ b⟩
    let A : Set (S → ℝ) := {g | ∀ n, ∀ hn : n < N,
      g ⟨(n, false), hS n hn false⟩ - g ⟨(n, true), hS n hn true⟩ ≤ d n}
    let B : Set (T → ℝ) := {g | g ⟨(N, false), hT false⟩ - g ⟨(N, true), hT true⟩ ≤ d N}
    have hA : MeasurableSet A := by
      simp only [A, Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn =>
        measurableSet_le (by fun_prop) measurable_const
    have hB : MeasurableSet B :=
      measurableSet_le (by fun_prop) measurable_const
    have h1 := (hind.indepFun_finset S T hST hf).measure_inter_preimage_eq_mul A B hA hB
    have e : {ω | ∀ n < N + 1, f (n, false) ω - f (n, true) ω ≤ d n} =
        (fun ω (i : S) => f i ω) ⁻¹' A ∩ (fun ω (i : T) => f i ω) ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, A, B]
      constructor
      · exact fun h => ⟨fun n hn => h n (by omega), h N (by omega)⟩
      · rintro ⟨h2, h3⟩ n hn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h4 | rfl
        exacts [h2 n h4, h3]
    rw [e, measureReal_def, h1, ENNReal.toReal_mul, pow_succ]
    exact mul_le_mul ih (h N) measureReal_nonneg (pow_nonneg hc N)

/-- Mixing with a third lottery preserves the order of expected utilities. -/
theorem EU_mix_mono {Z : Type*} {u : Z → ℝ} {p q : Lottery Z} (h : EU u q ≤ EU u p)
    (a : unitInterval) (r : Lottery Z) : EU u (mix a q r) ≤ EU u (mix a p r) := by
  rw [EU_mix, EU_mix, add_le_add_iff_right]
  exact mul_le_mul_of_nonneg_left h a.2.1

variable {Z : Type u} {v : Z → ℝ} {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} {ρ : SCF (Lottery Z)}

/-- **The better of two lotteries loses infinitely often, whatever the utility `v` is**: for two
different lotteries `b` and `c` there are weights `a n ∈ (0, 1)` such that with probability one the
mixture of `b` with `b/2 + c/2` is worse than the same mixture of `c` for some `n`. -/
theorem IIDAREURep.exists_reversal (h : IIDAREURep P v ε ν ρ) {b c : Lottery Z} (hbc : b ≠ c) :
    ∃ a : ℕ → unitInterval, (∀ n, 0 < (a n : ℝ) ∧ (a n : ℝ) < 1) ∧
      ∀ᵐ ω ∂P, ∃ n, EU v (mix (a n) b (mix CE.StochasticChoice.half b c)) +
          ε ω (mix (a n) b (mix CE.StochasticChoice.half b c)) <
        EU v (mix (a n) c (mix CE.StochasticChoice.half b c)) +
          ε ω (mix (a n) c (mix CE.StochasticChoice.half b c)) := by
  classical
  have := h.isProbabilityMeasure b
  have := h.nullSingletonClass b
  have := h.aru.ru.isProb
  set r := mix CE.StochasticChoice.half b c with hr
  have hc2 : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  -- a neighborhood of zero where the gap probability is at most 3/4
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → gap ν t < 3 / 4 := by
    have h1 := (continuous_gap ν).tendsto 0
    rw [gap_zero] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      (h1.eventually (eventually_lt_nhds (show (1 / 2 : ℝ) < 3 / 4 by norm_num)))
    exact ⟨δ, hδ, fun t ht => h2 (by rwa [Real.dist_eq, sub_zero])⟩
  set D := EU v b - EU v c with hD
  set K := δ / (δ + |D|) with hK
  have hden : 0 < δ + |D| := by positivity
  have hK0 : 0 < K := div_pos hδ hden
  have hK1 : K ≤ 1 := by
    rw [hK, div_le_one hden]
    linarith [abs_nonneg D]
  have hn2 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hlt : ∀ n : ℕ, K / ((n : ℝ) + 2) < 1 := fun n => by
    rw [div_lt_one (hn2 n)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let a : ℕ → unitInterval := fun n => ⟨K / ((n : ℝ) + 2), (div_pos hK0 (hn2 n)).le, (hlt n).le⟩
  have ha : ∀ n, (a n : ℝ) = K / ((n : ℝ) + 2) := fun n => rfl
  have ha0 : ∀ n, 0 < (a n : ℝ) := fun n => div_pos hK0 (hn2 n)
  have hainj : ∀ n m, (a n : ℝ) = a m → n = m := fun n m e => by
    rw [ha, ha, div_eq_div_iff (hn2 n).ne' (hn2 m).ne'] at e
    have := mul_left_cancel₀ hK0.ne' e
    exact_mod_cast (by linarith : (n : ℝ) = m)
  -- the family of lotteries lies on the segment between `b` and `c`
  let g : ℕ × Bool → Lottery Z := fun k => mix (a k.1) (if k.2 then b else c) r
  obtain ⟨z, hz⟩ : ∃ z, b.weights z ≠ c.weights z := by
    by_contra hn
    push Not at hn
    exact hbc (lottery_ext hn)
  have hw : ∀ k : ℕ × Bool, (g k).weights z = (b.weights z + c.weights z) / 2 +
      (if k.2 then (a k.1 : ℝ) else -(a k.1 : ℝ)) * ((b.weights z - c.weights z) / 2) := by
    rintro ⟨n, s⟩
    simp only [g, mix_weights, hr, hc2]
    cases s <;> simp <;> ring
  have hg : Function.Injective g := by
    rintro ⟨n, s⟩ ⟨m, t⟩ e
    have h1 := congrArg (fun p : Lottery Z => p.weights z) e
    simp only [hw] at h1
    have h2 := mul_right_cancel₀ (div_ne_zero (sub_ne_zero.2 hz) two_ne_zero)
      (add_left_cancel h1)
    have h3 := ha0 n
    have h4 := ha0 m
    cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2
    · rw [hainj n m (by linarith)]
    · linarith
    · linarith
    · rw [hainj n m h2]
  have hind : iIndepFun (fun (k : ℕ × Bool) ω => ε ω (g k)) P := h.indep.precomp hg
  have hd : ∀ n, EU v (g (n, true)) - EU v (g (n, false)) = a n * D := fun n => by
    simp only [g, EU_mix, hD]
    simp
    ring
  have hsmall : ∀ n, gap ν (a n * D) ≤ 3 / 4 := fun n => by
    refine (hδ' _ ?_).le
    rw [abs_mul, abs_of_pos (ha0 n)]
    have h1 : (a n : ℝ) ≤ K / 2 := by
      rw [ha]
      exact div_le_div_of_nonneg_left hK0.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : K * |D| < δ := by
      rw [hK, div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg D]
    nlinarith [abs_nonneg D, mul_le_mul_of_nonneg_right h1 (abs_nonneg D)]
  have hev : ∀ n, P.real {ω | ε ω (g (n, false)) - ε ω (g (n, true)) ≤ a n * D} ≤ 3 / 4 := by
    intro n
    have hne : g (n, true) ≠ g (n, false) := fun e => by simpa using hg e
    refine le_of_eq_of_le ?_ (hsmall n)
    rw [gap, ← h.map_pair hne, map_measureReal_apply ((h.measurable_shock _).prodMk
      (h.measurable_shock _)) (measurableSet_gap _)]
    rfl
  have hbound := real_forall_lt_le hind (fun k => h.measurable_shock (g k)) (fun n => a n * D)
    (by norm_num) hev
  have hnull : P {ω | ∀ n, ε ω (g (n, false)) - ε ω (g (n, true)) ≤ a n * D} = 0 := by
    have h1 : P.real {ω | ∀ n, ε ω (g (n, false)) - ε ω (g (n, true)) ≤ a n * D} ≤ 0 := by
      refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)) fun N => ?_
      refine le_trans (measureReal_mono ?_) (hbound N)
      exact fun ω hω n _ => hω n
    have h2 := le_antisymm h1 measureReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h2
  refine ⟨a, fun n => ⟨ha0 n, hlt n⟩, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  simp only [not_forall, not_le] at hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  rw [← hd] at hn
  change EU v (g (n, true)) + ε ω (g (n, true)) < EU v (g (n, false)) + ε ω (g (n, false))
  linarith

/-- **The realized preference of an i.i.d. AREU violates Independence with probability one**
(Strzalecki, pp. 52-53, 57 and Table 4.1, row 1), for every `v`, if there are two prizes. -/
theorem claim_4_6_realized_not_independent [Nontrivial Z] (h : IIDAREURep P v ε ν ρ) :
    ∀ᵐ ω ∂P, ¬ VNMIndependence fun p q : Lottery Z => EU v q + ε ω q ≤ EU v p + ε ω p := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  have hne : pointMass x ≠ pointMass y := pointMass_injective.ne hxy
  obtain ⟨a, ha, h1⟩ := h.exists_reversal hne
  obtain ⟨b, hb, h2⟩ := h.exists_reversal hne.symm
  filter_upwards [h1, h2] with ω ⟨n, hn⟩ ⟨m, hm⟩ hI
  rcases le_total (EU v (pointMass y) + ε ω (pointMass y))
    (EU v (pointMass x) + ε ω (pointMass x)) with h3 | h3
  · exact absurd ((hI (a n) (ha n).1 (ha n).2 _ _ _).1 h3) (not_le.2 hn)
  · exact absurd ((hI (b m) (hb m).1 (hb m).2 _ _ _).1 h3) (not_le.2 hm)

/-- **In an i.i.d. AREU the realized preference is an expected utility preference with probability
zero** (Strzalecki, p. 57 and Table 4.1, row 1), for every `v`, if there are two prizes. -/
theorem claim_4_6_realized_not_eu [Nontrivial Z] (h : IIDAREURep P v ε ν ρ) :
    ∀ᵐ ω ∂P, ¬ HasEURep fun p q : Lottery Z => EU v q + ε ω q ≤ EU v p + ε ω p := by
  filter_upwards [claim_4_6_realized_not_independent h] with ω hω ⟨u, hu⟩
  exact hω hu.vnmIndependence

/-! ### Stochastic dominance -/

variable {S : Set ℝ} {w : S → ℝ} {η : Ω → Lottery S → ℝ} {τ : SCF (Lottery S)}

/-- **The realized preference of an i.i.d. AREU violates monotonicity in the concave order with
probability one** (Strzalecki, p. 58, Table 4.1, row 5): there are lotteries `p ≥_cv q` with
`U(p) < U(q)`, for every `v`, if one prize is strictly between two others. -/
theorem claim_4_6_realized_not_cv_monotone (h : IIDAREURep P w η ν τ)
    (h3 : ∃ x m y : S, (x : ℝ) < m ∧ (m : ℝ) < y) :
    ∀ᵐ ω ∂P, ∃ p q : Lottery S, ConcaveOrder p q ∧ EU w p + η ω p < EU w q + η ω q := by
  obtain ⟨x, m, y, hxm, hmy⟩ := h3
  have hxy : (0 : ℝ) < y - x := by linarith
  let t : unitInterval := ⟨(y - m) / (y - x), div_nonneg (by linarith) hxy.le, by
    rw [div_le_one hxy]
    linarith⟩
  have ht : (t : ℝ) = (y - m) / (y - x) := rfl
  have ht0 : 0 < (t : ℝ) := div_pos (by linarith) hxy
  have ht1 : (t : ℝ) < 1 := by
    rw [ht, div_lt_one hxy]
    linarith
  have hm : (m : ℝ) = t * x + (1 - t) * y := by
    rw [ht]
    field_simp
    ring
  have hcv : ConcaveOrder (pointMass m) (mix t (pointMass x) (pointMass y)) := fun u hu => by
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass]
    exact hu x y m t ht0 ht1 hm
  have hne : pointMass m ≠ mix t (pointMass x) (pointMass y) := fun e => by
    have h1 := congrArg (EU fun z : S => ((z : ℝ) - m) ^ 2) e
    rw [EU_mix, EU_pointMass, EU_pointMass, EU_pointMass, sub_self] at h1
    have h2 : 0 < (t : ℝ) * ((x : ℝ) - m) ^ 2 :=
      mul_pos ht0 (sq_pos_of_neg (by linarith))
    have h3 : 0 ≤ (1 - (t : ℝ)) * ((y : ℝ) - m) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    norm_num at h1
    linarith
  obtain ⟨a, ha, h1⟩ := h.exists_reversal hne
  filter_upwards [h1] with ω ⟨n, hn⟩
  exact ⟨_, _, fun u hu => EU_mix_mono (hcv u hu) _ _, hn⟩

/-- **The realized preference of an i.i.d. AREU also violates monotonicity in first-order
stochastic dominance with probability one**, if there are two prizes. The entry of Table 4.1, row 4
(Strzalecki, p. 58) is about one given pair of lotteries (`claim_4_6_fosd_areu`). -/
theorem claim_4_6_realized_not_fosd_monotone [Nontrivial S] (h : IIDAREURep P w η ν τ) :
    ∀ᵐ ω ∂P, ∃ p q : Lottery S, FOSD p q ∧ EU w p + η ω p < EU w q + η ω q := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : S, x < y := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    rcases lt_or_gt_of_ne hxy with h | h
    exacts [⟨x, y, h⟩, ⟨y, x, h⟩]
  obtain ⟨a, ha, h1⟩ := h.exists_reversal (pointMass_injective.ne hxy.ne')
  filter_upwards [h1] with ω ⟨n, hn⟩
  refine ⟨_, _, fun u hu => EU_mix_mono ?_ _ _, hn⟩
  rw [EU_pointMass, EU_pointMass]
  exact hu hxy.le

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random expected utility and additive random expected utility compared

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 57-58), Table 4.1, rows 2 to 5. Row 1 is in
`PreferenceReversals`, and the positive statements of row 2 are in `RandomExpectedUtility`
(Linearity, Extremeness) and `AdditiveExpectedUtility` (Stochastic Independence, Positivity).

* Row 2: i.i.d. AREU violates Extremeness as soon as there are two prizes, and it violates Linearity
  iff the Bernoulli utility `v` is not constant (`claim_4_6_areu_linearity_iff`).
* Row 3: random expected utility can violate weak stochastic transitivity.
* Rows 4 and 5: random expected utility is monotone with probability one with respect to first-order
  stochastic dominance if all utilities are increasing, and with respect to the concave order if
  they are concave; these assumptions are needed (`claim_4_6_fosd_printed_false`, and
  `claim_4_6_cv_printed_false` in `RiskAversionStatics`). In an i.i.d. AREU with increasing `v` a
  dominating lottery is chosen with probability greater than `1/2`, and less than one if the shocks
  have full support.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Z → ℝ}
  {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} {ρ : SCF (Lottery Z)}

/-! ### Row 2 -/

theorem measurableSet_triple (δ : ℝ) :
    MeasurableSet {x : ℝ × ℝ × ℝ | x.2.1 ≤ x.1 - δ ∧ x.2.2 ≤ x.1 - δ} := by
  refine MeasurableSet.inter (s₁ := {x : ℝ × ℝ × ℝ | x.2.1 ≤ x.1 - δ})
    (s₂ := {x : ℝ × ℝ × ℝ | x.2.2 ≤ x.1 - δ}) ?_ ?_
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)

/-- If two independent draws from `ν` are below a third one by `δ` with probability zero, then one
draw is below another one by `δ` with probability zero. -/
theorem gap_eq_zero_of_triple (ν : Measure ℝ) [IsProbabilityMeasure ν] {δ : ℝ}
    (h : (ν.prod (ν.prod ν)) {x | x.2.1 ≤ x.1 - δ ∧ x.2.2 ≤ x.1 - δ} = 0) : gap ν (-δ) = 0 := by
  have hm := measurableSet_triple δ
  rw [Measure.measure_prod_null hm] at h
  have h1 : (ν.prod ν) {x : ℝ × ℝ | x.2 - x.1 ≤ -δ} = 0 := by
    rw [Measure.measure_prod_null (measurableSet_gap (-δ))]
    filter_upwards [h] with x hx
    have hx' : (ν.prod ν) (Set.Iic (x - δ) ×ˢ Set.Iic (x - δ)) = 0 := hx
    rw [Measure.prod_prod, mul_self_eq_zero] at hx'
    have e : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 ≤ -δ} = Set.Iic (x - δ) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    change ν (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 ≤ -δ}) = 0
    rw [e, hx']
  rw [gap, measureReal_def, h1, ENNReal.toReal_zero]

/-- **I.i.d. AREU violates Extremeness** (Strzalecki, p. 57), for every `v` and every distribution
of the shocks, if there are two prizes: in a menu of two lotteries and their midpoint, the midpoint
is chosen with positive probability if the three lotteries are close to each other. -/
theorem claim_4_6_areu_not_extreme [Nontrivial Z] (h : IIDAREURep P v ε ν ρ) : ¬ Extremeness ρ := by
  classical
  intro he
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  set b : Lottery Z := pointMass x
  set c : Lottery Z := pointMass y
  have hbc : b ≠ c := pointMass_injective.ne hxy
  have := h.isProbabilityMeasure b
  have := h.nullSingletonClass b
  have := h.aru.ru.isProb
  have hc2 : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  -- a number `δ` such that one draw is below another one by `δ` with positive probability
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, 0 < gap ν (-δ) := by
    have h1 := (continuous_gap ν).tendsto 0
    rw [gap_zero] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      (h1.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    refine ⟨δ / 2, half_pos hδ, h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  set D := EU v b - EU v c with hD
  have hden : 0 < δ + |D| := by positivity
  let a : unitInterval := ⟨δ / (δ + |D|), (div_pos hδ hden).le, by
    rw [div_le_one hden]
    linarith [abs_nonneg D]⟩
  have ha : (a : ℝ) = δ / (δ + |D|) := rfl
  have ha0 : 0 < (a : ℝ) := div_pos hδ hden
  have haD : (a : ℝ) * |D| ≤ δ := by
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [abs_nonneg D]
  set r := mix CE.StochasticChoice.half b c with hr
  set p₁ := mix a b r with hp₁
  set p₃ := mix a c r with hp₃
  have hne : p₁ ≠ p₃ := fun e => hbc (mix_left_injective ha0 e)
  have hmid : r = mix CE.StochasticChoice.half p₁ p₃ := by
    refine lottery_ext fun z => ?_
    simp only [hp₁, hp₃, hr, mix_weights, hc2]
    ring
  have h1r : p₁ ≠ r := fun e => by
    have h1 : r = p₃ := by
      have h2 : mix CE.StochasticChoice.half p₁ p₃ = mix CE.StochasticChoice.half p₁ p₁ := by
        rw [← hmid, mix_self, e]
      rw [← e]
      exact (mix_right_injective CE.StochasticChoice.half_lt_one' h2).symm
    exact hne (e.trans h1)
  have h3r : p₃ ≠ r := fun e => by
    have h2 : mix CE.StochasticChoice.half p₁ p₃ = mix CE.StochasticChoice.half p₃ p₃ := by
      rw [← hmid, mix_self, e]
    exact hne (mix_left_injective CE.StochasticChoice.half_pos' h2)
  have h0 : ρ.P {p₁, p₃, r} r = 0 := by
    refine (extremeness_iff ρ).1 he _ r (by simp) ?_
    have := midpoint_not_extreme hne
    rwa [← hmid] at this
  have hd1 : EU v p₁ ≤ EU v r + δ := by
    have e : EU v p₁ = EU v r + a * D / 2 := by
      simp only [hp₁, hr, EU_mix, hc2, hD]
      ring
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self D) ha0.le
    linarith [mul_nonneg ha0.le (abs_nonneg D)]
  have hd3 : EU v p₃ ≤ EU v r + δ := by
    have e : EU v p₃ = EU v r - a * D / 2 := by
      simp only [hp₃, hr, EU_mix, hc2, hD]
      ring
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le D) ha0.le
    linarith [mul_nonneg ha0.le (abs_nonneg D)]
  -- the joint law of the three shocks
  have hlaw : P.map (fun ω => (ε ω r, (ε ω p₁, ε ω p₃))) = ν.prod (ν.prod ν) := by
    have h1 := (h.indep.indepFun_prodMk h.measurable_shock p₁ p₃ r h1r h3r).symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map (h.measurable_shock r).aemeasurable
      ((h.measurable_shock p₁).prodMk (h.measurable_shock p₃)).aemeasurable).1 h1, h.law,
      h.map_pair hne]
  refine hδ'.ne' (gap_eq_zero_of_triple ν ?_)
  have hm := measurableSet_triple δ
  rw [← hlaw, Measure.map_apply ((h.measurable_shock r).prodMk
    ((h.measurable_shock p₁).prodMk (h.measurable_shock p₃))) hm]
  rw [h.aru.ru.prob_eq _ r (by simp), measureReal_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _)] at h0
  refine measure_mono_null ?_ h0
  rintro ω ⟨h1, h2⟩ q hq
  simp only at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · linarith
  · linarith
  · exact le_rfl

/-- If all lotteries have the same expected utility, i.i.d. shocks choose each element of a menu
with the same probability. -/
theorem areu_uniform (h : IIDAREURep P v ε ν ρ) (hv : ∀ x y, v x = v y) {A : Finset (Lottery Z)}
    {p : Lottery Z} (hp : p ∈ A) : ρ.P A p = (A.card : ℝ)⁻¹ := by
  classical
  have := h.isProbabilityMeasure p
  have hEU : ∀ q r : Lottery Z, EU v q = EU v r := by
    intro q r
    obtain ⟨z, -⟩ : p.weights.support.Nonempty := by
      by_contra hn
      have h1 := weights_sum_eq_one (Finset.Subset.refl p.weights.support)
      rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.sum_empty] at h1
      exact zero_ne_one h1
    rw [show v = fun _ => v z from funext fun x => hv x z, EU_const, EU_const]
  let T : A → Set (A → ℝ) := fun x => {e | ∀ q, e q ≤ e x}
  have hT : ∀ x, MeasurableSet (T x) := fun x => by
    simp only [T, Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_le (by fun_prop) (by fun_prop)
  have hm : Measurable fun ω (x : A) => ε ω x := measurable_pi_iff.2 fun x => h.measurable_shock x
  have h1 : ∀ x : A, ρ.P A x = (Measure.pi fun _ : A => ν).real (T x) := by
    intro x
    have hmap : P.map (fun ω (x : A) => ε ω x) = Measure.pi fun _ : A => ν := by
      rw [map_restrict_independent h.indep h.measurable_shock A]
      simp only [h.law]
    rw [h.aru.ru.prob_eq A x x.2, ← hmap, map_measureReal_apply hm (hT x)]
    congr 1
    ext ω
    simp only [argmaxEvent, T, Set.mem_ofPred_eq, Set.mem_preimage, Subtype.forall]
    refine forall₂_congr fun q _ => ?_
    rw [hEU q x, add_le_add_iff_left]
  have h2 : ∀ x y : A, ρ.P A x = ρ.P A y := by
    intro x y
    let σ := Equiv.swap x y
    have hσ := measurePreserving_piCongrLeft (fun _ : A => ν) σ
    rw [h1, h1]
    have e : (MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) σ) ⁻¹' T y = T x := by
      ext e
      have h3 : ∀ q, (MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) σ) e (σ q) = e q := fun q =>
        Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) σ e q
      have hy : y = σ x := (Equiv.swap_apply_left x y).symm
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h4 q
        have := h4 (σ q)
        rwa [h3, hy, h3] at this
      · intro h4 q
        obtain ⟨q', rfl⟩ := σ.surjective q
        rw [h3, hy, h3]
        exact h4 q'
    rw [← e, measureReal_def, measureReal_def, hσ.measure_preimage (hT y).nullMeasurableSet]
  have h3 := ρ.sum_eq_one A ⟨p, hp⟩
  rw [Finset.sum_congr rfl fun q hq => h2 ⟨q, hq⟩ ⟨p, hp⟩, Finset.sum_const, nsmul_eq_mul] at h3
  exact eq_inv_of_mul_eq_one_right h3

/-- **I.i.d. AREU violates Linearity iff `v` is not constant** (Strzalecki, p. 57). The book says
that it violates Linearity; if all prizes are equally good, the model chooses every element of a
menu with the same probability, and Linearity holds. -/
theorem claim_4_6_areu_linearity_iff (h : IIDAREURep P v ε ν ρ) :
    Linearity ρ ↔ ∀ x y, v x = v y := by
  classical
  constructor
  · intro hl
    by_contra hn
    obtain ⟨x, y, hxy⟩ : ∃ x y, v x < v y := by
      by_contra h'
      push Not at h'
      exact hn fun x y => le_antisymm (h' y x) (h' x y)
    have := h.isProbabilityMeasure (pointMass x)
    have := h.nullSingletonClass (pointMass x)
    have hne : pointMass y ≠ pointMass x := pointMass_injective.ne fun e => by
      rw [e] at hxy
      exact lt_irrefl _ hxy
    have h1 : ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 →
        gap ν (v y - v x) = gap ν (a * (v y - v x)) := by
      intro a h0 h1
      have h2 := hl a h0 h1 {pointMass y, pointMass x} (pointMass y) (by simp) (pointMass x)
      have e : mixMenus a {pointMass y, pointMass x} {pointMass x} =
          {mix a (pointMass y) (pointMass x), mix a (pointMass x) (pointMass x)} := by
        ext r
        simp only [mem_mixMenus, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
          exists_eq_left]
        exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      rw [e, ← ρ.binary_of_ne hne, ← ρ.binary_of_ne fun e => hne (mix_left_injective h0 e),
        h.binary_eq, h.binary_eq, EU_mix, EU_mix, EU_pointMass, EU_pointMass] at h2
      rw [h2]
      congr 1
      ring
    have h2 : gap ν (v y - v x) ≤ 1 / 2 := by
      have ht : Filter.Tendsto (fun n : ℕ => gap ν (1 / ((n : ℝ) + 2) * (v y - v x)))
          Filter.atTop (nhds (1 / 2)) := by
        have h3 := (Filter.tendsto_add_atTop_iff_nat 1).2
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h4 := ((continuous_gap ν).tendsto _).comp (h3.mul_const (v y - v x))
        rw [zero_mul, gap_zero] at h4
        refine h4.congr fun n => ?_
        change gap ν (1 / (((n + 1 : ℕ) : ℝ) + 1) * (v y - v x)) = _
        push_cast
        ring_nf
      refine ge_of_tendsto' ht fun n => ?_
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (h1 ⟨1 / ((n : ℝ) + 2), (div_pos one_pos hn).le, hn1.le⟩ (div_pos one_pos hn) hn1).le
    exact absurd (gap_gt_half ν (sub_pos.2 hxy)) (not_lt.2 h2)
  · intro hv a h0 h1 A p hp r
    have hr := Finset.mem_singleton_self r
    rw [areu_uniform h hv hp, areu_uniform h hv (mix_mem_mixMenus a hp hr)]
    have e : mixMenus a A {r} = A.image fun q => mix a q r := by
      ext s
      simp [mem_mixMenus]
    rw [e, Finset.card_image_of_injective _ fun q q' h => mix_left_injective h0 h]

/-- **I.i.d. AREU can satisfy Linearity**, against the text on p. 57 of Strzalecki: take a constant
Bernoulli utility. -/
theorem claim_4_6_areu_linearity_printed_false (Z : Type u) :
    ∃ ρ : SCF (Lottery Z), HasIIDAREU ρ ∧ Linearity ρ := by
  obtain ⟨h1, h2, -⟩ := uniformShock_facts
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun _ : Z => (0 : ℝ)) uniformShock h2
  exact ⟨ρ, ⟨_, _, _, _, _, _, h⟩, (claim_4_6_areu_linearity_iff h).2 fun _ _ => rfl⟩

/-! ### Row 3 -/

/-- The three orders of a Condorcet cycle on the prizes `0, 1, 2`. -/
def condorcetOrder : Fin 3 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1]

/-- **Random expected utility can violate weak stochastic transitivity** (Strzalecki, p. 58, Table
4.1, row 3): draw the ranking of three prizes from a Condorcet cycle. -/
theorem claim_4_6_reu_not_wst : ∃ ρ : SCF (Lottery (Fin 3)), HasREU ρ ∧ ¬ WST ρ := by
  have hw : CE.StochasticChoice.IsPreferenceDistribution
      (mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder) :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have := isProbabilityMeasure_cubeMixture hw
  obtain ⟨ρ, h⟩ := claim_4_3_smooth_law (cubeMixture_absolutelyContinuous
    (mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder))
  refine ⟨ρ, h.hasREU, fun hWST => ?_⟩
  have key : ∀ x y : Fin 3, x ≠ y → ρ.binary (pointMass x) (pointMass y) =
      ∑ i with ∀ z ∈ ({x, y} : Finset (Fin 3)), condorcetOrder i z ≤ condorcetOrder i x,
        (1 / 3 : ℝ) := by
    intro x y hxy
    classical
    rw [ρ.binary_of_ne (pointMass_injective.ne hxy), h.ru.prob_eq _ _ (by simp)]
    have e : argmaxEvent (fun u : Fin 3 → ℝ => EU u) {pointMass x, pointMass y} (pointMass x) =
        utilityEvent {x, y} x := by
      ext u
      simp [argmaxEvent, utilityEvent, EU_pointMass]
    rw [e, cubeMixture_real hw.1]
    convert sum_mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder
      fun o => ∀ z ∈ ({x, y} : Finset (Fin 3)), o z ≤ o x
  have h01 : StochPref ρ (pointMass 0) (pointMass 1) := by
    rw [StochPref, key 0 1 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({0, 1} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 0).card = 2 by decide]
    norm_num
  have h12 : StochPref ρ (pointMass 1) (pointMass 2) := by
    rw [StochPref, key 1 2 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({1, 2} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 1).card = 2 by decide]
    norm_num
  have h02 := hWST _ _ _ h01 h12
  rw [StochPref, key 0 2 (by decide), Finset.sum_const,
    show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({0, 2} : Finset (Fin 3)),
      condorcetOrder i z ≤ condorcetOrder i 0).card = 1 by decide] at h02
  norm_num at h02

/-! ### Rows 4 and 5 -/

variable {S : Set ℝ} {U : Ω → Lottery S → ℝ} {w : S → ℝ} {η : Ω → Lottery S → ℝ}
  {τ : SCF (Lottery S)}

/-- An alternative that is at least as good with probability one is chosen for sure. -/
theorem binary_eq_one_of_ae {X : Type*} {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) {x y : X} (hxy : x ≠ y) (h1 : ∀ᵐ ω ∂P, U ω y ≤ U ω x) :
    ρ.binary x y = 1 := by
  classical
  have := h.isProb
  rw [ρ.binary_of_ne hxy, h.prob_eq _ x (by simp)]
  refine (measureReal_congr (t := Set.univ) ?_).trans probReal_univ
  refine Filter.eventuallyEqSet_univ.2 ?_
  filter_upwards [h1] with ω hω z hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact le_rfl
  · rwa [Finset.mem_singleton.1 hz]

/-- **Random expected utility is monotone in first-order stochastic dominance with probability one
if the utilities are increasing with probability one** (Strzalecki, p. 58, Table 4.1, row 4). -/
theorem claim_4_6_fosd_reu (h : REURep P U τ)
    (hU : ∀ᵐ ω ∂P, Monotone fun x => U ω (pointMass x)) :
    (∀ᵐ ω ∂P, ∀ p q, FOSD p q → U ω q ≤ U ω p) ∧
      ∀ p q, p ≠ q → FOSD p q → τ.binary p q = 1 := by
  have h1 : ∀ᵐ ω ∂P, ∀ p q, FOSD p q → U ω q ≤ U ω p := by
    filter_upwards [hU, h.bernoulli.2] with ω h1 h2 p q hpq
    rw [h2]
    exact hpq _ h1
  exact ⟨h1, fun p q hpq hd => binary_eq_one_of_ae h.ru hpq (h1.mono fun ω h => h p q hd)⟩

/-- **Random expected utility is monotone in the concave order with probability one if the utilities
are concave with probability one** (Strzalecki, p. 58, Table 4.1, row 5). -/
theorem claim_4_6_cv_reu (h : REURep P U τ)
    (hU : ∀ᵐ ω ∂P, ConcaveOnPrizes fun x => U ω (pointMass x)) :
    (∀ᵐ ω ∂P, ∀ p q, ConcaveOrder p q → U ω q ≤ U ω p) ∧
      ∀ p q, p ≠ q → ConcaveOrder p q → τ.binary p q = 1 := by
  have h1 : ∀ᵐ ω ∂P, ∀ p q, ConcaveOrder p q → U ω q ≤ U ω p := by
    filter_upwards [hU, h.bernoulli.2] with ω h1 h2 p q hpq
    rw [h2]
    exact hpq _ h1
  exact ⟨h1, fun p q hpq hd => binary_eq_one_of_ae h.ru hpq (h1.mono fun ω h => h p q hd)⟩

/-- **An i.i.d. AREU with a strictly increasing `v` chooses a dominating lottery with probability
more than `1/2`, and less than one if the shocks have full support** (Strzalecki, p. 58, Table 4.1,
row 4). -/
theorem claim_4_6_fosd_areu (h : IIDAREURep P w η ν τ) (hw : StrictMono w) {p q : Lottery S}
    (hpq : p ≠ q) (hd : FOSD p q) :
    1 / 2 < τ.binary p q ∧ (ν.IsOpenPosMeasure → τ.binary p q < 1) := by
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  rw [h.binary_eq]
  exact ⟨gap_gt_half ν (sub_pos.2 (hd.EU_lt hpq hw)), fun _ => gap_lt_one ν _⟩

/-- **The assumptions of row 4 of Table 4.1 are needed** (Strzalecki, p. 58), already with the two
prizes `0` and `1`. The definition of random expected utility allows decreasing utilities:
there is a random expected utility that chooses the prize `0` over the prize `1` for sure. And the
shocks of an i.i.d. AREU need not have full support: there is one with an increasing `v` that
chooses the prize `1` over the prize `0` for sure, not with a probability in `(1/2, 1)`. -/
theorem claim_4_6_fosd_printed_false : ∃ x y : ({0, 1} : Set ℝ), x < y ∧
    (∃ ρ : SCF (Lottery ({0, 1} : Set ℝ)), HasREU ρ ∧
      ρ.binary (pointMass y) (pointMass x) = 0) ∧
    ∃ ρ : SCF (Lottery ({0, 1} : Set ℝ)), (∃ v : ({0, 1} : Set ℝ) → ℝ, StrictMono v ∧
      ∃ ν : Measure ℝ, IIDAREURep (Measure.infinitePi fun _ => ν) v (fun e => e) ν ρ) ∧
      ρ.binary (pointMass y) (pointMass x) = 1 := by
  classical
  let x : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let y : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have hxy : x < y := by
    change (0 : ℝ) < 1
    exact one_pos
  have hne : pointMass x ≠ pointMass y := pointMass_injective.ne hxy.ne
  have hcov : ∀ z : ({0, 1} : Set ℝ), z = x ∨ z = y := by
    rintro ⟨z, hz⟩
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext hz)
  refine ⟨x, y, hxy, ?_, ?_⟩
  · -- the utility `-z`; different lotteries have different expected values
    have hinj : ∀ p q : Lottery ({0, 1} : Set ℝ), p ≠ q →
        EU (fun z : ({0, 1} : Set ℝ) => -(z : ℝ)) p ≠
          EU (fun z : ({0, 1} : Set ℝ) => -(z : ℝ)) q := by
      intro p q hpq he
      refine hpq ?_
      have h1 : ∀ r : Lottery ({0, 1} : Set ℝ), r.weights x + r.weights y = 1 ∧
          EU (fun z : ({0, 1} : Set ℝ) => -(z : ℝ)) r = -r.weights y := by
        intro r
        have hsub : r.weights.support ⊆ {x, y} := fun z _ => by
          rcases hcov z with h | h <;> simp [h]
        refine ⟨?_, ?_⟩
        · have h := weights_sum_eq_one hsub
          rwa [Finset.sum_pair hxy.ne] at h
        · rw [EU_eq_sum _ hsub, Finset.sum_pair hxy.ne]
          change r.weights x * -(0 : ℝ) + r.weights y * -(1 : ℝ) = _
          ring
      obtain ⟨h2, h3⟩ := h1 p
      obtain ⟨h4, h5⟩ := h1 q
      have h6 : p.weights y = q.weights y := by linarith
      refine lottery_ext fun z => ?_
      rcases hcov z with rfl | rfl <;> linarith
    obtain ⟨ρ, h⟩ := exists_reuRep (Measure.dirac ())
      (v := fun _ (z : ({0, 1} : Set ℝ)) => -(z : ℝ)) measurable_const
      fun p q hpq => Filter.Eventually.of_forall fun _ => hinj p q hpq
    refine ⟨ρ, h.hasREU, ?_⟩
    have h1 : ρ.binary (pointMass x) (pointMass y) = 1 :=
      binary_eq_one_of_ae h.ru hne (Filter.Eventually.of_forall fun _ => by
        simp only [EU_pointMass]
        exact neg_le_neg hxy.le)
    have h2 := ρ.binary_add (pointMass x) (pointMass y)
    linarith
  · obtain ⟨h1, h2, h3⟩ := uniformShock_facts
    obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z : ({0, 1} : Set ℝ) => (z : ℝ)) uniformShock h2
    refine ⟨ρ, ⟨_, fun a b hab => hab, _, h⟩, ?_⟩
    rw [h.binary_eq, EU_pointMass, EU_pointMass]
    refine gap_eq_one _ h3 ?_
    change (1 : ℝ) - 0 ≤ 1 - 0
    exact le_rfl

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exponential sums

Background for Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 58-59). The difference of
the expected CARA (or CRRA) utilities of two lotteries is, as a function of the coefficient `s` of
risk aversion, the exponential sum `∑ i, c i * exp (-s * w i)` divided by `s`. For large `s` the
term with the smallest exponent `w i₀` dominates.

* If `w i₀ ≥ 0` and `c i₀ > 0`, the quotient is eventually strictly decreasing
  (`expSum_div_strictAntiOn`); if `w i₀ < 0` and `c i₀ > 0`, it is eventually strictly increasing
  (`expSum_div_strictMonoOn`).
* An exponential sum with a dominating term has only countably many zeros (`countable_zeros`).
-/

namespace Strzalecki.StochasticRisk

variable {ι : Type*} {F : Finset ι} {c w : ι → ℝ} {i₀ : ι}

/-- An exponential sum. -/
noncomputable def expSum (F : Finset ι) (c w : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ F, c i * Real.exp (-s * w i)

theorem tendsto_exp_linear {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    Filter.Tendsto (fun s : ℝ => Real.exp (-s * d) * (a + s * b)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun s : ℝ => s * d) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const hd
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h0
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h0
  have h3 := (h1.const_mul a).add (h2.const_mul (b / d))
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr fun s => ?_
  simp only [Function.comp_apply, pow_zero, one_mul, pow_one]
  rw [show -(s * d) = -s * d by ring]
  field_simp

/-- After division by the dominating exponential, the other terms vanish. -/
theorem tendsto_expSum_tail (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) (a : ℝ) (b : ι → ℝ)
    [DecidableEq ι] : Filter.Tendsto (fun s : ℝ => ∑ i ∈ F.erase i₀,
      c i * (Real.exp (-s * (w i - w i₀)) * (a + s * b i))) Filter.atTop (nhds 0) := by
  have h := tendsto_finsetSum (F.erase i₀) fun i hi => (tendsto_exp_linear
    (sub_pos.2 (hw i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))) a (b i)).const_mul
      (c i)
  simpa using h

theorem expSum_factor [DecidableEq ι] (hi : i₀ ∈ F) (f : ι → ℝ) (s : ℝ) :
    ∑ i ∈ F, c i * (Real.exp (-s * w i) * f i) = Real.exp (-s * w i₀) *
      (c i₀ * f i₀ + ∑ i ∈ F.erase i₀, c i * (Real.exp (-s * (w i - w i₀)) * f i)) := by
  rw [← Finset.add_sum_erase F _ hi, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -s * w i = -s * w i₀ + -s * (w i - w i₀) by ring, Real.exp_add]
    ring

/-- For large `s` the exponential sum has the sign of the coefficient of the dominating term. -/
theorem eventually_expSum_pos (hi : i₀ ∈ F) (hc : 0 < c i₀)
    (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) : ∀ᶠ s in Filter.atTop, 0 < expSum F c w s := by
  classical
  have h := tendsto_expSum_tail (c := c) hw 1 fun _ => 0
  filter_upwards [h.eventually (eventually_gt_nhds (show -c i₀ < 0 by linarith))] with s hs
  have h1 := expSum_factor (c := c) (w := w) hi (fun _ => 1 + s * 0) s
  have h2 : expSum F c w s = ∑ i ∈ F, c i * (Real.exp (-s * w i) * (1 + s * 0)) := by
    simp [expSum]
  rw [h2, h1]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem hasDerivAt_expSum_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => s⁻¹ * expSum F c w s)
      (-(s ^ 2)⁻¹ * ∑ i ∈ F, c i * (Real.exp (-s * w i) * (1 + s * w i))) s := by
  have h1 : HasDerivAt (expSum F c w) (∑ i ∈ F, c i * (Real.exp (-s * w i) * -w i)) s := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (c i) ?_
    have h2 : HasDerivAt (fun s : ℝ => -s * w i) (-w i) s := by
      have := (hasDerivAt_neg s).mul_const (w i)
      simpa using this
    exact h2.exp
  refine ((hasDerivAt_inv hs).mul h1).congr_deriv ?_
  rw [expSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- **If the smallest exponent is nonnegative, the exponential sum divided by `s` is eventually
strictly decreasing.** -/
theorem expSum_div_strictAntiOn (hi : i₀ ∈ F) (hc : 0 < c i₀)
    (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) (h0 : 0 ≤ w i₀) :
    ∃ T > 0, StrictAntiOn (fun s => s⁻¹ * expSum F c w s) (Set.Ici T) := by
  classical
  have h := tendsto_expSum_tail (c := c) hw 1 w
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (h.eventually (eventually_gt_nhds (show -c i₀ < 0 by linarith)))
  have hpos : ∀ s ∈ Set.Ici (max T 1), (0 : ℝ) < s := fun s hs =>
    lt_of_lt_of_le one_pos ((le_max_right T 1).trans hs)
  refine ⟨max T 1, lt_of_lt_of_le one_pos (le_max_right T 1), strictAntiOn_of_deriv_neg
    (convex_Ici _) (fun s hs => (hasDerivAt_expSum_div (hpos s hs).ne').continuousAt
      |>.continuousWithinAt) fun s hs => ?_⟩
  rw [interior_Ici] at hs
  have hs' : s ∈ Set.Ici (max T 1) := Set.Ioi_subset_Ici_self hs
  have hs0 := hpos s hs'
  rw [(hasDerivAt_expSum_div hs0.ne').deriv, expSum_factor hi (fun i => 1 + s * w i) s]
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (mul_pos (Real.exp_pos _) ?_)
  have h1 := hT s ((le_max_left T 1).trans hs')
  have h2 : 0 ≤ c i₀ * (s * w i₀) := mul_nonneg hc.le (mul_nonneg hs0.le h0)
  linarith

/-- **If the smallest exponent is negative, the exponential sum divided by `s` is eventually
strictly increasing.** -/
theorem expSum_div_strictMonoOn (hi : i₀ ∈ F) (hc : 0 < c i₀)
    (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) (h0 : w i₀ < 0) :
    ∃ T > 0, StrictMonoOn (fun s => s⁻¹ * expSum F c w s) (Set.Ici T) := by
  classical
  have h := tendsto_expSum_tail (c := c) hw 1 w
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (h.eventually (eventually_lt_nhds (show (0 : ℝ) < c i₀ by linarith)))
  set M := max (max T 1) (2 / (-w i₀)) with hM
  have hpos : ∀ s ∈ Set.Ici M, (0 : ℝ) < s := fun s hs =>
    lt_of_lt_of_le one_pos (((le_max_right T 1).trans (le_max_left _ _)).trans hs)
  refine ⟨M, hpos M Set.self_mem_Ici, strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun s hs => (hasDerivAt_expSum_div (hpos s hs).ne').continuousAt.continuousWithinAt)
      fun s hs => ?_⟩
  rw [interior_Ici] at hs
  have hs' : s ∈ Set.Ici M := Set.Ioi_subset_Ici_self hs
  have hs0 := hpos s hs'
  rw [(hasDerivAt_expSum_div hs0.ne').deriv, expSum_factor hi (fun i => 1 + s * w i) s]
  refine mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
    (mul_neg_of_pos_of_neg (Real.exp_pos _) ?_)
  have h1 := hT s (((le_max_left T 1).trans (le_max_left _ _)).trans hs')
  have h2 : 2 ≤ s * -w i₀ := by
    have h3 : 2 / (-w i₀) ≤ s := (le_max_right _ _).trans hs'
    rwa [div_le_iff₀ (by linarith)] at h3
  have h3 : c i₀ * (1 + s * w i₀) ≤ c i₀ * (-1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  linarith

/-- An exponential sum with a dominating term is an analytic function that is not zero, so it has
only countably many zeros. -/
theorem countable_zeros (hi : i₀ ∈ F) (hc : 0 < c i₀) (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) :
    {s | expSum F c w s = 0}.Countable := by
  have han : AnalyticOnNhd ℝ (expSum F c w) Set.univ := by
    intro s _
    refine Finset.analyticAt_fun_sum F fun i _ => analyticAt_const.mul ?_
    exact (analyticAt_id.neg.mul analyticAt_const).rexp
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · obtain ⟨s, hs⟩ := (eventually_expSum_pos hi hc hw).exists
    exact absurd (h (Set.mem_univ s)) hs.ne'
  · have hd : IsDiscrete ({s | expSum F c w s = 0} ∩ Set.univ) :=
      isDiscrete_of_codiscreteWithin h
    rw [Set.inter_univ] at hd
    have := hd.to_subtype
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The CARA and CRRA value of a spread as a function of risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 58-59). Let `p` be a mean-preserving spread
of `q`. The difference `E_p u_θ - E_q u_θ` of the expected CARA or CRRA utilities is negative for
`θ > 0`. For large `θ` it is governed by the least prize to which the two lotteries give different
probabilities: the difference is eventually strictly increasing in `θ` if this prize is nonnegative
(CARA) or at least `1` (CRRA), and eventually strictly decreasing otherwise. For two different
lotteries the difference is zero only for countably many `θ`.
-/

namespace Strzalecki.StochasticRisk

variable {S : Set ℝ}

/-- The prizes at which two different lotteries differ, and the least one of them. -/
theorem exists_least_difference {p q : Lottery S} (hpq : p ≠ q) {w : S → ℝ} (hw : StrictMono w) :
    ∃ (F : Finset S) (z₀ : S), z₀ ∈ F ∧ (∀ z, z ∈ F ↔ p.weights z ≠ q.weights z) ∧
      ∀ z ∈ F, z ≠ z₀ → w z₀ < w z := by
  classical
  let F := (p.weights.support ∪ q.weights.support).filter fun z => p.weights z ≠ q.weights z
  have hF : ∀ z, z ∈ F ↔ p.weights z ≠ q.weights z := by
    intro z
    simp only [F, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff,
      and_iff_right_iff_imp]
    intro h
    by_contra hn
    push Not at hn
    exact h (hn.1.trans hn.2.symm)
  have hne : F.Nonempty := by
    by_contra hn
    refine hpq (lottery_ext fun z => ?_)
    by_contra h
    exact hn ⟨z, (hF z).2 h⟩
  exact ⟨F, F.min' hne, F.min'_mem hne, hF, fun z hz h =>
    hw (lt_of_le_of_ne (F.min'_le z hz) h.symm)⟩

/-- The difference of expected utilities as an exponential sum. -/
theorem difference_eq_expSum {p q : Lottery S} {F : Finset S}
    (hF : ∀ z, z ∈ F ↔ p.weights z ≠ q.weights z) {f w : S → ℝ} {s d : ℝ}
    (hf : ∀ z, f z = -s⁻¹ * Real.exp (-s * w z) + d) :
    EU f q - EU f p = s⁻¹ * expSum F (fun z => p.weights z - q.weights z) w s := by
  classical
  have h1 : F ⊆ p.weights.support ∪ q.weights.support := by
    intro z hz
    by_contra hn
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
    exact (hF z).1 hz (hn.1.trans hn.2.symm)
  have h2 : expSum F (fun z => p.weights z - q.weights z) w s =
      EU (fun z => Real.exp (-s * w z)) p - EU (fun z => Real.exp (-s * w z)) q := by
    rw [EU_eq_sum _ (Finset.subset_union_left (s₂ := q.weights.support)),
      EU_eq_sum _ (Finset.subset_union_right (s₁ := p.weights.support)),
      ← Finset.sum_sub_distrib, expSum]
    refine (Finset.sum_subset h1 fun z _ hz => ?_).trans (Finset.sum_congr rfl fun z _ => by ring)
    have h3 : p.weights z = q.weights z := by
      by_contra h
      exact hz ((hF z).2 h)
    simp only [h3, sub_self, zero_mul]
  rw [show f = fun z => -s⁻¹ * Real.exp (-s * w z) + d from funext hf, EU_affine, EU_affine, h2]
  ring

/-- A family of exponential utilities, shifted and scaled: CARA with `w z = z`, and CRRA with
`w z = log z` and the parameter moved by one. -/
theorem statics_of_shape {f : ℝ → S → ℝ} {w : S → ℝ} {e : ℝ → ℝ}
    (hw : StrictMono w) (hf : ∀ s, s ≠ 0 → ∀ z, f s z = -s⁻¹ * Real.exp (-s * w z) + e s)
    {p q : Lottery S} (hpq : p ≠ q) (hs : ∀ s, 0 < s → EU (f s) p < EU (f s) q) :
    ((∀ z, p.weights z ≠ q.weights z → 0 ≤ w z) →
      ∃ T, StrictMonoOn (fun s => EU (f s) p - EU (f s) q) (Set.Ici T)) ∧
    ((∃ z, p.weights z ≠ q.weights z ∧ w z < 0) →
      ∃ T, StrictAntiOn (fun s => EU (f s) p - EU (f s) q) (Set.Ici T)) := by
  obtain ⟨F, z₀, h0, hF, hmin⟩ := exists_least_difference hpq hw
  have hc : 0 < p.weights z₀ - q.weights z₀ := by
    refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) (sub_ne_zero.2 ((hF z₀).1 h0)).symm
    have hF' : ∀ z, z ∈ F ↔ q.weights z ≠ p.weights z := fun z => (hF z).trans ne_comm
    obtain ⟨s, h1, h2⟩ := ((eventually_expSum_pos (c := fun z => q.weights z - p.weights z) h0
      (by linarith) hmin).and (Filter.eventually_gt_atTop 0)).exists
    have h3 := difference_eq_expSum hF' (hf s h2.ne')
    have h4 := mul_pos (inv_pos.2 h2) h1
    linarith [hs s h2]
  have key : ∀ s, 0 < s → EU (f s) p - EU (f s) q =
      -(s⁻¹ * expSum F (fun z => p.weights z - q.weights z) w s) := fun s h => by
    rw [← difference_eq_expSum hF (hf s h.ne')]
    ring
  constructor
  · intro h
    obtain ⟨T, hT, h1⟩ := expSum_div_strictAntiOn (c := fun z => p.weights z - q.weights z) h0 hc
      hmin (h z₀ ((hF z₀).1 h0))
    refine ⟨T, fun s hs' t ht hst => ?_⟩
    simp only
    rw [key s (lt_of_lt_of_le hT hs'), key t (lt_of_lt_of_le hT ht)]
    exact neg_lt_neg (h1 hs' ht hst)
  · rintro ⟨z, hz, hz0⟩
    have h2 : w z₀ < 0 := by
      by_cases e : z = z₀
      · rwa [← e]
      · exact (hmin z ((hF z).2 hz) e).trans hz0
    obtain ⟨T, hT, h1⟩ := expSum_div_strictMonoOn (c := fun z => p.weights z - q.weights z) h0 hc
      hmin h2
    refine ⟨T, fun s hs' t ht hst => ?_⟩
    simp only
    rw [key s (lt_of_lt_of_le hT hs'), key t (lt_of_lt_of_le hT ht)]
    exact neg_lt_neg (h1 hs' ht hst)

/-- Two different lotteries tie only for countably many parameters. -/
theorem countable_ties_of_shape {f : ℝ → S → ℝ} {w : S → ℝ} {e : ℝ → ℝ} (hw : StrictMono w)
    (hf : ∀ s, s ≠ 0 → ∀ z, f s z = -s⁻¹ * Real.exp (-s * w z) + e s) {p q : Lottery S}
    (hpq : p ≠ q) : {s | EU (f s) p = EU (f s) q}.Countable := by
  have key : ∀ (p q : Lottery S) (F : Finset S) (z₀ : S), z₀ ∈ F →
      (∀ z, z ∈ F ↔ p.weights z ≠ q.weights z) → (∀ z ∈ F, z ≠ z₀ → w z₀ < w z) →
      q.weights z₀ < p.weights z₀ → {s | EU (f s) p = EU (f s) q}.Countable := by
    intro p q F z₀ h0 hF hmin hlt
    refine ((countable_zeros (c := fun z => p.weights z - q.weights z) h0 (sub_pos.2 hlt)
      hmin).union (Set.countable_singleton 0)).mono fun s hs => ?_
    by_cases h : s = 0
    · exact Or.inr h
    · refine Or.inl ?_
      have h1 := difference_eq_expSum hF (hf s h)
      have hs' : EU (f s) p = EU (f s) q := hs
      rw [hs', sub_self] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero h)
  obtain ⟨F, z₀, h0, hF, hmin⟩ := exists_least_difference hpq hw
  rcases lt_or_gt_of_ne ((hF z₀).1 h0) with h | h
  · have := key q p F z₀ h0 (fun z => (hF z).trans ne_comm) hmin h
    simpa only [eq_comm] using this
  · exact key p q F z₀ h0 hF hmin h

theorem cara_shape (s : ℝ) (hs : s ≠ 0) (z : ℝ) : cara s z = -s⁻¹ * Real.exp (-s * z) + 0 := by
  rw [cara, ite_eq_right hs]
  ring

theorem crra_shape (s : ℝ) (hs : s ≠ 0) {z : ℝ} (hz : 0 < z) :
    crra (s + 1) z = -s⁻¹ * Real.exp (-s * Real.log z) + s⁻¹ := by
  rw [crra, ite_eq_right (by simpa using hs), Real.rpow_def_of_pos hz,
    show 1 - (s + 1) = -s by ring, show Real.log z * -s = -s * Real.log z by ring]
  field_simp
  ring

theorem strictMono_log_prize (hS : S ⊆ Set.Ioi 0) : StrictMono fun z : S => Real.log z :=
  fun x _ hxy => Real.log_lt_log (hS x.2) hxy

/-- The CARA value of a spread `p` of `q`, relative to `q`, for large `θ`. -/
theorem cara_difference_statics {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 0 ≤ (z : ℝ)) → ∃ T, StrictMonoOn (fun θ =>
      EU (fun z : S => cara θ z) p - EU (fun z : S => cara θ z) q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 0) → ∃ T, StrictAntiOn (fun θ =>
      EU (fun z : S => cara θ z) p - EU (fun z : S => cara θ z) q) (Set.Ici T)) :=
  statics_of_shape (f := fun θ z => cara θ z) (w := fun z : S => (z : ℝ)) (e := fun _ => 0)
    (fun _ _ h => h) (fun s hs z => cara_shape s hs z) hpq fun s hs =>
      not_le.1 fun hn => absurd ((cara_spread_iff h hpq s).1 hn) (not_le.2 hs)

/-- The CRRA value of a spread `p` of `q`, relative to `q`, for large `θ`. -/
theorem crra_difference_statics (hS : S ⊆ Set.Ioi 0) {p q : Lottery S} (h : ConcaveOrder q p)
    (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 1 ≤ (z : ℝ)) → ∃ T, StrictMonoOn (fun θ =>
      EU (fun z : S => crra θ z) p - EU (fun z : S => crra θ z) q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 1) → ∃ T, StrictAntiOn (fun θ =>
      EU (fun z : S => crra θ z) p - EU (fun z : S => crra θ z) q) (Set.Ici T)) := by
  obtain ⟨h1, h2⟩ := statics_of_shape (f := fun θ (z : S) => crra (θ + 1) z)
    (w := fun z : S => Real.log z) (e := fun s => s⁻¹) (strictMono_log_prize hS)
    (fun s hs z => crra_shape s hs (hS z.2)) hpq fun s hs =>
      not_le.1 fun hn => absurd ((crra_spread_iff hS h hpq (s + 1)).1 hn) (by linarith)
  constructor
  · intro h3
    obtain ⟨T, hT⟩ := h1 fun z hz => Real.log_nonneg (h3 z hz)
    refine ⟨T + 1, fun s hs t ht hst => ?_⟩
    have hs' : T + 1 ≤ s := hs
    have ht' : T + 1 ≤ t := ht
    have := hT (a := s - 1) (b := t - 1) (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
    simpa only [sub_add_cancel] using this
  · rintro ⟨z, hz, hz1⟩
    obtain ⟨T, hT⟩ := h2 ⟨z, hz, Real.log_neg (hS z.2) hz1⟩
    refine ⟨T + 1, fun s hs t ht hst => ?_⟩
    have hs' : T + 1 ≤ s := hs
    have ht' : T + 1 ≤ t := ht
    have := hT (a := s - 1) (b := t - 1) (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
    simpa only [sub_add_cancel] using this

/-- Two different lotteries are equally good for only countably many CARA parameters. -/
theorem cara_countable_ties {p q : Lottery S} (hpq : p ≠ q) :
    {θ | EU (fun z : S => cara θ z) p = EU (fun z : S => cara θ z) q}.Countable :=
  countable_ties_of_shape (f := fun θ z => cara θ z) (w := fun z : S => (z : ℝ)) (e := fun _ => 0)
    (fun _ _ h => h) (fun s hs z => cara_shape s hs z) hpq

/-- Two different lotteries are equally good for only countably many CRRA parameters. -/
theorem crra_countable_ties (hS : S ⊆ Set.Ioi 0) {p q : Lottery S} (hpq : p ≠ q) :
    {θ | EU (fun z : S => crra θ z) p = EU (fun z : S => crra θ z) q}.Countable := by
  have h := countable_ties_of_shape (f := fun θ (z : S) => crra (θ + 1) z)
    (w := fun z : S => Real.log z) (e := fun s => s⁻¹) (strictMono_log_prize hS)
    (fun s hs z => crra_shape s hs (hS z.2)) hpq
  refine (h.image fun s => s + 1).mono ?_
  intro θ hθ
  refine ⟨θ - 1, ?_, sub_add_cancel θ 1⟩
  simpa only [Set.mem_ofPred_eq, sub_add_cancel] using hθ

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stochastic risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 58-59). For a parametric family `u θ` of
Bernoulli utilities, such as CARA or CRRA, there are two ways to make the choice between two
lotteries random: a shock to the parameter `θ` (`paramREU`), or independent shocks to the values of
the lotteries (`paramAREU`).

* If `q` strictly dominates `p`, then `p` is never chosen in the first model; in the second model it
  is chosen with positive probability, which is close to `1/2` if `q` is only slightly better.
* If `p` is a mean-preserving spread of `q`, the probability of choosing `p` decreases in `θ` in the
  first model. In the second model with full support it is eventually increasing in `θ` if all
  prizes with different probabilities are nonnegative (CARA) or at least `1` (CRRA), as in the
  results that the book cites. Without this assumption it is eventually strictly decreasing, so the
  statement on p. 59 is not true in general (`claim_4_6_areu_cara_printed_false`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

variable {S : Set ℝ}

/-- **The choice probability with a random parameter** (Strzalecki, p. 58): the probability that
`p` is at least as good as `q` for the utility `u (θ + e)`, where `e` has law `μ`. -/
noncomputable def paramREU (μ : Measure ℝ) (u : ℝ → ℝ → ℝ) (θ : ℝ) (p q : Lottery S) : ℝ :=
  μ.real {e | EU (fun z : S => u (θ + e) z) q ≤ EU (fun z : S => u (θ + e) z) p}

/-- **The choice probability with i.i.d. shocks to the values of the lotteries** (Strzalecki,
p. 58), for shocks with law `ν`. -/
noncomputable def paramAREU (ν : Measure ℝ) (u : ℝ → ℝ → ℝ) (θ : ℝ) (p q : Lottery S) : ℝ :=
  gap ν (EU (fun z : S => u θ z) p - EU (fun z : S => u θ z) q)

/-- `paramREU` is the choice probability of the random expected utility with the utility
`u (θ + e)`. -/
theorem paramREU_eq {μ : Measure ℝ} {u : ℝ → ℝ → ℝ} {θ : ℝ} {ρ : SCF (Lottery S)}
    (h : REURep μ (fun e => EU fun z : S => u (θ + e) z) ρ) {p q : Lottery S} (hpq : p ≠ q) :
    ρ.binary p q = paramREU μ u θ p q := by
  classical
  rw [ρ.binary_of_ne hpq, h.ru.prob_eq _ p (by simp), paramREU]
  congr 1
  ext e
  simp [argmaxEvent]

/-- `paramAREU` is the choice probability of the i.i.d. AREU with the utility `u θ`. -/
theorem paramAREU_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → Lottery S → ℝ}
    {ν : Measure ℝ} {u : ℝ → ℝ → ℝ} {θ : ℝ} {ρ : SCF (Lottery S)}
    (h : IIDAREURep P (fun z : S => u θ z) ε ν ρ) (p q : Lottery S) :
    ρ.binary p q = paramAREU ν u θ p q :=
  h.binary_eq p q

theorem reu_exists_of_countable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {u : ℝ → ℝ → ℝ} (hu : ∀ z, Measurable fun θ => u θ z)
    (h : ∀ p q : Lottery S, p ≠ q →
      {θ | EU (fun z : S => u θ z) p = EU (fun z : S => u θ z) q}.Countable) (θ : ℝ) :
    ∃ ρ : SCF (Lottery S), REURep μ (fun e => EU fun z : S => u (θ + e) z) ρ := by
  refine exists_reuRep μ (v := fun e (z : S) => u (θ + e) z)
    (measurable_pi_iff.2 fun z => (hu z).comp (measurable_const_add θ)) fun p q hpq => ?_
  have h1 := (h p q hpq).preimage (add_right_injective θ)
  exact measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero μ)

/-- **CARA with a random coefficient of risk aversion is a random expected utility** if the law of
the shock has no atoms (Strzalecki, p. 58). -/
theorem claim_4_6_cara_reu {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] (θ : ℝ) :
    ∃ ρ : SCF (Lottery S), REURep μ (fun e => EU fun z : S => cara (θ + e) z) ρ :=
  reu_exists_of_countable measurable_cara (fun _ _ h => cara_countable_ties h) θ

/-- **CRRA with a random coefficient of risk aversion is a random expected utility** if the law of
the shock has no atoms (Strzalecki, p. 58). -/
theorem claim_4_6_crra_reu (hS : S ⊆ Set.Ioi 0) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (θ : ℝ) :
    ∃ ρ : SCF (Lottery S), REURep μ (fun e => EU fun z : S => crra (θ + e) z) ρ :=
  reu_exists_of_countable measurable_crra (fun _ _ h => crra_countable_ties hS h) θ

theorem strictMono_cara_prize (θ : ℝ) : StrictMono fun z : S => cara θ z :=
  fun _ _ h => strictMono_cara θ h

/-! ### First-order stochastic dominance -/

/-- **A strictly dominated lottery is never chosen if only the parameter is random** (Strzalecki,
p. 58): all utilities are increasing. -/
theorem claim_4_6_dominated_reu (μ : Measure ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ θ, StrictMono fun z : S => u θ z) (θ : ℝ) {p q : Lottery S} (hpq : p ≠ q)
    (h : FOSD q p) : paramREU μ u θ p q = 0 := by
  have e : {e | EU (fun z : S => u (θ + e) z) q ≤ EU (fun z : S => u (θ + e) z) p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun e he =>
      absurd (h.EU_lt hpq.symm (hu (θ + e))) (not_lt.2 he)
  rw [paramREU, e, measureReal_empty]

/-- **A strictly dominated lottery is chosen with positive probability if the shocks to the values
have full support** (Strzalecki, p. 58), but with probability less than `1/2`. -/
theorem claim_4_6_dominated_areu (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [ν.IsOpenPosMeasure] {u : ℝ → ℝ → ℝ} (hu : ∀ θ, StrictMono fun z : S => u θ z) (θ : ℝ)
    {p q : Lottery S} (hpq : p ≠ q) (h : FOSD q p) :
    0 < paramAREU ν u θ p q ∧ paramAREU ν u θ p q < 1 / 2 := by
  refine ⟨gap_pos ν _, ?_⟩
  rw [← gap_zero ν]
  exact gap_strictMono ν (sub_neg.2 (h.EU_lt hpq.symm (hu θ)))

/-- **The two models differ most if `q` is just a little bit better than `p`** (Strzalecki,
pp. 58-59): let `q` strictly dominate `p` and take the mixtures `a q + (1-a) p`. They dominate `p`
strictly, so `p` is never chosen if the parameter is random; with i.i.d. shocks to the values the
probability of choosing `p` tends to `1/2` as `a` tends to zero. -/
theorem claim_4_6_slightly_better (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {u : ℝ → ℝ → ℝ} (hu : ∀ θ, StrictMono fun z : S => u θ z) (θ : ℝ)
    {p q : Lottery S} (hpq : p ≠ q) (h : FOSD q p) :
    (∀ a : unitInterval, 0 < (a : ℝ) → FOSD (mix a q p) p ∧ mix a q p ≠ p ∧
      paramREU μ u θ p (mix a q p) = 0) ∧
    Filter.Tendsto (fun a : unitInterval => paramAREU ν u θ p (mix a q p)) (nhds 0)
      (nhds (1 / 2)) := by
  constructor
  · intro a ha
    have h1 : FOSD (mix a q p) p := fun f hf => by
      rw [EU_mix]
      have := mul_le_mul_of_nonneg_left (h f hf) ha.le
      linarith
    have h2 : mix a q p ≠ p := fun e => hpq (mix_left_injective ha (by rw [e, mix_self])).symm
    exact ⟨h1, h2, claim_4_6_dominated_reu μ hu θ h2.symm h1⟩
  · have hc : Continuous fun a : unitInterval => paramAREU ν u θ p (mix a q p) := by
      unfold paramAREU
      refine (continuous_gap ν).comp ?_
      simp only [EU_mix]
      fun_prop
    have h1 := hc.tendsto 0
    have e : paramAREU ν u θ p (mix 0 q p) = 1 / 2 := by
      rw [paramAREU, EU_mix, ← gap_zero ν]
      congr 1
      simp
    rwa [e] at h1

/-! ### Mean-preserving spreads: a random parameter -/

theorem paramREU_spread {μ : Measure ℝ} {u : ℝ → ℝ → ℝ} {p q : Lottery S}
    (h : ∀ θ, EU (fun z : S => u θ z) q ≤ EU (fun z : S => u θ z) p ↔ θ ≤ 0) (θ : ℝ) :
    paramREU μ u θ p q = μ.real (Set.Iic (-θ)) := by
  rw [paramREU]
  congr 1
  ext e
  rw [Set.mem_ofPred_eq, h, Set.mem_Iic]
  constructor <;> intro h <;> linarith

theorem antitone_lower_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Antitone (fun θ : ℝ => μ.real (Set.Iic (-θ))) ∧
      (μ.IsOpenPosMeasure → StrictAnti (fun θ : ℝ => μ.real (Set.Iic (-θ))) ∧
        ∀ θ : ℝ, 0 < μ.real (Set.Iic (-θ))) := by
  refine ⟨fun s t h => measureReal_mono (Set.Iic_subset_Iic.2 (neg_le_neg h)), fun _ => ⟨?_, ?_⟩⟩
  · intro s t h
    have h1 : 0 < μ.real (Set.Ioo (-t) (-s)) :=
      ENNReal.toReal_pos (isOpen_Ioo.measure_pos μ (Set.nonempty_Ioo.2 (neg_lt_neg h))).ne'
        (measure_ne_top _ _)
    have h2 : μ.real (Set.Iic (-t)) + μ.real (Set.Ioo (-t) (-s)) ≤ μ.real (Set.Iic (-s)) := by
      have hd : Disjoint (Set.Iic (-t)) (Set.Ioo (-t) (-s)) :=
        Set.disjoint_left.2 fun x (hx : x ≤ -t) hx' => not_lt.2 hx hx'.1
      rw [← measureReal_union hd measurableSet_Ioo]
      refine measureReal_mono (Set.union_subset (Set.Iic_subset_Iic.2 (neg_le_neg h.le)) ?_)
      exact fun x hx => hx.2.le
    simp only
    linarith
  · intro θ
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    exact lt_of_lt_of_le (isOpen_Iio.measure_pos μ ⟨-θ - 1, by simp⟩)
      (measure_mono Set.Iio_subset_Iic_self)

/-- **With a random CARA coefficient, a mean-preserving spread is chosen with a probability that
decreases in risk aversion** (Strzalecki, p. 59 and footnote 12): it is the probability of a
risk-loving or risk-neutral coefficient, `P(θ + e ≤ 0)`. With full support it is positive and
strictly decreasing. -/
theorem claim_4_6_cara_reu_decreasing (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : Lottery S}
    (h : ConcaveOrder q p) (hpq : p ≠ q) :
    (∀ θ, paramREU μ cara θ p q = μ.real (Set.Iic (-θ))) ∧
      Antitone (fun θ => paramREU μ cara θ p q) ∧
      (μ.IsOpenPosMeasure → StrictAnti (fun θ => paramREU μ cara θ p q) ∧
        ∀ θ, 0 < paramREU μ cara θ p q) := by
  have e : ∀ θ, paramREU μ cara θ p q = μ.real (Set.Iic (-θ)) :=
    paramREU_spread (cara_spread_iff h hpq)
  simp only [e]
  exact ⟨fun _ => trivial, antitone_lower_tail μ⟩

/-- **With a random CRRA coefficient, a mean-preserving spread is chosen with a probability that
decreases in risk aversion** (Strzalecki, p. 59 and footnote 12). -/
theorem claim_4_6_crra_reu_decreasing (hS : S ⊆ Set.Ioi 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    (∀ θ, paramREU μ crra θ p q = μ.real (Set.Iic (-θ))) ∧
      Antitone (fun θ => paramREU μ crra θ p q) ∧
      (μ.IsOpenPosMeasure → StrictAnti (fun θ => paramREU μ crra θ p q) ∧
        ∀ θ, 0 < paramREU μ crra θ p q) := by
  have e : ∀ θ, paramREU μ crra θ p q = μ.real (Set.Iic (-θ)) :=
    paramREU_spread (crra_spread_iff hS h hpq)
  simp only [e]
  exact ⟨fun _ => trivial, antitone_lower_tail μ⟩

/-- The lottery that pays `x` or `y` with probability `1/2`, compared with its mean `m`. -/
theorem half_spread {x y m : S} (hxm : (x : ℝ) < m) (hm : (m : ℝ) = (x + y) / 2) :
    ConcaveOrder (pointMass m) (mix CE.StochasticChoice.half (pointMass x) (pointMass y)) ∧
      mix CE.StochasticChoice.half (pointMass x) (pointMass y) ≠ pointMass m ∧
      (mix CE.StochasticChoice.half (pointMass x) (pointMass y)).weights x ≠
        (pointMass m).weights x := by
  classical
  have hc : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  have h1 : (pointMass m).weights x = 0 := by
    rw [pointMass_weights]
    simp [Subtype.ext_iff, hxm.ne']
  have h2 : (mix CE.StochasticChoice.half (pointMass x) (pointMass y)).weights x ≠
      (pointMass m).weights x := by
    rw [h1, mix_weights, hc]
    have h3 : (pointMass x).weights x = 1 := by simp [pointMass_weights]
    have h4 : 0 ≤ (pointMass y).weights x := (pointMass y).nonneg x
    rw [h3]
    intro h5
    linarith
  refine ⟨claim_4_1_spread_instance (a := 1 / 2) (by norm_num) (by norm_num) ?_,
    fun e => h2 (by rw [e]), h2⟩
  rw [hm]
  ring

theorem uniformShock_nullSingletonClass : NullSingletonClass uniformShock :=
  ⟨fun x => uniformShock_facts.2.1 (measure_singleton x)⟩

/-- **A random expected utility that is monotone in both orders** (Strzalecki, p. 58, Table 4.1,
rows 4 and 5): CARA with a coefficient that is uniformly distributed on `[1, 2]`. -/
theorem claim_4_6_monotone_instance (S : Set ℝ) : ∃ ρ : SCF (Lottery S), HasREU ρ ∧
    ∀ p q, p ≠ q → (FOSD p q ∨ ConcaveOrder p q) → ρ.binary p q = 1 := by
  obtain ⟨h1, -, h3⟩ := uniformShock_facts
  have := uniformShock_nullSingletonClass
  obtain ⟨ρ, h⟩ := claim_4_6_cara_reu (S := S) (μ := uniformShock) 1
  refine ⟨ρ, h.hasREU, fun p q hpq hd => ?_⟩
  have h4 : ρ.binary q p = 0 := by
    rw [paramREU_eq h hpq.symm]
    rcases hd with hd | hd
    · exact claim_4_6_dominated_reu _ strictMono_cara_prize 1 hpq.symm hd
    · rw [(claim_4_6_cara_reu_decreasing uniformShock hd hpq.symm).1 1]
      have h5 : uniformShock (Set.Iic (-1)) = 0 := by
        refine measure_mono_null ?_ ((prob_compl_eq_zero_iff measurableSet_Icc).2 h3)
        intro x (hx : x ≤ -1) hx'
        linarith [hx'.1]
      rw [measureReal_def, h5, ENNReal.toReal_zero]
  linarith [ρ.binary_add p q]

/-- **Row 5 of Table 4.1 needs concave utilities** (Strzalecki, p. 58): the definition of random
expected utility allows risk-loving utilities. With a CARA coefficient that is uniformly
distributed on `[-2, -1]`, the sure payoff `-1` is never chosen over an equal chance of `-2` and
`0`. -/
theorem claim_4_6_cv_printed_false : ∃ (ρ : SCF (Lottery (Set.univ : Set ℝ)))
    (p q : Lottery (Set.univ : Set ℝ)), HasREU ρ ∧ ConcaveOrder p q ∧ p ≠ q ∧
      ρ.binary p q = 0 := by
  obtain ⟨h1, -, h3⟩ := uniformShock_facts
  have := uniformShock_nullSingletonClass
  obtain ⟨ρ, h⟩ := claim_4_6_cara_reu (S := (Set.univ : Set ℝ)) (μ := uniformShock) (-2)
  obtain ⟨h4, h5, -⟩ := half_spread (x := (⟨-2, trivial⟩ : (Set.univ : Set ℝ)))
    (y := ⟨0, trivial⟩) (m := ⟨-1, trivial⟩) (by norm_num) (by norm_num)
  refine ⟨ρ, _, _, h.hasREU, h4, h5.symm, ?_⟩
  have h6 := paramREU_eq h h5
  rw [(claim_4_6_cara_reu_decreasing uniformShock h4 h5).1] at h6
  have h7 : uniformShock (Set.Iic (-(-2))) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← h3]
    refine measure_mono fun x hx => ?_
    change x ≤ -(-2)
    linarith [hx.2]
  rw [measureReal_def, h7, ENNReal.toReal_one] at h6
  linarith [ρ.binary_add (pointMass (⟨-1, trivial⟩ : (Set.univ : Set ℝ)))
    (mix CE.StochasticChoice.half (pointMass ⟨-2, trivial⟩) (pointMass ⟨0, trivial⟩))]

/-! ### Mean-preserving spreads: shocks to the values -/

/-- **With i.i.d. shocks to the CARA values, the probability of choosing a mean-preserving spread is
eventually increasing in risk aversion** (Strzalecki, p. 59), if the lotteries differ only at
nonnegative prizes; if they differ at a negative prize, it is eventually strictly decreasing. -/
theorem claim_4_6_cara_areu (ν : Measure ℝ) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 0 ≤ (z : ℝ)) →
      ∃ T, StrictMonoOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 0) →
      ∃ T, StrictAntiOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) := by
  obtain ⟨h1, h2⟩ := cara_difference_statics h hpq
  exact ⟨fun h3 => (h1 h3).imp fun T hT => (gap_strictMono ν).comp_strictMonoOn hT,
    fun h3 => (h2 h3).imp fun T hT => (gap_strictMono ν).comp_strictAntiOn hT⟩

/-- **With i.i.d. shocks to the CRRA values, the probability of choosing a mean-preserving spread is
eventually increasing in risk aversion** (Strzalecki, p. 59), if the lotteries differ only at prizes
that are at least `1`; if they differ at a prize below `1`, it is eventually strictly
decreasing. -/
theorem claim_4_6_crra_areu (hS : S ⊆ Set.Ioi 0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [ν.IsOpenPosMeasure] {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) :
    ((∀ z : S, p.weights z ≠ q.weights z → 1 ≤ (z : ℝ)) →
      ∃ T, StrictMonoOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T)) ∧
    ((∃ z : S, p.weights z ≠ q.weights z ∧ (z : ℝ) < 1) →
      ∃ T, StrictAntiOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T)) := by
  obtain ⟨h1, h2⟩ := crra_difference_statics hS h hpq
  exact ⟨fun h3 => (h1 h3).imp fun T hT => (gap_strictMono ν).comp_strictMonoOn hT,
    fun h3 => (h2 h3).imp fun T hT => (gap_strictMono ν).comp_strictAntiOn hT⟩

theorem not_monotoneOn_of_strictAntiOn {f : ℝ → ℝ} {T : ℝ} (h : StrictAntiOn f (Set.Ici T)) :
    ¬ ∃ T', MonotoneOn f (Set.Ici T') := by
  rintro ⟨T', h'⟩
  have h1 : max T T' < max T T' + 1 := lt_add_one _
  have h2 := h (le_max_left T T') ((le_max_left T T').trans h1.le) h1
  exact absurd (h' (le_max_right T T') ((le_max_right T T').trans h1.le) h1.le) (not_le.2 h2)

/-- **The statement on p. 59 of Strzalecki is not true for negative payoffs**: with CARA utilities
and i.i.d. shocks with full support, `θ ↦ ρ_θ(p, q)` need not be increasing above some level of
risk aversion. For `q` the sure payoff `-1` and `p` an equal chance of `-2` and `0`, it is
eventually strictly decreasing. -/
theorem claim_4_6_areu_cara_printed_false : ∃ (ν : Measure ℝ) (p q : Lottery (Set.univ : Set ℝ)),
    IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ν ≪ volume ∧ ConcaveOrder q p ∧ p ≠ q ∧
      (∃ T, StrictAntiOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) ∧
      ¬ ∃ T, MonotoneOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T) := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5, h6⟩ := half_spread (x := (⟨-2, trivial⟩ : (Set.univ : Set ℝ)))
    (y := ⟨0, trivial⟩) (m := ⟨-1, trivial⟩) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := (claim_4_6_cara_areu ν h4 h5).2 ⟨_, h6, by norm_num⟩
  exact ⟨ν, _, _, h1, h3, h2, h4, h5, ⟨T, hT⟩, not_monotoneOn_of_strictAntiOn hT⟩

/-- **The statement on p. 59 of Strzalecki is not true for CRRA and payoffs below one**: take the
sure payoff `1/2` and an equal chance of `1/4` and `3/4`. Since the CRRA ranking does not depend on
the unit of money, but the utility differences do, the condition is on the unit of money. -/
theorem claim_4_6_areu_crra_printed_false : ∃ (ν : Measure ℝ) (p q : Lottery (Set.Ioi (0 : ℝ))),
    IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ν ≪ volume ∧ ConcaveOrder q p ∧ p ≠ q ∧
      (∃ T, StrictAntiOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T)) ∧
      ¬ ∃ T, MonotoneOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T) := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5, h6⟩ := half_spread (x := (⟨1 / 4, by norm_num⟩ : Set.Ioi (0 : ℝ)))
    (y := ⟨3 / 4, by norm_num⟩) (m := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := (claim_4_6_crra_areu subset_rfl ν h4 h5).2 ⟨_, h6, by norm_num⟩
  exact ⟨ν, _, _, h1, h3, h2, h4, h5, ⟨T, hT⟩, not_monotoneOn_of_strictAntiOn hT⟩

/-- **The statement on p. 59 of Strzalecki is true in an instance**: for the sure payoff `2` and an
equal chance of `1` and `3`, with CARA or CRRA utilities, the probability of choosing the spread is
eventually strictly increasing in risk aversion. -/
theorem claim_4_6_areu_increasing_instance : ∃ (ν : Measure ℝ) (p q : Lottery (Set.Ioi (0 : ℝ))),
    IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ν ≪ volume ∧ ConcaveOrder q p ∧ p ≠ q ∧
      (∃ T, StrictMonoOn (fun θ => paramAREU ν cara θ p q) (Set.Ici T)) ∧
      ∃ T, StrictMonoOn (fun θ => paramAREU ν crra θ p q) (Set.Ici T) := by
  classical
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  let x : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let m : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  let y : Set.Ioi (0 : ℝ) := ⟨3, by norm_num⟩
  have hx : (x : ℝ) = 1 := rfl
  have hm : (m : ℝ) = 2 := rfl
  have hy : (y : ℝ) = 3 := rfl
  obtain ⟨h4, h5, -⟩ := half_spread (x := x) (y := y) (m := m) (by rw [hx, hm]; norm_num)
    (by rw [hx, hm, hy]; norm_num)
  have h6 : ∀ z : Set.Ioi (0 : ℝ), (mix CE.StochasticChoice.half (pointMass x)
      (pointMass y)).weights z ≠ (pointMass m).weights z → 1 ≤ (z : ℝ) := by
    intro z hz
    by_contra hn
    refine hz ?_
    have h7 : ∀ w : Set.Ioi (0 : ℝ), 1 ≤ (w : ℝ) → (pointMass w).weights z = 0 := by
      intro w hw
      have hne : z ≠ w := fun e => hn (e ▸ hw)
      simp [pointMass_weights, hne.symm]
    rw [mix_weights, h7 x hx.ge, h7 y (by rw [hy]; norm_num), h7 m (by rw [hm]; norm_num)]
    ring
  exact ⟨ν, _, _, h1, h3, h2, h4, h5, (claim_4_6_cara_areu ν h4 h5).1 fun z _ => z.2.le,
    (claim_4_6_crra_areu subset_rfl ν h4 h5).1 h6⟩

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The common ratio paradox

Strzalecki, *Stochastic Choice Theory*, Examples 4.11 and 4.24 (pp. 51, 58). The lottery `p` pays
4000 with probability `.8`, and `q` pays 3000 for sure; `p' = .25 p + .75 δ₀` and
`q' = .25 q + .75 δ₀`.

* Independence links the two choices, so at least 45 of the 95 subjects of Kahneman and Tversky
  violate it (`example_4_11`, `example_4_11_count`).
* Under random expected utility `ρ(p', q') = ρ(p, q)`. In an i.i.d. AREU the two probabilities are
  on the same side of `1/2`, and the one of the second pair is closer to `1/2`.
* So `ρ(p', q') > ρ(p, q)` holds in an i.i.d. AREU when `E_q v > E_p v`. This needs enough risk
  aversion: since `p` has the larger mean, a strictly concave `v` that is close to linear gives the
  opposite inequality (`example_4_24_printed_false`).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

/-! ### Mixing two lotteries with a third one -/

variable {Z : Type u} {ρ : SCF (Lottery Z)}

/-- Linearity for two lotteries. -/
theorem Linearity.binary_mix (h : Linearity ρ) {a : unitInterval} (h0 : 0 < (a : ℝ))
    (h1 : (a : ℝ) < 1) (p q r : Lottery Z) :
    ρ.binary (mix a p r) (mix a q r) = ρ.binary p q := by
  classical
  by_cases hpq : p = q
  · rw [hpq, SCF.binary_self, SCF.binary_self]
  · have h2 := h a h0 h1 {p, q} p (by simp) r
    have e : mixMenus a {p, q} {r} = {mix a p r, mix a q r} := by
      ext s
      simp only [mem_mixMenus, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    rw [e, ← ρ.binary_of_ne hpq, ← ρ.binary_of_ne fun e => hpq (mix_left_injective h0 e)] at h2
    exact h2.symm

/-- **The common ratio effect in an i.i.d. AREU** (Strzalecki, p. 58, Example 4.24): mixing with a
third lottery brings the choice probability closer to `1/2` and leaves it on the same side. -/
theorem claim_4_6_common_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Z → ℝ}
    {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} (h : IIDAREURep P v ε ν ρ) {a : unitInterval}
    (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1) (p q r : Lottery Z) :
    (1 / 2 ≤ ρ.binary (mix a p r) (mix a q r) ↔ 1 / 2 ≤ ρ.binary p q) ∧
      (EU v p < EU v q → ρ.binary p q ≤ ρ.binary (mix a p r) (mix a q r) ∧
        ρ.binary (mix a p r) (mix a q r) < 1 / 2 ∧
        (ν.IsOpenPosMeasure → ρ.binary p q < ρ.binary (mix a p r) (mix a q r))) ∧
      (EU v q < EU v p → ρ.binary (mix a p r) (mix a q r) ≤ ρ.binary p q ∧
        1 / 2 < ρ.binary (mix a p r) (mix a q r) ∧
        (ν.IsOpenPosMeasure → ρ.binary (mix a p r) (mix a q r) < ρ.binary p q)) := by
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  have e : EU v (mix a p r) - EU v (mix a q r) = a * (EU v p - EU v q) := by
    rw [EU_mix, EU_mix]
    ring
  simp only [h.binary_eq, e]
  set d := EU v p - EU v q with hd
  refine ⟨?_, fun h2 => ?_, fun h2 => ?_⟩
  · rw [half_le_gap_iff, half_le_gap_iff]
    exact ⟨fun h => nonneg_of_mul_nonneg_right h h0, fun h => mul_nonneg h0.le h⟩
  · have h3 : d < 0 := sub_neg.2 h2
    have h4 : d < a * d := by nlinarith
    refine ⟨gap_mono ν h4.le, ?_, fun _ => gap_strictMono ν h4⟩
    exact not_le.1 fun h5 =>
      absurd ((half_le_gap_iff ν).1 h5) (not_le.2 (mul_neg_of_pos_of_neg h0 h3))
  · have h3 : 0 < d := sub_pos.2 h2
    have h4 : a * d < d := by nlinarith
    exact ⟨gap_mono ν h4.le, gap_gt_half ν (mul_pos h0 h3), fun _ => gap_strictMono ν h4⟩

/-! ### The lotteries of Figure 4.1 -/

/-- The prizes: amounts of money between 0 and 4000. -/
abbrev Payoff : Type := Set.Icc (0 : ℝ) 4000

/-- The payoff zero. -/
def payoff0 : Payoff := ⟨0, by norm_num⟩

/-- The payoff 3000. -/
def payoff3000 : Payoff := ⟨3000, by norm_num⟩

/-- The payoff 4000. -/
def payoff4000 : Payoff := ⟨4000, by norm_num⟩

/-- The probability `.8`. -/
noncomputable def fourFifths : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩

/-- The probability `.25`. -/
noncomputable def oneQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The lottery `p`: 4000 with probability `.8`, otherwise nothing. -/
noncomputable def ratioP : Lottery Payoff :=
  mix fourFifths (pointMass payoff4000) (pointMass payoff0)

/-- The lottery `q`: 3000 for sure. -/
noncomputable def ratioQ : Lottery Payoff := pointMass payoff3000

/-- The lottery `p' = .25 p + .75 δ₀`. -/
noncomputable def ratioP' : Lottery Payoff := mix oneQuarter ratioP (pointMass payoff0)

/-- The lottery `q' = .25 q + .75 δ₀`. -/
noncomputable def ratioQ' : Lottery Payoff := mix oneQuarter ratioQ (pointMass payoff0)

theorem oneQuarter_mem : 0 < (oneQuarter : ℝ) ∧ (oneQuarter : ℝ) < 1 := by
  change (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1
  norm_num

/-- **Figure 4.1** (Strzalecki, p. 51): `p'` pays 4000 with probability `.2` and `q'` pays 3000 with
probability `.25`, and nothing otherwise. -/
theorem figure_4_1 (u : Payoff → ℝ) :
    EU u ratioP = 0.8 * u payoff4000 + 0.2 * u payoff0 ∧ EU u ratioQ = u payoff3000 ∧
      EU u ratioP' = 0.2 * u payoff4000 + 0.8 * u payoff0 ∧
      EU u ratioQ' = 0.25 * u payoff3000 + 0.75 * u payoff0 := by
  have h1 : (fourFifths : ℝ) = 4 / 5 := rfl
  have h2 : (oneQuarter : ℝ) = 1 / 4 := rfl
  simp only [ratioP, ratioQ, ratioP', ratioQ', EU_mix, EU_pointMass, h1, h2]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> ring

/-- **Example 4.11** (Strzalecki, p. 51): by Independence `q` is preferred to `p` if and only if
`q'` is preferred to `p'`, weakly and strictly. -/
theorem example_4_11 {R : Lottery Payoff → Lottery Payoff → Prop} (h : VNMIndependence R) :
    (R ratioQ ratioP ↔ R ratioQ' ratioP') ∧
      ((R ratioQ ratioP ∧ ¬ R ratioP ratioQ) ↔ (R ratioQ' ratioP' ∧ ¬ R ratioP' ratioQ')) := by
  have h1 := h oneQuarter oneQuarter_mem.1 oneQuarter_mem.2 ratioQ ratioP (pointMass payoff0)
  have h2 := h oneQuarter oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ (pointMass payoff0)
  exact ⟨h1, and_congr h1 (not_congr h2)⟩

open Classical in
/-- **Example 4.11, the experiment** (Strzalecki, p. 51): if 80 of 95 subjects strictly prefer `q`
to `p` and only 35 strictly prefer `q'` to `p'`, then at least 45 subjects violate Independence, so
their preferences have no expected utility representation. -/
theorem example_4_11_count {N : Type*} [Fintype N]
    (R : N → Lottery Payoff → Lottery Payoff → Prop)
    (h1 : (Finset.univ.filter fun i => R i ratioQ ratioP ∧ ¬ R i ratioP ratioQ).card = 80)
    (h2 : (Finset.univ.filter fun i => R i ratioQ' ratioP' ∧ ¬ R i ratioP' ratioQ').card = 35) :
    45 ≤ (Finset.univ.filter fun i => ¬ VNMIndependence (R i)).card ∧
      45 ≤ (Finset.univ.filter fun i => ¬ HasEURep (R i)).card := by
  have h3 : 45 ≤ (Finset.univ.filter fun i => ¬ VNMIndependence (R i)).card := by
    have h4 := Finset.le_card_sdiff
      (Finset.univ.filter fun i => R i ratioQ' ratioP' ∧ ¬ R i ratioP' ratioQ')
      (Finset.univ.filter fun i => R i ratioQ ratioP ∧ ¬ R i ratioP ratioQ)
    rw [h1, h2] at h4
    refine le_trans h4 (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi.2 ((example_4_11 h).2.1 hi.1)
  refine ⟨h3, h3.trans (Finset.card_le_card fun i hi => ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun ⟨u, hu⟩ => hi hu.vnmIndependence

/-! ### Example 4.24 -/

/-- **Example 4.24, random expected utility** (Strzalecki, p. 58): the choice probabilities in the
two pairs are always identical. -/
theorem example_4_24_reu {ρ : SCF (Lottery Payoff)} (h : HasREU ρ) :
    ρ.binary ratioP' ratioQ' = ρ.binary ratioP ratioQ := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.linearity.binary_mix oneQuarter_mem.1 oneQuarter_mem.2 _ _ _

/-- **Example 4.24, i.i.d. AREU** (Strzalecki, p. 58): if `v` prefers `q` to `p` and the shocks have
full support, then `ρ(p', q') > ρ(p, q)`, but both probabilities are below `1/2`. -/
theorem example_4_24_areu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Payoff → ℝ}
    {ε : Ω → Lottery Payoff → ℝ} {ν : Measure ℝ} [ν.IsOpenPosMeasure] {ρ : SCF (Lottery Payoff)}
    (h : IIDAREURep P v ε ν ρ) (hv : EU v ratioP < EU v ratioQ) :
    ρ.binary ratioP ratioQ < ρ.binary ratioP' ratioQ' ∧ ρ.binary ratioP' ratioQ' < 1 / 2 := by
  obtain ⟨-, h1, -⟩ := claim_4_6_common_ratio h oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ
    (pointMass payoff0)
  obtain ⟨-, h2, h3⟩ := h1 hv
  exact ⟨h3 inferInstance, h2⟩

/-- **Neither model explains the paradox** (Strzalecki, p. 58): the observed frequencies
`ρ(p, q) = .16` and `ρ(p', q') = .63` contradict both of them, for every `v` and every distribution
of the shocks. -/
theorem example_4_24_data {ρ : SCF (Lottery Payoff)} (h1 : ρ.binary ratioP ratioQ = 0.16)
    (h2 : ρ.binary ratioP' ratioQ' = 0.63) : ¬ HasREU ρ ∧ ¬ HasIIDAREU ρ := by
  constructor
  · intro h
    have := example_4_24_reu h
    rw [h1, h2] at this
    norm_num at this
  · rintro ⟨Ω, _, P, v, ε, ν, h⟩
    have h3 := (claim_4_6_common_ratio h oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ
      (pointMass payoff0)).1
    change 1 / 2 ≤ ρ.binary ratioP' ratioQ' ↔ _ at h3
    rw [h1, h2] at h3
    norm_num at h3

/-- The Bernoulli utilities `z - z² / k` are strictly increasing and strictly concave on the
payoffs, for `k > 8000`. -/
theorem quadratic_payoff {k : ℝ} (hk : 8000 < k) :
    StrictMono (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / k) ∧
      StrictConcaveOnPrizes (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / k) := by
  have hk0 : 0 < k := by linarith
  constructor
  · intro x y hxy
    have h1 : (x : ℝ) < y := hxy
    have h2 := x.2.2
    have h3 := y.2.2
    have e : (y : ℝ) - (y : ℝ) ^ 2 / k - ((x : ℝ) - (x : ℝ) ^ 2 / k) =
        ((y : ℝ) - x) * (k - (y + x)) / k := by
      field_simp
      ring
    have h4 : 0 < ((y : ℝ) - x) * (k - (y + x)) / k :=
      div_pos (mul_pos (by linarith) (by linarith)) hk0
    simp only
    linarith
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_univ (Set.subset_univ _)
      (u := fun z => z - z ^ 2 / k) (u' := fun z => 1 - 2 * z / k) (fun z _ => ?_)
      fun s _ t _ hst => ?_
    · refine ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const k)).congr_deriv ?_
      simp
    · have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst two_pos) hk0
      linarith

/-- **Example 4.24, an instance** (Strzalecki, p. 58): the risk-averse utility `z - z²/10000`
prefers `q` to `p`, so with full support `ρ(p, q) < ρ(p', q') < 1/2`. -/
theorem example_4_24_instance : ∃ (v : Payoff → ℝ) (ν : Measure ℝ) (ρ : SCF (Lottery Payoff)),
    StrictMono v ∧ StrictConcaveOnPrizes v ∧ ν.IsOpenPosMeasure ∧
      IIDAREURep (Measure.infinitePi fun _ => ν) v (fun e => e) ν ρ ∧
      ρ.binary ratioP ratioQ < ρ.binary ratioP' ratioQ' ∧ ρ.binary ratioP' ratioQ' < 1 / 2 := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5⟩ := quadratic_payoff (k := 10000) (by norm_num)
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / 10000) ν h2
  refine ⟨_, ν, ρ, h4, h5, h3, h, example_4_24_areu h ?_⟩
  rw [(figure_4_1 _).1, (figure_4_1 _).2.1]
  norm_num [payoff0, payoff3000, payoff4000]

/-- **Risk aversion of `v` is not enough in Example 4.24**, against the text on p. 58 of
Strzalecki: the strictly concave and increasing utility `z - z²/1000000` prefers `p`, which has the
larger mean, and then `ρ(p', q') < ρ(p, q)`. -/
theorem example_4_24_printed_false : ∃ (v : Payoff → ℝ) (ν : Measure ℝ) (ρ : SCF (Lottery Payoff)),
    StrictMono v ∧ StrictConcaveOnPrizes v ∧ ν.IsOpenPosMeasure ∧
      IIDAREURep (Measure.infinitePi fun _ => ν) v (fun e => e) ν ρ ∧
      ρ.binary ratioP' ratioQ' < ρ.binary ratioP ratioQ := by
  obtain ⟨ν, h1, h2, h3⟩ := fullSupport_instance
  obtain ⟨h4, h5⟩ := quadratic_payoff (k := 1000000) (by norm_num)
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z : Payoff => (z : ℝ) - (z : ℝ) ^ 2 / 1000000) ν h2
  refine ⟨_, ν, ρ, h4, h5, h3, h, ?_⟩
  refine ((claim_4_6_common_ratio h oneQuarter_mem.1 oneQuarter_mem.2 ratioP ratioQ
    (pointMass payoff0)).2.2 ?_).2.2 h3
  rw [(figure_4_1 _).1, (figure_4_1 _).2.1]
  norm_num [payoff0, payoff3000, payoff4000]

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Deliberate randomization between two lotteries

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (p. 59). The preference over lotteries is
represented by a quasi-concave function `V`, and the menu is `{p, q}` with `V(p) > V(q)`; the agent
can choose any mixture `r_α = α p + (1-α) q`.

The book says that `r_α` is weakly preferred to both lotteries as long as `α` is large enough. For a
linear `V`, which is quasi-concave, this holds only for `α = 1`
(`claim_4_7_simple_large_weight_printed_false`). What is true is that the set of such `α` is an
interval with upper end `1` (`claim_4_7_simple_large_weight`). An optimal weight `α*` exists if `V`
is continuous on the segment, and it is unique if `V` is strictly quasi-concave
(`claim_4_7_simple_optimal_weight`), so that the choice probability `ρ(p, q) = α*` is well defined.
-/

namespace Strzalecki.StochasticRisk

variable {Z : Type*}

/-- `V` is **quasi-concave**: a mixture is at least as good as the worse lottery. -/
def QuasiConcavePref (V : Lottery Z → ℝ) : Prop :=
  ∀ (a : unitInterval) (p q : Lottery Z), min (V p) (V q) ≤ V (mix a p q)

/-- `V` is **strictly quasi-concave**: a proper mixture of two different lotteries is better than
the worse one. -/
def StrictQuasiConcavePref (V : Lottery Z → ℝ) : Prop :=
  ∀ (a : unitInterval) (p q : Lottery Z), 0 < (a : ℝ) → (a : ℝ) < 1 → p ≠ q →
    min (V p) (V q) < V (mix a p q)

/-- Expected utility is quasi-concave. -/
theorem quasiConcavePref_EU (u : Z → ℝ) : QuasiConcavePref (EU u) := by
  intro a p q
  rw [EU_mix]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (EU u p) (EU u q)) a.2.1
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (EU u p) (EU u q)) (sub_nonneg.2 a.2.2)
  nlinarith

/-- A mixture with a larger weight on `p` is a mixture of `p` and of the first mixture. -/
theorem exists_mix_mix {a b : unitInterval} (hab : (a : ℝ) ≤ b) (p q : Lottery Z) :
    ∃ c : unitInterval, mix b p q = mix c p (mix a p q) := by
  by_cases ha : (a : ℝ) = 1
  · refine ⟨1, lottery_ext fun z => ?_⟩
    have hb : (b : ℝ) = 1 := le_antisymm b.2.2 (ha ▸ hab)
    simp [mix_weights, hb]
  · have h1 : 0 < 1 - (a : ℝ) := sub_pos.2 (lt_of_le_of_ne a.2.2 ha)
    refine ⟨⟨(b - a) / (1 - a), div_nonneg (sub_nonneg.2 hab) h1.le, ?_⟩,
      lottery_ext fun z => ?_⟩
    · rw [div_le_one h1]
      linarith [b.2.2]
    · simp only [mix_weights]
      field_simp
      ring

/-- **Large weights on the better lottery** (Strzalecki, p. 59, corrected): let `V` be quasi-concave
with `V(p) > V(q)`. If the mixture with weight `a` is at least as good as `p`, then so are all
mixtures with a larger weight on `p`, and all of them are better than `q`. -/
theorem claim_4_7_simple_large_weight {V : Lottery Z → ℝ} (hV : QuasiConcavePref V)
    {p q : Lottery Z} (hpq : V q < V p) {a : unitInterval} (ha : V p ≤ V (mix a p q))
    (b : unitInterval)
    (hab : (a : ℝ) ≤ b) : V p ≤ V (mix b p q) ∧ V q < V (mix b p q) := by
  obtain ⟨c, hc⟩ := exists_mix_mix hab p q
  have h1 : V p ≤ V (mix b p q) := by
    rw [hc]
    exact (le_min le_rfl ha).trans (hV c p _)
  exact ⟨h1, hpq.trans_le h1⟩

/-- **The printed statement on p. 59 of Strzalecki fails for expected utility**, which is
quasi-concave: every mixture with a weight below one is strictly worse than `p`, however large the
weight is. -/
theorem claim_4_7_simple_large_weight_printed_false :
    ∃ (V : Lottery Bool → ℝ) (p q : Lottery Bool), QuasiConcavePref V ∧ V q < V p ∧
      ∀ a : unitInterval, (a : ℝ) < 1 → V (mix a p q) < V p := by
  refine ⟨EU fun b => if b then 1 else 0, pointMass true, pointMass false,
    quasiConcavePref_EU _, ?_, fun a ha => ?_⟩
  · simp [EU_pointMass]
  · rw [EU_mix, EU_pointMass, EU_pointMass]
    simpa using ha

/-- **The optimal weight `α*`** (Strzalecki, p. 59) exists if `V` is continuous along the segment
from `q` to `p`; it is unique if `V` is strictly quasi-concave and `p ≠ q`. -/
theorem claim_4_7_simple_optimal_weight {V : Lottery Z → ℝ} {p q : Lottery Z}
    (hc : Continuous fun a : unitInterval => V (mix a p q)) :
    (∃ a : unitInterval, ∀ b, V (mix b p q) ≤ V (mix a p q)) ∧
      (StrictQuasiConcavePref V → p ≠ q →
        ∃! a : unitInterval, ∀ b, V (mix b p q) ≤ V (mix a p q)) := by
  have h1 : ∃ a : unitInterval, ∀ b, V (mix b p q) ≤ V (mix a p q) := by
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    exact ⟨a, fun b => ha (Set.mem_univ b)⟩
  refine ⟨h1, fun hV hpq => ?_⟩
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hne
  have h2 : mix b p q ≠ mix a p q := fun e => hne (mix_weight_injective hpq e)
  let c : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hc2 : (c : ℝ) = 1 / 2 := rfl
  have h3 := hV c _ _ (by rw [hc2]; norm_num) (by rw [hc2]; norm_num) h2
  have h4 : V (mix b p q) = V (mix a p q) := le_antisymm (ha b) (hb a)
  rw [h4, min_self] at h3
  let d : unitInterval := ⟨(b + a) / 2, by linarith [b.2.1, a.2.1], by linarith [b.2.2, a.2.2]⟩
  have h5 : mix c (mix b p q) (mix a p q) = mix d p q := by
    refine lottery_ext fun z => ?_
    simp only [mix_weights, hc2, d]
    ring
  rw [h5] at h3
  exact absurd (ha d) (not_le.2 h3)

/-- **Deliberate randomization happens** (Strzalecki, p. 59 and Figure 4.3): there is a strictly
quasi-concave `V` with `V(p) > V(q)`, continuous on the segment, for which the unique optimal weight
is `2/3`. -/
theorem claim_4_7_simple_instance :
    ∃ (V : Lottery Bool → ℝ) (p q : Lottery Bool), StrictQuasiConcavePref V ∧ V q < V p ∧
      Continuous (fun a : unitInterval => V (mix a p q)) ∧
      ∃ a : unitInterval, (a : ℝ) = 2 / 3 ∧ (∀ b, V (mix b p q) ≤ V (mix a p q)) ∧
        ∀ b, (∀ c, V (mix c p q) ≤ V (mix b p q)) → b = a := by
  classical
  let V : Lottery Bool → ℝ := fun r => -(r.weights true - 2 / 3) ^ 2
  have hw : ∀ a : unitInterval,
      (mix a (pointMass true) (pointMass false)).weights true = (a : ℝ) := by
    intro a
    simp [mix_weights, pointMass_weights]
  have hVa : ∀ a : unitInterval,
      V (mix a (pointMass true) (pointMass false)) = -((a : ℝ) - 2 / 3) ^ 2 := fun a => by
    simp only [V, hw]
  have hne : (pointMass true : Lottery Bool) ≠ pointMass false :=
    pointMass_injective.ne (by decide)
  have hV : StrictQuasiConcavePref V := by
    intro a p q h0 h1 hpq
    have h2 : p.weights true ≠ q.weights true := by
      intro h
      refine hpq (lottery_ext fun z => ?_)
      have h3 : ∀ r : Lottery Bool, r.weights false = 1 - r.weights true := fun r => by
        have := weights_sum_eq_one (Finset.subset_univ r.weights.support)
        rw [Fintype.sum_bool] at this
        linarith
      cases z
      · rw [h3, h3, h]
      · exact h
    have h3 : 0 < (a : ℝ) * (1 - a) * (p.weights true - q.weights true) ^ 2 :=
      mul_pos (mul_pos h0 (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.2 h2))
    have h4 := mul_le_mul_of_nonneg_left (min_le_left (V p) (V q)) h0.le
    have h5 := mul_le_mul_of_nonneg_left (min_le_right (V p) (V q)) (by linarith : 0 ≤ 1 - (a : ℝ))
    have h6 : V (mix a p q) = a * V p + (1 - a) * V q +
        (a : ℝ) * (1 - a) * (p.weights true - q.weights true) ^ 2 := by
      simp only [V, mix_weights]
      ring
    nlinarith
  have hc : Continuous fun a : unitInterval => V (mix a (pointMass true) (pointMass false)) := by
    simp only [hVa]
    fun_prop
  let a : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have ha2 : (a : ℝ) = 2 / 3 := rfl
  have ha : ∀ b, V (mix b (pointMass true) (pointMass false)) ≤
      V (mix a (pointMass true) (pointMass false)) := fun b => by
    rw [hVa, hVa, ha2]
    nlinarith [sq_nonneg ((b : ℝ) - 2 / 3)]
  refine ⟨V, pointMass true, pointMass false, hV, ?_, hc, a, ha2, ha, fun b hb => ?_⟩
  · simp only [V, pointMass_weights]
    norm_num
  · exact ((claim_4_7_simple_optimal_weight hc).2 hV hne).unique hb ha

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Borel lotteries on a compact interval

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (pp. 59-60) works with Borel probability
measures whose prizes lie in a compact interval. This module has what that section needs about them.

* `BorelLottery a b`: the Borel probability measures on `[a, b]`, with the topology of weak
  convergence.
* `borelMix t p q` is `t p + (1 - t) q`; `mixtureHull A` is the convex hull `co(A)` of a finite set
  `A` of lotteries, the set of all mixtures of its elements.
* `BorelFOSD p q` is first-order stochastic dominance `p ≥_FOSD q` as on p. 50, by increasing
  utilities; `borelFOSD_iff_cdf` is the characterization by distribution functions. It is a partial
  order, mixtures are strictly monotone in it, and strict dominance raises the mean.

Every monotone function on `[a, b]` is bounded and measurable, so all expected utilities exist.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-- The **Borel lotteries** with prizes in the compact interval `[a, b]` (Strzalecki, p. 60). -/
abbrev BorelLottery (a b : ℝ) := ProbabilityMeasure (Set.Icc a b)

/-! ### Expected utility of monotone utilities -/

theorem borel_integrable_of_monotone {u : Set.Icc a b → ℝ} (hu : Monotone u)
    (p : BorelLottery a b) : Integrable u (p : Measure (Set.Icc a b)) := by
  obtain ⟨z⟩ := p.nonempty
  have hab : a ≤ b := z.2.1.trans z.2.2
  refine Integrable.of_bound hu.measurable.aestronglyMeasurable
    (max |u ⟨a, le_rfl, hab⟩| |u ⟨b, hab, le_rfl⟩|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hu x.2.1) (hu x.2.2)

/-- The utility that is one above `x` and zero up to `x`. -/
noncomputable def upperStep (x : Set.Icc a b) : Set.Icc a b → ℝ :=
  Set.indicator (Set.Ioi x) fun _ => 1

theorem upperStep_monotone (x : Set.Icc a b) : Monotone (upperStep x) := by
  intro y z hyz
  by_cases hy : y ∈ Set.Ioi x
  · have hz : z ∈ Set.Ioi x := lt_of_lt_of_le hy hyz
    simp [upperStep, hy, hz]
  · rw [upperStep, Set.indicator_of_notMem hy]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) z

theorem integral_upperStep (x : Set.Icc a b) (p : BorelLottery a b) :
    ∫ z, upperStep x z ∂(p : Measure (Set.Icc a b)) =
      1 - (p : Measure (Set.Icc a b)).real (Set.Iic x) := by
  rw [upperStep, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
    ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-! ### First-order stochastic dominance -/

/-- **First-order stochastic dominance** `p ≥_FOSD q` for Borel lotteries (Strzalecki, p. 50): every
expected utility preference with an increasing (nondecreasing) Bernoulli utility likes `p` at least
as much as `q`. -/
def BorelFOSD (p q : BorelLottery a b) : Prop := ∀ u : Set.Icc a b → ℝ, Monotone u →
  ∫ z, u z ∂(q : Measure (Set.Icc a b)) ≤ ∫ z, u z ∂(p : Measure (Set.Icc a b))

/-- **Strict dominance** `p >_FOSD q` (Strzalecki, p. 60), the strict part of `≥_FOSD`:
`p ≥_FOSD q` and not `q ≥_FOSD p`. By `borelStrictFOSD_iff_ne` this is dominance and `p ≠ q`. -/
def BorelStrictFOSD (p q : BorelLottery a b) : Prop := CE.Foundations.StrictPart BorelFOSD p q

theorem borelFOSD_refl (p : BorelLottery a b) : BorelFOSD p p := fun _ _ => le_rfl

theorem BorelFOSD.trans {p q r : BorelLottery a b} (h : BorelFOSD p q) (h' : BorelFOSD q r) :
    BorelFOSD p r := fun u hu => (h' u hu).trans (h u hu)

theorem BorelFOSD.cdf_le {p q : BorelLottery a b} (h : BorelFOSD p q) (x : Set.Icc a b) :
    (p : Measure (Set.Icc a b)).real (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)).real (Set.Iic x) := by
  have h1 := h _ (upperStep_monotone x)
  rw [integral_upperStep, integral_upperStep] at h1
  linarith

theorem borel_ext_of_cdf {p q : BorelLottery a b}
    (h : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)).real (Set.Iic x) =
      (q : Measure (Set.Icc a b)).real (Set.Iic x)) : p = q := by
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_Iic _ _ fun x => ?_)
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x)

theorem BorelFOSD.antisymm {p q : BorelLottery a b} (h : BorelFOSD p q) (h' : BorelFOSD q p) :
    p = q := borel_ext_of_cdf fun x => le_antisymm (h.cdf_le x) (h'.cdf_le x)

/-- Two Borel lotteries that all increasing utilities evaluate equally are equal. -/
theorem borel_ext_of_integral {p q : BorelLottery a b} (h : ∀ u : Set.Icc a b → ℝ, Monotone u →
    ∫ z, u z ∂(p : Measure (Set.Icc a b)) = ∫ z, u z ∂(q : Measure (Set.Icc a b))) : p = q :=
  BorelFOSD.antisymm (fun u hu => (h u hu).ge) fun u hu => (h u hu).le

/-- `p >_FOSD q` iff `p ≥_FOSD q` and `p ≠ q`. -/
theorem borelStrictFOSD_iff_ne {p q : BorelLottery a b} :
    BorelStrictFOSD p q ↔ BorelFOSD p q ∧ p ≠ q := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rintro rfl
    exact h' h
  · rintro ⟨h, h'⟩
    exact ⟨h, fun h2 => h' (h.antisymm h2)⟩

/-- `p >_FOSD q` iff all increasing utilities weakly prefer `p` and one of them prefers it
strictly. -/
theorem borelStrictFOSD_iff_lt {p q : BorelLottery a b} : BorelStrictFOSD p q ↔ BorelFOSD p q ∧
    ∃ u : Set.Icc a b → ℝ, Monotone u ∧
      ∫ z, u z ∂(q : Measure (Set.Icc a b)) < ∫ z, u z ∂(p : Measure (Set.Icc a b)) := by
  refine and_congr_right fun _ => ?_
  simp only [BorelFOSD, not_forall, not_le, exists_prop]

theorem BorelStrictFOSD.trans_right {p q r : BorelLottery a b} (h : BorelStrictFOSD p q)
    (h' : BorelFOSD q r) : BorelStrictFOSD p r :=
  ⟨h.1.trans h', fun h2 => h.2 (h'.trans h2)⟩

/-- The utility `upperStep x` prefers the dominating lottery strictly for some `x`. -/
theorem BorelStrictFOSD.exists_cdf_lt {p q : BorelLottery a b} (h : BorelStrictFOSD p q) :
    ∃ x : Set.Icc a b, (p : Measure (Set.Icc a b)).real (Set.Iic x) <
      (q : Measure (Set.Icc a b)).real (Set.Iic x) := by
  by_contra hne
  refine (borelStrictFOSD_iff_ne.1 h).2 (borel_ext_of_cdf fun x => ?_)
  exact le_antisymm (h.1.cdf_le x) (not_lt.1 fun h1 => hne ⟨x, h1⟩)

/-! ### Mixtures and the convex hull of a menu -/

/-- The measure `∑_{q ∈ A} w(q) q`. -/
noncomputable def weightedSum (w : BorelLottery a b → ℝ) (A : Finset (BorelLottery a b)) :
    Measure (Set.Icc a b) := ∑ q ∈ A, ENNReal.ofReal (w q) • (q : Measure (Set.Icc a b))

theorem weightedSum_isProbabilityMeasure {w : BorelLottery a b → ℝ}
    {A : Finset (BorelLottery a b)} (h0 : ∀ q ∈ A, 0 ≤ w q) (h1 : ∑ q ∈ A, w q = 1) :
    IsProbabilityMeasure (weightedSum w A) := by
  constructor
  rw [weightedSum, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg h0, h1, ENNReal.ofReal_one]

theorem integral_weightedSum {w : BorelLottery a b → ℝ} {A : Finset (BorelLottery a b)}
    (h0 : ∀ q ∈ A, 0 ≤ w q) {u : Set.Icc a b → ℝ}
    (hu : ∀ q : BorelLottery a b, Integrable u (q : Measure (Set.Icc a b))) :
    ∫ z, u z ∂(weightedSum w A) = ∑ q ∈ A, w q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) := by
  rw [weightedSum, integral_finsetSum_measure fun q _ =>
    (hu q).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h0 q hq), smul_eq_mul]

/-- The **convex hull** `co(A)` of the lotteries in the finite set `A` (Strzalecki, p. 59): all
mixtures `∑_{q ∈ A} w(q) q` with weights `w ≥ 0` of sum one. -/
def mixtureHull (A : Finset (BorelLottery a b)) : Set (BorelLottery a b) :=
  {r | ∃ w : BorelLottery a b → ℝ, (∀ q ∈ A, 0 ≤ w q) ∧ ∑ q ∈ A, w q = 1 ∧
    (r : Measure (Set.Icc a b)) = weightedSum w A}

/-- The **mixture** `t p + (1 - t) q` of two Borel lotteries. -/
noncomputable def borelMix (t : unitInterval) (p q : BorelLottery a b) : BorelLottery a b :=
  ⟨ENNReal.ofReal t • (p : Measure (Set.Icc a b)) +
    ENNReal.ofReal (1 - t) • (q : Measure (Set.Icc a b)), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add t.2.1 (sub_nonneg.2 t.2.2), add_sub_cancel, ENNReal.ofReal_one]⟩

theorem integral_borelMix (t : unitInterval) (p q : BorelLottery a b) {u : Set.Icc a b → ℝ}
    (hu : ∀ r : BorelLottery a b, Integrable u (r : Measure (Set.Icc a b))) :
    ∫ z, u z ∂(borelMix t p q : Measure (Set.Icc a b)) =
      t * ∫ z, u z ∂(p : Measure (Set.Icc a b)) +
        (1 - t) * ∫ z, u z ∂(q : Measure (Set.Icc a b)) := by
  change ∫ z, u z ∂(ENNReal.ofReal t • (p : Measure (Set.Icc a b)) +
    ENNReal.ofReal (1 - t) • (q : Measure (Set.Icc a b))) = _
  rw [integral_add_measure ((hu p).smul_measure ENNReal.ofReal_ne_top)
    ((hu q).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal t.2.1, ENNReal.toReal_ofReal (sub_nonneg.2 t.2.2), smul_eq_mul,
    smul_eq_mul]

/-- `r ∈ co(A)` iff there are weights with which every increasing utility evaluates `r` as the
weighted average of the elements of `A`. -/
theorem mem_mixtureHull_iff {A : Finset (BorelLottery a b)} {r : BorelLottery a b} :
    r ∈ mixtureHull A ↔ ∃ w : BorelLottery a b → ℝ, (∀ q ∈ A, 0 ≤ w q) ∧ ∑ q ∈ A, w q = 1 ∧
      ∀ u : Set.Icc a b → ℝ, Monotone u → ∫ z, u z ∂(r : Measure (Set.Icc a b)) =
        ∑ q ∈ A, w q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) := by
  constructor
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨w, h0, h1, fun u hu => ?_⟩
    rw [h, integral_weightedSum h0 (borel_integrable_of_monotone hu)]
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨w, h0, h1, ?_⟩
    have h2 : r = ⟨weightedSum w A, weightedSum_isProbabilityMeasure h0 h1⟩ := by
      refine borel_ext_of_integral fun u hu => ?_
      rw [h u hu]
      exact (integral_weightedSum h0 (borel_integrable_of_monotone hu)).symm
    exact congrArg Subtype.val h2

theorem subset_mixtureHull {A : Finset (BorelLottery a b)} {q : BorelLottery a b} (hq : q ∈ A) :
    q ∈ mixtureHull A := by
  classical
  refine mem_mixtureHull_iff.2 ⟨fun r => if r = q then 1 else 0, fun r _ => ?_, ?_, fun u _ => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [hq]
  · simp [ite_mul, hq]

theorem borelMix_mem_mixtureHull {A : Finset (BorelLottery a b)} {p q : BorelLottery a b}
    (hp : p ∈ mixtureHull A) (hq : q ∈ mixtureHull A) (t : unitInterval) :
    borelMix t p q ∈ mixtureHull A := by
  obtain ⟨w, h0, h1, h⟩ := mem_mixtureHull_iff.1 hp
  obtain ⟨w', h0', h1', h'⟩ := mem_mixtureHull_iff.1 hq
  refine mem_mixtureHull_iff.2 ⟨fun r => t * w r + (1 - t) * w' r, fun r hr => ?_, ?_,
    fun u hu => ?_⟩
  · exact add_nonneg (mul_nonneg t.2.1 (h0 r hr)) (mul_nonneg (sub_nonneg.2 t.2.2) (h0' r hr))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1']
    ring
  · rw [integral_borelMix t p q (borel_integrable_of_monotone hu), h u hu, h' u hu,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring

theorem borelMix_one (p q : BorelLottery a b) : borelMix 1 p q = p := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix 1 p q (borel_integrable_of_monotone hu)]
  simp

theorem borelMix_zero (p q : BorelLottery a b) : borelMix 0 p q = q := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix 0 p q (borel_integrable_of_monotone hu)]
  simp

theorem borelMix_self (t : unitInterval) (p : BorelLottery a b) : borelMix t p p = p := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix t p p (borel_integrable_of_monotone hu)]
  ring

open Classical in
/-- The convex hull of two lotteries is the segment between them. -/
theorem mem_mixtureHull_pair {p q r : BorelLottery a b} :
    r ∈ mixtureHull {p, q} ↔ ∃ t : unitInterval, r = borelMix t p q := by
  constructor
  · intro hr
    obtain ⟨w, h0, h1, h⟩ := mem_mixtureHull_iff.1 hr
    by_cases hpq : p = q
    · subst hpq
      refine ⟨1, borel_ext_of_integral fun u hu => ?_⟩
      have h2 : w p = 1 := by simpa using h1
      rw [borelMix_one, h u hu]
      simp [h2]
    · rw [Finset.sum_pair hpq] at h1
      have hp := h0 p (by simp)
      have hq := h0 q (by simp)
      refine ⟨⟨w p, hp, by linarith⟩, borel_ext_of_integral fun u hu => ?_⟩
      rw [integral_borelMix _ p q (borel_integrable_of_monotone hu), h u hu,
        Finset.sum_pair hpq]
      change _ = w p * _ + (1 - w p) * _
      rw [show 1 - w p = w q by linarith]
  · rintro ⟨t, rfl⟩
    exact borelMix_mem_mixtureHull (subset_mixtureHull (by simp)) (subset_mixtureHull (by simp)) t

/-- Mixtures are strictly increasing in the first lottery if its weight is positive. -/
theorem borelMix_strict_left {t : unitInterval} (ht : 0 < (t : ℝ)) {p p' : BorelLottery a b}
    (h : BorelStrictFOSD p p') (q : BorelLottery a b) :
    BorelStrictFOSD (borelMix t p q) (borelMix t p' q) := by
  obtain ⟨h1, u, hu, h2⟩ := borelStrictFOSD_iff_lt.1 h
  refine borelStrictFOSD_iff_lt.2 ⟨fun v hv => ?_, u, hu, ?_⟩
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hv),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hv)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h1 v hv) ht.le) _
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
    exact add_lt_add_left (mul_lt_mul_of_pos_left h2 ht) _

/-- Mixtures are strictly increasing in the second lottery if its weight is positive. -/
theorem borelMix_strict_right {t : unitInterval} (ht : (t : ℝ) < 1) {q q' : BorelLottery a b}
    (h : BorelStrictFOSD q q') (p : BorelLottery a b) :
    BorelStrictFOSD (borelMix t p q) (borelMix t p q') := by
  obtain ⟨h1, u, hu, h2⟩ := borelStrictFOSD_iff_lt.1 h
  refine borelStrictFOSD_iff_lt.2 ⟨fun v hv => ?_, u, hu, ?_⟩
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hv),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hv)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h1 v hv) (sub_nonneg.2 ht.le)) _
  · rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
      integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
    exact add_lt_add_right (mul_lt_mul_of_pos_left h2 (sub_pos.2 ht)) _

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominance and convex hulls for Borel lotteries

Strzalecki, *Stochastic Choice Theory*: facts from pp. 50 and 59 for Borel lotteries on a compact
interval.

* `borelFOSD_iff_cdf`: `p ≥_FOSD q` iff the distribution function of `p` is everywhere at most that
  of `q` (p. 50). The proof is by the layer-cake formula and the superlevel sets of a monotone
  function, which are rays.
* `BorelStrictFOSD.mean_lt`: strict dominance raises the mean strictly.
* `mem_mixtureHull_iff_convexHull`: `mixtureHull A` is the convex hull of `A` in the vector space of
  signed measures (p. 59).
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-! ### Distribution functions -/

theorem borel_Iio_le_of_cdf {p q : BorelLottery a b}
    (h : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)) (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)) (Set.Iic x)) (z : Set.Icc a b) :
    (p : Measure (Set.Icc a b)) (Set.Iio z) ≤ (q : Measure (Set.Icc a b)) (Set.Iio z) := by
  rcases eq_or_lt_of_le z.2.1 with hz | hz
  · have h1 : Set.Iio z = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have h2 : (y : ℝ) < z := hy
      linarith [y.2.1]
    rw [h1, measure_empty, measure_empty]
  · have hx : ∀ n : ℕ, max a ((z : ℝ) - 1 / ((n : ℝ) + 1)) ∈ Set.Icc a b := fun n =>
      ⟨le_max_left _ _, max_le (z.2.1.trans z.2.2)
        ((sub_le_self _ Nat.one_div_pos_of_nat.le).trans z.2.2)⟩
    let x : ℕ → Set.Icc a b := fun n => ⟨_, hx n⟩
    have hmono : Monotone fun n => Set.Iic (x n) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.2 (Subtype.mk_le_mk.2 (max_le_max le_rfl ?_))
      exact sub_le_sub_left (Nat.one_div_le_one_div hmn) _
    have hU : Set.Iio z = ⋃ n, Set.Iic (x n) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        have h1 : (0 : ℝ) < z - y := sub_pos.2 hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
        exact ⟨n, Subtype.coe_le_coe.1 (le_max_of_le_right (by linarith))⟩
      · rintro ⟨n, hn⟩
        refine lt_of_le_of_lt hn (Subtype.coe_lt_coe.1 (max_lt hz ?_))
        exact sub_lt_self _ Nat.one_div_pos_of_nat
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_mono fun n => h (x n)

theorem borel_upperSet_le_of_cdf {p q : BorelLottery a b}
    (h : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)) (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)) (Set.Iic x)) {S : Set (Set.Icc a b)} (hS : IsUpperSet S) :
    (q : Measure (Set.Icc a b)) S ≤ (p : Measure (Set.Icc a b)) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · rw [measure_empty, measure_empty]
  have hbdd : BddBelow (Subtype.val '' S) := ⟨a, by rintro _ ⟨y, _, rfl⟩; exact y.2.1⟩
  have hne : (Subtype.val '' S).Nonempty := ⟨_, s, hs, rfl⟩
  let z : Set.Icc a b := ⟨sInf (Subtype.val '' S),
    le_csInf hne (by rintro _ ⟨y, _, rfl⟩; exact y.2.1), (csInf_le hbdd ⟨s, hs, rfl⟩).trans s.2.2⟩
  have hge : ∀ y ∈ S, z ≤ y := fun y hy => csInf_le hbdd ⟨y, hy, rfl⟩
  have hgt : ∀ y, z < y → y ∈ S := by
    intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := exists_lt_of_csInf_lt hne hy
    exact hS (le_of_lt hxy) hx
  by_cases hz : z ∈ S
  · have h1 : S = (Set.Iio z)ᶜ := by
      ext y
      rw [Set.compl_Iio, Set.mem_Ici]
      exact ⟨hge y, fun hy => hS hy hz⟩
    rw [h1, prob_compl_eq_one_sub measurableSet_Iio, prob_compl_eq_one_sub measurableSet_Iio]
    exact tsub_le_tsub_left (borel_Iio_le_of_cdf h z) 1
  · have h1 : S = (Set.Iic z)ᶜ := by
      ext y
      rw [Set.compl_Iic, Set.mem_Ioi]
      exact ⟨fun hy => lt_of_le_of_ne (hge y hy) fun he => hz (he ▸ hy), hgt y⟩
    rw [h1, prob_compl_eq_one_sub measurableSet_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    exact tsub_le_tsub_left (h z) 1

/-- **First-order stochastic dominance by distribution functions** (Strzalecki, p. 50), for Borel
lotteries on a compact interval: `p ≥_FOSD q` iff `F_p(x) ≤ F_q(x)` for all prizes `x`. -/
theorem borelFOSD_iff_cdf {p q : BorelLottery a b} : BorelFOSD p q ↔
    ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)).real (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)).real (Set.Iic x) := by
  refine ⟨BorelFOSD.cdf_le, fun h u hu => ?_⟩
  have h' : ∀ x : Set.Icc a b, (p : Measure (Set.Icc a b)) (Set.Iic x) ≤
      (q : Measure (Set.Icc a b)) (Set.Iic x) := fun x =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x)
  obtain ⟨z⟩ := p.nonempty
  let c : ℝ := u ⟨a, le_rfl, z.2.1.trans z.2.2⟩
  have hv : Monotone fun x => u x - c := fun x y hxy => sub_le_sub_right (hu hxy) c
  have h0 : ∀ x, 0 ≤ u x - c := fun x => sub_nonneg.2 (hu x.2.1)
  have key : ∀ r : BorelLottery a b, ∫ x, u x ∂(r : Measure (Set.Icc a b)) =
      (∫⁻ t in Set.Ioi (0 : ℝ), (r : Measure (Set.Icc a b)) {x | t < u x - c}).toReal + c := by
    intro r
    rw [← lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0)
      hv.measurable.aemeasurable, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall h0) hv.measurable.aestronglyMeasurable,
      integral_sub (borel_integrable_of_monotone hu r) (integrable_const c)]
    simp
  have hfin : ∫⁻ t in Set.Ioi (0 : ℝ), (p : Measure (Set.Icc a b)) {x | t < u x - c} ≠ ⊤ := by
    rw [← lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall h0)
      hv.measurable.aemeasurable]
    exact (borel_integrable_of_monotone hv p).lintegral_lt_top.ne
  rw [key p, key q]
  refine add_le_add_left (ENNReal.toReal_mono hfin (lintegral_mono fun t => ?_)) c
  exact borel_upperSet_le_of_cdf h' fun x y hxy hx => lt_of_lt_of_le hx (hv hxy)

/-! ### The mean -/

/-- **Strict dominance raises the mean strictly.** -/
theorem BorelStrictFOSD.mean_lt {p q : BorelLottery a b} (h : BorelStrictFOSD p q) :
    ∫ z : Set.Icc a b, (z : ℝ) ∂(q : Measure (Set.Icc a b)) <
      ∫ z : Set.Icc a b, (z : ℝ) ∂(p : Measure (Set.Icc a b)) := by
  obtain ⟨x, hx⟩ := h.exists_cdf_lt
  -- truncated ramps that increase to the step at `x`
  let f : ℕ → Set.Icc a b → ℝ := fun n z => min ((n : ℝ) * max ((z : ℝ) - x) 0) 1
  have hramp : Monotone fun z : Set.Icc a b => max ((z : ℝ) - x) 0 := fun y z hyz =>
    max_le_max (sub_le_sub_right (Subtype.coe_le_coe.2 hyz) _) le_rfl
  have hf : ∀ n, Monotone (f n) := fun n y z hyz =>
    min_le_min (mul_le_mul_of_nonneg_left (hramp hyz) n.cast_nonneg) le_rfl
  have hlim : ∀ r : BorelLottery a b,
      Filter.Tendsto (fun n => ∫ z, f n z ∂(r : Measure (Set.Icc a b))) Filter.atTop
        (nhds (∫ z, upperStep x z ∂(r : Measure (Set.Icc a b)))) := by
    intro r
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hf n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => Filter.Eventually.of_forall fun z => ?_) (Filter.Eventually.of_forall fun z => ?_)
    · have h0 : 0 ≤ f n z :=
        le_min (mul_nonneg n.cast_nonneg (le_max_right _ _)) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_right _ _
    · by_cases hz : z ∈ Set.Ioi x
      · have hpos : 0 < (z : ℝ) - x := sub_pos.2 hz
        rw [upperStep, Set.indicator_of_mem hz]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((z : ℝ) - x))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have h1 : 1 ≤ (n : ℝ) * ((z : ℝ) - x) := by
          rw [div_lt_iff₀ hpos] at hN
          exact hN.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hpos.le)
        exact (min_eq_right (by rwa [max_eq_left hpos.le])).symm
      · have hle : (z : ℝ) - x ≤ 0 := sub_nonpos.2 (not_lt.1 hz)
        rw [upperStep, Set.indicator_of_notMem hz]
        refine tendsto_const_nhds.congr fun n => ?_
        simp [f, max_eq_right hle]
  have hlt : ∫ z, upperStep x z ∂(q : Measure (Set.Icc a b)) <
      ∫ z, upperStep x z ∂(p : Measure (Set.Icc a b)) := by
    rw [integral_upperStep, integral_upperStep]
    linarith
  obtain ⟨n, hn, hn0⟩ := (((hlim q).eventually_lt (hlim p) hlt).and
    (Filter.eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  -- the identity minus the ramp of slope one is still increasing
  have hg : Monotone fun z : Set.Icc a b => (z : ℝ) - (1 / n) * f n z := by
    intro y z hyz
    have hyz' : (y : ℝ) ≤ z := hyz
    have h1 : f n z - f n y ≤ n * ((z : ℝ) - y) := by
      have h2 : max ((z : ℝ) - x) 0 ≤ max ((y : ℝ) - x) 0 + (z - y) :=
        max_le (by linarith [le_max_left ((y : ℝ) - x) 0])
          (by linarith [le_max_right ((y : ℝ) - x) 0])
      have h3 : (n : ℝ) * max ((z : ℝ) - x) 0 ≤ n * max ((y : ℝ) - x) 0 + n * (z - y) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h2 hn'.le
      have h4 : 0 ≤ (n : ℝ) * (z - y) := mul_nonneg hn'.le (by linarith)
      have h5 : f n z ≤ f n y + n * (z - y) := by
        change _ ≤ min _ _ + _
        rw [← min_add_add_right]
        exact le_min ((min_le_left _ _).trans h3) ((min_le_right _ _).trans (by linarith))
      linarith
    have h6 : (1 / n : ℝ) * (f n z - f n y) ≤ z - y := by
      calc (1 / n : ℝ) * (f n z - f n y) ≤ 1 / n * (n * ((z : ℝ) - y)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = z - y := by field_simp
    dsimp only
    linarith
  have h1 := h.1 _ hg
  have hid : Monotone fun z : Set.Icc a b => (z : ℝ) := fun _ _ hxy => hxy
  have hsplit : ∀ r : BorelLottery a b,
      ∫ z : Set.Icc a b, ((z : ℝ) - (1 / n) * f n z) ∂(r : Measure (Set.Icc a b)) =
        ∫ z : Set.Icc a b, (z : ℝ) ∂(r : Measure (Set.Icc a b)) -
          (1 / n) * ∫ z, f n z ∂(r : Measure (Set.Icc a b)) := by
    intro r
    rw [integral_sub (borel_integrable_of_monotone hid r)
      ((borel_integrable_of_monotone (hf n) r).const_mul _), integral_const_mul]
  rw [hsplit, hsplit] at h1
  have h2 := mul_lt_mul_of_pos_left hn (show (0 : ℝ) < 1 / n by positivity)
  linarith

/-! ### The convex hull in the space of signed measures -/

/-- The signed measure of a Borel lottery. -/
noncomputable def borelSigned (p : BorelLottery a b) : SignedMeasure (Set.Icc a b) :=
  (p : Measure (Set.Icc a b)).toSignedMeasure

theorem borelSigned_injective : Function.Injective (borelSigned (a := a) (b := b)) :=
  fun _ _ h => ProbabilityMeasure.toMeasure_injective
    ((Measure.toSignedMeasure_eq_toSignedMeasure_iff).1 h)

theorem weightedSum_real {w : BorelLottery a b → ℝ} {A : Finset (BorelLottery a b)}
    (h0 : ∀ q ∈ A, 0 ≤ w q) (s : Set (Set.Icc a b)) :
    (weightedSum w A).real s = ∑ q ∈ A, w q * (q : Measure (Set.Icc a b)).real s := by
  rw [Measure.real, weightedSum, Measure.finsetSum_apply, ENNReal.toReal_sum fun q _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 q hq)]
  rfl

/-- **`mixtureHull A` is the convex hull `co(A)`** (Strzalecki, p. 59) of the elements of `A` as
points of the vector space of signed measures on `[a, b]`. -/
theorem mem_mixtureHull_iff_convexHull {A : Finset (BorelLottery a b)} {r : BorelLottery a b} :
    r ∈ mixtureHull A ↔ borelSigned r ∈ convexHull ℝ (borelSigned '' (A : Set (BorelLottery a b)))
    := by
  classical
  have hne : Nonempty (BorelLottery a b) := ⟨r⟩
  have hsum : ∀ w : BorelLottery a b → ℝ, (∀ q ∈ A, 0 ≤ w q) →
      ((r : Measure (Set.Icc a b)) = weightedSum w A ↔
        ∑ q ∈ A, w q • borelSigned q = borelSigned r) := by
    intro w h0
    have happ : ∀ s, MeasurableSet s → (∑ q ∈ A, w q • borelSigned q) s =
        (weightedSum w A).real s := by
      intro s hs
      rw [weightedSum_real h0, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_apply, borelSigned, Measure.toSignedMeasure_apply_measurable hs,
        smul_eq_mul]
    constructor
    · intro h
      refine VectorMeasure.ext fun s hs => ?_
      rw [happ s hs, ← h, borelSigned, Measure.toSignedMeasure_apply_measurable hs]
    · intro h
      refine Measure.ext fun s hs => ?_
      have h1 := happ s hs
      rw [h, borelSigned, Measure.toSignedMeasure_apply_measurable hs] at h1
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).1 h1
      rw [weightedSum, Measure.finsetSum_apply]
      refine ENNReal.sum_ne_top.2 fun q _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [← Finset.coe_image, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨fun m => w (Function.invFun borelSigned m), ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
      simpa only [Function.leftInverse_invFun borelSigned_injective _] using h0 q hq
    · rw [Finset.sum_image borelSigned_injective.injOn]
      simpa only [Function.leftInverse_invFun borelSigned_injective _] using h1
    · rw [Finset.sum_image borelSigned_injective.injOn]
      simpa only [Function.leftInverse_invFun borelSigned_injective _] using (hsum w h0).1 h
  · rintro ⟨w, h0, h1, h⟩
    rw [Finset.sum_image borelSigned_injective.injOn] at h1 h
    have h0' : ∀ q ∈ A, 0 ≤ w (borelSigned q) := fun q hq => h0 _ (Finset.mem_image_of_mem _ hq)
    exact ⟨fun q => w (borelSigned q), h0', h1, (hsum _ h0').2 h⟩

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rational mixing

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (pp. 59-60): the average choice `ρ̄(A)`, Machina
representations, Axiom 4.25 (Rational Mixing), and the consequences of the axiom for revealed
preference that Proposition 4.26 needs.

The average choice from `A` is **revealed preferred** to every element of `co(A)`. Axiom 4.25 rules
out a chain of such revelations that is closed by *one* strict dominance. The step that makes one
enough is `MixingRevealed.absorb`: if the average choice `x` from a menu `A` is revealed preferred
to `y`, and `y` strictly dominates `z`, then `x` is also revealed preferred to `z`, by the menu
`{x, z}`. For if the average choice from `{x, z}` were `t x + (1 - t) z` with `t < 1`, then
`t x + (1 - t) y`, an element of `co(A)`, would strictly dominate it, which the axiom with `k = 2`
excludes. So dominance steps inside a longer cycle can be removed one after the other.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory Relation

variable {a b : ℝ}

/-! ### Average choice, Machina representations, the axiom -/

/-- The **average choice** `ρ̄(A) = ∑_{q ∈ A} ρ(q, A) q` (Strzalecki, p. 59): the lottery that the
stochastic choices from the menu `A` induce. -/
noncomputable def averageChoice (ρ : RandomUtility.SCF (BorelLottery a b))
    (A : RandomUtility.Menu (BorelLottery a b)) : BorelLottery a b :=
  ⟨weightedSum (ρ.P A.1) A.1, weightedSum_isProbabilityMeasure (fun q _ => ρ.nonneg A.1 q)
    (ρ.sum_eq_one A.1 A.2)⟩

/-- A relation `≿` on lotteries is **FOSD-monotone** (Strzalecki, p. 59): `p ≥_FOSD q` implies
`p ≿ q`, and `p >_FOSD q` implies `p ≻ q`. The strict half is needed:
see `proposition_4_26_weak_monotone_false`. -/
def FOSDMonotone (B : BorelLottery a b → BorelLottery a b → Prop) : Prop :=
  (∀ p q, BorelFOSD p q → B p q) ∧ ∀ p q, BorelStrictFOSD p q → CE.Foundations.StrictPart B p q

variable (ρ : RandomUtility.SCF (BorelLottery a b))
  (B : BorelLottery a b → BorelLottery a b → Prop)

/-- The preference `≿` is a **Machina representation** of `ρ` (Strzalecki, p. 59): it is complete,
transitive and FOSD-monotone, and `ρ̄(A) ≿ q` for all menus `A` and all `q ∈ co(A)`. -/
structure MachinaRep : Prop where
  isPreference : CE.Foundations.IsPreference B
  monotone : FOSDMonotone B
  best : ∀ A : RandomUtility.Menu (BorelLottery a b), ∀ q ∈ mixtureHull A.1,
    B (averageChoice ρ A) q

/-- `ρ` **has a Machina representation** (Strzalecki, p. 59). -/
def HasMachinaRep (ρ : RandomUtility.SCF (BorelLottery a b)) : Prop :=
  ∃ B : BorelLottery a b → BorelLottery a b → Prop, MachinaRep ρ B

/-- **Axiom 4.25** (Rational Mixing; Strzalecki, p. 60). For all `k ≥ 2` and menus `A₁, …, A_k` with
`ρ̄(A₂) ∈ co(A₁), …, ρ̄(A_k) ∈ co(A_{k-1})`, no `q ∈ co(A_k)` strictly dominates `ρ̄(A₁)`. -/
def RationalMixing (ρ : RandomUtility.SCF (BorelLottery a b)) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ A : ℕ → RandomUtility.Menu (BorelLottery a b),
    (∀ i, 1 ≤ i → i < k → averageChoice ρ (A (i + 1)) ∈ mixtureHull (A i).1) →
    ∀ q ∈ mixtureHull (A k).1, ¬ BorelStrictFOSD q (averageChoice ρ (A 1))

variable {ρ}

theorem averageChoice_mem (ρ : RandomUtility.SCF (BorelLottery a b))
    (A : RandomUtility.Menu (BorelLottery a b)) : averageChoice ρ A ∈ mixtureHull A.1 :=
  ⟨ρ.P A.1, fun q _ => ρ.nonneg A.1 q, ρ.sum_eq_one A.1 A.2, rfl⟩

/-- The expected utility of the average choice is the average of the expected utilities. -/
theorem integral_averageChoice (ρ : RandomUtility.SCF (BorelLottery a b))
    (A : RandomUtility.Menu (BorelLottery a b)) {u : Set.Icc a b → ℝ}
    (hu : ∀ q : BorelLottery a b, Integrable u (q : Measure (Set.Icc a b))) :
    ∫ z, u z ∂(averageChoice ρ A : Measure (Set.Icc a b)) =
      ∑ q ∈ A.1, ρ.P A.1 q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) :=
  integral_weightedSum (fun q _ => ρ.nonneg A.1 q) hu

/-- The axiom for `k = 1`, which the book does not list, follows from the case `k = 2`: no element
of `co(A)` strictly dominates `ρ̄(A)`. -/
theorem RationalMixing.one (h : RationalMixing ρ) (A : RandomUtility.Menu (BorelLottery a b))
    {q : BorelLottery a b} (hq : q ∈ mixtureHull A.1) :
    ¬ BorelStrictFOSD q (averageChoice ρ A) :=
  h 2 le_rfl (fun _ => A) (fun _ _ _ => averageChoice_mem ρ A) q hq

/-- The axiom for `k = 2`. -/
theorem RationalMixing.two (h : RationalMixing ρ) (A B : RandomUtility.Menu (BorelLottery a b))
    (hB : averageChoice ρ B ∈ mixtureHull A.1) {q : BorelLottery a b}
    (hq : q ∈ mixtureHull B.1) : ¬ BorelStrictFOSD q (averageChoice ρ A) := by
  refine h 2 le_rfl (fun i => if i = 1 then A else B) (fun i h1 h2 => ?_) q (by simpa using hq)
  obtain rfl : i = 1 := by omega
  simpa using hB

/-! ### Revealed preference -/

/-- `x` is **revealed preferred** to `y`: `x` is the average choice from a menu whose convex hull
contains `y`. -/
def MixingRevealed (ρ : RandomUtility.SCF (BorelLottery a b)) (x y : BorelLottery a b) : Prop :=
  ∃ A : RandomUtility.Menu (BorelLottery a b), averageChoice ρ A = x ∧ y ∈ mixtureHull A.1

/-- **A dominance step can be absorbed**: under Rational Mixing, if `x` is revealed preferred to `y`
and `y` strictly dominates `z`, then `x` is revealed preferred to `z`. -/
theorem MixingRevealed.absorb (h : RationalMixing ρ) {x y z : BorelLottery a b}
    (hxy : MixingRevealed ρ x y) (hyz : BorelStrictFOSD y z) : MixingRevealed ρ x z := by
  classical
  obtain ⟨A, rfl, hy⟩ := hxy
  let B : RandomUtility.Menu (BorelLottery a b) :=
    ⟨{averageChoice ρ A, z}, Finset.insert_nonempty _ _⟩
  have hx : averageChoice ρ A ∈ mixtureHull B.1 := subset_mixtureHull (by simp [B])
  have hz : z ∈ mixtureHull B.1 := subset_mixtureHull (by simp [B])
  obtain ⟨t, ht⟩ := mem_mixtureHull_pair.1 (averageChoice_mem ρ B)
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · have h2 : t = 1 := Subtype.ext h1
    rw [h2, borelMix_one] at ht
    exact ⟨B, ht, hz⟩
  · refine absurd ?_ (h.two B A hx (borelMix_mem_mixtureHull (averageChoice_mem ρ A) hy t))
    rw [ht]
    exact borelMix_strict_right h1 hyz _

/-- A chain of revealed preferences is a sequence of menus as in Axiom 4.25. -/
theorem MixingRevealed.exists_menus {x y : BorelLottery a b} (h : TransGen (MixingRevealed ρ) x y) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A : ℕ → RandomUtility.Menu (BorelLottery a b),
      averageChoice ρ (A 1) = x ∧ y ∈ mixtureHull (A k).1 ∧
      ∀ i, 1 ≤ i → i < k → averageChoice ρ (A (i + 1)) ∈ mixtureHull (A i).1 := by
  induction h with
  | single h =>
    obtain ⟨A, hx, hy⟩ := h
    exact ⟨1, le_rfl, fun _ => A, hx, hy, fun i h1 h2 => absurd h2 (by omega)⟩
  | tail _ h ih =>
    obtain ⟨k, hk, A, hx, hy, hA⟩ := ih
    obtain ⟨B, rfl, hz⟩ := h
    refine ⟨k + 1, by omega, fun i => if i = k + 1 then B else A i, ?_, ?_, fun i h1 h2 => ?_⟩
    · simpa [show k ≠ 0 by omega] using hx
    · simpa using hz
    · rcases eq_or_ne i k with rfl | hne
      · simpa using hy
      · simpa [hne, show i ≠ k + 1 by omega] using hA i h1 (by omega)

/-- Under Rational Mixing no chain of revealed preferences ends in a lottery that strictly dominates
its first member. -/
theorem RationalMixing.no_chain (h : RationalMixing ρ) {x y : BorelLottery a b}
    (hxy : TransGen (MixingRevealed ρ) x y) : ¬ BorelStrictFOSD y x := by
  obtain ⟨k, hk, A, rfl, hy, hA⟩ := MixingRevealed.exists_menus hxy
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · obtain rfl : k = 1 := by omega
    exact h.one (A 1) hy
  · exact h k h2 A hA y hy

/-- `x` is **directly at least as good as** `y`: by revealed preference or by dominance. -/
def MixingAtLeast (ρ : RandomUtility.SCF (BorelLottery a b)) (x y : BorelLottery a b) : Prop :=
  MixingRevealed ρ x y ∨ BorelFOSD x y

/-- **Normal form of chains.** Under Rational Mixing every chain of revealed preferences and
dominances is a dominance, or a dominance followed by a chain of revealed preferences alone. -/
theorem RationalMixing.normal_form (h : RationalMixing ρ) {x y : BorelLottery a b}
    (hxy : ReflTransGen (MixingAtLeast ρ) x y) :
    BorelFOSD x y ∨ ∃ x', BorelFOSD x x' ∧ TransGen (MixingRevealed ρ) x' y := by
  induction hxy with
  | refl => exact Or.inl (borelFOSD_refl x)
  | tail _ hyz ih =>
    rename_i y z _
    rcases ih with ih | ⟨x', hx, hc⟩
    · rcases hyz with hyz | hyz
      · exact Or.inr ⟨y, ih, TransGen.single hyz⟩
      · exact Or.inl (ih.trans hyz)
    · refine Or.inr ⟨x', hx, ?_⟩
      rcases hyz with hyz | hyz
      · exact hc.tail hyz
      · by_cases hne : y = z
        · exact hne ▸ hc
        · have hs : BorelStrictFOSD y z := borelStrictFOSD_iff_ne.2 ⟨hyz, hne⟩
          rcases TransGen.tail'_iff.1 hc with ⟨w, hw, hwy⟩
          exact TransGen.tail' hw (hwy.absorb h hs)

/-- **Cycles of every length are excluded**: under Rational Mixing the pair of `MixingAtLeast ρ` and
strict dominance is acyclic, however many dominance steps a cycle has. -/
theorem RationalMixing.acyclicPair (h : RationalMixing ρ) :
    CE.Foundations.AcyclicPair (MixingAtLeast ρ) BorelStrictFOSD := by
  intro x y hxy hyx
  rcases h.normal_form hxy with h1 | ⟨x', h1, h2⟩
  · exact hyx.2 h1
  · exact h.no_chain h2 (hyx.trans_right h1)

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rational mixing and Machina representations

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (p. 60): Proposition 4.26 (Cerreia-Vioglio,
Dillenberger, Ortoleva and Riella, 2019). A stochastic choice function on the finite menus of Borel
lotteries on a compact interval satisfies Rational Mixing iff it has a Machina representation.

Sufficiency: `RationalMixing.acyclicPair` says that revealed preference together with first-order
stochastic dominance has no cycle with a strict dominance, and the extension theorem for order pairs
(Chambers and Echenique, Theorem 1.5) gives a complete and transitive extension. The book asks for a
preference relation, not for a utility function, so no continuity is involved.

`proposition_4_26_weak_monotone_false`: "FOSD-monotone" has to include that strict dominance gives
strict preference. If only `p ≥_FOSD q ⟹ p ≿ q` were asked, then total indifference would represent
every stochastic choice function.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-- **Necessity in Proposition 4.26**: a stochastic choice function with a Machina representation
satisfies Rational Mixing. -/
theorem MachinaRep.rationalMixing {ρ : RandomUtility.SCF (BorelLottery a b)}
    {B : BorelLottery a b → BorelLottery a b → Prop} (h : MachinaRep ρ B) : RationalMixing ρ := by
  intro k hk A hA q hq hs
  have hchain : ∀ i, 1 ≤ i → i ≤ k → B (averageChoice ρ (A 1)) (averageChoice ρ (A i)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => h.monotone.1 _ _ (borelFOSD_refl _)
    | succ i hi ih =>
      exact fun hik => h.isPreference.trans _ _ _ (ih (by omega))
        (h.best _ _ (hA i hi (by omega)))
  exact (h.monotone.2 _ _ hs).2
    (h.isPreference.trans _ _ _ (hchain k (by omega) le_rfl) (h.best _ _ hq))

/-- **Sufficiency in Proposition 4.26**: Rational Mixing gives a Machina representation. -/
theorem RationalMixing.hasMachinaRep {ρ : RandomUtility.SCF (BorelLottery a b)}
    (h : RationalMixing ρ) : HasMachinaRep ρ := by
  have hP : CE.Foundations.IsOrderPair (MixingAtLeast ρ) BorelStrictFOSD :=
    fun _ _ hs => Or.inr hs.1
  obtain ⟨B, hB, h1, h2⟩ := (CE.Foundations.theorem_1_5 hP).2 h.acyclicPair
  exact ⟨B, hB, ⟨fun p q hpq => h1 p q (Or.inr hpq), h2⟩,
    fun A q hq => h1 _ _ (Or.inl ⟨A, rfl, hq⟩)⟩

/-- **Proposition 4.26** (Cerreia-Vioglio, Dillenberger, Ortoleva and Riella 2019; Strzalecki,
p. 60). A stochastic choice function on the finite menus of Borel probability measures on a compact
interval satisfies Rational Mixing iff it has a Machina representation. -/
theorem proposition_4_26 (ρ : RandomUtility.SCF (BorelLottery a b)) :
    RationalMixing ρ ↔ HasMachinaRep ρ :=
  ⟨RationalMixing.hasMachinaRep, fun ⟨_, h⟩ => h.rationalMixing⟩

/-! ### Stochastic choice functions with given average choices -/

/-- Every selection of a lottery from the convex hull of each menu is the average choice of some
stochastic choice function. -/
theorem exists_scf_averageChoice
    (r : RandomUtility.Menu (BorelLottery a b) → BorelLottery a b)
    (hr : ∀ A, r A ∈ mixtureHull A.1) :
    ∃ ρ : RandomUtility.SCF (BorelLottery a b), ∀ A, averageChoice ρ A = r A := by
  classical
  choose w h0 h1 h using hr
  let ρ : RandomUtility.SCF (BorelLottery a b) :=
    RandomUtility.SCF.mk' (fun A q => if hA : A.Nonempty then w ⟨A, hA⟩ q else 0)
      (fun A q hq => by
        have hA : A.Nonempty := ⟨q, hq⟩
        simpa only [hA, ↓reduceDIte] using h0 ⟨A, hA⟩ q hq)
      (fun A hA => by simpa only [hA, ↓reduceDIte] using h1 ⟨A, hA⟩)
  refine ⟨ρ, fun A => ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [h A]
  change weightedSum (ρ.P A.1) A.1 = _
  refine Finset.sum_congr rfl fun q hq => ?_
  have h2 : ρ.P A.1 q = w A q := by
    refine (RandomUtility.SCF.mk'_apply hq).trans ?_
    simp only [A.2, ↓reduceDIte]
  rw [h2]

/-! ### Weak monotonicity is not enough -/

/-- The lottery that gives the prize `z` for sure. -/
noncomputable def borelPoint (z : Set.Icc a b) : BorelLottery a b :=
  ⟨Measure.dirac z, inferInstance⟩

theorem integral_borelPoint (z : Set.Icc a b) (u : Set.Icc a b → ℝ) :
    ∫ x, u x ∂(borelPoint z : Measure (Set.Icc a b)) = u z := by
  change ∫ x, u x ∂(Measure.dirac z) = u z
  exact integral_dirac u z

theorem borelPoint_strict {y z : Set.Icc a b} (h : y < z) :
    BorelStrictFOSD (borelPoint z) (borelPoint y) := by
  refine borelStrictFOSD_iff_lt.2 ⟨fun u hu => ?_, fun x => x, fun _ _ hxy => hxy, ?_⟩
  · rw [integral_borelPoint, integral_borelPoint]
    exact hu h.le
  · rw [integral_borelPoint, integral_borelPoint]
    exact h

/-- **Proposition 4.26 with weak monotonicity only is false** (Strzalecki, pp. 59-60). If a Machina
representation is only asked to satisfy `p ≥_FOSD q ⟹ p ≿ q`, then on every interval `a < b` there
is a stochastic choice function that has one and violates Rational Mixing. -/
theorem proposition_4_26_weak_monotone_false (hab : a < b) :
    ∃ ρ : RandomUtility.SCF (BorelLottery a b),
      (∃ B : BorelLottery a b → BorelLottery a b → Prop, CE.Foundations.IsPreference B ∧
        (∀ p q, BorelFOSD p q → B p q) ∧
        ∀ A : RandomUtility.Menu (BorelLottery a b), ∀ q ∈ mixtureHull A.1,
          B (averageChoice ρ A) q) ∧ ¬ RationalMixing ρ := by
  classical
  let x : BorelLottery a b := borelPoint ⟨a, le_rfl, hab.le⟩
  let y : BorelLottery a b := borelPoint ⟨b, hab.le, le_rfl⟩
  have hne : ∀ A : RandomUtility.Menu (BorelLottery a b), ∃ q, q ∈ A.1 := fun A => A.2
  choose c hc using hne
  obtain ⟨ρ, hρ⟩ := exists_scf_averageChoice
    (fun A : RandomUtility.Menu (BorelLottery a b) => if x ∈ A.1 then x else c A)
    (fun A => by
      split_ifs with h
      · exact subset_mixtureHull h
      · exact subset_mixtureHull (hc A))
  refine ⟨ρ, ⟨fun _ _ => True, ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ => trivial⟩,
    fun _ _ _ => trivial, fun _ _ _ => trivial⟩, fun h => ?_⟩
  let A : RandomUtility.Menu (BorelLottery a b) := ⟨{x, y}, Finset.insert_nonempty _ _⟩
  refine h.one A (q := y) (subset_mixtureHull (by simp [A])) ?_
  rw [hρ A]
  simp only [A, Finset.mem_insert, true_or, ↓reduceIte]
  exact borelPoint_strict (Subtype.mk_lt_mk.2 hab)

end Strzalecki.StochasticRisk

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Deliberate randomization

Strzalecki, *Stochastic Choice Theory*, Section 4.7 (pp. 59-60): the text around Proposition 4.26.

* The two-lottery story of p. 59: `ρ(p, {p, q})` is the weight that maximizes `V` on the segment
  between `p` and `q` (`claim_4_7_binary`), and what quasi-concavity says about large weights on the
  better lottery (`claim_4_7_large_weight`, `claim_4_7_large_weight_printed_false`).
* `claim_4_7_exists`: every weakly continuous and strictly monotone `V` has a Machina stochastic
  choice function.
* `claim_4_7_not_regular`: the violation of Regularity of p. 60, for every continuous `V` with a
  strict interior optimum on some segment, and `claim_4_7_not_regular_instance`, a concrete `V`.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory

variable {a b : ℝ}

/-- The preference represented by `V`. -/
def utilityPreference (V : BorelLottery a b → ℝ) (p q : BorelLottery a b) : Prop := V q ≤ V p

/-- `V` is **strictly FOSD-monotone**: strict dominance gives strictly larger values. -/
def StrictFOSDMonotone (V : BorelLottery a b → ℝ) : Prop :=
  ∀ p q, BorelStrictFOSD p q → V q < V p

theorem utilityPreference_isPreference (V : BorelLottery a b → ℝ) :
    CE.Foundations.IsPreference (utilityPreference V) :=
  ⟨fun p q => le_total (V q) (V p), fun _ _ _ h h' => le_trans h' h⟩

theorem StrictFOSDMonotone.fosdMonotone {V : BorelLottery a b → ℝ} (hV : StrictFOSDMonotone V) :
    FOSDMonotone (utilityPreference V) := by
  refine ⟨fun p q h => ?_, fun p q h => ⟨(hV p q h).le, not_le.2 (hV p q h)⟩⟩
  by_cases hpq : p = q
  · exact le_of_eq (congrArg V hpq.symm)
  · exact (hV p q (borelStrictFOSD_iff_ne.2 ⟨h, hpq⟩)).le

/-- `V` gives a Machina representation of `ρ` iff the average choice from every menu maximizes `V`
over the convex hull of the menu. -/
theorem machinaRep_utility_iff {V : BorelLottery a b → ℝ} (hV : StrictFOSDMonotone V)
    {ρ : RandomUtility.SCF (BorelLottery a b)} : MachinaRep ρ (utilityPreference V) ↔
      ∀ A : RandomUtility.Menu (BorelLottery a b), ∀ q ∈ mixtureHull A.1,
        V q ≤ V (averageChoice ρ A) :=
  ⟨fun h => h.best, fun h => ⟨utilityPreference_isPreference V, hV.fosdMonotone, h⟩⟩

/-! ### Two lotteries -/

open Classical in
/-- The average choice from `{p, q}`, `p ≠ q`, is `t p + (1 - t) q` with `t = ρ(p, {p, q})`. -/
theorem averageChoice_pair (ρ : RandomUtility.SCF (BorelLottery a b)) {p q : BorelLottery a b}
    (hpq : p ≠ q) : averageChoice ρ ⟨{p, q}, Finset.insert_nonempty _ _⟩ =
      borelMix ⟨ρ.P {p, q} p, ρ.nonneg _ _, ρ.le_one _ _⟩ p q := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_averageChoice ρ _ (borel_integrable_of_monotone hu),
    integral_borelMix _ _ _ (borel_integrable_of_monotone hu), Finset.sum_pair hpq]
  change _ = ρ.P {p, q} p * _ + (1 - ρ.P {p, q} p) * _
  rw [show 1 - ρ.P {p, q} p = ρ.P {p, q} q by linarith [ρ.pair_add hpq]]

open Classical in
/-- **The mental coin** (Strzalecki, p. 59): if `V` represents the preference in a Machina
representation of `ρ`, then `α* = ρ(p, {p, q})` maximizes `V(α p + (1 - α) q)` over `[0, 1]`. -/
theorem claim_4_7_binary {V : BorelLottery a b → ℝ} {ρ : RandomUtility.SCF (BorelLottery a b)}
    (h : MachinaRep ρ (utilityPreference V)) {p q : BorelLottery a b} (hpq : p ≠ q)
    (t : unitInterval) : V (borelMix t p q) ≤
      V (borelMix ⟨ρ.P {p, q} p, ρ.nonneg _ _, ρ.le_one _ _⟩ p q) := by
  rw [← averageChoice_pair ρ hpq]
  exact h.best _ _ (mem_mixtureHull_pair.2 ⟨t, rfl⟩)

/-- `V` is **quasi-concave**: a mixture is at least as good as the worse of the two lotteries. -/
def BorelQuasiconcave (V : BorelLottery a b → ℝ) : Prop :=
  ∀ (p q : BorelLottery a b) (t : unitInterval), min (V p) (V q) ≤ V (borelMix t p q)

theorem borelMix_borelMix_left (s t : unitInterval) (p q : BorelLottery a b) :
    borelMix s p (borelMix t p q) =
      borelMix ⟨s + (1 - s) * t, add_nonneg s.2.1 (mul_nonneg (sub_nonneg.2 s.2.2) t.2.1), by
        nlinarith [s.2.2, t.2.2, mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 t.2.2)]⟩ p q := by
  refine borel_ext_of_integral fun u hu => ?_
  rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
    integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
    integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
  change _ = ((s : ℝ) + (1 - s) * t) * _ + (1 - ((s : ℝ) + (1 - s) * t)) * _
  ring

/-- **Large weights on the better lottery** (Strzalecki, p. 59). Let `V` be quasi-concave and
`V(p) > V(q)`. If the mixture with weight `s` on `p` is weakly better than both lotteries, then so
is every mixture with a larger weight. -/
theorem claim_4_7_large_weight {V : BorelLottery a b → ℝ} (hV : BorelQuasiconcave V)
    {p q : BorelLottery a b} (hpq : V q < V p) {s t : unitInterval} (hst : (s : ℝ) ≤ t)
    (hs : V p ≤ V (borelMix s p q)) :
    V p ≤ V (borelMix t p q) ∧ V q ≤ V (borelMix t p q) := by
  suffices h : V p ≤ V (borelMix t p q) from ⟨h, hpq.le.trans h⟩
  rcases eq_or_lt_of_le s.2.2 with h1 | h1
  · have h2 : t = s := Subtype.ext (le_antisymm (h1 ▸ t.2.2) hst)
    rwa [h2]
  · have hpos : 0 < 1 - (s : ℝ) := sub_pos.2 h1
    let r : unitInterval := ⟨(t - s) / (1 - s), div_nonneg (sub_nonneg.2 hst) hpos.le,
      (div_le_one hpos).2 (by linarith [t.2.2])⟩
    have h2 : borelMix r p (borelMix s p q) = borelMix t p q := by
      rw [borelMix_borelMix_left]
      congr 1
      refine Subtype.ext ?_
      change ((t : ℝ) - s) / (1 - s) + (1 - (t - s) / (1 - s)) * s = t
      field_simp
      ring
    rw [← h2]
    exact (le_min le_rfl hs).trans (hV p (borelMix s p q) r)

/-- The mean of a Borel lottery. -/
noncomputable def borelMean (p : BorelLottery a b) : ℝ :=
  ∫ z : Set.Icc a b, (z : ℝ) ∂(p : Measure (Set.Icc a b))

theorem borelMean_mix (t : unitInterval) (p q : BorelLottery a b) :
    borelMean (borelMix t p q) = t * borelMean p + (1 - t) * borelMean q :=
  integral_borelMix t p q (borel_integrable_of_monotone fun _ _ h => h)

/-- **"As long as `α` is large enough" fails without an interior optimum** (Strzalecki, p. 59).
Quasi-concavity and `V(p) > V(q)` alone do not make the mixture with a large weight `α < 1` on `p`
as good as `p`: for the mean, which is strictly monotone and quasi-concave, only `α = 1` does. -/
theorem claim_4_7_large_weight_printed_false (hab : a < b) :
    ∃ (V : BorelLottery a b → ℝ) (p q : BorelLottery a b), BorelQuasiconcave V ∧
      StrictFOSDMonotone V ∧ V q < V p ∧
      ∀ t : unitInterval, (t : ℝ) < 1 → V (borelMix t p q) < V p := by
  have hpq := borelPoint_strict (a := a) (b := b) (y := ⟨a, le_rfl, hab.le⟩)
    (z := ⟨b, hab.le, le_rfl⟩) (Subtype.mk_lt_mk.2 hab)
  refine ⟨borelMean, borelPoint ⟨b, hab.le, le_rfl⟩, borelPoint ⟨a, le_rfl, hab.le⟩,
    fun p q t => ?_, fun p q h => h.mean_lt, hpq.mean_lt, fun t ht => ?_⟩
  · rw [borelMean_mix]
    nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 (min_le_left (borelMean p) (borelMean q))),
      mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (min_le_right (borelMean p) (borelMean q)))]
  · have h : borelMean (borelPoint ⟨a, le_rfl, hab.le⟩ : BorelLottery a b) <
        borelMean (borelPoint ⟨b, hab.le, le_rfl⟩) := hpq.mean_lt
    rw [borelMean_mix]
    nlinarith [mul_pos (sub_pos.2 ht) (sub_pos.2 h)]

/-! ### Existence for continuous utilities -/

theorem borel_integrable_of_continuous {u : Set.Icc a b → ℝ} (hu : Continuous u)
    (p : BorelLottery a b) : Integrable u (p : Measure (Set.Icc a b)) :=
  (BoundedContinuousFunction.mkOfCompact ⟨u, hu⟩).integrable _

/-- Mixing is jointly continuous for weak convergence. -/
theorem continuous_borelMix : Continuous fun x : unitInterval × BorelLottery a b × BorelLottery a b
    => borelMix x.1 x.2.1 x.2.2 := by
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2 fun f => ?_
  have h : ∀ x : unitInterval × BorelLottery a b × BorelLottery a b,
      ∫ z, f z ∂(borelMix x.1 x.2.1 x.2.2 : Measure (Set.Icc a b)) =
        x.1 * ∫ z, f z ∂(x.2.1 : Measure (Set.Icc a b)) +
          (1 - x.1) * ∫ z, f z ∂(x.2.2 : Measure (Set.Icc a b)) := fun x =>
    integral_borelMix _ _ _ (borel_integrable_of_continuous f.continuous)
  simp only [h]
  have hf := ProbabilityMeasure.continuous_integral_continuousMap f
  have h1 : Continuous fun x : unitInterval × BorelLottery a b × BorelLottery a b => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact (h1.mul (hf.comp (continuous_fst.comp continuous_snd))).add
    ((continuous_const.sub h1).mul (hf.comp (continuous_snd.comp continuous_snd)))

/-- The convex hull of a finite set of lotteries is compact for weak convergence. -/
theorem isCompact_mixtureHull (A : Finset (BorelLottery a b)) : IsCompact (mixtureHull A) := by
  classical
  let K : Set (A → ℝ) := {w | (∀ q, 0 ≤ w q) ∧ ∑ q, w q = 1}
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)) ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · change IsClosed {w : A → ℝ | ∀ q, 0 ≤ w q}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)
      · exact isClosed_eq (continuous_finsetSum _ fun q _ => continuous_apply q) continuous_const
    · intro w hw
      refine ⟨hw.1, fun q => ?_⟩
      have h := Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ q)
      rwa [hw.2] at h
  have h0 : ∀ w : K, ∀ q ∈ A,
      0 ≤ (fun q => if h : q ∈ A then w.1 ⟨q, h⟩ else 0) q := by
    intro w q hq
    simpa only [hq, ↓reduceDIte] using w.2.1 ⟨q, hq⟩
  have hsum : ∀ (w : K) (g : BorelLottery a b → ℝ),
      ∑ q ∈ A, (if h : q ∈ A then w.1 ⟨q, h⟩ else 0) * g q = ∑ q : A, w.1 q * g q := by
    intro w g
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun q _ => by simp only [q.2, ↓reduceDIte]
  have h1 : ∀ w : K,
      ∑ q ∈ A, (fun q => if h : q ∈ A then w.1 ⟨q, h⟩ else 0) q = 1 := by
    intro w
    have h := hsum w fun _ => 1
    simp only [mul_one] at h
    exact h.trans w.2.2
  let Φ : K → BorelLottery a b := fun w =>
    ⟨weightedSum _ A, weightedSum_isProbabilityMeasure (h0 w) (h1 w)⟩
  have hΦ : Continuous Φ := by
    refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2 fun f => ?_
    have h : ∀ w, ∫ z, f z ∂(Φ w : Measure (Set.Icc a b)) =
        ∑ q : A, w.1 q * ∫ z, f z ∂(q.1 : Measure (Set.Icc a b)) := fun w =>
      (integral_weightedSum (h0 w) (borel_integrable_of_continuous f.continuous)).trans
        (hsum w fun q => ∫ z, f z ∂(q : Measure (Set.Icc a b)))
    simp only [h]
    exact continuous_finsetSum _ fun q _ =>
      ((continuous_apply q).comp continuous_subtype_val).mul continuous_const
  have hrange : mixtureHull A = Set.range Φ := by
    ext r
    constructor
    · rintro ⟨w, hw0, hw1, hw⟩
      refine ⟨⟨fun q => w q, fun q => hw0 q q.2, ?_⟩, ProbabilityMeasure.toMeasure_injective ?_⟩
      · exact (Finset.sum_coe_sort A w).trans hw1
      · rw [hw]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceDIte]
    · rintro ⟨w, rfl⟩
      exact ⟨_, h0 w, h1 w, rfl⟩
  rw [hrange]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact isCompact_range hΦ

/-- **Machina's model exists for every continuous utility** (Strzalecki, p. 59): if `V` is
continuous for weak convergence and strictly FOSD-monotone, then some stochastic choice function has
a Machina representation by `V`; in particular Rational Mixing is satisfiable. -/
theorem claim_4_7_exists {V : BorelLottery a b → ℝ} (hc : Continuous V)
    (hV : StrictFOSDMonotone V) :
    ∃ ρ : RandomUtility.SCF (BorelLottery a b), MachinaRep ρ (utilityPreference V) := by
  have h : ∀ A : RandomUtility.Menu (BorelLottery a b), ∃ r ∈ mixtureHull A.1,
      ∀ q ∈ mixtureHull A.1, V q ≤ V r := fun A =>
    (isCompact_mixtureHull A.1).exists_isMaxOn
      ⟨_, subset_mixtureHull A.2.choose_spec⟩ hc.continuousOn
  choose r hr hmax using h
  obtain ⟨ρ, hρ⟩ := exists_scf_averageChoice r hr
  refine ⟨ρ, (machinaRep_utility_iff hV).2 fun A q hq => ?_⟩
  rw [hρ A]
  exact hmax A q hq

/-! ### Regularity fails -/

theorem borelFOSD_point_left (hab : a ≤ b) (p : BorelLottery a b) :
    BorelFOSD p (borelPoint ⟨a, le_rfl, hab⟩) := by
  intro u hu
  rw [integral_borelPoint]
  have h := integral_mono (μ := (p : Measure (Set.Icc a b))) (integrable_const (u ⟨a, le_rfl, hab⟩))
    (borel_integrable_of_monotone hu p) fun z => hu z.2.1
  simpa using h

/-- **Machina's model violates Regularity** (Strzalecki, p. 60). Let `V` be continuous for weak
convergence and strictly FOSD-monotone, and suppose that on the segment between two different
lotteries `p` and `q` the unique optimum is `r* = α p + (1 - α) q` with `0 < α < 1`. Then no
stochastic choice function with a Machina representation by `V` is regular: for a lottery `r'` that
is close to `r*` and strictly dominated by it, `ρ(p, {p, q, r'}) = α > ρ(p, {p, r'})`. -/
theorem claim_4_7_not_regular {V : BorelLottery a b → ℝ} (hc : Continuous V)
    (hV : StrictFOSDMonotone V) {ρ : RandomUtility.SCF (BorelLottery a b)}
    (h : MachinaRep ρ (utilityPreference V)) {p q : BorelLottery a b} (hpq : p ≠ q)
    {α : unitInterval} (h0 : 0 < (α : ℝ)) (h1 : (α : ℝ) < 1)
    (hopt : ∀ t : unitInterval, t ≠ α → V (borelMix t p q) < V (borelMix α p q)) :
    ¬ RandomUtility.Regularity ρ := by
  classical
  intro hreg
  obtain ⟨z⟩ := p.nonempty
  have hab : a ≤ b := z.2.1.trans z.2.2
  let d : BorelLottery a b := borelPoint ⟨a, le_rfl, hab⟩
  let r := borelMix α p q
  -- the optimum strictly dominates the worst prize
  have hrd : BorelStrictFOSD r d := by
    by_cases hp : p = d
    · have hq : BorelStrictFOSD q d :=
        borelStrictFOSD_iff_ne.2 ⟨borelFOSD_point_left hab q, fun hq => hpq (hp.trans hq.symm)⟩
      have h2 := borelMix_strict_right h1 hq p
      have h3 : borelMix α p d = d := by
        rw [hp]
        exact borelMix_self _ _
      rw [h3] at h2
      exact h2
    · have hp' : BorelStrictFOSD p d := borelStrictFOSD_iff_ne.2 ⟨borelFOSD_point_left hab p, hp⟩
      exact (borelMix_strict_left h0 hp' q).trans_right fun u hu => by
        rw [integral_borelMix _ _ _ (borel_integrable_of_monotone hu)]
        have h2 := borelFOSD_point_left hab q u hu
        have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1.le)
        change ∫ z, u z ∂(d : Measure (Set.Icc a b)) ≤ _
        change (1 - (α : ℝ)) * ∫ z, u z ∂(d : Measure (Set.Icc a b)) ≤ _ at h3
        linarith
  -- dominated lotteries near the optimum
  let r' : unitInterval → BorelLottery a b := fun e => borelMix e d r
  have hr'c : Continuous r' :=
    continuous_borelMix.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : unitInterval => (d, r)))
  have hr'0 : r' 0 = r := borelMix_zero _ _
  have hnear : ∀ᶠ e in nhds (0 : unitInterval), ∀ t ∈ Set.Icc α 1,
      V (borelMix t p (r' e)) < V (r' e) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hF : Continuous fun x : unitInterval × unitInterval => V (borelMix x.2 p (r' x.1)) :=
      hc.comp (continuous_borelMix.comp
        (continuous_snd.prodMk (continuous_const.prodMk (hr'c.comp continuous_fst))))
    have hG : Continuous fun x : unitInterval × unitInterval => V (r' x.1) :=
      hc.comp (hr'c.comp continuous_fst)
    refine hF.continuousAt.eventually_lt hG.continuousAt ?_
    change V (borelMix t p (r' 0)) < V (r' 0)
    rw [hr'0, borelMix_borelMix_left]
    refine hopt _ fun he => ?_
    have h2 : (t : ℝ) + (1 - t) * α = α := congrArg Subtype.val he
    have h3 : (α : ℝ) ≤ t := ht.1
    nlinarith [mul_pos (h0.trans_le h3) (sub_pos.2 h1)]
  obtain ⟨e, he0, he⟩ : ∃ e : unitInterval, 0 < (e : ℝ) ∧
      ∀ t ∈ Set.Icc α 1, V (borelMix t p (r' e)) < V (r' e) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have hm : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨⟨min (ε / 2) 1, hm.le, min_le_right _ _⟩, hm, hball ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |min (ε / 2) 1 - 0| < ε
    rw [sub_zero, abs_of_pos hm]
    exact (min_le_left _ _).trans_lt (by linarith)
  let s := r' e
  have hs : ∀ t ∈ Set.Icc α 1, V (borelMix t p s) < V s := he
  have hrs : BorelStrictFOSD r s := by
    have h2 := borelMix_strict_left he0 hrd r
    rwa [borelMix_self] at h2
  have hps : p ≠ s := by
    intro h2
    have h3 := hs 1 ⟨α.2.2, le_rfl⟩
    rw [borelMix_one, ← h2] at h3
    exact lt_irrefl _ h3
  -- from `{p, s}` the lottery `p` is chosen with probability below `α`
  have hlow : ρ.P {p, s} p < α := by
    by_contra hge
    have h2 := claim_4_7_binary h hps 0
    rw [borelMix_zero] at h2
    exact absurd (hs ⟨ρ.P {p, s} p, ρ.nonneg _ _, ρ.le_one _ _⟩ ⟨not_lt.1 hge, ρ.le_one _ _⟩)
      (not_lt.2 h2)
  have huniq : ∀ t : unitInterval, V r ≤ V (borelMix t p q) → t = α := fun t ht => by
    by_contra hne
    exact absurd (hopt t hne) (not_lt.2 ht)
  have hqs : q ≠ s := by
    intro h2
    have h3 := huniq _ (claim_4_7_binary h hpq α)
    have h4 : ρ.P {p, q} p = α := congrArg Subtype.val h3
    rw [h2] at h4
    exact hlow.ne h4
  -- from `{p, q, s}` the lottery `p` is chosen with probability `α`
  let A : RandomUtility.Menu (BorelLottery a b) := ⟨{p, q, s}, Finset.insert_nonempty _ _⟩
  have hpA : p ∈ mixtureHull A.1 := subset_mixtureHull (by simp [A])
  have hqA : q ∈ mixtureHull A.1 := subset_mixtureHull (by simp [A])
  have hrA : r ∈ mixtureHull A.1 := borelMix_mem_mixtureHull hpA hqA α
  have hp_not : p ∉ ({q, s} : Finset (BorelLottery a b)) := by simp [hpq, hps]
  have hsum : ρ.P A.1 p + (ρ.P A.1 q + ρ.P A.1 s) = 1 := by
    have h2 := ρ.sum_eq_one A.1 A.2
    rwa [show A.1 = insert p {q, s} from rfl, Finset.sum_insert hp_not,
      Finset.sum_pair hqs] at h2
  have havg : ∀ u : Set.Icc a b → ℝ, Monotone u →
      ∫ z, u z ∂(averageChoice ρ A : Measure (Set.Icc a b)) =
        ρ.P A.1 p * ∫ z, u z ∂(p : Measure (Set.Icc a b)) +
          (ρ.P A.1 q * ∫ z, u z ∂(q : Measure (Set.Icc a b)) +
            ρ.P A.1 s * ∫ z, u z ∂(s : Measure (Set.Icc a b))) := by
    intro u hu
    rw [integral_averageChoice ρ A (borel_integrable_of_monotone hu),
      show ∑ q' ∈ A.1, ρ.P A.1 q' * ∫ z, u z ∂(q' : Measure (Set.Icc a b)) =
        ∑ q' ∈ insert p {q, s}, ρ.P A.1 q' * ∫ z, u z ∂(q' : Measure (Set.Icc a b)) from rfl,
      Finset.sum_insert hp_not, Finset.sum_pair hqs]
  have hP0 := ρ.nonneg A.1 p
  have hQ0 := ρ.nonneg A.1 q
  have hS0 := ρ.nonneg A.1 s
  -- moving the weight of `s` to the optimum
  let t : unitInterval := ⟨ρ.P A.1 p + ρ.P A.1 s * α, add_nonneg hP0 (mul_nonneg hS0 h0.le), by
    nlinarith [mul_nonneg hS0 (sub_nonneg.2 h1.le)]⟩
  have htA : borelMix t p q ∈ mixtureHull A.1 := borelMix_mem_mixtureHull hpA hqA t
  have hdiff : ∀ u : Set.Icc a b → ℝ, Monotone u →
      ∫ z, u z ∂(borelMix t p q : Measure (Set.Icc a b)) =
        ∫ z, u z ∂(averageChoice ρ A : Measure (Set.Icc a b)) +
          ρ.P A.1 s * (∫ z, u z ∂(r : Measure (Set.Icc a b)) -
            ∫ z, u z ∂(s : Measure (Set.Icc a b))) := by
    intro u hu
    rw [havg u hu, integral_borelMix _ _ _ (borel_integrable_of_monotone hu),
      integral_borelMix α _ _ (borel_integrable_of_monotone hu)]
    change (ρ.P A.1 p + ρ.P A.1 s * α) * _ + (1 - (ρ.P A.1 p + ρ.P A.1 s * α)) * _ = _
    rw [show ρ.P A.1 q = 1 - ρ.P A.1 p - ρ.P A.1 s by linarith]
    ring
  have hS : ρ.P A.1 s = 0 := by
    by_contra hne
    have hpos : 0 < ρ.P A.1 s := lt_of_le_of_ne hS0 (Ne.symm hne)
    obtain ⟨h2, u, hu, h3⟩ := borelStrictFOSD_iff_lt.1 hrs
    have h4 : BorelStrictFOSD (borelMix t p q) (averageChoice ρ A) := by
      refine borelStrictFOSD_iff_lt.2 ⟨fun v hv => ?_, u, hu, ?_⟩
      · rw [hdiff v hv]
        exact le_add_of_nonneg_right (mul_nonneg hpos.le (sub_nonneg.2 (h2 v hv)))
      · rw [hdiff u hu]
        exact lt_add_of_pos_right _ (mul_pos hpos (sub_pos.2 h3))
    exact absurd (h.best A _ htA) (not_le.2 (hV _ _ h4))
  have hmix : averageChoice ρ A = borelMix t p q := borel_ext_of_integral fun u hu => by
    rw [hdiff u hu, hS, zero_mul, add_zero]
  have ht : t = α := huniq t (by
    rw [← hmix]
    exact h.best A r hrA)
  have hhigh : ρ.P A.1 p = α := by
    have h2 : ρ.P A.1 p + ρ.P A.1 s * α = α := congrArg Subtype.val ht
    rwa [hS, zero_mul, add_zero] at h2
  have h2 : ρ.P A.1 p ≤ ρ.P {p, s} p := by
    refine hreg {p, s} A.1 (fun x hx => ?_) p (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [A]
  linarith

/-! ### A concrete preference -/

/-- The second moment of a Borel lottery. -/
noncomputable def borelSecondMoment (p : BorelLottery a b) : ℝ :=
  ∫ z : Set.Icc a b, (z : ℝ) ^ 2 ∂(p : Measure (Set.Icc a b))

/-- A nonlinear utility for prizes in `[0, 1]`: the mean times the second moment. -/
noncomputable def momentUtility (p : BorelLottery 0 1) : ℝ := borelMean p * borelSecondMoment p

theorem momentUtility_continuous : Continuous momentUtility := by
  have h1 : Continuous fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) := continuous_subtype_val
  have h2 : Continuous fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) ^ 2 := h1.pow 2
  have h3 : Continuous (borelMean (a := 0) (b := 1)) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨_, h1⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
  have h4 : Continuous (borelSecondMoment (a := 0) (b := 1)) :=
    ProbabilityMeasure.continuous_integral_continuousMap (⟨_, h2⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
  exact h3.mul h4

theorem monotone_sq_unit : Monotone fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) ^ 2 :=
  fun x _ hxy => pow_le_pow_left₀ x.2.1 hxy 2

theorem momentUtility_strict : StrictFOSDMonotone momentUtility := by
  intro p q h
  have h1 : borelMean q < borelMean p := h.mean_lt
  have h2 : borelSecondMoment q ≤ borelSecondMoment p := h.1 _ monotone_sq_unit
  have hq0 : 0 ≤ borelMean q := integral_nonneg fun z => z.2.1
  have hq1 : 0 ≤ borelSecondMoment q := integral_nonneg fun z => sq_nonneg _
  have hp : 0 < borelSecondMoment p := by
    -- `2 m z - m² ≤ z²` with `m` the mean
    have hid : Monotone fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ) := fun _ _ hxy => hxy
    have hi := borel_integrable_of_monotone hid p
    have h3 := integral_mono (μ := (p : Measure (Set.Icc (0 : ℝ) 1)))
      ((hi.const_mul (2 * borelMean p)).sub (integrable_const (borelMean p ^ 2)))
      (borel_integrable_of_monotone monotone_sq_unit p)
      fun z => by
        change 2 * borelMean p * (z : ℝ) - borelMean p ^ 2 ≤ (z : ℝ) ^ 2
        nlinarith [sq_nonneg ((z : ℝ) - borelMean p)]
    have h4 : ∫ z : Set.Icc (0 : ℝ) 1, (2 * borelMean p * (z : ℝ) - borelMean p ^ 2)
        ∂(p : Measure (Set.Icc (0 : ℝ) 1)) = 2 * borelMean p * borelMean p - borelMean p ^ 2 := by
      rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
      simp [borelMean]
    have h5 : 2 * borelMean p * borelMean p - borelMean p ^ 2 ≤ borelSecondMoment p := h4 ▸ h3
    nlinarith [hq0.trans_lt h1]
  change borelMean q * borelSecondMoment q < borelMean p * borelSecondMoment p
  calc borelMean q * borelSecondMoment q ≤ borelMean q * borelSecondMoment p :=
        mul_le_mul_of_nonneg_left h2 hq0
    _ < _ := mul_lt_mul_of_pos_right h1 hp

/-- **A preference with a point of strict convexity** (Strzalecki, p. 60). With prizes in `[0, 1]`
and `V` the mean times the second moment, let `p` be the sure prize `1/2` and `q` the lottery that
gives `1` with probability `7/20` and `0` otherwise. The unique optimum on the segment has weight
`7/12` on `p`; some stochastic choice function has a Machina representation by `V`; and every such
function satisfies Rational Mixing and violates Regularity. -/
theorem claim_4_7_not_regular_instance :
    (∃ ρ : RandomUtility.SCF (BorelLottery 0 1), MachinaRep ρ (utilityPreference momentUtility)) ∧
    (∀ ρ : RandomUtility.SCF (BorelLottery 0 1), MachinaRep ρ (utilityPreference momentUtility) →
      RationalMixing ρ ∧ ¬ RandomUtility.Regularity ρ) ∧
    ∃ p q : BorelLottery 0 1, p ≠ q ∧ ∀ t : unitInterval, (t : ℝ) ≠ 7 / 12 →
      momentUtility (borelMix t p q) <
        momentUtility (borelMix ⟨7 / 12, by norm_num, by norm_num⟩ p q) := by
  let p : BorelLottery 0 1 := borelPoint ⟨1 / 2, by norm_num, by norm_num⟩
  let q : BorelLottery 0 1 := borelMix ⟨7 / 20, by norm_num, by norm_num⟩
    (borelPoint ⟨1, by norm_num, by norm_num⟩) (borelPoint ⟨0, by norm_num, by norm_num⟩)
  have hsq : ∀ (t : unitInterval) (x y : BorelLottery 0 1), borelSecondMoment (borelMix t x y) =
      t * borelSecondMoment x + (1 - t) * borelSecondMoment y := fun t x y =>
    integral_borelMix t x y (borel_integrable_of_monotone monotone_sq_unit)
  have hp1 : borelMean p = 1 / 2 := integral_borelPoint _ _
  have hp2 : borelSecondMoment p = 1 / 4 :=
    (integral_borelPoint _ fun z => (z : ℝ) ^ 2).trans (by norm_num)
  have hq1 : borelMean q = 7 / 20 := by
    refine (borelMean_mix _ _ _).trans ?_
    rw [borelMean, borelMean, integral_borelPoint, integral_borelPoint]
    norm_num
  have hq2 : borelSecondMoment q = 7 / 20 := by
    refine (hsq _ _ _).trans ?_
    rw [borelSecondMoment, borelSecondMoment, integral_borelPoint _ fun z => (z : ℝ) ^ 2,
      integral_borelPoint _ fun z => (z : ℝ) ^ 2]
    norm_num
  have hval : ∀ t : unitInterval, momentUtility (borelMix t p q) =
      (7 / 20 + 3 / 20 * t) * (7 / 20 - 1 / 10 * t) := by
    intro t
    rw [momentUtility, borelMean_mix, hsq, hp1, hp2, hq1, hq2]
    ring
  have hpq : p ≠ q := by
    intro h
    rw [h, hq1] at hp1
    norm_num at hp1
  have hopt : ∀ t : unitInterval, (t : ℝ) ≠ 7 / 12 → momentUtility (borelMix t p q) <
      momentUtility (borelMix ⟨7 / 12, by norm_num, by norm_num⟩ p q) := by
    intro t ht
    rw [hval, hval]
    have h : 0 < ((t : ℝ) - 7 / 12) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 ht)
    change _ < (7 / 20 + 3 / 20 * (7 / 12 : ℝ)) * (7 / 20 - 1 / 10 * (7 / 12))
    nlinarith
  refine ⟨claim_4_7_exists momentUtility_continuous momentUtility_strict, fun ρ h =>
    ⟨h.rationalMixing, claim_4_7_not_regular momentUtility_continuous momentUtility_strict h hpq
      (α := ⟨7 / 12, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) fun t ht =>
        hopt t fun he => ht (Subtype.ext he)⟩, p, q, hpq, hopt⟩

end Strzalecki.StochasticRisk

set_option linter.style.longLine false
#print axioms Strzalecki.StochasticRisk.Lottery
#print axioms Strzalecki.StochasticRisk.pointMass
#print axioms Strzalecki.StochasticRisk.mix
#print axioms Strzalecki.StochasticRisk.EU
#print axioms Strzalecki.StochasticRisk.IsEUFunction
#print axioms Strzalecki.StochasticRisk.mix_weights
#print axioms Strzalecki.StochasticRisk.pointMass_weights
#print axioms Strzalecki.StochasticRisk.lottery_ext
#print axioms Strzalecki.StochasticRisk.pointMass_injective
#print axioms Strzalecki.StochasticRisk.mix_one
#print axioms Strzalecki.StochasticRisk.mix_zero
#print axioms Strzalecki.StochasticRisk.mix_self
#print axioms Strzalecki.StochasticRisk.mix_left_injective
#print axioms Strzalecki.StochasticRisk.mix_right_injective
#print axioms Strzalecki.StochasticRisk.mix_weight_injective
#print axioms Strzalecki.StochasticRisk.claim_4_1_compound
#print axioms Strzalecki.StochasticRisk.EU_mix
#print axioms Strzalecki.StochasticRisk.EU_pointMass
#print axioms Strzalecki.StochasticRisk.claim_4_1_linear
#print axioms Strzalecki.StochasticRisk.EU_eq_support
#print axioms Strzalecki.StochasticRisk.EU_eq_sum
#print axioms Strzalecki.StochasticRisk.EU_eq_fintype
#print axioms Strzalecki.StochasticRisk.weights_sum_eq_one
#print axioms Strzalecki.StochasticRisk.EU_affine
#print axioms Strzalecki.StochasticRisk.EU_add
#print axioms Strzalecki.StochasticRisk.EU_const
#print axioms Strzalecki.StochasticRisk.EU_mono
#print axioms Strzalecki.StochasticRisk.EU_lt
#print axioms Strzalecki.StochasticRisk.EU_congr
#print axioms Strzalecki.StochasticRisk.lottery_ext_EU
#print axioms Strzalecki.StochasticRisk.mixMenus
#print axioms Strzalecki.StochasticRisk.mem_mixMenus
#print axioms Strzalecki.StochasticRisk.mix_mem_mixMenus
#print axioms Strzalecki.StochasticRisk.mixMenus_nonempty
#print axioms Strzalecki.StochasticRisk.mean
#print axioms Strzalecki.StochasticRisk.ConcaveOnPrizes
#print axioms Strzalecki.StochasticRisk.FOSD
#print axioms Strzalecki.StochasticRisk.ConcaveOrder
#print axioms Strzalecki.StochasticRisk.SOSD
#print axioms Strzalecki.StochasticRisk.mean_mix
#print axioms Strzalecki.StochasticRisk.mean_pointMass
#print axioms Strzalecki.StochasticRisk.RepresentsPref
#print axioms Strzalecki.StochasticRisk.HasEURep
#print axioms Strzalecki.StochasticRisk.VNMIndependence
#print axioms Strzalecki.StochasticRisk.ArchimedeanContinuity
#print axioms Strzalecki.StochasticRisk.MixtureContinuousPref
#print axioms Strzalecki.StochasticRisk.RepresentsPref.isPreference
#print axioms Strzalecki.StochasticRisk.RepresentsPref.strict_iff
#print axioms Strzalecki.StochasticRisk.RepresentsPref.vnmIndependence
#print axioms Strzalecki.StochasticRisk.eu_continuous_mix
#print axioms Strzalecki.StochasticRisk.RepresentsPref.mixtureContinuousPref
#print axioms Strzalecki.StochasticRisk.exists_interior_near_zero
#print axioms Strzalecki.StochasticRisk.exists_interior_near_one
#print axioms Strzalecki.StochasticRisk.MixtureContinuousPref.archimedean
#print axioms Strzalecki.StochasticRisk.RepresentsPref.archimedean
#print axioms Strzalecki.StochasticRisk.hasEURep_of_axioms
#print axioms Strzalecki.StochasticRisk.theorem_4_5
#print axioms Strzalecki.StochasticRisk.theorem_4_5_mixture
#print axioms Strzalecki.StochasticRisk.theorem_4_5_unique
#print axioms Strzalecki.StochasticRisk.theorem_4_5_affine
#print axioms Strzalecki.StochasticRisk.claim_4_1_cardinal
#print axioms Strzalecki.StochasticRisk.claim_4_1_ordinal
#print axioms Strzalecki.StochasticRisk.claim_4_1_instance
#print axioms Strzalecki.StochasticRisk.claim_4_3_indifference
#print axioms Strzalecki.StochasticRisk.RiskAverse
#print axioms Strzalecki.StochasticRisk.MoreRiskAverse
#print axioms Strzalecki.StochasticRisk.claim_4_1_mean_outside
#print axioms Strzalecki.StochasticRisk.mean_mem_of_convex
#print axioms Strzalecki.StochasticRisk.concaveOnPrizes_iff
#print axioms Strzalecki.StochasticRisk.concaveOnPrizes_of_concaveOn
#print axioms Strzalecki.StochasticRisk.ConcaveOnPrizes.slope
#print axioms Strzalecki.StochasticRisk.concaveOnPrizes_of_slope
#print axioms Strzalecki.StochasticRisk.ConcaveOnPrizes.exists_line
#print axioms Strzalecki.StochasticRisk.ConcaveOnPrizes.jensen
#print axioms Strzalecki.StochasticRisk.proposition_4_8
#print axioms Strzalecki.StochasticRisk.proposition_4_10
#print axioms Strzalecki.StochasticRisk.proposition_4_10_instance
#print axioms Strzalecki.StochasticRisk.EU_sum
#print axioms Strzalecki.StochasticRisk.lotteryCDF
#print axioms Strzalecki.StochasticRisk.expectedShortfall
#print axioms Strzalecki.StochasticRisk.integral_lotteryCDF
#print axioms Strzalecki.StochasticRisk.exists_step_form
#print axioms Strzalecki.StochasticRisk.ConcaveOnFinset
#print axioms Strzalecki.StochasticRisk.exists_kink_form
#print axioms Strzalecki.StochasticRisk.EU_le_of_cdf_le
#print axioms Strzalecki.StochasticRisk.claim_4_1_fosd_iff
#print axioms Strzalecki.StochasticRisk.claim_4_1_fosd_tails
#print axioms Strzalecki.StochasticRisk.claim_4_1_fosd_tails_iff
#print axioms Strzalecki.StochasticRisk.EU_le_of_shortfall_le
#print axioms Strzalecki.StochasticRisk.concaveOnPrizes_shortfall
#print axioms Strzalecki.StochasticRisk.monotone_shortfall
#print axioms Strzalecki.StochasticRisk.exists_shortfall_eq_mean
#print axioms Strzalecki.StochasticRisk.claim_4_1_concave_order_mean
#print axioms Strzalecki.StochasticRisk.ConcaveOrder.shortfall_le
#print axioms Strzalecki.StochasticRisk.claim_4_1_concave_order_iff
#print axioms Strzalecki.StochasticRisk.claim_4_1_sosd_iff
#print axioms Strzalecki.StochasticRisk.claim_4_1_sosd_of
#print axioms Strzalecki.StochasticRisk.claim_4_1_dominance_transitive
#print axioms Strzalecki.StochasticRisk.claim_4_1_dominance_incomplete
#print axioms Strzalecki.StochasticRisk.EU_lt_of_perturb
#print axioms Strzalecki.StochasticRisk.FOSD.EU_lt
#print axioms Strzalecki.StochasticRisk.StrictConcaveOnPrizes
#print axioms Strzalecki.StochasticRisk.ConcaveOrder.EU_lt
#print axioms Strzalecki.StochasticRisk.claim_4_1_spread_instance
#print axioms Strzalecki.StochasticRisk.cara
#print axioms Strzalecki.StochasticRisk.crra
#print axioms Strzalecki.StochasticRisk.hasDerivAt_cara
#print axioms Strzalecki.StochasticRisk.hasDerivAt_crra
#print axioms Strzalecki.StochasticRisk.strictMono_cara
#print axioms Strzalecki.StochasticRisk.slope_le_of_deriv_ratio
#print axioms Strzalecki.StochasticRisk.moreRiskAverse_of_deriv
#print axioms Strzalecki.StochasticRisk.strictConcaveOnPrizes_of_deriv
#print axioms Strzalecki.StochasticRisk.claim_4_1_cara_more_risk_averse
#print axioms Strzalecki.StochasticRisk.claim_4_1_crra_more_risk_averse
#print axioms Strzalecki.StochasticRisk.strictMonoOn_crra
#print axioms Strzalecki.StochasticRisk.EU_map
#print axioms Strzalecki.StochasticRisk.claim_4_1_cara_shift
#print axioms Strzalecki.StochasticRisk.claim_4_1_crra_scale
#print axioms Strzalecki.StochasticRisk.spread_iff_of_shape
#print axioms Strzalecki.StochasticRisk.cara_spread_iff
#print axioms Strzalecki.StochasticRisk.crra_spread_iff
#print axioms Strzalecki.StochasticRisk.measurable_cara
#print axioms Strzalecki.StochasticRisk.measurable_crra
#print axioms Strzalecki.StochasticRisk.REURep
#print axioms Strzalecki.StochasticRisk.REURep.mk
#print axioms Strzalecki.StochasticRisk.REURep.ru
#print axioms Strzalecki.StochasticRisk.REURep.eu
#print axioms Strzalecki.StochasticRisk.HasREU
#print axioms Strzalecki.StochasticRisk.bernoulliEvent
#print axioms Strzalecki.StochasticRisk.measurable_EU
#print axioms Strzalecki.StochasticRisk.measurableSet_bernoulliEvent
#print axioms Strzalecki.StochasticRisk.REURep.bernoulli
#print axioms Strzalecki.StochasticRisk.REURep.law
#print axioms Strzalecki.StochasticRisk.reuRep_of_law
#print axioms Strzalecki.StochasticRisk.hasREU_iff_law
#print axioms Strzalecki.StochasticRisk.REURep.hasREU
#print axioms Strzalecki.StochasticRisk.hasREU_iff_bernoulli
#print axioms Strzalecki.StochasticRisk.HasREU.hasRU
#print axioms Strzalecki.StochasticRisk.exists_reuRep
#print axioms Strzalecki.StochasticRisk.claim_4_3_event_mix
#print axioms Strzalecki.StochasticRisk.claim_4_3_event_linear
#print axioms Strzalecki.StochasticRisk.claim_4_3_joint
#print axioms Strzalecki.StochasticRisk.Linearity
#print axioms Strzalecki.StochasticRisk.IsExtremeIn
#print axioms Strzalecki.StochasticRisk.Extremeness
#print axioms Strzalecki.StochasticRisk.extremeness_iff
#print axioms Strzalecki.StochasticRisk.EU_eq_linear
#print axioms Strzalecki.StochasticRisk.isExtremeIn_of_strict
#print axioms Strzalecki.StochasticRisk.REURep.regularity
#print axioms Strzalecki.StochasticRisk.REURep.linearity
#print axioms Strzalecki.StochasticRisk.REURep.extremeness
#print axioms Strzalecki.StochasticRisk.claim_4_3_null_preference
#print axioms Strzalecki.StochasticRisk.ProbVector
#print axioms Strzalecki.StochasticRisk.lotteryEquiv
#print axioms Strzalecki.StochasticRisk.lotteryEquiv_apply
#print axioms Strzalecki.StochasticRisk.lotteryEquiv_mix
#print axioms Strzalecki.StochasticRisk.EU_eq_dot
#print axioms Strzalecki.StochasticRisk.vecMenu
#print axioms Strzalecki.StochasticRisk.mem_vecMenu
#print axioms Strzalecki.StochasticRisk.mem_vecMenu_iff
#print axioms Strzalecki.StochasticRisk.exists_vecMenu
#print axioms Strzalecki.StochasticRisk.vecMenu_nonempty
#print axioms Strzalecki.StochasticRisk.sum_vecMenu
#print axioms Strzalecki.StochasticRisk.vecMenu_mix
#print axioms Strzalecki.StochasticRisk.vecMenu_singleton
#print axioms Strzalecki.StochasticRisk.ceRule
#print axioms Strzalecki.StochasticRisk.ceRule_vecMenu
#print axioms Strzalecki.StochasticRisk.bernoulliEvent_eq
#print axioms Strzalecki.StochasticRisk.regular_ceRule
#print axioms Strzalecki.StochasticRisk.linearRule_ceRule
#print axioms Strzalecki.StochasticRisk.isExtremeIn_iff
#print axioms Strzalecki.StochasticRisk.extremeRule_ceRule
#print axioms Strzalecki.StochasticRisk.menuMeasure
#print axioms Strzalecki.StochasticRisk.isProbabilityMeasure_menuMeasure
#print axioms Strzalecki.StochasticRisk.menuLaw
#print axioms Strzalecki.StochasticRisk.integral_menuLaw
#print axioms Strzalecki.StochasticRisk.menuDist
#print axioms Strzalecki.StochasticRisk.Continuity
#print axioms Strzalecki.StochasticRisk.MixtureContinuity
#print axioms Strzalecki.StochasticRisk.compactSpace_probVector
#print axioms Strzalecki.StochasticRisk.menuDist_nonneg
#print axioms Strzalecki.StochasticRisk.tendsto_menuLaw_iff
#print axioms Strzalecki.StochasticRisk.setContinuous_ceRule
#print axioms Strzalecki.StochasticRisk.mixtureContinuous_ceRule
#print axioms Strzalecki.StochasticRisk.claim_4_4_continuity_implies
#print axioms Strzalecki.StochasticRisk.claim_4_3_smooth_law
#print axioms Strzalecki.StochasticRisk.claim_4_3_reu_exists
#print axioms Strzalecki.StochasticRisk.normalizedUtilities
#print axioms Strzalecki.StochasticRisk.measurableSet_normalizedUtilities
#print axioms Strzalecki.StochasticRisk.normalizeUtility
#print axioms Strzalecki.StochasticRisk.normalizeUtility_base
#print axioms Strzalecki.StochasticRisk.sum_sq_eq_zero_iff
#print axioms Strzalecki.StochasticRisk.normalizeUtility_sum_sq
#print axioms Strzalecki.StochasticRisk.normalizeUtility_sum_sq_or
#print axioms Strzalecki.StochasticRisk.normalizeUtility_mem
#print axioms Strzalecki.StochasticRisk.exists_directions
#print axioms Strzalecki.StochasticRisk.measurableSet_halfSpace
#print axioms Strzalecki.StochasticRisk.measurable_of_events
#print axioms Strzalecki.StochasticRisk.hasREU_of_events
#print axioms Strzalecki.StochasticRisk.lottery_subsingleton
#print axioms Strzalecki.StochasticRisk.hasREU_of_subsingleton
#print axioms Strzalecki.StochasticRisk.HasREU.continuity
#print axioms Strzalecki.StochasticRisk.theorem_4_17
#print axioms Strzalecki.StochasticRisk.normalizedEvents
#print axioms Strzalecki.StochasticRisk.generateFrom_normalizedEvents
#print axioms Strzalecki.StochasticRisk.isPiSystem_normalizedEvents
#print axioms Strzalecki.StochasticRisk.theorem_4_17_unique
#print axioms Strzalecki.StochasticRisk.theorem_4_17_single_prize
#print axioms Strzalecki.StochasticRisk.bernoulliAlgebra
#print axioms Strzalecki.StochasticRisk.isSetAlgebra_bernoulliAlgebra
#print axioms Strzalecki.StochasticRisk.bernoulliEvent_mem
#print axioms Strzalecki.StochasticRisk.measurableSet_of_mem_algebra
#print axioms Strzalecki.StochasticRisk.tieSet
#print axioms Strzalecki.StochasticRisk.tieSet_mem
#print axioms Strzalecki.StochasticRisk.FinAddREURep
#print axioms Strzalecki.StochasticRisk.FinAddREURep.mk
#print axioms Strzalecki.StochasticRisk.FinAddREURep.prob
#print axioms Strzalecki.StochasticRisk.FinAddREURep.prob_eq
#print axioms Strzalecki.StochasticRisk.FinAddREURep.proper
#print axioms Strzalecki.StochasticRisk.isFinAddProb_of_measure
#print axioms Strzalecki.StochasticRisk.HasREU.finAdd
#print axioms Strzalecki.StochasticRisk.bernoulliAlgebra_eq
#print axioms Strzalecki.StochasticRisk.finAddREURep_iff
#print axioms Strzalecki.StochasticRisk.theorem_4_19_i
#print axioms Strzalecki.StochasticRisk.theorem_4_19_i_unique
#print axioms Strzalecki.StochasticRisk.maximizers_event_mem
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.mk
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.prob
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.tie_prob
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.tie_proper
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.prob_eq
#print axioms Strzalecki.StochasticRisk.claim_4_4_not_countably_additive
#print axioms Strzalecki.StochasticRisk.exists_finite_support
#print axioms Strzalecki.StochasticRisk.mix_mem_maximizers
#print axioms Strzalecki.StochasticRisk.maximizers_mixMenus
#print axioms Strzalecki.StochasticRisk.maximizers_singleton
#print axioms Strzalecki.StochasticRisk.mix_half_comm
#print axioms Strzalecki.StochasticRisk.mixMenus_half_comm
#print axioms Strzalecki.StochasticRisk.exists_finAddREURep
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.finite_average
#print axioms Strzalecki.StochasticRisk.maximizers_regular
#print axioms Strzalecki.StochasticRisk.maximizers_extreme
#print axioms Strzalecki.StochasticRisk.maximizers_mix_apply
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.mix_apply
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.sum_half
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.regularity
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.linearity
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.extremeness
#print axioms Strzalecki.StochasticRisk.FinAddTieBreakerRep.mixtureContinuity
#print axioms Strzalecki.StochasticRisk.FinAddREURep.tieBreaker_indifference
#print axioms Strzalecki.StochasticRisk.theorem_4_19_ii
#print axioms Strzalecki.StochasticRisk.claim_4_4_uniform_linearity
#print axioms Strzalecki.StochasticRisk.midpoint_not_extreme
#print axioms Strzalecki.StochasticRisk.claim_4_4_uniform_extremeness_iff
#print axioms Strzalecki.StochasticRisk.claim_4_4_uniform_instance
#print axioms Strzalecki.StochasticRisk.claim_4_4_countably_additive_tie
#print axioms Strzalecki.StochasticRisk.claim_4_4_separating_menu
#print axioms Strzalecki.StochasticRisk.claim_4_4_separating_probability
#print axioms Strzalecki.StochasticRisk.gap
#print axioms Strzalecki.StochasticRisk.measurableSet_gap
#print axioms Strzalecki.StochasticRisk.gap_mono
#print axioms Strzalecki.StochasticRisk.gap_nonneg
#print axioms Strzalecki.StochasticRisk.gap_le_one
#print axioms Strzalecki.StochasticRisk.gap_sub_gap
#print axioms Strzalecki.StochasticRisk.prod_line_null
#print axioms Strzalecki.StochasticRisk.gap_add_neg
#print axioms Strzalecki.StochasticRisk.gap_zero
#print axioms Strzalecki.StochasticRisk.prod_near_pos
#print axioms Strzalecki.StochasticRisk.gap_gt_half
#print axioms Strzalecki.StochasticRisk.half_le_gap_iff
#print axioms Strzalecki.StochasticRisk.continuous_gap
#print axioms Strzalecki.StochasticRisk.gap_strictMono
#print axioms Strzalecki.StochasticRisk.gap_pos
#print axioms Strzalecki.StochasticRisk.gap_lt_one
#print axioms Strzalecki.StochasticRisk.gap_eq_one
#print axioms Strzalecki.StochasticRisk.StochPref
#print axioms Strzalecki.StochasticRisk.WST
#print axioms Strzalecki.StochasticRisk.SST
#print axioms Strzalecki.StochasticRisk.SST.wst
#print axioms Strzalecki.StochasticRisk.IIDAREURep
#print axioms Strzalecki.StochasticRisk.IIDAREURep.mk
#print axioms Strzalecki.StochasticRisk.IIDAREURep.aru
#print axioms Strzalecki.StochasticRisk.IIDAREURep.indep
#print axioms Strzalecki.StochasticRisk.IIDAREURep.law
#print axioms Strzalecki.StochasticRisk.HasIIDAREU
#print axioms Strzalecki.StochasticRisk.HasIIDAREU.hasRU
#print axioms Strzalecki.StochasticRisk.exists_iidAREURep
#print axioms Strzalecki.StochasticRisk.IIDAREURep.measurable_shock
#print axioms Strzalecki.StochasticRisk.IIDAREURep.isProbabilityMeasure
#print axioms Strzalecki.StochasticRisk.IIDAREURep.absolutelyContinuous
#print axioms Strzalecki.StochasticRisk.IIDAREURep.nullSingletonClass
#print axioms Strzalecki.StochasticRisk.IIDAREURep.map_pair
#print axioms Strzalecki.StochasticRisk.IIDAREURep.binary_eq
#print axioms Strzalecki.StochasticRisk.IIDAREURep.representsPref
#print axioms Strzalecki.StochasticRisk.IIDAREURep.claim_4_5_stochastic_independence
#print axioms Strzalecki.StochasticRisk.IIDAREURep.claim_4_5_stochastic_continuity
#print axioms Strzalecki.StochasticRisk.IIDAREURep.claim_4_6_sst
#print axioms Strzalecki.StochasticRisk.IIDAREURep.positivity
#print axioms Strzalecki.StochasticRisk.uniformShock
#print axioms Strzalecki.StochasticRisk.uniformShock_facts
#print axioms Strzalecki.StochasticRisk.fullSupport_instance
#print axioms Strzalecki.StochasticRisk.claim_4_6_positivity_instance
#print axioms Strzalecki.StochasticRisk.claim_4_6_positivity_printed_false
#print axioms Strzalecki.StochasticRisk.range_EU
#print axioms Strzalecki.StochasticRisk.LEURep
#print axioms Strzalecki.StochasticRisk.LEURep.mk
#print axioms Strzalecki.StochasticRisk.LEURep.pos
#print axioms Strzalecki.StochasticRisk.LEURep.strictMono
#print axioms Strzalecki.StochasticRisk.LEURep.prob_eq
#print axioms Strzalecki.StochasticRisk.HasLEU
#print axioms Strzalecki.StochasticRisk.stochPref_luce
#print axioms Strzalecki.StochasticRisk.LEURep.luceIndex
#print axioms Strzalecki.StochasticRisk.LEURep.representsPref
#print axioms Strzalecki.StochasticRisk.proposition_4_23
#print axioms Strzalecki.StochasticRisk.claim_4_5_exponential
#print axioms Strzalecki.StochasticRisk.claim_4_5_leu_exists
#print axioms Strzalecki.StochasticRisk.real_forall_lt_le
#print axioms Strzalecki.StochasticRisk.EU_mix_mono
#print axioms Strzalecki.StochasticRisk.IIDAREURep.exists_reversal
#print axioms Strzalecki.StochasticRisk.claim_4_6_realized_not_independent
#print axioms Strzalecki.StochasticRisk.claim_4_6_realized_not_eu
#print axioms Strzalecki.StochasticRisk.claim_4_6_realized_not_cv_monotone
#print axioms Strzalecki.StochasticRisk.claim_4_6_realized_not_fosd_monotone
#print axioms Strzalecki.StochasticRisk.measurableSet_triple
#print axioms Strzalecki.StochasticRisk.gap_eq_zero_of_triple
#print axioms Strzalecki.StochasticRisk.claim_4_6_areu_not_extreme
#print axioms Strzalecki.StochasticRisk.areu_uniform
#print axioms Strzalecki.StochasticRisk.claim_4_6_areu_linearity_iff
#print axioms Strzalecki.StochasticRisk.claim_4_6_areu_linearity_printed_false
#print axioms Strzalecki.StochasticRisk.condorcetOrder
#print axioms Strzalecki.StochasticRisk.claim_4_6_reu_not_wst
#print axioms Strzalecki.StochasticRisk.binary_eq_one_of_ae
#print axioms Strzalecki.StochasticRisk.claim_4_6_fosd_reu
#print axioms Strzalecki.StochasticRisk.claim_4_6_cv_reu
#print axioms Strzalecki.StochasticRisk.claim_4_6_fosd_areu
#print axioms Strzalecki.StochasticRisk.claim_4_6_fosd_printed_false
#print axioms Strzalecki.StochasticRisk.expSum
#print axioms Strzalecki.StochasticRisk.tendsto_exp_linear
#print axioms Strzalecki.StochasticRisk.tendsto_expSum_tail
#print axioms Strzalecki.StochasticRisk.expSum_factor
#print axioms Strzalecki.StochasticRisk.eventually_expSum_pos
#print axioms Strzalecki.StochasticRisk.hasDerivAt_expSum_div
#print axioms Strzalecki.StochasticRisk.expSum_div_strictAntiOn
#print axioms Strzalecki.StochasticRisk.expSum_div_strictMonoOn
#print axioms Strzalecki.StochasticRisk.countable_zeros
#print axioms Strzalecki.StochasticRisk.exists_least_difference
#print axioms Strzalecki.StochasticRisk.difference_eq_expSum
#print axioms Strzalecki.StochasticRisk.statics_of_shape
#print axioms Strzalecki.StochasticRisk.countable_ties_of_shape
#print axioms Strzalecki.StochasticRisk.cara_shape
#print axioms Strzalecki.StochasticRisk.crra_shape
#print axioms Strzalecki.StochasticRisk.strictMono_log_prize
#print axioms Strzalecki.StochasticRisk.cara_difference_statics
#print axioms Strzalecki.StochasticRisk.crra_difference_statics
#print axioms Strzalecki.StochasticRisk.cara_countable_ties
#print axioms Strzalecki.StochasticRisk.crra_countable_ties
#print axioms Strzalecki.StochasticRisk.paramREU
#print axioms Strzalecki.StochasticRisk.paramAREU
#print axioms Strzalecki.StochasticRisk.paramREU_eq
#print axioms Strzalecki.StochasticRisk.paramAREU_eq
#print axioms Strzalecki.StochasticRisk.reu_exists_of_countable
#print axioms Strzalecki.StochasticRisk.claim_4_6_cara_reu
#print axioms Strzalecki.StochasticRisk.claim_4_6_crra_reu
#print axioms Strzalecki.StochasticRisk.strictMono_cara_prize
#print axioms Strzalecki.StochasticRisk.claim_4_6_dominated_reu
#print axioms Strzalecki.StochasticRisk.claim_4_6_dominated_areu
#print axioms Strzalecki.StochasticRisk.claim_4_6_slightly_better
#print axioms Strzalecki.StochasticRisk.paramREU_spread
#print axioms Strzalecki.StochasticRisk.antitone_lower_tail
#print axioms Strzalecki.StochasticRisk.claim_4_6_cara_reu_decreasing
#print axioms Strzalecki.StochasticRisk.claim_4_6_crra_reu_decreasing
#print axioms Strzalecki.StochasticRisk.half_spread
#print axioms Strzalecki.StochasticRisk.uniformShock_nullSingletonClass
#print axioms Strzalecki.StochasticRisk.claim_4_6_monotone_instance
#print axioms Strzalecki.StochasticRisk.claim_4_6_cv_printed_false
#print axioms Strzalecki.StochasticRisk.claim_4_6_cara_areu
#print axioms Strzalecki.StochasticRisk.claim_4_6_crra_areu
#print axioms Strzalecki.StochasticRisk.not_monotoneOn_of_strictAntiOn
#print axioms Strzalecki.StochasticRisk.claim_4_6_areu_cara_printed_false
#print axioms Strzalecki.StochasticRisk.claim_4_6_areu_crra_printed_false
#print axioms Strzalecki.StochasticRisk.claim_4_6_areu_increasing_instance
#print axioms Strzalecki.StochasticRisk.Linearity.binary_mix
#print axioms Strzalecki.StochasticRisk.claim_4_6_common_ratio
#print axioms Strzalecki.StochasticRisk.Payoff
#print axioms Strzalecki.StochasticRisk.payoff0
#print axioms Strzalecki.StochasticRisk.payoff3000
#print axioms Strzalecki.StochasticRisk.payoff4000
#print axioms Strzalecki.StochasticRisk.fourFifths
#print axioms Strzalecki.StochasticRisk.oneQuarter
#print axioms Strzalecki.StochasticRisk.ratioP
#print axioms Strzalecki.StochasticRisk.ratioQ
#print axioms Strzalecki.StochasticRisk.ratioP'
#print axioms Strzalecki.StochasticRisk.ratioQ'
#print axioms Strzalecki.StochasticRisk.oneQuarter_mem
#print axioms Strzalecki.StochasticRisk.figure_4_1
#print axioms Strzalecki.StochasticRisk.example_4_11
#print axioms Strzalecki.StochasticRisk.example_4_11_count
#print axioms Strzalecki.StochasticRisk.example_4_24_reu
#print axioms Strzalecki.StochasticRisk.example_4_24_areu
#print axioms Strzalecki.StochasticRisk.example_4_24_data
#print axioms Strzalecki.StochasticRisk.quadratic_payoff
#print axioms Strzalecki.StochasticRisk.example_4_24_instance
#print axioms Strzalecki.StochasticRisk.example_4_24_printed_false
#print axioms Strzalecki.StochasticRisk.QuasiConcavePref
#print axioms Strzalecki.StochasticRisk.StrictQuasiConcavePref
#print axioms Strzalecki.StochasticRisk.quasiConcavePref_EU
#print axioms Strzalecki.StochasticRisk.exists_mix_mix
#print axioms Strzalecki.StochasticRisk.claim_4_7_simple_large_weight
#print axioms Strzalecki.StochasticRisk.claim_4_7_simple_large_weight_printed_false
#print axioms Strzalecki.StochasticRisk.claim_4_7_simple_optimal_weight
#print axioms Strzalecki.StochasticRisk.claim_4_7_simple_instance
#print axioms Strzalecki.StochasticRisk.BorelLottery
#print axioms Strzalecki.StochasticRisk.borel_integrable_of_monotone
#print axioms Strzalecki.StochasticRisk.upperStep
#print axioms Strzalecki.StochasticRisk.upperStep_monotone
#print axioms Strzalecki.StochasticRisk.integral_upperStep
#print axioms Strzalecki.StochasticRisk.BorelFOSD
#print axioms Strzalecki.StochasticRisk.BorelStrictFOSD
#print axioms Strzalecki.StochasticRisk.borelFOSD_refl
#print axioms Strzalecki.StochasticRisk.BorelFOSD.trans
#print axioms Strzalecki.StochasticRisk.BorelFOSD.cdf_le
#print axioms Strzalecki.StochasticRisk.borel_ext_of_cdf
#print axioms Strzalecki.StochasticRisk.BorelFOSD.antisymm
#print axioms Strzalecki.StochasticRisk.borel_ext_of_integral
#print axioms Strzalecki.StochasticRisk.borelStrictFOSD_iff_ne
#print axioms Strzalecki.StochasticRisk.borelStrictFOSD_iff_lt
#print axioms Strzalecki.StochasticRisk.BorelStrictFOSD.trans_right
#print axioms Strzalecki.StochasticRisk.BorelStrictFOSD.exists_cdf_lt
#print axioms Strzalecki.StochasticRisk.weightedSum
#print axioms Strzalecki.StochasticRisk.weightedSum_isProbabilityMeasure
#print axioms Strzalecki.StochasticRisk.integral_weightedSum
#print axioms Strzalecki.StochasticRisk.mixtureHull
#print axioms Strzalecki.StochasticRisk.borelMix
#print axioms Strzalecki.StochasticRisk.integral_borelMix
#print axioms Strzalecki.StochasticRisk.mem_mixtureHull_iff
#print axioms Strzalecki.StochasticRisk.subset_mixtureHull
#print axioms Strzalecki.StochasticRisk.borelMix_mem_mixtureHull
#print axioms Strzalecki.StochasticRisk.borelMix_one
#print axioms Strzalecki.StochasticRisk.borelMix_zero
#print axioms Strzalecki.StochasticRisk.borelMix_self
#print axioms Strzalecki.StochasticRisk.mem_mixtureHull_pair
#print axioms Strzalecki.StochasticRisk.borelMix_strict_left
#print axioms Strzalecki.StochasticRisk.borelMix_strict_right
#print axioms Strzalecki.StochasticRisk.borel_Iio_le_of_cdf
#print axioms Strzalecki.StochasticRisk.borel_upperSet_le_of_cdf
#print axioms Strzalecki.StochasticRisk.borelFOSD_iff_cdf
#print axioms Strzalecki.StochasticRisk.BorelStrictFOSD.mean_lt
#print axioms Strzalecki.StochasticRisk.borelSigned
#print axioms Strzalecki.StochasticRisk.borelSigned_injective
#print axioms Strzalecki.StochasticRisk.weightedSum_real
#print axioms Strzalecki.StochasticRisk.mem_mixtureHull_iff_convexHull
#print axioms Strzalecki.StochasticRisk.averageChoice
#print axioms Strzalecki.StochasticRisk.FOSDMonotone
#print axioms Strzalecki.StochasticRisk.MachinaRep
#print axioms Strzalecki.StochasticRisk.MachinaRep.mk
#print axioms Strzalecki.StochasticRisk.MachinaRep.isPreference
#print axioms Strzalecki.StochasticRisk.MachinaRep.monotone
#print axioms Strzalecki.StochasticRisk.MachinaRep.best
#print axioms Strzalecki.StochasticRisk.HasMachinaRep
#print axioms Strzalecki.StochasticRisk.RationalMixing
#print axioms Strzalecki.StochasticRisk.averageChoice_mem
#print axioms Strzalecki.StochasticRisk.integral_averageChoice
#print axioms Strzalecki.StochasticRisk.RationalMixing.one
#print axioms Strzalecki.StochasticRisk.RationalMixing.two
#print axioms Strzalecki.StochasticRisk.MixingRevealed
#print axioms Strzalecki.StochasticRisk.MixingRevealed.absorb
#print axioms Strzalecki.StochasticRisk.MixingRevealed.exists_menus
#print axioms Strzalecki.StochasticRisk.RationalMixing.no_chain
#print axioms Strzalecki.StochasticRisk.MixingAtLeast
#print axioms Strzalecki.StochasticRisk.RationalMixing.normal_form
#print axioms Strzalecki.StochasticRisk.RationalMixing.acyclicPair
#print axioms Strzalecki.StochasticRisk.MachinaRep.rationalMixing
#print axioms Strzalecki.StochasticRisk.RationalMixing.hasMachinaRep
#print axioms Strzalecki.StochasticRisk.proposition_4_26
#print axioms Strzalecki.StochasticRisk.exists_scf_averageChoice
#print axioms Strzalecki.StochasticRisk.borelPoint
#print axioms Strzalecki.StochasticRisk.integral_borelPoint
#print axioms Strzalecki.StochasticRisk.borelPoint_strict
#print axioms Strzalecki.StochasticRisk.proposition_4_26_weak_monotone_false
#print axioms Strzalecki.StochasticRisk.utilityPreference
#print axioms Strzalecki.StochasticRisk.StrictFOSDMonotone
#print axioms Strzalecki.StochasticRisk.utilityPreference_isPreference
#print axioms Strzalecki.StochasticRisk.StrictFOSDMonotone.fosdMonotone
#print axioms Strzalecki.StochasticRisk.machinaRep_utility_iff
#print axioms Strzalecki.StochasticRisk.averageChoice_pair
#print axioms Strzalecki.StochasticRisk.claim_4_7_binary
#print axioms Strzalecki.StochasticRisk.BorelQuasiconcave
#print axioms Strzalecki.StochasticRisk.borelMix_borelMix_left
#print axioms Strzalecki.StochasticRisk.claim_4_7_large_weight
#print axioms Strzalecki.StochasticRisk.borelMean
#print axioms Strzalecki.StochasticRisk.borelMean_mix
#print axioms Strzalecki.StochasticRisk.claim_4_7_large_weight_printed_false
#print axioms Strzalecki.StochasticRisk.borel_integrable_of_continuous
#print axioms Strzalecki.StochasticRisk.continuous_borelMix
#print axioms Strzalecki.StochasticRisk.isCompact_mixtureHull
#print axioms Strzalecki.StochasticRisk.claim_4_7_exists
#print axioms Strzalecki.StochasticRisk.borelFOSD_point_left
#print axioms Strzalecki.StochasticRisk.claim_4_7_not_regular
#print axioms Strzalecki.StochasticRisk.borelSecondMoment
#print axioms Strzalecki.StochasticRisk.momentUtility
#print axioms Strzalecki.StochasticRisk.momentUtility_continuous
#print axioms Strzalecki.StochasticRisk.monotone_sq_unit
#print axioms Strzalecki.StochasticRisk.momentUtility_strict
#print axioms Strzalecki.StochasticRisk.claim_4_7_not_regular_instance
