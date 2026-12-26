/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.LotteryEvaluation
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval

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
