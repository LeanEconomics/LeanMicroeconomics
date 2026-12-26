/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Combination
import StrzaleckiRandomUtility.Regularity
import StrzaleckiRandomUtility.StochasticChoice
import StrzaleckiStochasticRisk.ExpectedUtilityTheory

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
