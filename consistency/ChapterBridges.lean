/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoicePreferenceUtility
import PreferenceProperties
import ConsumerDemand
import RevealedPreference
import ChoiceUnderUncertainty
import UtilityForMoney
import DynamicChoice
import SocialChoiceEfficiency
import CompetitiveFirms
import ExpenditureMinimization
import ClassicDemandTheory
import ProducerConsumerSurplus
import Aggregation
import GeneralEquilibrium
import EfficiencyAndCore
import TimeAndUncertainty

/-!
# Compatibility of the independent chapter libraries

These checks use the actual public chapter definitions and results. Equalities
detect changes to copied economic conventions. The constructions connect Afriat
utility with consumer demand and derive income-lottery preferences from bundle
lotteries and optimal consumption at each realized income.

The repository consistency checker jointly elaborates the chapter sources and
these checks, replacing only these root imports with their actual source bodies.
This is an integration audit, not an additional economic chapter.
-/

namespace Kreps.Compatibility

open scoped NNReal

variable {X : Type*}

/-- Completeness retains its quantifiers throughout all four chapters. -/
theorem complete_agrees (r : X → X → Prop) :
    ChoicePreferenceUtility.Complete r = PreferenceProperties.Complete r ∧
      PreferenceProperties.Complete r = ConsumerDemand.Complete r ∧
      ConsumerDemand.Complete r = RevealedPreference.Complete r := ⟨rfl, rfl, rfl⟩

/-- Transitivity retains its argument orientation throughout all four chapters. -/
theorem transitive_agrees (r : X → X → Prop) :
    ChoicePreferenceUtility.TransitivePref r = PreferenceProperties.TransitivePref r ∧
      PreferenceProperties.TransitivePref r = ConsumerDemand.TransitivePref r ∧
      ConsumerDemand.TransitivePref r = RevealedPreference.TransitivePref r := ⟨rfl, rfl, rfl⟩

/-- Rationality is the same complete-and-transitive condition in each chapter. -/
theorem rational_agrees (r : X → X → Prop) :
    ChoicePreferenceUtility.Rational r = PreferenceProperties.Rational r ∧
      PreferenceProperties.Rational r = ConsumerDemand.Rational r ∧
      ConsumerDemand.Rational r = RevealedPreference.Rational r := ⟨rfl, rfl, rfl⟩

/-- Strict preference always means weak preference without its reverse. -/
theorem strict_agrees (r : X → X → Prop) :
    ChoicePreferenceUtility.Strict r = PreferenceProperties.Strict r ∧
      PreferenceProperties.Strict r = ConsumerDemand.Strict r ∧
      ConsumerDemand.Strict r = RevealedPreference.Strict r := ⟨rfl, rfl, rfl⟩

/-- Indifference has the same two-direction definition in all four namespaces. -/
theorem indifferent_agrees (r : X → X → Prop) :
    ChoicePreferenceUtility.Indifferent r = PreferenceProperties.Indifferent r ∧
      PreferenceProperties.Indifferent r = ConsumerDemand.Indifferent r ∧
      ConsumerDemand.Indifferent r = RevealedPreference.Indifferent r := ⟨rfl, rfl, rfl⟩

/-- Maximizing a preference returns the same full choice set in every chapter. -/
theorem preferenceChoice_agrees (r : X → X → Prop) (A : Set X) :
    ChoicePreferenceUtility.PrefChoice r A = PreferenceProperties.PrefChoice r A ∧
      PreferenceProperties.PrefChoice r A = ConsumerDemand.PrefChoice r A ∧
      ConsumerDemand.PrefChoice r A = RevealedPreference.PrefChoice r A := ⟨rfl, rfl, rfl⟩

/-- Higher numerical utility is consistently oriented as the preferred alternative. -/
theorem utilityPreference_agrees (u : X → ℝ) :
    ChoicePreferenceUtility.UtilityPref u = PreferenceProperties.UtilityPref u ∧
      PreferenceProperties.UtilityPref u = ConsumerDemand.UtilityPref u ∧
      ConsumerDemand.UtilityPref u = RevealedPreference.UtilityPref u := ⟨rfl, rfl, rfl⟩

/-- Representation preserves all and only weak comparisons in each chapter. -/
theorem represents_agrees (u : X → ℝ) (r : X → X → Prop) :
    ChoicePreferenceUtility.Represents u r = PreferenceProperties.Represents u r ∧
      PreferenceProperties.Represents u r = ConsumerDemand.Represents u r ∧
      ConsumerDemand.Represents u r = RevealedPreference.Represents u r := ⟨rfl, rfl, rfl⟩

/-- The commodity type includes exactly the same boundary bundles in all four chapters. -/
theorem orthant_agrees (k : ℕ) :
    ChoicePreferenceUtility.NonnegativeOrthant k = PreferenceProperties.NonnegativeOrthant k ∧
      PreferenceProperties.NonnegativeOrthant k = ConsumerDemand.NonnegativeOrthant k ∧
      ConsumerDemand.NonnegativeOrthant k = RevealedPreference.NonnegativeOrthant k :=
  ⟨rfl, rfl, rfl⟩

/-- Local insatiability uses the same metric and closed-radius convention. -/
theorem localInsatiability_agrees [PseudoMetricSpace X] (r : X → X → Prop) :
    PreferenceProperties.LocallyInsatiable r = ConsumerDemand.LocallyInsatiable r ∧
      ConsumerDemand.LocallyInsatiable r = RevealedPreference.LocallyInsatiable r := ⟨rfl, rfl⟩

/-- Preference continuity uses the same strict-comparison graph. -/
theorem preferenceContinuity_agrees [TopologicalSpace X] (r : X → X → Prop) :
    PreferenceProperties.ContinuousPreference r = ConsumerDemand.ContinuousPreference r ∧
      ConsumerDemand.ContinuousPreference r = RevealedPreference.ContinuousPreference r :=
  ⟨rfl, rfl⟩

/-- Strict monotonicity agrees with the copy used by Chapter 3's representation machinery. -/
theorem strictMonotonicity_agrees [PartialOrder X] (r : X → X → Prop) :
    PreferenceProperties.StrictlyMonotonePreference r =
      ConsumerDemand.Representation.StrictlyMonotonePreference r ∧
    ConsumerDemand.Representation.StrictlyMonotonePreference r =
      RevealedPreference.StrictlyMonotonePreference r := ⟨rfl, rfl⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- Convex mixing uses the same endpoint weights and underlying commodity vector. -/
theorem mixture_agrees (hS : Convex ℝ S) (x y : S) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    PreferenceProperties.Mix hS x y a ha = ConsumerDemand.Mix hS x y a ha ∧
      ConsumerDemand.Mix hS x y a ha = RevealedPreference.Mix hS x y a ha := ⟨rfl, rfl⟩

/-- Convex menus in Chapter 3 use Chapter 2's domain-internal notion. -/
theorem convexMenu_agrees (hS : Convex ℝ S) (A : Set S) :
    PreferenceProperties.ConvexMenu hS A = ConsumerDemand.ConvexMenu hS A := rfl

/-- Weak convexity of preference is unchanged from structural theory to revealed preference. -/
theorem convexPreference_agrees (hS : Convex ℝ S) (r : S → S → Prop) :
    PreferenceProperties.ConvexPreference hS r = ConsumerDemand.ConvexPreference hS r ∧
      ConsumerDemand.ConvexPreference hS r = RevealedPreference.ConvexPreference hS r :=
  ⟨rfl, rfl⟩

/-- Strict convexity keeps distinct endpoints and strictly interior weights in all copies. -/
theorem strictlyConvexPreference_agrees (hS : Convex ℝ S) (r : S → S → Prop) :
    PreferenceProperties.StrictlyConvexPreference hS r =
      ConsumerDemand.StrictlyConvexPreference hS r ∧
    ConsumerDemand.StrictlyConvexPreference hS r =
      RevealedPreference.StrictlyConvexPreference hS r := ⟨rfl, rfl⟩

/-- The concavity condition used for consumer optimization is Chapter 2's condition. -/
theorem concaveUtility_agrees (hS : Convex ℝ S) (u : S → ℝ) :
    PreferenceProperties.ConcaveUtility hS u = ConsumerDemand.ConcaveUtility hS u := rfl

/-- Weak quasi-concavity is unchanged in the demand existence and convexity results. -/
theorem quasiConcaveUtility_agrees (hS : Convex ℝ S) (u : S → ℝ) :
    PreferenceProperties.QuasiConcaveUtility hS u = ConsumerDemand.QuasiConcaveUtility hS u :=
  rfl

/-- Strict quasi-concavity retains the distinct-endpoint convention needed for uniqueness. -/
theorem strictlyQuasiConcaveUtility_agrees (hS : Convex ℝ S) (u : S → ℝ) :
    PreferenceProperties.StrictlyQuasiConcaveUtility hS u =
      ConsumerDemand.StrictlyQuasiConcaveUtility hS u := rfl

/-- Nonnegative bundle scaling, including zero, agrees between Chapters 2 and 3. -/
theorem bundleScaling_agrees {k : ℕ} (a : ℝ≥0) (x : ConsumerDemand.NonnegativeOrthant k) :
    PreferenceProperties.ScaleBundle a x = ConsumerDemand.ScaleBundle a x := rfl

/-- Homothetic demand uses precisely Chapter 2's preference condition. -/
theorem homotheticPreference_agrees {k : ℕ}
    (r : ConsumerDemand.NonnegativeOrthant k → ConsumerDemand.NonnegativeOrthant k → Prop) :
    PreferenceProperties.HomotheticPreference r = ConsumerDemand.HomotheticPreference r := rfl

/-- The price subtype changes packaging, not the expenditure formula. -/
theorem expenditure_agrees {k : ℕ} (p : ConsumerDemand.PositivePrices k)
    (x : ConsumerDemand.NonnegativeOrthant k) :
    ConsumerDemand.Expenditure p x = RevealedPreference.Expenditure p.val x.val := rfl

/-- The observed-data budget is the consumer budget after attaching its primitive sign proofs. -/
theorem budget_agrees {k : ℕ} (p : ConsumerDemand.PositivePrices k) (y : ℝ≥0) :
    ConsumerDemand.BudgetSet p y = RevealedPreference.Budget p.val (y : ℝ) := rfl

/-- An observed preference rationalization is exactly choice in the Chapter 3 budgets. -/
theorem rationalizes_iff_preferenceChoice {I : Type*} {k : ℕ}
    (D : RevealedPreference.MarketData I k)
    (r : ConsumerDemand.NonnegativeOrthant k → ConsumerDemand.NonnegativeOrthant k → Prop) :
    RevealedPreference.Rationalizes D r ↔ ∀ i,
      D.bundle i ∈ ConsumerDemand.PrefChoice r
        (ConsumerDemand.BudgetSet ⟨D.price i, D.price_pos i⟩
          ⟨D.income i, D.income_nonneg i⟩) := Iff.rfl

/-- Numerical rationalization is membership in the full Marshallian demand correspondence. -/
theorem rationalizes_iff_marshallianDemand {I : Type*} {k : ℕ}
    (D : RevealedPreference.MarketData I k) (u : ConsumerDemand.NonnegativeOrthant k → ℝ) :
    RevealedPreference.Rationalizes D (RevealedPreference.UtilityPref u) ↔ ∀ i,
      D.bundle i ∈ ConsumerDemand.MarshallianDemand u
        ⟨D.price i, D.price_pos i⟩ ⟨D.income i, D.income_nonneg i⟩ := Iff.rfl

/-- A Chapter 1 representation can be passed directly to Chapter 3's choice-to-demand bridge. -/
theorem chapterOne_representation_gives_demand {k : ℕ}
    {r : ConsumerDemand.NonnegativeOrthant k → ConsumerDemand.NonnegativeOrthant k → Prop}
    {u : ConsumerDemand.NonnegativeOrthant k → ℝ}
    (hu : ChoicePreferenceUtility.Represents u r)
    (p : ConsumerDemand.PositivePrices k) (y : ℝ≥0) :
    ChoicePreferenceUtility.PrefChoice r (ConsumerDemand.BudgetSet p y) =
      ConsumerDemand.MarshallianDemand u p y := ConsumerDemand.preferenceChoice_eq_demand hu p y

/-- Chapter 2's primitive continuity and rationality produce actual demand at every budget. -/
theorem chapterTwo_preferences_give_demand {k : ℕ}
    {r : ConsumerDemand.NonnegativeOrthant k → ConsumerDemand.NonnegativeOrthant k → Prop}
    (hr : PreferenceProperties.Rational r) (hc : PreferenceProperties.ContinuousPreference r) :
    ∃ u : ConsumerDemand.NonnegativeOrthant k → ℝ,
      PreferenceProperties.Represents u r ∧ Continuous u ∧
      ∀ p y, (ConsumerDemand.MarshallianDemand u p y).Nonempty := by
  obtain ⟨u, hu, huc⟩ := (PreferenceProperties.proposition_2_9 k hr).mp hc
  exact ⟨u, hu, huc, ConsumerDemand.proposition_3_1b huc⟩

/-- Afriat concavity passes through Chapter 2 to the exact Chapter 3 quasi-concavity API. -/
theorem afriatUtility_quasiConcave {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hc : ConcaveOn ℝ Set.univ u) :
    ConsumerDemand.QuasiConcaveUtility (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
      (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) := by
  apply PreferenceProperties.concaveUtility_quasi
  exact (PreferenceProperties.concaveUtility_iff_concaveOn
    (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)) u).mpr
      (hc.subset (Set.subset_univ _) (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ)))

/-- GARP constructs an actual utility whose full Chapter 3 demand contains every observation. -/
theorem garp_gives_consumer_demand {I : Type*} [Finite I] {k : ℕ}
    {D : RevealedPreference.MarketData I k} (hG : RevealedPreference.GARP D) :
    ∃ u : (Fin k → ℝ) → ℝ, Continuous u ∧ StrictMono u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ i, D.bundle i ∈ ConsumerDemand.MarshallianDemand
        (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val)
        ⟨D.price i, D.price_pos i⟩ ⟨D.income i, D.income_nonneg i⟩) ∧
      (∀ p y, (ConsumerDemand.MarshallianDemand
        (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) p y).Nonempty) ∧
      ∀ p y, ConsumerDemand.ConvexMenu (convex_Ici (𝕜 := ℝ) (0 : Fin k → ℝ))
        (ConsumerDemand.MarshallianDemand
          (fun x : ConsumerDemand.NonnegativeOrthant k => u x.val) p y) := by
  obtain ⟨u, hc, hm, hconc, hR⟩ := RevealedPreference.garp_exists_concave_utility hG
  exact ⟨u, hc, hm, hconc, (rationalizes_iff_marshallianDemand D _).mp hR,
    ConsumerDemand.proposition_3_1b (hc.comp continuous_subtype_val),
    ConsumerDemand.proposition_3_1c_convex (afriatUtility_quasiConcave hconc)⟩

/-- The constructed Afriat utility also satisfies Chapter 3's complete maximum theorem. -/
theorem garp_gives_consumer_maximum_theorem {I : Type*} [Finite I] {k : ℕ}
    {D : RevealedPreference.MarketData I k} (hG : RevealedPreference.GARP D) :
    ∃ u : ConsumerDemand.NonnegativeOrthant k → ℝ,
      RevealedPreference.Rationalizes D (RevealedPreference.UtilityPref u) ∧ Continuous u ∧
      (∀ θ : ConsumerDemand.PriceIncome k,
        (ConsumerDemand.MarshallianDemand u θ.1 θ.2).Nonempty) ∧
      ConsumerDemand.SequentialUpper
        (fun θ : ConsumerDemand.PriceIncome k => ConsumerDemand.MarshallianDemand u θ.1 θ.2) ∧
      ConsumerDemand.LocalCompactBound
        (fun θ : ConsumerDemand.PriceIncome k => ConsumerDemand.MarshallianDemand u θ.1 θ.2) ∧
      Continuous (fun θ : ConsumerDemand.PriceIncome k =>
        ConsumerDemand.IndirectUtility u θ.1 θ.2) := by
  obtain ⟨u, hc, _, _, hR⟩ := RevealedPreference.garp_exists_concave_utility hG
  exact ⟨fun x => u x.val, hR, hc.comp continuous_subtype_val,
    ConsumerDemand.consumer_maximum_theorem (hc.comp continuous_subtype_val)⟩

/-- On finite state spaces, Savage's Sure-Thing Principle is strong separability by states. -/
theorem sureThing_iff_stronglySeparable {S X : Type*} [Finite S] [DecidableEq S]
    (r : (S → X) → (S → X) → Prop) :
    ChoiceUnderUncertainty.SureThing r ↔ PreferenceProperties.StronglySeparable r := by
  classical
  constructor
  · intro h T a b z t
    apply h (T : Set S)
    · intro s hs
      simp [Finset.piecewise, show s ∈ T from hs]
    · intro s hs
      simp [Finset.piecewise, show s ∉ T from hs]
  · intro h T a a' b b' hin hout
    let R := T.toFinite.toFinset
    have hmem (s : S) : s ∈ R ↔ s ∈ T := Set.Finite.mem_toFinset _
    have he (f g k : S → X) (ht : ∀ s ∈ T, f s = k s) (hc : ∀ s ∉ T, g s = k s) :
        R.piecewise f g = k := by
      funext s
      by_cases hs : s ∈ T
      · simp [Finset.piecewise, (hmem s).mpr hs, ht s hs]
      · simp [Finset.piecewise, mt (hmem s).mp hs, hc s hs]
    have hh := h R a b a a'
    rwa [he a a a (by simp) (by simp), he b a b (by simp) (fun s hs => (hout s hs).1),
      he a a' a' (fun s hs => (hin s hs).1) (by simp),
      he b a' b' (fun s hs => (hin s hs).2) (fun s hs => (hout s hs).2)] at hh

/-- Chapters 5 and 6 both allow a lottery with finite support on an arbitrary prize type. -/
theorem simpleLottery_agrees (X : Type*) :
    ChoiceUnderUncertainty.SimpleLottery X = UtilityForMoney.SimpleLottery X := rfl

/-- Evaluation of the same lottery has the same cardinal meaning in Chapters 5 and 6. -/
theorem expectedUtility_agrees {X : Type*} (U : X → ℝ)
    (p : ChoiceUnderUncertainty.SimpleLottery X) :
    ChoiceUnderUncertainty.ExpectedUtility U p = UtilityForMoney.ExpectedUtility U p := rfl

/-- Lottery rationality and representation have the Chapter 1 definitions. -/
theorem lottery_preference_agrees {X : Type*} (r : X → X → Prop) (u : X → ℝ) :
    ChoicePreferenceUtility.Rational r = ChoiceUnderUncertainty.Rational r ∧
      ChoicePreferenceUtility.Represents u r = ChoiceUnderUncertainty.Represents u r := ⟨rfl, rfl⟩

/-- Income utility uses the same budget maxima as the original Chapter 3 project. -/
theorem indirectUtility_agrees {k : ℕ} (u : ConsumerDemand.NonnegativeOrthant k → ℝ)
    (p : ConsumerDemand.PositivePrices k) (y : ℝ≥0) :
    ConsumerDemand.IndirectUtility u p y = UtilityForMoney.Demand.IndirectUtility u p y := rfl

/-- The original mixture theorem and consumer problem jointly imply the induced income model. -/
theorem bundle_axioms_give_income_utility {k : ℕ}
    {r : ChoiceUnderUncertainty.SimpleLottery (ConsumerDemand.NonnegativeOrthant k) →
      ChoiceUnderUncertainty.SimpleLottery (ConsumerDemand.NonnegativeOrthant k) → Prop}
    (hr : ChoiceUnderUncertainty.MixtureAxioms r) :
    ∃ U : ConsumerDemand.NonnegativeOrthant k → ℝ,
      ChoiceUnderUncertainty.Represents (ChoiceUnderUncertainty.ExpectedUtility U) r ∧
      (Continuous U → ∀ p : ConsumerDemand.PositivePrices k,
        (∃ f : ℝ≥0 → ConsumerDemand.NonnegativeOrthant k,
          ∀ y, f y ∈ ConsumerDemand.MarshallianDemand U p y) ∧
        ∀ f : ℝ≥0 → ConsumerDemand.NonnegativeOrthant k,
          (∀ y, f y ∈ ConsumerDemand.MarshallianDemand U p y) →
          ChoiceUnderUncertainty.Represents
            (ChoiceUnderUncertainty.ExpectedUtility (ConsumerDemand.IndirectUtility U p))
            (UtilityForMoney.InducedIncomePreference r f) ∧
          ChoiceUnderUncertainty.MixtureAxioms (UtilityForMoney.InducedIncomePreference r f)) := by
  obtain ⟨U, hU⟩ := ChoiceUnderUncertainty.proposition_5_3.mp hr
  exact ⟨U, hU, fun hc p => UtilityForMoney.proposition_6_16 hc hU p⟩

/-- Menu and social preferences use Chapter 1's original completeness and transitivity. -/
theorem rationality_agrees_dynamic_social (r : X → X → Prop) :
    ChoicePreferenceUtility.Rational r = DynamicChoice.Rational r ∧
      ChoicePreferenceUtility.Rational r = SocialChoiceEfficiency.Rational r := ⟨rfl, rfl⟩

/-- Chapter 7's menu representation applies directly to Chapter 1's rational preference. -/
theorem standard_menu_model_from_chapter1 [Finite X]
    {r : DynamicChoice.Menu X → DynamicChoice.Menu X → Prop}
    (hr : ChoicePreferenceUtility.Rational r) :
    DynamicChoice.StandardMenuModel r ↔ DynamicChoice.StandardMenuAxiom r :=
  DynamicChoice.proposition_7_1 hr

/-- Chapter 8's efficient frontier exists from Chapter 1's rational individual relations. -/
theorem pareto_frontier_from_chapter1 {H : Type*} {p : H → X → X → Prop}
    (hp : ∀ h, ChoicePreferenceUtility.Rational (p h)) {A : Set X}
    (hA : A.Finite) (hne : A.Nonempty) : (SocialChoiceEfficiency.ParetoFrontier p A).Nonempty :=
  SocialChoiceEfficiency.proposition_8_8_finite hp hA hne

/-- Firm input requirements and expenditure upper contours minimize exactly the same cost. -/
theorem expenditure_cost_agrees {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (v : ℝ) :
    ExpenditureMinimization.ExpenditureFunction u p v =
      CompetitiveFirms.ClassicalDemand.supportFn
        (ExpenditureMinimization.ClassicalDemand.empConstraintSet u v) p ∧
      ExpenditureMinimization.HicksianDemand u p v =
        CompetitiveFirms.ClassicalDemand.supportArgmin
          (ExpenditureMinimization.ClassicalDemand.empConstraintSet u v) p := ⟨rfl, rfl⟩

/-- The actual Chapter 9 nonconvex cost theorem supplies the Chapter 10 expenditure gradient. -/
theorem hicksian_gradient_from_firm_cost {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k))
    {p : Fin k → ℝ} (hp : ExpenditureMinimization.ConsumerChoice.StrictlyPositive p)
    {v : ℝ} {x : Fin k → ℝ} (hx : ExpenditureMinimization.HicksianDemand u p v = {x}) :
    HasFDerivAt (fun q => ExpenditureMinimization.ExpenditureFunction u q v)
      (ExpenditureMinimization.ClassicalDemand.dualityDotCLM x) p :=
  CompetitiveFirms.proposition_9_24_j
    (ExpenditureMinimization.ClassicalDemand.isClosed_empConstraintSet hu v)
    (fun _ hz => hz.1) hp hx

/-- Chapter 10's indirect utility is the original Chapter 3 value function. -/
theorem expenditure_indirectUtility_agrees {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (hp : ExpenditureMinimization.ConsumerChoice.StrictlyPositive p) (y : ℝ) (hy : 0 ≤ y) :
    ExpenditureMinimization.ClassicalDemand.indirectUtility u p y =
      ConsumerDemand.IndirectUtility (fun x => u x.val) ⟨p, hp⟩ ⟨y, hy⟩ :=
  ExpenditureMinimization.ClassicalDemand.indirectUtility_eq_kreps u p hp y hy

/-- Spending to attain Chapter 3's actual indirect utility recovers the original income. -/
theorem expenditure_at_chapter3_indirectUtility {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k))
    (hl : ExpenditureMinimization.ClassicalDemand.LocallyNonsatiated
      (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k)
      (ExpenditureMinimization.ClassicalDemand.utilityPref u))
    {p : Fin k → ℝ} (hp : ExpenditureMinimization.ConsumerChoice.StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    ExpenditureMinimization.ExpenditureFunction u p
      (ConsumerDemand.IndirectUtility (fun x => u x.val) ⟨p, hp⟩ ⟨y, hy⟩) = y := by
  rw [← expenditure_indirectUtility_agrees u p hp y hy]
  exact (ExpenditureMinimization.proposition_10_18_consumer hu hl hp hy).2

/-- Chapter 11's local derivative uses exactly Chapter 10's nonconvex expenditure theorem. -/
theorem classic_demand_gradient_from_expenditure {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ClassicDemandTheory.ConsumerChoice.nonnegOrthant k))
    {p : Fin k → ℝ} (hp : ClassicDemandTheory.ConsumerChoice.StrictlyPositive p)
    {v : ℝ} {x : Fin k → ℝ}
    (hx : ClassicDemandTheory.ClassicalDemand.hicksianDemand u p v = {x}) :
    HasFDerivAt (fun q => ClassicDemandTheory.ClassicalDemand.expenditure u q v)
      (ClassicDemandTheory.ClassicalDemand.dualityDotCLM x) p :=
  ExpenditureMinimization.proposition_10_6 hu hp hx

/-- Chapter 12's variation identities follow from the actual Chapter 10 duality theorem. -/
theorem surplus_variations_from_expenditure_duality {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k))
    (hl : ExpenditureMinimization.ClassicalDemand.LocallyNonsatiated
      (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k)
      (ExpenditureMinimization.ClassicalDemand.utilityPref u))
    {p₀ p₁ : Fin k → ℝ} (hp₀ : ExpenditureMinimization.ConsumerChoice.StrictlyPositive p₀)
    (hp₁ : ExpenditureMinimization.ConsumerChoice.StrictlyPositive p₁)
    {y : ℝ} (hy : 0 ≤ y) :
    ProducerConsumerSurplus.EquivalentVariation u p₀ p₁ y =
      ExpenditureMinimization.ExpenditureFunction u p₀
        (ClassicDemandTheory.ClassicalDemand.indirectUtility u p₁ y) -
      ExpenditureMinimization.ExpenditureFunction u p₁
        (ClassicDemandTheory.ClassicalDemand.indirectUtility u p₁ y) ∧
    ProducerConsumerSurplus.CompensatingVariation u p₀ p₁ y =
      ExpenditureMinimization.ExpenditureFunction u p₀
        (ClassicDemandTheory.ClassicalDemand.indirectUtility u p₀ y) -
      ExpenditureMinimization.ExpenditureFunction u p₁
        (ClassicDemandTheory.ClassicalDemand.indirectUtility u p₀ y) := by
  have h₀ := (ExpenditureMinimization.proposition_10_18_consumer hu hl hp₀ hy).2
  have h₁ := (ExpenditureMinimization.proposition_10_18_consumer hu hl hp₁ hy).2
  change ExpenditureMinimization.ExpenditureFunction u p₀
      (ExpenditureMinimization.ClassicalDemand.indirectUtility u p₁ y) - y = _ ∧
    y - ExpenditureMinimization.ExpenditureFunction u p₁
      (ExpenditureMinimization.ClassicalDemand.indirectUtility u p₀ y) = _
  constructor
  · exact congrArg (fun z => ExpenditureMinimization.ExpenditureFunction u p₀
      (ExpenditureMinimization.ClassicalDemand.indirectUtility u p₁ y) - z) h₁.symm
  · exact congrArg (fun z => z - ExpenditureMinimization.ExpenditureFunction u p₁
      (ExpenditureMinimization.ClassicalDemand.indirectUtility u p₀ y)) h₀.symm

/-- Chapter 13 aggregation applies to the actual Chapter 9 supply correspondence. -/
theorem aggregate_attainment_from_firm_supply {k n : ℕ}
    (Y : Fin n → Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    (CompetitiveFirms.supply (Aggregation.Production.aggSet Y) p).Nonempty ↔
      ∀ j, (CompetitiveFirms.supply (Y j) p).Nonempty :=
  Aggregation.proposition_13_1_attainment Y p

/-- Finite industry profits in Chapter 13 use Chapter 9's extended-real supremum. -/
theorem aggregate_profit_from_firm_profit {k n : ℕ}
    {Y : Fin n → Set (Fin k → ℝ)} (hne : ∀ j, (Y j).Nonempty) (p : Fin k → ℝ) :
    CompetitiveFirms.profitFn (Aggregation.Production.aggSet Y) p =
      ∑ j, CompetitiveFirms.profitFn (Y j) p :=
  Aggregation.proposition_13_1_a hne p

/-- Transport the Chapter 14 economy into Chapter 15's independent local copy. -/
def welfareEconomy {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}
    (E : GeneralEquilibrium.Economy H F k) :
    EfficiencyAndCore.GeneralEquilibrium.Economy H F k :=
  ⟨E.consumption, E.utility, E.endowment, E.endowment_mem, E.production,
    E.production_nonempty, E.share, E.share_nonneg, E.share_sum⟩

/-- The actual equilibrium from Chapter 14 satisfies Chapter 15's first welfare theorem. -/
theorem equilibrium_implies_welfare {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}
    {E : GeneralEquilibrium.Economy H F k} {p x z}
    (he : GeneralEquilibrium.WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, GeneralEquilibrium.LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    EfficiencyAndCore.ParetoEfficient (welfareEconomy E) x :=
  EfficiencyAndCore.proposition_15_2
    ⟨he.consumption_mem, he.budget, he.consumer_optimal, he.production_mem,
      he.firm_optimal, he.clearing⟩ hp hu

/-- Demand theory's Euclidean local-insatiability hypothesis supplies the equilibrium one. -/
theorem demand_insatiability_supplies_equilibrium {k : ℕ}
    {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hu : ExpenditureMinimization.ClassicalDemand.LocallyNonsatiated X
      (ExpenditureMinimization.ClassicalDemand.utilityPref u)) :
    GeneralEquilibrium.LocallyInsatiableOn X u :=
  EfficiencyAndCore.locallyInsatiable_of_demand hu

/-- Chapter 15 uses the same weak-Pareto efficiency convention as Chapter 8. -/
theorem welfare_efficiency_agrees_social_choice {H F : Type*} [Fintype H] [Fintype F]
    {k : ℕ} (E : EfficiencyAndCore.GeneralEquilibrium.Economy H F k) (x : H → Fin k → ℝ) :
    EfficiencyAndCore.ParetoEfficient E x ↔
      SocialChoiceEfficiency.ParetoEfficient
        (fun h y z => E.utility h (z h) ≤ E.utility h (y h))
        {y | EfficiencyAndCore.GeneralEquilibrium.SociallyFeasible E y} x := by
  constructor
  · intro hx
    refine ⟨hx.1, fun y hy hd => hx.2 y hy ⟨hd.1, ?_⟩⟩
    obtain ⟨h, hh⟩ := hd.2
    exact ⟨h, lt_of_not_ge hh.2⟩
  · intro hx
    refine ⟨hx.1, fun y hy hd => hx.2 y hy ⟨hd.1, ?_⟩⟩
    obtain ⟨h, hh⟩ := hd.2
    exact ⟨h, hh.le, not_le_of_gt hh⟩

/-- Contingent consumption has the original Chapter 2 local-insatiability convention. -/
theorem contingent_insatiability_agrees {N K : Type*} [Fintype N] [Fintype K]
    (u : (N → K → ℝ) → ℝ) :
    TimeAndUncertainty.BundleLNS u ↔
      PreferenceProperties.LocallyInsatiable
        (PreferenceProperties.UtilityPref
          (fun x : {x : N → K → ℝ // TimeAndUncertainty.NonnegativeBundle x} => u x.val)) := by
  rw [TimeAndUncertainty.bundleLNS_iff_le]
  constructor
  · intro h x ε hε
    obtain ⟨y, hy, hd, hu⟩ := h x.val x.property ε hε
    exact ⟨⟨y, hy⟩, hd, hu.le, not_le_of_gt hu⟩
  · intro h x hx ε hε
    obtain ⟨y, hd, hu⟩ := h ⟨x, hx⟩ ε hε
    exact ⟨y.val, y.property, hd, lt_of_not_ge hu.2⟩

/-- Contingent values are the same dot product on the date-state/commodity product space. -/
theorem contingent_value_agrees_dot {N K : Type*} [Fintype N] [Fintype K]
    (p x : N → K → ℝ) :
    TimeAndUncertainty.contingentValue p x =
      (fun a : N × K => p a.1 a.2) ⬝ᵥ (fun a : N × K => x a.1 a.2) := by
  simp only [TimeAndUncertainty.contingentValue, dotProduct, Fintype.sum_prod_type]

/-- Chapter 8's CARA risk-sharing utilities retain Chapter 6's strict-concavity theorem. -/
theorem syndicate_cara_from_money_utility {a : ℝ} (ha : 0 < a) :
    StrictConcaveOn ℝ Set.univ (SocialChoiceEfficiency.ExponentialUtility a) :=
  UtilityForMoney.exponentialUtility_strictConcave ha

/-- Chapter 10's closed-hull theorem also applies to the actual input hull in Chapter 9. -/
theorem input_hull_closed_from_expenditure {k : ℕ} {V : Set (Fin k → ℝ)}
    (hV : IsClosed V) (hn : V ⊆ ExpenditureMinimization.ConsumerChoice.nonnegOrthant k) :
    IsClosed (CompetitiveFirms.ComprehensiveHull V) :=
  ExpenditureMinimization.proposition_10_9 hV hn

/-- Chapter 9's cost reconstruction provides an attained Chapter 10 recovered contour. -/
theorem candidate_cost_supplies_expenditure_contour {k : ℕ} {C : (Fin k → ℝ) → ℝ}
    (hn : ∀ p, ExpenditureMinimization.ConsumerChoice.StrictlyPositive p → 0 ≤ C p)
    (hc : ConcaveOn ℝ (ExpenditureMinimization.ClassicalDemand.posPrices k) C)
    (hh : ExpenditureMinimization.ClassicalDemand.HD1OnPos C) {p : Fin k → ℝ}
    (hp : ExpenditureMinimization.ConsumerChoice.StrictlyPositive p) :
    (ExpenditureMinimization.ClassicalDemand.supportArgmin
      (ExpenditureMinimization.RecoveredContour C) p).Nonempty ∧
      ExpenditureMinimization.ClassicalDemand.supportFn
        (ExpenditureMinimization.RecoveredContour C) p = C p :=
  (CompetitiveFirms.proposition_9_24_i hn hc hh).2.2.2 p hp

/-- Utility constructed from Chapter 10 candidate expenditures satisfies the primitive
local-insatiability hypothesis of equilibrium and welfare theory. -/
theorem candidate_expenditure_supplies_equilibrium_utility {k : ℕ}
    {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : ExpenditureMinimization.CandidateSystem e I) :
    GeneralEquilibrium.LocallyInsatiableOn
      (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k)
      (ExpenditureMinimization.CandidateUtility e I) :=
  demand_insatiability_supplies_equilibrium
    (ExpenditureMinimization.candidateUtility_locallyNonsatiated h)

/-- Constructed expenditure utility has the convex preferences required by welfare theory. -/
theorem candidate_expenditure_supplies_convex_welfare_preferences {k : ℕ}
    {e : (Fin k → ℝ) → ℝ → ℝ} {I : Set ℝ}
    (h : ExpenditureMinimization.CandidateSystem e I) :
    EfficiencyAndCore.ClassicalDemand.PrefConvex
      (EfficiencyAndCore.ConsumerChoice.nonnegOrthant k)
      (EfficiencyAndCore.ClassicalDemand.utilityPref
        (ExpenditureMinimization.CandidateUtility e I)) :=
  fun x _ => ExpenditureMinimization.candidateUtility_quasiconcave h
    (ExpenditureMinimization.CandidateUtility e I x)

/-- Chapter 15's explicit redistribution theorem accepts Chapter 14's actual economy
through the same transport used by the first welfare theorem. -/
theorem original_economy_admits_welfare_redistribution {H F : Type*}
    [Fintype H] [Fintype F] [Nonempty H] {k : ℕ}
    {E : GeneralEquilibrium.Economy H F k}
    (hX : ∀ h, E.consumption h = EfficiencyAndCore.ConsumerChoice.nonnegOrthant k)
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, EfficiencyAndCore.ClassicalDemand.PrefConvex (E.consumption h)
      (EfficiencyAndCore.ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, GeneralEquilibrium.LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hx : EfficiencyAndCore.ParetoEfficient (welfareEconomy E) x) :
    ∃ E' : EfficiencyAndCore.GeneralEquilibrium.Economy H F k,
      E'.consumption = E.consumption ∧ E'.utility = E.utility ∧
      E'.production = E.production ∧ (∑ h, E'.endowment h) = (∑ h, E.endowment h) ∧
      ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), 0 ≤ p ∧
        EfficiencyAndCore.QuasiEquilibrium E' p x z :=
  EfficiencyAndCore.proposition_15_6 hX hY hc hu hx

/-- Chapter 11's original value and demand definitions retain the valid duality pair
under the weaker upper-semicontinuity assumptions established in Chapter 10. -/
theorem classic_demand_upperSemicontinuous_duality {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (ClassicDemandTheory.ConsumerChoice.nonnegOrthant k))
    (hl : ClassicDemandTheory.ClassicalDemand.LocallyNonsatiated
      (ClassicDemandTheory.ConsumerChoice.nonnegOrthant k)
      (ClassicDemandTheory.ClassicalDemand.utilityPref u))
    {p : Fin k → ℝ} (hp : ClassicDemandTheory.ConsumerChoice.StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    ClassicDemandTheory.ClassicalDemand.hicksianDemand u p
        (ClassicDemandTheory.ClassicalDemand.indirectUtility u p y) =
      ClassicDemandTheory.ClassicalDemand.walrasianDemand u p y ∧
      ClassicDemandTheory.ClassicalDemand.expenditure u p
        (ClassicDemandTheory.ClassicalDemand.indirectUtility u p y) = y :=
  ExpenditureMinimization.problem_10_6_upper_locallyNonsatiated hu hl hp hy

/-- Chapter 11's indirect-utility reconstruction applies to the actual original
Chapter 10 hull utility, including budgets with zero income. -/
theorem original_hullUtility_preserves_classic_indirect {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ExpenditureMinimization.ConsumerChoice.nonnegOrthant k))
    {p : Fin k → ℝ} (hp : ClassicDemandTheory.ConsumerChoice.StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    ClassicDemandTheory.ClassicalDemand.indirectUtility
        (ExpenditureMinimization.HullUtility u) p y =
      ClassicDemandTheory.ClassicalDemand.indirectUtility u p y :=
  (ClassicDemandTheory.corollary_11_6 hu).2.2.2.1 p hp y hy

/-- The fully specified Figure 10.2 utility witnesses the convex-preference and
local-insatiability interfaces of welfare theory even though it is discontinuous. -/
theorem figure_utility_supplies_welfare_preferences :
    GeneralEquilibrium.LocallyInsatiableOn
        (EfficiencyAndCore.ConsumerChoice.nonnegOrthant 2)
        ExpenditureMinimization.FigureUtility ∧
      EfficiencyAndCore.ClassicalDemand.PrefConvex
        (EfficiencyAndCore.ConsumerChoice.nonnegOrthant 2)
        (EfficiencyAndCore.ClassicalDemand.utilityPref ExpenditureMinimization.FigureUtility) := by
  constructor
  · exact demand_insatiability_supplies_equilibrium
      ExpenditureMinimization.figure_utility_properties.2.2.2.1
  · exact fun x _ => ExpenditureMinimization.figure_utility_properties.2.2.1
      (ExpenditureMinimization.FigureUtility x)

/-- Chapter 12's producer correspondence is the original Chapter 9 supply, not
just a parallel definition with matching notation. -/
theorem original_firm_supply_agrees_with_surplus {k : ℕ}
    (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    ProducerConsumerSurplus.ProfitSupply Y p = CompetitiveFirms.supply Y p := rfl

/-- Chapter 9's primitive recession technology supports Chapter 12's exact integral
identity, expressed using the original Chapter 9 profit function. -/
theorem original_firm_profit_change_is_surplus {k : ℕ} {Y : Set (Fin k → ℝ)}
    (hc : IsClosed Y) (hn : Y.Nonempty) (hr : CompetitiveFirms.RecessionProperty Y)
    {p : Fin k → ℝ} (hp : CompetitiveFirms.ConsumerChoice.StrictlyPositive p)
    (i : Fin k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ → ℝ)
    (hs : ∀ t ∈ Set.uIcc a b,
      s t ∈ ProducerConsumerSurplus.OutputSupply Y p i t) :
    ProducerConsumerSurplus.ProducerSurplusChange s a b =
      CompetitiveFirms.profit Y (ProducerConsumerSurplus.PriceLine p i b) -
        CompetitiveFirms.profit Y (ProducerConsumerSurplus.PriceLine p i a) :=
  (ProducerConsumerSurplus.corollary_12_4 ⟨hc, hn, hr⟩ hp i ha hb s hs).2

/-- Chapter 14's exchange core uses precisely the coalition blocking convention of Chapter 15. -/
theorem exchange_core_agrees {H : Type*} [Fintype H] {k : ℕ}
    (E : GeneralEquilibrium.Economy H Empty k) (x : H → Fin k → ℝ) :
    GeneralEquilibrium.ExchangeCore E x ↔
      EfficiencyAndCore.ExchangeCore (welfareEconomy E) x := by
  rw [EfficiencyAndCore.definition_15_7]
  rfl

/-- Chapter 14's exchange efficiency agrees with the general Chapter 15 welfare definition. -/
theorem exchange_efficiency_agrees {H : Type*} [Fintype H] {k : ℕ}
    (E : GeneralEquilibrium.Economy H Empty k) (x : H → Fin k → ℝ) :
    GeneralEquilibrium.ExchangeEfficient E x ↔
      EfficiencyAndCore.ParetoEfficient (welfareEconomy E) x := by
  constructor
  · intro hx
    refine ⟨hx.1, fun y hy hd => ?_⟩
    obtain ⟨h, hh⟩ := hd.2
    exact (not_lt_of_ge (hx.2 y hy hd.1 h)) hh
  · intro hx
    refine ⟨hx.1, fun y hy hw h => ?_⟩
    by_contra hn
    exact hx.2 y hy ⟨hw, h, lt_of_not_ge hn⟩

/-- Transport a production economy without changing primitives or ownership. -/
def contingentProductionEconomy {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}
    (E : GeneralEquilibrium.Economy H F k) :
    TimeAndUncertainty.GeneralEquilibrium.Economy H F k :=
  ⟨E.consumption, E.utility, E.endowment, E.endowment_mem, E.production,
    E.production_nonempty, E.share, E.share_nonneg, E.share_sum⟩

/-- Chapter 16 keeps Chapter 14's endogenous wealth, including distributed firm profits. -/
theorem contingent_production_wealth_agrees {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}
    (E : GeneralEquilibrium.Economy H F k) (p : Fin k → ℝ)
    (z : F → Fin k → ℝ) (h : H) :
    TimeAndUncertainty.GeneralEquilibrium.wealth (contingentProductionEconomy E) p z h =
      GeneralEquilibrium.wealth E p z h := rfl

/-- Chapter 16's production equilibrium has precisely the six Chapter 14 conditions. -/
theorem contingent_production_equilibrium_agrees {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} (E : GeneralEquilibrium.Economy H F k) (p x z) :
    TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium
        (contingentProductionEconomy E) p x z ↔
      GeneralEquilibrium.WalrasianEquilibrium E p x z := by
  constructor
  · intro h
    exact ⟨h.consumption_mem, h.budget, h.consumer_optimal, h.production_mem,
      h.firm_optimal, h.clearing⟩
  · intro h
    exact ⟨h.consumption_mem, h.budget, h.consumer_optimal, h.production_mem,
      h.firm_optimal, h.clearing⟩

/-- Production feasibility and disposal are identical across Chapters 14 and 16. -/
theorem contingent_production_feasibility_agrees {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} (E : GeneralEquilibrium.Economy H F k) (x) :
    TimeAndUncertainty.GeneralEquilibrium.SociallyFeasible (contingentProductionEconomy E) x ↔
      GeneralEquilibrium.SociallyFeasible E x := Iff.rfl

/-- Chapter 16 uses the original Chapter 15 Pareto criterion for production economies. -/
theorem contingent_production_welfare_agrees {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} (E : GeneralEquilibrium.Economy H F k) (x) :
    TimeAndUncertainty.ProductionWelfare.ParetoEfficient (contingentProductionEconomy E) x ↔
      EfficiencyAndCore.ParetoEfficient (welfareEconomy E) x := Iff.rfl


/-- Production aggregation uses precisely the Chapter 3 consumer optimizer. -/
theorem production_household_demand_agrees {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} {E : GeneralEquilibrium.Economy H F k}
    (hE : GeneralEquilibrium.ProductionAggregationHyp E)
    (p : ConsumerDemand.PositivePrices k) (h : H) :
    GeneralEquilibrium.householdChoice E p.val h = Subtype.val ''
      ConsumerDemand.MarshallianDemand (fun x => E.utility h x.val) p
        (GeneralEquilibrium.householdIncome hE p h) :=
  GeneralEquilibrium.householdChoice_eq_image hE p h

/-- Chapter 14's production recession condition is the existing Chapter 9 condition. -/
theorem production_recession_agrees {k : ℕ} (Z : Set (Fin k → ℝ)) :
    GeneralEquilibrium.Production.RecessionProperty Z ↔
      CompetitiveFirms.RecessionProperty Z := Iff.rfl

/-- The production aggregate also characterizes the economy transported to Chapter 16. -/
theorem production_aggregate_contingent_equilibrium {H F : Type*}
    [Fintype H] [Fintype F] {k : ℕ} (E : GeneralEquilibrium.Economy H F k)
    (p : Fin k → ℝ) :
    (∃ v ∈ GeneralEquilibrium.productionExcessDemand E p, v ≤ 0) ↔
      ∃ x z, TimeAndUncertainty.GeneralEquilibrium.WalrasianEquilibrium
        (contingentProductionEconomy E) p x z := by
  rw [GeneralEquilibrium.productionExcessDemand_equilibrium]
  exact exists_congr fun x => exists_congr fun z =>
    (contingent_production_equilibrium_agrees E p x z).symm


/-- Dynamic firms with initial equity implement exactly the original Chapter 14 allocations. -/
theorem dynamic_firms_chapter14_allocations {N K H F S : Type*}
    [Fintype N] [Fintype K] [Fintype H] [Fintype F] [Fintype S] [Nonempty H]
    (E : GeneralEquilibrium.Economy H F (Fintype.card (N × K)))
    (T : TimeAndUncertainty.EventTree N) (A : TimeAndUncertainty.Securities N S)
    (π : N → ℝ) (r : N → K → ℝ)
    (x : H → Fin (Fintype.card (N × K)) → ℝ)
    (z : F → Fin (Fintype.card (N × K)) → ℝ)
    (hp : A.predecessor = T.predecessor)
    (hA : π ∈ TimeAndUncertainty.PricingVectors (TimeAndUncertainty.transferSpace A))
    (hd : Module.finrank ℝ (TimeAndUncertainty.transferSpace A) = Fintype.card N - 1)
    (hr : ∀ n k, 0 ≤ r n k) (hX : ∀ h, E.consumption h = Set.Ici 0)
    (hu : ∀ h, GeneralEquilibrium.LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) :
    (∃ B finance consumerFinance stock,
      TimeAndUncertainty.ProductionEPPPE (contingentProductionEconomy E) T A B π r x z
        finance consumerFinance stock) ↔
    GeneralEquilibrium.WalrasianEquilibrium E
      (TimeAndUncertainty.relabelConsumption (fun n k => π n * r n k)) x z := by
  rw [TimeAndUncertainty.productionEPPPE_allocation_iff (contingentProductionEconomy E)
    T A π r x z hp hA hd hr hX hu h0]
  exact contingent_production_equilibrium_agrees E _ x z


/-- Chapter 11's indirect-utility recovery returns the original Chapter 10 figure utility. -/
theorem figure10_recovery_in_chapter11 (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ClassicDemandTheory.IndirectRecoveredUtility ClassicDemandTheory.FigureIndirect x =
      ExpenditureMinimization.FigureUtility x :=
  ClassicDemandTheory.figureIndirect_recovery hx

end Kreps.Compatibility
