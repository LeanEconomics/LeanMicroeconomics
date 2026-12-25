/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGMechanismDesign.LinearBIC
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The compromise problem

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 8.4 (pp. 151-152), the model
of Börgers and Postl.

Two agents choose among `a`, `b`, `c`. Agent 1 has utility 1 from `a`, `θ₁` from the compromise `b`
and 0 from `c`; agent 2 has utility 1 from `c`, `θ₂` from `b` and 0 from `a`. The types are
independent with a common density that is positive on `[0, 1]`.

* `CompromiseTypes` (the density), `CompromiseMechanism` (probabilities `qa, qb, qc` that depend on
  the two reports), `utilityOne`, `utilityTwo` (interim expected utility of a type and a report),
  `IsBIC`.
* `claim_8_4_welfare`, `claim_8_4_efficient`: the sum of utilities is `1 + (θ₁ + θ₂ - 1) qb`; a
  lottery maximises it exactly if `qb = 1` when `θ₁ + θ₂ > 1` and `qb = 0` when `θ₁ + θ₂ < 1`. The
  split of the rest between `a` and `c` does not matter.
* `claim_8_4_first_best`: a mechanism maximises expected welfare exactly if it picks the compromise
  when `θ₁ + θ₂ ≥ 1` and not otherwise, up to probability zero.
* `claim_8_4_public_good`: the equivalence with a public goods model with liquidity constraints.
* `thresholdMechanism_isBIC`: an incentive-compatible mechanism that is not constant.
-/

namespace Borgers.VotingInterdependence

open MeasureTheory

/-- The distribution of a type in the compromise problem (Börgers, p. 151): a density that is
positive on `[0, 1]`. -/
structure CompromiseTypes where
  /-- The density. -/
  density : ℝ → ℝ
  measurable_density : Measurable density
  density_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < density θ
  integral_density : ∫ θ in Set.Icc (0 : ℝ) 1, density θ = 1

/-- The probability law of a type. -/
noncomputable def CompromiseTypes.law (F : CompromiseTypes) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity fun θ => ENNReal.ofReal (F.density θ)

/-- The uniform distribution. -/
noncomputable def uniformTypes : CompromiseTypes where
  density := fun _ => 1
  measurable_density := measurable_const
  density_pos := fun _ _ => one_pos
  integral_density := by simp

variable (F : CompromiseTypes)

theorem CompromiseTypes.isProbabilityMeasure : IsProbabilityMeasure F.law := by
  refine ⟨?_⟩
  have hint : Integrable F.density (volume.restrict (Set.Icc 0 1)) := by
    by_contra h
    have := F.integral_density
    rw [integral_undef h] at this
    exact zero_ne_one this
  have h0 : 0 ≤ᵐ[volume.restrict (Set.Icc 0 1)] F.density :=
    (ae_restrict_mem measurableSet_Icc).mono fun θ hθ => (F.density_pos θ hθ).le
  rw [CompromiseTypes.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint h0, F.integral_density, ENNReal.ofReal_one]

theorem CompromiseTypes.law_ac_restrict : F.law ≪ volume.restrict (Set.Icc 0 1) :=
  withDensity_absolutelyContinuous _ _

theorem CompromiseTypes.law_ac : F.law ≪ volume :=
  F.law_ac_restrict.trans Measure.restrict_le_self.absolutelyContinuous

/-- Types lie in `[0, 1]`. -/
theorem CompromiseTypes.ae_mem : ∀ᵐ θ ∂F.law, θ ∈ Set.Icc (0 : ℝ) 1 :=
  F.law_ac_restrict.ae_le (ae_restrict_mem measurableSet_Icc)

/-- Sets of types of probability zero are Lebesgue null sets in `[0, 1]`. -/
theorem CompromiseTypes.restrict_ac : volume.restrict (Set.Icc 0 1) ≪ F.law := by
  refine withDensity_absolutelyContinuous'
    (F.measurable_density.ennreal_ofReal).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  exact (ENNReal.ofReal_pos.2 (F.density_pos θ hθ)).ne'

/-- Single types have probability zero. -/
theorem CompromiseTypes.law_singleton (x : ℝ) : F.law {x} = 0 :=
  F.law_ac Real.volume_singleton

/-- Intervals in `[0, 1]` have positive probability. -/
theorem CompromiseTypes.law_Ioo_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    0 < F.law (Set.Ioo x y) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := F.restrict_ac h
  have hsub : Set.Ioo x y ⊆ Set.Icc 0 1 := fun z hz => ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hsub,
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- A direct mechanism of the compromise problem (Börgers, p. 151): for all reports in `[0, 1]`, the
probabilities of the three alternatives. -/
structure CompromiseMechanism where
  /-- The probability of agent 1's favourite. -/
  qa : ℝ → ℝ → ℝ
  /-- The probability of the compromise. -/
  qb : ℝ → ℝ → ℝ
  /-- The probability of agent 2's favourite. -/
  qc : ℝ → ℝ → ℝ
  measurable_qa : Measurable (Function.uncurry qa)
  measurable_qb : Measurable (Function.uncurry qb)
  measurable_qc : Measurable (Function.uncurry qc)
  qa_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ qa x y
  qb_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ qb x y
  qc_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ qc x y
  sum_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, qa x y + qb x y + qc x y = 1

/-- Exchange the roles of the two agents and of their favourites. -/
def CompromiseMechanism.swap (M : CompromiseMechanism) : CompromiseMechanism where
  qa := fun x y => M.qc y x
  qb := fun x y => M.qb y x
  qc := fun x y => M.qa y x
  measurable_qa := M.measurable_qc.comp measurable_swap
  measurable_qb := M.measurable_qb.comp measurable_swap
  measurable_qc := M.measurable_qa.comp measurable_swap
  qa_nonneg := fun x hx y hy => M.qc_nonneg y hy x hx
  qb_nonneg := fun x hx y hy => M.qb_nonneg y hy x hx
  qc_nonneg := fun x hx y hy => M.qa_nonneg y hy x hx
  sum_one := fun x hx y hy => by have := M.sum_one y hy x hx; linarith

/-- The interim expected utility of agent 1 with type `θ` and report `r`, if agent 2 is
truthful. -/
noncomputable def utilityOne (M : CompromiseMechanism) (θ r : ℝ) : ℝ :=
  ∫ s, (M.qa r s + θ * M.qb r s) ∂F.law

/-- The interim expected utility of agent 2 with type `θ` and report `r`, if agent 1 is
truthful. -/
noncomputable def utilityTwo (M : CompromiseMechanism) (θ r : ℝ) : ℝ :=
  ∫ s, (M.qc s r + θ * M.qb s r) ∂F.law

/-- Bayesian incentive compatibility in the compromise problem (Börgers, p. 151). -/
def IsBIC (M : CompromiseMechanism) : Prop :=
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, utilityOne F M θ r ≤ utilityOne F M θ θ) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, utilityTwo F M θ r ≤ utilityTwo F M θ θ

theorem utilityOne_swap (M : CompromiseMechanism) (θ r : ℝ) :
    utilityOne F M.swap θ r = utilityTwo F M θ r := rfl

/-- The first-best probability of the compromise (Börgers, p. 152): 1 if `θ₁ + θ₂ ≥ 1`, otherwise
0. -/
noncomputable def firstBestB (x y : ℝ) : ℝ := if 1 ≤ x + y then 1 else 0

theorem firstBestB_comm (x y : ℝ) : firstBestB x y = firstBestB y x := by
  rw [firstBestB, firstBestB, add_comm]

theorem firstBestB_mem (x y : ℝ) : 0 ≤ firstBestB x y ∧ firstBestB x y ≤ 1 := by
  unfold firstBestB
  split_ifs <;> norm_num

theorem measurable_firstBestB : Measurable (Function.uncurry firstBestB) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    measurable_const measurable_const

/-- **Welfare** (Börgers, p. 152). For probabilities that add up to one, the sum of the two
agents' utilities is `1 + (θ₁ + θ₂ - 1) qb`: 1 from `a` and from `c`, and `θ₁ + θ₂` from the
compromise. -/
theorem claim_8_4_welfare {x y qa qb qc : ℝ} (h : qa + qb + qc = 1) :
    (qa + x * qb) + (qc + y * qb) = 1 + (x + y - 1) * qb := by
  linear_combination h

/-- **Efficiency** (Börgers, p. 152). A lottery maximises the sum of utilities if and only if the
compromise has probability 1 when `θ₁ + θ₂ > 1` and probability 0 when `θ₁ + θ₂ < 1`. -/
theorem claim_8_4_efficient {x y qa qb qc : ℝ} (ha : 0 ≤ qa) (hb : 0 ≤ qb) (hc : 0 ≤ qc)
    (h : qa + qb + qc = 1) :
    (∀ qa' qb' qc' : ℝ, 0 ≤ qa' → 0 ≤ qb' → 0 ≤ qc' → qa' + qb' + qc' = 1 →
      (qa' + x * qb') + (qc' + y * qb') ≤ (qa + x * qb) + (qc + y * qb)) ↔
      (1 < x + y → qb = 1) ∧ (x + y < 1 → qb = 0) := by
  constructor
  · intro hmax
    have h1 := hmax 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    have h2 := hmax 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
    rw [claim_8_4_welfare h] at h1 h2
    constructor <;> intro hxy <;> apply le_antisymm <;> nlinarith
  · rintro ⟨h1, h2⟩ qa' qb' qc' ha' hb' hc' h'
    rw [claim_8_4_welfare h, claim_8_4_welfare h']
    rcases lt_trichotomy (x + y) 1 with hxy | hxy | hxy
    · rw [h2 hxy]; nlinarith
    · simp [hxy]
    · rw [h1 hxy]; nlinarith

/-- **The compromise as a public good** (Börgers, p. 152). Start from the lottery that gives `a` the
probability `α` and `c` the probability `1 - α`. A lottery `(qa, qb, qc)` corresponds to a quantity
`qb` of the public good, produced at cost `qb`, and contributions `t₁ = α - qa` and
`t₂ = 1 - α - qc`. The probabilities are feasible exactly if the contributions pay for the public
good and are at most `α` and `1 - α` (the liquidity constraints), and the utilities are
quasi-linear in the contributions. -/
theorem claim_8_4_public_good (α qa qb qc t₁ t₂ : ℝ) (h₁ : t₁ = α - qa) (h₂ : t₂ = 1 - α - qc) :
    ((0 ≤ qa ∧ 0 ≤ qb ∧ 0 ≤ qc ∧ qa + qb + qc = 1) ↔
      (0 ≤ qb ∧ t₁ + t₂ = qb ∧ t₁ ≤ α ∧ t₂ ≤ 1 - α)) ∧
    (∀ θ, qa + θ * qb = α + (θ * qb - t₁)) ∧ ∀ θ, qc + θ * qb = 1 - α + (θ * qb - t₂) := by
  subst h₁ h₂
  refine ⟨⟨fun h => ⟨h.2.1, ?_, ?_, ?_⟩, fun h => ⟨?_, h.1, ?_, ?_⟩⟩, fun θ => ?_, fun θ => ?_⟩
  all_goals first | linarith [h.1, h.2.2.1, h.2.2.2] | ring

/-- Both types lie in `[0, 1]`. -/
theorem CompromiseTypes.ae_mem_prod :
    ∀ᵐ p ∂F.law.prod F.law, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have := F.isProbabilityMeasure
  exact (Measure.quasiMeasurePreserving_fst.ae F.ae_mem).and
    (Measure.quasiMeasurePreserving_snd.ae F.ae_mem)

/-- A measurable function of the types that is bounded on `[0, 1]²` is integrable. -/
theorem CompromiseTypes.integrable_prod {g : ℝ × ℝ → ℝ} (hg : Measurable g) (C : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g (x, y)| ≤ C) :
    Integrable g (F.law.prod F.law) := by
  have := F.isProbabilityMeasure
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [F.ae_mem_prod] with p hp
  exact h p.1 hp.1 p.2 hp.2

/-- A measurable function of one type that is bounded on `[0, 1]` is integrable. -/
theorem CompromiseTypes.integrable_law {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C) : Integrable g F.law := by
  have := F.isProbabilityMeasure
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [F.ae_mem] with x hx
  exact h x hx

theorem CompromiseMechanism.le_one (M : CompromiseMechanism) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    M.qa x y ≤ 1 ∧ M.qb x y ≤ 1 ∧ M.qc x y ≤ 1 := by
  have h1 := M.qa_nonneg x hx y hy
  have h2 := M.qb_nonneg x hx y hy
  have h3 := M.qc_nonneg x hx y hy
  have h4 := M.sum_one x hx y hy
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem CompromiseMechanism.integrable_qa (M : CompromiseMechanism) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun s => M.qa r s) F.law :=
  F.integrable_law (M.measurable_qa.comp measurable_prodMk_left) 1 fun s hs =>
    abs_le.2 ⟨by linarith [M.qa_nonneg r hr s hs], (M.le_one hr hs).1⟩

theorem CompromiseMechanism.integrable_qb (M : CompromiseMechanism) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun s => M.qb r s) F.law :=
  F.integrable_law (M.measurable_qb.comp measurable_prodMk_left) 1 fun s hs =>
    abs_le.2 ⟨by linarith [M.qb_nonneg r hr s hs], (M.le_one hr hs).2.1⟩

theorem utilityOne_eq (M : CompromiseMechanism) {θ r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    utilityOne F M θ r = θ * (∫ s, M.qb r s ∂F.law) + ∫ s, M.qa r s ∂F.law := by
  unfold utilityOne
  rw [integral_add (M.integrable_qa F hr) ((M.integrable_qb F hr).const_mul θ),
    integral_const_mul, add_comm]

/-- The sum of the agents' expected utilities under truth telling, when `(θ₁, θ₂)` is drawn. -/
noncomputable def expectedWelfare (M : CompromiseMechanism) : ℝ :=
  ∫ θ, utilityOne F M θ θ ∂F.law + ∫ θ, utilityTwo F M θ θ ∂F.law

theorem integrable_welfareOne (M : CompromiseMechanism) :
    Integrable (fun p : ℝ × ℝ => M.qa p.1 p.2 + p.1 * M.qb p.1 p.2) (F.law.prod F.law) := by
  refine F.integrable_prod (M.measurable_qa.add (measurable_fst.mul M.measurable_qb)) 1
    fun x hx y hy => abs_le.2 ⟨?_, ?_⟩
  · have h1 := M.qa_nonneg x hx y hy
    have h2 := mul_nonneg hx.1 (M.qb_nonneg x hx y hy)
    dsimp only; linarith
  · have h1 := M.sum_one x hx y hy
    have h2 := M.qc_nonneg x hx y hy
    have h3 := mul_le_mul_of_nonneg_right hx.2 (M.qb_nonneg x hx y hy)
    dsimp only; linarith

theorem integrable_welfareTwo (M : CompromiseMechanism) :
    Integrable (fun p : ℝ × ℝ => M.qc p.1 p.2 + p.2 * M.qb p.1 p.2) (F.law.prod F.law) := by
  have := F.isProbabilityMeasure
  exact (integrable_welfareOne F M.swap).swap

theorem integral_utilityOne (M : CompromiseMechanism) : ∫ θ, utilityOne F M θ θ ∂F.law =
    ∫ p : ℝ × ℝ, (M.qa p.1 p.2 + p.1 * M.qb p.1 p.2) ∂F.law.prod F.law := by
  have := F.isProbabilityMeasure
  exact (integral_prod _ (integrable_welfareOne F M)).symm

theorem integral_utilityTwo (M : CompromiseMechanism) : ∫ θ, utilityTwo F M θ θ ∂F.law =
    ∫ p : ℝ × ℝ, (M.qc p.1 p.2 + p.2 * M.qb p.1 p.2) ∂F.law.prod F.law := by
  have := F.isProbabilityMeasure
  exact (integral_prod_symm _ (integrable_welfareTwo F M)).symm

/-- Expected welfare is the expected value of `1 + (θ₁ + θ₂ - 1) qb`. -/
theorem expectedWelfare_eq (M : CompromiseMechanism) : expectedWelfare F M =
    ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * M.qb p.1 p.2) ∂F.law.prod F.law := by
  rw [expectedWelfare, integral_utilityOne, integral_utilityTwo,
    ← integral_add (integrable_welfareOne F M) (integrable_welfareTwo F M)]
  refine integral_congr_ae ?_
  filter_upwards [F.ae_mem_prod] with p hp
  exact claim_8_4_welfare (M.sum_one _ hp.1 _ hp.2)

/-- The types add up to exactly 1 with probability zero. -/
theorem CompromiseTypes.ae_sum_ne_one : ∀ᵐ p ∂F.law.prod F.law, p.1 + p.2 ≠ 1 := by
  have := F.isProbabilityMeasure
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 1} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have h : F.law.prod F.law {p : ℝ × ℝ | p.1 + p.2 = 1} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x => ?_
    refine measure_mono_null (fun y hy => ?_) (F.law_singleton (1 - x))
    have : x + y = 1 := hy
    exact Set.mem_singleton_iff.2 (by linarith)
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- The first-best value of expected welfare. -/
noncomputable def firstBestWelfare : ℝ :=
  ∫ p : ℝ × ℝ, (1 + (p.1 + p.2 - 1) * firstBestB p.1 p.2) ∂F.law.prod F.law

theorem firstBest_gap {x y q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ (x + y - 1) * firstBestB x y - (x + y - 1) * q ∧
      (x + y ≠ 1 → (x + y - 1) * firstBestB x y - (x + y - 1) * q = 0 → q = firstBestB x y) := by
  unfold firstBestB
  split_ifs with h
  · refine ⟨by nlinarith, fun hne he => ?_⟩
    have : (x + y - 1) * (1 - q) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by linarith) hne
    · linarith
  · push Not at h
    refine ⟨by nlinarith, fun hne he => ?_⟩
    have : (x + y - 1) * q = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by linarith) hne
    · exact h'

/-- **The first best** (Börgers, p. 152). No mechanism has a higher expected sum of utilities than
`firstBestWelfare`, and a mechanism attains it if and only if, with probability one, it picks the
compromise with probability 1 when `θ₁ + θ₂ ≥ 1` and with probability 0 otherwise. -/
theorem claim_8_4_first_best (M : CompromiseMechanism) :
    expectedWelfare F M ≤ firstBestWelfare F ∧
      (expectedWelfare F M = firstBestWelfare F ↔
        ∀ᵐ p ∂F.law.prod F.law, M.qb p.1 p.2 = firstBestB p.1 p.2) := by
  have hbound : ∀ q : ℝ → ℝ → ℝ, Measurable (Function.uncurry q) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q x y ∧ q x y ≤ 1) →
      Integrable (fun p : ℝ × ℝ => 1 + (p.1 + p.2 - 1) * q p.1 p.2) (F.law.prod F.law) := by
    intro q hq h
    refine F.integrable_prod (measurable_const.add
      (((measurable_fst.add measurable_snd).sub measurable_const).mul hq)) 2
      fun x hx y hy => abs_le.2 ⟨?_, ?_⟩
    · have := h x hx y hy
      dsimp only; nlinarith [hx.1, hx.2, hy.1, hy.2, mul_nonneg hx.1 this.1, mul_nonneg hy.1 this.1]
    · have := h x hx y hy
      have h1 := mul_le_mul_of_nonneg_right hx.2 this.1
      have h2 := mul_le_mul_of_nonneg_right hy.2 this.1
      dsimp only; nlinarith
  have hM := hbound M.qb M.measurable_qb fun x hx y hy =>
    ⟨M.qb_nonneg x hx y hy, (M.le_one hx hy).2.1⟩
  have hF := hbound firstBestB measurable_firstBestB fun x _ y _ => firstBestB_mem x y
  have hgap : ∀ᵐ p ∂F.law.prod F.law, 0 ≤ (p.1 + p.2 - 1) * firstBestB p.1 p.2 -
      (p.1 + p.2 - 1) * M.qb p.1 p.2 := by
    filter_upwards [F.ae_mem_prod] with p hp
    exact (firstBest_gap (M.qb_nonneg _ hp.1 _ hp.2) (M.le_one hp.1 hp.2).2.1).1
  have hle : ∀ᵐ p ∂F.law.prod F.law, 1 + (p.1 + p.2 - 1) * M.qb p.1 p.2 ≤
      1 + (p.1 + p.2 - 1) * firstBestB p.1 p.2 := hgap.mono fun p hp => by linarith
  rw [expectedWelfare_eq, firstBestWelfare]
  refine ⟨integral_mono_ae hM hF hle, ?_⟩
  rw [integral_eq_iff_of_ae_le hM hF hle]
  constructor
  · intro h
    filter_upwards [h, F.ae_mem_prod, F.ae_sum_ne_one] with p h1 h2 h3
    exact (firstBest_gap (M.qb_nonneg _ h2.1 _ h2.2) (M.le_one h2.1 h2.2).2.1).2 h3 (by linarith)
  · intro h
    filter_upwards [h] with p hp
    rw [hp]

/-- The rule that picks the compromise if both agents have types of at least 1/2, and otherwise `a`
or `c` with equal probability. -/
noncomputable def thresholdMechanism : CompromiseMechanism where
  qa := fun x y => if 1 / 2 ≤ x ∧ 1 / 2 ≤ y then 0 else 1 / 2
  qb := fun x y => if 1 / 2 ≤ x ∧ 1 / 2 ≤ y then 1 else 0
  qc := fun x y => if 1 / 2 ≤ x ∧ 1 / 2 ≤ y then 0 else 1 / 2
  measurable_qa := Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const
  measurable_qb := Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const
  measurable_qc := Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) measurable_const measurable_const
  qa_nonneg := fun x _ y _ => by split_ifs <;> norm_num
  qb_nonneg := fun x _ y _ => by split_ifs <;> norm_num
  qc_nonneg := fun x _ y _ => by split_ifs <;> norm_num
  sum_one := fun x _ y _ => by split_ifs <;> norm_num

/-- There are Bayesian incentive-compatible mechanisms that pick the compromise for some types and
not for others, for every distribution of types. -/
theorem thresholdMechanism_isBIC : IsBIC F thresholdMechanism := by
  have := F.isProbabilityMeasure
  have key : ∀ θ r : ℝ, utilityOne F thresholdMechanism θ r ≤
      utilityOne F thresholdMechanism θ θ := by
    intro θ r
    have hi : ∀ r, Integrable (fun s => thresholdMechanism.qa r s + θ * thresholdMechanism.qb r s)
        F.law := fun r => by
      refine Integrable.of_bound (((thresholdMechanism.measurable_qa.comp
        measurable_prodMk_left).add ((thresholdMechanism.measurable_qb.comp
        measurable_prodMk_left).const_mul θ)).aestronglyMeasurable) (1 + |θ|)
        (Filter.Eventually.of_forall fun s => ?_)
      simp only [thresholdMechanism, Real.norm_eq_abs]
      split_ifs
      · simp only [zero_add, mul_one]; linarith [abs_nonneg θ]
      · simp only [mul_zero, add_zero]; rw [abs_of_pos] <;> linarith [abs_nonneg θ]
    refine integral_mono (hi r) (hi θ) fun s => ?_
    simp only [thresholdMechanism]
    by_cases h1 : 1 / 2 ≤ r <;> by_cases h2 : 1 / 2 ≤ θ <;> by_cases h3 : 1 / 2 ≤ s <;>
      simp only [h1, h2, h3, and_true, and_false, ↓reduceIte] <;> linarith
  refine ⟨fun θ _ r _ => key θ r, fun θ _ r _ => ?_⟩
  have e : thresholdMechanism.swap = thresholdMechanism := by
    simp only [CompromiseMechanism.swap, thresholdMechanism, and_comm]
  rw [← utilityOne_swap, ← utilityOne_swap, e]
  exact key θ r

end Borgers.VotingInterdependence
