/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.StandardAuctions

/-!
# The revelation principle for Bayesian Nash equilibria

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.2 (pp. 33-35).

* `Outcome ι`: a probability distribution over `{0, 1, …, N} × ℝ^N` (who gets the good, and the
  vector of transfers) with finite expected transfers.
* `IndirectMechanism ι S`: a game in which buyer `i` has the set `S i` of strategies and each
  strategy profile leads to an `Outcome`. The book gives no formal definition of a mechanism, and
  describes an extensive game whose terminal histories carry outcomes. `S i` is the set of the plans
  of action in this game. No structure on `S i` is needed.
* `MixedStrategies S Ω`: strategies `θ_i ↦ s_i` that may depend on a private randomisation device
  with values in `Ω i`. The devices and the types are independent.
* `IsBayesianEquilibrium`: no type of any buyer gains by another strategy; all randomised
  deviations are allowed.
* `proposition_3_1`: the revelation principle. `proposition_3_1_pure` is the version for pure
  strategies.
* `postedPrice`: the example of p. 33, a fixed price and a random choice among the buyers who accept
  it; `postedPrice_equilibrium`, `postedPrice_direct`.
* `claim_3_2_other_equilibria`: the direct mechanism can have an equilibrium that is not equivalent
  to any equilibrium of the original mechanism.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)
open Krishna.PrivateValues (winProb)

/-! ### Outcomes and mechanisms -/

/-- An outcome (Börgers, p. 33): a probability distribution over `{0, 1, …, N} × ℝ^N`. For `w`
in `{0, 1, …, N}`, `law w` is the distribution of the transfers on the event that `w` gets the good;
`none` stands for `0`, the seller keeps the good. The transfers have expectations. -/
structure Outcome (ι : Type*) [Fintype ι] where
  law : Option ι → Measure (ι → ℝ)
  total : ∑ w, law w Set.univ = 1
  integrable_pay : ∀ w i, Integrable (fun p => p i) (law w)

namespace Outcome

variable {ι : Type*} [Fintype ι]

/-- The probability that buyer `i` gets the good. -/
noncomputable def win (o : Outcome ι) (i : ι) : ℝ := (o.law (some i)).real Set.univ

/-- The expected transfer of buyer `i`. -/
noncomputable def pay (o : Outcome ι) (i : ι) : ℝ := ∑ w, ∫ p, p i ∂o.law w

theorem law_ne_top (o : Outcome ι) (w : Option ι) : o.law w Set.univ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← o.total]
  exact Finset.single_le_sum (f := fun w => o.law w Set.univ) (fun _ _ => bot_le)
    (Finset.mem_univ w)

/-- The probabilities that the buyers get the good and that nobody gets it add up to one. -/
theorem sum_win (o : Outcome ι) : (o.law none).real Set.univ + ∑ i, o.win i = 1 := by
  have h := congrArg ENNReal.toReal o.total
  rw [ENNReal.toReal_sum fun w _ => o.law_ne_top w, Fintype.sum_option] at h
  exact h

theorem win_mem (o : Outcome ι) : o.win ∈ saleAlloc ι :=
  ⟨fun _ => measureReal_nonneg, by
    have h : 0 ≤ (o.law none).real Set.univ := measureReal_nonneg
    linarith [o.sum_win]⟩

/-- The outcome in which `i` gets the good with probability `a i` and the transfers are `p`, a
function of who gets the good. -/
noncomputable def ofWinner {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (p : Option ι → ι → ℝ) :
    Outcome ι where
  law w := ENNReal.ofReal (w.elim (1 - ∑ i, a i) a) • Measure.dirac (p w)
  total := by
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => ha.1 i,
      ← ENNReal.ofReal_add (sub_nonneg.2 ha.2) (Finset.sum_nonneg fun i _ => ha.1 i)]
    simp
  integrable_pay w i := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem ofWinner_win {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (p : Option ι → ι → ℝ) (i : ι) :
    (ofWinner ha p).win i = a i := by
  simp [win, ofWinner, measureReal_def, ENNReal.toReal_ofReal (ha.1 i)]

theorem ofWinner_pay {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (p : Option ι → ι → ℝ) (i : ι) :
    (ofWinner ha p).pay i = (1 - ∑ j, a j) * p none i + ∑ j, a j * p (some j) i := by
  simp only [pay, ofWinner, integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, ENNReal.toReal_ofReal (sub_nonneg.2 ha.2)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.toReal_ofReal (ha.1 j)]

end Outcome

/-- A mechanism (Börgers, p. 33) in strategic form: buyer `i` chooses a strategy in `S i`, and a
profile of strategies leads to an outcome. Moves of nature are part of the outcome. -/
structure IndirectMechanism (ι : Type*) [Fintype ι] (S : ι → Type*) where
  outcome : (∀ i, S i) → Outcome ι

/-- Mixed strategies: type `x` of buyer `i` plays `play i x ω` when his private randomisation device
shows `ω`, which has the law `P i`. A pure strategy ignores `ω`. -/
structure MixedStrategies {ι : Type*} (S Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)] where
  P : ∀ i, Measure (Ω i)
  prob : ∀ i, IsProbabilityMeasure (P i)
  play : ∀ i, ℝ → Ω i → S i

variable {ι : Type*} [Fintype ι] {S Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The strategy profile that is played at the types `θ` and the realisations `ω`. -/
def MixedStrategies.profile (σ : MixedStrategies S Ω) (θ : ι → ℝ) (ω : ∀ i, Ω i) (i : ι) : S i :=
  σ.play i (θ i) (ω i)

/-- The joint law of the randomisation devices, which are independent. -/
noncomputable def MixedStrategies.devices (σ : MixedStrategies S Ω) : Measure (∀ i, Ω i) :=
  Measure.pi σ.P

theorem MixedStrategies.isProbabilityMeasure_devices (σ : MixedStrategies S Ω) :
    IsProbabilityMeasure σ.devices := by
  have := σ.prob
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi σ.P))

namespace IndirectMechanism

variable (Γ : IndirectMechanism ι S) (σ : MixedStrategies S Ω)

/-- The direct mechanism of the proof of Proposition 3.1 (Börgers, p. 35): at the reported types `θ`
the probabilities of getting the good and the expected transfers are those that result in `Γ` when
the types `θ` play `σ`. -/
noncomputable def direct : DirectMechanism ι where
  q θ i := ∫ ω, (Γ.outcome (σ.profile θ ω)).win i ∂σ.devices
  t θ i := ∫ ω, (Γ.outcome (σ.profile θ ω)).pay i ∂σ.devices

variable [DecidableEq ι]

/-- The payoff of type `x` of buyer `i` from the strategy `s` at the types `y` of the other buyers
and the realisations `ω`. -/
noncomputable def realisedPayoff (i : ι) (x : ℝ) (s : S i) (y : ι → ℝ) (ω : ∀ i, Ω i) : ℝ :=
  x * (Γ.outcome (Function.update (σ.profile y ω) i s)).win i -
    (Γ.outcome (Function.update (σ.profile y ω) i s)).pay i

/-- The expected payoff of type `x` of buyer `i` who plays the randomised strategy `δ` while the
others play `σ`. -/
noncomputable def payoff (D : ι → TypeDensity) (i : ι) (x : ℝ) (δ : Ω i → S i) : ℝ :=
  ∫ p, Γ.realisedPayoff σ i x (δ (p.2 i)) p.1 p.2 ∂(prior D).prod σ.devices

/-- The mixed strategies `σ` form a Bayesian Nash equilibrium: for no possible type of a buyer is
there a randomised strategy, among those whose expected payoff exists, that is better than `σ`. -/
def IsBayesianEquilibrium (D : ι → TypeDensity) : Prop :=
  ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ δ : Ω i → S i,
    Integrable (fun p : (ι → ℝ) × (∀ i, Ω i) => Γ.realisedPayoff σ i x (δ (p.2 i)) p.1 p.2)
      ((prior D).prod σ.devices) → Γ.payoff σ D i x δ ≤ Γ.payoff σ D i x (σ.play i x)

/-- The expectations used in Proposition 3.1 exist: the probabilities of getting the good and the
expected transfers are measurable functions of types and randomisations, and the transfers have
expectations, also conditional on the type of the paying buyer. -/
structure IsRegularPlay (D : ι → TypeDensity) : Prop where
  measurable_win : ∀ i, Measurable fun p : (ι → ℝ) × (∀ i, Ω i) =>
    (Γ.outcome (σ.profile p.1 p.2)).win i
  measurable_pay : ∀ i, Measurable fun p : (ι → ℝ) × (∀ i, Ω i) =>
    (Γ.outcome (σ.profile p.1 p.2)).pay i
  integrable_pay : ∀ i, Integrable (fun p : (ι → ℝ) × (∀ i, Ω i) =>
    (Γ.outcome (σ.profile p.1 p.2)).pay i) ((prior D).prod σ.devices)
  interim_pay : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, Integrable (fun p : (ι → ℝ) × (∀ i, Ω i) =>
    (Γ.outcome (σ.profile (Function.update p.1 i z) p.2)).pay i) ((prior D).prod σ.devices)

variable {Γ σ} {D : ι → TypeDensity}

omit [Fintype ι] in
/-- When buyer `i` reports `z` in the direct mechanism, `σ_i(z)` is played for him. -/
theorem profile_update (σ : MixedStrategies S Ω) (y : ι → ℝ) (ω : ∀ i, Ω i) (i : ι) (z : ℝ) :
    σ.profile (Function.update y i z) ω =
      Function.update (σ.profile y ω) i (σ.play i z (ω i)) := by
  funext j
  by_cases h : j = i
  · subst h; simp [MixedStrategies.profile]
  · simp [MixedStrategies.profile, h]

omit [DecidableEq ι] in
theorem win_abs_le (o : Outcome ι) (i : ι) : |o.win i| ≤ 1 := by
  have := saleAlloc_mem o.win_mem i
  rw [abs_of_nonneg this.1]; exact this.2

/-- The direct mechanism has values in `Δ`, and it is admissible. -/
theorem direct_isAdmissible (h : Γ.IsRegularPlay σ D) :
    (Γ.direct σ).IsAdmissible D ∧ ∀ θ, (Γ.direct σ).q θ ∈ saleAlloc ι := by
  have := σ.isProbabilityMeasure_devices
  have := isProbabilityMeasure_prior D
  have hw : ∀ θ i, Integrable (fun ω => (Γ.outcome (σ.profile θ ω)).win i) σ.devices :=
    fun θ i => Integrable.of_bound
      ((h.measurable_win i).comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => win_abs_le _ i)
  have ha : ∀ θ, (Γ.direct σ).q θ ∈ saleAlloc ι := fun θ => by
    refine ⟨fun i => integral_nonneg fun ω => (Outcome.win_mem _).1 i, ?_⟩
    change ∑ i, ∫ ω, (Γ.outcome (σ.profile θ ω)).win i ∂σ.devices ≤ 1
    rw [← integral_finsetSum _ fun i _ => hw θ i]
    have := integral_mono (integrable_finsetSum Finset.univ fun i _ => hw θ i)
      (integrable_const (1 : ℝ)) fun ω => (Outcome.win_mem (Γ.outcome (σ.profile θ ω))).2
    simpa using this
  refine ⟨⟨⟨fun i => ?_, fun i => ⟨1, fun θ _ => ?_⟩⟩, fun i => ?_, fun i => ?_,
    fun i z hz => ?_⟩, ha⟩
  · exact ((h.measurable_win i).stronglyMeasurable.integral_prod_right').measurable
  · have := saleAlloc_mem (ha θ) i
    rw [abs_of_nonneg this.1]; exact this.2
  · exact ((h.measurable_pay i).stronglyMeasurable.integral_prod_right').measurable
  · exact (h.integrable_pay i).integral_prod_left
  · exact (h.interim_pay i z hz).integral_prod_left

/-- The report `z` in the direct mechanism has the same expected payoff as the strategy `σ_i(z)` in
the mechanism `Γ`. -/
theorem direct_expectedUtility (h : Γ.IsRegularPlay σ D) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    Integrable (fun p : (ι → ℝ) × (∀ i, Ω i) =>
        Γ.realisedPayoff σ i x (σ.play i z (p.2 i)) p.1 p.2) ((prior D).prod σ.devices) ∧
      (Γ.direct σ).expectedUtility D i x z = Γ.payoff σ D i x (σ.play i z) := by
  have := σ.isProbabilityMeasure_devices
  have := isProbabilityMeasure_prior D
  have hm : Measurable fun p : (ι → ℝ) × (∀ i, Ω i) => (Function.update p.1 i z, p.2) :=
    ((BayesianExamples.measurable_replace i).comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd
  have h1 : Integrable (fun p : (ι → ℝ) × (∀ i, Ω i) =>
      (Γ.outcome (σ.profile (Function.update p.1 i z) p.2)).win i) ((prior D).prod σ.devices) :=
    Integrable.of_bound ((h.measurable_win i).comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun p => win_abs_le _ i)
  have h2 := h.interim_pay i z hz
  have h3 : (fun p : (ι → ℝ) × (∀ i, Ω i) =>
      Γ.realisedPayoff σ i x (σ.play i z (p.2 i)) p.1 p.2) = fun p =>
      x * (Γ.outcome (σ.profile (Function.update p.1 i z) p.2)).win i -
        (Γ.outcome (σ.profile (Function.update p.1 i z) p.2)).pay i := by
    funext p
    rw [realisedPayoff, profile_update]
  have h4 : Integrable (fun p : (ι → ℝ) × (∀ i, Ω i) =>
      x * (Γ.outcome (σ.profile (Function.update p.1 i z) p.2)).win i -
        (Γ.outcome (σ.profile (Function.update p.1 i z) p.2)).pay i)
      ((prior D).prod σ.devices) := (h1.const_mul x).sub h2
  refine ⟨h3 ▸ h4, ?_⟩
  rw [payoff, h3, integral_prod _ h4, DirectMechanism.expectedUtility]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with y h5 h6
  change x * ∫ ω, _ ∂σ.devices - ∫ ω, _ ∂σ.devices = _
  rw [← integral_const_mul]
  exact (integral_sub (h5.const_mul x) h6).symm

end IndirectMechanism

open IndirectMechanism in
/-- **Proposition 3.1 (Revelation Principle)** (Börgers, pp. 34-35). For every mechanism `Γ` and
every Bayesian Nash equilibrium `σ` of `Γ`, possibly in mixed strategies, there is a direct
mechanism `K` such that
(i) telling the truth is a Bayesian Nash equilibrium of `K`: `K` is incentive compatible, which is
the same as optimality of the truthful report for every type;
(ii) for every type vector `θ` every buyer gets the good with the same probability, nobody gets it
with the same probability, and the transfers are the expected transfers in `Γ` under `σ`.
Every type has the same expected utility in both equilibria, `K` is individually rational if `σ`
gives every type a nonnegative expected utility, and the expected revenue is the same. -/
theorem proposition_3_1 [DecidableEq ι] {Γ : IndirectMechanism ι S} {σ : MixedStrategies S Ω}
    {D : ι → TypeDensity} (hr : Γ.IsRegularPlay σ D) (h : Γ.IsBayesianEquilibrium σ D) :
    ∃ K : DirectMechanism ι, K.IsAdmissible D ∧ (∀ θ, K.q θ ∈ saleAlloc ι) ∧
      (K.IsIC D ∧ ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ z ∈ Set.Icc (D i).lo (D i).hi,
        K.expectedUtility D i x z ≤ K.expectedUtility D i x x) ∧
      (∀ θ i, K.q θ i = ∫ ω, (Γ.outcome (σ.profile θ ω)).win i ∂σ.devices) ∧
      (∀ θ, 1 - ∑ i, K.q θ i =
        ∫ ω, ((Γ.outcome (σ.profile θ ω)).law none).real Set.univ ∂σ.devices) ∧
      (∀ θ i, K.t θ i = ∫ ω, (Γ.outcome (σ.profile θ ω)).pay i ∂σ.devices) ∧
      (∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.U D i x = Γ.payoff σ D i x (σ.play i x)) ∧
      ((∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ Γ.payoff σ D i x (σ.play i x)) → K.IsIR D) ∧
      K.revenue D = ∑ i, ∫ p, (Γ.outcome (σ.profile p.1 p.2)).pay i ∂(prior D).prod σ.devices := by
  have := σ.isProbabilityMeasure_devices
  have := isProbabilityMeasure_prior D
  have hA := direct_isAdmissible hr
  have hU : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      (Γ.direct σ).U D i x = Γ.payoff σ D i x (σ.play i x) := fun i x hx => by
    rw [← (direct_expectedUtility hr i x hx).2, DirectMechanism.expectedUtility_eq hA.1 x hx]
    rfl
  have hE : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ z ∈ Set.Icc (D i).lo (D i).hi,
      (Γ.direct σ).expectedUtility D i x z ≤ (Γ.direct σ).expectedUtility D i x x :=
    fun i x hx z hz => by
      have h1 := direct_expectedUtility hr i x hz
      rw [h1.2, (direct_expectedUtility hr i x hx).2]
      exact h i x hx _ h1.1
  refine ⟨Γ.direct σ, hA.1, hA.2, ⟨(DirectMechanism.isIC_iff_equilibrium hA.1).2 hE, hE⟩,
    fun _ _ => rfl, fun θ => ?_, fun _ _ => rfl, hU,
    fun h0 => DirectMechanism.isIR_iff_forall.2 fun i x hx => (h0 i x hx).trans_eq (hU i x hx).symm,
    Finset.sum_congr rfl fun i _ => (integral_prod _ (hr.integrable_pay i)).symm⟩
  have hw : ∀ i, Integrable (fun ω => (Γ.outcome (σ.profile θ ω)).win i) σ.devices :=
    fun i => Integrable.of_bound
      ((hr.measurable_win i).comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => win_abs_le _ i)
  have h1 : ∀ ω, ((Γ.outcome (σ.profile θ ω)).law none).real Set.univ =
      1 - ∑ i, (Γ.outcome (σ.profile θ ω)).win i := fun ω => by
    linarith [(Γ.outcome (σ.profile θ ω)).sum_win]
  simp only [h1]
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ => hw i),
    integral_finsetSum _ fun i _ => hw i]
  simp [IndirectMechanism.direct]

/-- **Proposition 3.1 for pure strategies**, for the mechanisms of the project on Krishna,
Chapter 5. Only the existence of the expectations in the direct mechanism has to be assumed. -/
theorem proposition_3_1_pure [DecidableEq ι] {B : ι → Type*}
    {Γ : Krishna.MechanismDesign.Mechanism B} {D : ι → TypeDensity} {β : ∀ i, ℝ → B i}
    (h : Γ.IsEquilibrium (env D) β)
    (hA : (DirectMechanism.mk (fun θ => Γ.alloc fun j => β j (θ j))
      fun θ => Γ.pay fun j => β j (θ j)).IsAdmissible D) :
    ∃ K : DirectMechanism ι, K.IsIC D ∧
      (∀ θ, K.q θ = Γ.alloc (fun j => β j (θ j)) ∧ K.t θ = Γ.pay fun j => β j (θ j)) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.U D i x = Γ.interimPayoff (env D) β i x (β i x) := by
  obtain ⟨K, h1, h2, h3⟩ := Krishna.MechanismDesign.Mechanism.proposition_5_1 h
  have hK : (⟨K.Q, K.M⟩ : DirectMechanism ι) = DirectMechanism.mk
      (fun θ => Γ.alloc fun j => β j (θ j)) fun θ => Γ.pay fun j => β j (θ j) := by
    rw [DirectMechanism.mk.injEq]
    exact ⟨funext fun θ => (h2 θ).1, funext fun θ => (h2 θ).2⟩
  have hE : ∀ i x z, (⟨K.Q, K.M⟩ : DirectMechanism ι).expectedUtility D i x z =
      K.interimPayoff (env D) i x z := fun i x z =>
    integral_congr_ae (Eventually.of_forall fun y => by simp only [mul_comm x])
  refine ⟨⟨K.Q, K.M⟩, ?_, h2, fun i x hx => ?_⟩
  · refine (DirectMechanism.isIC_iff_equilibrium (hK ▸ hA)).2 fun i x hx z hz => ?_
    rw [hE, hE]
    exact h1 i x hx z hz
  · rw [← h3 i x]
    refine Eq.trans ?_ (hE i x x)
    rw [DirectMechanism.expectedUtility_eq (hK ▸ hA) x hx]
    rfl

/-! ### The example of p. 33: a fixed price -/

/-- Who gets the good if the buyers' answers are `s`: one of the buyers who accept, each with the
same probability. It is the rule of an auction with reserve price `1` in which to accept is to
bid `1`. -/
noncomputable def acceptors (s : ι → Bool) : ι → ℝ := winProb 1 fun j => if s j then 1 else 0

/-- Börgers, p. 33: the seller picks a price, asks each buyer whether he is willing to pay it, picks
at random one of the buyers who say yes, if any, and trades with him at the price. -/
noncomputable def postedPrice (ι : Type*) [Fintype ι] (price : ℝ) :
    IndirectMechanism ι fun _ => Bool where
  outcome s := Outcome.ofWinner (winProb_mem_saleAlloc 1 fun j => if s j then 1 else 0)
    fun w i => open Classical in if w = some i then price else 0

theorem postedPrice_win (price : ℝ) (s : ι → Bool) (i : ι) :
    ((postedPrice ι price).outcome s).win i = acceptors s i :=
  Outcome.ofWinner_win (winProb_mem_saleAlloc 1 fun j => if s j then 1 else 0) _ i

theorem postedPrice_pay (price : ℝ) (s : ι → Bool) (i : ι) :
    ((postedPrice ι price).outcome s).pay i = acceptors s i * price := by
  classical
  refine (Outcome.ofWinner_pay (winProb_mem_saleAlloc 1 fun j => if s j then 1 else 0) _
    i).trans ?_
  have h : ∀ j, j ≠ i → (if some j = some i then price else 0) = 0 := fun j hj =>
    ite_eq_right fun h => hj (Option.some.inj h)
  rw [Finset.sum_eq_single i (fun j _ hj => mul_eq_zero_of_right _ (h j hj)) (by simp)]
  simp [acceptors]

/-- A buyer who does not accept does not get the good. -/
theorem acceptors_eq_zero {s : ι → Bool} {i : ι} (h : s i = false) : acceptors s i = 0 :=
  Krishna.PrivateValues.winProb_of_lt_reserve (by simp [h])

theorem acceptors_nonneg (s : ι → Bool) (i : ι) : 0 ≤ acceptors s i :=
  Krishna.PrivateValues.winProb_nonneg _ _ _

/-- The strategies in the mechanism `postedPrice`: accept if the value is above the price, reject if
it is below, and toss a fair coin if it is equal to the price. -/
noncomputable def coinStrategies (ι : Type*) (price : ℝ) :
    MixedStrategies (ι := ι) (fun _ => Bool) fun _ => Bool where
  P _ := ProbabilityTheory.uniformOn Set.univ
  prob _ := ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  play _ x ω := if x = price then ω else decide (price < x)

/-- The mechanism `postedPrice` with the strategies `coinStrategies` satisfies the assumptions of
Proposition 3.1, for every price and all distributions of the types: the expectations exist, and the
strategies form a Bayesian Nash equilibrium with nonnegative payoffs. -/
theorem postedPrice_equilibrium [DecidableEq ι] (D : ι → TypeDensity) (price : ℝ) :
    (postedPrice ι price).IsRegularPlay (coinStrategies ι price) D ∧
      (postedPrice ι price).IsBayesianEquilibrium (coinStrategies ι price) D ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ (postedPrice ι price).payoff
        (coinStrategies ι price) D i x ((coinStrategies ι price).play i x) := by
  have := (coinStrategies ι price).isProbabilityMeasure_devices
  have := isProbabilityMeasure_prior D
  have hm1 : ∀ i, Measurable fun p : (ι → ℝ) × (ι → Bool) =>
      (coinStrategies ι price).profile p.1 p.2 i := fun i => by
    have h1 : Measurable fun p : (ι → ℝ) × (ι → Bool) => p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    refine Measurable.ite (measurableSet_eq_fun h1 measurable_const)
      ((measurable_pi_apply i).comp measurable_snd) ?_
    exact measurable_to_bool (by
      simpa [Set.preimage] using measurableSet_lt (measurable_const (a := price)) h1)
  have hm2 : ∀ i, Measurable fun s : ι → Bool => acceptors s i := fun i => measurable_of_finite _
  have hm3 : ∀ i, Measurable fun p : (ι → ℝ) × (ι → Bool) =>
      acceptors ((coinStrategies ι price).profile p.1 p.2) i := fun i =>
    (hm2 i).comp (measurable_pi_iff.2 hm1)
  have hb : ∀ s : ι → Bool, ∀ i, |acceptors s i * price| ≤ |price| := fun s i => by
    rw [abs_mul, abs_of_nonneg (acceptors_nonneg s i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Krishna.PrivateValues.winProb_le_one _ _ _)
  have hreal : ∀ i x (s : Bool) y ω,
      (postedPrice ι price).realisedPayoff (coinStrategies ι price) i x s y ω =
        acceptors (Function.update ((coinStrategies ι price).profile y ω) i s) i * (x - price) :=
    fun i x s y ω => by
      rw [IndirectMechanism.realisedPayoff, postedPrice_win, postedPrice_pay]; ring
  have hbest : ∀ i x (s : Bool) y ω,
      (postedPrice ι price).realisedPayoff (coinStrategies ι price) i x s y ω ≤
        (postedPrice ι price).realisedPayoff (coinStrategies ι price) i x
          ((coinStrategies ι price).play i x (ω i)) y ω ∧
      0 ≤ (postedPrice ι price).realisedPayoff (coinStrategies ι price) i x
          ((coinStrategies ι price).play i x (ω i)) y ω := fun i x s y ω => by
    rw [hreal, hreal]
    rcases lt_trichotomy x price with h | h | h
    · have h1 : (coinStrategies ι price).play i x (ω i) = false := by
        simp [coinStrategies, h.ne, h.le]
      rw [h1, acceptors_eq_zero (s := Function.update _ i false) (by simp), zero_mul]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (acceptors_nonneg _ _) (by linarith), le_rfl⟩
    · simp [h]
    · have h1 : (coinStrategies ι price).play i x (ω i) = true := by
        simp [coinStrategies, h.ne', h]
      rw [h1]
      refine ⟨?_, mul_nonneg (acceptors_nonneg _ _) (by linarith)⟩
      cases s
      · rw [acceptors_eq_zero (s := Function.update _ i false) (by simp), zero_mul]
        exact mul_nonneg (acceptors_nonneg _ _) (by linarith)
      · exact le_rfl
  have hreg : (postedPrice ι price).IsRegularPlay (coinStrategies ι price) D := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i z _ => ?_⟩
    · simpa only [postedPrice_win] using hm3 i
    · simpa only [postedPrice_pay] using (hm3 i).mul_const price
    · simp only [postedPrice_pay]
      exact Integrable.of_bound ((hm3 i).mul_const price).aestronglyMeasurable |price|
        (Eventually.of_forall fun p => hb _ i)
    · simp only [postedPrice_pay]
      have hm : Measurable fun p : (ι → ℝ) × (ι → Bool) => (Function.update p.1 i z, p.2) :=
        ((measurable_replace i).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd
      exact Integrable.of_bound (((hm3 i).mul_const price).comp hm).aestronglyMeasurable |price|
        (Eventually.of_forall fun p => hb _ i)
  refine ⟨hreg, fun i x hx δ hδ => ?_, fun i x hx => ?_⟩
  · exact integral_mono hδ (IndirectMechanism.direct_expectedUtility hreg i x hx).1
      fun p => (hbest i x (δ (p.2 i)) p.1 p.2).1
  · exact integral_nonneg fun p => (hbest i x true p.1 p.2).2

/-- Proposition 3.1 applied to the example of p. 33: a feasible auction gives every buyer, at all
types, the good with the same probability and the same expected transfer as `postedPrice`. -/
theorem postedPrice_direct [DecidableEq ι] (D : ι → TypeDensity) (price : ℝ) :
    ∃ K : DirectMechanism ι, IsFeasibleAuction D K ∧
      ∀ θ i, K.q θ i = ∫ ω, acceptors ((coinStrategies ι price).profile θ ω) i
          ∂(coinStrategies ι price).devices ∧ K.t θ i = K.q θ i * price := by
  obtain ⟨h1, h2, h3⟩ := postedPrice_equilibrium D price
  obtain ⟨K, hA, ha, hIC, hq, -, ht, -, hIR, -⟩ := proposition_3_1 h1 h2
  refine ⟨K, ⟨hA, fun θ _ => ha θ, hIC.1, hIR h3⟩, fun θ i => ⟨?_, ?_⟩⟩
  · rw [hq]; simp only [postedPrice_win]
  · rw [ht, hq]
    simp only [postedPrice_pay, postedPrice_win]
    exact integral_mul_const _ _

/-! ### Other equilibria of the direct mechanism -/

/-- A mechanism for two buyers in which the good is not sold. Buyer `1` answers `true` or `false`
at no cost. Buyer `0` chooses between a sure payment of `1/4` by the seller (`true`) and a bet,
which pays `1` if buyer `1` answers `false` and nothing otherwise. -/
noncomputable def betMechanism : Krishna.MechanismDesign.Mechanism fun _ : Fin 2 => Bool where
  alloc _ _ := 0
  pay s i := if i = 0 then (if s 0 then -(1 / 4) else if s 1 then 0 else -1) else 0

/-- The strategies for `betMechanism`: buyer `0` bets, and buyer `1` answers `true` iff his value is
at least `1/2`. -/
noncomputable def betStrategies (i : Fin 2) (x : ℝ) : Bool := if i = 0 then false else 1 / 2 ≤ x

/-- **The direct mechanism can have other equilibria** (Börgers, p. 35). `betStrategies` is a
Bayesian Nash equilibrium of `betMechanism` when values are uniform on `[0, 1]`. In every
equilibrium of `betMechanism` buyer `0` has an expected utility of at least `1/4`. In the direct
mechanism of Proposition 3.1 telling the truth is an equilibrium, but it is also an equilibrium that
both buyers always report the highest type, and there buyer `0` has utility `0`. So this equilibrium
is not equivalent to any equilibrium of the original mechanism. -/
theorem claim_3_2_other_equilibria :
    betMechanism.IsEquilibrium (env twoUniform) betStrategies ∧
      (∀ β : Fin 2 → ℝ → Bool, betMechanism.IsEquilibrium (env twoUniform) β →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          1 / 4 ≤ betMechanism.interimPayoff (env twoUniform) β 0 x (β 0 x)) ∧
      ∃ Γ' : Krishna.MechanismDesign.Mechanism fun _ : Fin 2 => ℝ,
        (Γ'.alloc = fun θ => betMechanism.alloc fun j => betStrategies j (θ j)) ∧
        (Γ'.pay = fun θ => betMechanism.pay fun j => betStrategies j (θ j)) ∧
        Γ'.IsEquilibrium (env twoUniform) (fun _ x => x) ∧
        Γ'.IsEquilibrium (env twoUniform) (fun _ _ => 1) ∧
        ∀ x, Γ'.interimPayoff (env twoUniform) (fun _ _ => 1) 0 x 1 = 0 := by
  have hP := isProbabilityMeasure_prior twoUniform
  have hP' : IsProbabilityMeasure (env twoUniform).prior := hP
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  -- the payoff of buyer 0 from the sure payment, whatever the other does
  have hsure : ∀ (β : Fin 2 → ℝ → Bool) x,
      betMechanism.interimPayoff (env twoUniform) β 0 x true = 1 / 4 := fun β x => by
    simp [Krishna.MechanismDesign.Mechanism.interimPayoff, betMechanism]
  -- buyer 1 always has payoff zero
  have hone : ∀ (β : Fin 2 → ℝ → Bool) x b,
      betMechanism.interimPayoff (env twoUniform) β 1 x b = 0 := fun β x b => by
    simp [Krishna.MechanismDesign.Mechanism.interimPayoff, betMechanism]
  have hbet : ∀ x, betMechanism.interimPayoff (env twoUniform) betStrategies 0 x false = 1 / 2 := by
    intro x
    have h1 : betMechanism.interimPayoff (env twoUniform) betStrategies 0 x false =
        ∫ y, {y : Fin 2 → ℝ | ∀ j, j ≠ 0 → y j < 1 / 2}.indicator (fun _ => (1 : ℝ)) y
          ∂prior twoUniform := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h2 : y ∈ {y : Fin 2 → ℝ | ∀ j, j ≠ 0 → y j < 1 / 2} ↔ y 1 < 1 / 2 := by
        simp [Fin.forall_fin_two]
      by_cases h : y 1 < 1 / 2
      · have h3 : ¬(1 / 2 : ℝ) ≤ y 1 := not_le.2 h
        rw [Set.indicator_of_mem (h2.2 h)]
        simp only [betMechanism, betStrategies, Function.update_self, Function.update_of_ne h10,
          h10, h3, ↓reduceIte, decide_false, Bool.false_eq_true]
        norm_num
      · rw [Set.indicator_of_notMem (mt h2.1 h)]
        simp only [betMechanism, betStrategies, Function.update_self, Function.update_of_ne h10,
          h10, not_lt.1 h, ↓reduceIte, decide_true, Bool.false_eq_true]
        norm_num
    rw [h1, integral_indicator_const _ (measurableSet_rivals 0 _), prior_rivals, smul_eq_mul,
      mul_one]
    exact (rivalsCdf_symmetric (ι := Fin 2) MWG.MechanismDesign.uniform01 0 (1 / 2)).trans (by
      rw [MWG.MechanismDesign.uniform01_cdf ⟨by norm_num, by norm_num⟩]; norm_num)
  refine ⟨fun i x _ b => ?_, fun β hβ x hx => ?_, ⟨fun θ => betMechanism.alloc fun j =>
    betStrategies j (θ j), fun θ => betMechanism.pay fun j => betStrategies j (θ j)⟩, rfl, rfl,
    fun i x _ b => ?_, fun i x _ b => ?_, fun x => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      change _ ≤ betMechanism.interimPayoff (env twoUniform) betStrategies 0 x false
      rw [hbet]
      cases b
      · rw [hbet]
      · rw [hsure]; norm_num
    · obtain rfl : i = 1 := by omega
      rw [hone, hone]
  · rw [← hsure β x]
    exact hβ 0 x hx true
  · by_cases hi : i = 0
    · subst hi
      refine le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
      simp [betMechanism, betStrategies]
    · obtain rfl : i = 1 := by omega
      simp [Krishna.MechanismDesign.Mechanism.interimPayoff, betMechanism]
  · by_cases hi : i = 0
    · subst hi
      refine le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
      simp [betMechanism, betStrategies]
    · obtain rfl : i = 1 := by omega
      simp [Krishna.MechanismDesign.Mechanism.interimPayoff, betMechanism]
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have h3 : (2⁻¹ : ℝ) ≤ 1 := by norm_num
    simp [betMechanism, betStrategies, h3]

end Borgers.BayesianExamples
