import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import StrzaleckiBayesianChoice.Blackwell
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import StrzaleckiBayesianChoice.Experiments
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import StrzaleckiBayesianChoice.Obedience
import Mathlib.Basic.ENNReal.BigOperators
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/


/-!
# Distributions over posteriors as Borel measures

Strzalecki, *Stochastic Choice Theory*, Section 6.2 (pp. 85-88). In Chapter 6 a cost function is
defined on all of `Δ(Δ(S))`. Here `S` is a finite set of states, `Δ(S)` is `beliefSet S` of the
Chapter 5 project, and `Law S` is the space of all Borel probability measures on it, with the weak
topology; it is compact.

* `expect μ φ` is `∫ φ(q) μ(dq)` and `barycenter μ` is the prior `p_μ = ∫ q μ(dq)`.
* `finMix w hw ν` is the mixture of finitely many laws, `pointLaw q` is no information at the
  belief `q`, and `experimentLaw p β` is the law `p ⊕ β` for finitely many messages.
* `MoreInformative` is the Blackwell order in the form of Theorem A.6.4 (2)(iii); for finite support
  it is the order of the Chapter 5 project.
* `exists_discretization`: every law is approximated by laws with finite support that are less
  informative and have the same mean. This carries results from finite support to all laws.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice

variable {S : Type*} [Fintype S]

/-! ### Laws and integrals -/

theorem isCompact_beliefSet (S : Type*) [Fintype S] : IsCompact (beliefSet S) := by
  have h1 : IsClosed (beliefSet S) := by
    have h2 : beliefSet S = (⋂ s, {q : S → ℝ | 0 ≤ q s}) ∩ {q | ∑ s, q s = 1} := by
      ext q
      simp [beliefSet]
    rw [h2]
    exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
      (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)
  refine (isCompact_univ_pi fun _ : S => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    h1 fun q hq s _ => ⟨hq.1 s, beliefSet_le_one hq s⟩

theorem compactSpace_beliefSet (S : Type*) [Fintype S] : CompactSpace (beliefSet S) :=
  isCompact_iff_compactSpace.1 (isCompact_beliefSet S)

/-- The space `Δ(Δ(S))` of **distributions over posteriors** (Strzalecki, p. 85): all Borel
probability measures on the simplex `Δ(S)`. -/
abbrev Law (S : Type*) [Fintype S] := ProbabilityMeasure (beliefSet S)

theorem compactSpace_law (S : Type*) [Fintype S] : CompactSpace (Law S) := by
  have := compactSpace_beliefSet S
  infer_instance

/-- The integral `∫ φ(q) μ(dq)`. -/
noncomputable def expect (μ : Law S) (φ : (S → ℝ) → ℝ) : ℝ :=
  ∫ q : beliefSet S, φ q ∂(μ : Measure (beliefSet S))

/-- The mean `p_μ = ∫ q μ(dq)` of a distribution over posteriors (Strzalecki, p. 87). -/
noncomputable def barycenter (μ : Law S) (s : S) : ℝ := expect μ fun q => q s

theorem continuous_restrict {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    Continuous fun q : beliefSet S => φ q := continuousOn_iff_continuous_domRestrict.1 h

theorem integrable_law (μ : Law S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    Integrable (fun q : beliefSet S => φ q) (μ : Measure (beliefSet S)) := by
  have := compactSpace_beliefSet S
  exact (continuous_restrict h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem continuousOn_coord (s : S) : ContinuousOn (fun q : S → ℝ => q s) (beliefSet S) :=
  (continuous_apply s).continuousOn

theorem expect_congr (μ : Law S) {φ ψ : (S → ℝ) → ℝ} (h : ∀ q ∈ beliefSet S, φ q = ψ q) :
    expect μ φ = expect μ ψ :=
  integral_congr_ae (Eventually.of_forall fun q => h q q.2)

theorem expect_const (μ : Law S) (a : ℝ) : expect μ (fun _ => a) = a := by
  simp [expect]

theorem expect_add (μ : Law S) {φ ψ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (h' : ContinuousOn ψ (beliefSet S)) :
    expect μ (fun q => φ q + ψ q) = expect μ φ + expect μ ψ :=
  integral_add (integrable_law μ h) (integrable_law μ h')

theorem expect_sub (μ : Law S) {φ ψ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (h' : ContinuousOn ψ (beliefSet S)) :
    expect μ (fun q => φ q - ψ q) = expect μ φ - expect μ ψ :=
  integral_sub (integrable_law μ h) (integrable_law μ h')

theorem expect_const_mul (μ : Law S) (a : ℝ) (φ : (S → ℝ) → ℝ) :
    expect μ (fun q => a * φ q) = a * expect μ φ := integral_const_mul a _

theorem expect_neg (μ : Law S) (φ : (S → ℝ) → ℝ) :
    expect μ (fun q => -φ q) = -expect μ φ := integral_neg _

theorem expect_sum (μ : Law S) {ι : Type*} (T : Finset ι) {φ : ι → (S → ℝ) → ℝ}
    (h : ∀ i ∈ T, ContinuousOn (φ i) (beliefSet S)) :
    expect μ (fun q => ∑ i ∈ T, φ i q) = ∑ i ∈ T, expect μ (φ i) :=
  integral_finsetSum _ fun i hi => integrable_law μ (h i hi)

theorem expect_mono (μ : Law S) {φ ψ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (h' : ContinuousOn ψ (beliefSet S)) (hle : ∀ q ∈ beliefSet S, φ q ≤ ψ q) :
    expect μ φ ≤ expect μ ψ :=
  integral_mono (integrable_law μ h) (integrable_law μ h') fun q => hle q q.2

/-- The expectation of an affine function is its value at the mean. -/
theorem expect_linear (μ : Law S) (a : S → ℝ) :
    expect μ (fun q => ∑ s, q s * a s) = ∑ s, barycenter μ s * a s := by
  rw [expect_sum μ _ (φ := fun s q => q s * a s) fun s _ =>
    (continuousOn_coord s).mul continuousOn_const]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [barycenter, mul_comm, ← expect_const_mul]
  exact expect_congr μ fun q _ => mul_comm _ _

/-- The mean of a distribution over posteriors is a belief. -/
theorem barycenter_mem (μ : Law S) : barycenter μ ∈ beliefSet S := by
  refine ⟨fun s => integral_nonneg fun q => q.2.1 s, ?_⟩
  have h := expect_linear μ fun _ => 1
  simp only [mul_one] at h
  rw [← h, expect_congr μ (ψ := fun _ => 1) fun q hq => hq.2, expect_const]

/-- **Jensen's inequality**: information raises the expectation of a convex function. -/
theorem map_barycenter_le (μ : Law S) {φ : (S → ℝ) → ℝ} (h : ConvexOn ℝ (beliefSet S) φ)
    (h' : ContinuousOn φ (beliefSet S)) : φ (barycenter μ) ≤ expect μ φ := by
  have h1 : Integrable (fun q : beliefSet S => (q : S → ℝ)) (μ : Measure (beliefSet S)) :=
    Integrable.of_eval fun s => integrable_law μ (continuousOn_coord s)
  have h2 := h.map_integral_le (μ := (μ : Measure (beliefSet S)))
    (f := fun q : beliefSet S => (q : S → ℝ)) h' (isCompact_beliefSet S).isClosed
    (Eventually.of_forall fun q => q.2) h1 (integrable_law μ h')
  have h3 : ∫ q : beliefSet S, (q : S → ℝ) ∂(μ : Measure (beliefSet S)) = barycenter μ := by
    funext s
    exact eval_integral (fun s => integrable_law μ (continuousOn_coord s)) s
  rwa [h3] at h2

/-- Every continuous function on `Δ(S)` extends to a function on `S → ℝ` of the kind that is used
here. -/
theorem exists_extension {f : beliefSet S → ℝ} (h : Continuous f) :
    ∃ φ : (S → ℝ) → ℝ, ContinuousOn φ (beliefSet S) ∧ ∀ q : beliefSet S, φ q = f q := by
  classical
  let φ : (S → ℝ) → ℝ := fun q => if hq : q ∈ beliefSet S then f ⟨q, hq⟩ else 0
  have h1 : ∀ q : beliefSet S, φ q = f q := fun q => dite_eq_left q.2
  refine ⟨φ, continuousOn_iff_continuous_domRestrict.2 ?_, h1⟩
  exact h.congr fun q => (h1 q).symm

/-- A law is determined by the integrals of the continuous functions. -/
theorem law_ext {μ ν : Law S}
    (h : ∀ φ : (S → ℝ) → ℝ, ContinuousOn φ (beliefSet S) → expect μ φ = expect ν φ) : μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective
    (ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_)
  obtain ⟨φ, h1, h2⟩ := exists_extension f.continuous
  have h3 := h φ h1
  simp only [expect, h2] at h3
  exact h3

/-- Weak convergence of laws in terms of the integrals. -/
theorem tendsto_law_iff {ι : Type*} {F : Filter ι} {ν : ι → Law S} {μ : Law S} :
    Tendsto ν F (𝓝 μ) ↔ ∀ φ : (S → ℝ) → ℝ, ContinuousOn φ (beliefSet S) →
      Tendsto (fun i => expect (ν i) φ) F (𝓝 (expect μ φ)) := by
  have := compactSpace_beliefSet S
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h φ hφ
    exact h (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_restrict hφ⟩)
  · intro h f
    obtain ⟨φ, h1, h2⟩ := exists_extension f.continuous
    have h3 := h φ h1
    simp only [expect, h2] at h3
    exact h3

/-- The integral of a continuous function is a continuous function of the law. -/
theorem continuous_expect {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    Continuous fun μ : Law S => expect μ φ :=
  continuous_iff_continuousAt.2 fun _ => tendsto_law_iff.1 tendsto_id φ h

theorem continuous_barycenter : Continuous (barycenter (S := S)) :=
  continuous_pi fun s => continuous_expect (continuousOn_coord s)

/-! ### Mixtures and point masses -/

/-- The law that is certain that the belief does not move from `q`: **no information**. -/
noncomputable def pointLaw (q : beliefSet S) : Law S := ⟨Measure.dirac q, inferInstance⟩

/-- The **mixture** of finitely many laws `ν i` with weights `w`. -/
noncomputable def finMix {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : w ∈ beliefSet ι)
    (ν : ι → Law S) : Law S :=
  ⟨∑ i, ENNReal.ofReal (w i) • (ν i : Measure (beliefSet S)), ⟨by
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw.1 i, hw.2, ENNReal.ofReal_one]⟩⟩

theorem expect_pointLaw (q : beliefSet S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (pointLaw q) φ = φ q :=
  integral_dirac' (fun q : beliefSet S => φ q) q (continuous_restrict h).stronglyMeasurable

theorem expect_finMix {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ beliefSet ι)
    (ν : ι → Law S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (finMix w hw ν) φ = ∑ i, w i * expect (ν i) φ := by
  have h1 : expect (finMix w hw ν) φ = ∑ i, ∫ q : beliefSet S, φ q
      ∂(ENNReal.ofReal (w i) • (ν i : Measure (beliefSet S))) :=
    integral_finsetSum_measure fun i _ =>
      (integrable_law (ν i) h).smul_measure ENNReal.ofReal_ne_top
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.1 i), smul_eq_mul, expect]

theorem barycenter_pointLaw (q : beliefSet S) : barycenter (pointLaw q) = q :=
  funext fun s => expect_pointLaw q (continuousOn_coord s)

theorem barycenter_finMix {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ beliefSet ι)
    (ν : ι → Law S) (s : S) : barycenter (finMix w hw ν) s = ∑ i, w i * barycenter (ν i) s :=
  expect_finMix hw ν (continuousOn_coord s)

/-- The law with finite support that has the belief `q i` with probability `w i`. -/
noncomputable def finiteBeliefLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : w ∈ beliefSet ι)
    (q : ι → beliefSet S) : Law S := finMix w hw fun i => pointLaw (q i)

theorem expect_finiteBeliefLaw {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ beliefSet ι)
    (q : ι → beliefSet S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (finiteBeliefLaw w hw q) φ = ∑ i, w i * φ (q i) := by
  rw [finiteBeliefLaw, expect_finMix hw _ h]
  exact Finset.sum_congr rfl fun i _ => by rw [expect_pointLaw _ h]

theorem messageProb_eq {M : Type*} (p : S → ℝ) (β : S → M → ℝ) (m : M) :
    messageProb p β m = ∑ s, p s * β s m := rfl

theorem posterior_eq_div {M : Type*} {p : S → ℝ} {β : S → M → ℝ} {m : M}
    (h : messageProb p β m ≠ 0) (s : S) :
    posterior p β m s = p s * β s m / messageProb p β m := ite_eq_right h

theorem messageProb_mem {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : messageProb (p : S → ℝ) β ∈ beliefSet M :=
  ⟨fun m => messageProb_nonneg p.2.1 fun s => (hβ s).1 m, sum_messageProb p.2 hβ⟩

/-- The posterior after a message as a point of `Δ(S)`. -/
noncomputable def posteriorPoint {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) (m : M) : beliefSet S :=
  ⟨posterior (p : S → ℝ) β m, posterior_mem p.2 fun s => (hβ s).1 m⟩

/-- The law `p ⊕ β` of the posterior (Strzalecki, p. 85) for the prior `p` and an experiment `β`
with finitely many messages, as a Borel measure. -/
noncomputable def experimentLaw {M : Type*} [Fintype M] (p : beliefSet S) (β : S → M → ℝ)
    (hβ : IsExperiment β) : Law S :=
  finiteBeliefLaw (messageProb (p : S → ℝ) β) (messageProb_mem p hβ) (posteriorPoint p hβ)

theorem expect_experimentLaw {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (experimentLaw p β hβ) φ =
      ∑ m, messageProb (p : S → ℝ) β m * φ (posterior (p : S → ℝ) β m) :=
  expect_finiteBeliefLaw _ _ h

/-- `experimentLaw` is the law `inducedLaw` of the Chapter 5 project. -/
theorem expect_experimentLaw_eq {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (experimentLaw p β hβ) φ = lawIntegral (inducedLaw (p : S → ℝ) β) φ :=
  (expect_experimentLaw p hβ h).trans (lawIntegral_inducedLaw _ β φ).symm

/-- **The martingale property** `p_{p ⊕ β} = p` (Strzalecki, p. 85). -/
theorem barycenter_experimentLaw {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : barycenter (experimentLaw p β hβ) = p := by
  rw [← claim_5_1_martingale p.2 hβ]
  exact funext fun s => expect_experimentLaw_eq p hβ (continuousOn_coord s)

/-- Laws of finite support with nonnegative weights are continuous in weights and beliefs. -/
theorem tendsto_finiteBeliefLaw {ι κ : Type*} [Fintype ι] {F : Filter κ} {w : κ → ι → ℝ}
    {hw : ∀ k, w k ∈ beliefSet ι} {q : κ → ι → beliefSet S} {w₀ : ι → ℝ} {hw₀ : w₀ ∈ beliefSet ι}
    {q₀ : ι → beliefSet S} (h : ∀ i, Tendsto (fun k => w k i) F (𝓝 (w₀ i)))
    (h' : ∀ i, Tendsto (fun k => q k i) F (𝓝 (q₀ i))) :
    Tendsto (fun k => finiteBeliefLaw (w k) (hw k) (q k)) F (𝓝 (finiteBeliefLaw w₀ hw₀ q₀)) := by
  refine tendsto_law_iff.2 fun φ hφ => ?_
  simp only [expect_finiteBeliefLaw _ _ hφ]
  exact tendsto_finsetSum _ fun i _ => (h i).mul
    (((continuous_restrict hφ).tendsto _).comp (h' i))

/-- For two states: the belief that gives the probability `t` to the state `1`. -/
noncomputable def binaryBelief (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : beliefSet (Fin 2) :=
  ⟨![1 - t, t], by
    refine ⟨fun s => ?_, by simp⟩
    fin_cases s
    · simpa using h1
    · simpa using h0⟩

/-! ### The Blackwell order on laws -/

/-- **The Blackwell order on distributions over posteriors** (Theorem A.6.4 (2)(iii), Strzalecki,
p. 173): `μ` is more informative than `ν` if `∫ φ dμ ≥ ∫ φ dν` for every convex and continuous
function `φ` on `Δ(S)`. -/
def MoreInformative (μ ν : Law S) : Prop :=
  ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
    expect ν φ ≤ expect μ φ

theorem MoreInformative.refl (μ : Law S) : MoreInformative μ μ := fun _ _ _ => le_rfl

theorem MoreInformative.trans {μ ν κ : Law S} (h : MoreInformative μ ν)
    (h' : MoreInformative ν κ) : MoreInformative μ κ := fun φ hφ hc =>
  (h' φ hφ hc).trans (h φ hφ hc)

theorem convexOn_coord (s : S) : ConvexOn ℝ (beliefSet S) fun q : S → ℝ => q s :=
  ⟨convex_beliefSet S, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩

theorem convexOn_neg_coord (s : S) : ConvexOn ℝ (beliefSet S) fun q : S → ℝ => -q s := by
  refine ⟨convex_beliefSet S, fun q _ r _ a b _ _ _ => le_of_eq ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Laws that are comparable in the Blackwell order have the same mean. -/
theorem MoreInformative.barycenter_eq {μ ν : Law S} (h : MoreInformative μ ν) :
    barycenter μ = barycenter ν := by
  funext s
  refine le_antisymm ?_ (h _ (convexOn_coord s) (continuousOn_coord s))
  have h1 := h _ (convexOn_neg_coord s) (continuousOn_coord s).neg
  rw [expect_neg, expect_neg] at h1
  exact neg_le_neg_iff.1 h1

/-- No information is the least informative law with a given mean. -/
theorem moreInformative_pointLaw (μ : Law S) {q : beliefSet S} (h : barycenter μ = q) :
    MoreInformative μ (pointLaw q) := fun φ hφ hc => by
  rw [expect_pointLaw q hc, ← h]
  exact map_barycenter_le μ hφ hc

/-- For experiments with finitely many messages the order is the one of the Chapter 5 project: a
dilation (Definition A.6.2). -/
theorem moreInformative_iff_isDilation {M M' : Type*} [Fintype M] [Fintype M'] (p : beliefSet S)
    {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ} (hβ' : IsExperiment β') :
    MoreInformative (experimentLaw p β hβ) (experimentLaw p β' hβ') ↔
      IsDilation (inducedLaw (p : S → ℝ) β) (inducedLaw (p : S → ℝ) β') := by
  have h1 := (theorem_A_6_4_2 (isBeliefLaw_inducedLaw p.2 hβ)
    (isBeliefLaw_inducedLaw p.2 hβ')).out 1 3
  refine Iff.trans ?_ h1.symm
  refine forall_congr' fun φ => imp_congr_right fun _ => forall_congr' fun hc => ?_
  rw [expect_experimentLaw_eq p hβ hc, expect_experimentLaw_eq p hβ' hc]

/-- A garbling gives a less informative law. -/
theorem moreInformative_of_isGarbling {M M' : Type*} [Fintype M] [Fintype M'] (p : beliefSet S)
    {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ} (hβ' : IsExperiment β')
    (h : IsGarbling β' β) :
    MoreInformative (experimentLaw p β hβ) (experimentLaw p β' hβ') :=
  (moreInformative_iff_isDilation p hβ hβ').2 (h.isDilation hβ hβ' p.2)

/-- **Full information** at the prior `p`: the law that has the vertex `s` with probability
`p s`. -/
noncomputable def fullLaw (p : beliefSet S) : Law S :=
  finiteBeliefLaw (p : S → ℝ) p.2 fun s => ⟨certainty s, certainty_mem s⟩

theorem expect_fullLaw (p : beliefSet S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (fullLaw p) φ = ∑ s, (p : S → ℝ) s * φ (certainty s) := expect_finiteBeliefLaw _ _ h

theorem sum_smul_certainty (p : S → ℝ) : ∑ s, p s • certainty s = p := by
  classical
  funext s
  simp [Finset.sum_apply, certainty]

theorem barycenter_fullLaw (p : beliefSet S) : barycenter (fullLaw p) = p := by
  classical
  funext s
  rw [barycenter, expect_fullLaw p (continuousOn_coord s)]
  simp [certainty]

/-- A convex function on the simplex is at most the linear interpolation of its values at the
vertices. -/
theorem convexOn_le_vertices {φ : (S → ℝ) → ℝ} (h : ConvexOn ℝ (beliefSet S) φ) {q : S → ℝ}
    (hq : q ∈ beliefSet S) : φ q ≤ ∑ s, q s * φ (certainty s) := by
  have h1 := h.map_sum_le (t := Finset.univ) (w := q) (p := fun s => certainty s)
    (fun s _ => hq.1 s) hq.2 fun s _ => certainty_mem s
  rwa [sum_smul_certainty] at h1

/-- Full information is the most informative law with a given mean. -/
theorem moreInformative_fullLaw (μ : Law S) {p : beliefSet S} (h : barycenter μ = p) :
    MoreInformative (fullLaw p) μ := fun φ hφ hc => by
  rw [expect_fullLaw p hc, ← h, ← expect_linear μ fun s => φ (certainty s)]
  exact expect_mono μ hc (continuousOn_finsetSum _ fun s _ => (continuousOn_coord s).mul
    continuousOn_const) fun q hq => convexOn_le_vertices hφ hq

/-- The law of full information is a continuous function of the prior. -/
theorem continuous_fullLaw : Continuous (fullLaw (S := S)) :=
  continuous_iff_continuousAt.2 fun p => tendsto_finiteBeliefLaw
    (fun s => ((continuous_apply s).comp continuous_subtype_val).tendsto p)
    fun _ => tendsto_const_nhds

/-! ### Approximation by laws with finite support -/

/-- **Discretisation.** For every law `μ` and every `δ > 0` there is a law with finite support that
is less informative than `μ`, and so has the same mean, and that is close to `μ`: the integral of a
function that varies by at most `ε` over distances of at most `δ` changes by at most `ε`. -/
theorem exists_discretization (μ : Law S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (q : Fin n → beliefSet S),
      MoreInformative μ (finiteBeliefLaw w hw q) ∧
        ∀ φ : (S → ℝ) → ℝ, ContinuousOn φ (beliefSet S) → ∀ ε : ℝ,
          (∀ q ∈ beliefSet S, ∀ r ∈ beliefSet S, dist q r ≤ δ → |φ q - φ r| ≤ ε) →
            |expect μ φ - expect (finiteBeliefLaw w hw q) φ| ≤ ε := by
  classical
  have hcomp := compactSpace_beliefSet S
  set m : Measure (beliefSet S) := (μ : Measure (beliefSet S)) with hm
  have hne : Nonempty (beliefSet S) := μ.nonempty
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := beliefSet S))
    (half_pos hδ)
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := hne
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
    exact ⟨y, hy⟩
  obtain ⟨e, he⟩ := ht.countable.exists_eq_range htne
  obtain ⟨N, hN⟩ : ∃ N, ∀ y ∈ t, ∃ k ≤ N, e k = y := by
    have h1 : ∀ y ∈ t, ∃ k, e k = y := fun y hy => by
      rw [he] at hy
      exact hy
    choose! k hk using h1
    refine ⟨ht.toFinset.sup k, fun y hy => ⟨k y, ?_, hk y hy⟩⟩
    exact Finset.le_sup (f := k) (ht.mem_toFinset.2 hy)
  let f := SimpleFunc.nearestPtInd e N
  have hf : ∀ x, dist x (e (f x)) ≤ δ / 2 := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
    obtain ⟨k, hk, rfl⟩ := hN y hy
    have h1 := SimpleFunc.edist_nearestPt_le e x hk
    rw [edist_dist, edist_dist] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h1
    rw [dist_comm] at h2
    refine h2.trans ?_
    rw [dist_comm]
    exact (Metric.mem_ball.1 hxy).le
  let P : Fin (N + 1) → Set (beliefSet S) := fun i => f ⁻¹' {(i : ℕ)}
  have hP : ∀ i, MeasurableSet (P i) := fun i => f.measurableSet_fiber _
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => hij (Fin.ext ?_)
    exact (Set.mem_singleton_iff.1 hx).symm.trans (Set.mem_singleton_iff.1 hx')
  have hunion : ⋃ i, P i = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    exact ⟨⟨f x, Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le e N x)⟩, rfl⟩
  have hsum : ∀ φ : (S → ℝ) → ℝ, ContinuousOn φ (beliefSet S) →
      expect μ φ = ∑ i, ∫ x in P i, φ x ∂m := by
    intro φ hφ
    rw [← integral_iUnion_fintype hP hdisj fun i => (integrable_law μ hφ).integrableOn, hunion,
      Measure.restrict_univ, expect]
  let w : Fin (N + 1) → ℝ := fun i => m.real (P i)
  have hw : w ∈ beliefSet (Fin (N + 1)) := by
    refine ⟨fun i => measureReal_nonneg, ?_⟩
    have h1 := hsum (fun _ => 1) continuousOn_const
    rw [expect_const] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by simp [w]
  have hint : ∀ i, IntegrableOn (fun x : beliefSet S => (x : S → ℝ)) (P i) m := fun i =>
    (Integrable.of_eval fun s => integrable_law μ (continuousOn_coord s)).integrableOn
  have hcl := (isCompact_beliefSet S).isClosed
  let q : Fin (N + 1) → beliefSet S := fun i => if h : m (P i) = 0 then e i else
    ⟨⨍ x in P i, (x : S → ℝ) ∂m, (convex_beliefSet S).set_average_mem hcl h (measure_ne_top _ _)
      (Eventually.of_forall fun x => x.2) (hint i)⟩
  have hq : ∀ i, m (P i) ≠ 0 → (q i : S → ℝ) = ⨍ x in P i, (x : S → ℝ) ∂m := fun i h => by
    simp only [q, dite_eq_right h]
  have hball : ∀ i, m (P i) ≠ 0 → dist (q i : S → ℝ) (e i) ≤ δ / 2 := by
    intro i h
    rw [hq i h]
    refine Metric.mem_closedBall.1 ((convex_closedBall (e i : S → ℝ) (δ / 2)).set_average_mem
      Metric.isClosed_closedBall h (measure_ne_top _ _) ?_ (hint i))
    refine (ae_restrict_mem (hP i)).mono fun x hx => Metric.mem_closedBall.2 ?_
    have h1 := hf x
    rw [Set.mem_singleton_iff.1 hx] at h1
    exact h1
  have hzero : ∀ i, m (P i) = 0 → w i = 0 := fun i h => by simp [w, measureReal_def, h]
  refine ⟨N + 1, w, hw, q, fun φ hφ hc => ?_, fun φ hφ ε hε => ?_⟩
  · rw [hsum φ hc, expect_finiteBeliefLaw hw q hc]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m (P i) = 0
    · rw [hzero i h, zero_mul, Measure.restrict_eq_zero.2 h, integral_zero_measure]
    · have h1 := hφ.map_set_average_le hc hcl h (measure_ne_top _ _)
        (Eventually.of_forall fun x : beliefSet S => x.2) (hint i)
        (integrable_law μ hc).integrableOn
      rw [← hq i h, setAverage_eq, smul_eq_mul] at h1
      have h2 : 0 < m.real (P i) := ENNReal.toReal_pos h (measure_ne_top _ _)
      rwa [inv_mul_eq_div, le_div_iff₀ h2, mul_comm] at h1
  · rw [hsum φ hφ, expect_finiteBeliefLaw hw q hφ, ← Finset.sum_sub_distrib]
    calc |∑ i, (∫ x in P i, φ x ∂m - w i * φ (q i))|
        ≤ ∑ i, |∫ x in P i, φ x ∂m - w i * φ (q i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i * ε := Finset.sum_le_sum fun i _ => ?_
      _ = ε := by rw [← Finset.sum_mul, hw.2, one_mul]
    by_cases h : m (P i) = 0
    · rw [hzero i h, zero_mul, zero_mul, Measure.restrict_eq_zero.2 h, integral_zero_measure,
        sub_zero, abs_zero]
    · have h1 : w i * φ (q i) = ∫ _ in P i, φ (q i) ∂m := by simp [w]
      rw [h1, ← integral_sub (integrable_law μ hφ).integrableOn (integrable_const _),
        ← Real.norm_eq_abs, mul_comm]
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx => ?_
      rw [Real.norm_eq_abs]
      refine hε x x.2 (q i) (q i).2 ?_
      have h2 := hf x
      rw [Set.mem_singleton_iff.1 hx] at h2
      have h3 := hball i h
      rw [dist_comm] at h3
      calc dist (x : S → ℝ) (q i) ≤ dist (x : S → ℝ) (e i) + dist (e i : S → ℝ) (q i) :=
            dist_triangle _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add h2 h3
        _ = δ := add_halves δ

/-- **Every law is the weak limit of less informative laws with finite support and the same
mean.** -/
theorem exists_finite_approximation (μ : Law S) :
    ∃ (n : ℕ → ℕ) (w : ∀ k, Fin (n k) → ℝ) (hw : ∀ k, w k ∈ beliefSet (Fin (n k)))
      (q : ∀ k, Fin (n k) → beliefSet S),
        (∀ k, MoreInformative μ (finiteBeliefLaw (w k) (hw k) (q k))) ∧
          Tendsto (fun k => finiteBeliefLaw (w k) (hw k) (q k)) atTop (𝓝 μ) := by
  choose n w hw q h1 h2 using fun k : ℕ =>
    exists_discretization μ (δ := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨n, w, hw, q, h1, tendsto_law_iff.2 fun φ hφ => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_beliefSet S).uniformContinuousOn_of_continuous hφ) (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_comm, Real.dist_eq]
  refine (h2 k φ hφ (ε / 2) fun q hq r hr hqr => ?_).trans_lt (half_lt_self hε)
  have h4 := h3 q hq r hr (hqr.trans_lt (lt_of_le_of_lt (Nat.one_div_le_one_div hk) hK))
  rw [Real.dist_eq] at h4
  exact h4.le

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Costs of information and the problem of the agent

Strzalecki, *Stochastic Choice Theory*, Sections 6.1 and 6.2 (pp. 83-88): the cost form and the
constraint form of the problem of an agent who chooses information, the value of information,
cost functions `c : Δ(Δ(S)) → [0, ∞]`, Definition 6.3, the maximization problem (6.3) and passive
learning as a special case.

* `netValue V x = V - x` is a payoff minus a cost that may be infinite, so values are extended real
  numbers. `IsOptimalLaw c v A hA p μ` says that `μ` solves (6.3): it has the mean `p` and no law
  with this mean gives more.
* The two properties that the book assumes throughout, that more information is more costly and
  that no information is free, are `BlackwellMonotone` and `Normalized`. That they are without loss
  of generality is `claim_6_2_monotone_wlog` and `claim_6_2_normalized_wlog`.
* Prior independence is stated for experiments with finitely many messages.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

/-! ### A value minus a cost -/

/-- The payoff `V` minus the cost `x`, which may be infinite. -/
noncomputable def netValue (V : ℝ) (x : ℝ≥0∞) : EReal := (V : EReal) - (x : EReal)

theorem netValue_top (V : ℝ) : netValue V ⊤ = ⊥ := by simp [netValue]

theorem netValue_of_ne_top (V : ℝ) {x : ℝ≥0∞} (h : x ≠ ⊤) :
    netValue V x = ((V - x.toReal : ℝ) : EReal) := by
  rw [netValue, EReal.coe_sub, EReal.coe_ennreal_toReal h]

theorem netValue_zero (V : ℝ) : netValue V 0 = (V : EReal) := by simp [netValue]

theorem netValue_eq_bot_iff {V : ℝ} {x : ℝ≥0∞} : netValue V x = ⊥ ↔ x = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, netValue_top]⟩
  by_contra hx
  rw [netValue_of_ne_top V hx] at h
  exact EReal.coe_ne_bot _ h

theorem netValue_le_coe_iff {V t : ℝ} {x : ℝ≥0∞} :
    netValue V x ≤ (t : EReal) ↔ ENNReal.ofReal (V - t) ≤ x := by
  by_cases hx : x = ⊤
  · simp [hx, netValue_top]
  · rw [netValue_of_ne_top V hx, EReal.coe_le_coe_iff, ENNReal.ofReal_le_iff_le_toReal hx]
    exact sub_le_comm

theorem netValue_anti {V : ℝ} {x y : ℝ≥0∞} (h : x ≤ y) : netValue V y ≤ netValue V x :=
  EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem netValue_mono {V W : ℝ} {x : ℝ≥0∞} (h : V ≤ W) : netValue V x ≤ netValue W x :=
  EReal.sub_le_sub (EReal.coe_le_coe_iff.2 h) le_rfl

/-- Comparison of net values with finite costs. -/
theorem netValue_le_netValue_iff {V W : ℝ} {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    netValue V x ≤ netValue W y ↔ V - x.toReal ≤ W - y.toReal := by
  rw [netValue_of_ne_top V hx, netValue_of_ne_top W hy, EReal.coe_le_coe_iff]

/-! ### Costs and constraints (Section 6.1) -/

variable {I : Type*}

open Classical in
/-- The cost that expresses the constraint that information must be in `E` (Strzalecki, p. 85):
zero on `E` and infinite otherwise. -/
noncomputable def constraintCost (E : Set I) (i : I) : ℝ≥0∞ := if i ∈ E then 0 else ⊤

/-- **The constraint form is a special case of the cost form** (Strzalecki, p. 85): for every
decision problem `V` and every nonempty set `E` the maximizers of `V(i) - c(i)`, with the cost of
the constraint `E`, are the maximizers of `V` on `E`. -/
theorem claim_6_1_constraint_form (V : I → ℝ) {E : Set I} (hE : E.Nonempty) (i : I) :
    (∀ j, netValue (V j) (constraintCost E j) ≤ netValue (V i) (constraintCost E i)) ↔
      i ∈ E ∧ ∀ j ∈ E, V j ≤ V i := by
  have h1 : ∀ j ∈ E, netValue (V j) (constraintCost E j) = (V j : EReal) := fun j hj => by
    rw [constraintCost, ite_eq_left hj, netValue_zero]
  have h2 : ∀ j ∉ E, netValue (V j) (constraintCost E j) = ⊥ := fun j hj => by
    rw [constraintCost, ite_eq_right hj, netValue_top]
  constructor
  · intro h
    have hi : i ∈ E := by
      by_contra hi
      obtain ⟨j, hj⟩ := hE
      have h3 := h j
      rw [h1 j hj, h2 i hi, le_bot_iff] at h3
      exact EReal.coe_ne_bot _ h3
    refine ⟨hi, fun j hj => ?_⟩
    have h3 := h j
    rwa [h1 j hj, h1 i hi, EReal.coe_le_coe_iff] at h3
  · rintro ⟨hi, h⟩ j
    by_cases hj : j ∈ E
    · rw [h1 j hj, h1 i hi, EReal.coe_le_coe_iff]
      exact h j hj
    · rw [h2 j hj]
      exact bot_le

/-- For a fixed decision problem the cost form is a constraint form as well (Strzalecki, p. 85): the
maximizers of `V(i) - c(i)` are the maximizers of `V` on the set of information that is not more
costly than the maximizer. -/
theorem claim_6_1_cost_as_constraint {V : I → ℝ} {c : I → ℝ≥0∞} {i : I} (hi : c i ≠ ⊤)
    (h : ∀ j, netValue (V j) (c j) ≤ netValue (V i) (c i)) :
    i ∈ {j | c j ≤ c i} ∧ ∀ j ∈ {j | c j ≤ c i}, V j ≤ V i := by
  refine ⟨by simp, fun j hj => ?_⟩
  have h1 := h j
  rw [netValue_le_netValue_iff (ne_top_of_le_ne_top hi hj) hi] at h1
  have h2 := ENNReal.toReal_mono hi hj
  linarith

/-- **Scaling up the payoffs does not change behavior in the constraint form** (Strzalecki,
p. 85). -/
theorem claim_6_1_scale_invariance (V : I → ℝ) (E : Set I) {a : ℝ} (ha : 0 < a) (b : ℝ) (i : I) :
    (i ∈ E ∧ ∀ j ∈ E, a * V j + b ≤ a * V i + b) ↔ i ∈ E ∧ ∀ j ∈ E, V j ≤ V i :=
  and_congr_right fun _ => forall₂_congr fun j _ => by
    rw [add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Payoff monotonicity in the cost form** (Strzalecki, p. 85): if the stakes are raised from `a`
to `b`, then the agent gets (weakly) better information, and so makes (weakly) better choices. -/
theorem claim_6_1_payoff_monotone {V : I → ℝ} {c : I → ℝ≥0∞} {a b : ℝ} (hab : a < b) {i j : I}
    (hfin : ∃ k, c k ≠ ⊤) (hi : ∀ k, netValue (a * V k) (c k) ≤ netValue (a * V i) (c i))
    (hj : ∀ k, netValue (b * V k) (c k) ≤ netValue (b * V j) (c j)) : V i ≤ V j := by
  obtain ⟨k, hk⟩ := hfin
  have hci : c i ≠ ⊤ := fun h => by
    have h1 := hi k
    rw [h, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h1
    exact hk h1
  have hcj : c j ≠ ⊤ := fun h => by
    have h1 := hj k
    rw [h, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h1
    exact hk h1
  have h1 := (netValue_le_netValue_iff hcj hci).1 (hi j)
  have h2 := (netValue_le_netValue_iff hci hcj).1 (hj i)
  have h3 : 0 ≤ (b - a) * (V j - V i) := by linarith
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (sub_pos.2 hab))

/-- **The cost form is more general** (Strzalecki, p. 85): with a cost, scaling up the payoffs can
change behavior, which is not possible in the constraint form. Here `true` is worth one more than
`false` and costs two. -/
theorem claim_6_1_scale_matters : ∃ (V : Bool → ℝ) (c : Bool → ℝ≥0∞),
    (∀ i, (∀ j, netValue (1 * V j) (c j) ≤ netValue (1 * V i) (c i)) ↔ i = false) ∧
      ∀ i, (∀ j, netValue (3 * V j) (c j) ≤ netValue (3 * V i) (c i)) ↔ i = true := by
  have h1 : ∀ i : Bool, (if i then 2 else 0 : ℝ≥0∞) ≠ ⊤ := fun i => by cases i <;> simp
  refine ⟨fun i => if i then 1 else 0, fun i => if i then 2 else 0, fun i => ?_, fun i => ?_⟩
  · simp only [netValue_le_netValue_iff (h1 _) (h1 _), Bool.forall_bool]
    cases i <;> norm_num
  · simp only [netValue_le_netValue_iff (h1 _) (h1 _), Bool.forall_bool]
    cases i <;> norm_num

/-! ### The value of information (Section 6.2.1) -/

variable {S X : Type*} [Fintype S]

/-- The value `V^A(μ) = ∫ v^A(q) μ(dq)` of the information `μ` for the menu `A`, equation (6.2)
(Strzalecki, p. 85); `menuValue v A hA` is the interim utility `v^A`. -/
noncomputable def informedValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (μ : Law S) : ℝ :=
  expect μ (menuValue v A hA)

/-- **Equations (6.1) and (6.2) agree**: `V^A_p(β) = V^A(p ⊕ β)` (Strzalecki, pp. 85-86). -/
theorem claim_6_2_value_forms {M : Type*} [Fintype M] (v : X → S → ℝ) (A : Finset X)
    (hA : A.Nonempty) (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) :
    informedValue v A hA (experimentLaw p β hβ) = experimentValue v A hA (p : S → ℝ) β :=
  expect_experimentLaw p hβ (continuous_menuValue v A hA).continuousOn

/-- Equation (6.1) in the form of the double sum `∑_s ∑_m v^A(q_m) β(m|s) p(s)` that is printed. -/
theorem equation_6_1 {M : Type*} [Fintype M] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) :
    informedValue v A hA (experimentLaw p β hβ) =
      ∑ s, ∑ m, menuValue v A hA (posterior (p : S → ℝ) β m) * β s m * (p : S → ℝ) s := by
  rw [sum_state_message]
  exact expect_experimentLaw_eq p hβ (continuous_menuValue v A hA).continuousOn

/-- **The interim utility is a convex and continuous function of the belief** (Strzalecki, p. 86,
footnote 3, "why?"). -/
theorem claim_6_2_interim_utility (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    ConvexOn ℝ (beliefSet S) (menuValue v A hA) ∧ Continuous (menuValue v A hA) :=
  ⟨convexOn_menuValue v A hA (convex_beliefSet S), continuous_menuValue v A hA⟩

/-- **The benefit of every information is nonnegative** (Strzalecki, p. 86, footnote 3):
`V^A(μ) ≥ v^A(p_μ)`. -/
theorem claim_6_2_benefit_nonneg (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (μ : Law S) :
    menuValue v A hA (barycenter μ) ≤ informedValue v A hA μ :=
  map_barycenter_le μ (claim_6_2_interim_utility v A hA).1
    (continuous_menuValue v A hA).continuousOn

/-- The value of information is monotone in the Blackwell order. -/
theorem MoreInformative.informedValue_le {μ ν : Law S} (h : MoreInformative μ ν) (v : X → S → ℝ)
    (A : Finset X) (hA : A.Nonempty) : informedValue v A hA ν ≤ informedValue v A hA μ :=
  h _ (claim_6_2_interim_utility v A hA).1 (continuous_menuValue v A hA).continuousOn

theorem informedValue_pointLaw (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (q : beliefSet S) : informedValue v A hA (pointLaw q) = menuValue v A hA q :=
  expect_pointLaw q (continuous_menuValue v A hA).continuousOn

theorem continuous_informedValue (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    Continuous (informedValue v A hA) :=
  continuous_expect (continuous_menuValue v A hA).continuousOn

/-! ### Cost functions (Section 6.2.2) -/

/-- A **cost function** `c : Δ(Δ(S)) → [0, ∞]` on distributions over posteriors (Strzalecki,
pp. 86-87). -/
abbrev CostFunction (S : Type*) [Fintype S] := Law S → ℝ≥0∞

/-- **Blackwell-monotone** cost: more information is more costly (Strzalecki, p. 86). -/
def BlackwellMonotone (c : CostFunction S) : Prop := ∀ μ ν, MoreInformative μ ν → c ν ≤ c μ

/-- **Normalized** cost: no information costs nothing, `c(δ_p) = 0` (Strzalecki, p. 86). -/
def Normalized (c : CostFunction S) : Prop := ∀ p, c (pointLaw p) = 0

/-- A belief with **full support**. -/
def FullSupport (p : beliefSet S) : Prop := ∀ s, 0 < (p : S → ℝ) s

/-- **Definition 6.3** (Strzalecki, p. 87): `c` is **prior-independent** if `c(p ⊕ β) = c(p' ⊕ β)`
for all experiments `β` and all priors `p`, `p'` with full support. The experiments have finitely
many messages. A cost function that is not prior-independent is prior-dependent. -/
def PriorIndependent (c : CostFunction S) : Prop :=
  ∀ (M : Type) (_ : Fintype M) (β : S → M → ℝ) (hβ : IsExperiment β) (p p' : beliefSet S),
    FullSupport p → FullSupport p' → c (experimentLaw p β hβ) = c (experimentLaw p' β hβ)

/-! ### The problem of the agent (Section 6.2.3) -/

/-- `μ` **solves the maximization problem (6.3)** (Strzalecki, p. 87) of an agent with the prior `p`
and the menu `A`: it maximizes `V^A(μ) - c(μ)` over all laws with the mean `p`. -/
def IsOptimalLaw (c : CostFunction S) (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    (p : beliefSet S) (μ : Law S) : Prop :=
  barycenter μ = p ∧ ∀ ν, barycenter ν = p →
    netValue (informedValue v A hA ν) (c ν) ≤ netValue (informedValue v A hA μ) (c μ)

/-- If no information is free, then the cost of an optimal information is finite. -/
theorem IsOptimalLaw.cost_ne_top {c : CostFunction S} (hc : Normalized c) {v : X → S → ℝ}
    {A : Finset X} {hA : A.Nonempty} {p : beliefSet S} {μ : Law S}
    (h : IsOptimalLaw c v A hA p μ) : c μ ≠ ⊤ := by
  intro ht
  have h1 := h.2 (pointLaw p) (barycenter_pointLaw p)
  rw [hc p, netValue_zero, ht, netValue_top, le_bot_iff] at h1
  exact EReal.coe_ne_bot _ h1

/-- **The maximum in (6.3) exists** if the cost is lower semicontinuous (Strzalecki, p. 87). The set
of states is finite, so the space of laws is compact. -/
theorem claim_6_2_maximum_exists {c : CostFunction S} (hc : LowerSemicontinuous c)
    (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (p : beliefSet S) :
    ∃ μ, IsOptimalLaw c v A hA p μ := by
  have := compactSpace_law S
  have hV := continuous_informedValue v A hA
  obtain ⟨C, hC⟩ : ∃ C, ∀ μ, informedValue v A hA μ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range hV).bddAbove
    exact ⟨C, fun μ => hC ⟨μ, rfl⟩⟩
  have hK : IsCompact {μ : Law S | barycenter μ = p} :=
    (isClosed_eq continuous_barycenter continuous_const).isCompact
  let F : Law S → ℝ≥0∞ := fun μ => ENNReal.ofReal (C - informedValue v A hA μ) + c μ
  have hF : LowerSemicontinuous F :=
    (ENNReal.continuous_ofReal.comp (continuous_const.sub hV)).lowerSemicontinuous.add hc
  obtain ⟨μ, hμ, hmin⟩ := (hF.lowerSemicontinuousOn _).exists_isMinOn
    ⟨pointLaw p, barycenter_pointLaw p⟩ hK
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  have h1 : F μ ≤ F ν := hmin hν
  by_cases h2 : c ν = ⊤
  · rw [h2, netValue_top]
    exact bot_le
  have h3 : F ν ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, h2⟩
  have h4 : c μ ≠ ⊤ := (ENNReal.add_ne_top.1 (ne_top_of_le_ne_top h3 h1)).2
  rw [netValue_le_netValue_iff h2 h4]
  have h5 := ENNReal.toReal_mono h3 h1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top h4, ENNReal.toReal_add ENNReal.ofReal_ne_top h2,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hC μ)), ENNReal.toReal_ofReal (sub_nonneg.2 (hC ν))] at h5
  linarith

/-! ### The two properties of cost functions are without loss of generality -/

/-- The **monotone hull** of a cost function (Strzalecki, p. 86, footnote 4): information costs as
much as the cheapest information that is at least as informative. -/
noncomputable def monotoneHull (c : CostFunction S) : CostFunction S :=
  fun μ => ⨅ (ν : Law S) (_ : MoreInformative ν μ), c ν

theorem blackwellMonotone_monotoneHull (c : CostFunction S) :
    BlackwellMonotone (monotoneHull c) := fun _ ν h => le_iInf₂ fun κ hκ =>
  iInf₂_le (f := fun κ (_ : MoreInformative κ ν) => c κ) κ (hκ.trans h)

theorem monotoneHull_le (c : CostFunction S) (μ : Law S) : monotoneHull c μ ≤ c μ :=
  iInf₂_le (f := fun κ (_ : MoreInformative κ μ) => c κ) μ (MoreInformative.refl μ)

/-- **It is without loss of generality that costs are Blackwell-monotone** (Strzalecki, p. 86 and
footnote 4): the monotone hull of `c` is Blackwell-monotone, every solution of (6.3) for the cost
`c` is a solution for the monotone hull, and the maximum is the same. -/
theorem claim_6_2_monotone_wlog (c : CostFunction S) {v : X → S → ℝ} {A : Finset X}
    {hA : A.Nonempty} {p : beliefSet S} {μ : Law S} (h : IsOptimalLaw c v A hA p μ) :
    BlackwellMonotone (monotoneHull c) ∧ IsOptimalLaw (monotoneHull c) v A hA p μ ∧
      netValue (informedValue v A hA μ) (monotoneHull c μ) =
        netValue (informedValue v A hA μ) (c μ) := by
  have key : ∀ ν, barycenter ν = p → netValue (informedValue v A hA ν) (monotoneHull c ν) ≤
      netValue (informedValue v A hA μ) (c μ) := by
    intro ν hν
    have h1 : ∀ κ, MoreInformative κ ν → netValue (informedValue v A hA ν) (c κ) ≤
        netValue (informedValue v A hA μ) (c μ) := fun κ hκ =>
      (netValue_mono (hκ.informedValue_le v A hA)).trans (h.2 κ (hκ.barycenter_eq.trans hν))
    by_cases ht : c μ = ⊤
    · have h2 : monotoneHull c ν = ⊤ := by
        refine iInf₂_eq_top.2 fun κ hκ => ?_
        have h3 := h1 κ hκ
        rwa [ht, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h3
      rw [h2, netValue_top]
      exact bot_le
    · rw [netValue_of_ne_top _ ht, netValue_le_coe_iff]
      refine le_iInf₂ fun κ hκ => ?_
      have h3 := h1 κ hκ
      rwa [netValue_of_ne_top _ ht, netValue_le_coe_iff] at h3
  have h2 := netValue_anti (V := informedValue v A hA μ) (monotoneHull_le c μ)
  exact ⟨blackwellMonotone_monotoneHull c, ⟨h.1, fun ν hν => (key ν hν).trans h2⟩,
    le_antisymm (key μ h.1) h2⟩

/-- The set of laws that are more informative than a given one is closed. -/
theorem isClosed_moreInformative (μ : Law S) : IsClosed {ν | MoreInformative ν μ} := by
  have h : {ν | MoreInformative ν μ} = ⋂ (φ : (S → ℝ) → ℝ) (_ : ConvexOn ℝ (beliefSet S) φ)
      (_ : ContinuousOn φ (beliefSet S)), {ν | expect μ φ ≤ expect ν φ} := by
    ext ν
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun φ => isClosed_iInter fun _ => isClosed_iInter fun hc =>
    isClosed_le continuous_const (continuous_expect hc)

/-- Conversely, if `c` is lower semicontinuous, then for every solution for the monotone hull there
is a more informative one that is a solution for `c` and gives the same net value. -/
theorem claim_6_2_monotone_wlog_converse {c : CostFunction S} (hc : LowerSemicontinuous c)
    {v : X → S → ℝ} {A : Finset X} {hA : A.Nonempty} {p : beliefSet S} {μ : Law S}
    (h : IsOptimalLaw (monotoneHull c) v A hA p μ) : ∃ ν, MoreInformative ν μ ∧
      IsOptimalLaw c v A hA p ν ∧ netValue (informedValue v A hA ν) (c ν) =
        netValue (informedValue v A hA μ) (monotoneHull c μ) := by
  have := compactSpace_law S
  obtain ⟨ν, hν, hmin⟩ := (hc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨μ, MoreInformative.refl μ⟩ (isClosed_moreInformative μ).isCompact
  have h1 : c ν ≤ monotoneHull c μ := le_iInf₂ fun κ hκ => hmin hκ
  have h2 : netValue (informedValue v A hA μ) (monotoneHull c μ) ≤
      netValue (informedValue v A hA ν) (c ν) :=
    (netValue_anti h1).trans (netValue_mono (MoreInformative.informedValue_le hν v A hA))
  have hbar : barycenter ν = p := (MoreInformative.barycenter_eq hν).trans h.1
  have h3 : ∀ κ, barycenter κ = p → netValue (informedValue v A hA κ) (c κ) ≤
      netValue (informedValue v A hA μ) (monotoneHull c μ) := fun κ hκ =>
    (netValue_anti (monotoneHull_le c κ)).trans (h.2 κ hκ)
  exact ⟨ν, hν, ⟨hbar, fun κ hκ => (h3 κ hκ).trans h2⟩, le_antisymm (h3 ν hbar) h2⟩

/-- The mean of a law as a point of `Δ(S)`. -/
noncomputable def meanBelief (μ : Law S) : beliefSet S := ⟨barycenter μ, barycenter_mem μ⟩

theorem meanBelief_eq {μ : Law S} {p : beliefSet S} (h : barycenter μ = p) : meanBelief μ = p :=
  Subtype.ext h

/-- **It is without loss of generality that no information is free** (Strzalecki, p. 86): if the
cost of no information is finite and `c` is Blackwell-monotone, then subtracting it gives a
normalized and Blackwell-monotone cost function with the same solutions of (6.3). -/
theorem claim_6_2_normalized_wlog {c : CostFunction S} (hc : BlackwellMonotone c)
    (hfin : ∀ p, c (pointLaw p) ≠ ⊤) :
    Normalized (fun μ => c μ - c (pointLaw (meanBelief μ))) ∧
      BlackwellMonotone (fun μ => c μ - c (pointLaw (meanBelief μ))) ∧
        ∀ (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) (p : beliefSet S) (μ : Law S),
          IsOptimalLaw (fun μ => c μ - c (pointLaw (meanBelief μ))) v A hA p μ ↔
            IsOptimalLaw c v A hA p μ := by
  have hle : ∀ μ, c (pointLaw (meanBelief μ)) ≤ c μ := fun μ =>
    hc _ _ (moreInformative_pointLaw μ rfl)
  refine ⟨fun p => ?_, fun μ ν h => ?_, fun v A hA p μ => and_congr_right fun hμ =>
    forall₂_congr fun ν hν => ?_⟩
  · dsimp only
    rw [meanBelief_eq (barycenter_pointLaw p), tsub_self]
  · dsimp only
    rw [meanBelief_eq (p := meanBelief ν) h.barycenter_eq]
    exact tsub_le_tsub_right (hc _ _ h) _
  · dsimp only
    rw [meanBelief_eq hμ, meanBelief_eq hν]
    have h1 : ∀ {x : ℝ≥0∞}, x - c (pointLaw p) = ⊤ ↔ x = ⊤ := fun {x} => by
      simp [ENNReal.sub_eq_top_iff, hfin p]
    have h2 := hle ν
    have h3 := hle μ
    rw [meanBelief_eq hν] at h2
    rw [meanBelief_eq hμ] at h3
    by_cases hx : c ν = ⊤
    · simp only [hx, h1.2, netValue_top, bot_le]
    by_cases hy : c μ = ⊤
    · simp only [hy, h1.2, netValue_top, le_bot_iff, netValue_eq_bot_iff, h1]
    rw [netValue_le_netValue_iff (mt h1.1 hx) (mt h1.1 hy), netValue_le_netValue_iff hx hy,
      ENNReal.toReal_sub_of_le h2 hx, ENNReal.toReal_sub_of_le h3 hy]
    constructor <;> intro h <;> linarith

/-! ### Passive learning as a special case -/

open Classical in
/-- The cost of **passive learning** (Strzalecki, p. 88): the information `μ₀` and everything that
is less informative is free, everything else is impossible. -/
noncomputable def passiveCost (μ₀ : Law S) : CostFunction S :=
  fun μ => if MoreInformative μ₀ μ then 0 else ⊤

/-- **Passive learning is a special case of active learning** (Strzalecki, p. 88): with the cost
`passiveCost μ₀`, which is Blackwell-monotone and gives no cost to no information at the prior of
`μ₀`, the given information `μ₀` is optimal for every menu. -/
theorem claim_6_2_passive (μ₀ : Law S) : BlackwellMonotone (passiveCost μ₀) ∧
    passiveCost μ₀ (pointLaw (meanBelief μ₀)) = 0 ∧
      ∀ (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty),
        IsOptimalLaw (passiveCost μ₀) v A hA (meanBelief μ₀) μ₀ := by
  have h0 : ∀ μ, MoreInformative μ₀ μ → passiveCost μ₀ μ = 0 := fun μ h => ite_eq_left h
  have h1 : ∀ μ, ¬ MoreInformative μ₀ μ → passiveCost μ₀ μ = ⊤ := fun μ h => ite_eq_right h
  refine ⟨fun μ ν h => ?_, h0 _ (moreInformative_pointLaw μ₀ rfl), fun v A hA =>
    ⟨rfl, fun ν _ => ?_⟩⟩
  · by_cases hμ : MoreInformative μ₀ μ
    · rw [h0 ν (hμ.trans h)]
      exact zero_le
    · rw [h1 μ hμ]
      exact le_top
  · by_cases hν : MoreInformative μ₀ ν
    · rw [h0 ν hν, h0 μ₀ (MoreInformative.refl μ₀)]
      exact netValue_mono (hν.informedValue_le v A hA)
    · rw [h1 ν hν, netValue_top]
      exact bot_le

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Posterior-separable costs

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (pp. 90-91): Definitions 6.8 and 6.9 of
uniformly posterior-separable (UPS) and posterior-separable (PS) costs, indifference to sequential
learning and to randomization, and tools for Propositions 6.10-6.12.

* **Signs.** As printed, `c(μ) = ∫ [L(p_μ) - L(q)] μ(dq)` with a convex `L` is never positive, so
  the only cost function of this form is zero (`definition_6_8_printed_false`,
  `definition_6_9_printed_false`). Here `c(μ) = ∫ [L(q) - L(p_μ)] μ(dq)`, the sign that the book
  uses in Appendix A.6.1.
* Two experiments that are run one after the other, or one of which is chosen at random, are again
  one experiment; `claim_6_4_sequential_law` and `claim_6_4_randomized_law` compute its law. The two
  indifference conditions are stated for laws.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Definitions 6.8 and 6.9 -/

/-- **Definition 6.8** (Strzalecki, p. 90), with the sign corrected: `c` is **uniformly
posterior-separable** (UPS) if `c(μ) = ∫ [L(q) - L(p_μ)] μ(dq)` for a convex and continuous function
`L` on `Δ(S)`. Its values are finite. -/
def IsUPS (c : CostFunction S) : Prop :=
  ∃ L : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) L ∧ ContinuousOn L (beliefSet S) ∧
    ∀ μ, c μ ≠ ⊤ ∧ (c μ).toReal = expect μ fun q => L q - L (barycenter μ)

/-- **Definition 6.9** (Strzalecki, p. 91), with the sign corrected: `c` is **posterior-separable**
(PS) if `c(μ) = ∫ [D(q, p_μ) - D(p_μ, p_μ)] μ(dq)` where `D` is convex and continuous in the first
variable. -/
def IsPS (c : CostFunction S) : Prop :=
  ∃ D : (S → ℝ) → (S → ℝ) → ℝ, (∀ p ∈ beliefSet S, ConvexOn ℝ (beliefSet S) (fun q => D q p) ∧
    ContinuousOn (fun q => D q p) (beliefSet S)) ∧ ∀ μ, c μ ≠ ⊤ ∧
      (c μ).toReal = expect μ fun q => D q (barycenter μ) - D (barycenter μ) (barycenter μ)

theorem expect_sub_const (μ : Law S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (a : ℝ) : expect μ (fun q => φ q - a) = expect μ φ - a := by
  rw [expect_sub μ h continuousOn_const, expect_const]

/-- Every UPS cost is PS (Strzalecki, p. 91). -/
theorem IsUPS.isPS {c : CostFunction S} (h : IsUPS c) : IsPS c := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨fun q _ => L q, fun _ _ => ⟨h1, h2⟩, h3⟩

/-- **Definition 6.8 as printed has only the zero cost** (Strzalecki, p. 90): if
`c(μ) = ∫ [L(p_μ) - L(q)] μ(dq)` with `L` convex and continuous and `c ≥ 0`, then `c = 0`. -/
theorem definition_6_8_printed_false {c : CostFunction S} {L : (S → ℝ) → ℝ}
    (h1 : ConvexOn ℝ (beliefSet S) L) (h2 : ContinuousOn L (beliefSet S))
    (h : ∀ μ, c μ ≠ ⊤ ∧ (c μ).toReal = expect μ fun q => L (barycenter μ) - L q) (μ : Law S) :
    c μ = 0 := by
  have h3 := (h μ).2
  rw [expect_sub μ continuousOn_const h2, expect_const] at h3
  have h4 := map_barycenter_le μ h1 h2
  have h5 : (c μ).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 h5).resolve_right (h μ).1

/-- **Definition 6.9 as printed has only the zero cost** (Strzalecki, p. 91). -/
theorem definition_6_9_printed_false {c : CostFunction S} {D : (S → ℝ) → (S → ℝ) → ℝ}
    (hD : ∀ p ∈ beliefSet S, ConvexOn ℝ (beliefSet S) (fun q => D q p) ∧
      ContinuousOn (fun q => D q p) (beliefSet S))
    (h : ∀ μ, c μ ≠ ⊤ ∧ (c μ).toReal =
      expect μ fun q => D (barycenter μ) (barycenter μ) - D q (barycenter μ)) (μ : Law S) :
    c μ = 0 := by
  obtain ⟨h1, h2⟩ := hD _ (barycenter_mem μ)
  have h3 := (h μ).2
  rw [expect_sub μ continuousOn_const h2, expect_const] at h3
  have h4 := map_barycenter_le μ h1 h2
  have h5 : (c μ).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 h5).resolve_right (h μ).1

/-- The UPS cost of the function `L`. -/
noncomputable def upsCost (L : (S → ℝ) → ℝ) : CostFunction S :=
  fun μ => ENNReal.ofReal (expect μ L - L (barycenter μ))

theorem isUPS_upsCost {L : (S → ℝ) → ℝ} (h1 : ConvexOn ℝ (beliefSet S) L)
    (h2 : ContinuousOn L (beliefSet S)) : IsUPS (upsCost L) := by
  refine ⟨L, h1, h2, fun μ => ⟨ENNReal.ofReal_ne_top, ?_⟩⟩
  rw [expect_sub_const μ h2, upsCost, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 (map_barycenter_le μ h1 h2)

/-! ### Properties of cost functions -/

/-- A cost function with **finite** values. -/
def FiniteCost (c : CostFunction S) : Prop := ∀ μ, c μ ≠ ⊤

/-- The cost is **lower semicontinuous for every prior**: on every set of laws with a given mean.
The book assumes lower semicontinuity on p. 87. -/
def LscOnPriors (c : CostFunction S) : Prop :=
  ∀ p : beliefSet S, LowerSemicontinuousOn c {μ | barycenter μ = p}

theorem lscOnPriors_of_lsc {c : CostFunction S} (h : LowerSemicontinuous c) : LscOnPriors c :=
  fun _ => h.lowerSemicontinuousOn _

/-- A PS cost has finite values, is Blackwell-monotone and normalized, and is lower semicontinuous
(even continuous) for every prior. -/
theorem IsPS.properties {c : CostFunction S} (h : IsPS c) :
    FiniteCost c ∧ BlackwellMonotone c ∧ Normalized c ∧ LscOnPriors c := by
  obtain ⟨D, hD, h⟩ := h
  have key : ∀ μ, c μ = ENNReal.ofReal
      (expect μ (fun q => D q (barycenter μ)) - D (barycenter μ) (barycenter μ)) := fun μ => by
    rw [← ENNReal.ofReal_toReal (h μ).1, (h μ).2,
      expect_sub_const μ (hD _ (barycenter_mem μ)).2]
  refine ⟨fun μ => (h μ).1, fun μ ν hμν => ?_, fun p => ?_, fun p => ?_⟩
  · rw [key, key, hμν.barycenter_eq]
    obtain ⟨h1, h2⟩ := hD _ (barycenter_mem ν)
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hμν _ h1 h2) _)
  · rw [key, barycenter_pointLaw, expect_pointLaw p (hD _ p.2).2, sub_self, ENNReal.ofReal_zero]
  · have h1 : ContinuousOn c {μ | barycenter μ = p} := by
      have h2 : Continuous fun μ : Law S => ENNReal.ofReal
          (expect μ (fun q => D q p) - D p p) :=
        ENNReal.continuous_ofReal.comp ((continuous_expect (hD _ p.2).2).sub continuous_const)
      refine h2.continuousOn.congr fun μ hμ => ?_
      have h3 : barycenter μ = p := hμ
      rw [key, h3]
    exact h1.lowerSemicontinuousOn

/-! ### Randomization and sequential learning -/

/-- The probabilities `a` and `1 - a` of two events. -/
def coinWeight (a : ℝ) (b : Bool) : ℝ := if b then a else 1 - a

theorem coinWeight_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : coinWeight a ∈ beliefSet Bool := by
  refine ⟨fun b => ?_, by simp [coinWeight]⟩
  cases b
  · simpa [coinWeight] using h1
  · simpa [coinWeight] using h0

/-- The **mixture** `a μ + (1 - a) ν` of two laws. -/
noncomputable def mixLaw (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S) : Law S :=
  finMix (coinWeight a) (coinWeight_mem h0 h1) fun b => if b then μ else ν

theorem expect_mixLaw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S) {φ : (S → ℝ) → ℝ}
    (h : ContinuousOn φ (beliefSet S)) :
    expect (mixLaw a h0 h1 μ ν) φ = a * expect μ φ + (1 - a) * expect ν φ := by
  rw [mixLaw, expect_finMix _ _ h]
  simp [coinWeight]

theorem barycenter_mixLaw {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {μ ν : Law S} {p : S → ℝ}
    (hμ : barycenter μ = p) (hν : barycenter ν = p) : barycenter (mixLaw a h0 h1 μ ν) = p := by
  funext s
  have h2 := congrFun hμ s
  have h3 := congrFun hν s
  rw [barycenter] at h2 h3
  rw [barycenter, expect_mixLaw h0 h1 μ ν (continuousOn_coord s), h2, h3]
  ring

/-- `c` is **indifferent to randomization** (Strzalecki, p. 91): for every prior the cost of the
compound experiment that runs one experiment with probability `a` and otherwise another one is the
expected cost. -/
def IndifferentToRandomization (c : CostFunction S) : Prop :=
  ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S), barycenter μ = barycenter ν →
    c (mixLaw a h0 h1 μ ν) = ENNReal.ofReal a * c μ + ENNReal.ofReal (1 - a) * c ν

/-- `c` is **indifferent to sequential learning** (Strzalecki, p. 91): a first experiment gives the
message `i` with probability `w i` and leads to the belief `q i`, then an experiment with the law
`ν i` is run, whose mean is `q i`. The cost of the reduced experiment is the cost of the first one
and the expected cost of the second one. The first experiment has finitely many messages. -/
def IndifferentToSequentialLearning (c : CostFunction S) : Prop :=
  ∀ (I : Type) (_ : Fintype I) (w : I → ℝ) (hw : w ∈ beliefSet I) (q : I → beliefSet S)
    (ν : I → Law S), (∀ i, barycenter (ν i) = q i) →
      c (finMix w hw ν) = c (finiteBeliefLaw w hw q) + ∑ i, ENNReal.ofReal (w i) * c (ν i)

variable {M M' : Type*} [Fintype M] [Fintype M']

/-- The compound experiment that runs `β` with probability `a` and otherwise `β'`, with disjoint
sets of messages (Strzalecki, p. 91). -/
def randomizedExperiment (a : ℝ) (β : S → M → ℝ) (β' : S → M' → ℝ) (s : S) : M ⊕ M' → ℝ :=
  Sum.elim (fun m => a * β s m) fun m => (1 - a) * β' s m

omit [Fintype S] in
theorem isExperiment_randomized {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {β : S → M → ℝ}
    (hβ : IsExperiment β) {β' : S → M' → ℝ} (hβ' : IsExperiment β') :
    IsExperiment (randomizedExperiment a β β') := by
  refine fun s => ⟨fun m => ?_, ?_⟩
  · rcases m with m | m
    · exact mul_nonneg h0 ((hβ s).1 m)
    · exact mul_nonneg (sub_nonneg.2 h1) ((hβ' s).1 m)
  · rw [Fintype.sum_sum_type]
    simp only [randomizedExperiment, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, (hβ s).2, (hβ' s).2]
    ring

/-- Bayes' rule does not change if all the likelihoods of a message are multiplied by the same
number: the contribution of the message to an expected value is multiplied by this number. -/
theorem messageProb_smul_posterior {M : Type*} (p : S → ℝ) {β : S → M → ℝ} {m : M}
    {M' : Type*} {β' : S → M' → ℝ} {m' : M'} {a : ℝ} (h : ∀ s, β' s m' = a * β s m)
    (φ : (S → ℝ) → ℝ) : messageProb p β' m' * φ (posterior p β' m') =
      a * (messageProb p β m * φ (posterior p β m)) := by
  have h1 : messageProb p β' m' = a * messageProb p β m := by
    rw [messageProb, messageProb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [h]; ring
  by_cases ha : a = 0
  · rw [h1, ha, zero_mul, zero_mul, zero_mul]
  by_cases h2 : messageProb p β m = 0
  · rw [h1, h2, mul_zero, zero_mul, zero_mul, mul_zero]
  have h3 : posterior p β' m' = posterior p β m := by
    funext s
    rw [posterior, posterior, h1, ite_eq_right (mul_ne_zero ha h2), ite_eq_right h2, h,
      mul_left_comm, mul_div_mul_left _ _ ha]
  rw [h1, h3, mul_assoc]

/-- **The law of a compound experiment is the mixture of the laws** (Strzalecki, p. 91). -/
theorem claim_6_4_randomized_law (p : beliefSet S) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ} (hβ' : IsExperiment β') :
    experimentLaw p (randomizedExperiment a β β') (isExperiment_randomized h0 h1 hβ hβ') =
      mixLaw a h0 h1 (experimentLaw p β hβ) (experimentLaw p β' hβ') := by
  refine law_ext fun φ hφ => ?_
  rw [expect_mixLaw h0 h1 _ _ hφ, expect_experimentLaw p _ hφ, expect_experimentLaw p hβ hφ,
    expect_experimentLaw p hβ' hφ, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => messageProb_smul_posterior _ (fun _ => rfl) φ
  · exact Finset.sum_congr rfl fun m _ => messageProb_smul_posterior _ (fun _ => rfl) φ

/-- The experiment that runs first `β` and then, after the message `m`, the experiment `β' m`; both
messages are observed (Strzalecki, p. 91). -/
def sequentialExperiment (β : S → M → ℝ) (β' : M → S → M' → ℝ) (s : S) (z : M × M') : ℝ :=
  β s z.1 * β' z.1 s z.2

omit [Fintype S] in
theorem isExperiment_sequential {β : S → M → ℝ} (hβ : IsExperiment β) {β' : M → S → M' → ℝ}
    (hβ' : ∀ m, IsExperiment (β' m)) : IsExperiment (sequentialExperiment β β') := by
  refine fun s => ⟨fun z => mul_nonneg ((hβ s).1 _) ((hβ' _ s).1 _), ?_⟩
  rw [Fintype.sum_prod_type, ← (hβ s).2]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [sequentialExperiment]
  rw [← Finset.mul_sum, (hβ' m s).2, mul_one]

/-- **The law of two experiments one after the other** (Strzalecki, p. 91): it is the average of the
laws of the second experiments, each of which starts from the posterior of the first one. -/
theorem claim_6_4_sequential_law (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β)
    {β' : M → S → M' → ℝ} (hβ' : ∀ m, IsExperiment (β' m)) :
    experimentLaw p (sequentialExperiment β β') (isExperiment_sequential hβ hβ') =
      finMix (messageProb (p : S → ℝ) β) (messageProb_mem p hβ) fun m =>
        experimentLaw (posteriorPoint p hβ m) (β' m) (hβ' m) := by
  refine law_ext fun φ hφ => ?_
  rw [expect_finMix _ _ hφ, expect_experimentLaw p _ hφ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [expect_experimentLaw _ (hβ' m) hφ, Finset.mul_sum]
  simp only [posteriorPoint]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have h0 := fun s => messageProb_mul_posterior (m := m) p.2.1 (fun s => (hβ s).1 m) s
  have h1 : messageProb (p : S → ℝ) (sequentialExperiment β β') (m, m') =
      messageProb (p : S → ℝ) β m * messageProb (posterior (p : S → ℝ) β m) (β' m) m' := by
    rw [messageProb_eq, messageProb_eq (posterior (p : S → ℝ) β m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← mul_assoc, h0, sequentialExperiment, mul_assoc]
  by_cases h2 : messageProb (p : S → ℝ) β m = 0
  · rw [h1, h2, zero_mul, zero_mul, zero_mul]
  by_cases h3 : messageProb (posterior (p : S → ℝ) β m) (β' m) m' = 0
  · rw [h1, h3, mul_zero, zero_mul, zero_mul, mul_zero]
  have h4 : posterior (p : S → ℝ) (sequentialExperiment β β') (m, m') =
      posterior (posterior (p : S → ℝ) β m) (β' m) m' := by
    funext s
    rw [posterior_eq_div (h1.trans_ne (mul_ne_zero h2 h3)), posterior_eq_div h3, h1,
      ← mul_div_mul_left (posterior (p : S → ℝ) β m s * β' m s m') _ h2, ← mul_assoc, h0,
      sequentialExperiment, mul_assoc]
  rw [h1, h4, mul_assoc]

/-- PS costs are indifferent to randomization: the easy direction of Proposition 6.12. -/
theorem IsPS.indifferentToRandomization {c : CostFunction S} (h : IsPS c) :
    IndifferentToRandomization c := by
  intro a h0 h1 μ ν hμν
  have hf := h.properties.1
  obtain ⟨D, hD, h⟩ := h
  have hb := barycenter_mixLaw h0 h1 hμν rfl
  obtain ⟨-, h2⟩ := hD _ (barycenter_mem ν)
  refine (ENNReal.toReal_eq_toReal_iff' (hf _) (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)⟩)).1 ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1), (h _).2, (h μ).2, (h ν).2,
    hb, hμν, expect_sub_const _ h2, expect_sub_const _ h2, expect_sub_const _ h2,
    expect_mixLaw h0 h1 μ ν h2]
  ring

theorem toReal_sum_mul {I : Type*} (T : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x : I → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) :
    ∑ i ∈ T, ENNReal.ofReal (w i) * x i ≠ ⊤ ∧
      (∑ i ∈ T, ENNReal.ofReal (w i) * x i).toReal = ∑ i ∈ T, w i * (x i).toReal := by
  have h1 : ∀ i ∈ T, ENNReal.ofReal (w i) * x i ≠ ⊤ := fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hx i)
  refine ⟨ENNReal.sum_ne_top.2 h1, ?_⟩
  rw [ENNReal.toReal_sum h1]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i)]

/-- UPS costs are indifferent to sequential learning: the easy direction of Proposition 6.10. -/
theorem IsUPS.indifferentToSequentialLearning {c : CostFunction S} (h : IsUPS c) :
    IndifferentToSequentialLearning c := by
  intro I _ w hw q ν hν
  have hf := h.isPS.properties.1
  obtain ⟨L, -, h2, h⟩ := h
  have hs := toReal_sum_mul Finset.univ w hw.1 fun i => hf (ν i)
  refine (ENNReal.toReal_eq_toReal_iff' (hf _) (ENNReal.add_ne_top.2 ⟨hf _, hs.1⟩)).1 ?_
  have hb : barycenter (finMix w hw ν) = barycenter (finiteBeliefLaw w hw q) := by
    funext s
    rw [finiteBeliefLaw, barycenter_finMix, barycenter_finMix]
    exact Finset.sum_congr rfl fun i _ => by rw [hν, barycenter_pointLaw]
  rw [ENNReal.toReal_add (hf _) hs.1, hs.2, (h _).2, (h _).2, hb, expect_sub_const _ h2,
    expect_sub_const _ h2, expect_finMix hw ν h2, expect_finiteBeliefLaw hw q h2]
  have h3 : ∀ i, w i * (c (ν i)).toReal = w i * expect (ν i) L - w i * L (q i) := fun i => by
    rw [(h _).2, hν, expect_sub_const _ h2]
    ring
  simp only [h3]
  rw [Finset.sum_sub_distrib]
  ring

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Characterizations of UPS and PS costs

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (p. 91).

* `proposition_6_10`: a cost function with finite values that is Blackwell-monotone and lower
  semicontinuous for every prior is UPS iff it is indifferent to sequential learning. The book
  states this result only roughly (†); finiteness and lower semicontinuity are our conditions.
* `proposition_6_12`: under the same conditions and normalization, `c` is PS iff it is indifferent
  to randomization. The module `PriorDependence` proves that the conditions are needed
  (`proposition_6_12_printed_false`, `proposition_6_12_lsc_needed`).

The proofs are elementary. For sequential learning `-L(q)` is the cost of full information at the
belief `q`. For randomization fix the prior `p` and a small `ε > 0`; the law `probeLaw` has the
belief `q` with probability `ε` and otherwise a vertex of the simplex, and its cost is `ε D(q, p)`
plus a constant. In both cases the function obtained is convex because the cost is
Blackwell-monotone, lower semicontinuous because the cost is, and then continuous
(`continuousOn_of_convexOn_lsc`), as the simplex is a polytope.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Convex functions on the simplex -/

/-- **A convex and lower semicontinuous function on a simplex is continuous**, also on the boundary
(the case of the simplex in the theorem of Gale, Klee and Rockafellar). -/
theorem continuousOn_of_convexOn_lsc {φ : (S → ℝ) → ℝ} (h : ConvexOn ℝ (beliefSet S) φ)
    (h' : LowerSemicontinuousOn φ (beliefSet S)) : ContinuousOn φ (beliefSet S) := by
  intro q₀ hq₀
  let η : (S → ℝ) → ℝ := fun q => ∑ s, max (q₀ s - q s) 0 / q₀ s
  have hη : Continuous η := continuous_finsetSum _ fun s _ =>
    ((continuous_const.sub (continuous_apply s)).max continuous_const).div_const _
  have hη0 : η q₀ = 0 := by simp [η]
  have hnn : ∀ (q : S → ℝ) (s : S), 0 ≤ max (q₀ s - q s) 0 / q₀ s := fun q s =>
    div_nonneg (le_max_right _ _) (hq₀.1 s)
  have hηnn : ∀ q, 0 ≤ η q := fun q => Finset.sum_nonneg fun s _ => hnn q s
  let U : (S → ℝ) → ℝ := fun q =>
    (1 - η q) * φ q₀ + ∑ s, (q s - (1 - η q) * q₀ s) * φ (certainty s)
  have hU : Continuous U := ((continuous_const.sub hη).mul continuous_const).add
    (continuous_finsetSum _ fun s _ => ((continuous_apply s).sub
      ((continuous_const.sub hη).mul continuous_const)).mul continuous_const)
  have hU0 : U q₀ = φ q₀ := by simp [U, hη0]
  have hle : ∀ q ∈ beliefSet S, η q ≤ 1 → φ q ≤ U q := by
    intro q hq h1
    have h2 : ∀ s, 0 ≤ q s - (1 - η q) * q₀ s := by
      intro s
      rcases (hq₀.1 s).eq_or_lt with h3 | h3
      · rw [← h3, mul_zero, sub_zero]
        exact hq.1 s
      · have h4 : max (q₀ s - q s) 0 / q₀ s ≤ η q :=
          Finset.single_le_sum (f := fun s => max (q₀ s - q s) 0 / q₀ s) (fun s _ => hnn q s)
            (Finset.mem_univ s)
        rw [div_le_iff₀ h3] at h4
        have h5 := le_max_left (q₀ s - q s) 0
        linarith
    have h3 := h.map_sum_le (t := Finset.univ)
      (w := fun o : Option S => o.elim (1 - η q) fun s => q s - (1 - η q) * q₀ s)
      (p := fun o : Option S => o.elim q₀ fun s => certainty s) (fun o _ => by
        cases o
        · exact sub_nonneg.2 h1
        · exact h2 _) (by
        rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hq₀.2]
        ring) fun o _ => by
        cases o
        · exact hq₀
        · exact certainty_mem _
    rw [Fintype.sum_option, Fintype.sum_option] at h3
    simp only [Option.elim, smul_eq_mul] at h3
    have h4 : (1 - η q) • q₀ + ∑ s, (q s - (1 - η q) * q₀ s) • certainty s = q := by
      rw [sum_smul_certainty fun s => q s - (1 - η q) * q₀ s]
      funext s
      simp
    rwa [h4] at h3
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.2 ⟨h' q₀ hq₀, fun y hy => ?_⟩
  have h1 : ∀ᶠ q in 𝓝[beliefSet S] q₀, η q < 1 :=
    (hη.tendsto q₀).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by rw [hη0]; norm_num)
  have h2 : ∀ᶠ q in 𝓝[beliefSet S] q₀, U q < y :=
    (hU.tendsto q₀).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by rwa [hU0])
  filter_upwards [h1, h2, self_mem_nhdsWithin] with q h3 h4 hq
  exact (hle q hq h3.le).trans_lt h4

/-! ### From finite support to all laws -/

/-- If a finite and Blackwell-monotone cost that is lower semicontinuous for the prior `p` is the
integral of a continuous function `G` for all laws with finite support, then it is for all laws. -/
theorem cost_eq_of_finite {c : CostFunction S} (hfin : FiniteCost c) (hmon : BlackwellMonotone c)
    (hlsc : LscOnPriors c) {p : beliefSet S} {G : (S → ℝ) → ℝ} (hG : ContinuousOn G (beliefSet S))
    (h : ∀ (n : ℕ) (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (q : Fin n → beliefSet S),
      barycenter (finiteBeliefLaw w hw q) = p →
        (c (finiteBeliefLaw w hw q)).toReal = expect (finiteBeliefLaw w hw q) G)
    {μ : Law S} (hμ : barycenter μ = p) : (c μ).toReal = expect μ G := by
  obtain ⟨n, w, hw, q, h1, h2⟩ := exists_finite_approximation μ
  have hb : ∀ k, barycenter (finiteBeliefLaw (w k) (hw k) (q k)) = p := fun k =>
    (h1 k).barycenter_eq.symm.trans hμ
  have h3 := tendsto_law_iff.1 h2 G hG
  refine le_antisymm ?_ (le_of_tendsto' h3 fun k => ?_)
  · by_contra hlt
    obtain ⟨t, ht1, ht2⟩ := exists_between (not_le.1 hlt)
    have h4 : ENNReal.ofReal t < c μ := by
      rcases le_or_gt 0 t with h0 | h0
      · rwa [ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin μ)]
      · rw [ENNReal.ofReal_of_nonpos h0.le]
        by_contra h5
        rw [not_lt, le_zero_iff] at h5
        have h6 : expect μ G < 0 := ht1.trans h0
        have h7 : ∀ k, 0 ≤ expect (finiteBeliefLaw (w k) (hw k) (q k)) G := fun k => by
          rw [← h _ _ _ _ (hb k)]
          exact ENNReal.toReal_nonneg
        exact absurd (ge_of_tendsto' h3 h7) (not_le.2 h6)
    have h5 : Tendsto (fun k => finiteBeliefLaw (w k) (hw k) (q k)) atTop
        (𝓝[{μ | barycenter μ = p}] μ) :=
      tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall hb⟩
    obtain ⟨k, h6, h7⟩ := ((h5.eventually (hlsc p μ hμ _ h4)).and
      (h3.eventually_lt_const ht1)).exists
    rw [← h _ _ _ _ (hb k)] at h7
    rcases le_or_gt 0 t with h0 | h0
    · exact lt_asymm ((ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin _)).1 h6) h7
    · exact absurd (h7.trans h0) (not_lt.2 ENNReal.toReal_nonneg)
  · rw [← h _ _ _ _ (hb k)]
    exact ENNReal.toReal_mono (hfin μ) (hmon _ _ (h1 k))

/-! ### The probing law -/

open Classical in
/-- The affine projection of `Δ(S)` onto the face of the beliefs that are zero wherever `p` is: the
mass outside of the support of `p` is distributed according to `p`. -/
noncomputable def faceProj (p q : S → ℝ) (s : S) : ℝ :=
  (if p s = 0 then 0 else q s) + (∑ t, if p t = 0 then q t else 0) * p s

theorem faceProj_mem {p q : S → ℝ} (hp : p ∈ beliefSet S) (hq : q ∈ beliefSet S) :
    faceProj p q ∈ beliefSet S := by
  classical
  have h0 : 0 ≤ ∑ t, if p t = 0 then q t else 0 := Finset.sum_nonneg fun t _ => by
    split_ifs
    · exact hq.1 t
    · exact le_rfl
  refine ⟨fun s => add_nonneg ?_ (mul_nonneg h0 (hp.1 s)), ?_⟩
  · split_ifs
    · exact le_rfl
    · exact hq.1 s
  · simp only [faceProj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one, ← Finset.sum_add_distrib, ← hq.2]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · exact zero_add _
    · exact add_zero _

theorem faceProj_eq_zero {p q : S → ℝ} {s : S} (h : p s = 0) : faceProj p q s = 0 := by
  classical
  rw [faceProj, h, mul_zero, add_zero]
  exact ite_eq_left rfl

/-- The projection does not move the beliefs that are zero wherever `p` is. -/
theorem faceProj_eq_self {p q : S → ℝ} (h : ∀ s, p s = 0 → q s = 0) : faceProj p q = q := by
  classical
  funext s
  have h1 : ∑ t, (if p t = 0 then q t else 0) = 0 := Finset.sum_eq_zero fun t _ => by
    split_ifs with ht
    · exact h t ht
    · rfl
  rw [faceProj, h1, zero_mul, add_zero]
  split_ifs with hs
  · exact (h s hs).symm
  · rfl

theorem faceProj_combination (p q r : S → ℝ) (a b : ℝ) (s : S) :
    faceProj p (a • q + b • r) s = a * faceProj p q s + b * faceProj p r s := by
  classical
  have h1 : ∑ t, (if p t = 0 then (a • q + b • r) t else 0) =
      a * ∑ t, (if p t = 0 then q t else 0) + b * ∑ t, if p t = 0 then r t else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rfl
    · ring
  rw [faceProj, h1, faceProj, faceProj]
  split_ifs
  · ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem continuous_faceProj (p : S → ℝ) (s : S) : Continuous fun q => faceProj p q s := by
  classical
  have h1 : ∀ t, Continuous fun q : S → ℝ => if p t = 0 then q t else 0 := fun t => by
    split_ifs
    · exact continuous_apply t
    · exact continuous_const
  have h2 : Continuous fun q : S → ℝ => if p s = 0 then 0 else q s := by
    split_ifs
    · exact continuous_const
    · exact continuous_apply s
  exact h2.add ((continuous_finsetSum _ fun t _ => h1 t).mul continuous_const)

/-- There is `ε ∈ (0, 1]` below all positive probabilities of `p`. -/
theorem exists_probe_size (p : S → ℝ) (hp : p ∈ beliefSet S) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ s, p s ≠ 0 → ε ≤ p s := by
  classical
  let T := insert 1 ((Finset.univ.filter fun s => p s ≠ 0).image p)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hT, (Finset.lt_min'_iff _ _).2 fun x hx => ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun s hs => Finset.min'_le _ _ ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact lt_of_le_of_ne (hp.1 s) (Finset.mem_filter.1 hs).2.symm
  · exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem p (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩))

/-- The weights of the probing law. -/
noncomputable def probeWeight (p : S → ℝ) (ε : ℝ) (q : S → ℝ) (o : Option S) : ℝ :=
  o.elim ε fun s => p s - ε * faceProj p q s

theorem probeWeight_mem {p q : S → ℝ} (hp : p ∈ beliefSet S) (hq : q ∈ beliefSet S) {ε : ℝ}
    (h0 : 0 < ε) (h : ∀ s, p s ≠ 0 → ε ≤ p s) : probeWeight p ε q ∈ beliefSet (Option S) := by
  have h1 := faceProj_mem hp hq
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact h0.le
    | some s =>
      by_cases hs : p s = 0
      · simp only [probeWeight, Option.elim, faceProj_eq_zero hs, hs]
        simp
      · have h2 := mul_le_mul_of_nonneg_left (beliefSet_le_one h1 s) h0.le
        have h3 := h s hs
        simp only [probeWeight, Option.elim]
        linarith
  · rw [Fintype.sum_option]
    simp only [probeWeight, Option.elim]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1.2, hp.2]
    ring

/-- The **probing law** at the prior `p`: the belief `q` (projected to the face of `p`) has the
probability `ε`, the remaining probability is on the vertices, and the mean is `p`. -/
noncomputable def probeLaw (p : beliefSet S) (ε : ℝ) (h0 : 0 < ε)
    (h : ∀ s, (p : S → ℝ) s ≠ 0 → ε ≤ (p : S → ℝ) s) (q : beliefSet S) : Law S :=
  finiteBeliefLaw (probeWeight p ε q) (probeWeight_mem p.2 q.2 h0 h)
    fun o => o.elim ⟨faceProj p q, faceProj_mem p.2 q.2⟩ fun s => ⟨certainty s, certainty_mem s⟩

variable {p : beliefSet S} {ε : ℝ} (h0 : 0 < ε) (hε : ∀ s, (p : S → ℝ) s ≠ 0 → ε ≤ (p : S → ℝ) s)

theorem expect_probeLaw (q : beliefSet S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (probeLaw p ε h0 hε q) φ = ε * φ (faceProj p q) +
      ∑ s, ((p : S → ℝ) s - ε * faceProj p q s) * φ (certainty s) := by
  rw [probeLaw, expect_finiteBeliefLaw _ _ h, Fintype.sum_option]
  rfl

theorem barycenter_probeLaw (q : beliefSet S) : barycenter (probeLaw p ε h0 hε q) = p := by
  classical
  funext s
  rw [barycenter, expect_probeLaw h0 hε q (continuousOn_coord s)]
  simp [certainty]

theorem continuous_probeLaw : Continuous (probeLaw p ε h0 hε) := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_finiteBeliefLaw (fun o => ?_) fun o => ?_
  · cases o with
    | none => exact tendsto_const_nhds
    | some s => exact ((continuous_const.sub (continuous_const.mul ((continuous_faceProj p s).comp
        continuous_subtype_val))).tendsto q)
  · cases o with
    | none =>
      have h1 : Continuous fun q : beliefSet S =>
          (⟨faceProj p q, faceProj_mem p.2 q.2⟩ : beliefSet S) := by
        refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
        exact (continuous_faceProj p s).comp continuous_subtype_val
      exact h1.tendsto q
    | some s => exact tendsto_const_nhds

/-- A function that is obtained from the costs of the probing laws is lower semicontinuous. -/
theorem lsc_of_probe {c : CostFunction S} (hfin : FiniteCost c) (hlsc : LscOnPriors c)
    {G : (S → ℝ) → ℝ} {k : ℝ}
    (hG : ∀ q : beliefSet S, (c (probeLaw p ε h0 hε q)).toReal = ε * G q + k) :
    LowerSemicontinuousOn G (beliefSet S) := by
  have h1 : LowerSemicontinuous fun q : beliefSet S => G q := by
    intro q y hy
    have h2 : ε * y + k < (c (probeLaw p ε h0 hε q)).toReal := by
      rw [hG]
      have := mul_lt_mul_of_pos_left hy h0
      linarith
    have h3 : ∀ᶠ r in 𝓝 q, ε * y + k < (c (probeLaw p ε h0 hε r)).toReal := by
      rcases le_or_gt 0 (ε * y + k) with h4 | h4
      · rw [← ENNReal.ofReal_lt_iff_lt_toReal h4 (hfin _)] at h2
        have h5 : Tendsto (probeLaw p ε h0 hε) (𝓝 q)
            (𝓝[{μ | barycenter μ = p}] (probeLaw p ε h0 hε q)) :=
          tendsto_nhdsWithin_iff.2 ⟨(continuous_probeLaw h0 hε).tendsto q,
            Eventually.of_forall fun r => barycenter_probeLaw h0 hε r⟩
        filter_upwards [h5.eventually (hlsc p _ (barycenter_probeLaw h0 hε q) _ h2)] with r hr
        exact (ENNReal.ofReal_lt_iff_lt_toReal h4 (hfin _)).1 hr
      · exact Eventually.of_forall fun r => h4.trans_le ENNReal.toReal_nonneg
    filter_upwards [h3] with r hr
    rw [hG] at hr
    exact lt_of_mul_lt_mul_left (by linarith) h0.le
  intro q hq y hy
  have h2 := h1 ⟨q, hq⟩ y hy
  rw [nhdsWithin_eq_map_subtype_coe hq]
  exact h2

/-- A law with finite support may be indexed by the numbers below some `n`. -/
theorem exists_fin_index {I : Type*} [Fintype I] {w : I → ℝ} (hw : w ∈ beliefSet I)
    (q : I → beliefSet S) : ∃ (n : ℕ) (w' : Fin n → ℝ) (hw' : w' ∈ beliefSet (Fin n))
      (q' : Fin n → beliefSet S), finiteBeliefLaw w hw q = finiteBeliefLaw w' hw' q' ∧
        ∀ F : (S → ℝ) → ℝ, ∑ i, w i * F (q i) = ∑ j, w' j * F (q' j) := by
  let e := Fintype.equivFin I
  have h1 : ∀ F : (S → ℝ) → ℝ, ∑ i, w i * F (q i) = ∑ j, w (e.symm j) * F (q (e.symm j)) :=
    fun F => (Equiv.sum_comp e.symm fun i => w i * F (q i)).symm
  have hw' : (fun j => w (e.symm j)) ∈ beliefSet (Fin (Fintype.card I)) :=
    ⟨fun j => hw.1 _, (Equiv.sum_comp e.symm w).trans hw.2⟩
  refine ⟨_, _, hw', fun j => q (e.symm j), law_ext fun φ hφ => ?_, h1⟩
  rw [expect_finiteBeliefLaw _ _ hφ, expect_finiteBeliefLaw _ _ hφ]
  exact h1 φ

/-! ### Proposition 6.10 -/

/-- Full information is the same after every information: a law of posteriors followed by full
information is full information at the prior. -/
theorem finMix_fullLaw {I : Type*} [Fintype I] {w : I → ℝ} (hw : w ∈ beliefSet I)
    (q : I → beliefSet S) {p : beliefSet S} (h : barycenter (finiteBeliefLaw w hw q) = p) :
    finMix w hw (fun i => fullLaw (q i)) = fullLaw p := by
  refine law_ext fun φ hφ => ?_
  rw [expect_finMix hw _ hφ, expect_fullLaw p hφ]
  have h1 : ∀ s, (p : S → ℝ) s = ∑ i, w i * (q i : S → ℝ) s := fun s => by
    rw [← h]
    exact expect_finiteBeliefLaw hw q (continuousOn_coord s)
  simp only [expect_fullLaw _ hφ, h1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

/-- A cost that is indifferent to sequential learning and finite is normalized. -/
theorem IndifferentToSequentialLearning.normalized {c : CostFunction S}
    (h : IndifferentToSequentialLearning c) (hfin : FiniteCost c) : Normalized c := by
  intro p
  have hw : (fun _ : Unit => (1 : ℝ)) ∈ beliefSet Unit := ⟨fun _ => zero_le_one, by simp⟩
  have h1 := h Unit inferInstance _ hw (fun _ => p) (fun _ => pointLaw p)
    fun _ => barycenter_pointLaw p
  have h2 : finiteBeliefLaw _ hw (fun _ => p) = pointLaw p := law_ext fun φ hφ => by
    rw [expect_finiteBeliefLaw hw _ hφ, expect_pointLaw p hφ]
    simp
  have h3 : finMix _ hw (fun _ : Unit => pointLaw p) = pointLaw p := h2
  rw [h2, h3] at h1
  simp only [ENNReal.ofReal_one, one_mul, Finset.univ_unique, Finset.sum_singleton] at h1
  have h4 : c (pointLaw p) + 0 = c (pointLaw p) + c (pointLaw p) := by rwa [add_zero]
  exact ((ENNReal.add_right_inj (hfin _)).1 h4).symm

open Classical in
/-- Minus the cost of full information at the belief `q`: the function `L` of Proposition 6.10. -/
noncomputable def fullCostPotential (c : CostFunction S) (q : S → ℝ) : ℝ :=
  if hq : q ∈ beliefSet S then -(c (fullLaw ⟨q, hq⟩)).toReal else 0

theorem fullCostPotential_eq (c : CostFunction S) (q : beliefSet S) :
    fullCostPotential c q = -(c (fullLaw q)).toReal := dite_eq_left q.2

/-- The representation for laws with finite support: learn something first, and then everything. -/
theorem IndifferentToSequentialLearning.toReal_finite {c : CostFunction S}
    (h : IndifferentToSequentialLearning c) (hfin : FiniteCost c) {I : Type*} [Fintype I]
    {w : I → ℝ} (hw : w ∈ beliefSet I) (q : I → beliefSet S) {p : beliefSet S}
    (hp : barycenter (finiteBeliefLaw w hw q) = p) : (c (finiteBeliefLaw w hw q)).toReal =
      ∑ i, w i * fullCostPotential c (q i) - fullCostPotential c p := by
  obtain ⟨n, w', hw', q', e1, e2⟩ := exists_fin_index hw q
  rw [e1] at hp
  have h1 := h (Fin n) inferInstance w' hw' q' (fun i => fullLaw (q' i)) fun i =>
    barycenter_fullLaw _
  have h2 := toReal_sum_mul Finset.univ w' hw'.1 fun i => hfin (fullLaw (q' i))
  rw [finMix_fullLaw hw' q' hp] at h1
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (hfin _) h2.1, h2.2] at h3
  rw [e1, e2]
  simp only [fullCostPotential_eq, mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Proposition† 6.10, the hard direction** (Strzalecki, p. 91): if `c` is finite,
Blackwell-monotone, lower semicontinuous for every prior and indifferent to sequential learning,
then it is UPS. -/
theorem isUPS_of_indifferentToSequentialLearning {c : CostFunction S} (hfin : FiniteCost c)
    (hmon : BlackwellMonotone c) (hlsc : LscOnPriors c)
    (h : IndifferentToSequentialLearning c) : IsUPS c := by
  classical
  set L := fullCostPotential c with hLdef
  have hL := fullCostPotential_eq c
  rw [← hLdef] at hL
  have hcert : ∀ s : S, L (certainty s) = 0 := by
    intro s
    have h1 : fullLaw ⟨certainty s, certainty_mem s⟩ = pointLaw ⟨certainty s, certainty_mem s⟩ :=
      law_ext fun φ hφ => by
        rw [expect_fullLaw _ hφ, expect_pointLaw _ hφ]
        simp [certainty]
    have h2 := hL ⟨certainty s, certainty_mem s⟩
    rw [h1, h.normalized hfin, ENNReal.toReal_zero, neg_zero] at h2
    exact h2
  have hconv : ConvexOn ℝ (beliefSet S) L := by
    refine ⟨convex_beliefSet S, fun x hx y hy a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have h1 := h.toReal_finite hfin (coinWeight_mem ha ha1)
      (fun t => if t then ⟨x, hx⟩ else ⟨y, hy⟩) (p := ⟨_, convex_beliefSet S hx hy ha hb hab⟩) (by
        funext s
        rw [barycenter, expect_finiteBeliefLaw _ _ (continuousOn_coord s)]
        simp [coinWeight, hb'])
    have h2 : 0 ≤ (c (finiteBeliefLaw (coinWeight a) (coinWeight_mem ha ha1)
      fun t => if t then ⟨x, hx⟩ else ⟨y, hy⟩)).toReal := ENNReal.toReal_nonneg
    rw [h1] at h2
    simp only [Fintype.sum_bool, coinWeight, ↓reduceIte, Bool.false_eq_true] at h2
    simp only [smul_eq_mul, hb']
    rw [hb'] at h2
    linarith
  have hcont : ContinuousOn L (beliefSet S) := by
    refine continuousOn_of_convexOn_lsc hconv ?_
    rcases isEmpty_or_nonempty S with hS | hS
    · intro q hq
      have h1 := hq.2
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact absurd h1 zero_ne_one
    let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
    obtain ⟨ε, h0, -, hε⟩ := exists_probe_size (u : S → ℝ) u.2
    refine lsc_of_probe (p := u) h0 hε hfin hlsc (k := -L u) fun q => ?_
    have h1 : faceProj (u : S → ℝ) q = q := faceProj_eq_self fun s hs =>
      absurd hs (uniform_mem S).2.ne'
    have h2 : (c (probeLaw u ε h0 hε q)).toReal = _ :=
      h.toReal_finite hfin _ _ (barycenter_probeLaw h0 hε q)
    rw [Fintype.sum_option] at h2
    have h3 : ∀ s : S, fullCostPotential c (certainty s) = 0 := hcert
    simp only [Option.elim, h3, mul_zero, Finset.sum_const_zero, add_zero, h1] at h2
    rw [h2]
    exact sub_eq_add_neg _ _
  refine ⟨L, hconv, hcont, fun μ => ⟨hfin μ, ?_⟩⟩
  refine cost_eq_of_finite hfin hmon hlsc (p := meanBelief μ)
    (G := fun q => L q - L (barycenter μ)) (hcont.sub continuousOn_const)
    (fun n w hw q hq => ?_) rfl
  rw [h.toReal_finite hfin hw q hq, expect_sub_const _ hcont,
    expect_finiteBeliefLaw hw q hcont]
  rfl

/-- **Proposition† 6.10** (Strzalecki, p. 91). Let `c` have finite values, be Blackwell-monotone and
be lower semicontinuous for every prior; these conditions are ours, the book states the result only
roughly. Then `c` is UPS if and only if it is indifferent to sequential learning. -/
theorem proposition_6_10 {c : CostFunction S} (hfin : FiniteCost c) (hmon : BlackwellMonotone c)
    (hlsc : LscOnPriors c) : IsUPS c ↔ IndifferentToSequentialLearning c :=
  ⟨IsUPS.indifferentToSequentialLearning,
    isUPS_of_indifferentToSequentialLearning hfin hmon hlsc⟩

/-- **Proposition† 6.10 without assumptions on `c`**: the UPS costs are exactly the finite,
Blackwell-monotone costs that are lower semicontinuous for every prior and indifferent to
sequential learning. -/
theorem proposition_6_10_characterization (c : CostFunction S) : IsUPS c ↔
    FiniteCost c ∧ BlackwellMonotone c ∧ LscOnPriors c ∧ IndifferentToSequentialLearning c := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ => (proposition_6_10 h1 h2 h3).2 h4⟩
  obtain ⟨h1, h2, -, h3⟩ := h.isPS.properties
  exact ⟨h1, h2, h3, h.indifferentToSequentialLearning⟩

/-! ### Proposition 6.12 -/

theorem IndifferentToRandomization.toReal_mixLaw {c : CostFunction S}
    (h : IndifferentToRandomization c) (hfin : FiniteCost c) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {μ ν : Law S} (hb : barycenter μ = barycenter ν) :
    (c (mixLaw a h0 h1 μ ν)).toReal = a * (c μ).toReal + (1 - a) * (c ν).toReal := by
  rw [h a h0 h1 μ ν hb, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]

/-- Indifference to randomization between two experiments gives indifference to randomization
between finitely many experiments. -/
theorem IndifferentToRandomization.toReal_finMix {c : CostFunction S}
    (h : IndifferentToRandomization c) (hfin : FiniteCost c) (p : S → ℝ) : ∀ (n : ℕ)
      (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (ν : Fin n → Law S),
        (∀ i, barycenter (ν i) = p) →
          (c (finMix w hw ν)).toReal = ∑ i, w i * (c (ν i)).toReal := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have h1 := hw.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact absurd h1 zero_ne_one
  | succ n ih =>
    intro w hw ν hν
    have hs := hw.2
    rw [Fin.sum_univ_succ] at hs
    have hle : w 0 ≤ 1 := beliefSet_le_one hw 0
    rcases hle.eq_or_lt with h1 | h1
    · have h2 : ∀ i : Fin n, w i.succ = 0 := by
        have h3 : ∑ i : Fin n, w i.succ = 0 := by linarith
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw.1 _).1 h3 i
          (Finset.mem_univ i)
      have h3 : finMix w hw ν = ν 0 := law_ext fun φ hφ => by
        rw [expect_finMix hw ν hφ, Fin.sum_univ_succ]
        simp [h1, h2]
      rw [h3, Fin.sum_univ_succ]
      simp [h1, h2]
    · have h2 : 0 < 1 - w 0 := sub_pos.2 h1
      have hw' : (fun i : Fin n => w i.succ / (1 - w 0)) ∈ beliefSet (Fin n) := by
        refine ⟨fun i => div_nonneg (hw.1 _) h2.le, ?_⟩
        rw [← Finset.sum_div, div_eq_one_iff_eq h2.ne']
        linarith
      have h3 : finMix w hw ν =
          mixLaw (w 0) (hw.1 0) hle (ν 0) (finMix _ hw' fun i => ν i.succ) :=
        law_ext fun φ hφ => by
          rw [expect_finMix hw ν hφ, expect_mixLaw _ _ _ _ hφ, expect_finMix hw' _ hφ,
            Fin.sum_univ_succ, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_div_cancel₀ _ h2.ne']
      have h4 : barycenter (finMix _ hw' fun i => ν i.succ) = p := by
        funext s
        rw [barycenter_finMix]
        simp only [hν]
        rw [← Finset.sum_mul, hw'.2, one_mul]
      rw [h3, h.toReal_mixLaw hfin _ _ ((hν 0).trans h4.symm), ih _ hw' _ fun i => hν _,
        Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ h2.ne']

/-- **The representation for one prior**: the content of the hard direction of Proposition 6.12. -/
theorem exists_potential_of_randomization {c : CostFunction S} (hfin : FiniteCost c)
    (hmon : BlackwellMonotone c) (hnorm : Normalized c) (hlsc : LscOnPriors c)
    (h : IndifferentToRandomization c) (p : beliefSet S) :
    ∃ G : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) G ∧ ContinuousOn G (beliefSet S) ∧
      ∀ μ, barycenter μ = p → (c μ).toReal = expect μ G - G p := by
  classical
  obtain ⟨ε, h0, h1, hε⟩ := exists_probe_size (p : S → ℝ) p.2
  set C := (c (fullLaw p)).toReal with hC
  let G : (S → ℝ) → ℝ := fun q => if hq : q ∈ beliefSet S then
    ((c (probeLaw p ε h0 hε ⟨q, hq⟩)).toReal - (1 - ε) * C) / ε else 0
  have hG : ∀ q : beliefSet S,
      (c (probeLaw p ε h0 hε q)).toReal = ε * G q + (1 - ε) * C := fun q => by
    have h2 : G q = ((c (probeLaw p ε h0 hε q)).toReal - (1 - ε) * C) / ε := dite_eq_left q.2
    rw [h2, mul_div_cancel₀ _ h0.ne']
    ring
  have key : ∀ (n : ℕ) (w : Fin n → ℝ) (hw : w ∈ beliefSet (Fin n)) (q : Fin n → beliefSet S),
      barycenter (finiteBeliefLaw w hw q) = p →
        (c (finiteBeliefLaw w hw q)).toReal = ∑ i, w i * G (q i) := by
    intro n w hw q hq
    have hm : ∀ s, ∑ i, w i * (q i : S → ℝ) s = (p : S → ℝ) s := fun s => by
      rw [← hq]
      exact (expect_finiteBeliefLaw hw q (continuousOn_coord s)).symm
    have hproj : ∀ i, w i ≠ 0 → faceProj (p : S → ℝ) (q i) = (q i : S → ℝ) := by
      intro i hi
      refine faceProj_eq_self fun s hs => ?_
      have h2 := hm s
      rw [hs] at h2
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw.1 i)
        ((q i).2.1 s)).1 h2 i (Finset.mem_univ i)
      exact (mul_eq_zero.1 h3).resolve_left hi
    have h2 : ∀ (F : (S → ℝ) → ℝ), ∑ i, w i * F (faceProj p (q i)) = ∑ i, w i * F (q i) :=
      fun F => Finset.sum_congr rfl fun i _ => by
        by_cases hi : w i = 0
        · rw [hi, zero_mul, zero_mul]
        · rw [hproj i hi]
    have h3 : finMix w hw (fun i => probeLaw p ε h0 hε (q i)) =
        mixLaw ε h0.le h1 (finiteBeliefLaw w hw q) (fullLaw p) := by
      refine law_ext fun φ hφ => ?_
      rw [expect_finMix hw _ hφ, expect_mixLaw _ _ _ _ hφ, expect_finiteBeliefLaw hw q hφ,
        expect_fullLaw p hφ, ← h2 φ]
      simp only [expect_probeLaw h0 hε _ hφ, mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h4 : ∀ i, w i * (((p : S → ℝ) s - ε * faceProj p (q i) s) * φ (certainty s)) =
            (w i * (p : S → ℝ) s) * φ (certainty s) -
              (w i * faceProj p (q i) s) * (ε * φ (certainty s)) := fun i => by ring
        simp only [h4]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hw.2,
          h2 fun r => r s, hm]
        ring
    have h4 := h.toReal_finMix hfin p n w hw (fun i => probeLaw p ε h0 hε (q i))
      fun i => barycenter_probeLaw h0 hε _
    rw [h3, h.toReal_mixLaw hfin _ _ (hq.trans (barycenter_fullLaw p).symm)] at h4
    have h5 : ∑ i, w i * (c (probeLaw p ε h0 hε (q i))).toReal =
        ε * ∑ i, w i * G (q i) + (1 - ε) * C := by
      simp only [hG, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h5] at h4
    exact mul_left_cancel₀ h0.ne' (add_right_cancel h4)
  have hconv : ConvexOn ℝ (beliefSet S) G := by
    refine ⟨convex_beliefSet S, fun x hx y hy a b ha hb hab => ?_⟩
    have hb' : 1 - a = b := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hz := convex_beliefSet S hx hy ha hb hab
    have h2 : MoreInformative (mixLaw a ha ha1 (probeLaw p ε h0 hε ⟨x, hx⟩)
        (probeLaw p ε h0 hε ⟨y, hy⟩)) (probeLaw p ε h0 hε ⟨a • x + b • y, hz⟩) := by
      intro φ hφ hc
      rw [expect_mixLaw _ _ _ _ hc, expect_probeLaw h0 hε _ hc, expect_probeLaw h0 hε _ hc,
        expect_probeLaw h0 hε _ hc, hb']
      have h3 : faceProj p (a • x + b • y) = a • faceProj p x + b • faceProj p y :=
        funext fun s => faceProj_combination _ _ _ _ _ _
      have h4 := hφ.2 (faceProj_mem p.2 hx) (faceProj_mem p.2 hy) ha hb hab
      have h5 := mul_le_mul_of_nonneg_left h4 h0.le
      have h6 : ∑ s, ((p : S → ℝ) s - ε * faceProj p (a • x + b • y) s) * φ (certainty s) =
          a * ∑ s, ((p : S → ℝ) s - ε * faceProj p x s) * φ (certainty s) +
            b * ∑ s, ((p : S → ℝ) s - ε * faceProj p y s) * φ (certainty s) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [faceProj_combination, ← hb']
        ring
      simp only [smul_eq_mul] at h5
      dsimp only
      rw [h6, h3]
      linarith
    have h3 := ENNReal.toReal_mono (hfin _) (hmon _ _ h2)
    rw [h.toReal_mixLaw hfin _ _ ((barycenter_probeLaw h0 hε _).trans
      (barycenter_probeLaw h0 hε _).symm), hG, hG, hG, hb'] at h3
    dsimp only at h3
    have h4 : ε * G (a • x + b • y) ≤ ε * (a * G x + b * G y) := by
      have h5 : a * ((1 - ε) * C) + b * ((1 - ε) * C) = (1 - ε) * C := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact le_of_mul_le_mul_left h4 h0
  have hcont := continuousOn_of_convexOn_lsc hconv (lsc_of_probe h0 hε hfin hlsc hG)
  have hp : G p = 0 := by
    have hw : (fun _ : Fin 1 => (1 : ℝ)) ∈ beliefSet (Fin 1) := ⟨fun _ => zero_le_one, by simp⟩
    have h2 : finiteBeliefLaw _ hw (fun _ => p) = pointLaw p := law_ext fun φ hφ => by
      rw [expect_finiteBeliefLaw hw _ hφ, expect_pointLaw p hφ]
      simp
    have h3 := key 1 _ hw (fun _ => p) (by rw [h2, barycenter_pointLaw])
    rw [h2, hnorm, ENNReal.toReal_zero] at h3
    simpa using h3.symm
  refine ⟨G, hconv, hcont, fun μ hμ => ?_⟩
  rw [hp, sub_zero]
  refine cost_eq_of_finite hfin hmon hlsc hcont (fun n w hw q hq => ?_) hμ
  rw [key n w hw q hq, expect_finiteBeliefLaw hw q hcont]

/-- **Proposition 6.12** (Strzalecki, p. 91). Let `c` have finite values, be Blackwell-monotone,
normalized and lower semicontinuous for every prior. Then `c` is PS if and only if it is
indifferent to randomization. The book does not mention finiteness and lower semicontinuity here;
see `proposition_6_12_printed_false`. -/
theorem proposition_6_12 {c : CostFunction S} (hfin : FiniteCost c) (hmon : BlackwellMonotone c)
    (hnorm : Normalized c) (hlsc : LscOnPriors c) : IsPS c ↔ IndifferentToRandomization c := by
  classical
  refine ⟨IsPS.indifferentToRandomization, fun h => ?_⟩
  choose G h1 h2 h3 using exists_potential_of_randomization hfin hmon hnorm hlsc h
  let D : (S → ℝ) → (S → ℝ) → ℝ := fun q p => if hp : p ∈ beliefSet S then G ⟨p, hp⟩ q else 0
  have hD : ∀ p : beliefSet S, (fun q => D q p) = G p := fun p => funext fun q => dite_eq_left p.2
  have hD' : ∀ (p : beliefSet S) q, D q p = G p q := fun p q => dite_eq_left p.2
  refine ⟨D, fun p hp => ?_, fun μ => ⟨hfin μ, ?_⟩⟩
  · have h4 := hD ⟨p, hp⟩
    dsimp only at h4
    rw [h4]
    exact ⟨h1 _, h2 _⟩
  · have h4 : ∀ q, D q (barycenter μ) = G (meanBelief μ) q := hD' (meanBelief μ)
    simp only [h4]
    rw [expect_sub_const μ (h2 _)]
    exact h3 (meanBelief μ) μ rfl

/-- **Proposition 6.12 without assumptions on `c`**: the PS costs are exactly the finite,
Blackwell-monotone and normalized costs that are lower semicontinuous for every prior and
indifferent to randomization. -/
theorem proposition_6_12_characterization (c : CostFunction S) : IsPS c ↔
    FiniteCost c ∧ BlackwellMonotone c ∧ Normalized c ∧ LscOnPriors c ∧
      IndifferentToRandomization c := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4, h5⟩ => (proposition_6_12 h1 h2 h3 h4).2 h5⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.properties
  exact ⟨h1, h2, h3, h4, h.indifferentToRandomization⟩

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prior dependence of UPS costs, and what Propositions 6.10 and 6.12 need

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (p. 91) and Appendix A.6.1 (p. 171).

* `proposition_6_11`: a UPS cost that is not zero is prior-dependent. The proof follows the
  appendix: if the prior becomes certain of a state, then the cost of every experiment converges to
  zero. It is enough to look at the perfectly informative experiment. Boundedness, a hypothesis in
  the book, holds for every UPS cost (`IsUPS.bounded`).
* `proposition_6_12_printed_false`: the cost that is zero for no information and infinite for
  every other information is indifferent to randomization and to sequential learning, but not PS.
* `proposition_6_12_lsc_needed`: a finite cost that is indifferent to both, but not PS, because it
  is not lower semicontinuous.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Full information as an experiment -/

/-- The perfectly informative experiment, with messages in `Fin n`. -/
noncomputable def fullExperiment {n : ℕ} (e : S ≃ Fin n) (s : S) : Fin n → ℝ := certainty (e s)

omit [Fintype S] in
theorem isExperiment_full {n : ℕ} (e : S ≃ Fin n) : IsExperiment (fullExperiment e) :=
  fun s => certainty_mem (e s)

/-- The law of the perfectly informative experiment is full information. -/
theorem experimentLaw_full {n : ℕ} (e : S ≃ Fin n) (p : beliefSet S) :
    experimentLaw p (fullExperiment e) (isExperiment_full e) = fullLaw p := by
  classical
  refine law_ext fun φ hφ => ?_
  rw [expect_experimentLaw p _ hφ, expect_fullLaw p hφ, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : messageProb (p : S → ℝ) (fullExperiment e) (e s) = (p : S → ℝ) s := by
    simp [messageProb, fullExperiment, certainty]
  by_cases h : (p : S → ℝ) s = 0
  · rw [h1, h, zero_mul, zero_mul]
  · have h2 : posterior (p : S → ℝ) (fullExperiment e) (e s) = certainty s := by
      funext t
      rw [posterior_eq_div (h1.trans_ne h), h1]
      by_cases ht : t = s
      · simp [ht, fullExperiment, certainty, h]
      · simp [ht, fullExperiment, certainty, Ne.symm ht]
    rw [h1, h2]

/-- The mixture `(1 - t) q + t u` of a belief with the uniform belief. -/
noncomputable def towardsUniform (q : S → ℝ) (t : ℝ) (s : S) : ℝ :=
  (1 - t) * q s + t * (Fintype.card S : ℝ)⁻¹

theorem towardsUniform_mem [Nonempty S] {q : S → ℝ} (hq : q ∈ beliefSet S) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : towardsUniform q t ∈ beliefSet S :=
  convex_beliefSet S hq (uniform_mem S).1 (sub_nonneg.2 h1) h0 (by ring)

theorem towardsUniform_pos [Nonempty S] {q : S → ℝ} (hq : q ∈ beliefSet S) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) (s : S) : 0 < towardsUniform q t s :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (hq.1 s))
    (mul_pos h0 (uniform_mem S).2)

/-- **Beliefs with full support are dense**: a continuous function on `Δ(S)` that is constant on
them is constant. -/
theorem eq_of_fullSupport [Nonempty S] {G : (S → ℝ) → ℝ} (hG : ContinuousOn G (beliefSet S))
    {k : ℝ} (h : ∀ p : beliefSet S, FullSupport p → G p = k) {q : S → ℝ} (hq : q ∈ beliefSet S) :
    G q = k := by
  have h1 : Tendsto (fun n : ℕ => towardsUniform q (1 / ((n : ℝ) + 1))) atTop
      (𝓝[beliefSet S] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun s => ?_, Eventually.of_forall fun n =>
      towardsUniform_mem hq Nat.one_div_pos_of_nat.le
        ((Nat.one_div_le_one_div (Nat.zero_le n)).trans (by norm_num))⟩
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := ((h2.const_sub 1).mul_const (q s)).add (h2.mul_const (Fintype.card S : ℝ)⁻¹)
    simpa [towardsUniform] using h3
  refine tendsto_nhds_unique ((hG q hq).tendsto.comp h1) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (Nat.one_div_le_one_div (Nat.zero_le n)).trans (by norm_num)
  exact (h ⟨_, towardsUniform_mem hq Nat.one_div_pos_of_nat.le hn⟩ fun s =>
    towardsUniform_pos hq Nat.one_div_pos_of_nat hn s).symm

/-! ### Proposition 6.11 -/

/-- Every UPS cost is bounded: `L` is continuous on a compact set. -/
theorem IsUPS.bounded {c : CostFunction S} (h : IsUPS c) :
    ∃ C : ℝ, ∀ μ, c μ ≤ ENNReal.ofReal C := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn h2
  refine ⟨C + C, fun μ => ?_⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (h3 μ).1, (h3 μ).2, expect_sub_const μ h2]
  · have h4 := expect_mono μ h2 (continuousOn_const (c := C)) fun q hq =>
      (le_abs_self _).trans (hC q hq)
    rw [expect_const] at h4
    have h5 := neg_abs_le (L (barycenter μ))
    have h6 := hC _ (barycenter_mem μ)
    rw [Real.norm_eq_abs] at h6
    linarith
  · have h4 := (norm_nonneg _).trans (hC _ (barycenter_mem μ))
    linarith

/-- The convergence in Appendix A.6.1 (Strzalecki, p. 171): if the prior converges to the certainty
of a state, then the UPS cost of full information converges to zero. -/
theorem claim_A_6_cost_vanishes {L : (S → ℝ) → ℝ} (hL : ContinuousOn L (beliefSet S)) (s : S) :
    Tendsto (fun p : beliefSet S => expect (fullLaw p) L - L p)
      (𝓝 ⟨certainty s, certainty_mem s⟩) (𝓝 0) := by
  classical
  have h1 : Continuous fun p : beliefSet S => expect (fullLaw p) L - L p :=
    ((continuous_expect hL).comp continuous_fullLaw).sub (continuous_restrict hL)
  have h2 := h1.tendsto ⟨certainty s, certainty_mem s⟩
  have h3 : expect (fullLaw ⟨certainty s, certainty_mem s⟩) L - L (certainty s) = 0 := by
    rw [expect_fullLaw _ hL]
    simp [certainty]
  dsimp only at h2
  rwa [h3] at h2

/-- A prior-independent UPS cost is zero. -/
theorem IsUPS.eq_zero_of_priorIndependent {c : CostFunction S} (h : IsUPS c)
    (hpi : PriorIndependent c) (μ : Law S) : c μ = 0 := by
  classical
  obtain ⟨L, h1, h2, h3⟩ := h
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h4 := (barycenter_mem μ).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h4
    exact zero_ne_one h4
  let G : (S → ℝ) → ℝ := fun q => ∑ s, q s * L (certainty s) - L q
  have hG : ContinuousOn G (beliefSet S) := (continuousOn_finsetSum _ fun s _ =>
    (continuousOn_coord s).mul continuousOn_const).sub h2
  have hc : ∀ p : beliefSet S, (c (fullLaw p)).toReal = G p := fun p => by
    rw [(h3 _).2, expect_sub_const _ h2, barycenter_fullLaw, expect_fullLaw p h2]
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  have hu : FullSupport u := fun _ => (uniform_mem S).2
  have h4 : ∀ p : beliefSet S, FullSupport p → G p = G u := by
    intro p hp
    have h5 := hpi _ inferInstance (fullExperiment (Fintype.equivFin S))
      (isExperiment_full (Fintype.equivFin S)) p u hp hu
    rw [experimentLaw_full, experimentLaw_full] at h5
    rw [← hc, ← hc, h5]
  have h5 : ∀ q ∈ beliefSet S, G q = G u := fun q hq => eq_of_fullSupport hG h4 hq
  have h6 : G u = 0 := by
    obtain ⟨s⟩ := hS
    rw [← h5 _ (certainty_mem s)]
    simp [G, certainty]
  have h7 : ∀ q ∈ beliefSet S, L q = ∑ s, q s * L (certainty s) := fun q hq => by
    have h8 := (h5 q hq).trans h6
    exact (sub_eq_zero.1 h8).symm
  have h8 : (c μ).toReal = 0 := by
    rw [(h3 μ).2, expect_sub_const μ h2, expect_congr μ h7,
      expect_linear μ fun s => L (certainty s), h7 _ (barycenter_mem μ), sub_self]
  exact ((ENNReal.toReal_eq_zero_iff _).1 h8).resolve_right (h3 μ).1

/-- **Proposition 6.11** (Strzalecki, p. 91): if `c ≠ 0` is UPS, then it is prior-dependent. The
book assumes also that `c` is bounded, which is true by `IsUPS.bounded`. -/
theorem proposition_6_11 {c : CostFunction S} (h : IsUPS c) (h0 : ∃ μ, c μ ≠ 0) :
    ¬ PriorIndependent c := fun hpi => by
  obtain ⟨μ, hμ⟩ := h0
  exact hμ (h.eq_zero_of_priorIndependent hpi μ)

/-! ### Finiteness and lower semicontinuity are needed -/

/-- The sum of the squares of the probabilities. -/
def squareSum (q : S → ℝ) : ℝ := ∑ s, q s ^ 2

theorem continuous_squareSum : Continuous (squareSum (S := S)) :=
  continuous_finsetSum _ fun s _ => (continuous_apply s).pow 2

theorem convexOn_squareSum : ConvexOn ℝ (beliefSet S) squareSum := by
  refine ⟨convex_beliefSet S, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [squareSum, smul_eq_mul, Finset.mul_sum, Pi.add_apply, Pi.smul_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x s - y s))]

/-- The variance of the posterior is the UPS cost with the sum of squares. -/
theorem expect_sq_dist (μ : Law S) : expect μ (fun q => ∑ s, (q s - barycenter μ s) ^ 2) =
    expect μ squareSum - squareSum (barycenter μ) := by
  have h1 : ∀ q : S → ℝ, ∑ s, (q s - barycenter μ s) ^ 2 =
      squareSum q - (∑ s, q s * (2 * barycenter μ s) - squareSum (barycenter μ)) := fun q => by
    simp only [squareSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ContinuousOn (fun q : S → ℝ => ∑ s, q s * (2 * barycenter μ s)) (beliefSet S) :=
    continuousOn_finsetSum _ fun s _ => (continuousOn_coord s).mul continuousOn_const
  have h4 : ContinuousOn (fun q : S → ℝ => ∑ s, q s * (2 * barycenter μ s) -
      squareSum (barycenter μ)) (beliefSet S) := h2.sub continuousOn_const
  simp only [h1]
  rw [expect_sub μ continuous_squareSum.continuousOn h4,
    expect_sub μ h2 continuousOn_const, expect_const, expect_linear]
  have h3 : ∑ s, barycenter μ s * (2 * barycenter μ s) = 2 * squareSum (barycenter μ) := by
    rw [squareSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h3]
  ring

/-- A law with variance zero is the certainty of its mean. -/
theorem eq_pointLaw_of_upsCost {μ : Law S} {p : beliefSet S} (hp : barycenter μ = p)
    (h : upsCost squareSum μ = 0) : μ = pointLaw p := by
  have h1 : expect μ (fun q => ∑ s, (q s - barycenter μ s) ^ 2) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun q => Finset.sum_nonneg fun s _ => sq_nonneg _)
    rw [expect_sq_dist]
    exact ENNReal.ofReal_eq_zero.1 h
  have hc : ContinuousOn (fun q : S → ℝ => ∑ s, (q s - barycenter μ s) ^ 2) (beliefSet S) :=
    (continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).sub continuous_const).pow 2).continuousOn
  have h2 := (integral_eq_zero_iff_of_nonneg
    (fun q => Finset.sum_nonneg fun s _ => sq_nonneg _) (integrable_law μ hc)).1 h1
  refine law_ext fun φ hφ => ?_
  rw [expect_pointLaw p hφ]
  have h3 : ∀ᵐ q : beliefSet S ∂(μ : Measure (beliefSet S)), φ q = φ p := by
    filter_upwards [h2] with q hq
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 hq
    congr 1
    funext s
    rw [← hp]
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h4 s (Finset.mem_univ s)))
  rw [expect, integral_congr_ae h3]
  simp

/-- The cost that is zero for no information and infinite for all other information, as `∞` times a
UPS cost. -/
noncomputable def forbiddenCost : CostFunction S := fun μ => ⊤ * upsCost squareSum μ

theorem forbiddenCost_top {μ : Law S} (h : upsCost squareSum μ ≠ 0) : forbiddenCost μ = ⊤ :=
  ENNReal.top_mul h

theorem continuous_upsCost {L : (S → ℝ) → ℝ} (h : ContinuousOn L (beliefSet S)) :
    Continuous (upsCost L) := by
  have h1 : Continuous fun μ : Law S => L (barycenter μ) := by
    have h2 : Continuous fun μ : Law S => (⟨barycenter μ, barycenter_mem μ⟩ : beliefSet S) :=
      continuous_barycenter.subtype_mk _
    exact (continuous_restrict h).comp h2
  exact ENNReal.continuous_ofReal.comp ((continuous_expect h).sub h1)

/-- A law whose mean is certain of a state is the certainty of this belief. -/
theorem eq_pointLaw_of_certainty {μ : Law S} {s : S} (h : barycenter μ = certainty s) :
    μ = pointLaw ⟨certainty s, certainty_mem s⟩ := by
  classical
  refine eq_pointLaw_of_upsCost h (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 ?_))
  have h1 := moreInformative_fullLaw μ (p := ⟨certainty s, certainty_mem s⟩) h _
    convexOn_squareSum (continuous_squareSum (S := S)).continuousOn
  refine h1.trans (le_of_eq ?_)
  rw [expect_fullLaw _ continuous_squareSum.continuousOn, h]
  simp [certainty]

/-- **The argument of Appendix A.6.1** (Strzalecki, p. 171): fix an experiment `β`, and let the
priors `p n` converge to the certainty of the state `s`. Then the laws `p n ⊕ β` converge to the
point mass at this certainty, and the UPS cost of `β` converges to zero. -/
theorem claim_A_6_laws_converge {M : Type*} [Fintype M] {β : S → M → ℝ} (hβ : IsExperiment β)
    {s : S} {p : ℕ → beliefSet S} (h : Tendsto p atTop (𝓝 ⟨certainty s, certainty_mem s⟩)) :
    Tendsto (fun n => experimentLaw (p n) β hβ) atTop
        (𝓝 (pointLaw ⟨certainty s, certainty_mem s⟩)) ∧
      ∀ L : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) L → ContinuousOn L (beliefSet S) →
        Tendsto (fun n => upsCost L (experimentLaw (p n) β hβ)) atTop (𝓝 0) := by
  have hcomp := compactSpace_law S
  have h1 : Tendsto (fun n => experimentLaw (p n) β hβ) atTop
      (𝓝 (pointLaw ⟨certainty s, certainty_mem s⟩)) := by
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => Set.mem_univ _) fun μ _ hμ => eq_pointLaw_of_certainty ?_
    have h2 := hμ.tendsto_comp (continuous_barycenter.tendsto μ)
    have h3 : Tendsto (barycenter ∘ fun n => experimentLaw (p n) β hβ) atTop
        (𝓝 (certainty s)) := by
      refine ((continuous_subtype_val.tendsto _).comp h).congr fun n => ?_
      exact (barycenter_experimentLaw (p n) hβ).symm
    exact eq_of_nhds_neBot (h2.neBot.mono (inf_le_inf_left _ h3))
  refine ⟨h1, fun L hL hL' => ?_⟩
  have h2 := ((continuous_upsCost hL').tendsto _).comp h1
  rwa [(isUPS_upsCost hL hL').isPS.properties.2.2.1] at h2

/-- The two equally likely states. -/
noncomputable def halfBelief : beliefSet (Fin 2) :=
  ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num⟩⟩

/-- **Propositions 6.10 and 6.12 need finite values** (Strzalecki, p. 91): there is a normalized,
Blackwell-monotone and lower semicontinuous cost function that is indifferent to randomization and
to sequential learning, but is not PS, and so not UPS: no information is free and all other
information has an infinite cost. -/
theorem proposition_6_12_printed_false : ∃ c : CostFunction (Fin 2), BlackwellMonotone c ∧
    Normalized c ∧ LowerSemicontinuous c ∧ IndifferentToRandomization c ∧
      IndifferentToSequentialLearning c ∧ ¬ IsPS c := by
  have hu := isUPS_upsCost (convexOn_squareSum (S := Fin 2)) continuous_squareSum.continuousOn
  obtain ⟨-, h2, h3, -⟩ := hu.isPS.properties
  refine ⟨forbiddenCost, fun μ ν h => mul_le_mul' le_rfl (h2 μ ν h), fun p => ?_, ?_,
    fun a h0 h1 μ ν h => ?_, fun I _ w hw q ν h => ?_, fun h => ?_⟩
  · rw [forbiddenCost, h3, mul_zero]
  · intro μ y hy
    have h4 : upsCost squareSum μ ≠ 0 := fun h4 => by
      rw [forbiddenCost, h4, mul_zero] at hy
      exact not_lt_zero hy
    have h5 : y < ⊤ := lt_of_lt_of_le hy le_top
    have h6 := (continuous_upsCost (S := Fin 2) continuous_squareSum.continuousOn).tendsto μ
    filter_upwards [h6.eventually_ne h4] with ν hν
    rwa [forbiddenCost_top hν]
  · simp only [forbiddenCost]
    rw [hu.isPS.indifferentToRandomization a h0 h1 μ ν h, mul_add, mul_left_comm,
      mul_left_comm ⊤ (ENNReal.ofReal (1 - a))]
  · simp only [forbiddenCost]
    rw [hu.indifferentToSequentialLearning I inferInstance w hw q ν h, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · refine h.properties.1 (fullLaw halfBelief) (forbiddenCost_top ?_)
    rw [upsCost, barycenter_fullLaw, expect_fullLaw _ continuous_squareSum.continuousOn]
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    simp [squareSum, certainty, halfBelief]
    norm_num

/-- The powers `|q₀ - q₁|^(n+1)`, which decrease to the indicator function of the two vertices. -/
noncomputable def gapPower (n : ℕ) (q : Fin 2 → ℝ) : ℝ := |q 0 - q 1| ^ (n + 1)

theorem continuous_gapPower (n : ℕ) : Continuous (gapPower n) :=
  ((continuous_apply 0).sub (continuous_apply 1)).abs.pow _

theorem convexOn_gapPower (n : ℕ) : ConvexOn ℝ (beliefSet (Fin 2)) (gapPower n) := by
  have h1 : ConvexOn ℝ (beliefSet (Fin 2)) fun q : Fin 2 → ℝ => |q 0 - q 1| := by
    refine ⟨convex_beliefSet _, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0 - (a * x 1 + b * y 1)| =
          |a * (x 0 - x 1) + b * (y 0 - y 1)| := by congr 1; ring
      _ ≤ |a * (x 0 - x 1)| + |b * (y 0 - y 1)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact h1.pow (fun q _ => abs_nonneg _) (n + 1)

open Classical in
/-- The indicator function of the two vertices of the simplex. -/
noncomputable def vertexIndicator (q : Fin 2 → ℝ) : ℝ := if |q 0 - q 1| = 1 then 1 else 0

theorem gap_le_one {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) : |q 0 - q 1| ≤ 1 := by
  have h1 := hq.2
  rw [Fin.sum_univ_two] at h1
  have h2 := hq.1 0
  have h3 := hq.1 1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_gapPower {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    Tendsto (fun n => gapPower n q) atTop (𝓝 (vertexIndicator q)) := by
  classical
  by_cases h : |q 0 - q 1| = 1
  · have h1 : ∀ n, gapPower n q = 1 := fun n => by rw [gapPower, h, one_pow]
    have h2 : vertexIndicator q = 1 := ite_eq_left h
    simp only [h1, h2]
    exact tendsto_const_nhds
  · have h2 : vertexIndicator q = 0 := ite_eq_right h
    rw [h2]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (lt_of_le_of_ne (gap_le_one hq) h)).comp (tendsto_add_atTop_nat 1)

/-- The probability of learning the state exactly, if it is not known from the start. -/
noncomputable def certaintyCost : CostFunction (Fin 2) :=
  fun μ => ENNReal.ofReal (expect μ vertexIndicator - vertexIndicator (barycenter μ))

theorem tendsto_certaintyCost (μ : Law (Fin 2)) :
    Tendsto (fun n => upsCost (gapPower n) μ) atTop (𝓝 (certaintyCost μ)) := by
  refine ENNReal.tendsto_ofReal (Tendsto.sub ?_ (tendsto_gapPower (barycenter_mem μ)))
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_law μ (continuous_gapPower n).continuousOn).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun q => ?_)
    (Eventually.of_forall fun q => tendsto_gapPower q.2)
  rw [Real.norm_eq_abs, gapPower, abs_pow, abs_abs]
  exact pow_le_one₀ (abs_nonneg _) (gap_le_one q.2)

/-- The two beliefs that give the probability `t` to one of the two states, with equal weights. -/
noncomputable def symmetricLaw (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law (Fin 2) :=
  finiteBeliefLaw (coinWeight (1 / 2)) (coinWeight_mem (by norm_num) (by norm_num)) fun b =>
    if b then binaryBelief t h0 h1 else binaryBelief (1 - t) (by linarith) (by linarith)

theorem barycenter_symmetricLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    barycenter (symmetricLaw t h0 h1) = halfBelief := by
  funext s
  rw [symmetricLaw, barycenter, expect_finiteBeliefLaw _ _ (continuousOn_coord s)]
  fin_cases s <;> simp [coinWeight, binaryBelief, halfBelief] <;> ring

theorem certaintyCost_symmetricLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    certaintyCost (symmetricLaw t h0 h1) = if t = 0 ∨ t = 1 then 1 else 0 := by
  classical
  refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
  have h2 : ∀ n, upsCost (gapPower n) (symmetricLaw t h0 h1) =
      ENNReal.ofReal (|1 - 2 * t| ^ (n + 1)) := by
    intro n
    have e1 : 1 - t - t = 1 - 2 * t := by ring
    have e2 : |1 - (1 - t) - (1 - t)| = |1 - 2 * t| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [upsCost, barycenter_symmetricLaw, symmetricLaw,
      expect_finiteBeliefLaw _ _ (continuous_gapPower n).continuousOn]
    congr 1
    simp only [Fintype.sum_bool, coinWeight, gapPower, binaryBelief, halfBelief, ↓reduceIte,
      Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, sub_self, abs_zero]
    rw [zero_pow (Nat.succ_ne_zero n)]
    ring
  simp only [h2]
  by_cases h : t = 0 ∨ t = 1
  · have h3 : |1 - 2 * t| = 1 := by
      rcases h with rfl | rfl <;> norm_num
    simp only [h3, one_pow, ENNReal.ofReal_one, ite_eq_left h]
    exact tendsto_const_nhds
  · rw [ite_eq_right h, ← ENNReal.ofReal_zero]
    rw [not_or] at h
    have h3 : 0 < t := lt_of_le_of_ne h0 (Ne.symm h.1)
    have h4 : t < 1 := lt_of_le_of_ne h1 h.2
    refine ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (abs_lt.2 ⟨?_, ?_⟩)).comp (tendsto_add_atTop_nat 1)) <;> linarith

/-- **Propositions 6.10 and 6.12 need lower semicontinuity**: there is a normalized,
Blackwell-monotone cost function with values in `[0, 1]` that is indifferent to randomization and
to sequential learning, but is not PS: the probability of learning the state exactly. -/
theorem proposition_6_12_lsc_needed : ∃ c : CostFunction (Fin 2), FiniteCost c ∧
    BlackwellMonotone c ∧ Normalized c ∧ IndifferentToRandomization c ∧
      IndifferentToSequentialLearning c ∧ ¬ IsPS c := by
  have hu : ∀ n, IsUPS (upsCost (gapPower n)) := fun n =>
    isUPS_upsCost (convexOn_gapPower n) (continuous_gapPower n).continuousOn
  refine ⟨certaintyCost, fun _ => ENNReal.ofReal_ne_top, fun μ ν h => ?_, fun p => ?_,
    fun a h0 h1 μ ν h => ?_, fun I _ w hw q ν h => ?_, fun h => ?_⟩
  · exact le_of_tendsto_of_tendsto' (tendsto_certaintyCost ν) (tendsto_certaintyCost μ) fun n =>
      (hu n).isPS.properties.2.1 μ ν h
  · refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
    simp only [(hu _).isPS.properties.2.2.1 p]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
    simp only [(hu _).isPS.indifferentToRandomization a h0 h1 μ ν h]
    exact (ENNReal.Tendsto.const_mul (tendsto_certaintyCost μ) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (tendsto_certaintyCost ν) (Or.inr ENNReal.ofReal_ne_top))
  · refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
    simp only [(hu _).indifferentToSequentialLearning I inferInstance w hw q ν h]
    exact (tendsto_certaintyCost _).add (tendsto_finsetSum _ fun i _ =>
      ENNReal.Tendsto.const_mul (tendsto_certaintyCost _) (Or.inr ENNReal.ofReal_ne_top))
  · have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n => by
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hb : ∀ (t : ℕ → ℝ) (h2 : ∀ n, 0 ≤ t n) (h3 : ∀ n, t n ≤ 1) (t₀ : ℝ) (h4 : 0 ≤ t₀)
        (h5 : t₀ ≤ 1), Tendsto t atTop (𝓝 t₀) →
          Tendsto (fun n => binaryBelief (t n) (h2 n) (h3 n)) atTop
            (𝓝 (binaryBelief t₀ h4 h5)) := by
      intro t h2 h3 t₀ h4 h5 ht
      refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun s => ?_)
      fin_cases s
      · simpa [binaryBelief] using ht.const_sub 1
      · simpa [binaryBelief] using ht
    have h1 : Tendsto (fun n : ℕ => symmetricLaw _ (hn n).1.le (hn n).2.le) atTop
        (𝓝 (symmetricLaw 0 le_rfl zero_le_one)) := by
      refine tendsto_finiteBeliefLaw (fun _ => tendsto_const_nhds) fun b => ?_
      cases b
      · exact hb _ (fun n => by have := (hn n).2; linarith) (fun n => by
          have := (hn n).1; linarith) _ (by norm_num) (by norm_num) (h0.const_sub 1)
      · exact hb _ (fun n => (hn n).1.le) (fun n => (hn n).2.le) _ le_rfl zero_le_one h0
    have h2 : Tendsto (fun n : ℕ => symmetricLaw _ (hn n).1.le (hn n).2.le) atTop
        (𝓝[{μ | barycenter μ = halfBelief}] (symmetricLaw 0 le_rfl zero_le_one)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n =>
        barycenter_symmetricLaw (hn n).1.le (hn n).2.le⟩
    have h3 : 0 < certaintyCost (symmetricLaw 0 le_rfl zero_le_one) := by
      rw [certaintyCost_symmetricLaw]
      simp
    obtain ⟨n, h4⟩ := (h2.eventually (h.properties.2.2.2 halfBelief _
      (barycenter_symmetricLaw le_rfl zero_le_one) 0 h3)).exists
    rw [certaintyCost_symmetricLaw, ite_eq_right (not_or.2 ⟨(hn n).1.ne', (hn n).2.ne⟩)] at h4
    exact lt_irrefl _ h4

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Relative entropy on finite sets

Strzalecki, *Stochastic Choice Theory*, p. 92. `relEntropy a b = ∑ x, a x log (a x / b x)` is the
relative entropy, or Kullback-Leibler divergence, of two finite distributions, with the natural
logarithm and the convention `0 log 0 = 0`. It is a real number, and it is the divergence if `a` is
absolutely continuous with respect to `b`; `Divergences.lean` has the version with the value `∞`.
The main result is Gibbs' inequality with its case of equality.
-/

namespace Strzalecki.RationalInattention

open BayesianChoice

variable {K : Type*} [Fintype K]

/-- The relative entropy `∑ x, a x log (a x / b x)`. -/
noncomputable def relEntropy (a b : K → ℝ) : ℝ := ∑ x, a x * Real.log (a x / b x)

/-- One term of Gibbs' inequality. -/
theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h1 | h1
  · rw [← h1, zero_mul, zero_sub]
    exact neg_nonpos.2 hb
  have h2 : 0 < b := lt_of_le_of_ne hb fun h3 => h1.ne' (h h3.symm)
  have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [← inv_div, Real.log_inv]
  have h4 : a * (b / a) = b := mul_div_cancel₀ b h1.ne'
  nlinarith [mul_le_mul_of_nonneg_left h3 h1.le]

/-- Equality in one term of Gibbs' inequality. -/
theorem eq_of_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0)
    (he : a * Real.log (a / b) = a - b) : a = b := by
  rcases ha.eq_or_lt with h1 | h1
  · rw [← h1, zero_mul, zero_sub] at he
    linarith
  have h2 : 0 < b := lt_of_le_of_ne hb fun h3 => h1.ne' (h h3.symm)
  by_contra hne
  have h3 := Real.log_lt_sub_one_of_pos (div_pos h2 h1) fun h4 =>
    hne ((div_eq_one_iff_eq h1.ne').1 h4).symm
  rw [← inv_div, Real.log_inv] at he
  have h4 : a * (b / a) = b := mul_div_cancel₀ b h1.ne'
  nlinarith [mul_lt_mul_of_pos_left h3 h1]

/-- **Gibbs' inequality**: relative entropy is nonnegative. -/
theorem relEntropy_nonneg {a b : K → ℝ} (ha : a ∈ beliefSet K) (hb : b ∈ beliefSet K)
    (h : ∀ x, b x = 0 → a x = 0) : 0 ≤ relEntropy a b := by
  have h1 : ∑ x, (a x - b x) ≤ relEntropy a b :=
    Finset.sum_le_sum fun x _ => sub_le_mul_log_div (ha.1 x) (hb.1 x) (h x)
  rwa [Finset.sum_sub_distrib, ha.2, hb.2, sub_self] at h1

/-- **Equality in Gibbs' inequality**: relative entropy is zero only for equal distributions. -/
theorem eq_of_relEntropy_eq_zero {a b : K → ℝ} (ha : a ∈ beliefSet K) (hb : b ∈ beliefSet K)
    (h : ∀ x, b x = 0 → a x = 0) (h0 : relEntropy a b = 0) : a = b := by
  have h1 : ∑ x, (a x - b x) = relEntropy a b := by
    rw [Finset.sum_sub_distrib, ha.2, hb.2, sub_self, h0]
  have h2 := (Finset.sum_eq_sum_iff_of_le fun x _ =>
    sub_le_mul_log_div (ha.1 x) (hb.1 x) (h x)).1 h1
  exact funext fun x => eq_of_mul_log_div (ha.1 x) (hb.1 x) (h x) (h2 x (Finset.mem_univ x)).symm

theorem relEntropy_self (a : K → ℝ) : relEntropy a a = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : a x = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mutual information

Strzalecki, *Stochastic Choice Theory*, Section 6.3 (p. 88). `miCost κ` is mutual information in
the natural logarithm, times `κ` (the book has the letter lambda). `definition_6_5` is the
definition in the book, with logarithms to the base 2; it is `miCost (κ / log 2)`.

* `equation_6_4`: the double sum over states and messages is the expected reduction of entropy.
* `isUPS_miCost` and `proposition_6_11_mutual_information`: mutual information is UPS, with minus
  the entropy as the convex function, so it depends on the prior.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-- The entropy of a belief, with natural logarithms. -/
noncomputable def entropy (q : S → ℝ) : ℝ := ∑ s, Real.negMulLog (q s)

/-- The entropy of a belief as printed (Strzalecki, p. 88), with logarithms to the base 2. -/
noncomputable def entropyTwo (q : S → ℝ) : ℝ := -∑ s, q s * Real.logb 2 (q s)

/-- The two entropies differ by the factor `log 2`. -/
theorem entropyTwo_eq (q : S → ℝ) : entropyTwo q = entropy q / Real.log 2 := by
  simp only [entropyTwo, entropy, Real.logb, Real.negMulLog, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem continuous_entropy : Continuous (entropy (S := S)) :=
  continuous_finsetSum _ fun s _ => Real.continuous_negMulLog.comp (continuous_apply s)

theorem convexOn_neg_entropy : ConvexOn ℝ (beliefSet S) fun q => -entropy q := by
  refine ⟨convex_beliefSet S, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [entropy, smul_eq_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := Real.concaveOn_negMulLog.2 (hx.1 s) (hy.1 s) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **The entropy is not negative**; it is zero for a belief that is certain. -/
theorem entropy_nonneg {q : S → ℝ} (hq : q ∈ beliefSet S) : 0 ≤ entropy q :=
  Finset.sum_nonneg fun s _ => Real.negMulLog_nonneg (hq.1 s)
    ((Finset.single_le_sum (fun t _ => hq.1 t) (Finset.mem_univ s)).trans hq.2.le)

theorem entropy_certainty (s : S) : entropy (certainty s) = 0 := by
  classical
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : t = s <;> simp [certainty, h]

/-! ### The cost function -/

/-- **Mutual information as a cost function**, with natural logarithms and the parameter `κ`: the
expected reduction of entropy, times `κ`. -/
noncomputable def miCost (κ : ℝ) : CostFunction S := upsCost fun q => κ * -entropy q

theorem continuousOn_mi (κ : ℝ) : ContinuousOn (fun q : S → ℝ => κ * -entropy q) (beliefSet S) :=
  (continuous_const.mul continuous_entropy.neg).continuousOn

/-- Mutual information is UPS, with minus the entropy as the convex function (p. 90). -/
theorem isUPS_miCost {κ : ℝ} (hκ : 0 ≤ κ) : IsUPS (miCost (S := S) κ) :=
  isUPS_upsCost (convexOn_neg_entropy.smul hκ) (continuousOn_mi κ)

/-- The value of the cost: `κ ∫ [H(p_μ) - H(q)] μ(dq)`. -/
theorem toReal_miCost {κ : ℝ} (hκ : 0 ≤ κ) (μ : Law S) :
    (miCost κ μ).toReal = κ * expect μ fun q => entropy (barycenter μ) - entropy q := by
  have h1 := map_barycenter_le μ (convexOn_neg_entropy.smul hκ) (continuousOn_mi κ)
  simp only [smul_eq_mul] at h1
  rw [miCost, upsCost, ENNReal.toReal_ofReal (sub_nonneg.2 h1),
    expect_const_mul μ κ,
    expect_neg μ entropy,
    expect_sub μ continuousOn_const continuous_entropy.continuousOn, expect_const]
  ring

/-- **Definition 6.5** (Strzalecki, p. 88) as printed, with the entropy to the base 2. -/
noncomputable def definition_6_5 (κ : ℝ) : CostFunction S := fun μ =>
  ENNReal.ofReal (κ * expect μ fun q => entropyTwo (barycenter μ) - entropyTwo q)

/-- The base of the logarithm only changes the parameter. -/
theorem definition_6_5_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    definition_6_5 (S := S) κ = miCost (κ / Real.log 2) := by
  have h2 : 0 ≤ κ / Real.log 2 := div_nonneg hκ (Real.log_nonneg one_le_two)
  funext μ
  rw [← ENNReal.ofReal_toReal ((isUPS_miCost h2).choose_spec.2.2 μ).1, toReal_miCost h2,
    definition_6_5]
  congr 1
  simp only [entropyTwo_eq]
  have h3 : (fun q : S → ℝ => entropy (barycenter μ) / Real.log 2 - entropy q / Real.log 2) =
      fun q => (Real.log 2)⁻¹ * (entropy (barycenter μ) - entropy q) := by
    funext q
    ring
  rw [h3, expect_const_mul μ (Real.log 2)⁻¹]
  ring

/-! ### Mutual information of a joint distribution -/

/-- The mutual information between the state and the message for the prior `p` and the experiment
`β`: the relative entropies of the `β s` to the distribution of messages, averaged with `p`. -/
noncomputable def mutualInformation {M : Type*} [Fintype M] (p : S → ℝ) (β : S → M → ℝ) : ℝ :=
  ∑ s, p s * relEntropy (β s) (messageProb p β)

/-- `mutualInformation` is the double sum (6.4) (Strzalecki, p. 88) for the joint distribution
`P(s, m) = p(s) β(m | s)`. -/
theorem mutualInformation_eq {M : Type*} [Fintype M] (p : S → ℝ) (β : S → M → ℝ) :
    mutualInformation p β =
      ∑ s, ∑ m, p s * β s m * Real.log (p s * β s m / (p s * messageProb p β m)) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [relEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : p s = 0
  · simp [h]
  · rw [mul_div_mul_left _ _ h, mul_assoc]

theorem messageProb_mul_entropy {M : Type*} {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    {m : M} (hβ : ∀ s, 0 ≤ β s m) : messageProb p β m * -entropy (posterior p β m) =
      ∑ s, p s * β s m * Real.log (p s * β s m / messageProb p β m) := by
  rw [entropy, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := messageProb_mul_posterior hp.1 hβ s
  rw [Real.negMulLog, neg_mul, neg_neg, ← mul_assoc, h1]
  by_cases h : messageProb p β m = 0
  · rw [← h1, h, zero_mul, zero_mul, zero_mul]
  · rw [posterior_eq_div h]

/-- **Equation (6.4)** (Strzalecki, p. 88): the mutual information between the state and the message
is the expected reduction of entropy. -/
theorem equation_6_4 {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) :
    expect (experimentLaw p β hβ) (fun q => entropy (p : S → ℝ) - entropy q) =
      ∑ s, ∑ m, (p : S → ℝ) s * β s m * Real.log ((p : S → ℝ) s * β s m /
        ((p : S → ℝ) s * messageProb (p : S → ℝ) β m)) := by
  have h1 : expect (experimentLaw p β hβ) entropy =
      -∑ s, ∑ m, (p : S → ℝ) s * β s m *
        Real.log ((p : S → ℝ) s * β s m / messageProb (p : S → ℝ) β m) := by
    rw [expect_experimentLaw p hβ continuous_entropy.continuousOn, Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← messageProb_mul_entropy p.2 fun s => (hβ s).1 m]
    ring
  have h2 : entropy (p : S → ℝ) =
      -∑ s, ∑ m, (p : S → ℝ) s * β s m * Real.log ((p : S → ℝ) s) := by
    rw [entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hβ s).2, mul_one, Real.negMulLog, neg_mul]
  rw [expect_sub _ continuousOn_const continuous_entropy.continuousOn, expect_const, h1, h2,
    neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (p : S → ℝ) s * β s m = 0
  · rw [h, zero_mul, zero_mul, zero_mul, sub_self]
  · have h3 : (p : S → ℝ) s ≠ 0 := left_ne_zero_of_mul h
    have h4 : messageProb (p : S → ℝ) β m ≠ 0 := by
      intro h5
      rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (p.2.1 t) ((hβ t).1 m)] at h5
      exact h (h5 s (Finset.mem_univ s))
    rw [Real.log_div h h4, Real.log_div h (mul_ne_zero h3 h4), Real.log_mul h3 h4]
    ring

/-- The cost of an experiment is `κ` times the mutual information of the state and the message. -/
theorem toReal_miCost_experimentLaw {M : Type*} [Fintype M] {κ : ℝ} (hκ : 0 ≤ κ) (p : beliefSet S)
    {β : S → M → ℝ} (hβ : IsExperiment β) :
    (miCost κ (experimentLaw p β hβ)).toReal = κ * mutualInformation (p : S → ℝ) β := by
  rw [toReal_miCost hκ, barycenter_experimentLaw, equation_6_4 p hβ, mutualInformation_eq]

/-- Mutual information is not zero if there are at least two states. -/
theorem miCost_ne_zero {κ : ℝ} (hκ : 0 < κ) [Nontrivial S] :
    ∃ μ : Law S, miCost κ μ ≠ 0 := by
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  refine ⟨fullLaw u, fun h => ?_⟩
  have h1 := toReal_miCost hκ.le (fullLaw u)
  rw [h, ENNReal.toReal_zero, barycenter_fullLaw,
    expect_sub _ continuousOn_const continuous_entropy.continuousOn, expect_const,
    expect_fullLaw _ continuous_entropy.continuousOn] at h1
  simp only [entropy_certainty, mul_zero, Finset.sum_const_zero, sub_zero] at h1
  have h2 : 0 < entropy (u : S → ℝ) := by
    refine Finset.sum_pos (fun s _ => ?_) Finset.univ_nonempty
    have h3 : 1 < (Fintype.card S : ℝ) := Nat.one_lt_cast.2 Fintype.one_lt_card
    change 0 < Real.negMulLog (Fintype.card S : ℝ)⁻¹
    rw [Real.negMulLog, Real.log_inv, neg_mul_neg]
    exact mul_pos (inv_pos.2 (by linarith)) (Real.log_pos h3)
  exact (mul_pos hκ h2).ne h1

/-- **Mutual information is prior-dependent** (Strzalecki, Proposition 6.11, p. 91). -/
theorem proposition_6_11_mutual_information {κ : ℝ} (hκ : 0 < κ) [Nontrivial S] :
    ¬ PriorIndependent (miCost (S := S) κ) :=
  proposition_6_11 (isUPS_miCost hκ.le) (miCost_ne_zero hκ)

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The logit rule with mutual information

Strzalecki, *Stochastic Choice Theory*, Section 6.3 (p. 89): the finite-dimensional part of
Lemma 6.6. The messages are recommendations `x : K`, the payoff of `x` in the state `s` is `u x s`,
and `r s x` is the probability of the recommendation `x` in the state `s`.

* `netPayoff_eq` is the identity behind the lemma: the payoff minus the cost of `r` is `κ` times the
  value of the problem (6.5) at any `w`, minus the relative entropy of `r` to the rule (6.6) made
  from `w`, plus the relative entropy of the average of `r` to `w`.
* `IsOptimalRule.average_isSolution`, `IsOptimalRule.eq_logitRule`: the average of an optimal rule
  solves (6.5) and the rule is (6.6); `isOptimalRule_logitRule` is the converse.
* `partition_eq_of_isSolution`, `eq_of_isSolution`: what is unique in (6.5).
* `claim_6_3_blahut_arimoto_step`: a step of the Blahut-Arimoto algorithm does not decrease (6.5).
-/

namespace Strzalecki.RationalInattention

open BayesianChoice

variable {S K : Type*} [Fintype S] [Fintype K] {κ : ℝ} {p : S → ℝ} {u : K → S → ℝ}

/-- The denominator `∑ y, w y exp (u y s / κ)` of (6.6). -/
noncomputable def partition (κ : ℝ) (u : K → S → ℝ) (w : K → ℝ) (s : S) : ℝ :=
  ∑ y, w y * Real.exp (u y s / κ)

/-- **The objective of (6.5)** (Strzalecki, p. 89). -/
noncomputable def logObjective (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (w : K → ℝ) : ℝ :=
  ∑ s, Real.log (∑ y, w y * Real.exp (u y s / κ)) * p s

/-- `w` **solves (6.5)** (Strzalecki, p. 89). -/
def IsSolution (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (w : K → ℝ) : Prop :=
  w ∈ beliefSet K ∧ ∀ w' ∈ beliefSet K, logObjective κ p u w' ≤ logObjective κ p u w

/-- **The choice probabilities (6.6)** (Strzalecki, p. 89) made from the average `w`. -/
noncomputable def logitRule (κ : ℝ) (u : K → S → ℝ) (w : K → ℝ) (s : S) (x : K) : ℝ :=
  w x * Real.exp (u x s / κ) / ∑ y, w y * Real.exp (u y s / κ)

omit [Fintype S] in
theorem partition_pos {w : K → ℝ} (hw : w ∈ beliefSet K) (s : S) : 0 < partition κ u w s := by
  have h : ∀ y, 0 ≤ w y * Real.exp (u y s / κ) := fun y =>
    mul_nonneg (hw.1 y) (Real.exp_pos _).le
  refine lt_of_le_of_ne (Finset.sum_nonneg fun y _ => h y) fun h0 => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => h y).1 h0.symm
  have h2 : ∑ y, w y = 0 := Finset.sum_eq_zero fun y hy =>
    (mul_eq_zero.1 (h1 y hy)).resolve_right (Real.exp_pos _).ne'
  rw [hw.2] at h2
  exact one_ne_zero h2

omit [Fintype S] in
theorem isExperiment_logitRule {w : K → ℝ} (hw : w ∈ beliefSet K) :
    IsExperiment (logitRule κ u w) := fun s =>
  ⟨fun x => div_nonneg (mul_nonneg (hw.1 x) (Real.exp_pos _).le) (partition_pos hw s).le, by
    simp only [logitRule, ← Finset.sum_div]
    exact div_self (partition_pos hw s).ne'⟩

omit [Fintype S] in
theorem logitRule_eq_zero {w : K → ℝ} (hw : w ∈ beliefSet K) {s : S} {x : K} :
    logitRule κ u w s x = 0 ↔ w x = 0 := by
  change w x * Real.exp (u x s / κ) / partition κ u w s = 0 ↔ w x = 0
  rw [div_eq_zero_iff, or_iff_left (partition_pos hw s).ne', mul_eq_zero,
    or_iff_left (Real.exp_pos _).ne']

/-! ### The payoff of a rule -/

/-- The expected payoff if the recommendations are followed. -/
def recommendedValue (p : S → ℝ) (u : K → S → ℝ) (r : S → K → ℝ) : ℝ :=
  ∑ x, ∑ s, p s * r s x * u x s

/-- The expected payoff minus `κ` times the mutual information. -/
noncomputable def netPayoff (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (r : S → K → ℝ) : ℝ :=
  recommendedValue p u r - κ * mutualInformation p r

/-- The rule `r` is **optimal**: it maximizes the expected payoff minus the cost. -/
def IsOptimalRule (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) (r : S → K → ℝ) : Prop :=
  IsExperiment r ∧ ∀ r', IsExperiment r' → netPayoff κ p u r' ≤ netPayoff κ p u r

/-- **The identity behind Lemma 6.6.** -/
theorem netPayoff_eq (hκ : κ ≠ 0) (hp : p ∈ beliefSet S) {r : S → K → ℝ} (hr : IsExperiment r)
    {w : K → ℝ} (hw : w ∈ beliefSet K) (h : ∀ s x, 0 < p s → w x = 0 → r s x = 0) :
    netPayoff κ p u r = κ * logObjective κ p u w -
      κ * ∑ s, p s * relEntropy (r s) (logitRule κ u w s) +
        κ * relEntropy (messageProb p r) w := by
  have h1 : logObjective κ p u w =
      ∑ s, ∑ x, p s * r s x * Real.log (partition κ u w s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hr s).2, mul_one, mul_comm]
    rfl
  have h2 : relEntropy (messageProb p r) w =
      ∑ s, ∑ x, p s * r s x * Real.log (messageProb p r x / w x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [netPayoff, recommendedValue, mutualInformation, h1, h2, Finset.sum_comm]
  simp only [relEntropy, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : p s * r s x = 0
  · rcases mul_eq_zero.1 h0 with h3 | h3 <;> simp [h3]
  have hps : 0 < p s := lt_of_le_of_ne (hp.1 s) (Ne.symm (left_ne_zero_of_mul h0))
  have hr0 : r s x ≠ 0 := right_ne_zero_of_mul h0
  have hw0 : w x ≠ 0 := fun h3 => hr0 (h s x hps h3)
  have hZ : partition κ u w s ≠ 0 := (partition_pos hw s).ne'
  have hm : messageProb p r x ≠ 0 := by
    intro h5
    rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hp.1 t) ((hr t).1 x)] at h5
    exact h0 (h5 s (Finset.mem_univ s))
  have h3 : Real.log (logitRule κ u w s x) =
      Real.log (w x) + u x s / κ - Real.log (partition κ u w s) := by
    change Real.log (w x * Real.exp (u x s / κ) / partition κ u w s) = _
    rw [Real.log_div (mul_ne_zero hw0 (Real.exp_pos _).ne') hZ,
      Real.log_mul hw0 (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_div hr0 hm, Real.log_div hr0 (fun h4 => hw0 ((logitRule_eq_zero hw).1 h4)), h3,
    Real.log_div hm hw0]
  field_simp
  ring

/-- The payoff of a rule is at most `κ` times the value of (6.5) at its average. -/
theorem netPayoff_eq_average (hκ : κ ≠ 0) (hp : p ∈ beliefSet S) {r : S → K → ℝ}
    (hr : IsExperiment r) : netPayoff κ p u r = κ * logObjective κ p u (messageProb p r) -
      κ * ∑ s, p s * relEntropy (r s) (logitRule κ u (messageProb p r) s) := by
  rw [netPayoff_eq hκ hp hr (messageProb_mem ⟨p, hp⟩ hr), relEntropy_self, mul_zero, add_zero]
  intro s x hs h0
  rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (hp.1 t) ((hr t).1 x)] at h0
  exact (mul_eq_zero.1 (h0 s (Finset.mem_univ s))).resolve_left hs.ne'

/-- The payoff of the rule (6.6). -/
theorem netPayoff_logitRule (hκ : κ ≠ 0) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (hw : w ∈ beliefSet K) : netPayoff κ p u (logitRule κ u w) =
      κ * logObjective κ p u w + κ * relEntropy (messageProb p (logitRule κ u w)) w := by
  rw [netPayoff_eq hκ hp (isExperiment_logitRule hw) hw fun s x _ h => (logitRule_eq_zero hw).2 h]
  simp only [relEntropy_self, mul_zero, Finset.sum_const_zero, sub_zero]

theorem relEntropy_logitRule_nonneg (hp : p ∈ beliefSet S) {r : S → K → ℝ} (hr : IsExperiment r)
    (s : S) : 0 ≤ p s * relEntropy (r s) (logitRule κ u (messageProb p r) s) := by
  have hw := messageProb_mem ⟨p, hp⟩ hr
  rcases (hp.1 s).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · refine mul_nonneg h.le (relEntropy_nonneg (hr s) (isExperiment_logitRule hw s) fun x h0 => ?_)
    have h1 := (logitRule_eq_zero hw).1 h0
    change messageProb p r x = 0 at h1
    rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hp.1 t) ((hr t).1 x)] at h1
    exact (mul_eq_zero.1 (h1 s (Finset.mem_univ s))).resolve_left h.ne'

theorem netPayoff_le (hκ : 0 < κ) (hp : p ∈ beliefSet S) {r : S → K → ℝ} (hr : IsExperiment r) :
    netPayoff κ p u r ≤ κ * logObjective κ p u (messageProb p r) := by
  rw [netPayoff_eq_average hκ.ne' hp hr]
  exact sub_le_self _ (mul_nonneg hκ.le (Finset.sum_nonneg fun s _ =>
    relEntropy_logitRule_nonneg hp hr s))

theorem relEntropy_average_nonneg (hp : p ∈ beliefSet S) {w : K → ℝ} (hw : w ∈ beliefSet K) :
    0 ≤ relEntropy (messageProb p (logitRule κ u w)) w := by
  refine relEntropy_nonneg (messageProb_mem ⟨p, hp⟩ (isExperiment_logitRule hw)) hw fun x h => ?_
  rw [messageProb_eq]
  exact Finset.sum_eq_zero fun s _ => by rw [(logitRule_eq_zero hw).2 h, mul_zero]

theorem le_netPayoff_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (hw : w ∈ beliefSet K) : κ * logObjective κ p u w ≤ netPayoff κ p u (logitRule κ u w) := by
  rw [netPayoff_logitRule hκ.ne' hp hw]
  exact le_add_of_nonneg_right (mul_nonneg hκ.le (relEntropy_average_nonneg hp hw))

/-! ### Optimal rules and solutions of (6.5) -/

/-- The average of an optimal rule solves (6.5). -/
theorem IsOptimalRule.average_isSolution (hκ : 0 < κ) (hp : p ∈ beliefSet S) {r : S → K → ℝ}
    (h : IsOptimalRule κ p u r) : IsSolution κ p u (messageProb p r) := by
  refine ⟨messageProb_mem ⟨p, hp⟩ h.1, fun w hw => ?_⟩
  exact le_of_mul_le_mul_left ((le_netPayoff_logitRule hκ hp hw).trans
    ((h.2 _ (isExperiment_logitRule hw)).trans (netPayoff_le hκ hp h.1))) hκ

/-- An optimal rule is the rule (6.6) for its average, in every state of positive probability. -/
theorem IsOptimalRule.eq_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {r : S → K → ℝ}
    (h : IsOptimalRule κ p u r) {s : S} (hs : 0 < p s) :
    r s = logitRule κ u (messageProb p r) s := by
  have hw := messageProb_mem ⟨p, hp⟩ h.1
  have h1 := (le_netPayoff_logitRule (u := u) hκ hp hw).trans (h.2 _ (isExperiment_logitRule hw))
  change κ * logObjective κ p u (messageProb p r) ≤ _ at h1
  rw [netPayoff_eq_average hκ.ne' hp h.1] at h1
  have h2 : ∑ s, p s * relEntropy (r s) (logitRule κ u (messageProb p r) s) ≤ 0 := by
    by_contra hn
    linarith [mul_pos hκ (not_le.1 hn)]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    relEntropy_logitRule_nonneg hp h.1 s).1 (le_antisymm h2 (Finset.sum_nonneg fun s _ =>
      relEntropy_logitRule_nonneg hp h.1 s)) s (Finset.mem_univ s)
  refine eq_of_relEntropy_eq_zero (h.1 s) (isExperiment_logitRule hw s) (fun x h0 => ?_)
    ((mul_eq_zero.1 h3).resolve_left hs.ne')
  have h4 := (logitRule_eq_zero hw).1 h0
  change messageProb p r x = 0 at h4
  rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (hp.1 t) ((h.1 t).1 x)] at h4
  exact (mul_eq_zero.1 (h4 s (Finset.mem_univ s))).resolve_left hs.ne'

/-- **The recipe works**: a solution of (6.5), plugged into (6.6), gives an optimal rule. -/
theorem isOptimalRule_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (h : IsSolution κ p u w) : IsOptimalRule κ p u (logitRule κ u w) :=
  ⟨isExperiment_logitRule h.1, fun _ hr' => (netPayoff_le hκ hp hr').trans
    ((mul_le_mul_of_nonneg_left (h.2 _ (messageProb_mem ⟨p, hp⟩ hr')) hκ.le).trans
      (le_netPayoff_logitRule hκ hp h.1))⟩

/-- The average of the rule made from a solution of (6.5) is the solution. -/
theorem average_logitRule (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (h : IsSolution κ p u w) : messageProb p (logitRule κ u w) = w := by
  have h1 := netPayoff_le (u := u) hκ hp (isExperiment_logitRule (κ := κ) (u := u) h.1)
  rw [netPayoff_logitRule hκ.ne' hp h.1] at h1
  have h0 := messageProb_mem ⟨p, hp⟩ (isExperiment_logitRule (κ := κ) (u := u) h.1)
  have h2 := mul_le_mul_of_nonneg_left (h.2 _ h0) hκ.le
  have h3 : relEntropy (messageProb p (logitRule κ u w)) w ≤ 0 := by
    by_contra hn
    have h4 := mul_pos hκ (not_le.1 hn)
    change κ * logObjective κ p u (messageProb p (logitRule κ u w)) ≤ _ at h2
    linarith
  refine eq_of_relEntropy_eq_zero h0 h.1 (fun x hx => ?_)
    (le_antisymm h3 (relEntropy_average_nonneg hp h.1))
  rw [messageProb_eq]
  exact Finset.sum_eq_zero fun s _ => by rw [(logitRule_eq_zero h.1).2 hx, mul_zero]

/-- **A step of the Blahut-Arimoto algorithm** (Strzalecki, p. 89) takes the average of the rule
(6.6) as the new `w`. It does not decrease the objective of (6.5), and the increase is at least the
relative entropy of the new to the old `w`; so the objective increases strictly unless `w` is a
fixed point. -/
theorem claim_6_3_blahut_arimoto_step (hκ : 0 < κ) (hp : p ∈ beliefSet S) {w : K → ℝ}
    (hw : w ∈ beliefSet K) :
    logObjective κ p u w + relEntropy (messageProb p (logitRule κ u w)) w ≤
      logObjective κ p u (messageProb p (logitRule κ u w)) ∧
    (messageProb p (logitRule κ u w) ≠ w →
      logObjective κ p u w < logObjective κ p u (messageProb p (logitRule κ u w))) := by
  have h1 := netPayoff_le (u := u) hκ hp (isExperiment_logitRule (κ := κ) (u := u) hw)
  rw [netPayoff_logitRule hκ.ne' hp hw, ← mul_add] at h1
  have h2 := le_of_mul_le_mul_left h1 hκ
  refine ⟨h2, fun hne => lt_of_lt_of_le (lt_add_of_pos_right _ ?_) h2⟩
  refine lt_of_le_of_ne (relEntropy_average_nonneg hp hw) fun h0 => hne ?_
  refine eq_of_relEntropy_eq_zero (messageProb_mem ⟨p, hp⟩ (isExperiment_logitRule hw)) hw
    (fun x hx => ?_) h0.symm
  rw [messageProb_eq]
  exact Finset.sum_eq_zero fun s _ => by rw [(logitRule_eq_zero hw).2 hx, mul_zero]

/-! ### Existence and uniqueness for (6.5) -/

/-- The problem (6.5) has a solution. -/
theorem exists_isSolution (κ : ℝ) (p : S → ℝ) (u : K → S → ℝ) [Nonempty K] :
    ∃ w, IsSolution κ p u w := by
  have h : ContinuousOn (logObjective κ p u) (beliefSet K) := by
    refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul (ContinuousOn.log ?_ fun w hw =>
      (partition_pos (κ := κ) (u := u) hw s).ne') continuousOn_const
    exact (continuous_finsetSum _ fun y _ =>
      (continuous_apply y).mul continuous_const).continuousOn
  obtain ⟨w, h1, h2⟩ := (isCompact_beliefSet K).exists_isMaxOn ⟨_, (uniform_mem K).1⟩ h
  exact ⟨w, h1, h2⟩

omit [Fintype S] in
theorem partition_combination (w w' : K → ℝ) (a b : ℝ) (s : S) :
    partition κ u (a • w + b • w') s = a * partition κ u w s + b * partition κ u w' s := by
  simp only [partition, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The objective of (6.5) is concave (Strzalecki, p. 90). -/
theorem concaveOn_logObjective (hp : ∀ s, 0 ≤ p s) :
    ConcaveOn ℝ (beliefSet K) (logObjective κ p u) := by
  refine ⟨convex_beliefSet K, fun w hw w' hw' a b ha hb hab => ?_⟩
  simp only [logObjective, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (partition_pos (κ := κ) (u := u) hw s)
    (partition_pos (κ := κ) (u := u) hw' s) ha hb hab
  simp only [smul_eq_mul] at h
  rw [← partition_combination] at h
  have h2 := mul_le_mul_of_nonneg_right h (hp s)
  simp only [partition] at h2
  linarith

/-- **What is unique in (6.5)**: two solutions have the same denominators in (6.6), in every state
of positive probability. -/
theorem partition_eq_of_isSolution (hp : ∀ s, 0 ≤ p s) {w w' : K → ℝ} (h : IsSolution κ p u w)
    (h' : IsSolution κ p u w') {s : S} (hs : 0 < p s) :
    partition κ u w s = partition κ u w' s := by
  by_contra hne
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have h1' : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h0 : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w' ∈ beliefSet K :=
    convex_beliefSet K h.1 h'.1 (by norm_num) (by norm_num) (by norm_num)
  have h1 : logObjective κ p u w' = logObjective κ p u w := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  have h2 : ∑ t, (1 / 2 * (Real.log (partition κ u w t) * p t) +
      1 / 2 * (Real.log (partition κ u w' t) * p t)) < logObjective κ p u
        ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w') := by
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
    · have h3 := strictConcaveOn_log_Ioi.concaveOn.2 (partition_pos (κ := κ) (u := u) h.1 t)
        (partition_pos (κ := κ) (u := u) h'.1 t) hh.le hh.le h1'
      simp only [smul_eq_mul] at h3
      rw [← partition_combination] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (hp t)
      simp only [partition] at h4 ⊢
      linarith
    · have h3 := strictConcaveOn_log_Ioi.2 (partition_pos (κ := κ) (u := u) h.1 s)
        (partition_pos (κ := κ) (u := u) h'.1 s) hne hh hh h1'
      simp only [smul_eq_mul] at h3
      rw [← partition_combination] at h3
      have h4 := mul_lt_mul_of_pos_right h3 hs
      simp only [partition] at h4 ⊢
      linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 := h.2 _ h0
  change 1 / 2 * logObjective κ p u w + 1 / 2 * logObjective κ p u w' < _ at h2
  linarith

/-- **Uniqueness in (6.5) under a condition**: if the vectors `(exp (u x s / κ))_s`, with `s` in the
support of the prior, are affinely independent, then (6.5) has only one solution. -/
theorem eq_of_isSolution (hp : ∀ s, 0 ≤ p s)
    (hi : ∀ d : K → ℝ, ∑ x, d x = 0 → (∀ s, 0 < p s → ∑ x, d x * Real.exp (u x s / κ) = 0) → d = 0)
    {w w' : K → ℝ} (h : IsSolution κ p u w) (h' : IsSolution κ p u w') : w = w' := by
  refine sub_eq_zero.1 (hi (w - w') ?_ fun s hs => ?_)
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [h.1.2, h'.1.2, sub_self]
  · have h1 := partition_eq_of_isSolution hp h h' hs
    simp only [partition] at h1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h1, sub_self]

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Experiments with arbitrary messages, and action recommendations

Strzalecki, *Stochastic Choice Theory*, Section 6.2.3 (pp. 87-88). The set `S` of states is finite,
the space of messages is any measurable space.

* `messageLaw p β q` is the law `p ⊕ β` of the posterior `q_m`. Choosing an experiment is the same
  as choosing a law with mean `p` (`equation_6_3`).
* `ActiveMenuRep c p v A hA r` is Definition 6.4 for one menu: the choice probabilities `r` come
  from the choice after a message of an optimal experiment. As in Chapter 5, ties may be broken
  depending on the message.
* `claim_6_2_recommendations`: if the cost is Blackwell-monotone, then the agent can restrict
  attention to experiments whose messages are the actions, and
  `claim_6_2_optimal_experiment_is_choice`: the choice probabilities are an optimal experiment.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory ProbabilityTheory Filter BayesianChoice RandomUtility
open scoped ENNReal

universe u

variable {X : Type u} {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {M : Type*} [MeasurableSpace M]

/-! ### The law of the posterior -/

/-- The posterior after the message `m` as a point of `Δ(S)`. -/
noncomputable def kernelBelief (q : Kernel M S) [IsMarkovKernel q] (m : M) : beliefSet S :=
  ⟨fun s => (q m).real {s}, fun _ => measureReal_nonneg, by
    simp⟩

theorem measurable_kernelBelief (q : Kernel M S) [IsMarkovKernel q] :
    Measurable (kernelBelief q) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun s =>
    (q.measurable_coe (measurableSet_singleton s)).ennreal_toReal)

theorem expectedUtility_kernelBelief (q : Kernel M S) [IsMarkovKernel q] (v : X → S → ℝ) (m : M)
    (x : X) : expectedUtility v (kernelBelief q m) x = ∫ s, v x s ∂q m := by
  rw [integral_fintype Integrable.of_finite]
  rfl

omit [MeasurableSingletonClass S] in
theorem isProbabilityMeasure_prior (p : beliefSet S) :
    IsProbabilityMeasure (finiteLaw (p : S → ℝ)) :=
  isProbabilityMeasure_finiteLaw p.2.1 p.2.2

/-- The law `p ⊕ β` of the posterior for an arbitrary space of messages (Strzalecki, p. 85); `q` is
the posterior of the prior `p` and the experiment `β`. -/
noncomputable def messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β]
    (q : Kernel M S) [IsMarkovKernel q] : Law S :=
  ⟨(β ∘ₘ finiteLaw (p : S → ℝ)).map (kernelBelief q), by
    have := isProbabilityMeasure_prior p
    exact (Measure.isProbabilityMeasure_map_iff (measurable_kernelBelief q).aemeasurable).2
      inferInstance⟩

theorem expect_messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β] (q : Kernel M S)
    [IsMarkovKernel q] {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S)) :
    expect (messageLaw p β q) φ = ∫ m, φ (kernelBelief q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) :=
  integral_map (measurable_kernelBelief q).aemeasurable
    (continuous_restrict h).aestronglyMeasurable

/-- **The martingale property** for arbitrary messages: `p ⊕ β` has the mean `p`. -/
theorem barycenter_messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β]
    (q : Kernel M S) [IsMarkovKernel q] (h : IsPosterior (finiteLaw (p : S → ℝ)) β q) :
    barycenter (messageLaw p β q) = p := by
  classical
  have := isProbabilityMeasure_prior p
  funext s
  have h1 := claim_5_1_martingale_integral h (f := Set.indicator {s} 1) Integrable.of_finite
  simp only [integral_indicator_one (measurableSet_singleton s)] at h1
  rw [barycenter, expect_messageLaw p β q (continuousOn_coord s)]
  exact h1.trans (finiteLaw_real_singleton p.2.1 s)

/-- The value of the information of an experiment, equation (6.1) for arbitrary messages. -/
theorem informedValue_messageLaw (p : beliefSet S) (β : Kernel S M) [IsMarkovKernel β]
    (q : Kernel M S) [IsMarkovKernel q] (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    informedValue v A hA (messageLaw p β q) =
      ∫ m, A.sup' hA (fun x => ∫ s, v x s ∂q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) := by
  rw [informedValue, expect_messageLaw p β q (continuous_menuValue v A hA).continuousOn]
  simp only [menuValue]
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  exact Finset.sup'_congr hA rfl fun x _ => expectedUtility_kernelBelief q v m x

/-- For finitely many messages the law is `experimentLaw`. -/
theorem messageLaw_finite {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (p : beliefSet S) {b : S → M → ℝ} (hb : IsExperiment b)
    (h1 : IsMarkovKernel (experimentKernel b))
    (h2 : IsMarkovKernel (experimentKernel (BayesianChoice.posterior (p : S → ℝ) b))) :
    messageLaw p (experimentKernel b) (experimentKernel (BayesianChoice.posterior (p : S → ℝ) b)) =
      experimentLaw p b hb := by
  have := isProbabilityMeasure_prior p
  refine law_ext fun φ hφ => ?_
  have hq : ∀ m, (kernelBelief (experimentKernel (BayesianChoice.posterior (p : S → ℝ) b)) m :
      S → ℝ) = BayesianChoice.posterior (p : S → ℝ) b m := fun m => funext fun s =>
    finiteLaw_real_singleton (posterior_mem p.2 fun s => (hb s).1 m).1 s
  rw [expect_messageLaw p _ _ hφ, expect_experimentLaw p hb hφ]
  simp only [hq]
  obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn hφ
  rw [← integral_message (C := C) (measurable_of_finite _) fun m =>
    hC _ (posterior_mem p.2 fun s => (hb s).1 m), integral_finiteLaw p.2]
  simp only [experimentKernel_apply, integral_finiteLaw (hb _), messageProb_eq, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

/-- **Every law with the mean `p` is the law of an experiment for the prior `p`** (Strzalecki,
p. 87): the message is the belief itself. -/
theorem claim_6_2_every_law {S : Type u} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : beliefSet S} {μ : Law S} (h : barycenter μ = p) :
    ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M) (q : Kernel M S)
      (_ : IsMarkovKernel β) (_ : IsMarkovKernel q),
        IsPosterior (finiteLaw (p : S → ℝ)) β q ∧ messageLaw p β q = μ := by
  classical
  have hK := isMarkovKernel_beliefKernel S
  let j : beliefSet S → ProbabilityMeasure S := fun q =>
    ⟨finiteLaw (q : S → ℝ), isProbabilityMeasure_prior q⟩
  have hj : Measurable j := by
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun E hE => ?_)
    have h1 : ∀ q : beliefSet S, finiteLaw (q : S → ℝ) E =
        ∑ s, ENNReal.ofReal ((q : S → ℝ) s) * Measure.dirac s E := fun q => by
      simp [finiteLaw]
    simp only [h1]
    exact Finset.measurable_sum _ fun s _ => (ENNReal.measurable_ofReal.comp
      ((measurable_pi_apply s).comp measurable_subtype_coe)).mul_const _
  let μ' : Measure (ProbabilityMeasure S) := (μ : Measure (beliefSet S)).map j
  have hμ' : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).2 inferInstance
  have hprior : beliefKernel S ∘ₘ μ' = finiteLaw (p : S → ℝ) := by
    have := isProbabilityMeasure_prior p
    refine Measure.ext_of_singleton fun s => ?_
    have h1 : Measurable fun q : ProbabilityMeasure S => (q : Measure S) {s} :=
      (beliefKernel S).measurable_coe (measurableSet_singleton s)
    have h2 : (beliefKernel S ∘ₘ μ') {s} = ∫⁻ q : ProbabilityMeasure S, (q : Measure S) {s} ∂μ' :=
      Measure.bind_apply (measurableSet_singleton s) (beliefKernel S).aemeasurable
    have h3 : ∀ q : beliefSet S, finiteLaw (q : S → ℝ) {s} = ENNReal.ofReal ((q : S → ℝ) s) := by
      intro q
      have := isProbabilityMeasure_prior q
      rw [← finiteLaw_real_singleton q.2.1 s, ofReal_measureReal]
    rw [h2, lintegral_map h1 hj, h3, ← h]
    refine (lintegral_congr fun q => h3 q).trans ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_law μ (continuousOn_coord s))
      (Eventually.of_forall fun q => q.2.1 s)).symm
  obtain ⟨β, hβ, h1, h2⟩ := claim_5_1_every_measure μ'
  rw [hprior] at h1 h2
  refine ⟨ProbabilityMeasure S, inferInstance, β, beliefKernel S, hβ, hK, h2, ?_⟩
  refine law_ext fun φ hφ => ?_
  have h5 : Measurable fun m => φ (kernelBelief (beliefKernel S) m) :=
    (continuous_restrict hφ).measurable.comp (measurable_kernelBelief _)
  rw [expect_messageLaw p _ _ hφ, h1, integral_map hj.aemeasurable h5.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h4 : kernelBelief (beliefKernel S) (j q) = q := Subtype.ext (funext fun s =>
    finiteLaw_real_singleton q.2.1 s)
  dsimp only
  rw [h4]

/-- **Equation (6.3)** (Strzalecki, p. 87): choosing an experiment for the prior `p` is the same as
choosing a distribution over posteriors with the mean `p`; the two problems have the same feasible
laws, so the same maximum. -/
theorem equation_6_3 {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : beliefSet S) : {μ : Law S | ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M)
      (q : Kernel M S) (_ : IsMarkovKernel β) (_ : IsMarkovKernel q),
        IsPosterior (finiteLaw (p : S → ℝ)) β q ∧ messageLaw p β q = μ} =
      {μ | barycenter μ = p} := by
  ext μ
  constructor
  · rintro ⟨M, _, β, q, _, _, h, rfl⟩
    exact barycenter_messageLaw p β q h
  · exact fun h => claim_6_2_every_law h

/-! ### Gluing messages together -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **Jensen's inequality with weights**: if the messages are glued together with the weights `σ`,
where `w` is the total weight and `r` the average belief, then a convex function decreases. -/
theorem glue_le {P : Measure M} [IsProbabilityMeasure P] {b : M → beliefSet S} (hb : Measurable b)
    {σ : M → ℝ} (hσ : Measurable σ) (h0 : ∀ m, 0 ≤ σ m) (h1 : ∀ m, σ m ≤ 1) {r : S → ℝ}
    (hr : ∀ s, (∫ m, σ m ∂P) * r s = ∫ m, σ m * (b m : S → ℝ) s ∂P) {φ : (S → ℝ) → ℝ}
    (hφ : ConvexOn ℝ (beliefSet S) φ) (hc : ContinuousOn φ (beliefSet S)) :
    (∫ m, σ m ∂P) * φ r ≤ ∫ m, σ m * φ (b m) ∂P := by
  have hint : Integrable σ P := Integrable.of_bound hσ.aestronglyMeasurable 1
    (Eventually.of_forall fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 m)]; exact h1 m)
  rcases (integral_nonneg h0 : 0 ≤ ∫ m, σ m ∂P).eq_or_lt with hw | hw
  · have h2 : σ =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg h0 hint).1 hw.symm
    have h3 : ∫ m, σ m * φ (b m) ∂P = 0 := integral_eq_zero_of_ae (h2.mono fun m hm => by
      simp only [hm, Pi.zero_apply, zero_mul])
    rw [← hw, zero_mul, h3]
  set ν : Measure M := P.withDensity fun m => ENNReal.ofReal (σ m) with hν
  have hchange : ∀ g : M → ℝ, ∫ m, g m ∂ν = ∫ m, σ m * g m ∂P := by
    intro g
    rw [hν, integral_withDensity_eq_integral_toReal_smul hσ.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun m => by
      simp only [ENNReal.toReal_ofReal (h0 m), smul_eq_mul])
  have huniv : ν Set.univ = ENNReal.ofReal (∫ m, σ m ∂P) := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0)]
  have hfin : IsFiniteMeasure ν := ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
  have hne : NeZero ν := ⟨fun h => by
    rw [h, Measure.coe_zero, Pi.zero_apply] at huniv
    exact (ENNReal.ofReal_pos.2 hw).ne huniv⟩
  have hreal : ν.real Set.univ = ∫ m, σ m ∂P := by
    rw [measureReal_def, huniv, ENNReal.toReal_ofReal hw.le]
  have hbound : ∀ {ψ : (S → ℝ) → ℝ}, ContinuousOn ψ (beliefSet S) →
      Integrable (fun m => ψ (b m)) ν := by
    intro ψ hψ
    obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn hψ
    exact Integrable.of_bound ((continuous_restrict hψ).measurable.comp hb).aestronglyMeasurable C
      (Eventually.of_forall fun m => hC _ (b m).2)
  have hbi : Integrable (fun m => (b m : S → ℝ)) ν :=
    Integrable.of_eval fun s => hbound (continuousOn_coord s)
  have h2 := hφ.map_average_le (μ := ν) hc (isCompact_beliefSet S).isClosed
    (Eventually.of_forall fun m => (b m).2) hbi (hbound hc)
  have h3 : ⨍ m, (b m : S → ℝ) ∂ν = r := by
    funext s
    rw [average_eq, Pi.smul_apply, eval_integral (fun s => hbound (continuousOn_coord s)) s,
      hchange, ← hr, hreal, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  rw [h3, average_eq, hchange, hreal, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hw, mul_comm] at h2
  exact h2

variable {p : beliefSet S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {A : Finset X}
  {σ : M → X → ℝ} {r : S → X → ℝ}

/-- The choice probabilities on the menu `A` as an experiment whose messages are the alternatives:
the **action recommendations** (Strzalecki, p. 88). -/
def recommendation (A : Finset X) (r : S → X → ℝ) (s : S) (x : A) : ℝ := r s x

omit [Fintype S] [MeasurableSingletonClass S] in
theorem isExperiment_of_bayesMenuRep {P : Measure S} (h : BayesMenuRep P β q v A σ r) :
    IsExperiment (recommendation A r) := by
  have := h.experiment
  refine fun s => ⟨fun x => ?_, ?_⟩
  · rw [recommendation, h.choice s x x.2]
    exact integral_nonneg fun m => h.nonneg m x x.2
  · have h1 : ∀ x ∈ A, Integrable (fun m => σ m x) (β s) := fun x hx =>
      Integrable.of_bound (h.measurable_strategy x hx).aestronglyMeasurable 1
        (Eventually.of_forall fun m => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg m x hx)]
          exact h.strategy_le_one m hx)
    have h2 : ∑ x : A, recommendation A r s x = ∑ x ∈ A, r s x := Finset.sum_coe_sort A (r s)
    rw [h2, Finset.sum_congr rfl fun x hx => h.choice s x hx, ← integral_finsetSum A h1]
    simp [h.sum_eq_one]

/-- **The recommendations are less informative than the original messages** (Strzalecki, p. 88):
"gluing messages together makes it less informative". -/
theorem claim_6_2_glued_less_informative [IsMarkovKernel β] [IsMarkovKernel q]
    (h : BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A σ r) :
    MoreInformative (messageLaw p β q)
      (experimentLaw p (recommendation A r) (isExperiment_of_bayesMenuRep h)) := by
  classical
  have := isProbabilityMeasure_prior p
  have hr := isExperiment_of_bayesMenuRep h
  intro φ hφ hc
  rw [expect_messageLaw p β q hc, expect_experimentLaw p hr hc]
  obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn hc
  have hm : Measurable fun m => φ (kernelBelief q m) :=
    (continuous_restrict hc).measurable.comp (measurable_kernelBelief q)
  have hint : ∀ x ∈ A, Integrable (fun m => σ m x * φ (kernelBelief q m))
      (β ∘ₘ finiteLaw (p : S → ℝ)) := fun x hx =>
    Integrable.of_bound ((h.measurable_strategy x hx).mul hm).aestronglyMeasurable (1 * C)
      (Eventually.of_forall fun m => by
        rw [norm_mul]
        refine mul_le_mul ?_ (hC _ (kernelBelief q m).2) (norm_nonneg _) zero_le_one
        rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg m x hx)]
        exact h.strategy_le_one m hx)
  have h1 : ∫ m, φ (kernelBelief q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) =
      ∑ x : A, ∫ m, σ m x * φ (kernelBelief q m) ∂(β ∘ₘ finiteLaw (p : S → ℝ)) := by
    rw [← integral_finsetSum _ fun (x : A) _ => hint x x.2]
    refine integral_congr_ae (Eventually.of_forall fun m => ?_)
    dsimp only
    rw [← Finset.sum_mul, Finset.sum_coe_sort A (σ m), h.sum_eq_one, one_mul]
  rw [h1]
  refine Finset.sum_le_sum fun x _ => ?_
  have h2 : ∫ m, σ m x ∂(β ∘ₘ finiteLaw (p : S → ℝ)) =
      messageProb (p : S → ℝ) (recommendation A r) x := by
    have h3 := h.integral_choice x.2 (f := fun _ => 1) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    rw [← h3, integral_finiteLaw p.2]
    rfl
  rw [← h2]
  refine glue_le (measurable_kernelBelief q) (h.measurable_strategy x x.2)
    (fun m => h.nonneg m x x.2) (fun m => h.strategy_le_one m x.2) (fun s => ?_) hφ hc
  rw [h2, messageProb_mul_posterior p.2.1 fun s => (hr s).1 x]
  have h3 := h.integral_choice x.2 (f := Set.indicator {s} 1) Integrable.of_finite
  simp only [integral_indicator_one (measurableSet_singleton s)] at h3
  refine Eq.trans ?_ h3
  rw [integral_finiteLaw p.2, Finset.sum_eq_single s]
  · simp [recommendation]
  · intro s' _ hs
    simp [hs]
  · exact fun hs => absurd (Finset.mem_univ s) hs

/-- **The recommendations lead to the same expected utility** (Strzalecki, p. 88). -/
theorem claim_6_2_glued_value [IsMarkovKernel β] [IsMarkovKernel q]
    (h : BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A σ r) (hA : A.Nonempty) :
    informedValue v A hA (experimentLaw p (recommendation A r) (isExperiment_of_bayesMenuRep h)) =
      informedValue v A hA (messageLaw p β q) := by
  rw [informedValue_messageLaw, claim_5_1_glued_utility p.2 h hA, claim_6_2_value_forms]
  rfl

/-- **The agent can restrict attention to action recommendations** (Strzalecki, p. 88): if `c` is
Blackwell-monotone, then for every experiment `β` there is one with messages in `A` that gives at
least the same value minus cost, and it is optimal to follow its recommendations. So
`max_{β ∈ E} V^A_p(β) - c(p ⊕ β) = max_{β ∈ R} V^A_p(β) - c(p ⊕ β)`. -/
theorem claim_6_2_recommendations {c : CostFunction S} (hc : BlackwellMonotone c)
    [IsMarkovKernel β] [IsMarkovKernel q] (hq : IsPosterior (finiteLaw (p : S → ℝ)) β q)
    (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty) :
    ∃ (r : S → X → ℝ) (hr : IsExperiment (recommendation A r)), Obedience (p : S → ℝ) v A r ∧
      netValue (informedValue v A hA (messageLaw p β q)) (c (messageLaw p β q)) ≤
        netValue (informedValue v A hA (experimentLaw p (recommendation A r) hr))
          (c (experimentLaw p (recommendation A r) hr)) := by
  classical
  have := isProbabilityMeasure_prior p
  let U : M → X → ℝ := fun m x => ∫ s, v x s ∂q m
  have hU : Measurable U := measurable_pi_iff.2 fun x =>
    ((measurable_of_finite (v x)).stronglyMeasurable.integral_kernel (κ := q)).measurable
  have h : BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A (fun m => uniformChoice (U m) A)
      fun s x => ∫ m, uniformChoice (U m) A x ∂β s :=
    ⟨this, inferInstance, inferInstance, hq, fun _ _ => measurable_of_finite _,
      fun _ _ => Integrable.of_finite, fun x _ => measurable_uniformChoice hU A x,
      fun m x _ => uniformChoice_nonneg _ _ _, fun m => sum_uniformChoice _ hA,
      fun s x _ y hy => Eventually.of_forall fun m hm => by
        by_contra hn
        have h1 : x ∉ maximizers (U m) A := fun hx => hn ((mem_maximizers.1 hx).2 y hy)
        rw [uniformChoice, ite_eq_right h1] at hm
        exact lt_irrefl _ hm, fun _ _ _ => rfl⟩
  refine ⟨_, isExperiment_of_bayesMenuRep h, h.obedience p.2, ?_⟩
  rw [claim_6_2_glued_value h hA]
  exact netValue_anti (hc _ _ (claim_6_2_glued_less_informative h))

/-! ### Definition 6.4 for one menu -/

/-- **Definition 6.4 for one menu** (Strzalecki, p. 87): the choice probabilities `r s x` on the
menu `A` are those of an agent with the prior `p` and the utility `v` who solves (6.3) for the
cost `c`,
observes the message and chooses optimally. Ties are broken depending on the message. -/
def ActiveMenuRep (c : CostFunction S) (p : beliefSet S) (v : X → S → ℝ) (A : Finset X)
    (hA : A.Nonempty) (r : S → X → ℝ) : Prop :=
  ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M) (q : Kernel M S)
    (_ : IsMarkovKernel β) (_ : IsMarkovKernel q) (σ : M → X → ℝ),
      BayesMenuRep (finiteLaw (p : S → ℝ)) β q v A σ r ∧
        IsOptimalLaw c v A hA p (messageLaw p β q)

/-- **An optimal experiment is equal to the state-dependent stochastic choice function**
(Strzalecki, p. 88): if `c` is Blackwell-monotone and the choice probabilities `r` have an active
learning representation on `A`, then `r` itself, as an experiment, is optimal, and it satisfies
Obedience. -/
theorem claim_6_2_optimal_experiment_is_choice {c : CostFunction S} (hc : BlackwellMonotone c)
    {hA : A.Nonempty} (h : ActiveMenuRep c p v A hA r) :
    ∃ hr : IsExperiment (recommendation A r), Obedience (p : S → ℝ) v A r ∧
      IsOptimalLaw c v A hA p (experimentLaw p (recommendation A r) hr) := by
  obtain ⟨M, _, β, q, _, _, σ, h1, h2⟩ := h
  refine ⟨isExperiment_of_bayesMenuRep h1, h1.obedience p.2, barycenter_experimentLaw p _,
    fun ν hν => (h2.2 ν hν).trans ?_⟩
  rw [claim_6_2_glued_value h1 hA]
  exact netValue_anti (hc _ _ (claim_6_2_glued_less_informative h1))

/-- Conversely, optimal recommendations that satisfy Obedience are an active learning
representation. As in Proposition 5.6 the prior has full support. -/
theorem activeMenuRep_of_recommendation {c : CostFunction S} (hp : FullSupport p)
    {hA : A.Nonempty} (hr : IsExperiment (recommendation A r)) (ho : Obedience (p : S → ℝ) v A r)
    (h : IsOptimalLaw c v A hA p (experimentLaw p (recommendation A r) hr)) :
    ActiveMenuRep c p v A hA r := by
  classical
  have hpr := isProbabilityMeasure_prior p
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  set b := recommendation A r with hb
  have hq : ∀ x : A, BayesianChoice.posterior (p : S → ℝ) b x ∈ beliefSet S := fun x =>
    posterior_mem p.2 fun s => (hr s).1 x
  have h1 := isMarkovKernel_experimentKernel hr
  have h2 := isMarkovKernel_experimentKernel hq
  have hE : ∀ (x : A) y, ∫ s, v y s ∂experimentKernel (BayesianChoice.posterior (p : S → ℝ) b) x =
      expectedUtility v (BayesianChoice.posterior (p : S → ℝ) r x) y := fun x y =>
    integral_finiteLaw (hq x) _
  refine ⟨A, ⊤, experimentKernel b, experimentKernel (BayesianChoice.posterior (p : S → ℝ) b), h1,
    h2, fun m x => if x = m then 1 else 0, ⟨hpr, h1, h2, isPosterior_finite p.2 hr,
      fun _ _ => measurable_of_finite _, fun _ _ => Integrable.of_finite,
      fun _ _ => measurable_from_top, fun m x _ => ?_, fun m => ?_,
      fun s x _ y hy => ae_finiteLaw (hr s) fun m hm hx => ?_, fun s x hx => ?_⟩, ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Finset.sum_ite_eq' A, ite_eq_left m.2]
  · have h3 : x = m := by
      by_contra hn
      rw [ite_eq_right hn] at hx
      exact lt_irrefl _ hx
    rw [hE, hE, h3]
    refine ho m m.2 ?_ y hy
    exact Finset.sum_pos' (fun s _ => mul_nonneg (p.2.1 s) ((hr s).1 m))
      ⟨s, Finset.mem_univ s, mul_pos (hp s) hm⟩
  · rw [experimentKernel_apply, integral_finiteLaw (hr s)]
    simp only [hb, recommendation]
    rw [Finset.sum_coe_sort A fun m => r s m * if x = m then 1 else 0]
    simp [hx]
  · rw [messageLaw_finite p hr h1 h2]
    exact h

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Lemma 6.6: optimal choice with mutual information

Strzalecki, *Stochastic Choice Theory*, Section 6.3 (p. 89). The agent chooses any experiment, with
arbitrary messages, pays mutual information and chooses optimally after the message
(`ActiveMenuRep`).

* `lemma_6_6`: the average choice probabilities solve (6.5), the choice probabilities are (6.6), and
  the posterior after a recommendation is as printed.
* `lemma_6_6_recipe`: every solution of (6.5) gives optimal choice probabilities by (6.6), with the
  solution as their average; `lemma_6_6_exists`.
* `lemma_6_6_printed_false`: the solution is not unique in general, for example if two alternatives
  have the same payoffs. `lemma_6_6_unique` is uniqueness under a condition of independence, which
  is not in the book.
* `lemma_6_6_log_base_printed_false`: with the logarithm to the base 2 of Definition 6.5, formula
  (6.6) is false. The lemma holds for natural logarithms, so for Definition 6.5 with `κ / log 2` in
  the place of the parameter (`lemma_6_6_base_two`).
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice RandomUtility
open scoped ENNReal

universe u

variable {X : Type u} {S : Type*} [Fintype S] {κ : ℝ} {p : beliefSet S} {v : X → S → ℝ}
  {A : Finset X} {hA : A.Nonempty} {r : S → X → ℝ}

/-! ### Following recommendations -/

theorem recommendedValue_eq (p : S → ℝ) (v : X → S → ℝ) (A : Finset X) (r : S → X → ℝ) :
    recommendedValue p (fun x : A => v x) (recommendation A r) =
      ∑ x : A, ∑ s, p s * r s x * v x s := rfl

/-- To follow the recommendations is never better than to choose optimally. -/
theorem recommendedValue_le (v : X → S → ℝ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) :
    recommendedValue (p : S → ℝ) (fun x : A => v x) (recommendation A r) ≤
      informedValue v A hA (experimentLaw p (recommendation A r) hr) := by
  rw [claim_6_2_value_forms]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 x]
  exact Finset.le_sup' (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s x * v y s) x.2

/-- **Obedience** holds iff it is optimal to follow the recommendations. -/
theorem recommendedValue_eq_iff (v : X → S → ℝ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) :
    recommendedValue (p : S → ℝ) (fun x : A => v x) (recommendation A r) =
      informedValue v A hA (experimentLaw p (recommendation A r) hr) ↔
        Obedience (p : S → ℝ) v A r := by
  rw [obedience_iff_joint p.2.1 v fun s x hx => (hr s).1 ⟨x, hx⟩, claim_6_2_value_forms,
    recommendedValue, experimentValue, Finset.sum_eq_sum_iff_of_le]
  · constructor
    · intro h x hx y hy
      have h1 := h ⟨x, hx⟩ (Finset.mem_univ _)
      rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 ⟨x, hx⟩] at h1
      exact (Finset.le_sup' (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s ⟨x, hx⟩ * v y s)
        hy).trans h1.ge
    · intro h x _
      rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 x]
      exact le_antisymm (Finset.le_sup'
        (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s x * v y s) x.2)
        (Finset.sup'_le _ _ fun y hy => h x x.2 y hy)
  · intro x _
    rw [messageProb_mul_menuValue p.2.1 fun s => (hr s).1 x]
    exact Finset.le_sup' (fun y => ∑ s, (p : S → ℝ) s * recommendation A r s x * v y s) x.2

theorem miCost_ne_top (κ : ℝ) (μ : Law S) : miCost κ μ ≠ ⊤ := ENNReal.ofReal_ne_top

theorem blackwellMonotone_miCost (hκ : 0 ≤ κ) : BlackwellMonotone (miCost (S := S) κ) :=
  (isUPS_miCost hκ).isPS.properties.2.1

/-- The value minus the cost of recommendations, if they are followed. -/
theorem netPayoff_le_netValue (hκ : 0 ≤ κ) (v : X → S → ℝ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) :
    (netPayoff κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) : EReal) ≤
      netValue (informedValue v A hA (experimentLaw p (recommendation A r) hr))
        (miCost κ (experimentLaw p (recommendation A r) hr)) := by
  rw [netValue_of_ne_top _ (miCost_ne_top κ _), toReal_miCost_experimentLaw hκ,
    EReal.coe_le_coe_iff]
  exact sub_le_sub_right (recommendedValue_le v hA hr) _

theorem netPayoff_eq_netValue (hκ : 0 ≤ κ) (hA : A.Nonempty)
    (hr : IsExperiment (recommendation A r)) (ho : Obedience (p : S → ℝ) v A r) :
    (netPayoff κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) : EReal) =
      netValue (informedValue v A hA (experimentLaw p (recommendation A r) hr))
        (miCost κ (experimentLaw p (recommendation A r) hr)) := by
  rw [netValue_of_ne_top _ (miCost_ne_top κ _), toReal_miCost_experimentLaw hκ,
    ← (recommendedValue_eq_iff v hA hr).2 ho]
  rfl

open Classical in
/-- Recommendations with messages in `A` as a rule on `X`. -/
noncomputable def extendRule (A : Finset X) (r : S → A → ℝ) (s : S) (x : X) : ℝ :=
  if h : x ∈ A then r s ⟨x, h⟩ else 0

omit [Fintype S] in
theorem recommendation_extendRule (r : S → A → ℝ) : recommendation A (extendRule A r) = r :=
  funext fun _ => funext fun x => dite_eq_left x.2

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Choice probabilities with an active learning representation are an optimal rule. -/
theorem ActiveMenuRep.isOptimalRule (hκ : 0 ≤ κ) (h : ActiveMenuRep (miCost κ) p v A hA r) :
    IsOptimalRule κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) := by
  obtain ⟨hr, ho, hopt⟩ := claim_6_2_optimal_experiment_is_choice (blackwellMonotone_miCost hκ) h
  refine ⟨hr, fun r' hr' => ?_⟩
  rw [← recommendation_extendRule r'] at hr' ⊢
  rw [← EReal.coe_le_coe_iff, netPayoff_eq_netValue hκ hA hr ho]
  exact (netPayoff_le_netValue hκ v hA hr').trans (hopt.2 _ (barycenter_experimentLaw p hr'))

/-- **An optimal rule has an active learning representation.** The prior has full support, as in
Proposition 5.6. -/
theorem IsOptimalRule.activeMenuRep (hκ : 0 ≤ κ) (hp : FullSupport p) (hA : A.Nonempty)
    (h : IsOptimalRule κ (p : S → ℝ) (fun x : A => v x) (recommendation A r)) :
    ActiveMenuRep (miCost κ) p v A hA r := by
  have hr := h.1
  have key : ∀ ν : Law S, barycenter ν = p →
      netValue (informedValue v A hA ν) (miCost κ ν) ≤
        (netPayoff κ (p : S → ℝ) (fun x : A => v x) (recommendation A r) : EReal) := by
    intro ν hν
    obtain ⟨M, _, β, q, _, _, hq, rfl⟩ := claim_6_2_every_law hν
    obtain ⟨r', hr', ho, h1⟩ :=
      claim_6_2_recommendations (blackwellMonotone_miCost hκ) hq v A hA
    refine h1.trans ?_
    rw [← netPayoff_eq_netValue hκ hA hr' ho, EReal.coe_le_coe_iff]
    exact h.2 _ hr'
  have h1 := le_antisymm (netPayoff_le_netValue hκ v hA hr) (key _ (barycenter_experimentLaw p hr))
  have ho : Obedience (p : S → ℝ) v A r := by
    refine (recommendedValue_eq_iff v hA hr).1 ?_
    rw [netValue_of_ne_top _ (miCost_ne_top κ _), toReal_miCost_experimentLaw hκ,
      EReal.coe_eq_coe_iff] at h1
    exact sub_left_inj.1 h1
  exact activeMenuRep_of_recommendation hp hr ho ⟨barycenter_experimentLaw p hr, fun ν hν =>
    (key ν hν).trans h1.le⟩

/-! ### Lemma 6.6 -/

/-- **Lemma 6.6** (Strzalecki, p. 89), for natural logarithms: if `r` are optimal choice
probabilities with the prior `p` and mutual information times `κ` as the cost, and `ρ*` is their
average, then `ρ*` solves (6.5), in every state of positive probability the choice probabilities are
(6.6), and the posterior after a recommendation `x` with `ρ*(x) > 0` is as printed. -/
theorem lemma_6_6 (hκ : 0 < κ) (h : ActiveMenuRep (miCost κ) p v A hA r) :
    IsSolution κ (p : S → ℝ) (fun x : A => v x) (fun x : A => messageProb (p : S → ℝ) r x) ∧
    (∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x =
      messageProb (p : S → ℝ) r x * Real.exp (v x s / κ) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ)) ∧
    ∀ x ∈ A, 0 < messageProb (p : S → ℝ) r x → ∀ s, posterior (p : S → ℝ) r x s =
      (p : S → ℝ) s * Real.exp (v x s / κ) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ) := by
  have h1 := h.isOptimalRule hκ.le
  have h2 : ∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x =
      messageProb (p : S → ℝ) r x * Real.exp (v x s / κ) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ) := by
    intro s hs x hx
    have h3 := congrFun (h1.eq_logitRule hκ p.2 hs) ⟨x, hx⟩
    rw [← Finset.sum_coe_sort A fun y => messageProb (p : S → ℝ) r y * Real.exp (v y s / κ)]
    exact h3
  refine ⟨h1.average_isSolution hκ p.2, h2, fun x hx h0 s => ?_⟩
  rw [posterior_eq_div h0.ne']
  rcases (p.2.1 s).eq_or_lt with h4 | h4
  · rw [← h4, zero_mul, zero_mul, zero_div, zero_div]
  · rw [h2 s h4 x hx]
    field_simp

/-- **The recipe of Lemma 6.6** (Strzalecki, p. 89): a solution `w` of (6.5), plugged into (6.6),
gives optimal choice probabilities, and `w` is their average. -/
theorem lemma_6_6_recipe (hκ : 0 < κ) (hp : FullSupport p) (hA : A.Nonempty) {w : A → ℝ}
    (hw : IsSolution κ (p : S → ℝ) (fun x : A => v x) w) :
    ActiveMenuRep (miCost κ) p v A hA (extendRule A (logitRule κ (fun x : A => v x) w)) ∧
      ∀ x : A, messageProb (p : S → ℝ) (extendRule A (logitRule κ (fun x : A => v x) w)) x =
        w x := by
  constructor
  · refine IsOptimalRule.activeMenuRep hκ.le hp hA ?_
    rw [recommendation_extendRule]
    exact isOptimalRule_logitRule hκ p.2 hw
  · intro x
    have h := congrFun (average_logitRule hκ p.2 hw) x
    rw [← recommendation_extendRule (logitRule κ (fun x : A => v x) w)] at h
    exact h

/-- **The agent does not pay attention to payoff-irrelevant features of the state** (Strzalecki,
p. 88), here for mutual information: if all alternatives have the same payoffs in two states of
positive probability, then the choice probabilities are the same in the two states. -/
theorem claim_6_3_payoff_irrelevant (hκ : 0 < κ) (h : ActiveMenuRep (miCost κ) p v A hA r)
    {s s' : S} (hs : 0 < (p : S → ℝ) s) (hs' : 0 < (p : S → ℝ) s')
    (hv : ∀ x ∈ A, v x s = v x s') : ∀ x ∈ A, r s x = r s' x := by
  intro x hx
  obtain ⟨-, h2, -⟩ := lemma_6_6 hκ h
  rw [h2 s hs x hx, h2 s' hs' x hx, hv x hx]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by rw [hv y hy]

/-- Optimal choice probabilities exist for mutual information. -/
theorem lemma_6_6_exists (hκ : 0 < κ) (hp : FullSupport p) (v : X → S → ℝ) (hA : A.Nonempty) :
    ∃ r, ActiveMenuRep (miCost κ) p v A hA r := by
  have : Nonempty A := hA.to_subtype
  obtain ⟨w, hw⟩ := exists_isSolution κ (p : S → ℝ) fun x : A => v x
  exact ⟨_, (lemma_6_6_recipe hκ hp hA hw).1⟩

/-- **Uniqueness in Lemma 6.6, corrected** (Strzalecki, p. 89). The condition is ours: the vectors
`(exp (v x s / κ))_s` for `x ∈ A`, with `s` in the support of the prior, are affinely independent.
Then the solution of (6.5) and the optimal choice probabilities are unique. -/
theorem lemma_6_6_unique (hκ : 0 < κ)
    (hi : ∀ d : A → ℝ, ∑ x, d x = 0 →
      (∀ s, 0 < (p : S → ℝ) s → ∑ x, d x * Real.exp (v x s / κ) = 0) → d = 0)
    {r' : S → X → ℝ} (h : ActiveMenuRep (miCost κ) p v A hA r)
    (h' : ActiveMenuRep (miCost κ) p v A hA r') :
    (∀ w, IsSolution κ (p : S → ℝ) (fun x : A => v x) w →
      w = fun x : A => messageProb (p : S → ℝ) r x) ∧
    ∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x = r' s x := by
  obtain ⟨h1, h2, -⟩ := lemma_6_6 hκ h
  obtain ⟨h1', h2', -⟩ := lemma_6_6 hκ h'
  refine ⟨fun w hw => eq_of_isSolution p.2.1 hi hw h1, fun s hs x hx => ?_⟩
  have h3 := eq_of_isSolution p.2.1 hi h1 h1'
  have h4 : ∀ y ∈ A, messageProb (p : S → ℝ) r y = messageProb (p : S → ℝ) r' y := fun y hy =>
    congrFun h3 ⟨y, hy⟩
  rw [h2 s hs x hx, h2' s hs x hx, h4 x hx]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by rw [h4 y hy]

/-- What is unique without the condition: the denominators of (6.6). -/
theorem lemma_6_6_unique_denominator (hκ : 0 < κ) {r' : S → X → ℝ}
    (h : ActiveMenuRep (miCost κ) p v A hA r) (h' : ActiveMenuRep (miCost κ) p v A hA r') {s : S}
    (hs : 0 < (p : S → ℝ) s) :
    ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / κ) =
      ∑ y ∈ A, messageProb (p : S → ℝ) r' y * Real.exp (v y s / κ) := by
  have h1 := partition_eq_of_isSolution p.2.1 (lemma_6_6 hκ h).1 (lemma_6_6 hκ h').1 hs
  simp only [partition] at h1
  rwa [Finset.sum_coe_sort A fun y => messageProb (p : S → ℝ) r y * Real.exp (v y s / κ),
    Finset.sum_coe_sort A fun y => messageProb (p : S → ℝ) r' y * Real.exp (v y s / κ)] at h1

/-- **Lemma 6.6 for Definition 6.5 as printed**, with the logarithm to the base 2: the parameter in
(6.5) and (6.6) must be `κ / log 2`. -/
theorem lemma_6_6_base_two (hκ : 0 < κ) (h : ActiveMenuRep (definition_6_5 κ) p v A hA r) :
    IsSolution (κ / Real.log 2) (p : S → ℝ) (fun x : A => v x)
      (fun x : A => messageProb (p : S → ℝ) r x) ∧
    ∀ s, 0 < (p : S → ℝ) s → ∀ x ∈ A, r s x =
      messageProb (p : S → ℝ) r x * Real.exp (v x s / (κ / Real.log 2)) /
        ∑ y ∈ A, messageProb (p : S → ℝ) r y * Real.exp (v y s / (κ / Real.log 2)) := by
  rw [definition_6_5_eq hκ.le] at h
  have h1 := lemma_6_6 (div_pos hκ (Real.log_pos one_lt_two)) h
  exact ⟨h1.1, h1.2.1⟩

/-! ### Lemma 6.6 as printed is false -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If two alternatives have the same payoffs, then probability can be moved from one to the
other in a solution of (6.5). -/
theorem isSolution_move {K : Type*} [Fintype K] [DecidableEq K] {p : S → ℝ} {u : K → S → ℝ}
    {x y : K} (hxy : x ≠ y) (h : ∀ s, u x s = u y s) {w : K → ℝ} (hw : IsSolution κ p u w) :
    IsSolution κ p u (Function.update (Function.update w x 0) y (w x + w y)) := by
  have key : ∀ g : K → ℝ, g x = g y →
      ∑ z, Function.update (Function.update w x 0) y (w x + w y) z * g z = ∑ z, w z * g z := by
    intro g hg
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y),
      ← Finset.sum_erase_add _ (fun z => w z * g z) (Finset.mem_univ y),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩),
      ← Finset.sum_erase_add _ (fun z => w z * g z) (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩)]
    have h1 : ∑ z ∈ (Finset.univ.erase y).erase x,
        Function.update (Function.update w x 0) y (w x + w y) z * g z =
          ∑ z ∈ (Finset.univ.erase y).erase x, w z * g z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hz
      rw [Function.update_of_ne hz.2.1, Function.update_of_ne hz.1]
    rw [h1, Function.update_self, Function.update_of_ne hxy, Function.update_self, hg]
    ring
  refine ⟨⟨fun z => ?_, ?_⟩, fun w' hw' => (hw.2 w' hw').trans (le_of_eq ?_)⟩
  · by_cases hz : z = y
    · rw [hz, Function.update_self]
      exact add_nonneg (hw.1.1 x) (hw.1.1 y)
    · rw [Function.update_of_ne hz]
      by_cases hz' : z = x
      · rw [hz', Function.update_self]
      · rw [Function.update_of_ne hz']
        exact hw.1.1 z
  · have h1 := key (fun _ => 1) rfl
    simp only [mul_one] at h1
    rw [h1, hw.1.2]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [key (fun z => Real.exp (u z s / κ)) (by rw [h s])]

/-- The payoff of matching the state: one for the correct and zero for the wrong alternative. -/
noncomputable def match2 (x : Fin 2) (s : Fin 2) : ℝ := if x = s then 1 else 0

/-- Three alternatives: the third is a copy of the second. -/
noncomputable def match3 (x : Fin 3) (s : Fin 2) : ℝ := if x = 0 then 1 - s else s

theorem fullSupport_halfBelief : FullSupport halfBelief := fun _ => one_half_pos

/-- **Uniqueness in Lemma 6.6 is false as printed** (Strzalecki, p. 89): with two equally likely
states and three alternatives, of which the second and the third have the same payoffs, there are
two different solutions of (6.5) and two different optimal choice probabilities. The payoffs are
not trivial: in every state there is a strictly best and a strictly worst alternative. -/
theorem lemma_6_6_printed_false : ∃ (w w' : ↥(Finset.univ : Finset (Fin 3)) → ℝ)
    (r r' : Fin 2 → Fin 3 → ℝ), w ≠ w' ∧
      IsSolution 1 (halfBelief : Fin 2 → ℝ)
        (fun x : ↥(Finset.univ : Finset (Fin 3)) => match3 x) w ∧
      IsSolution 1 (halfBelief : Fin 2 → ℝ)
        (fun x : ↥(Finset.univ : Finset (Fin 3)) => match3 x) w' ∧
      ActiveMenuRep (miCost 1) halfBelief match3 Finset.univ Finset.univ_nonempty r ∧
      ActiveMenuRep (miCost 1) halfBelief match3 Finset.univ Finset.univ_nonempty r' ∧
      ∃ x, messageProb (halfBelief : Fin 2 → ℝ) r x ≠
        messageProb (halfBelief : Fin 2 → ℝ) r' x := by
  classical
  let U : Finset (Fin 3) := Finset.univ
  let a : U := ⟨0, Finset.mem_univ _⟩
  let b : U := ⟨1, Finset.mem_univ _⟩
  let c : U := ⟨2, Finset.mem_univ _⟩
  have hbc : b ≠ c := fun h => by
    have := congrArg Subtype.val h
    exact absurd this (by decide)
  have : Nonempty U := ⟨a⟩
  obtain ⟨w, hw⟩ := exists_isSolution 1 (halfBelief : Fin 2 → ℝ) fun x : U => match3 x
  have hp : ∀ s, match3 b s = match3 c s := fun s => by
    simp [match3, b, c]
  have h1 := isSolution_move (u := fun x : U => match3 x) hbc hp hw
  have h2 := isSolution_move (u := fun x : U => match3 x) hbc.symm (fun s => (hp s).symm) hw
  -- the solution gives a positive probability to the copies
  have h3 : 0 < w b + w c := by
    by_contra hn
    have hb := hw.1.1 b
    have hc := hw.1.1 c
    have hb0 : w b = 0 := by linarith
    have hc0 : w c = 0 := by linarith
    have hsum : ∀ g : U → ℝ, ∑ z, g z = g a + g b + g c := by
      intro g
      have := Finset.sum_coe_sort U fun z => g ⟨z, Finset.mem_univ z⟩
      refine this.trans ?_
      rw [Fin.sum_univ_three]
    have ha : w a = 1 := by
      have := hw.1.2
      rw [hsum, hb0, hc0] at this
      linarith
    let w' : U → ℝ := fun z => if z = a then 1 / 2 else 1 / 4
    have hba : b ≠ a := fun h => absurd (congrArg Subtype.val h) (by decide)
    have hca : c ≠ a := fun h => absurd (congrArg Subtype.val h) (by decide)
    have hw' : w' ∈ beliefSet U := by
      refine ⟨fun z => ?_, ?_⟩
      · by_cases hz : z = a <;> simp [w', hz]
      · rw [hsum]
        simp only [w', ↓reduceIte, ite_eq_right hba, ite_eq_right hca]
        norm_num
    have h4 := hw.2 w' hw'
    simp only [logObjective, Fin.sum_univ_two, hsum, w', ↓reduceIte, ite_eq_right hba,
      ite_eq_right hca, hb0, hc0, ha] at h4
    have e1 : match3 a 0 = 1 := by simp [match3, a]
    have e2 : match3 a 1 = 0 := by simp [match3, a]
    have e3 : match3 b 0 = 0 := by simp [match3, b]
    have e4 : match3 b 1 = 1 := by simp [match3, b]
    have e5 : match3 c 0 = 0 := by simp [match3, c]
    have e6 : match3 c 1 = 1 := by simp [match3, c]
    have e7 : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
    simp only [e1, e2, e3, e4, e5, e6, e7, div_one, Real.exp_zero, zero_mul, add_zero, one_mul,
      Real.log_exp, mul_one, Real.log_one] at h4
    have h5 := Real.add_one_lt_exp (x := 1) one_ne_zero
    have h6 : 1 / 2 * Real.exp 1 + 1 / 4 + 1 / 4 = (Real.exp 1 + 1) / 2 := by ring
    have h7 : 1 / 2 + 1 / 4 * Real.exp 1 + 1 / 4 * Real.exp 1 = (Real.exp 1 + 1) / 2 := by ring
    rw [h6, h7] at h4
    have h8 : 1 < Real.log ((Real.exp 1 + 1) / 2) * 2 := by
      have h9 : Real.exp 1 < ((Real.exp 1 + 1) / 2) ^ 2 := by nlinarith
      have h10 := Real.log_lt_log (Real.exp_pos 1) h9
      rw [Real.log_exp, Real.log_pow] at h10
      push_cast at h10
      linarith
    linarith
  have hne : (Function.update (Function.update w b 0) c (w b + w c)) b ≠
      (Function.update (Function.update w c 0) b (w c + w b)) b := by
    rw [Function.update_of_ne hbc, Function.update_self, Function.update_self]
    linarith
  obtain ⟨r1, r2⟩ := lemma_6_6_recipe one_pos fullSupport_halfBelief Finset.univ_nonempty h1
  obtain ⟨r3, r4⟩ := lemma_6_6_recipe one_pos fullSupport_halfBelief Finset.univ_nonempty h2
  refine ⟨_, _, _, _, fun h => hne (congrFun h b), h1, h2, r1, r3, 1, ?_⟩
  rw [r2 b, r4 b]
  exact hne

/-- **Lemma 6.6 is false as printed for Definition 6.5** (Strzalecki, pp. 88-89), where the
entropy has the logarithm to the base 2: with two equally likely states, a payoff of one for the
choice that matches the state and the parameter one, formula (6.6) fails for all optimal choice
probabilities. The correct probability of a match is `2/3`, not `e / (e + 1)`. -/
theorem lemma_6_6_log_base_printed_false :
    ∃ r : Fin 2 → Fin 2 → ℝ, ActiveMenuRep (definition_6_5 1) halfBelief match2 Finset.univ
      Finset.univ_nonempty r ∧ ¬ ∀ s, ∀ x, r s x =
        messageProb (halfBelief : Fin 2 → ℝ) r x * Real.exp (match2 x s / 1) /
          ∑ y, messageProb (halfBelief : Fin 2 → ℝ) r y * Real.exp (match2 y s / 1) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hκ : 0 < 1 / Real.log 2 := one_div_pos.2 h2
  obtain ⟨r, hr⟩ := lemma_6_6_exists hκ fullSupport_halfBelief match2 Finset.univ_nonempty
  refine ⟨r, by rwa [definition_6_5_eq zero_le_one], fun hf => ?_⟩
  obtain ⟨hs, h3, -⟩ := lemma_6_6 hκ hr
  have hexp1 : Real.exp (1 / (1 / Real.log 2)) = 2 := by
    rw [one_div_one_div, Real.exp_log two_pos]
  have hsum : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
      ∑ z, g z = g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ := by
    intro g
    refine (Finset.sum_coe_sort Finset.univ fun z => g ⟨z, Finset.mem_univ z⟩).trans ?_
    rw [Fin.sum_univ_two]
  set a := messageProb (halfBelief : Fin 2 → ℝ) r 0 with ha
  set b := messageProb (halfBelief : Fin 2 → ℝ) r 1 with hb
  have hab : a + b = 1 := by
    have h4 := hs.1.2
    rw [hsum] at h4
    exact h4
  have ha0 : 0 ≤ a := hs.1.1 ⟨0, Finset.mem_univ _⟩
  have hb0 : 0 ≤ b := hs.1.1 ⟨1, Finset.mem_univ _⟩
  have e : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have h4 := hs.2 (fun _ => 1 / 2) ⟨fun _ => by norm_num, by rw [hsum]; norm_num⟩
  simp only [logObjective, Fin.sum_univ_two, hsum, ← ha, ← hb, e, match2, ↓reduceIte,
    zero_ne_one, one_ne_zero, hexp1, zero_div, Real.exp_zero, mul_one] at h4
  -- the solution is interior
  have h5 : Real.log 2 < Real.log (1 / 2 * 2 + 1 / 2) + Real.log (1 / 2 + 1 / 2 * 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log two_pos (by norm_num)
  have ha1 : 0 < a := by
    refine lt_of_le_of_ne ha0 fun h6 => ?_
    have h7 : b = 1 := by linarith
    rw [← h6, h7] at h4
    norm_num at h4 h5
    linarith
  have hb1 : 0 < b := by
    refine lt_of_le_of_ne hb0 fun h6 => ?_
    have h7 : a = 1 := by linarith
    rw [← h6, h7] at h4
    norm_num at h4 h5
    linarith
  have h6 := hf 0 0
  rw [h3 0 one_half_pos 0 (Finset.mem_univ _)] at h6
  simp only [Fin.sum_univ_two, ← ha, ← hb, match2, ↓reduceIte, one_ne_zero, hexp1, zero_div,
    Real.exp_zero, mul_one, div_one] at h6
  have h7 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h6
  have h8 : a * b * (Real.exp 1 - 2) = 0 := by linear_combination -h6
  exact (mul_pos (mul_pos ha1 hb1) (sub_pos.2 h7)).ne' h8

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 6.1 and 6.2

Strzalecki, *Stochastic Choice Theory*, pp. 83-86.

* `example_6_1`: with two equally likely states and the payoffs of Table 6.1, an agent who can buy
  information at a fixed cost between 1 and 26 violates Regularity.
* `example_6_1_partial_learning`: for a general cost function it is not enough that the cost of
  learning the state is higher than 1, as the book says: partial information can be cheaper.
* `example_6_2`: the benefit of a binary experiment, which depends on the prior.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice
open scoped ENNReal

variable {S X : Type*} [Fintype S]

/-! ### Information that does not change the belief -/

/-- If an experiment does not change the belief, then its messages are independent of the state. -/
theorem eq_messageProb_of_pointLaw {M : Type*} [Fintype M] {p : beliefSet S} {β : S → M → ℝ}
    (hβ : IsExperiment β) (h : experimentLaw p β hβ = pointLaw p) {s : S}
    (hs : 0 < (p : S → ℝ) s) (m : M) : β s m = messageProb (p : S → ℝ) β m := by
  have hc : ContinuousOn (fun q : S → ℝ => (q s - (p : S → ℝ) s) ^ 2) (beliefSet S) :=
    (((continuous_apply s).sub continuous_const).pow 2).continuousOn
  have h1 := expect_experimentLaw p hβ hc
  rw [h, expect_pointLaw p hc, sub_self, zero_pow two_ne_zero, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg ((messageProb_mem p hβ).1 m)
      (sq_nonneg _)] at h1
  have h2 := messageProb_mul_posterior p.2.1 (fun s => (hβ s).1 m) s
  rcases mul_eq_zero.1 (h1 m (Finset.mem_univ m)) with h3 | h3
  · rw [h3, zero_mul] at h2
    rw [h3]
    exact (mul_eq_zero.1 h2.symm).resolve_left hs.ne'
  · rw [sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3), mul_comm] at h2
    exact (mul_left_cancel₀ hs.ne' h2).symm

/-- A linear bound on a function bounds its expectation. -/
theorem expect_le_of_linear (μ : Law S) {φ : (S → ℝ) → ℝ} (h : ContinuousOn φ (beliefSet S))
    (a : S → ℝ) (hb : ∀ q ∈ beliefSet S, φ q ≤ ∑ s, q s * a s) :
    expect μ φ ≤ ∑ s, barycenter μ s * a s := by
  rw [← expect_linear μ a]
  exact expect_mono μ h (continuousOn_finsetSum _ fun s _ =>
    (continuousOn_coord s).mul continuousOn_const) hb

/-! ### Example 6.1 -/

/-- The payoffs of Table 6.1 (Strzalecki, p. 84). The alternatives `x`, `y`, `z` are `0`, `1`, `2`
and the states `s₁`, `s₂` are `0`, `1`. -/
def table61 : Fin 3 → Fin 2 → ℝ := ![![50, 50], ![40, 52], ![100, 0]]

/-- **A fixed cost of learning**: all information that changes the belief costs `k`. -/
noncomputable def fixedCost (k : ℝ) : CostFunction S := fun μ =>
  if upsCost squareSum μ = 0 then 0 else ENNReal.ofReal k

theorem isUPS_squareSum : IsUPS (upsCost (squareSum (S := S))) :=
  isUPS_upsCost convexOn_squareSum continuous_squareSum.continuousOn

theorem fixedCost_monotone (k : ℝ) : BlackwellMonotone (fixedCost (S := S) k) := by
  intro μ ν h
  have h1 := isUPS_squareSum.isPS.properties.2.1 μ ν h
  by_cases h2 : upsCost squareSum μ = 0
  · rw [h2] at h1
    rw [fixedCost, fixedCost, ite_eq_left h2, ite_eq_left (le_antisymm h1 bot_le)]
  · rw [fixedCost, fixedCost, ite_eq_right h2]
    split_ifs
    · exact bot_le
    · exact le_rfl

theorem fixedCost_pointLaw (k : ℝ) (p : beliefSet S) : fixedCost k (pointLaw p) = 0 :=
  ite_eq_left (isUPS_squareSum.isPS.properties.2.2.1 p)

theorem fixedCost_ne_top (k : ℝ) (μ : Law S) : fixedCost k μ ≠ ⊤ := by
  rw [fixedCost]
  split_ifs
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top

theorem toReal_fixedCost {k : ℝ} (hk : 0 ≤ k) {μ : Law S} (h : upsCost squareSum μ ≠ 0) :
    (fixedCost k μ).toReal = k := by
  rw [fixedCost, ite_eq_right h, ENNReal.toReal_ofReal hk]

theorem toReal_fixedCost_le {k : ℝ} (hk : 0 ≤ k) (μ : Law S) : (fixedCost k μ).toReal ≤ k := by
  by_cases h : upsCost squareSum μ = 0
  · rwa [fixedCost, ite_eq_left h, ENNReal.toReal_zero]
  · exact (toReal_fixedCost hk h).le

/-- The menu `{x, y}` of Example 6.1. -/
def menuXY : Finset (Fin 3) := {0, 1}

theorem menuXY_nonempty : menuXY.Nonempty := ⟨0, by decide⟩

theorem sum_menuXY (g : menuXY → ℝ) :
    ∑ x, g x = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := by
  have h : (Finset.univ : Finset menuXY) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [h, Finset.sum_pair (by decide)]

theorem sum_menuXYZ (g : ↥(Finset.univ : Finset (Fin 3)) → ℝ) :
    ∑ x, g x = g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ + g ⟨2, Finset.mem_univ _⟩ := by
  refine (Finset.sum_coe_sort Finset.univ fun z => g ⟨z, Finset.mem_univ z⟩).trans ?_
  rw [Fin.sum_univ_three]

theorem belief_two {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 = 1 - q 1 := by
  have h := hq.2
  rw [Fin.sum_univ_two] at h
  exact ⟨hq.1 0, hq.1 1, by linarith⟩

/-- On `{x, y}` full information gives `51`, and no information gives more. -/
theorem informedValue_xy_le {μ : Law (Fin 2)} (h : barycenter μ = halfBelief) :
    informedValue table61 menuXY menuXY_nonempty μ ≤ 51 := by
  refine (expect_le_of_linear μ (continuous_menuValue _ _ _).continuousOn ![50, 52]
    fun q hq => Finset.sup'_le _ _ fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨h0, h1, h2⟩ := belief_two hq
    have : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    rcases this with rfl | rfl <;> simp [expectedUtility, table61, Fin.sum_univ_two] <;> linarith
  · rw [h]
    simp [halfBelief, Fin.sum_univ_two]
    norm_num

/-- On `{x, y, z}` full information gives `76`, and no information gives more. -/
theorem informedValue_xyz_le {μ : Law (Fin 2)} (h : barycenter μ = halfBelief) :
    informedValue table61 Finset.univ Finset.univ_nonempty μ ≤ 76 := by
  refine (expect_le_of_linear μ (continuous_menuValue _ _ _).continuousOn ![100, 52]
    fun q hq => Finset.sup'_le _ _ fun x _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨h0, h1, h2⟩ := belief_two hq
    fin_cases x <;> simp [expectedUtility, table61, Fin.sum_univ_two] <;> linarith
  · rw [h]
    simp [halfBelief, Fin.sum_univ_two]
    norm_num

theorem menuValue_xy : menuValue table61 menuXY menuXY_nonempty (halfBelief : Fin 2 → ℝ) = 50 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
  · have : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    rcases this with rfl | rfl <;>
      simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (by decide : (0 : Fin 3) ∈ menuXY))
    simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two]
    norm_num

theorem menuValue_xyz :
    menuValue table61 Finset.univ Finset.univ_nonempty (halfBelief : Fin 2 → ℝ) = 50 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
  · fin_cases x <;> simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3)))
    simp [expectedUtility, table61, halfBelief, Fin.sum_univ_two]
    norm_num

/-- The agent who always chooses `x`. -/
def alwaysX (_ : Fin 2) (x : Fin 3) : ℝ := if x = 0 then 1 else 0

/-- The agent who learns the state and then chooses `z` in `s₁` and `y` in `s₂`. -/
def learnState (s : Fin 2) (x : Fin 3) : ℝ :=
  if s = 0 then (if x = 2 then 1 else 0) else (if x = 1 then 1 else 0)

theorem isExperiment_alwaysX : IsExperiment (recommendation menuXY alwaysX) := fun s =>
  ⟨fun x => by rw [recommendation, alwaysX]; split_ifs <;> norm_num, by
    rw [sum_menuXY]
    simp [recommendation, alwaysX]⟩

theorem isExperiment_learnState : IsExperiment (recommendation Finset.univ learnState) := fun s =>
  ⟨fun x => by rw [recommendation, learnState]; split_ifs <;> norm_num, by
    rw [sum_menuXYZ]
    fin_cases s <;> simp [recommendation, learnState]⟩

/-- **Example 6.1** (Strzalecki, pp. 83-84): the two states are equally likely, the payoffs are
those of Table 6.1 and learning has a fixed cost `k` with `1 < k < 26`. Then optimal choices exist
on both menus; on `{x, y}` the agent never chooses `y`, and on `{x, y, z}` the agent chooses `z` in
the state `s₁` and `y` in the state `s₂`. So the probability of `y` increases from zero to one half
when `z` is added, and from zero to one in the state `s₂`: Regularity is violated. -/
theorem example_6_1 {k : ℝ} (h1 : 1 < k) (h2 : k < 26) :
    (∃ r, ActiveMenuRep (fixedCost k) halfBelief table61 menuXY menuXY_nonempty r) ∧
    (∃ r, ActiveMenuRep (fixedCost k) halfBelief table61 Finset.univ Finset.univ_nonempty r) ∧
    (∀ r, ActiveMenuRep (fixedCost k) halfBelief table61 menuXY menuXY_nonempty r →
      (∀ s, r s 1 = 0) ∧ messageProb (halfBelief : Fin 2 → ℝ) r 1 = 0) ∧
    ∀ r, ActiveMenuRep (fixedCost k) halfBelief table61 Finset.univ Finset.univ_nonempty r →
      r 0 2 = 1 ∧ r 1 1 = 1 ∧ messageProb (halfBelief : Fin 2 → ℝ) r 1 = 1 / 2 ∧
        messageProb (halfBelief : Fin 2 → ℝ) r 2 = 1 / 2 := by
  have hk : 0 ≤ k := by linarith
  have hhalf : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have hval : ∀ (A : Finset (Fin 3)) (hA : A.Nonempty) (μ : Law (Fin 2)),
      netValue (informedValue table61 A hA μ) (fixedCost k μ) =
        ((informedValue table61 A hA μ - (fixedCost k μ).toReal : ℝ) : EReal) := fun A hA μ =>
    netValue_of_ne_top _ (fixedCost_ne_top k μ)
  -- on `{x, y}` information is not worth its cost
  have bxy : ∀ μ : Law (Fin 2), barycenter μ = halfBelief →
      informedValue table61 menuXY menuXY_nonempty μ - (fixedCost k μ).toReal ≤ 50 ∧
        (50 ≤ informedValue table61 menuXY menuXY_nonempty μ - (fixedCost k μ).toReal →
          μ = pointLaw halfBelief) := by
    intro μ hμ
    by_cases h : upsCost squareSum μ = 0
    · have h3 := eq_pointLaw_of_upsCost hμ h
      refine ⟨?_, fun _ => h3⟩
      rw [h3, informedValue_pointLaw, menuValue_xy, fixedCost_pointLaw, ENNReal.toReal_zero,
        sub_zero]
    · have h3 := informedValue_xy_le hμ
      rw [toReal_fixedCost hk h]
      exact ⟨by linarith, fun h4 => by linarith⟩
  have bxyz : ∀ μ : Law (Fin 2), barycenter μ = halfBelief →
      informedValue table61 Finset.univ Finset.univ_nonempty μ - (fixedCost k μ).toReal ≤
        76 - k := by
    intro μ hμ
    by_cases h : upsCost squareSum μ = 0
    · rw [eq_pointLaw_of_upsCost hμ h, informedValue_pointLaw, menuValue_xyz, fixedCost_pointLaw,
        ENNReal.toReal_zero]
      linarith
    · have h3 := informedValue_xyz_le hμ
      rw [toReal_fixedCost hk h]
      linarith
  have hpt : netValue (informedValue table61 menuXY menuXY_nonempty (pointLaw halfBelief))
      (fixedCost k (pointLaw halfBelief)) = ((50 : ℝ) : EReal) := by
    rw [informedValue_pointLaw, menuValue_xy, fixedCost_pointLaw, netValue_zero]
  -- the values of the two rules
  have ox : Obedience (halfBelief : Fin 2 → ℝ) table61 menuXY alwaysX := by
    rw [obedience_iff_joint halfBelief.2.1 _ fun s x hx => (isExperiment_alwaysX s).1 ⟨x, hx⟩]
    intro x hx y hy
    have hx' : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    have hy' : y = 0 ∨ y = 1 := by simpa [menuXY] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      simp [alwaysX, table61, halfBelief, Fin.sum_univ_two]
    norm_num
  have oz : Obedience (halfBelief : Fin 2 → ℝ) table61 Finset.univ learnState := by
    rw [obedience_iff_joint halfBelief.2.1 _
      fun s x hx => (isExperiment_learnState s).1 ⟨x, hx⟩]
    intro x _ y _
    fin_cases x <;> fin_cases y <;>
      simp [learnState, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  have vz : informedValue table61 Finset.univ Finset.univ_nonempty (experimentLaw halfBelief
      (recommendation Finset.univ learnState) isExperiment_learnState) = 76 := by
    rw [← (recommendedValue_eq_iff table61 Finset.univ_nonempty isExperiment_learnState).2 oz,
      recommendedValue_eq, sum_menuXYZ]
    simp [learnState, table61, halfBelief, Fin.sum_univ_two]
    norm_num
  have lx : experimentLaw halfBelief (recommendation menuXY alwaysX) isExperiment_alwaysX =
      pointLaw halfBelief := by
    refine eq_pointLaw_of_upsCost (barycenter_experimentLaw _ _) ?_
    rw [upsCost, barycenter_experimentLaw,
      expect_experimentLaw _ _ continuous_squareSum.continuousOn, sum_menuXY]
    have e0 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY alwaysX)
        ⟨0, by decide⟩ = 1 := by
      simp [messageProb, recommendation, alwaysX, halfBelief]
    have e1 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY alwaysX)
        ⟨1, by decide⟩ = 0 := by
      simp [messageProb, recommendation, alwaysX]
    have e2 : posterior (halfBelief : Fin 2 → ℝ) (recommendation menuXY alwaysX)
        ⟨0, by decide⟩ = halfBelief := by
      funext s
      rw [posterior_eq_div (e0.trans_ne one_ne_zero), e0]
      simp [recommendation, alwaysX]
    rw [e0, e1, e2]
    simp
  refine ⟨⟨alwaysX, activeMenuRep_of_recommendation fullSupport_halfBelief isExperiment_alwaysX ox
    ⟨barycenter_experimentLaw _ _, fun ν hν => ?_⟩⟩, ⟨learnState, activeMenuRep_of_recommendation
      fullSupport_halfBelief isExperiment_learnState oz ⟨barycenter_experimentLaw _ _,
        fun ν hν => ?_⟩⟩, fun r hr => ?_, fun r hr => ?_⟩
  · rw [lx, hpt, hval, EReal.coe_le_coe_iff]
    exact (bxy ν hν).1
  · rw [hval, hval, EReal.coe_le_coe_iff, vz]
    exact (bxyz ν hν).trans (sub_le_sub_left (toReal_fixedCost_le hk _) _)
  · obtain ⟨he, ho, hopt⟩ := claim_6_2_optimal_experiment_is_choice (fixedCost_monotone k) hr
    have h3 := hopt.2 _ (barycenter_pointLaw halfBelief)
    rw [hpt, hval, EReal.coe_le_coe_iff] at h3
    have h4 := (bxy _ (barycenter_experimentLaw _ he)).2 h3
    have h5 : ∀ s, r s 1 = messageProb (halfBelief : Fin 2 → ℝ) r 1 := fun s =>
      eq_messageProb_of_pointLaw he h4 (fullSupport_halfBelief s) ⟨1, by decide⟩
    have h6 := (obedience_iff_joint halfBelief.2.1 _ fun s x hx => (he s).1 ⟨x, hx⟩).1 ho 1
      (by decide) 0 (by decide)
    have h7 : 0 ≤ messageProb (halfBelief : Fin 2 → ℝ) r 1 :=
      (messageProb_mem halfBelief he).1 ⟨1, by decide⟩
    simp only [Fin.sum_univ_two, h5, hhalf, table61] at h6
    simp at h6
    have h8 : messageProb (halfBelief : Fin 2 → ℝ) r 1 = 0 := by linarith
    exact ⟨fun s => (h5 s).trans h8, h8⟩
  · obtain ⟨he, ho, hopt⟩ := claim_6_2_optimal_experiment_is_choice (fixedCost_monotone k) hr
    have h3 := hopt.2 _ (barycenter_experimentLaw halfBelief isExperiment_learnState)
    rw [hval, hval, EReal.coe_le_coe_iff, vz] at h3
    have h4 := toReal_fixedCost_le hk
      (experimentLaw halfBelief (recommendation Finset.univ learnState) isExperiment_learnState)
    have h5 : 76 ≤ informedValue table61 Finset.univ Finset.univ_nonempty
        (experimentLaw halfBelief (recommendation Finset.univ r) he) := by
      by_cases h : upsCost squareSum
          (experimentLaw halfBelief (recommendation Finset.univ r) he) = 0
      · rw [eq_pointLaw_of_upsCost (barycenter_experimentLaw _ _) h, informedValue_pointLaw,
          menuValue_xyz, fixedCost_pointLaw, ENNReal.toReal_zero] at h3
        linarith
      · rw [toReal_fixedCost hk h] at h3
        linarith
    rw [← (recommendedValue_eq_iff table61 Finset.univ_nonempty he).2 ho, recommendedValue_eq,
      sum_menuXYZ] at h5
    simp only [Fin.sum_univ_two, hhalf, table61] at h5
    simp at h5
    have p0 := he 0
    have p1 := he 1
    have s0 := p0.2
    have s1 := p1.2
    rw [sum_menuXYZ] at s0 s1
    simp only [recommendation] at s0 s1
    have n00 : 0 ≤ r 0 0 := p0.1 ⟨0, Finset.mem_univ _⟩
    have n01 : 0 ≤ r 0 1 := p0.1 ⟨1, Finset.mem_univ _⟩
    have n10 : 0 ≤ r 1 0 := p1.1 ⟨0, Finset.mem_univ _⟩
    have n12 : 0 ≤ r 1 2 := p1.1 ⟨2, Finset.mem_univ _⟩
    have r02 : r 0 2 = 1 := by linarith
    have r11 : r 1 1 = 1 := by linarith
    have r01 : r 0 1 = 0 := by linarith
    have r12 : r 1 2 = 0 := by linarith
    refine ⟨r02, r11, ?_, ?_⟩
    · rw [messageProb_eq, Fin.sum_univ_two, hhalf, hhalf, r01, r11]
      norm_num
    · rw [messageProb_eq, Fin.sum_univ_two, hhalf, hhalf, r02, r12]
      norm_num

/-! ### Partial learning in Example 6.1 -/

/-- A convex function that is positive only near the certainty of `s₂`. -/
noncomputable def lateKink (q : Fin 2 → ℝ) : ℝ := max (36 * q 1 - 33) 0

theorem continuous_lateKink : Continuous lateKink :=
  ((continuous_const.mul (continuous_apply 1)).sub continuous_const).max continuous_const

theorem isUPS_lateKink : IsUPS (upsCost lateKink) := by
  refine isUPS_upsCost ⟨convex_beliefSet _, fun x _ y _ a b ha hb hab => ?_⟩
    continuous_lateKink.continuousOn
  simp only [lateKink, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (36 * x 1 - 33) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (36 * y 1 - 33) 0) hb
  nlinarith

/-- **A cost of learning the state above 1 is not enough in Example 6.1** (Strzalecki, p. 83): there
is a UPS cost function, so finite, Blackwell-monotone and normalized, for which learning the state
costs `3/2`, but the optimal choices from `{x, y}` exist and have a positive probability of `y`. The
agent buys partial information, which is free here. -/
theorem example_6_1_partial_learning : ∃ c : CostFunction (Fin 2), IsUPS c ∧
    c (fullLaw halfBelief) = ENNReal.ofReal (3 / 2) ∧
    (∃ r, ActiveMenuRep c halfBelief table61 menuXY menuXY_nonempty r) ∧
    ∀ r, ActiveMenuRep c halfBelief table61 menuXY menuXY_nonempty r →
      0 < messageProb (halfBelief : Fin 2 → ℝ) r 1 := by
  have hhalf : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have hL0 : lateKink (halfBelief : Fin 2 → ℝ) = 0 := by
    rw [lateKink, hhalf]
    exact max_eq_right (by norm_num)
  have hval : ∀ μ : Law (Fin 2), barycenter μ = halfBelief →
      netValue (informedValue table61 menuXY menuXY_nonempty μ) (upsCost lateKink μ) =
        ((expect μ (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) : ℝ) :
          EReal) := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := (isUPS_lateKink).isPS.properties.1 μ |> fun h => And.intro h h
    rw [netValue_of_ne_top _ h1, expect_sub μ (continuous_menuValue _ _ _).continuousOn
      continuous_lateKink.continuousOn, upsCost, hμ, hL0, sub_zero, ENNReal.toReal_ofReal]
    · rfl
    · exact integral_nonneg fun q => le_max_right _ _
  -- the partially revealing rule
  let r₀ : Fin 2 → Fin 3 → ℝ := ![![10 / 11, 1 / 11, 0], ![0, 1, 0]]
  have he : IsExperiment (recommendation menuXY r₀) := fun s => by
    refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := x
      have : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
      fin_cases s <;> rcases this with rfl | rfl <;> simp [recommendation, r₀]
      norm_num
    · rw [sum_menuXY]
      fin_cases s <;> simp [recommendation, r₀]
      norm_num
  have m0 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨0, by decide⟩ =
      5 / 11 := by
    simp [messageProb, recommendation, r₀, halfBelief, Fin.sum_univ_two]
    norm_num
  have m1 : messageProb (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨1, by decide⟩ =
      6 / 11 := by
    simp [messageProb, recommendation, r₀, halfBelief, Fin.sum_univ_two]
    norm_num
  have q0 : posterior (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨0, by decide⟩ 1 = 0 := by
    rw [posterior_eq_div (by rw [m0]; norm_num), m0]
    simp [recommendation, r₀]
  have q1 : posterior (halfBelief : Fin 2 → ℝ) (recommendation menuXY r₀) ⟨1, by decide⟩ 1 =
      11 / 12 := by
    rw [posterior_eq_div (by rw [m1]; norm_num), m1]
    simp [recommendation, r₀, halfBelief]
    norm_num
  have ho : Obedience (halfBelief : Fin 2 → ℝ) table61 menuXY r₀ := by
    rw [obedience_iff_joint halfBelief.2.1 _ fun s x hx => (he s).1 ⟨x, hx⟩]
    intro x hx y hy
    have hx' : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
    have hy' : y = 0 ∨ y = 1 := by simpa [menuXY] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      simp [r₀, table61, halfBelief, Fin.sum_univ_two] <;> norm_num
  have hv : informedValue table61 menuXY menuXY_nonempty (experimentLaw halfBelief
      (recommendation menuXY r₀) he) = 50 + 6 / 11 := by
    rw [← (recommendedValue_eq_iff table61 menuXY_nonempty he).2 ho, recommendedValue_eq,
      sum_menuXY]
    simp [r₀, table61, halfBelief, Fin.sum_univ_two]
    norm_num
  have hnet : expect (experimentLaw halfBelief (recommendation menuXY r₀) he)
      (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) = 50 + 6 / 11 := by
    rw [expect_sub _ (continuous_menuValue _ _ _).continuousOn continuous_lateKink.continuousOn,
      expect_experimentLaw _ _ continuous_lateKink.continuousOn, sum_menuXY, m0, m1, lateKink,
      lateKink, q0, q1]
    change informedValue _ _ _ _ - _ = _
    rw [hv]
    norm_num
  have hbound : ∀ ν : Law (Fin 2), barycenter ν = halfBelief →
      expect ν (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) ≤
        50 + 6 / 11 := by
    intro ν hν
    refine (expect_le_of_linear ν ((continuous_menuValue _ _ _).sub
      continuous_lateKink).continuousOn ![50, 50 + 12 / 11] fun q hq => ?_).trans (le_of_eq ?_)
    · obtain ⟨h0, h1, h2⟩ := belief_two hq
      change menuValue table61 menuXY menuXY_nonempty q - lateKink q ≤ _
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun x hx => ?_
      have hx' : x = 0 ∨ x = 1 := by simpa [menuXY] using hx
      have h3 : 36 * q 1 - 33 ≤ lateKink q := le_max_left _ _
      have h4 : 0 ≤ lateKink q := le_max_right _ _
      rcases hx' with rfl | rfl <;>
        simp [expectedUtility, table61, Fin.sum_univ_two] <;> linarith
    · rw [hν]
      simp [halfBelief, Fin.sum_univ_two]
      norm_num
  refine ⟨upsCost lateKink, isUPS_lateKink, ?_, ⟨r₀, activeMenuRep_of_recommendation
    fullSupport_halfBelief he ho ⟨barycenter_experimentLaw _ _, fun ν hν => ?_⟩⟩, fun r hr => ?_⟩
  · rw [upsCost, barycenter_fullLaw, hL0, expect_fullLaw _ continuous_lateKink.continuousOn]
    congr 1
    simp [lateKink, certainty, halfBelief, Fin.sum_univ_two]
    norm_num
  · rw [hval ν hν, hval _ (barycenter_experimentLaw _ _), EReal.coe_le_coe_iff, hnet]
    exact hbound ν hν
  · obtain ⟨he', ho', hopt⟩ := claim_6_2_optimal_experiment_is_choice
      isUPS_lateKink.isPS.properties.2.1 hr
    have h3 := hopt.2 _ (barycenter_experimentLaw halfBelief he)
    rw [hval _ (barycenter_experimentLaw _ _), hval _ (barycenter_experimentLaw _ _),
      EReal.coe_le_coe_iff, hnet] at h3
    have h4 : expect (experimentLaw halfBelief (recommendation menuXY r) he')
        (fun q => menuValue table61 menuXY menuXY_nonempty q - lateKink q) ≤
          informedValue table61 menuXY menuXY_nonempty
            (experimentLaw halfBelief (recommendation menuXY r) he') :=
      expect_mono _ ((continuous_menuValue _ _ _).sub continuous_lateKink).continuousOn
        (continuous_menuValue _ _ _).continuousOn fun q _ => sub_le_self _ (le_max_right _ _)
    replace h4 := h3.trans h4
    rw [← (recommendedValue_eq_iff table61 menuXY_nonempty he').2 ho', recommendedValue_eq,
      sum_menuXY] at h4
    simp only [Fin.sum_univ_two, hhalf, table61] at h4
    simp at h4
    have s0 := (he' 0).2
    have s1 := (he' 1).2
    rw [sum_menuXY] at s0 s1
    simp only [recommendation] at s0 s1
    have n01 : 0 ≤ r 0 1 := (he' 0).1 ⟨1, by decide⟩
    rw [messageProb_eq, Fin.sum_univ_two, hhalf, hhalf]
    linarith

/-! ### Example 6.2 -/

/-- The interim utility of Example 6.2 (Strzalecki, p. 86, Figure 6.1): the agent wants to match the
state, so `v^A(q) = max (q, 1 - q)`. -/
theorem example_6_2_interim_utility {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    menuValue match2 Finset.univ Finset.univ_nonempty q = max (q 1) (1 - q 1) := by
  obtain ⟨h0, h1, h2⟩ := belief_two hq
  have e : ∀ x, expectedUtility match2 q x = q x := fun x => by
    simp [expectedUtility, match2]
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) (max_le ?_ ?_)
  · rw [e]
    fin_cases x
    · exact h2.le.trans (le_max_right _ _)
    · exact le_max_left _ _
  · rw [← e 1]
    exact Finset.le_sup' _ (Finset.mem_univ _)
  · rw [← h2, ← e 0]
    exact Finset.le_sup' _ (Finset.mem_univ _)

/-- The binary experiment that is correct with the probability `1/2 + ε`. -/
noncomputable def binaryExperiment (ε : ℝ) (s m : Fin 2) : ℝ :=
  if m = s then 1 / 2 + ε else 1 / 2 - ε

theorem isExperiment_binary {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    IsExperiment (binaryExperiment ε) := fun s => by
  refine ⟨fun m => ?_, ?_⟩
  · rw [binaryExperiment]
    split_ifs <;> linarith
  · fin_cases s <;> simp [binaryExperiment, Fin.sum_univ_two] <;> norm_num

/-- **Example 6.2** (Strzalecki, p. 86): the agent wants to match one of two states. The binary
experiment is almost uninformative if `ε` is small. Its benefit is `ε > 0` for the prior `1/2`. For
other priors it is zero exactly if the distance of the prior to `1/2` is at least `ε`; so it is zero
if the prior is close enough to zero or one. -/
theorem example_6_2 {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    (experimentValue match2 Finset.univ Finset.univ_nonempty (halfBelief : Fin 2 → ℝ)
      (binaryExperiment ε) -
        menuValue match2 Finset.univ Finset.univ_nonempty (halfBelief : Fin 2 → ℝ) = ε) ∧
    ∀ p : beliefSet (Fin 2), (experimentValue match2 Finset.univ Finset.univ_nonempty
      (p : Fin 2 → ℝ) (binaryExperiment ε) -
        menuValue match2 Finset.univ Finset.univ_nonempty (p : Fin 2 → ℝ) = 0 ↔
          ε ≤ |(p : Fin 2 → ℝ) 1 - 1 / 2|) := by
  have hE := isExperiment_binary h0.le h1
  have key : ∀ p : beliefSet (Fin 2), experimentValue match2 Finset.univ Finset.univ_nonempty
      (p : Fin 2 → ℝ) (binaryExperiment ε) =
        max ((1 - (p : Fin 2 → ℝ) 1) * (1 / 2 + ε)) ((p : Fin 2 → ℝ) 1 * (1 / 2 - ε)) +
          max ((1 - (p : Fin 2 → ℝ) 1) * (1 / 2 - ε)) ((p : Fin 2 → ℝ) 1 * (1 / 2 + ε)) := by
    intro p
    obtain ⟨-, -, h2⟩ := belief_two p.2
    have h3 : ∀ m, messageProb (p : Fin 2 → ℝ) (binaryExperiment ε) m *
        menuValue match2 Finset.univ Finset.univ_nonempty
          (posterior (p : Fin 2 → ℝ) (binaryExperiment ε) m) =
            max ((p : Fin 2 → ℝ) 0 * binaryExperiment ε 0 m)
              ((p : Fin 2 → ℝ) 1 * binaryExperiment ε 1 m) := by
      intro m
      rw [messageProb_mul_menuValue p.2.1 fun s => (hE s).1 m]
      have e : ∀ x, ∑ s, (p : Fin 2 → ℝ) s * binaryExperiment ε s m * match2 x s =
          (p : Fin 2 → ℝ) x * binaryExperiment ε x m := fun x => by
        simp [match2]
      refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) (max_le ?_ ?_)
      · rw [e]
        fin_cases x
        · exact le_max_left _ _
        · exact le_max_right _ _
      · rw [← e 0]
        exact Finset.le_sup' (fun x => ∑ s, (p : Fin 2 → ℝ) s * binaryExperiment ε s m *
          match2 x s) (Finset.mem_univ 0)
      · rw [← e 1]
        exact Finset.le_sup' (fun x => ∑ s, (p : Fin 2 → ℝ) s * binaryExperiment ε s m *
          match2 x s) (Finset.mem_univ 1)
    rw [experimentValue, Fin.sum_univ_two, h3, h3, h2]
    simp [binaryExperiment]
  constructor
  · rw [key, example_6_2_interim_utility halfBelief.2]
    have e : (halfBelief : Fin 2 → ℝ) 1 = 1 / 2 := rfl
    rw [e, max_eq_left (by nlinarith), max_eq_right (by nlinarith), max_eq_left (by norm_num)]
    ring
  · intro p
    obtain ⟨h2, h3, h4⟩ := belief_two p.2
    rw [key, example_6_2_interim_utility p.2]
    set t := (p : Fin 2 → ℝ) 1
    have h5 : 0 ≤ 1 - t := h4 ▸ h2
    rcases le_total t (1 / 2) with h6 | h6
    · rw [max_eq_left (by nlinarith : t * (1 / 2 - ε) ≤ (1 - t) * (1 / 2 + ε)),
        max_eq_right (by linarith : t ≤ 1 - t), abs_of_nonpos (by linarith)]
      constructor
      · intro h7
        have h8 := le_max_right ((1 - t) * (1 / 2 - ε)) (t * (1 / 2 + ε))
        linarith
      · intro h7
        rw [max_eq_left (by linarith)]
        ring
    · rw [max_eq_right (by nlinarith : (1 - t) * (1 / 2 - ε) ≤ t * (1 / 2 + ε)),
        max_eq_left (by linarith : 1 - t ≤ t), abs_of_nonneg (by linarith)]
      constructor
      · intro h7
        have h8 := le_max_left ((1 - t) * (1 / 2 + ε)) (t * (1 / 2 - ε))
        linarith
      · intro h7
        rw [max_eq_right (by linarith)]
        ring

/-- **There is no demand for information on a linear region of `v^A`** (Strzalecki, p. 86,
footnote 3): if one alternative is optimal after every message, then the benefit is zero. -/
theorem claim_6_2_no_benefit {M : Type*} [Fintype M] (v : X → S → ℝ) {A : Finset X}
    (hA : A.Nonempty) (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) {x : X} (hx : x ∈ A)
    (h : ∀ m, 0 < messageProb (p : S → ℝ) β m → ∀ y ∈ A,
      expectedUtility v (posterior (p : S → ℝ) β m) y ≤
        expectedUtility v (posterior (p : S → ℝ) β m) x) :
    experimentValue v A hA (p : S → ℝ) β = menuValue v A hA (p : S → ℝ) := by
  have hc : ContinuousOn (fun q : S → ℝ => ∑ s, q s * v x s) (beliefSet S) :=
    continuousOn_finsetSum _ fun s _ => (continuousOn_coord s).mul continuousOn_const
  have h1 : experimentValue v A hA (p : S → ℝ) β = expectedUtility v (p : S → ℝ) x := by
    have h2 := expect_experimentLaw p hβ hc
    rw [expect_linear, barycenter_experimentLaw] at h2
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h2.symm
    rcases ((messageProb_mem p hβ).1 m).eq_or_lt with h3 | h3
    · rw [← h3, zero_mul, zero_mul]
    · rw [← (expectedUtility_eq_menuValue_iff v hx _).2 (h m h3)]
      rfl
  refine le_antisymm (h1.trans_le (Finset.le_sup' _ hx)) ?_
  have h2 := claim_6_2_benefit_nonneg v A hA (experimentLaw p β hβ)
  rwa [barycenter_experimentLaw, claim_6_2_value_forms] at h2

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 6.7: weight perception with mutual information

Strzalecki, *Stochastic Choice Theory*, Example 6.7 (p. 90). The agent is rewarded with `w` for the
choice of the heavier of two objects. `example_6_7_symmetric` solves (6.5) for an arbitrary
symmetric prior on the pairs of weights, and `example_6_7` derives the choice probabilities of the
agent, with Lemma 6.6, if the prior has finite support. They only depend on the sign of the
difference of the weights: the psychometric function is a step function.

The solution of (6.5) is unique only if the two weights differ with positive probability; the book
does not say this (`example_6_7_equal_weights`).
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice

/-- The payoff of Example 6.7: `w` if the chosen object, `0` for the left and `1` for the right one,
is strictly heavier. The state is the pair of weights. -/
noncomputable def weightPayoff (w : ℝ) (x : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if s (1 - x) < s x then w else 0

/-- The step function of Example 6.7, as a function of the two weights. -/
noncomputable def stepFunction (κ w : ℝ) (s : Fin 2 → ℝ) : ℝ :=
  if s 1 < s 0 then Real.exp (w / κ) / (Real.exp (w / κ) + 1)
  else if s 0 < s 1 then 1 / (Real.exp (w / κ) + 1) else 1 / 2

/-- The objective in Example 6.7 is largest at one half. -/
theorem log_add_log_le {E a : ℝ} (hE : 1 < E) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Real.log (a * E + (1 - a)) + Real.log (a + (1 - a) * E) ≤ 2 * Real.log ((E + 1) / 2) ∧
      (Real.log (a * E + (1 - a)) + Real.log (a + (1 - a) * E) = 2 * Real.log ((E + 1) / 2) →
        a = 1 / 2) := by
  have h2 : 0 < a * E + (1 - a) := by nlinarith
  have h3 : 0 < a + (1 - a) * E := by nlinarith
  have h4 : 0 < (E + 1) / 2 := by linarith
  have h5 : 2 * Real.log ((E + 1) / 2) = Real.log (((E + 1) / 2) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  have h6 : ((E + 1) / 2) ^ 2 - (a * E + (1 - a)) * (a + (1 - a) * E) =
      ((a - 1 / 2) * (E - 1)) ^ 2 := by ring
  rw [h5, ← Real.log_mul h2.ne' h3.ne']
  refine ⟨Real.log_le_log (mul_pos h2 h3) ?_, fun h => ?_⟩
  · linarith [sq_nonneg ((a - 1 / 2) * (E - 1))]
  · have h7 := Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos h2 h3)) (Set.mem_Ioi.2 (pow_pos h4 2)) h
    rw [h7, sub_self, eq_comm, pow_eq_zero_iff two_ne_zero, mul_eq_zero] at h6
    rcases h6 with h8 | h8 <;> linarith

/-- **Example 6.7, problem (6.5) for an arbitrary symmetric prior** (Strzalecki, p. 90): `P` is a
probability measure on pairs of weights with `P(s(l) > s(r)) = P(s(l) < s(r)) = t`. The objective of
(6.5) at the probability `a` of the left object is `t` times the symmetric function in the book; so
`a = 1/2` is a solution, and it is the only solution if `t > 0`. -/
theorem example_6_7_symmetric {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (P : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure P] {t : ℝ} (h1 : P.real {s | s 1 < s 0} = t)
    (h2 : P.real {s | s 0 < s 1} = t) :
    (∀ a : ℝ, ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
        (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P =
      t * (Real.log (a * Real.exp (w / κ) + (1 - a)) +
        Real.log (a + (1 - a) * Real.exp (w / κ)))) ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
          (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P ≤
        ∫ s, Real.log (1 / 2 * Real.exp (weightPayoff w 0 s / κ) +
          (1 - 1 / 2) * Real.exp (weightPayoff w 1 s / κ)) ∂P ∧
      (0 < t → ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
          (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P =
        ∫ s, Real.log (1 / 2 * Real.exp (weightPayoff w 0 s / κ) +
          (1 - 1 / 2) * Real.exp (weightPayoff w 1 s / κ)) ∂P → a = 1 / 2) := by
  have m1 : MeasurableSet {s : Fin 2 → ℝ | s 1 < s 0} :=
    measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)
  have m2 : MeasurableSet {s : Fin 2 → ℝ | s 0 < s 1} :=
    measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)
  have key : ∀ a : ℝ, ∫ s, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
      (1 - a) * Real.exp (weightPayoff w 1 s / κ)) ∂P =
        t * (Real.log (a * Real.exp (w / κ) + (1 - a)) +
          Real.log (a + (1 - a) * Real.exp (w / κ))) := by
    intro a
    have h3 : ∀ s : Fin 2 → ℝ, Real.log (a * Real.exp (weightPayoff w 0 s / κ) +
        (1 - a) * Real.exp (weightPayoff w 1 s / κ)) =
          Set.indicator {s : Fin 2 → ℝ | s 1 < s 0}
            (fun _ => Real.log (a * Real.exp (w / κ) + (1 - a))) s +
          Set.indicator {s : Fin 2 → ℝ | s 0 < s 1}
            (fun _ => Real.log (a + (1 - a) * Real.exp (w / κ))) s := by
      intro s
      rcases lt_trichotomy (s 0) (s 1) with h | h | h
      · simp [weightPayoff, Set.indicator, h, h.not_gt]
      · simp [weightPayoff, Set.indicator, h]
      · simp [weightPayoff, Set.indicator, h, h.not_gt]
    simp only [h3]
    rw [integral_add ((integrable_const _).indicator m1) ((integrable_const _).indicator m2),
      integral_indicator_const _ m1, integral_indicator_const _ m2, h1, h2, smul_eq_mul,
      smul_eq_mul, mul_add]
  refine ⟨key, fun a h0 h3 => ?_⟩
  have ht : 0 ≤ t := h1 ▸ measureReal_nonneg
  have hE : 1 < Real.exp (w / κ) := Real.one_lt_exp_iff.2 (div_pos hw hκ)
  have e : Real.log (1 / 2 * Real.exp (w / κ) + (1 - 1 / 2)) +
      Real.log (1 / 2 + (1 - 1 / 2) * Real.exp (w / κ)) =
        2 * Real.log ((Real.exp (w / κ) + 1) / 2) := by
    rw [two_mul]
    congr 2 <;> ring
  obtain ⟨h4, h5⟩ := log_add_log_le hE h0 h3
  rw [key, key, e]
  exact ⟨mul_le_mul_of_nonneg_left h4 ht, fun h6 h7 => h5 (mul_left_cancel₀ h6.ne' h7)⟩

universe u

variable {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Example 6.7** (Strzalecki, p. 90) for a prior with finite support: `z s` is the pair of
weights in the state `s : S`. The prior is symmetric, `P(z(l) > z(r)) = P(z(l) < z(r))`, and these
probabilities are positive. With mutual information as the cost, for every optimal choice
probabilities the average probability of each object is one half, and in every state of positive
probability the probability of the left object is the step function of the book. -/
theorem example_6_7 {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (p : beliefSet S) (z : S → Fin 2 → ℝ)
    (hsym : ∑ s with z s 1 < z s 0, (p : S → ℝ) s = ∑ s with z s 0 < z s 1, (p : S → ℝ) s)
    (hpos : 0 < ∑ s with z s 1 < z s 0, (p : S → ℝ) s) {r : S → Fin 2 → ℝ}
    (h : ActiveMenuRep (miCost κ) p (fun x s => weightPayoff w x (z s)) Finset.univ
      Finset.univ_nonempty r) :
    (∀ x, messageProb (p : S → ℝ) r x = 1 / 2) ∧
      ∀ s, 0 < (p : S → ℝ) s → r s 0 = stepFunction κ w (z s) ∧
        r s 1 = 1 - stepFunction κ w (z s) := by
  obtain ⟨h1, h2, -⟩ := lemma_6_6 hκ h
  set t := ∑ s with z s 1 < z s 0, (p : S → ℝ) s with ht
  have hsum : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
      ∑ y, g y = g ⟨0, Finset.mem_univ _⟩ + g ⟨1, Finset.mem_univ _⟩ := by
    intro g
    refine (Finset.sum_coe_sort Finset.univ fun y => g ⟨y, Finset.mem_univ y⟩).trans ?_
    rw [Fin.sum_univ_two]
  have hE : 1 < Real.exp (w / κ) := Real.one_lt_exp_iff.2 (div_pos hw hκ)
  -- the objective of (6.5)
  have key : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ, g ∈ beliefSet _ →
      logObjective κ (p : S → ℝ)
          (fun (x : ↥(Finset.univ : Finset (Fin 2))) s => weightPayoff w x (z s)) g =
        t * (Real.log (g ⟨0, Finset.mem_univ _⟩ * Real.exp (w / κ) +
          (1 - g ⟨0, Finset.mem_univ _⟩)) + Real.log (g ⟨0, Finset.mem_univ _⟩ +
            (1 - g ⟨0, Finset.mem_univ _⟩) * Real.exp (w / κ))) := by
    intro g hg
    have hg1 := hg.2
    rw [hsum] at hg1
    have hg2 : g ⟨1, Finset.mem_univ _⟩ = 1 - g ⟨0, Finset.mem_univ _⟩ := by linarith
    rw [mul_add]
    nth_rw 2 [hsym]
    rw [ht, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsum, hg2]
    rcases lt_trichotomy (z s 0) (z s 1) with h3 | h3 | h3
    · simp [weightPayoff, h3, h3.not_gt, mul_comm]
    · simp [weightPayoff, h3]
    · simp [weightPayoff, h3, h3.not_gt, mul_comm]
  have hb := h1.1
  have hb1 := hb.2
  rw [hsum] at hb1
  have hb0 : 0 ≤ messageProb (p : S → ℝ) r 0 := hb.1 ⟨0, Finset.mem_univ _⟩
  have hb2 : 0 ≤ messageProb (p : S → ℝ) r 1 := hb.1 ⟨1, Finset.mem_univ _⟩
  have hhalf : (fun _ : ↥(Finset.univ : Finset (Fin 2)) => (1 / 2 : ℝ)) ∈ beliefSet _ :=
    ⟨fun _ => by norm_num, by rw [hsum]; norm_num⟩
  have h3 := h1.2 _ hhalf
  rw [key _ hhalf, key _ hb] at h3
  have e : Real.log (1 / 2 * Real.exp (w / κ) + (1 - 1 / 2)) +
      Real.log (1 / 2 + (1 - 1 / 2) * Real.exp (w / κ)) =
        2 * Real.log ((Real.exp (w / κ) + 1) / 2) := by
    rw [two_mul]
    congr 2 <;> ring
  rw [e] at h3
  obtain ⟨h4, h5⟩ := log_add_log_le hE hb0 (by linarith)
  have a0 : messageProb (p : S → ℝ) r 0 = 1 / 2 :=
    h5 (le_antisymm h4 (le_of_mul_le_mul_left h3 hpos))
  have a1 : messageProb (p : S → ℝ) r 1 = 1 / 2 := by linarith
  have hE0 := Real.exp_pos (w / κ)
  refine ⟨fun x => by fin_cases x; exacts [a0, a1], fun s hs => ?_⟩
  rw [h2 s hs 0 (Finset.mem_univ _), h2 s hs 1 (Finset.mem_univ _), Fin.sum_univ_two, a0, a1]
  rcases lt_trichotomy (z s 0) (z s 1) with h6 | h6 | h6
  · simp only [weightPayoff, stepFunction, h6, h6.not_gt, sub_zero, sub_self, ite_true, ite_false,
      zero_div, Real.exp_zero]
    constructor <;> field_simp <;> ring
  · simp only [weightPayoff, stepFunction, h6, lt_self_iff_false, sub_zero, sub_self, ite_false,
      zero_div, Real.exp_zero]
    norm_num
  · simp only [weightPayoff, stepFunction, h6, h6.not_gt, sub_zero, sub_self, ite_true, ite_false,
      zero_div, Real.exp_zero]
    constructor <;> field_simp
    ring

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If the two weights are equal with probability one, then the prior is symmetric, but every
probability solves (6.5), not only one half (Strzalecki, p. 90, "the solution must be
symmetric"). -/
theorem example_6_7_equal_weights {κ w : ℝ} (p : S → ℝ) (z : S → Fin 2 → ℝ)
    (h : ∀ s, z s 0 = z s 1) {g : Fin 2 → ℝ} (hg : g ∈ beliefSet (Fin 2)) :
    IsSolution κ p (fun x s => weightPayoff w x (z s)) g := by
  have key : ∀ g ∈ beliefSet (Fin 2),
      logObjective κ p (fun x s => weightPayoff w x (z s)) g = 0 := by
    intro g hg
    have h1 := hg.2
    rw [Fin.sum_univ_two] at h1
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [weightPayoff, h s, h1]
  exact ⟨hg, fun g' hg' => by rw [key g hg, key g' hg']⟩

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prior-independent cost functions

Strzalecki, *Stochastic Choice Theory*, Sections 6.2.2 (p. 87) and 6.4 (p. 93).

* `costOfExperiments h` is the cost function `c_h` made from a cost function `h` on experiments;
  `claim_6_2_cost_of_experiments` shows that it is well defined (footnote 5) and prior-independent.
* `claim_6_4_channel_capacity`: channel capacity is a maximum, and it is prior-independent.
* `claim_6_4_likelihood_separable`: a PS cost function is prior-independent iff it is
  likelihood-separable, `c(μ) = ∫ φ(q / p_μ) μ(dq)` with `φ` continuous and sublinear. The condition
  `φ(1) = 0` is missing in the book (`claim_6_4_likelihood_separable_printed_false`).
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Costs of experiments -/

/-- For a prior with full support, the law of `β` is more informative than the law of `β'` iff `β'`
is a garbling of `β`. -/
theorem moreInformative_iff_isGarbling {M M' : Type*} [Fintype M] [Fintype M'] {p : beliefSet S}
    (hp : FullSupport p) {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ}
    (hβ' : IsExperiment β') :
    MoreInformative (experimentLaw p β hβ) (experimentLaw p β' hβ') ↔ IsGarbling β' β := by
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h := p.2.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  rw [moreInformative_iff_isDilation p hβ hβ']
  have h1 := (theorem_A_6_4_3 hβ hβ').out 2 1
  exact ⟨fun h => h1.1 ⟨p, p.2, hp, h⟩, fun h => h.isDilation hβ hβ' p.2⟩

/-- Experiments with the same law for one prior with full support have the same law for all
priors. -/
theorem experimentLaw_eq_of_eq {M M' : Type*} [Fintype M] [Fintype M'] {p : beliefSet S}
    (hp : FullSupport p) {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ}
    (hβ' : IsExperiment β') (h : experimentLaw p β hβ = experimentLaw p β' hβ') :
    IsGarbling β' β ∧ IsGarbling β β' :=
  ⟨(moreInformative_iff_isGarbling hp hβ hβ').1 (h ▸ MoreInformative.refl _),
    (moreInformative_iff_isGarbling hp hβ' hβ).1 (h ▸ MoreInformative.refl _)⟩

/-- A cost function on experiments. The messages are `0, …, n - 1`. -/
abbrev ExperimentCost (S : Type*) := ∀ n : ℕ, (S → Fin n → ℝ) → ℝ≥0∞

/-- A cost function on experiments is **Blackwell-monotone** if a garbling is not more costly. -/
def GarblingMonotone (h : ExperimentCost S) : Prop :=
  ∀ (n n' : ℕ) (β : S → Fin n → ℝ) (β' : S → Fin n' → ℝ), IsExperiment β → IsExperiment β' →
    IsGarbling β' β → h n' β' ≤ h n β

/-- The cost function `c_h` (Strzalecki, p. 87): `c_h(μ)` is the cost `h(β)` of an experiment that
gives `μ`; it is infinite if no experiment with finitely many messages gives `μ`. -/
noncomputable def costOfExperiments (h : ExperimentCost S) : CostFunction S := fun μ =>
  ⨅ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β)
    (_ : experimentLaw (meanBelief μ) β hβ = μ), h n β

/-- **It does not matter which experiment is chosen** (Strzalecki, p. 87, footnote 5). -/
theorem claim_6_2_choice_of_experiment {h : ExperimentCost S} (hh : GarblingMonotone h)
    {p : beliefSet S} (hp : FullSupport p) {n n' : ℕ} {β : S → Fin n → ℝ} (hβ : IsExperiment β)
    {β' : S → Fin n' → ℝ} (hβ' : IsExperiment β')
    (he : experimentLaw p β hβ = experimentLaw p β' hβ') : h n β = h n' β' := by
  obtain ⟨h1, h2⟩ := experimentLaw_eq_of_eq hp hβ hβ' he
  exact le_antisymm (hh _ _ _ _ hβ' hβ h2) (hh _ _ _ _ hβ hβ' h1)

theorem costOfExperiments_eq {h : ExperimentCost S} (hh : GarblingMonotone h) {p : beliefSet S}
    (hp : FullSupport p) {n : ℕ} {β : S → Fin n → ℝ} (hβ : IsExperiment β) :
    costOfExperiments h (experimentLaw p β hβ) = h n β := by
  have h1 : meanBelief (experimentLaw p β hβ) = p := meanBelief_eq (barycenter_experimentLaw p hβ)
  refine le_antisymm ?_
    (le_iInf fun n' => le_iInf fun β' => le_iInf fun hβ' => le_iInf fun he => ?_)
  · refine iInf_le_of_le n (iInf_le_of_le β (iInf_le_of_le hβ (iInf_le_of_le ?_ le_rfl)))
    rw [h1]
  · rw [h1] at he
    exact (claim_6_2_choice_of_experiment hh hp hβ hβ' he.symm).le

/-- To rename the messages does not change the law. -/
theorem experimentLaw_relabel {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M')
    (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β)
    (hβ' : IsExperiment fun s m => β s (e.symm m)) :
    experimentLaw p (fun s m => β s (e.symm m)) hβ' = experimentLaw p β hβ := by
  refine law_ext fun φ hφ => ?_
  rw [expect_experimentLaw p _ hφ, expect_experimentLaw p _ hφ, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : messageProb (p : S → ℝ) (fun s m => β s (e.symm m)) (e m) =
      messageProb (p : S → ℝ) β m := by simp [messageProb]
  have h2 : posterior (p : S → ℝ) (fun s m => β s (e.symm m)) (e m) =
      posterior (p : S → ℝ) β m := by
    funext s
    rw [posterior, posterior, h1, Equiv.symm_apply_apply]
  rw [h1, h2]

omit [Fintype S] in
theorem isExperiment_relabel {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M') {β : S → M → ℝ}
    (hβ : IsExperiment β) : IsExperiment fun s m => β s (e.symm m) := fun s =>
  ⟨fun _ => (hβ s).1 _, (Equiv.sum_comp e.symm (β s)).trans (hβ s).2⟩

/-- A cost function whose value at `p ⊕ β` is a function of the experiment is prior-independent. -/
theorem priorIndependent_of_eq {c : CostFunction S} {h : ExperimentCost S}
    (hc : ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      c (experimentLaw p β hβ) = h n β) : PriorIndependent c := by
  intro M _ β hβ p p' hp hp'
  have h1 := isExperiment_relabel (Fintype.equivFin M) hβ
  rw [← experimentLaw_relabel (Fintype.equivFin M) p hβ h1,
    ← experimentLaw_relabel (Fintype.equivFin M) p' hβ h1, hc p hp, hc p' hp']

/-- **From costs of experiments to costs of laws** (Strzalecki, p. 87): if `h` is
Blackwell-monotone, then `c_h(p ⊕ β) = h(β)` for all priors `p` with full support, and `c_h` is
prior-independent. -/
theorem claim_6_2_cost_of_experiments {h : ExperimentCost S} (hh : GarblingMonotone h) :
    (∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      costOfExperiments h (experimentLaw p β hβ) = h n β) ∧
        PriorIndependent (costOfExperiments h) :=
  ⟨fun _ hp _ _ hβ => costOfExperiments_eq hh hp hβ,
    priorIndependent_of_eq fun _ hp _ _ hβ => costOfExperiments_eq hh hp hβ⟩

/-- **Not all cost functions come from costs of experiments** (Strzalecki, p. 87): mutual
information does not. -/
theorem claim_6_2_not_from_experiments {κ : ℝ} (hκ : 0 < κ) [Nontrivial S] :
    ¬ ∃ h : ExperimentCost S, ∀ p : beliefSet S, FullSupport p →
      ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
        miCost κ (experimentLaw p β hβ) = h n β := fun ⟨_, h⟩ =>
  proposition_6_11_mutual_information hκ (priorIndependent_of_eq h)

/-! ### Channel capacity -/

/-- Mutual information as the entropy of the message minus the mean entropy of the message given
the state. -/
theorem mutualInformation_eq_entropy {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : mutualInformation (p : S → ℝ) β =
      entropy (messageProb (p : S → ℝ) β) - ∑ s, (p : S → ℝ) s * entropy (β s) := by
  have h1 : entropy (messageProb (p : S → ℝ) β) =
      -∑ s, ∑ m, (p : S → ℝ) s * β s m * Real.log (messageProb (p : S → ℝ) β m) := by
    rw [entropy, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, Real.negMulLog, neg_mul]
    rfl
  rw [h1, mutualInformation, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [relEntropy, entropy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Real.negMulLog]
  by_cases h : (p : S → ℝ) s * β s m = 0
  · rcases mul_eq_zero.1 h with h2 | h2 <;> simp [h2]
  · have h4 : messageProb (p : S → ℝ) β m ≠ 0 := by
      intro h5
      rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (p.2.1 t) ((hβ t).1 m)] at h5
      exact h (h5 s (Finset.mem_univ s))
    rw [Real.log_div (right_ne_zero_of_mul h) h4]
    ring

/-- **Channel capacity** (Strzalecki, p. 93): the largest mutual information over all priors. -/
noncomputable def channelCapacity {M : Type*} [Fintype M] (β : S → M → ℝ) : ℝ :=
  ⨆ p : beliefSet S, mutualInformation (p : S → ℝ) β

theorem continuous_mutualInformation {M : Type*} [Fintype M] {β : S → M → ℝ}
    (hβ : IsExperiment β) :
    Continuous fun p : beliefSet S => mutualInformation (p : S → ℝ) β := by
  simp only [mutualInformation_eq_entropy _ hβ]
  have h1 : ∀ s, Continuous fun p : beliefSet S => (p : S → ℝ) s := fun s =>
    (continuous_apply s).comp continuous_subtype_val
  refine (continuous_entropy.comp (continuous_pi fun m => ?_)).sub
    (continuous_finsetSum _ fun s _ => (h1 s).mul continuous_const)
  exact continuous_finsetSum _ fun s _ => (h1 s).mul continuous_const

theorem bddAbove_mutualInformation {M : Type*} [Fintype M] {β : S → M → ℝ}
    (hβ : IsExperiment β) :
    BddAbove (Set.range fun p : beliefSet S => mutualInformation (p : S → ℝ) β) := by
  have := compactSpace_beliefSet S
  exact (isCompact_range (continuous_mutualInformation hβ)).bddAbove

theorem mutualInformation_le_of_isGarbling {M M' : Type*} [Fintype M] [Fintype M']
    (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ}
    (hβ' : IsExperiment β') (h : IsGarbling β' β) :
    mutualInformation (p : S → ℝ) β' ≤ mutualInformation (p : S → ℝ) β := by
  have h1 := (isUPS_miCost (S := S) zero_le_one).isPS.properties.2.1 _ _
    (moreInformative_of_isGarbling p hβ hβ' h)
  have h2 := ENNReal.toReal_mono ((isUPS_miCost (S := S) zero_le_one).isPS.properties.1 _) h1
  rwa [toReal_miCost_experimentLaw zero_le_one, toReal_miCost_experimentLaw zero_le_one, one_mul,
    one_mul] at h2

theorem garblingMonotone_channelCapacity [Nonempty S] :
    GarblingMonotone fun (n : ℕ) (β : S → Fin n → ℝ) => ENNReal.ofReal (channelCapacity β) := by
  intro n n' β β' hβ hβ' h
  have : Nonempty (beliefSet S) := ⟨⟨_, (uniform_mem S).1⟩⟩
  exact ENNReal.ofReal_le_ofReal (ciSup_mono (bddAbove_mutualInformation hβ) fun p =>
    mutualInformation_le_of_isGarbling p hβ hβ' h)

/-- **Channel capacity is a prior-independent cost function** (Strzalecki, p. 93). The maximum over
the priors exists, a garbling has a smaller capacity, and the cost function that is made from the
capacity is prior-independent. -/
theorem claim_6_4_channel_capacity [Nonempty S] :
    (∀ (n : ℕ) (β : S → Fin n → ℝ), IsExperiment β → ∃ p : beliefSet S,
      mutualInformation (p : S → ℝ) β = channelCapacity β ∧
        ∀ p' : beliefSet S, mutualInformation (p' : S → ℝ) β ≤ channelCapacity β) ∧
    ∃ c : CostFunction S, PriorIndependent c ∧ ∀ p : beliefSet S, FullSupport p →
      ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
        c (experimentLaw p β hβ) = ENNReal.ofReal (channelCapacity β) := by
  constructor
  · intro n β hβ
    have := compactSpace_beliefSet S
    have : Nonempty (beliefSet S) := ⟨⟨_, (uniform_mem S).1⟩⟩
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_mutualInformation hβ).continuousOn
    have h1 : ∀ p' : beliefSet S, mutualInformation (p' : S → ℝ) β ≤ channelCapacity β :=
      le_ciSup (bddAbove_mutualInformation hβ)
    exact ⟨p, le_antisymm (h1 p) (ciSup_le fun p' => hp (Set.mem_univ p')), h1⟩
  · obtain ⟨h1, h2⟩ := claim_6_2_cost_of_experiments (S := S) garblingMonotone_channelCapacity
    exact ⟨_, h2, h1⟩

/-! ### Likelihood-separable costs -/

/-- `φ` is **continuous and sublinear** on the vectors with nonnegative coordinates: subadditive and
positively homogeneous. -/
def IsSublinear (φ : (S → ℝ) → ℝ) : Prop :=
  ContinuousOn φ {x | ∀ s, 0 ≤ x s} ∧
  (∀ x y : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ y s) → φ (x + y) ≤ φ x + φ y) ∧
  ∀ (a : ℝ) (x : S → ℝ), 0 ≤ a → (∀ s, 0 ≤ x s) → φ (a • x) = a * φ x

/-- `c` is **likelihood-separable** (Strzalecki, p. 93): `c(μ) = ∫ φ(q / p_μ) μ(dq)`, where `φ` is
continuous and sublinear, for all `μ` whose mean has full support. The condition `φ(1) = 0`, which
says that no information is free, is not in the book. -/
def IsLikelihoodSeparable (c : CostFunction S) : Prop :=
  ∃ φ : (S → ℝ) → ℝ, IsSublinear φ ∧ φ 1 = 0 ∧ ∀ μ : Law S, (∀ s, 0 < barycenter μ s) →
    c μ ≠ ⊤ ∧ (c μ).toReal = expect μ fun q => φ (q / barycenter μ)

theorem IsSublinear.convexOn_likelihood {φ : (S → ℝ) → ℝ} (h : IsSublinear φ) {p : S → ℝ}
    (hp : ∀ s, 0 < p s) : ConvexOn ℝ (beliefSet S) (fun q => φ (q / p)) ∧
      ContinuousOn (fun q => φ (q / p)) (beliefSet S) := by
  have h0 : ∀ q ∈ beliefSet S, ∀ s, 0 ≤ (q / p) s := fun q hq s => div_nonneg (hq.1 s) (hp s).le
  refine ⟨⟨convex_beliefSet S, fun x hx y hy a b ha hb _ => ?_⟩, ?_⟩
  · have h1 : (a • x + b • y) / p = a • (x / p) + b • (y / p) := by
      funext s
      simp only [Pi.div_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    dsimp only
    rw [h1, smul_eq_mul, smul_eq_mul, ← h.2.2 a _ ha (h0 x hx), ← h.2.2 b _ hb (h0 y hy)]
    exact h.2.1 _ _ (fun s => mul_nonneg ha (h0 x hx s)) fun s => mul_nonneg hb (h0 y hy s)
  · refine h.1.comp (Continuous.continuousOn ?_) h0
    exact continuous_pi fun s => (continuous_apply s).div_const _

/-- For a sublinear function the integral depends only on the experiment. -/
theorem IsSublinear.expect_experimentLaw {φ : (S → ℝ) → ℝ} (h : IsSublinear φ) {p : beliefSet S}
    (hp : FullSupport p) {M : Type*} [Fintype M] {β : S → M → ℝ} (hβ : IsExperiment β) :
    expect (experimentLaw p β hβ) (fun q => φ (q / (p : S → ℝ))) = ∑ m, φ fun s => β s m := by
  rw [RationalInattention.expect_experimentLaw p hβ (h.convexOn_likelihood hp).2]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := posterior_mem p.2 fun s => (hβ s).1 m
  have h2 : ∀ s, 0 ≤ (posterior (p : S → ℝ) β m / (p : S → ℝ)) s := fun s =>
    div_nonneg (h1.1 s) (hp s).le
  rw [← h.2.2 _ _ ((messageProb_mem p hβ).1 m) h2]
  congr 1
  funext s
  rw [Pi.smul_apply, Pi.div_apply, smul_eq_mul, ← mul_div_assoc,
    messageProb_mul_posterior p.2.1 fun s => (hβ s).1 m]
  exact mul_div_cancel_left₀ _ (hp s).ne'

/-- **A likelihood-separable cost function is prior-independent** (Strzalecki, p. 93), and it is
posterior-separable at all priors with full support, with `D(q, p) = φ(q / p)`. -/
theorem IsLikelihoodSeparable.priorIndependent {c : CostFunction S}
    (h : IsLikelihoodSeparable c) : PriorIndependent c ∧
      ∃ D : (S → ℝ) → (S → ℝ) → ℝ, ∀ p : beliefSet S, FullSupport p →
        ConvexOn ℝ (beliefSet S) (fun q => D q p) ∧ ContinuousOn (fun q => D q p) (beliefSet S) ∧
          ∀ μ, barycenter μ = p → c μ ≠ ⊤ ∧
            (c μ).toReal = expect μ fun q => D q p - D p p := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  constructor
  · intro M _ β hβ p p' hp hp'
    have hb := barycenter_experimentLaw p hβ
    have hb' := barycenter_experimentLaw p' hβ
    obtain ⟨h4, h5⟩ := h3 (experimentLaw p β hβ) (hb ▸ hp)
    obtain ⟨h6, h7⟩ := h3 (experimentLaw p' β hβ) (hb' ▸ hp')
    rw [hb, h1.expect_experimentLaw hp hβ] at h5
    rw [hb', h1.expect_experimentLaw hp' hβ] at h7
    exact (ENNReal.toReal_eq_toReal_iff' h4 h6).1 (h5.trans h7.symm)
  · refine ⟨fun q p => φ (q / p), fun p hp => ⟨(h1.convexOn_likelihood hp).1,
      (h1.convexOn_likelihood hp).2, fun μ hμ => ?_⟩⟩
    have h4 : (p : S → ℝ) / (p : S → ℝ) = 1 := funext fun s => div_self (hp s).ne'
    have h5 := h3 μ (hμ ▸ hp)
    rw [hμ] at h5
    simpa only [h4, h2, sub_zero] using h5

/-- A law with finite support and a mean with full support is the law of an experiment. -/
theorem exists_experimentLaw_eq {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ beliefSet (Fin n))
    (q : Fin n → beliefSet S) {p : beliefSet S} (hp : FullSupport p)
    (h : barycenter (finiteBeliefLaw w hw q) = p) :
    ∃ (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      experimentLaw p β hβ = finiteBeliefLaw w hw q := by
  have h1 : ∀ s, ∑ i, w i * (q i : S → ℝ) s = (p : S → ℝ) s := fun s => by
    rw [← h]
    exact (expect_finiteBeliefLaw hw q (continuousOn_coord s)).symm
  let β : S → Fin n → ℝ := fun s i => w i * (q i : S → ℝ) s / (p : S → ℝ) s
  have hβ : IsExperiment β := fun s =>
    ⟨fun i => div_nonneg (mul_nonneg (hw.1 i) ((q i).2.1 s)) (hp s).le, by
      simp only [β]
      rw [← Finset.sum_div, h1, div_self (hp s).ne']⟩
  refine ⟨β, hβ, law_ext fun φ hφ => ?_⟩
  rw [expect_experimentLaw p hβ hφ, expect_finiteBeliefLaw hw q hφ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ s, (p : S → ℝ) s * β s i = w i * (q i : S → ℝ) s := fun s =>
    mul_div_cancel₀ _ (hp s).ne'
  have h3 : messageProb (p : S → ℝ) β i = w i := by
    rw [messageProb_eq, Finset.sum_congr rfl fun s _ => h2 s, ← Finset.mul_sum, (q i).2.2, mul_one]
  by_cases h4 : w i = 0
  · rw [h3, h4, zero_mul, zero_mul]
  · have h5 : posterior (p : S → ℝ) β i = q i := by
      funext s
      rw [posterior_eq_div (h3.trans_ne h4), h2, h3, mul_div_cancel_left₀ _ h4]
    rw [h3, h5]

/-- The homogeneous extension of a function on beliefs, normalized at the uniform belief. -/
noncomputable def homogeneousExtension (ψ : (S → ℝ) → ℝ) (x : S → ℝ) : ℝ :=
  (∑ s, x s) / Fintype.card S * (ψ (fun s => x s / ∑ t, x t) - ψ fun _ => (Fintype.card S : ℝ)⁻¹)

theorem normalize_mem {x : S → ℝ} (h0 : ∀ s, 0 ≤ x s) (h : ∑ s, x s ≠ 0) :
    (fun s => x s / ∑ t, x t) ∈ beliefSet S :=
  ⟨fun s => div_nonneg (h0 s) (Finset.sum_nonneg fun t _ => h0 t), by
    rw [← Finset.sum_div, div_self h]⟩

theorem isSublinear_homogeneousExtension {ψ : (S → ℝ) → ℝ} (h1 : ConvexOn ℝ (beliefSet S) ψ)
    (h2 : ContinuousOn ψ (beliefSet S)) : IsSublinear (homogeneousExtension ψ) := by
  have hz : ∀ x : S → ℝ, ∑ s, x s = 0 → homogeneousExtension ψ x = 0 := fun x hx => by
    rw [homogeneousExtension, hx, zero_div, zero_mul]
  have hzero : ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → ∑ s, x s = 0 → x = 0 := fun x h0 hx =>
    funext fun s => (Finset.sum_eq_zero_iff_of_nonneg fun t _ => h0 t).1 hx s (Finset.mem_univ s)
  have hsum : Continuous fun x : S → ℝ => ∑ s, x s :=
    continuous_finsetSum _ fun s _ => continuous_apply s
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun a x ha hx => ?_⟩
  · by_cases h3 : ∑ s, x s = 0
    · -- at zero: the function on beliefs is bounded
      obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn
        (h2.sub (continuousOn_const (c := ψ fun _ => (Fintype.card S : ℝ)⁻¹)))
      rw [ContinuousWithinAt, hz x h3]
      have h4 : Tendsto (fun y : S → ℝ => (∑ s, y s) / Fintype.card S * |C|)
          (𝓝[{x | ∀ s, 0 ≤ x s}] x) (𝓝 0) := by
        have h5 := (((hsum.div_const (Fintype.card S : ℝ)).mul_const |C|).tendsto x).mono_left
          (nhdsWithin_le_nhds (s := {x | ∀ s, 0 ≤ x s}))
        rwa [h3, zero_div, zero_mul] at h5
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h5 : 0 ≤ (∑ s, y s) / Fintype.card S :=
        div_nonneg (Finset.sum_nonneg fun s _ => hy s) (Nat.cast_nonneg _)
      by_cases h6 : ∑ s, y s = 0
      · rw [hz y h6, h6, zero_div, zero_mul, norm_zero]
      · rw [homogeneousExtension, norm_mul, Real.norm_eq_abs, abs_of_nonneg h5]
        exact mul_le_mul_of_nonneg_left ((hC _ (normalize_mem hy h6)).trans (le_abs_self C)) h5
    · have h4 : ContinuousWithinAt (fun y : S → ℝ => fun s => y s / ∑ t, y t)
          {x | ∀ s, 0 ≤ x s} x := by
        refine continuousWithinAt_pi.2 fun s => ?_
        exact ((continuous_apply s).continuousAt.div hsum.continuousAt h3).continuousWithinAt
      have h5 : Tendsto (fun y : S → ℝ => fun s => y s / ∑ t, y t)
          (𝓝[{x | ∀ s, 0 ≤ x s}] x) (𝓝[beliefSet S] fun s => x s / ∑ t, x t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hsum.continuousAt.eventually_ne h3)] with y hy hy'
        exact normalize_mem hy hy'
      exact ((hsum.div_const _).continuousAt.continuousWithinAt).mul
        (((h2 _ (normalize_mem hx h3)).tendsto.comp h5).sub tendsto_const_nhds)
  · by_cases h3 : ∑ s, x s = 0
    · rw [hzero x hx h3, zero_add, hz 0 (by simp), zero_add]
    by_cases h4 : ∑ s, y s = 0
    · rw [hzero y hy h4, add_zero, hz 0 (by simp), add_zero]
    have h5 : 0 < ∑ s, x s := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hx s) (Ne.symm h3)
    have h6 : 0 < ∑ s, y s := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hy s) (Ne.symm h4)
    have h7 : ∑ s, (x + y) s = ∑ s, x s + ∑ s, y s := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    set a := ∑ s, x s
    set b := ∑ s, y s
    have hab : 0 < a + b := add_pos h5 h6
    have h8 := h1.2 (normalize_mem hx h3) (normalize_mem hy h4) (div_nonneg h5.le hab.le)
      (div_nonneg h6.le hab.le) (by rw [← add_div, div_self hab.ne'])
    have h9 : (a / (a + b)) • (fun s => x s / ∑ t, x t) +
        (b / (a + b)) • (fun s => y s / ∑ t, y t) = fun s => (x + y) s / ∑ t, (x + y) t := by
      funext s
      rw [h7]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change a / (a + b) * (x s / a) + b / (a + b) * (y s / b) = _
      field_simp
    rw [h9, smul_eq_mul, smul_eq_mul] at h8
    have h10 := mul_le_mul_of_nonneg_left h8 (div_nonneg hab.le
      (Nat.cast_nonneg (Fintype.card S) : (0 : ℝ) ≤ _))
    simp only [homogeneousExtension]
    rw [h7]
    rw [h7] at h10
    have h11 : ∀ u v n : ℝ, (a + b) / n * (a / (a + b) * u + b / (a + b) * v) =
        a / n * u + b / n * v := fun u v n => by
      field_simp
    rw [h11] at h10
    change (a + b) / _ * _ ≤ a / _ * _ + b / _ * _
    have h12 : ∀ n k : ℝ, (a + b) / n * k = a / n * k + b / n * k := fun n k => by ring
    rw [mul_sub, mul_sub, mul_sub, h12 _ (ψ fun _ => (Fintype.card S : ℝ)⁻¹)]
    linarith
  · rcases ha.eq_or_lt with h3 | h3
    · rw [← h3, zero_smul, hz 0 (by simp), zero_mul]
    · have h4 : ∑ s, (a • x) s = a * ∑ s, x s := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have h5 : (fun s => (a • x) s / ∑ t, (a • x) t) = fun s => x s / ∑ t, x t := by
        funext s
        rw [h4, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ h3.ne']
      rw [homogeneousExtension, homogeneousExtension, h5, h4]
      ring

/-- **Prior independence and posterior separability** (Strzalecki, p. 93; Denti, Marinacci and
Rustichini): a PS cost function is prior-independent iff it is likelihood-separable. -/
theorem claim_6_4_likelihood_separable {c : CostFunction S} (hc : IsPS c) :
    PriorIndependent c ↔ IsLikelihoodSeparable c := by
  refine ⟨fun hpi => ?_, fun h => h.priorIndependent.1⟩
  obtain ⟨D, hD, hcD⟩ := hc
  by_cases hS : Nonempty S
  swap
  · refine ⟨0, ⟨continuousOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩, rfl,
      fun μ _ => ?_⟩
    rw [not_nonempty_iff] at hS
    have h4 := (barycenter_mem μ).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h4
    exact absurd h4 zero_ne_one
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  have hu : FullSupport u := fun _ => (uniform_mem S).2
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set φ := homogeneousExtension fun q => D q u with hφ
  have h1 : IsSublinear φ := isSublinear_homogeneousExtension (hD u u.2).1 (hD u u.2).2
  -- the formula for experiments
  have key : ∀ (p : beliefSet S), FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ)
      (hβ : IsExperiment β), (c (experimentLaw p β hβ)).toReal =
        expect (experimentLaw p β hβ) fun q => φ (q / (p : S → ℝ)) := by
    intro p hp n β hβ
    rw [hpi _ inferInstance β hβ p u hp hu, (hcD _).2, barycenter_experimentLaw,
      expect_sub_const _ (hD u u.2).2, h1.expect_experimentLaw hp hβ,
      expect_experimentLaw u hβ (hD u u.2).2]
    have h2 : ∀ m, messageProb (u : S → ℝ) β m = (∑ s, β s m) / Fintype.card S := fun m => by
      rw [messageProb_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => inv_mul_eq_div _ _
    have h3 : ∀ m, φ (fun s => β s m) = messageProb (u : S → ℝ) β m *
        D (posterior (u : S → ℝ) β m) u - messageProb (u : S → ℝ) β m * D u u := by
      intro m
      rw [← mul_sub, hφ, homogeneousExtension, h2]
      by_cases h4 : ∑ s, β s m = 0
      · rw [h4, zero_div, zero_mul, zero_mul]
      · have h5 : (fun s => β s m / ∑ t, β t m) = posterior (u : S → ℝ) β m := by
          funext s
          rw [posterior_eq_div (by rw [h2]; exact div_ne_zero h4 hn), h2]
          change _ = (Fintype.card S : ℝ)⁻¹ * β s m / _
          field_simp
        rw [h5]
    simp only [h3]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (messageProb_mem u hβ).2, one_mul]
  refine ⟨φ, h1, ?_, fun μ hμ => ⟨(hcD μ).1, ?_⟩⟩
  · rw [hφ, homogeneousExtension]
    have h2 : (fun s : S => (1 : S → ℝ) s / ∑ t, (1 : S → ℝ) t) =
        fun _ => (Fintype.card S : ℝ)⁻¹ := by
      funext s
      simp
    rw [h2, sub_self, mul_zero]
  · -- approximation of `μ` by laws of experiments
    let p : beliefSet S := meanBelief μ
    have hp : FullSupport p := hμ
    obtain ⟨n, w, hw, q, h2, h3⟩ := exists_finite_approximation μ
    have hb : ∀ k, barycenter (finiteBeliefLaw (w k) (hw k) (q k)) = p := fun k =>
      ((h2 k).barycenter_eq).symm
    have h4 : ∀ k, expect (finiteBeliefLaw (w k) (hw k) (q k)) (fun q => D q p) - D p p =
        expect (finiteBeliefLaw (w k) (hw k) (q k)) fun q => φ (q / (p : S → ℝ)) := by
      intro k
      obtain ⟨β, hβ, h5⟩ := exists_experimentLaw_eq (hw k) (q k) hp (hb k)
      rw [← h5, ← key p hp _ β hβ, (hcD _).2, barycenter_experimentLaw,
        expect_sub_const _ (hD p p.2).2]
    have h5 := (tendsto_law_iff.1 h3 _ (hD p p.2).2).sub_const (D p p)
    simp only [h4] at h5
    have h6 := tendsto_law_iff.1 h3 _ (h1.convexOn_likelihood hp).2
    rw [(hcD μ).2, expect_sub_const μ (hD _ (barycenter_mem μ)).2]
    exact tendsto_nhds_unique h5 h6

/-- **The condition `φ(1) = 0` is needed** (Strzalecki, p. 93): the sum of the coordinates is
continuous and sublinear, but `∫ φ(q / p_μ) μ(dq)` is then the number of states, also for no
information, and a constant positive cost is not PS. -/
theorem claim_6_4_likelihood_separable_printed_false : ∃ (φ : (Fin 2 → ℝ) → ℝ)
    (c : CostFunction (Fin 2)), IsSublinear φ ∧
      (∀ μ : Law (Fin 2), (∀ s, 0 < barycenter μ s) → c μ ≠ ⊤ ∧
        (c μ).toReal = expect μ fun q => φ (q / barycenter μ)) ∧ PriorIndependent c ∧
          ¬ IsPS c := by
  refine ⟨fun x => ∑ s, x s, fun _ => 2, ⟨(continuous_finsetSum _ fun s _ =>
    continuous_apply s).continuousOn, fun x y _ _ => ?_, fun a x _ _ => ?_⟩, fun μ hμ =>
      ⟨ENNReal.ofNat_ne_top, ?_⟩, fun _ _ _ _ _ _ _ _ => rfl, fun h => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  · simp only [Pi.div_apply, div_eq_mul_inv]
    rw [expect_linear, Finset.sum_congr rfl fun s _ => mul_inv_cancel₀ (hμ s).ne']
    simp
  · exact two_ne_zero (h.properties.2.2.1 halfBelief)

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Relative entropy costs

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (pp. 92-93).

* `klDivergence` is the relative entropy with values in `[0, ∞]`. The condition for a finite value
  is reversed in the book (`relativeEntropy_printed_false`).
* `weightedRelativeEntropy` is the WRE cost of an experiment. It satisfies the two axioms of
  constant marginal cost (`claim_6_4_wre_twice`, `claim_6_4_wre_half`), it is a prior-independent
  cost function (`claim_6_4_wre`), and for experiments with positive probabilities it has the
  posterior-separable form (`claim_6_4_wre_ps_form`). It is not PS in the sense of Definition 6.9,
  since it is infinite for full information (`claim_6_4_wre_printed_false`).
* `totalInformation`: the same for total information costs, with the prior as a weight.
* `claim_6_4_cmc_printed_false`: indifference to sequential learning alone does not imply that an
  experiment that is run twice costs twice as much; `claim_6_4_twice` needs prior independence.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice
open scoped ENNReal NNReal

variable {S K : Type*} [Fintype S] [Fintype K]

/-! ### Relative entropy with the value infinity -/

open Classical in
/-- **Relative entropy** `R(a‖b)` (Strzalecki, p. 92), with the corrected condition: it is
`∑ x, a x log (a x / b x)` if `b x = 0` implies `a x = 0`, and `∞` otherwise. -/
noncomputable def klDivergence (a b : K → ℝ) : ℝ≥0∞ :=
  if ∀ x, b x = 0 → a x = 0 then ENNReal.ofReal (relEntropy a b) else ⊤

open Classical in
/-- Relative entropy with the condition that is printed (Strzalecki, p. 92): `b x > 0` implies
`a x > 0`. -/
noncomputable def printedDivergence (a b : K → ℝ) : ℝ≥0∞ :=
  if ∀ x, 0 < b x → 0 < a x then ENNReal.ofReal (relEntropy a b) else ⊤

/-- **The condition in the definition of relative entropy is reversed** (Strzalecki, p. 92). For
`a = (1, 0)` and `b = (1/2, 1/2)` the sum is `log 2` and all its terms are defined, but the printed
condition gives `∞`. For `(1/2, 1/2)` and `(1, 0)` the printed condition holds, although the sum has
the term `1/2 log (1/2 / 0)`. -/
theorem relativeEntropy_printed_false :
    klDivergence ![(1 : ℝ), 0] ![1 / 2, 1 / 2] = ENNReal.ofReal (Real.log 2) ∧
      printedDivergence ![(1 : ℝ), 0] ![1 / 2, 1 / 2] = ⊤ ∧
        klDivergence ![(1 / 2 : ℝ), 1 / 2] ![1, 0] = ⊤ ∧
          printedDivergence ![(1 / 2 : ℝ), 1 / 2] ![1, 0] ≠ ⊤ := by
  refine ⟨?_, ite_eq_right fun h => ?_, ite_eq_right fun h => ?_, ?_⟩
  · rw [klDivergence, ite_eq_left]
    · simp [relEntropy, Fin.sum_univ_two]
    · intro x hx
      fin_cases x <;> simp at hx
  · have h1 := h 1
    simp at h1
  · have h1 := h 1
    simp at h1
  · rw [printedDivergence, ite_eq_left]
    · exact ENNReal.ofReal_ne_top
    · intro x _
      fin_cases x <;> simp

theorem klDivergence_of_pos {a b : K → ℝ} (h : ∀ x, 0 < b x) :
    klDivergence a b = ENNReal.ofReal (relEntropy a b) :=
  ite_eq_left fun x hx => absurd hx (h x).ne'

/-- **Data processing**: a garbling does not increase relative entropy. -/
theorem klDivergence_garble_le {K' : Type*} [Fintype K'] {a b : K → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) {G : K → K' → ℝ} (hG : IsExperiment G) :
    klDivergence (fun y => ∑ x, G x y * a x) (fun y => ∑ x, G x y * b x) ≤ klDivergence a b := by
  classical
  by_cases h : ∀ x, b x = 0 → a x = 0
  swap
  · exact le_top.trans (ite_eq_right h : klDivergence a b = ⊤).ge
  have h0 : ∀ y, ∑ x, G x y * b x = 0 → ∀ x, G x y * a x = 0 := by
    intro y hy x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg ((hG x).1 y) (hb x)).1 hy x
      (Finset.mem_univ x)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2, zero_mul]
    · rw [h x h2, mul_zero]
  have h1 : ∀ y, ∑ x, G x y * b x = 0 → ∑ x, G x y * a x = 0 := fun y hy =>
    Finset.sum_eq_zero fun x _ => h0 y hy x
  rw [klDivergence, klDivergence, ite_eq_left h, ite_eq_left h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : relEntropy a b = ∑ y, ∑ x, G x y * (a x * Real.log (a x / b x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, (hG x).2, one_mul]
  rw [h2]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  set A := ∑ x, G x y * a x with hA
  set B := ∑ x, G x y * b x with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg ((hG x).1 y) (ha x)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg ((hG x).1 y) (hb x)
  rcases hA0.eq_or_lt with h3 | h3
  · -- all terms are zero
    rw [← h3, zero_mul]
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg ((hG x).1 y) (ha x)).1 h3.symm
    refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [← mul_assoc, h4 x hx, zero_mul]
  have hB1 : 0 < B := lt_of_le_of_ne hB0 fun h4 => h3.ne' (h1 y h4.symm)
  have hc : 0 < A / B := div_pos h3 hB1
  have h5 : ∀ x, G x y * (a x - b x * (A / B)) ≤
      G x y * (a x * Real.log (a x / b x)) - G x y * a x * Real.log (A / B) := by
    intro x
    have h6 := sub_le_mul_log_div (ha x) (mul_nonneg (hb x) hc.le) fun h7 =>
      h x ((mul_eq_zero.1 h7).resolve_right hc.ne')
    have h7 : a x * Real.log (a x / (b x * (A / B))) =
        a x * Real.log (a x / b x) - a x * Real.log (A / B) := by
      by_cases h8 : a x = 0
      · simp [h8]
      · have h9 : b x ≠ 0 := fun h10 => h8 (h x h10)
        rw [← div_div, Real.log_div (div_ne_zero h8 h9) hc.ne']
        ring
    rw [h7] at h6
    calc G x y * (a x - b x * (A / B)) ≤
          G x y * (a x * Real.log (a x / b x) - a x * Real.log (A / B)) :=
        mul_le_mul_of_nonneg_left h6 ((hG x).1 y)
      _ = _ := by ring
  have h6 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h5 x
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h6
  have h7 : ∑ x, G x y * (a x - b x * (A / B)) = 0 := by
    have h8 : ∀ x, G x y * (a x - b x * (A / B)) = G x y * a x - G x y * b x * (A / B) :=
      fun x => by ring
    simp only [h8]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA, ← hB, mul_div_cancel₀ A hB1.ne', sub_self]
  rw [h7] at h6
  linarith

/-! ### Weighted relative entropy and constant marginal cost -/

/-- **Weighted relative entropy** (Strzalecki, p. 92): `h(β) = ∑_{s, s'} α s s' R(β s ‖ β s')`. -/
noncomputable def weightedRelativeEntropy (α : S → S → ℝ≥0) (β : S → K → ℝ) : ℝ≥0∞ :=
  ∑ s, ∑ s', (α s s' : ℝ≥0∞) * klDivergence (β s) (β s')

omit [Fintype S] in
theorem klDivergence_isGarbling_le {K' : Type*} [Fintype K'] {β : S → K → ℝ} {β' : S → K' → ℝ}
    (hβ : IsExperiment β) (h : IsGarbling β' β) (s s' : S) :
    klDivergence (β' s) (β' s') ≤ klDivergence (β s) (β s') := by
  obtain ⟨G, hG, h1⟩ := h
  rw [funext (h1 s), funext (h1 s')]
  exact klDivergence_garble_le (hβ s).1 (hβ s').1 hG

theorem garblingMonotone_wre (α : S → S → ℝ≥0) :
    GarblingMonotone fun (n : ℕ) (β : S → Fin n → ℝ) => weightedRelativeEntropy α β :=
  fun _ _ _ _ hβ _ h => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
    mul_le_mul' le_rfl (klDivergence_isGarbling_le hβ h s s')

/-- **WRE is a prior-independent cost function** (Strzalecki, p. 92). -/
theorem claim_6_4_wre (α : S → S → ℝ≥0) : ∃ c : CostFunction S, PriorIndependent c ∧
    ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      c (experimentLaw p β hβ) = weightedRelativeEntropy α β := by
  obtain ⟨h1, h2⟩ := claim_6_2_cost_of_experiments (garblingMonotone_wre α)
  exact ⟨_, h2, h1⟩

/-- The experiment `β` run twice, independently conditional on the state. -/
def twice (β : S → K → ℝ) : S → K × K → ℝ := sequentialExperiment β fun _ => β

omit [Fintype S] in
theorem isExperiment_twice {β : S → K → ℝ} (hβ : IsExperiment β) : IsExperiment (twice β) :=
  isExperiment_sequential hβ fun _ => hβ

/-- Relative entropy is additive for independent repetitions. -/
theorem klDivergence_twice {a b : K → ℝ} (ha : a ∈ beliefSet K) :
    klDivergence (fun z : K × K => a z.1 * a z.2) (fun z : K × K => b z.1 * b z.2) =
      2 * klDivergence a b := by
  by_cases h : ∀ x, b x = 0 → a x = 0
  · have h1 : ∀ z : K × K, b z.1 * b z.2 = 0 → a z.1 * a z.2 = 0 := fun z hz => by
      rcases mul_eq_zero.1 hz with h2 | h2
      · rw [h _ h2, zero_mul]
      · rw [h _ h2, mul_zero]
    have h2 : relEntropy (fun z : K × K => a z.1 * a z.2) (fun z : K × K => b z.1 * b z.2) =
        2 * relEntropy a b := by
      have h3 : ∀ x y, a x * a y * Real.log (a x * a y / (b x * b y)) =
          a x * Real.log (a x / b x) * a y + a x * (a y * Real.log (a y / b y)) := by
        intro x y
        by_cases h4 : a x * a y = 0
        · rcases mul_eq_zero.1 h4 with h5 | h5 <;> simp [h5]
        · have h5 := left_ne_zero_of_mul h4
          have h6 := right_ne_zero_of_mul h4
          rw [mul_div_mul_comm, Real.log_mul (div_ne_zero h5 fun h7 => h5 (h x h7))
            (div_ne_zero h6 fun h7 => h6 (h y h7))]
          ring
      rw [relEntropy, Fintype.sum_prod_type]
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, mul_one]
      rw [← Finset.sum_mul, ha.2, one_mul, two_mul]
      rfl
    rw [klDivergence, klDivergence, ite_eq_left h, ite_eq_left h1, h2,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · have h1 : ¬ ∀ z : K × K, b z.1 * b z.2 = 0 → a z.1 * a z.2 = 0 := fun h2 =>
      h fun x hx => mul_self_eq_zero.1 (h2 (x, x) (by rw [hx, zero_mul]))
    rw [klDivergence, klDivergence, ite_eq_right h, ite_eq_right h1, ENNReal.mul_top two_ne_zero]

/-- **The first axiom of constant marginal cost** (Strzalecki, p. 92): running an experiment twice
costs twice as much, for WRE. -/
theorem claim_6_4_wre_twice (α : S → S → ℝ≥0) {β : S → K → ℝ} (hβ : IsExperiment β) :
    weightedRelativeEntropy α (twice β) = 2 * weightedRelativeEntropy α β := by
  simp only [weightedRelativeEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [mul_left_comm, ← klDivergence_twice (hβ s)]
  rfl

/-- The null experiment, with only one message. -/
def nullExperiment (_ : S) (_ : Unit) : ℝ := 1

omit [Fintype S] in
theorem isExperiment_null : IsExperiment (nullExperiment (S := S)) := fun _ =>
  ⟨fun _ => zero_le_one, by simp [nullExperiment]⟩

theorem experimentLaw_null (p : beliefSet S) :
    experimentLaw p nullExperiment isExperiment_null = pointLaw p := by
  refine law_ext fun φ hφ => ?_
  have h1 : messageProb (p : S → ℝ) nullExperiment () = 1 := by
    simp [messageProb, nullExperiment, p.2.2]
  have h2 : posterior (p : S → ℝ) nullExperiment () = p := by
    funext s
    rw [posterior_eq_div (h1.trans_ne one_ne_zero), h1]
    simp [nullExperiment]
  rw [expect_experimentLaw p _ hφ, expect_pointLaw p hφ, Finset.univ_unique, Finset.sum_singleton]
  exact (congrArg₂ (· * φ ·) h1 h2).trans (one_mul _)

/-- **The second axiom of constant marginal cost** (Strzalecki, p. 92), for every probability
`a > 0` and not only for one half: running an experiment with probability `a`, and the null
experiment otherwise, costs `a` times as much, for WRE. -/
theorem claim_6_4_wre_half (α : S → S → ℝ≥0) {β : S → K → ℝ} {a : ℝ} (h0 : 0 < a) :
    weightedRelativeEntropy α (randomizedExperiment a β nullExperiment) =
      ENNReal.ofReal a * weightedRelativeEntropy α β := by
  simp only [weightedRelativeEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [mul_left_comm]
  congr 1
  have h1 : relEntropy (randomizedExperiment a β nullExperiment s)
      (randomizedExperiment a β nullExperiment s') = a * relEntropy (β s) (β s') := by
    rw [relEntropy, Fintype.sum_sum_type, relEntropy, Finset.mul_sum]
    simp only [randomizedExperiment, Sum.elim_inl, Sum.elim_inr, nullExperiment]
    have h2 : ∑ _ : Unit, (1 - a) * 1 * Real.log ((1 - a) * 1 / ((1 - a) * 1)) = 0 := by
      refine Finset.sum_eq_zero fun _ _ => ?_
      by_cases h3 : (1 - a) * 1 = 0
      · rw [h3, zero_mul]
      · rw [div_self h3, Real.log_one, mul_zero]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_mul_left _ _ h0.ne', mul_assoc]
  by_cases h : ∀ x, β s' x = 0 → β s x = 0
  · have h2 : ∀ x, randomizedExperiment a β nullExperiment s' x = 0 →
        randomizedExperiment a β nullExperiment s x = 0 := by
      rintro (m | m) hm
      · have h3 : a * β s' m = 0 := hm
        change a * β s m = 0
        rw [h m ((mul_eq_zero.1 h3).resolve_left h0.ne'), mul_zero]
      · exact hm
    rw [klDivergence, klDivergence, ite_eq_left h, ite_eq_left h2, h1, ENNReal.ofReal_mul h0.le]
  · have h2 : ¬ ∀ x, randomizedExperiment a β nullExperiment s' x = 0 →
        randomizedExperiment a β nullExperiment s x = 0 := fun h3 => h fun m hm => by
      have h4 : a * β s m = 0 := h3 (Sum.inl m) (by
        change a * β s' m = 0
        rw [hm, mul_zero])
      exact (mul_eq_zero.1 h4).resolve_left h0.ne'
    rw [klDivergence, klDivergence, ite_eq_right h, ite_eq_right h2,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 h0).ne']

/-! ### Constant marginal cost and the two indifference conditions -/

/-- **The second axiom is implied by indifference to randomization** (Strzalecki, p. 92), if no
information is free. -/
theorem claim_6_4_half {c : CostFunction S} (h : IndifferentToRandomization c)
    (hc : Normalized c) (p : beliefSet S) {β : S → K → ℝ} (hβ : IsExperiment β) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    c (experimentLaw p (randomizedExperiment a β nullExperiment)
      (isExperiment_randomized h0 h1 hβ isExperiment_null)) =
        ENNReal.ofReal a * c (experimentLaw p β hβ) := by
  rw [claim_6_4_randomized_law p h0 h1 hβ isExperiment_null, h a h0 h1 _ _ (by
    rw [barycenter_experimentLaw, barycenter_experimentLaw]), experimentLaw_null, hc, mul_zero,
    add_zero]

/-- **The first axiom is implied by indifference to sequential learning if the cost is
prior-independent** (Strzalecki, p. 92). The book does not mention prior independence here. The
probabilities of the experiment are positive, so that all posteriors have full support. -/
theorem claim_6_4_twice {M : Type} [Fintype M] {c : CostFunction S}
    (h : IndifferentToSequentialLearning c) (hc : PriorIndependent c) {p : beliefSet S}
    (hp : FullSupport p) {β : S → M → ℝ} (hβ : IsExperiment β) (hpos : ∀ s m, 0 < β s m) :
    c (experimentLaw p (twice β) (isExperiment_twice hβ)) = 2 * c (experimentLaw p β hβ) := by
  have h1 : experimentLaw p (twice β) (isExperiment_twice hβ) =
      finMix (messageProb (p : S → ℝ) β) (messageProb_mem p hβ) fun m =>
        experimentLaw (posteriorPoint p hβ m) β hβ :=
    claim_6_4_sequential_law p hβ fun _ => hβ
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h2 := p.2.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h2
    exact zero_ne_one h2
  have h2 : ∀ m, FullSupport (posteriorPoint p hβ m) := by
    intro m s
    have h3 : 0 < messageProb (p : S → ℝ) β m :=
      Finset.sum_pos (fun s _ => mul_pos (hp s) (hpos s m)) Finset.univ_nonempty
    change 0 < posterior (p : S → ℝ) β m s
    rw [posterior_eq_div h3.ne']
    exact div_pos (mul_pos (hp s) (hpos s m)) h3
  rw [h1, h M inferInstance _ _ (posteriorPoint p hβ) _ fun m => barycenter_experimentLaw _ hβ,
    Finset.sum_congr rfl fun m _ => by rw [hc M inferInstance β hβ _ p (h2 m) hp],
    ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => (messageProb_mem p hβ).1 m,
    (messageProb_mem p hβ).2, ENNReal.ofReal_one, one_mul, two_mul]
  rfl

/-- **Indifference to sequential learning does not imply the first axiom** (Strzalecki, p. 92):
mutual information is indifferent to sequential learning, but learning the state twice costs the
same as learning it once, and this cost is positive. -/
theorem claim_6_4_cmc_printed_false :
    ∃ (c : CostFunction (Fin 2)) (β : Fin 2 → Fin 2 → ℝ) (hβ : IsExperiment β),
      IndifferentToSequentialLearning c ∧
        c (experimentLaw halfBelief (twice β) (isExperiment_twice hβ)) ≠
          2 * c (experimentLaw halfBelief β hβ) := by
  let β : Fin 2 → Fin 2 → ℝ := fun s m => if m = s then 1 else 0
  have hβ : IsExperiment β := fun s =>
    ⟨fun m => by simp only [β]; split_ifs <;> norm_num, by simp [β]⟩
  refine ⟨miCost 1, β, hβ, (isUPS_miCost zero_le_one).indifferentToSequentialLearning,
    fun h => ?_⟩
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, toReal_miCost_experimentLaw zero_le_one,
    toReal_miCost_experimentLaw zero_le_one, one_mul, one_mul] at h1
  have h2 : mutualInformation (halfBelief : Fin 2 → ℝ) β = Real.log 2 := by
    simp [mutualInformation, relEntropy, messageProb, β, halfBelief]
  have h3 : mutualInformation (halfBelief : Fin 2 → ℝ) (twice β) = Real.log 2 := by
    simp [mutualInformation, relEntropy, messageProb, twice, sequentialExperiment, β, halfBelief,
      Fintype.sum_prod_type]
  rw [h2, h3, ENNReal.toReal_ofNat] at h1
  linarith [Real.log_pos one_lt_two]

/-! ### The posterior-separable forms -/

/-- The function `∑_{s, s'} γ s s' q s log (q s / q s')`. With `γ = α` it is `L` for total
information, and with `γ s s' = α s s' / p s` it is `D(q, p)` for WRE (Strzalecki, pp. 92-93). -/
noncomputable def logRatioSum (γ : S → S → ℝ) (q : S → ℝ) : ℝ :=
  ∑ s, ∑ s', γ s s' * (q s * Real.log (q s / q s'))

/-- `logRatioSum` is convex on the beliefs with full support. -/
theorem convexOn_logRatioSum {γ : S → S → ℝ} (hγ : ∀ s s', 0 ≤ γ s s') :
    ConvexOn ℝ {q | q ∈ beliefSet S ∧ ∀ s, 0 < q s} (logRatioSum γ) := by
  have key : ∀ x₁ y₁ x₂ y₂ a b : ℝ, 0 < x₁ → 0 < y₁ → 0 < x₂ → 0 < y₂ → 0 ≤ a → 0 ≤ b →
      a + b = 1 → (a * x₁ + b * x₂) * Real.log ((a * x₁ + b * x₂) / (a * y₁ + b * y₂)) ≤
        a * (x₁ * Real.log (x₁ / y₁)) + b * (x₂ * Real.log (x₂ / y₂)) := by
    intro x₁ y₁ x₂ y₂ a b h1 h2 h3 h4 ha hb hab
    have pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := by
      intro u v hu hv
      rcases ha.eq_or_lt with h5 | h5
      · have : b = 1 := by linarith
        rw [← h5, this, zero_mul, zero_add, one_mul]
        exact hv
      · exact add_pos_of_pos_of_nonneg (mul_pos h5 hu) (mul_nonneg hb hv.le)
    have hX := pos x₁ x₂ h1 h3
    have hY := pos y₁ y₂ h2 h4
    set X := a * x₁ + b * x₂ with hX'
    set Y := a * y₁ + b * y₂ with hY'
    have hc := div_pos hX hY
    have tang : ∀ x y : ℝ, 0 < x → 0 < y →
        x - y * (X / Y) + x * Real.log (X / Y) ≤ x * Real.log (x / y) := by
      intro x y hx hy
      have h5 := sub_le_mul_log_div hx.le (mul_pos hy hc).le
        fun h6 => absurd h6 (mul_pos hy hc).ne'
      rw [← div_div, Real.log_div (div_pos hx hy).ne' hc.ne'] at h5
      linarith
    have h5 := mul_le_mul_of_nonneg_left (tang x₁ y₁ h1 h2) ha
    have h6 := mul_le_mul_of_nonneg_left (tang x₂ y₂ h3 h4) hb
    have h7 : a * (x₁ - y₁ * (X / Y) + x₁ * Real.log (X / Y)) +
        b * (x₂ - y₂ * (X / Y) + x₂ * Real.log (X / Y)) =
          X - Y * (X / Y) + X * Real.log (X / Y) := by
      rw [hX', hY']
      ring
    rw [mul_div_cancel₀ X hY.ne', sub_self, zero_add] at h7
    linarith
  refine ⟨fun x hx y hy a b ha hb hab => ⟨convex_beliefSet S hx.1 hy.1 ha hb hab, fun s => ?_⟩,
    fun x hx y hy a b ha hb hab => ?_⟩
  · rcases ha.eq_or_lt with h5 | h5
    · have : b = 1 := by linarith
      simpa [← h5, this] using hy.2 s
    · exact add_pos_of_pos_of_nonneg (mul_pos h5 (hx.2 s)) (mul_nonneg hb (hy.2 s).le)
  · simp only [logRatioSum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (key (x s) (x s') (y s) (y s') a b (hx.2 s) (hx.2 s')
      (hy.2 s) (hy.2 s') ha hb hab) (hγ s s')
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- The expected change of `logRatioSum` is a weighted sum of relative entropies. -/
theorem logRatioSum_experiment (γ : S → S → ℝ) {p : beliefSet S} (hp : FullSupport p)
    {β : S → K → ℝ} (hβ : IsExperiment β) (hpos : ∀ s m, 0 < β s m) :
    ∑ m, messageProb (p : S → ℝ) β m * logRatioSum γ (posterior (p : S → ℝ) β m) -
      logRatioSum γ (p : S → ℝ) =
        ∑ s, ∑ s', γ s s' * ((p : S → ℝ) s * relEntropy (β s) (β s')) := by
  have hm : ∀ m, S → 0 < messageProb (p : S → ℝ) β m := fun m s =>
    Finset.sum_pos (fun s _ => mul_pos (hp s) (hpos s m)) ⟨s, Finset.mem_univ s⟩
  simp only [logRatioSum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have h1 : ∀ m, messageProb (p : S → ℝ) β m * (γ s s' * (posterior (p : S → ℝ) β m s *
      Real.log (posterior (p : S → ℝ) β m s / posterior (p : S → ℝ) β m s'))) =
        γ s s' * ((p : S → ℝ) s * (β s m * Real.log (β s m / β s' m))) +
          β s m * (γ s s' * ((p : S → ℝ) s * Real.log ((p : S → ℝ) s / (p : S → ℝ) s'))) := by
    intro m
    have h2 := messageProb_mul_posterior p.2.1 (fun s => (hβ s).1 m) s
    have h3 : posterior (p : S → ℝ) β m s / posterior (p : S → ℝ) β m s' =
        ((p : S → ℝ) s / (p : S → ℝ) s') * (β s m / β s' m) := by
      rw [posterior_eq_div (hm m s).ne', posterior_eq_div (hm m s).ne',
        div_div_div_cancel_right₀ (hm m s).ne', mul_div_mul_comm]
    rw [h3, Real.log_mul (div_pos (hp s) (hp s')).ne' (div_pos (hpos s m) (hpos s' m)).ne']
    linear_combination γ s s' * (Real.log ((p : S → ℝ) s / (p : S → ℝ) s') +
      Real.log (β s m / β s' m)) * h2
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hβ s).2, one_mul, add_sub_cancel_right,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- **The posterior-separable form of WRE** (Strzalecki, p. 92), for priors with full support and
experiments with positive probabilities: `h(β) = ∫ [D(q, p) - D(p, p)] (p ⊕ β)(dq)` with
`D(q, p) = ∑ α s s' (q s / p s) log (q s / q s')`, which is convex in `q`. -/
theorem claim_6_4_wre_ps_form (α : S → S → ℝ≥0) {p : beliefSet S} (hp : FullSupport p) :
    ConvexOn ℝ {q | q ∈ beliefSet S ∧ ∀ s, 0 < q s}
      (logRatioSum fun s s' => α s s' / (p : S → ℝ) s) ∧
    ∀ {β : S → K → ℝ}, IsExperiment β → (∀ s m, 0 < β s m) →
      weightedRelativeEntropy α β = ENNReal.ofReal
        (∑ m, messageProb (p : S → ℝ) β m *
          logRatioSum (fun s s' => α s s' / (p : S → ℝ) s) (posterior (p : S → ℝ) β m) -
            logRatioSum (fun s s' => α s s' / (p : S → ℝ) s) (p : S → ℝ)) := by
  refine ⟨convexOn_logRatioSum fun s s' => div_nonneg (α s s').2 (hp s).le,
    fun {β} hβ hpos => ?_⟩
  have hnn : ∀ s s', 0 ≤ relEntropy (β s) (β s') := fun s s' =>
    relEntropy_nonneg (hβ s) (hβ s') fun x hx => absurd hx (hpos s' x).ne'
  have h1 : ∀ s s', 0 ≤ (α s s' : ℝ) / (p : S → ℝ) s *
      ((p : S → ℝ) s * relEntropy (β s) (β s')) := fun s s' =>
    mul_nonneg (div_nonneg (α s s').2 (hp s).le) (mul_nonneg (hp s).le (hnn s s'))
  rw [logRatioSum_experiment _ hp hβ hpos, weightedRelativeEntropy,
    ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [klDivergence_of_pos (hpos s'), ← mul_assoc, div_mul_cancel₀ _ (hp s).ne',
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

omit [Fintype S] in
/-- Full information has an infinite relative entropy between two states. -/
theorem klDivergence_full {n : ℕ} (e : S ≃ Fin n) {s s' : S} (h : s ≠ s') :
    klDivergence (fullExperiment e s) (fullExperiment e s') = ⊤ := by
  refine ite_eq_right fun h1 => ?_
  have h2 := h1 (e s) (by simp [fullExperiment, certainty, h])
  simp [fullExperiment, certainty] at h2

/-- **WRE is not PS in the sense of Definition 6.9** (Strzalecki, p. 92), if a weight `α s s'` with
`s ≠ s'` is positive: the function `D` in Definition 6.9 is real-valued and continuous on the whole
simplex, so PS costs are finite, but WRE is infinite for full information. -/
theorem claim_6_4_wre_printed_false {α : S → S → ℝ≥0} {s s' : S} (hs : s ≠ s') (hα : α s s' ≠ 0)
    {c : CostFunction S} (hc : ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ)
      (hβ : IsExperiment β), c (experimentLaw p β hβ) = weightedRelativeEntropy α β) :
    ¬ IsPS c := by
  intro h
  have : Nonempty S := ⟨s⟩
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  refine h.properties.1 (experimentLaw u (fullExperiment (Fintype.equivFin S))
    (isExperiment_full _)) ?_
  rw [hc u fun _ => (uniform_mem S).2]
  refine ENNReal.sum_eq_top.2 ⟨s, Finset.mem_univ s, ENNReal.sum_eq_top.2 ⟨s', Finset.mem_univ s',
    ?_⟩⟩
  rw [klDivergence_full _ hs]
  exact ENNReal.mul_top (ENNReal.coe_ne_zero.2 hα)

/-! ### Total information -/

/-- **Total information** (Strzalecki, p. 93): `∑_{s, s'} p(s) α s s' R(β s ‖ β s')`. -/
noncomputable def totalInformation (α : S → S → ℝ≥0) (p : S → ℝ) (β : S → K → ℝ) : ℝ≥0∞ :=
  ∑ s, ∑ s', ENNReal.ofReal (p s) * (α s s' : ℝ≥0∞) * klDivergence (β s) (β s')

theorem garblingMonotone_totalInformation (α : S → S → ℝ≥0) (p : S → ℝ) :
    GarblingMonotone fun (n : ℕ) (β : S → Fin n → ℝ) => totalInformation α p β :=
  fun _ _ _ _ hβ _ h => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ =>
    mul_le_mul' le_rfl (klDivergence_isGarbling_le hβ h s s')

/-- Total information is a well-defined cost function (Strzalecki, p. 93). -/
theorem claim_6_4_total_information (α : S → S → ℝ≥0) : ∃ c : CostFunction S,
    ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      c (experimentLaw p β hβ) = totalInformation α (p : S → ℝ) β := by
  refine ⟨fun μ => costOfExperiments (fun _ β => totalInformation α (barycenter μ) β) μ,
    fun p hp n β hβ => ?_⟩
  dsimp only
  rw [barycenter_experimentLaw]
  exact costOfExperiments_eq (garblingMonotone_totalInformation α p) hp hβ

/-- **The UPS form of total information** (Strzalecki, p. 93), for priors with full support and
experiments with positive probabilities: `L(q) = ∑ α s s' q s log (q s / q s')`, which is convex and
does not depend on the prior. -/
theorem claim_6_4_total_information_ups_form (α : S → S → ℝ≥0) :
    ConvexOn ℝ {q | q ∈ beliefSet S ∧ ∀ s, 0 < q s} (logRatioSum fun s s' => α s s') ∧
    ∀ {p : beliefSet S}, FullSupport p → ∀ {β : S → K → ℝ}, IsExperiment β →
      (∀ s m, 0 < β s m) → totalInformation α (p : S → ℝ) β = ENNReal.ofReal
        (∑ m, messageProb (p : S → ℝ) β m *
          logRatioSum (fun s s' => α s s') (posterior (p : S → ℝ) β m) -
            logRatioSum (fun s s' => α s s') (p : S → ℝ)) := by
  refine ⟨convexOn_logRatioSum fun s s' => (α s s').2, fun {p} hp {β} hβ hpos => ?_⟩
  have hnn : ∀ s s', 0 ≤ relEntropy (β s) (β s') := fun s s' =>
    relEntropy_nonneg (hβ s) (hβ s') fun x hx => absurd hx (hpos s' x).ne'
  have h1 : ∀ s s', 0 ≤ (α s s' : ℝ) * ((p : S → ℝ) s * relEntropy (β s) (β s')) := fun s s' =>
    mul_nonneg (α s s').2 (mul_nonneg (hp s).le (hnn s s'))
  rw [logRatioSum_experiment _ hp hβ hpos, totalInformation,
    ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun s' _ => h1 s s']
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [klDivergence_of_pos (hpos s'), ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_mul (hp s).le, ENNReal.ofReal_coe_nnreal]
  ring

/-- **Total information is not UPS in the sense of Definition 6.8** (Strzalecki, p. 93), and not
even PS: it is infinite for full information. -/
theorem claim_6_4_total_information_printed_false {α : S → S → ℝ≥0} {s s' : S} (hs : s ≠ s')
    (hα : α s s' ≠ 0) {c : CostFunction S} (hc : ∀ p : beliefSet S, FullSupport p →
      ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
        c (experimentLaw p β hβ) = totalInformation α (p : S → ℝ) β) : ¬ IsPS c := by
  intro h
  have : Nonempty S := ⟨s⟩
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  refine h.properties.1 (experimentLaw u (fullExperiment (Fintype.equivFin S))
    (isExperiment_full _)) ?_
  rw [hc u fun _ => (uniform_mem S).2]
  refine ENNReal.sum_eq_top.2 ⟨s, Finset.mem_univ s, ENNReal.sum_eq_top.2 ⟨s', Finset.mem_univ s',
    ?_⟩⟩
  rw [klDivergence_full _ hs]
  exact ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (uniform_mem S).2).ne'
    (ENNReal.coe_ne_zero.2 hα))

end Strzalecki.RationalInattention

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Theorem 6.14: active learning, Obedience and NIAC

Strzalecki, *Stochastic Choice Theory*, Section 6.5 (pp. 93-95). The analyst knows the utility `v`
and the prior `p`, which has full support, and observes the state-dependent stochastic choice
function `ρ` on a collection `D` of menus.

* `revealedLaw` is the revealed distribution over posteriors, and `NIAC` is Condition 6.13.
* `IsActiveRep` is Definition 6.4: one normalized, Blackwell-monotone cost function for all menus.
* `theorem_6_14`: Obedience and NIAC hold iff there is an active learning representation.
  `theorem_6_14_convex`: the cost can be chosen to be convex and lower semicontinuous for every
  prior. `D` is arbitrary: finite, as in Caplin and Dean, or the set of all menus.
* `claim_6_5_prior_independent`: NIAC across priors gives a prior-independent cost.
* `theorem_6_14_printed_false_ties`, `theorem_6_14_printed_false_support` and
  `theorem_6_14_convex_printed_false`: what the printed statement needs.

The cost function is made from a potential (`exists_potential`), as in Rockafellar's theorem on
cyclic monotonicity: the potential of a menu is the supremum of the sums over paths.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory ProbabilityTheory BayesianChoice RandomUtility
open scoped ENNReal

universe u

/-! ### Potentials -/

/-- **A potential from cyclic monotonicity**. If the sum of `w` over every cycle is at most zero and
`a i ≤ w i j + b j`, then there is a function `M` between `a` and `b` such that
`w i j + M j ≤ M i`. -/
theorem exists_potential {I : Type*} (w : I → I → ℝ) (a b : I → ℝ)
    (h : ∀ i j, a i ≤ w i j + b j)
    (hc : ∀ (n : ℕ) (f : ℕ → I), f n = f 0 → ∑ i ∈ Finset.range n, w (f i) (f (i + 1)) ≤ 0) :
    ∃ M : I → ℝ, (∀ i j, w i j + M j ≤ M i) ∧ ∀ i, a i ≤ M i ∧ M i ≤ b i := by
  classical
  let T : I → Set ℝ := fun i => {t | ∃ (n : ℕ) (f : ℕ → I), f 0 = i ∧
    t = ∑ k ∈ Finset.range n, w (f k) (f (k + 1)) + a (f n)}
  have hT : ∀ i, a i ∈ T i := fun i => ⟨0, fun _ => i, rfl, by simp⟩
  have hb : ∀ i, ∀ t ∈ T i, t ≤ b i := by
    rintro i t ⟨n, f, hf, rfl⟩
    let g : ℕ → I := fun k => if k ≤ n then f k else i
    have hg0 : g 0 = i := (ite_eq_left (Nat.zero_le n)).trans hf
    have hg1 : g (n + 1) = i := ite_eq_right (Nat.not_succ_le_self n)
    have hgn : g n = f n := ite_eq_left le_rfl
    have h1 := hc (n + 1) g (hg1.trans hg0.symm)
    rw [Finset.sum_range_succ, hg1, hgn] at h1
    have h2 : ∑ k ∈ Finset.range n, w (g k) (g (k + 1)) =
        ∑ k ∈ Finset.range n, w (f k) (f (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h3 := Finset.mem_range.1 hk
      have h4 : g k = f k := ite_eq_left h3.le
      have h5 : g (k + 1) = f (k + 1) := ite_eq_left h3
      rw [h4, h5]
    rw [h2] at h1
    have h3 := h (f n) i
    linarith
  have hbdd : ∀ i, BddAbove (T i) := fun i => ⟨b i, fun t ht => hb i t ht⟩
  refine ⟨fun i => sSup (T i), fun i j => ?_, fun i =>
    ⟨le_csSup (hbdd i) (hT i), csSup_le ⟨_, hT i⟩ (hb i)⟩⟩
  rw [← le_sub_iff_add_le']
  refine csSup_le ⟨_, hT j⟩ ?_
  rintro t ⟨n, f, hf, rfl⟩
  rw [le_sub_iff_add_le']
  refine le_csSup (hbdd i) ⟨n + 1, fun k => Nat.casesOn k i f, rfl, ?_⟩
  rw [Finset.sum_range_succ']
  change _ = (∑ k ∈ Finset.range n, w (f k) (f (k + 1)) + w i (f 0)) + a (f n)
  rw [hf]
  ring

/-- The converse: a system of inequalities with numbers `k` implies cyclic monotonicity. -/
theorem cyclic_of_potential {I : Type*} {V : I → I → ℝ} {k : I → ℝ}
    (h : ∀ i j, V i j - k j ≤ V i i - k i) (n : ℕ) (f : ℕ → I) (hf : f n = f 0) :
    ∑ i ∈ Finset.range n, V (f i) (f (i + 1)) ≤ ∑ i ∈ Finset.range n, V (f i) (f i) := by
  have h1 := Finset.sum_range_sub (fun i => k (f i)) n
  rw [hf, sub_self] at h1
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    (by linarith [h (f i) (f (i + 1))] :
      V (f i) (f (i + 1)) - V (f i) (f i) ≤ k (f (i + 1)) - k (f i))
  rw [h1, Finset.sum_sub_distrib] at h2
  linarith

/-! ### The revealed distribution over posteriors -/

variable {X : Type u} {S : Type*} [Fintype S]

/-- The nonempty menus. -/
abbrev Menu (X : Type u) := {A : Finset X // A.Nonempty}

omit [Fintype S] in
theorem isExperiment_scf (ρ : S → SCF X) (A : Menu X) :
    IsExperiment (recommendation A.1 fun s x => (ρ s).P A.1 x) := fun s =>
  ⟨fun x => (ρ s).nonneg A.1 x, by
    rw [← (ρ s).sum_eq_one A.1 A.2]
    exact Finset.sum_coe_sort A.1 fun x => (ρ s).P A.1 x⟩

/-- **The revealed distribution over posteriors** `μ̂_A` (Strzalecki, p. 94): the law of the
revealed posterior `q̂(·|x)` for the action `x` chosen from `A`. -/
noncomputable def revealedLaw (p : beliefSet S) (ρ : S → SCF X) (A : Menu X) : Law S :=
  experimentLaw p (recommendation A.1 fun s x => (ρ s).P A.1 x) (isExperiment_scf ρ A)

/-- The revealed distribution satisfies Bayes consistency: its mean is the prior (Strzalecki,
p. 94). -/
theorem barycenter_revealedLaw (p : beliefSet S) (ρ : S → SCF X) (A : Menu X) :
    barycenter (revealedLaw p ρ A) = p := barycenter_experimentLaw p _

open Classical in
/-- **The printed formula for the revealed distribution** (Strzalecki, p. 94): the probability of
the posterior `q` is the sum of `ρ_s(x, A) p(s)` over all states and all `x` with `q̂(·|x) = q`. -/
theorem claim_6_5_revealed_law (p : beliefSet S) (ρ : S → SCF X) (A : Menu X) (q : beliefSet S) :
    ((revealedLaw p ρ A : Measure (beliefSet S))).real {q} =
      ∑ s, ∑ x ∈ A.1 with posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q,
        (ρ s).P A.1 x * (p : S → ℝ) s := by
  have hE := isExperiment_scf ρ A
  have h1 : ((revealedLaw p ρ A : Measure (beliefSet S))) {q} = ∑ x : A.1,
      ENNReal.ofReal (messageProb (p : S → ℝ) (recommendation A.1 fun s x => (ρ s).P A.1 x) x) *
        (Measure.dirac (posteriorPoint p hE x)) {q} := by
    change (∑ x : A.1, ENNReal.ofReal (messageProb (p : S → ℝ) _ x) •
      Measure.dirac (posteriorPoint p hE x)) {q} = _
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [measureReal_def, h1, ENNReal.toReal_sum fun x _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  have h2 : ∀ x : A.1, (ENNReal.ofReal (messageProb (p : S → ℝ)
      (recommendation A.1 fun s x => (ρ s).P A.1 x) x) *
        (Measure.dirac (posteriorPoint p hE x)) {q}).toReal =
      if posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q then
        ∑ s, (ρ s).P A.1 x * (p : S → ℝ) s else 0 := by
    intro x
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((messageProb_mem p hE).1 x),
      Measure.dirac_apply' _ (measurableSet_singleton q)]
    have h3 : posteriorPoint p hE x = q ↔
        posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q := Subtype.ext_iff
    have h4 : messageProb (p : S → ℝ) (recommendation A.1 fun s x => (ρ s).P A.1 x) x =
        ∑ s, (ρ s).P A.1 x * (p : S → ℝ) s := Finset.sum_congr rfl fun s _ => mul_comm _ _
    by_cases h : posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q
    · have h5 : posteriorPoint p hE x ∈ ({q} : Set (beliefSet S)) := h3.2 h
      rw [ite_eq_left h, Set.indicator_of_mem h5, h4]
      simp
    · have h5 : posteriorPoint p hE x ∉ ({q} : Set (beliefSet S)) := fun h5 => h (h3.1 h5)
      rw [ite_eq_right h, Set.indicator_of_notMem h5]
      simp
  simp only [h2]
  rw [Finset.sum_coe_sort A.1 fun x =>
    if posterior (p : S → ℝ) (fun s x => (ρ s).P A.1 x) x = q then
      ∑ s, (ρ s).P A.1 x * (p : S → ℝ) s else 0, ← Finset.sum_filter, Finset.sum_comm]

/-- **Condition 6.13, no improving action cycles** (Strzalecki, p. 94), for menus in the collection
`D`: `∑ V^{A_i}(μ̂_{A_i}) ≥ ∑ V^{A_i}(μ̂_{A_{i+1}})` for every cycle `A_0, …, A_n = A_0` of
menus. -/
def NIAC (p : beliefSet S) (v : X → S → ℝ) (D : Set (Menu X)) (ρ : S → SCF X) : Prop :=
  ∀ (n : ℕ) (A : ℕ → Menu X), (∀ i, A i ∈ D) → A n = A 0 →
    ∑ i ∈ Finset.range n, informedValue v (A i).1 (A i).2 (revealedLaw p ρ (A (i + 1))) ≤
      ∑ i ∈ Finset.range n, informedValue v (A i).1 (A i).2 (revealedLaw p ρ (A i))

/-- NIAC for two menus is the sum of (6.7) and (6.8) (Strzalecki, p. 94). -/
theorem claim_6_5_two_menus {p : beliefSet S} {v : X → S → ℝ} {D : Set (Menu X)} {ρ : S → SCF X}
    (h : NIAC p v D ρ) {A B : Menu X} (hA : A ∈ D) (hB : B ∈ D) :
    informedValue v A.1 A.2 (revealedLaw p ρ B) + informedValue v B.1 B.2 (revealedLaw p ρ A) ≤
      informedValue v A.1 A.2 (revealedLaw p ρ A) +
        informedValue v B.1 B.2 (revealedLaw p ρ B) := by
  have h1 := h 2 (fun i => if i = 1 then B else A) (fun i => by
    split_ifs
    · exact hB
    · exact hA) (by simp)
  simpa [Finset.sum_range_succ] using h1

/-! ### The cost function made from a potential -/

/-- The payoffs `(p s / m s) v x s`: with them the prior `m` gives the same values to experiments as
the prior `p` with the payoffs `v`. -/
noncomputable def scaledPayoff (v : X → S → ℝ) (p m : S → ℝ) (x : X) (s : S) : ℝ :=
  p s / m s * v x s

theorem informedValue_scaledPayoff (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    {p m : beliefSet S} (hm : FullSupport m) {M : Type*} [Fintype M] {β : S → M → ℝ}
    (hβ : IsExperiment β) : informedValue (scaledPayoff v p m) A hA (experimentLaw m β hβ) =
      informedValue v A hA (experimentLaw p β hβ) := by
  rw [claim_6_2_value_forms, claim_6_2_value_forms]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [messageProb_mul_menuValue m.2.1 fun s => (hβ s).1 k,
    messageProb_mul_menuValue p.2.1 fun s => (hβ s).1 k]
  refine Finset.sup'_congr hA rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  have h1 := (hm s).ne'
  rw [scaledPayoff]
  field_simp

theorem scaledPayoff_self (v : X → S → ℝ) {p : beliefSet S} (hp : FullSupport p) :
    scaledPayoff v (p : S → ℝ) p = v :=
  funext fun x => funext fun s => by rw [scaledPayoff, div_self (hp s).ne', one_mul]

theorem menuValue_scaledPayoff (v : X → S → ℝ) (A : Finset X) (hA : A.Nonempty)
    {p m : beliefSet S} (hm : FullSupport m) :
    menuValue (scaledPayoff v p m) A hA (m : S → ℝ) = menuValue v A hA (p : S → ℝ) := by
  refine Finset.sup'_congr hA rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
  have h1 := (hm s).ne'
  rw [scaledPayoff]
  field_simp

/-- A decision problem for the analyst: a prior and a menu. -/
abbrev Problem (S : Type*) [Fintype S] (X : Type u) := beliefSet S × Menu X

open Classical in
/-- The cost function made from the potential `M` on a set of decision problems. If the mean `m` of
`μ` has full support, it is the smallest cost for which no problem `(p, A)` has a net value above
`M (p, A)`. -/
noncomputable def potentialCost (v : X → S → ℝ) (D : Set (Problem S X)) (M : D → ℝ) :
    CostFunction S := fun μ =>
  if ∀ s, 0 < barycenter μ s then
    ⨆ i : D, ENNReal.ofReal
      (informedValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2 μ - M i)
  else 0

/-- A cost function is **convex for every prior**: it is convex on every set of laws with a given
mean. -/
def ConvexOnPriors (c : CostFunction S) : Prop :=
  ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law S), barycenter μ = barycenter ν →
    c (mixLaw a h0 h1 μ ν) ≤ ENNReal.ofReal a * c μ + ENNReal.ofReal (1 - a) * c ν

/-- The properties of `potentialCost`. -/
theorem potentialCost_properties (v : X → S → ℝ) (D : Set (Problem S X)) (M : D → ℝ)
    (hM : ∀ i : D, menuValue v i.1.2.1 i.1.2.2 (i.1.1 : S → ℝ) ≤ M i) :
    Normalized (potentialCost v D M) ∧ BlackwellMonotone (potentialCost v D M) ∧
      ConvexOnPriors (potentialCost v D M) ∧ LscOnPriors (potentialCost v D M) ∧
        PriorIndependent (potentialCost v D M) := by
  classical
  refine ⟨fun p => ?_, fun μ ν h => ?_, fun a h0 h1 μ ν h => ?_, fun p => ?_,
    fun K _ β hβ p p' hp hp' => ?_⟩
  · rw [potentialCost, barycenter_pointLaw]
    split_ifs with h
    · refine le_antisymm (iSup_le fun i => ?_) bot_le
      rw [informedValue_pointLaw, menuValue_scaledPayoff v _ _ h,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (hM i))]
    · rfl
  · have h2 := h.barycenter_eq
    rw [potentialCost, potentialCost, h2]
    split_ifs
    · exact iSup_mono fun i => ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (h.informedValue_le _ _ _) _)
    · exact le_rfl
  · have h2 := barycenter_mixLaw h0 h1 (μ := μ) (ν := ν) rfl h.symm
    rw [potentialCost, potentialCost, potentialCost, h2, ← h]
    split_ifs
    · refine iSup_le fun i => ?_
      rw [informedValue, expect_mixLaw h0 h1 μ ν (continuous_menuValue _ _ _).continuousOn]
      set x := expect μ (menuValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2)
      set y := expect ν (menuValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2)
      have h3 : a * x + (1 - a) * y - M i = a * (x - M i) + (1 - a) * (y - M i) := by ring
      rw [h3]
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
      · rw [ENNReal.ofReal_mul h0]
        exact mul_le_mul' le_rfl (le_iSup (fun i : D => ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2 μ - M i)) i)
      · rw [ENNReal.ofReal_mul (sub_nonneg.2 h1)]
        exact mul_le_mul' le_rfl (le_iSup (fun i : D => ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 (barycenter μ)) i.1.2.1 i.1.2.2 ν - M i)) i)
    · simp
  · by_cases h : FullSupport p
    · have h2 : LowerSemicontinuous fun μ : Law S => ⨆ i : D, ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 p) i.1.2.1 i.1.2.2 μ - M i) :=
        lowerSemicontinuous_iSup fun i => (ENNReal.continuous_ofReal.comp
          ((continuous_informedValue _ _ _).sub continuous_const)).lowerSemicontinuous
      have h3 : ∀ μ : Law S, barycenter μ = p → potentialCost v D M μ = ⨆ i : D, ENNReal.ofReal
          (informedValue (scaledPayoff v i.1.1 p) i.1.2.1 i.1.2.2 μ - M i) := fun μ hμ => by
        rw [potentialCost, hμ]
        exact ite_eq_left h
      intro μ hμ y hy
      rw [h3 μ hμ] at hy
      filter_upwards [h2.lowerSemicontinuousOn {μ | barycenter μ = p} μ hμ y hy,
        self_mem_nhdsWithin] with ν h4 hν
      rw [h3 ν hν]
      exact h4
    · intro μ hμ y hy
      have h3 : potentialCost v D M μ = 0 := by
        rw [potentialCost, (hμ : barycenter μ = p)]
        exact ite_eq_right h
      rw [h3] at hy
      exact absurd hy not_lt_bot
  · have hp1 : ∀ s, 0 < (p : S → ℝ) s := hp
    have hp2 : ∀ s, 0 < (p' : S → ℝ) s := hp'
    rw [potentialCost, potentialCost, barycenter_experimentLaw, barycenter_experimentLaw,
      ite_eq_left hp1, ite_eq_left hp2]
    exact iSup_congr fun i => by
      rw [informedValue_scaledPayoff v _ _ hp hβ, informedValue_scaledPayoff v _ _ hp' hβ]

/-! ### The general theorem, for several priors -/

/-- **NIAC across priors** (Strzalecki, p. 95): the condition NIAC for a set `D` of decision
problems with different priors. `ρ p` is the state-dependent stochastic choice function for the
prior `p`. In the problem `(p, A)` the agent could use the experiment that is revealed in the
problem `(p', B)`, starting from the own prior `p`. -/
def NIACAcross (v : X → S → ℝ) (D : Set (Problem S X)) (ρ : beliefSet S → S → SCF X) : Prop :=
  ∀ (n : ℕ) (i : ℕ → Problem S X), (∀ k, i k ∈ D) → i n = i 0 →
    ∑ k ∈ Finset.range n, informedValue v (i k).2.1 (i k).2.2
        (revealedLaw (i k).1 (ρ (i (k + 1)).1) (i (k + 1)).2) ≤
      ∑ k ∈ Finset.range n, informedValue v (i k).2.1 (i k).2.2
        (revealedLaw (i k).1 (ρ (i k).1) (i k).2)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Sufficiency**, for one or several priors with full support: Obedience and NIAC give one cost
function for all problems, with all the properties at the same time. -/
theorem exists_cost_of_niacAcross {v : X → S → ℝ} {D : Set (Problem S X)}
    {ρ : beliefSet S → S → SCF X} (hD : ∀ i ∈ D, FullSupport i.1)
    (ho : ∀ i ∈ D, Obedience (i.1 : S → ℝ) v i.2.1 fun s x => (ρ i.1 s).P i.2.1 x)
    (hn : NIACAcross v D ρ) : ∃ c : CostFunction S, Normalized c ∧ BlackwellMonotone c ∧
      ConvexOnPriors c ∧ LscOnPriors c ∧ PriorIndependent c ∧
        ∀ i ∈ D, ActiveMenuRep c i.1 v i.2.1 i.2.2 fun s x => (ρ i.1 s).P i.2.1 x := by
  let V : D → D → ℝ := fun i j => informedValue v i.1.2.1 i.1.2.2
    (revealedLaw i.1.1 (ρ j.1.1) j.1.2)
  obtain ⟨M, h1, h2⟩ := exists_potential (fun i j => V i j - V j j)
    (fun i : D => menuValue v i.1.2.1 i.1.2.2 (i.1.1 : S → ℝ)) (fun i => V i i)
    (fun i j => by
      rw [sub_add_cancel]
      have h := claim_6_2_benefit_nonneg v i.1.2.1 i.1.2.2 (revealedLaw i.1.1 (ρ j.1.1) j.1.2)
      rwa [barycenter_revealedLaw] at h)
    (fun n f hf => by
      have h := hn n (fun k => (f k).1) (fun k => (f k).2) (congrArg Subtype.val hf)
      have h3 := Finset.sum_range_succ (fun k => V (f k) (f k)) n
      rw [Finset.sum_range_succ', hf, add_left_inj] at h3
      rw [Finset.sum_sub_distrib, h3]
      exact sub_nonpos.2 h)
  obtain ⟨p1, p2, p3, p4, p5⟩ := potentialCost_properties v D M fun i => (h2 i).1
  refine ⟨potentialCost v D M, p1, p2, p3, p4, p5, fun i hi => ?_⟩
  have hp := hD i hi
  have hval : ∀ (μ : Law S), barycenter μ = i.1 → potentialCost v D M μ =
      ⨆ j : D, ENNReal.ofReal
        (informedValue (scaledPayoff v j.1.1 i.1) j.1.2.1 j.1.2.2 μ - M j) := by
    intro μ hμ
    rw [potentialCost, hμ]
    exact ite_eq_left hp
  -- the cost of the revealed law
  have hrev : potentialCost v D M (revealedLaw i.1 (ρ i.1) i.2) =
      ENNReal.ofReal (V ⟨i, hi⟩ ⟨i, hi⟩ - M ⟨i, hi⟩) := by
    rw [hval _ (barycenter_revealedLaw _ _ _)]
    have h4 : ∀ j : D, informedValue (scaledPayoff v j.1.1 i.1) j.1.2.1 j.1.2.2
        (revealedLaw i.1 (ρ i.1) i.2) = V j ⟨i, hi⟩ := fun j =>
      informedValue_scaledPayoff v _ _ hp _
    simp only [h4]
    refine le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal ?_)
      (le_iSup (fun j : D => ENNReal.ofReal (V j ⟨i, hi⟩ - M j)) ⟨i, hi⟩)
    linarith [h1 j ⟨i, hi⟩]
  refine activeMenuRep_of_recommendation hp (isExperiment_scf (ρ i.1) i.2) (ho i hi)
    ⟨barycenter_experimentLaw _ _, fun ν hν => ?_⟩
  have h5 : netValue (informedValue v i.2.1 i.2.2 (revealedLaw i.1 (ρ i.1) i.2))
      (potentialCost v D M (revealedLaw i.1 (ρ i.1) i.2)) = ((M ⟨i, hi⟩ : ℝ) : EReal) := by
    rw [hrev, netValue_of_ne_top _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 (h2 ⟨i, hi⟩).2)]
    congr 1
    exact sub_sub_cancel _ _
  refine le_trans ?_ h5.ge
  rw [netValue_le_coe_iff, hval ν hν]
  have h6 := le_iSup (fun j : D => ENNReal.ofReal
    (informedValue (scaledPayoff v j.1.1 i.1) j.1.2.1 j.1.2.2 ν - M j)) ⟨i, hi⟩
  dsimp only at h6
  rwa [scaledPayoff_self v hp] at h6

/-! ### Theorem 6.14 -/

/-- **Definition 6.4** (Strzalecki, p. 87) for a given prior and utility: one cost function `c`,
normalized and Blackwell-monotone as assumed on p. 86, represents the choices from all menus in
`D`. -/
def IsActiveRep (c : CostFunction S) (p : beliefSet S) (v : X → S → ℝ) (D : Set (Menu X))
    (ρ : S → SCF X) : Prop :=
  Normalized c ∧ BlackwellMonotone c ∧
    ∀ A ∈ D, ActiveMenuRep c p v A.1 A.2 fun s x => (ρ s).P A.1 x

/-- **Necessity in Theorem 6.14** (Strzalecki, p. 94). The cost function need not be normalized or
Blackwell-monotone; it is enough that some information is affordable. -/
theorem theorem_6_14_necessity {c : CostFunction S} {p : beliefSet S} {v : X → S → ℝ}
    {D : Set (Menu X)} {ρ : S → SCF X} (hc : ∃ ν, barycenter ν = p ∧ c ν ≠ ⊤)
    (h : ∀ A ∈ D, ActiveMenuRep c p v A.1 A.2 fun s x => (ρ s).P A.1 x) :
    (∀ A ∈ D, Obedience (p : S → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧ NIAC p v D ρ := by
  have key : ∀ A ∈ D, ∃ μ : Law S, barycenter μ = p ∧ c μ ≠ ⊤ ∧
      MoreInformative μ (revealedLaw p ρ A) ∧
        informedValue v A.1 A.2 (revealedLaw p ρ A) = informedValue v A.1 A.2 μ ∧
          ∀ ν, barycenter ν = p → c ν ≠ ⊤ → informedValue v A.1 A.2 ν - (c ν).toReal ≤
            informedValue v A.1 A.2 μ - (c μ).toReal := by
    intro A hA
    obtain ⟨M, _, β, q, _, _, σ, h1, h2, h3⟩ := h A hA
    obtain ⟨ν₀, h4, h5⟩ := hc
    have h6 : c (messageLaw p β q) ≠ ⊤ := by
      intro h7
      have h8 := h3 ν₀ h4
      rw [h7, netValue_top, le_bot_iff, netValue_eq_bot_iff] at h8
      exact h5 h8
    refine ⟨_, h2, h6, claim_6_2_glued_less_informative h1, claim_6_2_glued_value h1 A.2,
      fun ν hν hν' => ?_⟩
    have h7 := h3 ν hν
    rwa [netValue_of_ne_top _ hν', netValue_of_ne_top _ h6, EReal.coe_le_coe_iff] at h7
  refine ⟨fun A hA => ?_, fun n A hA hn => ?_⟩
  · obtain ⟨M, _, β, q, _, _, σ, h1, -⟩ := h A hA
    exact h1.obedience p.2
  · choose μ k1 k2 k3 k4 k5 using key
    let f : ℕ → D := fun i => ⟨A i, hA i⟩
    exact cyclic_of_potential
      (V := fun i j : D => informedValue v i.1.1 i.1.2 (revealedLaw p ρ j.1))
      (k := fun i => (c (μ i.1 i.2)).toReal) (fun i j => by
        have h1 := k5 i.1 i.2 _ (k1 j.1 j.2) (k2 j.1 j.2)
        have h2 := (k3 j.1 j.2).informedValue_le v i.1.1 i.1.2
        rw [k4 i.1 i.2]
        linarith) n f (Subtype.ext hn)

/-- **Inequality (6.7)** (Strzalecki, p. 94), and (6.8) with `A` and `B` exchanged: the information
revealed on `B` is not worth its cost on `A`. -/
theorem equation_6_7 {c : CostFunction S} {p : beliefSet S} {v : X → S → ℝ} {D : Set (Menu X)}
    {ρ : S → SCF X} (h : IsActiveRep c p v D ρ) {A B : Menu X} (hA : A ∈ D) (hB : B ∈ D) :
    c (revealedLaw p ρ A) ≠ ⊤ ∧ c (revealedLaw p ρ B) ≠ ⊤ ∧
      informedValue v A.1 A.2 (revealedLaw p ρ B) - (c (revealedLaw p ρ B)).toReal ≤
        informedValue v A.1 A.2 (revealedLaw p ρ A) - (c (revealedLaw p ρ A)).toReal := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨_, _, h4⟩ := claim_6_2_optimal_experiment_is_choice h2 (h3 A hA)
  obtain ⟨_, _, h5⟩ := claim_6_2_optimal_experiment_is_choice h2 (h3 B hB)
  have h6 : c (revealedLaw p ρ A) ≠ ⊤ := h4.cost_ne_top h1
  have h7 : c (revealedLaw p ρ B) ≠ ⊤ := h5.cost_ne_top h1
  refine ⟨h6, h7, ?_⟩
  have h8 := h4.2 (revealedLaw p ρ B) (barycenter_revealedLaw p ρ B)
  rw [netValue_of_ne_top _ h7] at h8
  change _ ≤ netValue _ (c (revealedLaw p ρ A)) at h8
  rwa [netValue_of_ne_top _ h6, EReal.coe_le_coe_iff] at h8

/-- **The cost in Theorem 6.14 can be chosen to be convex** (Strzalecki, p. 94), on the laws with a
given mean, and also lower semicontinuous there. -/
theorem theorem_6_14_convex {p : beliefSet S} (hp : FullSupport p) {v : X → S → ℝ}
    {D : Set (Menu X)} {ρ : S → SCF X}
    (ho : ∀ A ∈ D, Obedience (p : S → ℝ) v A.1 fun s x => (ρ s).P A.1 x) (hn : NIAC p v D ρ) :
    ∃ c, IsActiveRep c p v D ρ ∧ ConvexOnPriors c ∧ LscOnPriors c := by
  obtain ⟨c, h1, h2, h3, h4, -, h5⟩ := exists_cost_of_niacAcross (v := v)
    (D := {i : Problem S X | i.1 = p ∧ i.2 ∈ D}) (ρ := fun _ => ρ)
    (fun i hi => hi.1 ▸ hp) (fun i hi => hi.1 ▸ ho i.2 hi.2) (fun n i hi hin => by
      have h := hn n (fun k => (i k).2) (fun k => (hi k).2) (congrArg Prod.snd hin)
      simpa only [(hi _).1] using h)
  exact ⟨c, ⟨h1, h2, fun A hA => h5 (p, A) ⟨rfl, hA⟩⟩, h3, h4⟩

/-- **Theorem 6.14 (Caplin and Dean)** (Strzalecki, p. 94): suppose that `S` is finite and that the
prior `p`, with full support, and the utility `v` are given. The state-dependent stochastic choice
function `ρ`, observed on a collection `D` of menus, satisfies Obedience and NIAC iff it has an
active learning representation. -/
theorem theorem_6_14 {p : beliefSet S} (hp : FullSupport p) (v : X → S → ℝ) (D : Set (Menu X))
    (ρ : S → SCF X) :
    ((∀ A ∈ D, Obedience (p : S → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧ NIAC p v D ρ) ↔
      ∃ c, IsActiveRep c p v D ρ := by
  constructor
  · rintro ⟨ho, hn⟩
    obtain ⟨c, h, -⟩ := theorem_6_14_convex hp ho hn
    exact ⟨c, h⟩
  · rintro ⟨c, h1, -, h3⟩
    exact theorem_6_14_necessity
      ⟨pointLaw p, barycenter_pointLaw p, by rw [h1 p]; exact ENNReal.zero_ne_top⟩ h3

/-- **NIAC across priors characterizes prior-independent costs** (Strzalecki, p. 95): the choices in
the decision problems `(p, A) ∈ D`, whose priors have full support, satisfy Obedience and NIAC
across priors iff one normalized, Blackwell-monotone and prior-independent cost function represents
all of them. -/
theorem claim_6_5_prior_independent {v : X → S → ℝ} {D : Set (Problem S X)}
    {ρ : beliefSet S → S → SCF X} (hD : ∀ i ∈ D, FullSupport i.1) :
    ((∀ i ∈ D, Obedience (i.1 : S → ℝ) v i.2.1 fun s x => (ρ i.1 s).P i.2.1 x) ∧
      NIACAcross v D ρ) ↔ ∃ c : CostFunction S, Normalized c ∧ BlackwellMonotone c ∧
        PriorIndependent c ∧
          ∀ i ∈ D, ActiveMenuRep c i.1 v i.2.1 i.2.2 fun s x => (ρ i.1 s).P i.2.1 x := by
  constructor
  · rintro ⟨ho, hn⟩
    obtain ⟨c, h1, h2, -, -, h3, h4⟩ := exists_cost_of_niacAcross hD ho hn
    exact ⟨c, h1, h2, h3, h4⟩
  · rintro ⟨c, h1, h2, h3, h4⟩
    have key : ∀ i ∈ D, Obedience (i.1 : S → ℝ) v i.2.1 (fun s x => (ρ i.1 s).P i.2.1 x) ∧
        IsOptimalLaw c v i.2.1 i.2.2 i.1 (revealedLaw i.1 (ρ i.1) i.2) := fun i hi => by
      obtain ⟨_, h5, h6⟩ := claim_6_2_optimal_experiment_is_choice h2 (h4 i hi)
      exact ⟨h5, h6⟩
    refine ⟨fun i hi => (key i hi).1, fun n i hi hin => ?_⟩
    -- the cost of an experiment does not depend on the prior
    have hpi : ∀ p p' : beliefSet S, FullSupport p → FullSupport p' → ∀ (τ : S → SCF X)
        (B : Menu X), c (revealedLaw p τ B) = c (revealedLaw p' τ B) := by
      intro p p' hp hp' τ B
      have h5 := isExperiment_scf τ B
      have h6 := isExperiment_relabel (Fintype.equivFin B.1) h5
      have h7 := h3 _ inferInstance _ h6 p p' hp hp'
      rwa [experimentLaw_relabel (Fintype.equivFin B.1) p h5 h6,
        experimentLaw_relabel (Fintype.equivFin B.1) p' h5 h6] at h7
    let f : ℕ → D := fun k => ⟨i k, hi k⟩
    refine cyclic_of_potential (V := fun i j : D => informedValue v i.1.2.1 i.1.2.2
      (revealedLaw i.1.1 (ρ j.1.1) j.1.2))
      (k := fun i => (c (revealedLaw i.1.1 (ρ i.1.1) i.1.2)).toReal) (fun i j => ?_) n f
      (Subtype.ext hin)
    have h5 := (key i.1 i.2).2.2 (revealedLaw i.1.1 (ρ j.1.1) j.1.2)
      (barycenter_revealedLaw _ _ _)
    have h6 := (key i.1 i.2).2.cost_ne_top h1
    have h7 := (key j.1 j.2).2.cost_ne_top h1
    rw [hpi i.1.1 j.1.1 (hD i.1 i.2) (hD j.1 j.2), netValue_of_ne_top _ h7,
      netValue_of_ne_top _ h6, EReal.coe_le_coe_iff] at h5
    exact h5

/-! ### What Theorem 6.14 needs -/

open Classical in
/-- A stochastic choice function that is `r` on the set of all alternatives and uniform on the other
menus. -/
noncomputable def scfOfFull [Fintype X] (r : X → ℝ) (h0 : ∀ x, 0 ≤ r x) (h1 : ∑ x, r x = 1) :
    SCF X :=
  SCF.mk' (fun A x => if A = Finset.univ then r x else (A.card : ℝ)⁻¹)
    (fun A x _ => by
      split_ifs
      · exact h0 x
      · exact inv_nonneg.2 (Nat.cast_nonneg _))
    fun A hA => by
      split_ifs with h
      · rw [h, h1]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
        exact Nat.cast_ne_zero.2 hA.card_ne_zero

theorem scfOfFull_univ [Fintype X] (r : X → ℝ) (h0 : ∀ x, 0 ≤ r x) (h1 : ∑ x, r x = 1) (x : X) :
    (scfOfFull r h0 h1).P Finset.univ x = r x := by
  classical
  simp [scfOfFull, SCF.mk']

/-- The menu of all alternatives. -/
def fullMenu (X : Type u) [Fintype X] [Nonempty X] : Menu X := ⟨Finset.univ, Finset.univ_nonempty⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- NIAC is empty for one menu. -/
theorem niac_singleton (p : beliefSet S) (v : X → S → ℝ) (A : Menu X) (ρ : S → SCF X) :
    NIAC p v {A} ρ := by
  intro n B hB _
  have h : ∀ i, B i = A := fun i => hB i
  simp only [h]
  exact le_rfl

/-- **The formula in Definition 6.4 needs tie-breaking** (Strzalecki, pp. 87, 94): two alternatives
always have the same payoff and each is chosen with probability one half. Obedience and NIAC hold,
and there is a representation with tie-breaking, but there is no experiment for which the
probability of `x` is the probability of the messages after which `x` is optimal: both alternatives
are always optimal, so these probabilities are one. -/
theorem theorem_6_14_printed_false_ties : ∃ (v : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → SCF (Fin 2)),
    (∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (halfBelief : Fin 2 → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧
    NIAC halfBelief v {fullMenu (Fin 2)} ρ ∧
    (∃ c, IsActiveRep c halfBelief v {fullMenu (Fin 2)} ρ) ∧
    ∀ (M : Type) (_ : MeasurableSpace M) (β : Kernel (Fin 2) M) (q : Kernel M (Fin 2)),
      IsMarkovKernel β → ¬ ∀ s x, (ρ s).P Finset.univ x =
        (β s).real {m | ∀ y ∈ (Finset.univ : Finset (Fin 2)), ∫ s', v y s' ∂q m ≤
          ∫ s', v x s' ∂q m} := by
  let ρ : Fin 2 → SCF (Fin 2) := fun _ =>
    scfOfFull (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)
  have ho : ∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (halfBelief : Fin 2 → ℝ) (fun _ _ => 0) A.1 fun s x => (ρ s).P A.1 x := by
    intro A _
    refine (obedience_iff_joint halfBelief.2.1 _ fun s x _ => (ρ s).nonneg _ _).2 ?_
    intro x _ y _
    simp
  have hn := niac_singleton halfBelief (fun _ _ => 0) (fullMenu (Fin 2)) ρ
  refine ⟨fun _ _ => 0, ρ, ho, hn, (theorem_6_14 fullSupport_halfBelief _ _ _).1 ⟨ho, hn⟩,
    fun M _ β q _ h => ?_⟩
  have h1 := h 0 0
  rw [scfOfFull_univ] at h1
  simp at h1

/-- **Theorem 6.14 needs a prior with full support** (Strzalecki, p. 94), as Proposition 5.6 does:
in a state of prior probability zero, Obedience and NIAC do not restrict the choices, but the agent
never takes a strictly dominated action. -/
theorem theorem_6_14_printed_false_support : ∃ (p : beliefSet (Fin 2)) (v : Fin 2 → Fin 2 → ℝ)
    (ρ : Fin 2 → SCF (Fin 2)),
    (∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (p : Fin 2 → ℝ) v A.1 fun s x => (ρ s).P A.1 x) ∧
    NIAC p v {fullMenu (Fin 2)} ρ ∧ ¬ ∃ c, IsActiveRep c p v {fullMenu (Fin 2)} ρ := by
  obtain ⟨p, v, r, hp, hr, ho, hn⟩ := proposition_5_6_printed_false
  let ρ : Fin 2 → SCF (Fin 2) := fun s => scfOfFull (r s) (hr s).1 (hr s).2
  have h1 : (fun s x => (ρ s).P (fullMenu (Fin 2)).1 x) = r :=
    funext fun s => funext fun x => scfOfFull_univ (r s) (hr s).1 (hr s).2 x
  refine ⟨⟨p, hp⟩, v, ρ, fun A hA => ?_, niac_singleton _ _ _ _, ?_⟩
  · rw [Set.mem_singleton_iff.1 hA, h1]
    exact ho
  · rintro ⟨c, -, -, h⟩
    obtain ⟨M, _, β, q, _, _, σ, h2, -⟩ := h _ rfl
    rw [h1] at h2
    exact hn ⟨M, _, β, q, σ, h2⟩

/-- **The cost in Theorem 6.14 cannot be chosen to be convex across different means** (Strzalecki,
p. 94, "convex in `μ`"), if no information is free for all beliefs, as assumed on p. 86. Full
information is a mixture of the certainties of the states, so it would be free; but there are
choices with a representation for which the agent does not learn although it would be useful. -/
theorem theorem_6_14_convex_printed_false : ∃ (v : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → SCF (Fin 2)),
    (∃ c, IsActiveRep c halfBelief v {fullMenu (Fin 2)} ρ) ∧
    ¬ ∃ c, IsActiveRep c halfBelief v {fullMenu (Fin 2)} ρ ∧
      ∀ (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (μ ν : Law (Fin 2)),
        c (mixLaw a h0 h1 μ ν) ≤ ENNReal.ofReal a * c μ + ENNReal.ofReal (1 - a) * c ν := by
  let r : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    simp only [r]
    split_ifs <;> norm_num
  let ρ : Fin 2 → SCF (Fin 2) := fun _ => scfOfFull r hr0 (by simp [r])
  have h1 : (fun (s : Fin 2) x => (ρ s).P (fullMenu (Fin 2)).1 x) = fun _ => r :=
    funext fun s => funext fun x => scfOfFull_univ r hr0 (by simp [r]) x
  have hhalf : ∀ s, (halfBelief : Fin 2 → ℝ) s = 1 / 2 := fun _ => rfl
  have ho : ∀ A ∈ ({fullMenu (Fin 2)} : Set (Menu (Fin 2))),
      Obedience (halfBelief : Fin 2 → ℝ) match2 A.1 fun s x => (ρ s).P A.1 x := by
    intro A hA
    rw [Set.mem_singleton_iff.1 hA, h1]
    refine (obedience_iff_joint halfBelief.2.1 _ fun s x _ => hr0 x).2 fun x _ y _ => ?_
    simp [match2, hhalf]
  refine ⟨match2, ρ, (theorem_6_14 fullSupport_halfBelief _ _ _).1
    ⟨ho, niac_singleton _ _ _ _⟩, ?_⟩
  rintro ⟨c, ⟨h2, h3, h4⟩, h5⟩
  obtain ⟨he, hob, hopt⟩ := claim_6_2_optimal_experiment_is_choice h3 (h4 _ rfl)
  -- full information is a mixture of certainties
  let μ : Law (Fin 2) := mixLaw (1 / 2) (by norm_num) (by norm_num)
    (pointLaw ⟨certainty 0, certainty_mem 0⟩) (pointLaw ⟨certainty 1, certainty_mem 1⟩)
  have hμ : ∀ φ : (Fin 2 → ℝ) → ℝ, ContinuousOn φ (beliefSet (Fin 2)) →
      expect μ φ = 1 / 2 * φ (certainty 0) + (1 - 1 / 2) * φ (certainty 1) := fun φ hφ => by
    rw [expect_mixLaw _ _ _ _ hφ, expect_pointLaw _ hφ, expect_pointLaw _ hφ]
  have hb : barycenter μ = halfBelief := by
    funext s
    rw [barycenter, hμ _ (continuousOn_coord s), hhalf]
    fin_cases s <;> simp [certainty]
    norm_num
  have hc : c μ = 0 := by
    refine le_antisymm ((h5 _ _ _ _ _).trans ?_) bot_le
    rw [h2, h2, mul_zero, mul_zero, add_zero]
  have h6 := hopt.2 μ hb
  rw [hc, netValue_zero] at h6
  have h7 := h6.trans (netValue_anti bot_le)
  change _ ≤ netValue _ 0 at h7
  rw [netValue_zero, EReal.coe_le_coe_iff,
    ← (recommendedValue_eq_iff match2 (fullMenu (Fin 2)).2 he).2 hob, recommendedValue_eq,
    informedValue, hμ _ (continuous_menuValue _ _ _).continuousOn] at h7
  have h8 : ∀ s x, (ρ s).P (fullMenu (Fin 2)).1 x = r x := fun s x =>
    congrFun (congrFun h1 s) x
  have h9 : ∑ x : (fullMenu (Fin 2)).1, ∑ s, (halfBelief : Fin 2 → ℝ) s *
      (ρ s).P (fullMenu (Fin 2)).1 x * match2 x s = 1 / 2 := by
    simp only [h8]
    refine (Finset.sum_coe_sort Finset.univ fun x : Fin 2 =>
      ∑ s, (halfBelief : Fin 2 → ℝ) s * r x * match2 x s).trans ?_
    simp [hhalf, r, match2]
  have h10 : ∀ s : Fin 2, menuValue match2 (fullMenu (Fin 2)).1 (fullMenu (Fin 2)).2
      (certainty s) = 1 := fun s => by
    refine (example_6_2_interim_utility (certainty_mem s)).trans ?_
    fin_cases s <;> simp [certainty]
  rw [h9, h10, h10] at h7
  norm_num at h7

end Strzalecki.RationalInattention

set_option linter.style.longLine false
#print axioms Strzalecki.RationalInattention.isCompact_beliefSet
#print axioms Strzalecki.RationalInattention.compactSpace_beliefSet
#print axioms Strzalecki.RationalInattention.Law
#print axioms Strzalecki.RationalInattention.compactSpace_law
#print axioms Strzalecki.RationalInattention.expect
#print axioms Strzalecki.RationalInattention.barycenter
#print axioms Strzalecki.RationalInattention.continuous_restrict
#print axioms Strzalecki.RationalInattention.integrable_law
#print axioms Strzalecki.RationalInattention.continuousOn_coord
#print axioms Strzalecki.RationalInattention.expect_congr
#print axioms Strzalecki.RationalInattention.expect_const
#print axioms Strzalecki.RationalInattention.expect_add
#print axioms Strzalecki.RationalInattention.expect_sub
#print axioms Strzalecki.RationalInattention.expect_const_mul
#print axioms Strzalecki.RationalInattention.expect_neg
#print axioms Strzalecki.RationalInattention.expect_sum
#print axioms Strzalecki.RationalInattention.expect_mono
#print axioms Strzalecki.RationalInattention.expect_linear
#print axioms Strzalecki.RationalInattention.barycenter_mem
#print axioms Strzalecki.RationalInattention.map_barycenter_le
#print axioms Strzalecki.RationalInattention.exists_extension
#print axioms Strzalecki.RationalInattention.law_ext
#print axioms Strzalecki.RationalInattention.tendsto_law_iff
#print axioms Strzalecki.RationalInattention.continuous_expect
#print axioms Strzalecki.RationalInattention.continuous_barycenter
#print axioms Strzalecki.RationalInattention.pointLaw
#print axioms Strzalecki.RationalInattention.finMix
#print axioms Strzalecki.RationalInattention.expect_pointLaw
#print axioms Strzalecki.RationalInattention.expect_finMix
#print axioms Strzalecki.RationalInattention.barycenter_pointLaw
#print axioms Strzalecki.RationalInattention.barycenter_finMix
#print axioms Strzalecki.RationalInattention.finiteBeliefLaw
#print axioms Strzalecki.RationalInattention.expect_finiteBeliefLaw
#print axioms Strzalecki.RationalInattention.messageProb_eq
#print axioms Strzalecki.RationalInattention.posterior_eq_div
#print axioms Strzalecki.RationalInattention.messageProb_mem
#print axioms Strzalecki.RationalInattention.posteriorPoint
#print axioms Strzalecki.RationalInattention.experimentLaw
#print axioms Strzalecki.RationalInattention.expect_experimentLaw
#print axioms Strzalecki.RationalInattention.expect_experimentLaw_eq
#print axioms Strzalecki.RationalInattention.barycenter_experimentLaw
#print axioms Strzalecki.RationalInattention.tendsto_finiteBeliefLaw
#print axioms Strzalecki.RationalInattention.binaryBelief
#print axioms Strzalecki.RationalInattention.MoreInformative
#print axioms Strzalecki.RationalInattention.MoreInformative.refl
#print axioms Strzalecki.RationalInattention.MoreInformative.trans
#print axioms Strzalecki.RationalInattention.convexOn_coord
#print axioms Strzalecki.RationalInattention.convexOn_neg_coord
#print axioms Strzalecki.RationalInattention.MoreInformative.barycenter_eq
#print axioms Strzalecki.RationalInattention.moreInformative_pointLaw
#print axioms Strzalecki.RationalInattention.moreInformative_iff_isDilation
#print axioms Strzalecki.RationalInattention.moreInformative_of_isGarbling
#print axioms Strzalecki.RationalInattention.fullLaw
#print axioms Strzalecki.RationalInattention.expect_fullLaw
#print axioms Strzalecki.RationalInattention.sum_smul_certainty
#print axioms Strzalecki.RationalInattention.barycenter_fullLaw
#print axioms Strzalecki.RationalInattention.convexOn_le_vertices
#print axioms Strzalecki.RationalInattention.moreInformative_fullLaw
#print axioms Strzalecki.RationalInattention.continuous_fullLaw
#print axioms Strzalecki.RationalInattention.exists_discretization
#print axioms Strzalecki.RationalInattention.exists_finite_approximation
#print axioms Strzalecki.RationalInattention.netValue
#print axioms Strzalecki.RationalInattention.netValue_top
#print axioms Strzalecki.RationalInattention.netValue_of_ne_top
#print axioms Strzalecki.RationalInattention.netValue_zero
#print axioms Strzalecki.RationalInattention.netValue_eq_bot_iff
#print axioms Strzalecki.RationalInattention.netValue_le_coe_iff
#print axioms Strzalecki.RationalInattention.netValue_anti
#print axioms Strzalecki.RationalInattention.netValue_mono
#print axioms Strzalecki.RationalInattention.netValue_le_netValue_iff
#print axioms Strzalecki.RationalInattention.constraintCost
#print axioms Strzalecki.RationalInattention.claim_6_1_constraint_form
#print axioms Strzalecki.RationalInattention.claim_6_1_cost_as_constraint
#print axioms Strzalecki.RationalInattention.claim_6_1_scale_invariance
#print axioms Strzalecki.RationalInattention.claim_6_1_payoff_monotone
#print axioms Strzalecki.RationalInattention.claim_6_1_scale_matters
#print axioms Strzalecki.RationalInattention.informedValue
#print axioms Strzalecki.RationalInattention.claim_6_2_value_forms
#print axioms Strzalecki.RationalInattention.equation_6_1
#print axioms Strzalecki.RationalInattention.claim_6_2_interim_utility
#print axioms Strzalecki.RationalInattention.claim_6_2_benefit_nonneg
#print axioms Strzalecki.RationalInattention.MoreInformative.informedValue_le
#print axioms Strzalecki.RationalInattention.informedValue_pointLaw
#print axioms Strzalecki.RationalInattention.continuous_informedValue
#print axioms Strzalecki.RationalInattention.CostFunction
#print axioms Strzalecki.RationalInattention.BlackwellMonotone
#print axioms Strzalecki.RationalInattention.Normalized
#print axioms Strzalecki.RationalInattention.FullSupport
#print axioms Strzalecki.RationalInattention.PriorIndependent
#print axioms Strzalecki.RationalInattention.IsOptimalLaw
#print axioms Strzalecki.RationalInattention.IsOptimalLaw.cost_ne_top
#print axioms Strzalecki.RationalInattention.claim_6_2_maximum_exists
#print axioms Strzalecki.RationalInattention.monotoneHull
#print axioms Strzalecki.RationalInattention.blackwellMonotone_monotoneHull
#print axioms Strzalecki.RationalInattention.monotoneHull_le
#print axioms Strzalecki.RationalInattention.claim_6_2_monotone_wlog
#print axioms Strzalecki.RationalInattention.isClosed_moreInformative
#print axioms Strzalecki.RationalInattention.claim_6_2_monotone_wlog_converse
#print axioms Strzalecki.RationalInattention.meanBelief
#print axioms Strzalecki.RationalInattention.meanBelief_eq
#print axioms Strzalecki.RationalInattention.claim_6_2_normalized_wlog
#print axioms Strzalecki.RationalInattention.passiveCost
#print axioms Strzalecki.RationalInattention.claim_6_2_passive
#print axioms Strzalecki.RationalInattention.IsUPS
#print axioms Strzalecki.RationalInattention.IsPS
#print axioms Strzalecki.RationalInattention.expect_sub_const
#print axioms Strzalecki.RationalInattention.IsUPS.isPS
#print axioms Strzalecki.RationalInattention.definition_6_8_printed_false
#print axioms Strzalecki.RationalInattention.definition_6_9_printed_false
#print axioms Strzalecki.RationalInattention.upsCost
#print axioms Strzalecki.RationalInattention.isUPS_upsCost
#print axioms Strzalecki.RationalInattention.FiniteCost
#print axioms Strzalecki.RationalInattention.LscOnPriors
#print axioms Strzalecki.RationalInattention.lscOnPriors_of_lsc
#print axioms Strzalecki.RationalInattention.IsPS.properties
#print axioms Strzalecki.RationalInattention.coinWeight
#print axioms Strzalecki.RationalInattention.coinWeight_mem
#print axioms Strzalecki.RationalInattention.mixLaw
#print axioms Strzalecki.RationalInattention.expect_mixLaw
#print axioms Strzalecki.RationalInattention.barycenter_mixLaw
#print axioms Strzalecki.RationalInattention.IndifferentToRandomization
#print axioms Strzalecki.RationalInattention.IndifferentToSequentialLearning
#print axioms Strzalecki.RationalInattention.randomizedExperiment
#print axioms Strzalecki.RationalInattention.isExperiment_randomized
#print axioms Strzalecki.RationalInattention.messageProb_smul_posterior
#print axioms Strzalecki.RationalInattention.claim_6_4_randomized_law
#print axioms Strzalecki.RationalInattention.sequentialExperiment
#print axioms Strzalecki.RationalInattention.isExperiment_sequential
#print axioms Strzalecki.RationalInattention.claim_6_4_sequential_law
#print axioms Strzalecki.RationalInattention.IsPS.indifferentToRandomization
#print axioms Strzalecki.RationalInattention.toReal_sum_mul
#print axioms Strzalecki.RationalInattention.IsUPS.indifferentToSequentialLearning
#print axioms Strzalecki.RationalInattention.continuousOn_of_convexOn_lsc
#print axioms Strzalecki.RationalInattention.cost_eq_of_finite
#print axioms Strzalecki.RationalInattention.faceProj
#print axioms Strzalecki.RationalInattention.faceProj_mem
#print axioms Strzalecki.RationalInattention.faceProj_eq_zero
#print axioms Strzalecki.RationalInattention.faceProj_eq_self
#print axioms Strzalecki.RationalInattention.faceProj_combination
#print axioms Strzalecki.RationalInattention.continuous_faceProj
#print axioms Strzalecki.RationalInattention.exists_probe_size
#print axioms Strzalecki.RationalInattention.probeWeight
#print axioms Strzalecki.RationalInattention.probeWeight_mem
#print axioms Strzalecki.RationalInattention.probeLaw
#print axioms Strzalecki.RationalInattention.expect_probeLaw
#print axioms Strzalecki.RationalInattention.barycenter_probeLaw
#print axioms Strzalecki.RationalInattention.continuous_probeLaw
#print axioms Strzalecki.RationalInattention.lsc_of_probe
#print axioms Strzalecki.RationalInattention.exists_fin_index
#print axioms Strzalecki.RationalInattention.finMix_fullLaw
#print axioms Strzalecki.RationalInattention.IndifferentToSequentialLearning.normalized
#print axioms Strzalecki.RationalInattention.fullCostPotential
#print axioms Strzalecki.RationalInattention.fullCostPotential_eq
#print axioms Strzalecki.RationalInattention.IndifferentToSequentialLearning.toReal_finite
#print axioms Strzalecki.RationalInattention.isUPS_of_indifferentToSequentialLearning
#print axioms Strzalecki.RationalInattention.proposition_6_10
#print axioms Strzalecki.RationalInattention.proposition_6_10_characterization
#print axioms Strzalecki.RationalInattention.IndifferentToRandomization.toReal_mixLaw
#print axioms Strzalecki.RationalInattention.IndifferentToRandomization.toReal_finMix
#print axioms Strzalecki.RationalInattention.exists_potential_of_randomization
#print axioms Strzalecki.RationalInattention.proposition_6_12
#print axioms Strzalecki.RationalInattention.proposition_6_12_characterization
#print axioms Strzalecki.RationalInattention.fullExperiment
#print axioms Strzalecki.RationalInattention.isExperiment_full
#print axioms Strzalecki.RationalInattention.experimentLaw_full
#print axioms Strzalecki.RationalInattention.towardsUniform
#print axioms Strzalecki.RationalInattention.towardsUniform_mem
#print axioms Strzalecki.RationalInattention.towardsUniform_pos
#print axioms Strzalecki.RationalInattention.eq_of_fullSupport
#print axioms Strzalecki.RationalInattention.IsUPS.bounded
#print axioms Strzalecki.RationalInattention.claim_A_6_cost_vanishes
#print axioms Strzalecki.RationalInattention.IsUPS.eq_zero_of_priorIndependent
#print axioms Strzalecki.RationalInattention.proposition_6_11
#print axioms Strzalecki.RationalInattention.squareSum
#print axioms Strzalecki.RationalInattention.continuous_squareSum
#print axioms Strzalecki.RationalInattention.convexOn_squareSum
#print axioms Strzalecki.RationalInattention.expect_sq_dist
#print axioms Strzalecki.RationalInattention.eq_pointLaw_of_upsCost
#print axioms Strzalecki.RationalInattention.forbiddenCost
#print axioms Strzalecki.RationalInattention.forbiddenCost_top
#print axioms Strzalecki.RationalInattention.continuous_upsCost
#print axioms Strzalecki.RationalInattention.eq_pointLaw_of_certainty
#print axioms Strzalecki.RationalInattention.claim_A_6_laws_converge
#print axioms Strzalecki.RationalInattention.halfBelief
#print axioms Strzalecki.RationalInattention.proposition_6_12_printed_false
#print axioms Strzalecki.RationalInattention.gapPower
#print axioms Strzalecki.RationalInattention.continuous_gapPower
#print axioms Strzalecki.RationalInattention.convexOn_gapPower
#print axioms Strzalecki.RationalInattention.vertexIndicator
#print axioms Strzalecki.RationalInattention.gap_le_one
#print axioms Strzalecki.RationalInattention.tendsto_gapPower
#print axioms Strzalecki.RationalInattention.certaintyCost
#print axioms Strzalecki.RationalInattention.tendsto_certaintyCost
#print axioms Strzalecki.RationalInattention.symmetricLaw
#print axioms Strzalecki.RationalInattention.barycenter_symmetricLaw
#print axioms Strzalecki.RationalInattention.certaintyCost_symmetricLaw
#print axioms Strzalecki.RationalInattention.proposition_6_12_lsc_needed
#print axioms Strzalecki.RationalInattention.relEntropy
#print axioms Strzalecki.RationalInattention.sub_le_mul_log_div
#print axioms Strzalecki.RationalInattention.eq_of_mul_log_div
#print axioms Strzalecki.RationalInattention.relEntropy_nonneg
#print axioms Strzalecki.RationalInattention.eq_of_relEntropy_eq_zero
#print axioms Strzalecki.RationalInattention.relEntropy_self
#print axioms Strzalecki.RationalInattention.entropy
#print axioms Strzalecki.RationalInattention.entropyTwo
#print axioms Strzalecki.RationalInattention.entropyTwo_eq
#print axioms Strzalecki.RationalInattention.continuous_entropy
#print axioms Strzalecki.RationalInattention.convexOn_neg_entropy
#print axioms Strzalecki.RationalInattention.entropy_nonneg
#print axioms Strzalecki.RationalInattention.entropy_certainty
#print axioms Strzalecki.RationalInattention.miCost
#print axioms Strzalecki.RationalInattention.continuousOn_mi
#print axioms Strzalecki.RationalInattention.isUPS_miCost
#print axioms Strzalecki.RationalInattention.toReal_miCost
#print axioms Strzalecki.RationalInattention.definition_6_5
#print axioms Strzalecki.RationalInattention.definition_6_5_eq
#print axioms Strzalecki.RationalInattention.mutualInformation
#print axioms Strzalecki.RationalInattention.mutualInformation_eq
#print axioms Strzalecki.RationalInattention.messageProb_mul_entropy
#print axioms Strzalecki.RationalInattention.equation_6_4
#print axioms Strzalecki.RationalInattention.toReal_miCost_experimentLaw
#print axioms Strzalecki.RationalInattention.miCost_ne_zero
#print axioms Strzalecki.RationalInattention.proposition_6_11_mutual_information
#print axioms Strzalecki.RationalInattention.partition
#print axioms Strzalecki.RationalInattention.logObjective
#print axioms Strzalecki.RationalInattention.IsSolution
#print axioms Strzalecki.RationalInattention.logitRule
#print axioms Strzalecki.RationalInattention.partition_pos
#print axioms Strzalecki.RationalInattention.isExperiment_logitRule
#print axioms Strzalecki.RationalInattention.logitRule_eq_zero
#print axioms Strzalecki.RationalInattention.recommendedValue
#print axioms Strzalecki.RationalInattention.netPayoff
#print axioms Strzalecki.RationalInattention.IsOptimalRule
#print axioms Strzalecki.RationalInattention.netPayoff_eq
#print axioms Strzalecki.RationalInattention.netPayoff_eq_average
#print axioms Strzalecki.RationalInattention.netPayoff_logitRule
#print axioms Strzalecki.RationalInattention.relEntropy_logitRule_nonneg
#print axioms Strzalecki.RationalInattention.netPayoff_le
#print axioms Strzalecki.RationalInattention.relEntropy_average_nonneg
#print axioms Strzalecki.RationalInattention.le_netPayoff_logitRule
#print axioms Strzalecki.RationalInattention.IsOptimalRule.average_isSolution
#print axioms Strzalecki.RationalInattention.IsOptimalRule.eq_logitRule
#print axioms Strzalecki.RationalInattention.isOptimalRule_logitRule
#print axioms Strzalecki.RationalInattention.average_logitRule
#print axioms Strzalecki.RationalInattention.claim_6_3_blahut_arimoto_step
#print axioms Strzalecki.RationalInattention.exists_isSolution
#print axioms Strzalecki.RationalInattention.partition_combination
#print axioms Strzalecki.RationalInattention.concaveOn_logObjective
#print axioms Strzalecki.RationalInattention.partition_eq_of_isSolution
#print axioms Strzalecki.RationalInattention.eq_of_isSolution
#print axioms Strzalecki.RationalInattention.kernelBelief
#print axioms Strzalecki.RationalInattention.measurable_kernelBelief
#print axioms Strzalecki.RationalInattention.expectedUtility_kernelBelief
#print axioms Strzalecki.RationalInattention.isProbabilityMeasure_prior
#print axioms Strzalecki.RationalInattention.messageLaw
#print axioms Strzalecki.RationalInattention.expect_messageLaw
#print axioms Strzalecki.RationalInattention.barycenter_messageLaw
#print axioms Strzalecki.RationalInattention.informedValue_messageLaw
#print axioms Strzalecki.RationalInattention.messageLaw_finite
#print axioms Strzalecki.RationalInattention.claim_6_2_every_law
#print axioms Strzalecki.RationalInattention.equation_6_3
#print axioms Strzalecki.RationalInattention.glue_le
#print axioms Strzalecki.RationalInattention.recommendation
#print axioms Strzalecki.RationalInattention.isExperiment_of_bayesMenuRep
#print axioms Strzalecki.RationalInattention.claim_6_2_glued_less_informative
#print axioms Strzalecki.RationalInattention.claim_6_2_glued_value
#print axioms Strzalecki.RationalInattention.claim_6_2_recommendations
#print axioms Strzalecki.RationalInattention.ActiveMenuRep
#print axioms Strzalecki.RationalInattention.claim_6_2_optimal_experiment_is_choice
#print axioms Strzalecki.RationalInattention.activeMenuRep_of_recommendation
#print axioms Strzalecki.RationalInattention.recommendedValue_eq
#print axioms Strzalecki.RationalInattention.recommendedValue_le
#print axioms Strzalecki.RationalInattention.recommendedValue_eq_iff
#print axioms Strzalecki.RationalInattention.miCost_ne_top
#print axioms Strzalecki.RationalInattention.blackwellMonotone_miCost
#print axioms Strzalecki.RationalInattention.netPayoff_le_netValue
#print axioms Strzalecki.RationalInattention.netPayoff_eq_netValue
#print axioms Strzalecki.RationalInattention.extendRule
#print axioms Strzalecki.RationalInattention.recommendation_extendRule
#print axioms Strzalecki.RationalInattention.ActiveMenuRep.isOptimalRule
#print axioms Strzalecki.RationalInattention.IsOptimalRule.activeMenuRep
#print axioms Strzalecki.RationalInattention.lemma_6_6
#print axioms Strzalecki.RationalInattention.lemma_6_6_recipe
#print axioms Strzalecki.RationalInattention.claim_6_3_payoff_irrelevant
#print axioms Strzalecki.RationalInattention.lemma_6_6_exists
#print axioms Strzalecki.RationalInattention.lemma_6_6_unique
#print axioms Strzalecki.RationalInattention.lemma_6_6_unique_denominator
#print axioms Strzalecki.RationalInattention.lemma_6_6_base_two
#print axioms Strzalecki.RationalInattention.isSolution_move
#print axioms Strzalecki.RationalInattention.match2
#print axioms Strzalecki.RationalInattention.match3
#print axioms Strzalecki.RationalInattention.fullSupport_halfBelief
#print axioms Strzalecki.RationalInattention.lemma_6_6_printed_false
#print axioms Strzalecki.RationalInattention.lemma_6_6_log_base_printed_false
#print axioms Strzalecki.RationalInattention.eq_messageProb_of_pointLaw
#print axioms Strzalecki.RationalInattention.expect_le_of_linear
#print axioms Strzalecki.RationalInattention.table61
#print axioms Strzalecki.RationalInattention.fixedCost
#print axioms Strzalecki.RationalInattention.isUPS_squareSum
#print axioms Strzalecki.RationalInattention.fixedCost_monotone
#print axioms Strzalecki.RationalInattention.fixedCost_pointLaw
#print axioms Strzalecki.RationalInattention.fixedCost_ne_top
#print axioms Strzalecki.RationalInattention.toReal_fixedCost
#print axioms Strzalecki.RationalInattention.toReal_fixedCost_le
#print axioms Strzalecki.RationalInattention.menuXY
#print axioms Strzalecki.RationalInattention.menuXY_nonempty
#print axioms Strzalecki.RationalInattention.sum_menuXY
#print axioms Strzalecki.RationalInattention.sum_menuXYZ
#print axioms Strzalecki.RationalInattention.belief_two
#print axioms Strzalecki.RationalInattention.informedValue_xy_le
#print axioms Strzalecki.RationalInattention.informedValue_xyz_le
#print axioms Strzalecki.RationalInattention.menuValue_xy
#print axioms Strzalecki.RationalInattention.menuValue_xyz
#print axioms Strzalecki.RationalInattention.alwaysX
#print axioms Strzalecki.RationalInattention.learnState
#print axioms Strzalecki.RationalInattention.isExperiment_alwaysX
#print axioms Strzalecki.RationalInattention.isExperiment_learnState
#print axioms Strzalecki.RationalInattention.example_6_1
#print axioms Strzalecki.RationalInattention.lateKink
#print axioms Strzalecki.RationalInattention.continuous_lateKink
#print axioms Strzalecki.RationalInattention.isUPS_lateKink
#print axioms Strzalecki.RationalInattention.example_6_1_partial_learning
#print axioms Strzalecki.RationalInattention.example_6_2_interim_utility
#print axioms Strzalecki.RationalInattention.binaryExperiment
#print axioms Strzalecki.RationalInattention.isExperiment_binary
#print axioms Strzalecki.RationalInattention.example_6_2
#print axioms Strzalecki.RationalInattention.claim_6_2_no_benefit
#print axioms Strzalecki.RationalInattention.weightPayoff
#print axioms Strzalecki.RationalInattention.stepFunction
#print axioms Strzalecki.RationalInattention.log_add_log_le
#print axioms Strzalecki.RationalInattention.example_6_7_symmetric
#print axioms Strzalecki.RationalInattention.example_6_7
#print axioms Strzalecki.RationalInattention.example_6_7_equal_weights
#print axioms Strzalecki.RationalInattention.moreInformative_iff_isGarbling
#print axioms Strzalecki.RationalInattention.experimentLaw_eq_of_eq
#print axioms Strzalecki.RationalInattention.ExperimentCost
#print axioms Strzalecki.RationalInattention.GarblingMonotone
#print axioms Strzalecki.RationalInattention.costOfExperiments
#print axioms Strzalecki.RationalInattention.claim_6_2_choice_of_experiment
#print axioms Strzalecki.RationalInattention.costOfExperiments_eq
#print axioms Strzalecki.RationalInattention.experimentLaw_relabel
#print axioms Strzalecki.RationalInattention.isExperiment_relabel
#print axioms Strzalecki.RationalInattention.priorIndependent_of_eq
#print axioms Strzalecki.RationalInattention.claim_6_2_cost_of_experiments
#print axioms Strzalecki.RationalInattention.claim_6_2_not_from_experiments
#print axioms Strzalecki.RationalInattention.mutualInformation_eq_entropy
#print axioms Strzalecki.RationalInattention.channelCapacity
#print axioms Strzalecki.RationalInattention.continuous_mutualInformation
#print axioms Strzalecki.RationalInattention.bddAbove_mutualInformation
#print axioms Strzalecki.RationalInattention.mutualInformation_le_of_isGarbling
#print axioms Strzalecki.RationalInattention.garblingMonotone_channelCapacity
#print axioms Strzalecki.RationalInattention.claim_6_4_channel_capacity
#print axioms Strzalecki.RationalInattention.IsSublinear
#print axioms Strzalecki.RationalInattention.IsLikelihoodSeparable
#print axioms Strzalecki.RationalInattention.IsSublinear.convexOn_likelihood
#print axioms Strzalecki.RationalInattention.IsSublinear.expect_experimentLaw
#print axioms Strzalecki.RationalInattention.IsLikelihoodSeparable.priorIndependent
#print axioms Strzalecki.RationalInattention.exists_experimentLaw_eq
#print axioms Strzalecki.RationalInattention.homogeneousExtension
#print axioms Strzalecki.RationalInattention.normalize_mem
#print axioms Strzalecki.RationalInattention.isSublinear_homogeneousExtension
#print axioms Strzalecki.RationalInattention.claim_6_4_likelihood_separable
#print axioms Strzalecki.RationalInattention.claim_6_4_likelihood_separable_printed_false
#print axioms Strzalecki.RationalInattention.klDivergence
#print axioms Strzalecki.RationalInattention.printedDivergence
#print axioms Strzalecki.RationalInattention.relativeEntropy_printed_false
#print axioms Strzalecki.RationalInattention.klDivergence_of_pos
#print axioms Strzalecki.RationalInattention.klDivergence_garble_le
#print axioms Strzalecki.RationalInattention.weightedRelativeEntropy
#print axioms Strzalecki.RationalInattention.klDivergence_isGarbling_le
#print axioms Strzalecki.RationalInattention.garblingMonotone_wre
#print axioms Strzalecki.RationalInattention.claim_6_4_wre
#print axioms Strzalecki.RationalInattention.twice
#print axioms Strzalecki.RationalInattention.isExperiment_twice
#print axioms Strzalecki.RationalInattention.klDivergence_twice
#print axioms Strzalecki.RationalInattention.claim_6_4_wre_twice
#print axioms Strzalecki.RationalInattention.nullExperiment
#print axioms Strzalecki.RationalInattention.isExperiment_null
#print axioms Strzalecki.RationalInattention.experimentLaw_null
#print axioms Strzalecki.RationalInattention.claim_6_4_wre_half
#print axioms Strzalecki.RationalInattention.claim_6_4_half
#print axioms Strzalecki.RationalInattention.claim_6_4_twice
#print axioms Strzalecki.RationalInattention.claim_6_4_cmc_printed_false
#print axioms Strzalecki.RationalInattention.logRatioSum
#print axioms Strzalecki.RationalInattention.convexOn_logRatioSum
#print axioms Strzalecki.RationalInattention.logRatioSum_experiment
#print axioms Strzalecki.RationalInattention.claim_6_4_wre_ps_form
#print axioms Strzalecki.RationalInattention.klDivergence_full
#print axioms Strzalecki.RationalInattention.claim_6_4_wre_printed_false
#print axioms Strzalecki.RationalInattention.totalInformation
#print axioms Strzalecki.RationalInattention.garblingMonotone_totalInformation
#print axioms Strzalecki.RationalInattention.claim_6_4_total_information
#print axioms Strzalecki.RationalInattention.claim_6_4_total_information_ups_form
#print axioms Strzalecki.RationalInattention.claim_6_4_total_information_printed_false
#print axioms Strzalecki.RationalInattention.exists_potential
#print axioms Strzalecki.RationalInattention.cyclic_of_potential
#print axioms Strzalecki.RationalInattention.Menu
#print axioms Strzalecki.RationalInattention.isExperiment_scf
#print axioms Strzalecki.RationalInattention.revealedLaw
#print axioms Strzalecki.RationalInattention.barycenter_revealedLaw
#print axioms Strzalecki.RationalInattention.claim_6_5_revealed_law
#print axioms Strzalecki.RationalInattention.NIAC
#print axioms Strzalecki.RationalInattention.claim_6_5_two_menus
#print axioms Strzalecki.RationalInattention.scaledPayoff
#print axioms Strzalecki.RationalInattention.informedValue_scaledPayoff
#print axioms Strzalecki.RationalInattention.scaledPayoff_self
#print axioms Strzalecki.RationalInattention.menuValue_scaledPayoff
#print axioms Strzalecki.RationalInattention.Problem
#print axioms Strzalecki.RationalInattention.potentialCost
#print axioms Strzalecki.RationalInattention.ConvexOnPriors
#print axioms Strzalecki.RationalInattention.potentialCost_properties
#print axioms Strzalecki.RationalInattention.NIACAcross
#print axioms Strzalecki.RationalInattention.exists_cost_of_niacAcross
#print axioms Strzalecki.RationalInattention.IsActiveRep
#print axioms Strzalecki.RationalInattention.theorem_6_14_necessity
#print axioms Strzalecki.RationalInattention.equation_6_7
#print axioms Strzalecki.RationalInattention.theorem_6_14_convex
#print axioms Strzalecki.RationalInattention.theorem_6_14
#print axioms Strzalecki.RationalInattention.claim_6_5_prior_independent
#print axioms Strzalecki.RationalInattention.scfOfFull
#print axioms Strzalecki.RationalInattention.scfOfFull_univ
#print axioms Strzalecki.RationalInattention.fullMenu
#print axioms Strzalecki.RationalInattention.niac_singleton
#print axioms Strzalecki.RationalInattention.theorem_6_14_printed_false_ties
#print axioms Strzalecki.RationalInattention.theorem_6_14_printed_false_support
#print axioms Strzalecki.RationalInattention.theorem_6_14_convex_printed_false
