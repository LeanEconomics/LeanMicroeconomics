/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Integral

import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import StrzaleckiBayesianChoice.Blackwell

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
