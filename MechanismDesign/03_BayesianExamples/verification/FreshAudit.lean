import BorgersScreening.SellerRevenue
import KrishnaMechanismDesign.DirectMechanisms
import MWGMechanismDesign.MyersonSatterthwaiteSteps
import MWGMechanismDesign.EnvelopeCompletion
import KrishnaMechanismDesign.RevelationPrinciple
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import MWGMechanismDesign.Auctions23B
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Direct mechanisms for several agents with independent types

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.2.1-3.2.4 (pp. 32-40), in
the generality used by all examples of Chapters 3 and 4.

* The agents form a finite type `ι`. Agent `i`'s type has a positive density on `[lo i, hi i]`,
  given by a `TypeDensity`; the distributions and the intervals may differ. `prior D` is the
  product law, `IsProfile D θ` says that `θ` is a profile of possible types.
* `DirectMechanism ι` (Definition 3.1): an allocation `q θ i` and a payment `t θ i` for every agent.
  The allocation may be any bounded measurable function: a probability of getting the good, the
  common decision on a public good, or minus the probability that a seller gives the good away.
  `IsAdmissible D K` collects measurability and the existence of the expectations.
* `Q`, `T`, `U`: the interim expected quantities (3.1), (3.2), written as integrals over a profile
  whose `i`-th coordinate is replaced; `interimAlloc_eq_others` gives the form of the book. The pair
  `(Q_i, T_i)` is the direct mechanism `K.interim D i` for one agent of the project on Chapter 2.
* `IsIC` (Definition 3.2), `IsIR` (Definition 3.3); `lemma_3_1`, `lemma_3_2`, `lemma_3_3`,
  `lemma_3_4`, `proposition_3_2`, `proposition_3_3`; for agents with a negative allocation the
  highest type is decisive (`isIR_iff_highest`).
* `canonical D q u`: payments that depend on the own type only, make a rule with increasing `Q_i`
  incentive compatible and give the lowest type of agent `i` the utility `u i`.
* Expected payments: `integral_t_eq_interim` (exchange of ex ante and interim expectations),
  `expected_payment_virtualValue` and `expected_payment_virtualCost`, `revenue_eq`.
* `worst_type_binds`, `lemma_3_5`: at an optimum the worst-off type of every agent has utility zero.

Departures: measurability and integrability are explicit; in Lemma 3.2 the equation `U_i' = Q_i`
is stated at interior types.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*}

/-! ### Types -/

/-- `θ` is a profile of possible types, `θ ∈ Θ` (Börgers, p. 32). -/
def IsProfile (D : ι → TypeDensity) (θ : ι → ℝ) : Prop :=
  ∀ i, θ i ∈ Set.Icc (D i).lo (D i).hi

/-- The types as an environment of the project on Krishna, Chapter 5. -/
noncomputable def env (D : ι → TypeDensity) : Krishna.MechanismDesign.Env ι where
  lo i := (D i).lo
  X i := Set.Icc (D i).lo (D i).hi
  μ i := (D i).measure
  prob i := (D i).isProbabilityMeasure
  ordConnected _ := Set.ordConnected_Icc
  isLeast i := isLeast_Icc (D i).lo_lt_hi.le
  carried i := mem_ae_iff.2 (D i).measure_compl_Icc

theorem ae_type_mem (D : TypeDensity) : ∀ᵐ x ∂D.measure, x ∈ Set.Icc D.lo D.hi :=
  mem_ae_iff.2 D.measure_compl_Icc

theorem lo_mem (D : TypeDensity) : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩

theorem hi_mem (D : TypeDensity) : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩

theorem isProfile_update [DecidableEq ι] {D : ι → TypeDensity} {θ : ι → ℝ} (hθ : IsProfile D θ)
    {i : ι} {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) : IsProfile D (Function.update θ i z) :=
  Krishna.MechanismDesign.Env.isProfile_update (E := env D) hθ hz

variable [Fintype ι]

/-- The joint distribution `F` of the types: the types are independent (Börgers, p. 32). -/
noncomputable def prior (D : ι → TypeDensity) : Measure (ι → ℝ) :=
  Measure.pi fun i => (D i).measure

theorem isProbabilityMeasure_prior (D : ι → TypeDensity) : IsProbabilityMeasure (prior D) :=
  (env D).isProbabilityMeasure_prior

theorem ae_isProfile (D : ι → TypeDensity) : ∀ᵐ θ ∂prior D, IsProfile D θ := (env D).ae_isProfile

theorem measurePreserving_type (D : ι → TypeDensity) (i : ι) :
    MeasurePreserving (fun θ : ι → ℝ => θ i) (prior D) (D i).measure := by
  have := fun j => (D j).isProbabilityMeasure
  exact measurePreserving_eval (fun j => (D j).measure) i

/-- An event of probability one for agent `i`'s type has probability one. -/
theorem ae_prior_of_ae (D : ι → TypeDensity) {i : ι} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(D i).measure, p x) : ∀ᵐ θ ∂prior D, p (θ i) :=
  (measurePreserving_type D i).quasiMeasurePreserving.ae h

variable [DecidableEq ι]

omit [Fintype ι] in
theorem measurable_replace (i : ι) :
    Measurable fun p : ℝ × (ι → ℝ) => Function.update p.2 i p.1 :=
  measurable_update'.comp measurable_swap

theorem ae_isProfile_update (D : ι → TypeDensity) {i : ι} {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    ∀ᵐ y ∂prior D, IsProfile D (Function.update y i z) := (env D).ae_isProfile_update hz

/-- Drawing agent `i`'s type separately from a profile gives the joint law again. -/
theorem measurePreserving_replace (D : ι → TypeDensity) (i : ι) :
    MeasurePreserving (fun p : ℝ × (ι → ℝ) => Function.update p.2 i p.1)
      ((D i).measure.prod (prior D)) (prior D) := (env D).measurePreserving_update i

/-- Exchange of ex ante and interim expectations: the expectation over all types is the expectation
over agent `i`'s type of the interim expectation. -/
theorem integral_prior_eq_interim (D : ι → TypeDensity) (i : ι) {h : (ι → ℝ) → ℝ}
    (hh : Integrable h (prior D)) :
    Integrable (fun z => ∫ y, h (Function.update y i z) ∂prior D) (D i).measure ∧
      ∫ θ, h θ ∂prior D = ∫ z, ∫ y, h (Function.update y i z) ∂prior D ∂(D i).measure :=
  (env D).integral_update i hh

/-- An event has probability one iff for almost every type of agent `i` it has probability one
conditional on that type. -/
theorem ae_prior_iff_interim (D : ι → TypeDensity) (i : ι) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) : (∀ᵐ θ ∂prior D, θ ∈ S) ↔
      ∀ᵐ z ∂(D i).measure, ∀ᵐ y ∂prior D, Function.update y i z ∈ S := by
  have := isProbabilityMeasure_prior D
  have := (D i).isProbabilityMeasure
  have hp := measurePreserving_replace D i
  have h1 : (∀ᵐ θ ∂prior D, θ ∈ S) ↔
      ∀ᵐ p ∂((D i).measure.prod (prior D)), Function.update p.2 i p.1 ∈ S := by
    conv_lhs => rw [← hp.map_eq]
    exact ae_map_iff hp.measurable.aemeasurable hS
  rw [h1]
  exact Measure.ae_prod_iff_ae_ae (hp.measurable hS)

/-- A measurable set of profiles is null if, for all types of the others, the set of types of agent
`i` that lead into it is null. This is how ties are shown to have probability zero. -/
theorem ae_notMem_of_sections (D : ι → TypeDensity) (i : ι) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S)
    (h : ∀ᵐ y ∂prior D, (D i).measure {z | Function.update y i z ∈ S} = 0) :
    ∀ᵐ θ ∂prior D, θ ∉ S := by
  have := isProbabilityMeasure_prior D
  have := (D i).isProbabilityMeasure
  have hp := measurePreserving_replace D i
  have hS' : MeasurableSet {θ : ι → ℝ | θ ∉ S} := hS.compl
  rw [← hp.map_eq, ae_map_iff hp.measurable.aemeasurable hS']
  have h1 : ∀ᵐ p ∂((prior D).prod (D i).measure), Function.update p.1 i p.2 ∉ S := by
    refine (Measure.ae_prod_iff_ae_ae ((measurable_replace i).comp measurable_swap hS')).2 ?_
    filter_upwards [h] with y hy
    refine ae_iff.2 ?_
    simpa using hy
  exact (Measure.measurePreserving_swap (μ := (D i).measure) (ν := prior D)
    ).quasiMeasurePreserving.ae h1

/-- Agent `i`'s type almost surely differs from any number that depends on the others' types
only. -/
theorem ae_type_ne (D : ι → TypeDensity) (i : ι) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (hi : ∀ θ z, g (Function.update θ i z) = g θ) : ∀ᵐ θ ∂prior D, θ i ≠ g θ := by
  refine ae_notMem_of_sections D i (S := {θ | θ i = g θ})
    (measurableSet_eq_fun (measurable_pi_apply i) hg) (Eventually.of_forall fun y => ?_)
  have : {z | Function.update y i z ∈ {θ : ι → ℝ | θ i = g θ}} = {g y} := by
    ext z; simp [hi]
  rw [this, (D i).measure_singleton]

/-! ### Rules, mechanisms, interim quantities -/

omit [DecidableEq ι] in
/-- An allocation rule for which the interim expectations exist: every `q_i` is measurable, and
bounded at the possible profiles. -/
structure IsAdmissibleRule (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) : Prop where
  measurable : ∀ i, Measurable fun θ => q θ i
  bounded : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |q θ i| ≤ B

/-- **(3.1)** (Börgers, p. 35), for a rule `q`: the expectation of `q_i` conditional on agent `i`'s
report `z`, when the others report truthfully. -/
noncomputable def interimAlloc (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  ∫ y, q (Function.update y i z) i ∂prior D

/-- **(3.1)** and **(3.2)** as printed (Börgers, pp. 35-36): the integral over the types of the
other agents only. -/
theorem interimAlloc_eq_others (D : ι → TypeDensity) {q : (ι → ℝ) → ι → ℝ} {i : ι}
    (hq : Measurable fun θ => q θ i) (z : ℝ) : interimAlloc D q i z =
      ∫ s, q (fun j => if h : j = i then z else s ⟨j, h⟩) i
        ∂(Measure.pi fun j : {j // j ≠ i} => (D j).measure) :=
  Krishna.MechanismDesign.DirectMechanism.equation_5_1 (E := env D) i z hq

namespace IsAdmissibleRule

variable {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}

omit [Fintype ι] in
theorem measurable_replace (hq : IsAdmissibleRule D q) (i : ι) :
    Measurable fun p : ℝ × (ι → ℝ) => q (Function.update p.2 i p.1) i :=
  (hq.measurable i).comp (BayesianExamples.measurable_replace i)

/-- The conditional expectation in (3.1) exists for every possible report. -/
theorem integrable_interim (hq : IsAdmissibleRule D q) {i : ι} {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    Integrable (fun y => q (Function.update y i z) i) (prior D) := by
  have := isProbabilityMeasure_prior D
  obtain ⟨B, hB⟩ := hq.bounded i
  refine Integrable.of_bound
    ((hq.measurable_replace i).comp measurable_prodMk_left).aestronglyMeasurable B ?_
  filter_upwards [ae_isProfile_update D hz] with y hy using hB _ hy

/-- The interim allocation is measurable. -/
theorem measurable_interimAlloc (hq : IsAdmissibleRule D q) (i : ι) :
    Measurable (interimAlloc D q i) := by
  have := isProbabilityMeasure_prior D
  exact ((hq.measurable_replace i).stronglyMeasurable.integral_prod_right').measurable

/-- Bounds on `q_i` are bounds on `Q_i`. -/
theorem interimAlloc_mem (hq : IsAdmissibleRule D q) {i : ι} {a b : ℝ}
    (h : ∀ θ, IsProfile D θ → q θ i ∈ Set.Icc a b) {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) : interimAlloc D q i z ∈ Set.Icc a b := by
  have := isProbabilityMeasure_prior D
  have h1 := hq.integrable_interim hz
  have h2 := ae_isProfile_update D hz
  constructor
  · have := integral_mono_ae (integrable_const a) h1 (h2.mono fun y hy => (h _ hy).1)
    rwa [integral_const, probReal_univ, one_smul] at this
  · have := integral_mono_ae h1 (integrable_const b) (h2.mono fun y hy => (h _ hy).2)
    rwa [integral_const, probReal_univ, one_smul] at this

theorem interimAlloc_bounded (hq : IsAdmissibleRule D q) (i : ι) :
    ∃ B, ∀ z ∈ Set.Icc (D i).lo (D i).hi, |interimAlloc D q i z| ≤ B := by
  obtain ⟨B, hB⟩ := hq.bounded i
  exact ⟨B, fun z hz => abs_le.2 (hq.interimAlloc_mem (fun θ hθ => abs_le.1 (hB θ hθ)) hz)⟩

/-- For a function `g` of agent `i`'s type with a finite expectation, `g(θ_i) q_i(θ)` and
`g(θ_i) Q_i(θ_i)` have the same expectation. This is the last step of (3.5) (Börgers, p. 40). -/
theorem integral_mul_eq_interim (hq : IsAdmissibleRule D q) {i : ι} {g : ℝ → ℝ}
    (hg : Integrable g (D i).measure) :
    Integrable (fun θ => g (θ i) * q θ i) (prior D) ∧
      Integrable (fun z => g z * interimAlloc D q i z) (D i).measure ∧
      ∫ θ, g (θ i) * q θ i ∂prior D = ∫ z, g z * interimAlloc D q i z ∂(D i).measure := by
  obtain ⟨B, hB⟩ := hq.bounded i
  have h1 : Integrable (fun θ => g (θ i) * q θ i) (prior D) := by
    refine ((measurePreserving_type D i).integrable_comp_of_integrable hg).mul_bdd (c := B)
      (hq.measurable i).aestronglyMeasurable ?_
    filter_upwards [ae_isProfile D] with θ hθ using hB θ hθ
  have h2 := integral_prior_eq_interim D i h1
  simp only [Function.update_self, integral_const_mul] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- Monotonicity in the own type, whatever the types of the others, makes `Q_i` increasing. -/
theorem monotoneOn_interimAlloc (hq : IsAdmissibleRule D q) {i : ι}
    (h : ∀ y, IsProfile D y → MonotoneOn (fun z => q (Function.update y i z) i)
      (Set.Icc (D i).lo (D i).hi)) :
    MonotoneOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi) := fun _ ha _ hb hab =>
  integral_mono_ae (hq.integrable_interim ha) (hq.integrable_interim hb)
    ((ae_isProfile D).mono fun y hy => h y hy ha hb hab)

end IsAdmissibleRule

/-- Two rules that agree almost surely have the same `Q_i` at almost every type. -/
theorem interimAlloc_ae_eq {D : ι → TypeDensity} {q q' : (ι → ℝ) → ι → ℝ} {i : ι}
    (hq : Measurable fun θ => q θ i) (hq' : Measurable fun θ => q' θ i)
    (h : ∀ᵐ θ ∂prior D, q θ i = q' θ i) :
    ∀ᵐ z ∂(D i).measure, interimAlloc D q i z = interimAlloc D q' i z := by
  filter_upwards [(ae_prior_iff_interim D i (S := {θ | q θ i = q' θ i})
    (measurableSet_eq_fun hq hq')).1 h] with z hz using integral_congr_ae hz

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 3.1** (Börgers, p. 34). A direct mechanism: at the reported types `θ` agent `i`
gets the allocation `q θ i` and pays `t θ i`. For one good, `q θ` has to be in the set `Δ` of the
book (`Krishna.MechanismDesign.saleAlloc ι`); the results of this module hold for all bounded
allocations. -/
structure DirectMechanism (ι : Type*) where
  q : (ι → ℝ) → ι → ℝ
  t : (ι → ℝ) → ι → ℝ

namespace DirectMechanism

variable (K : DirectMechanism ι) (D : ι → TypeDensity)

/-- **(3.1)** (Börgers, p. 35): the interim expected allocation `Q_i`. -/
noncomputable def Q (i : ι) (z : ℝ) : ℝ := interimAlloc D K.q i z

/-- **(3.2)** (Börgers, p. 36): the interim expected payment `T_i`. -/
noncomputable def T (i : ι) (z : ℝ) : ℝ := ∫ y, K.t (Function.update y i z) i ∂prior D

/-- The mechanism as agent `i` sees it: a direct mechanism `(Q_i, T_i)` for one agent. -/
noncomputable def interim (i : ι) : Screening.DirectMechanism := ⟨K.Q D i, K.T D i⟩

/-- The interim expected utility `U_i(θ_i) = θ_i Q_i(θ_i) - T_i(θ_i)` (Börgers, p. 36). -/
noncomputable def U (i : ι) (z : ℝ) : ℝ := z * K.Q D i z - K.T D i z

/-- The expected utility of type `x` of agent `i` who reports `z` while the others tell the
truth. -/
noncomputable def expectedUtility (i : ι) (x z : ℝ) : ℝ :=
  ∫ y, (x * K.q (Function.update y i z) i - K.t (Function.update y i z) i) ∂prior D

/-- **Definition 3.2** (Börgers, p. 36): incentive compatibility,
`θ_i Q_i(θ_i) - T_i(θ_i) ≥ θ_i Q_i(θ_i') - T_i(θ_i')`. -/
def IsIC : Prop := ∀ i, (K.interim D i).IsIC (Set.Icc (D i).lo (D i).hi)

/-- **Definition 3.3** (Börgers, p. 36): interim individual rationality, `U_i(θ_i) ≥ 0`. -/
def IsIR : Prop := ∀ i, (K.interim D i).IsIR (Set.Icc (D i).lo (D i).hi)

/-- The sum of the expected payments. -/
noncomputable def revenue : ℝ := ∑ i, ∫ θ, K.t θ i ∂prior D

/-- The expectations used in the chapter exist: the rule is admissible, the payments are measurable,
have an expectation, and have an expectation conditional on every type of the paying agent. The
book ignores these questions (endnote 1 of Chapter 3). -/
structure IsAdmissible : Prop where
  rule : IsAdmissibleRule D K.q
  measurable_t : ∀ i, Measurable fun θ => K.t θ i
  integrable_t : ∀ i, Integrable (fun θ => K.t θ i) (prior D)
  interim_t : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi,
    Integrable (fun y => K.t (Function.update y i z) i) (prior D)

variable {K D}

theorem interim_payoff (i : ι) : (K.interim D i).payoff = K.U D i := rfl

theorem isIC_iff_forall : K.IsIC D ↔ ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
    ∀ z ∈ Set.Icc (D i).lo (D i).hi, x * K.Q D i z - K.T D i z ≤ K.U D i x := Iff.rfl

theorem isIR_iff_forall : K.IsIR D ↔ ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.U D i x := Iff.rfl

/-- The expected utility from a report is `x Q_i(z) - T_i(z)`. -/
theorem expectedUtility_eq (hK : K.IsAdmissible D) {i : ι} (x : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    K.expectedUtility D i x z = x * K.Q D i z - K.T D i z := by
  rw [expectedUtility, integral_sub ((hK.rule.integrable_interim hz).const_mul x)
    (hK.interim_t i z hz), integral_const_mul]
  rfl

/-- Definition 3.2 says that truth telling is a Bayesian Nash equilibrium of the direct
mechanism. -/
theorem isIC_iff_equilibrium (hK : K.IsAdmissible D) : K.IsIC D ↔
    ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ z ∈ Set.Icc (D i).lo (D i).hi,
      K.expectedUtility D i x z ≤ K.expectedUtility D i x x := by
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun z hz => ?_
  rw [expectedUtility_eq hK x hz, expectedUtility_eq hK x hx]
  rfl

/-- `E[t_i(θ)] = E[T_i(θ_i)]`. -/
theorem integral_t_eq_interim (hK : K.IsAdmissible D) (i : ι) :
    Integrable (K.T D i) (D i).measure ∧
      ∫ θ, K.t θ i ∂prior D = ∫ z, K.T D i z ∂(D i).measure :=
  integral_prior_eq_interim D i (hK.integrable_t i)

/-- The seller's expected revenue depends on the interim payments only. -/
theorem revenue_eq_interim (hK : K.IsAdmissible D) :
    K.revenue D = ∑ i, ∫ z, K.T D i z ∂(D i).measure :=
  Finset.sum_congr rfl fun i _ => (integral_t_eq_interim hK i).2

/-! ### Lemmas 3.1-3.4 and Propositions 3.2, 3.3 -/

/-- **Lemma 3.1** (Börgers, p. 37). In an incentive compatible direct mechanism every `Q_i` is
increasing. -/
theorem lemma_3_1 (h : K.IsIC D) (i : ι) : MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi) :=
  (h i).monotoneOn_q

/-- **Lemma 3.2** (Börgers, p. 37). In an incentive compatible direct mechanism with a nonnegative
allocation every `U_i` is increasing. It is also convex, differentiable at all but countably many
types, and `U_i'(θ_i) = Q_i(θ_i)` at every interior type at which it is differentiable. Only the
first claim needs the sign of the allocation. -/
theorem lemma_3_2 (h : K.IsIC D) (i : ι) :
    ((∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.Q D i z) →
      MonotoneOn (K.U D i) (Set.Icc (D i).lo (D i).hi)) ∧
    ConvexOn ℝ (Set.Icc (D i).lo (D i).hi) (K.U D i) ∧
    {x ∈ Set.Icc (D i).lo (D i).hi | ¬DifferentiableAt ℝ (K.U D i) x}.Countable ∧
    ∀ x ∈ Set.Ioo (D i).lo (D i).hi, DifferentiableAt ℝ (K.U D i) x →
      deriv (K.U D i) x = K.Q D i x := by
  have hle := (D i).lo_lt_hi.le
  refine ⟨fun hq => (h i).monotoneOn_payoff hq, (h i).convexOn_payoff (convex_Icc _ _), ?_, ?_⟩
  · have hm := Screening.DirectMechanism.monotone_extendIcc hle (h i).monotoneOn_q
    refine ((hm.countable_not_continuousAt.insert (D i).lo).insert (D i).hi).mono ?_
    rintro x ⟨hx, hd⟩
    by_cases h1 : x = (D i).hi
    · exact Or.inl h1
    by_cases h2 : x = (D i).lo
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr fun hc => hd ?_)
    exact ((h i).hasDerivAt_payoff hle ⟨lt_of_le_of_ne hx.1 (Ne.symm h2),
      lt_of_le_of_ne hx.2 h1⟩ hc).differentiableAt
  · intro x hx hd
    have h1 : HasDerivAt (fun y => K.U D i y - y * K.Q D i x)
        (deriv (K.U D i) x - 1 * K.Q D i x) x := hd.hasDerivAt.sub ((hasDerivAt_id' x).mul_const _)
    have h2 : IsLocalMin (fun y => K.U D i y - y * K.Q D i x) x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have h3 := ((h i).payoff_slope_bounds (Set.Ioo_subset_Icc_self hx)
        (Set.Ioo_subset_Icc_self hy)).1
      change (y - x) * K.Q D i x ≤ K.U D i y - K.U D i x at h3
      linarith
    have := IsLocalMin.hasDerivAt_eq_zero h2 h1
    linarith

/-- **Lemma 3.3 (Payoff Equivalence)** (Börgers, p. 37).
`U_i(θ_i) = U_i(lo_i) + ∫_{lo_i}^{θ_i} Q_i(x) dx`. -/
theorem lemma_3_3 (h : K.IsIC D) (i : ι) : ∀ x ∈ Set.Icc (D i).lo (D i).hi,
    K.U D i x = K.U D i (D i).lo + ∫ s in (D i).lo..x, K.Q D i s :=
  fun _ hx => (h i).payoff_eq hx

/-- **Lemma 3.4 (Revenue Equivalence)** (Börgers, p. 37).
`T_i(θ_i) = T_i(lo_i) + (θ_i Q_i(θ_i) - lo_i Q_i(lo_i)) - ∫_{lo_i}^{θ_i} Q_i(x) dx`. -/
theorem lemma_3_4 (h : K.IsIC D) (i : ι) : ∀ x ∈ Set.Icc (D i).lo (D i).hi,
    K.T D i x = K.T D i (D i).lo + (x * K.Q D i x - (D i).lo * K.Q D i (D i).lo) -
      ∫ s in (D i).lo..x, K.Q D i s :=
  fun _ hx => (h i).t_eq hx

/-- **Proposition 3.2** (Börgers, p. 38). A direct mechanism is incentive compatible iff every `Q_i`
is increasing and every `T_i` satisfies the formula of Lemma 3.4. -/
theorem proposition_3_2 : K.IsIC D ↔ ∀ i,
    MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi) ∧ ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x = K.T D i (D i).lo + (x * K.Q D i x - (D i).lo * K.Q D i (D i).lo) -
        ∫ s in (D i).lo..x, K.Q D i s :=
  forall_congr' fun _ => Screening.DirectMechanism.isIC_iff

/-- Proposition 3.2 in terms of utilities: incentive compatibility means that every `Q_i` is
increasing and that the formula of Lemma 3.3 holds. -/
theorem isIC_iff_utility : K.IsIC D ↔ ∀ i,
    MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi) ∧ ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.U D i x = K.U D i (D i).lo + ∫ s in (D i).lo..x, K.Q D i s :=
  forall_congr' fun _ => Screening.DirectMechanism.isIC_iff_payoff

/-- **Proposition 3.3** (Börgers, p. 39). An incentive compatible direct mechanism with nonnegative
interim allocations is individually rational iff `T_i(lo_i) ≤ lo_i Q_i(lo_i)` for every agent. -/
theorem proposition_3_3 (h : K.IsIC D)
    (hq : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.Q D i z) :
    K.IsIR D ↔ ∀ i, K.T D i (D i).lo ≤ (D i).lo * K.Q D i (D i).lo := by
  refine forall_congr' fun i => ?_
  rw [(h i).isIR_iff (hq i) (isLeast_Icc (D i).lo_lt_hi.le)]
  exact sub_nonneg

/-- One agent with a nonnegative interim allocation: his participation constraints hold iff the one
of the lowest type holds, and the lowest type has the lowest utility. -/
theorem U_lowest_le (h : K.IsIC D) {i : ι}
    (hq : ∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.Q D i z) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) : K.U D i (D i).lo ≤ K.U D i x :=
  (h i).monotoneOn_payoff hq (lo_mem _) hx hx.1

/-- One agent with a nonpositive interim allocation, such as the seller in bilateral trade: the
highest type has the lowest utility. -/
theorem U_highest_le (h : K.IsIC D) {i : ι}
    (hq : ∀ z ∈ Set.Icc (D i).lo (D i).hi, K.Q D i z ≤ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) : K.U D i (D i).hi ≤ K.U D i x := by
  have h1 := ((h i).payoff_slope_bounds hx (hi_mem _)).2
  change K.U D i (D i).hi - K.U D i x ≤ ((D i).hi - x) * K.Q D i (D i).hi at h1
  have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.2) (hq _ (hi_mem _))
  linarith

/-- The mirror image of Proposition 3.3: with nonpositive interim allocations individual rationality
is the participation constraint of the highest types. -/
theorem isIR_iff_highest (h : K.IsIC D)
    (hq : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, K.Q D i z ≤ 0) :
    K.IsIR D ↔ ∀ i, 0 ≤ K.U D i (D i).hi :=
  ⟨fun h' i => h' i _ (hi_mem _), fun h' i _ hx => (h' i).trans (U_highest_le h (hq i) hx)⟩

end DirectMechanism

/-! ### Expected payments and virtual valuations -/

/-- The parts of the expected payment of one agent. For an incentive compatible mechanism `(q, t)`
for one agent whose type has the density `D`:
`E[t] = E[ψ q] - u(lo)` with `ψ(x) = x - (1 - F(x)) / f(x)`. -/
theorem single_expected_payment (D : TypeDensity) {S : Screening.DirectMechanism}
    (h : S.IsIC (Set.Icc D.lo D.hi)) :
    ∫ x, S.t x ∂D.measure = ∫ x, D.virtualValue x * S.q x ∂D.measure - S.payoff D.lo := by
  have := D.isProbabilityMeasure
  have hle := D.lo_lt_hi.le
  have hm := h.monotoneOn_q
  have hii : IntervalIntegrable S.q volume D.lo D.hi := by
    rw [← Set.uIcc_of_le hle] at hm; exact hm.intervalIntegrable
  have hqm : AEStronglyMeasurable S.q D.measure := D.aestronglyMeasurable_of_monotoneOn hm
  have hqb : ∀ᵐ x ∂D.measure, ‖S.q x‖ ≤ |S.q D.lo| + |S.q D.hi| := by
    filter_upwards [ae_type_mem D] with x hx
    exact MWG.MechanismDesign.re_abs_le_of_mem ⟨hm (lo_mem D) hx hx.1, hm hx (hi_mem D) hx.2⟩
  have i0 : Integrable (fun x : ℝ => x) D.measure :=
    Integrable.of_bound continuous_id.aestronglyMeasurable (|D.lo| + |D.hi|)
      ((ae_type_mem D).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)
  have i1 : Integrable (fun x => x * S.q x) D.measure := i0.mul_bdd hqm hqb
  have i2 : Integrable (fun x => D.virtualValue x * S.q x) D.measure :=
    (MWG.MechanismDesign.mss_integrable_virtualValue D).mul_bdd hqm hqb
  have i3 : Integrable (fun x => ∫ s in D.lo..x, S.q s) D.measure := by
    have hc : ContinuousOn (fun x => ∫ s in D.lo..x, S.q s) (Set.Icc D.lo D.hi) := by
      rw [← Set.uIcc_of_le hle]
      refine intervalIntegral.continuousOn_primitive_interval ?_
      rw [Set.uIcc_of_le hle]
      exact hm.integrableOn_isCompact isCompact_Icc
    have := hc.integrableOn_compact (μ := D.measure) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_type_mem D)] at this
  have e1 : ∫ x, (∫ s in D.lo..x, S.q s) ∂D.measure =
      ∫ x, (x * S.q x - D.virtualValue x * S.q x) ∂D.measure := by
    rw [D.integral_eq, D.integral_eq, D.integral_integral_eq hii]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle] at hx
    have := (D.dens_pos x hx).ne'
    simp only [TypeDensity.virtualValue]
    field_simp
    ring
  have e2 : ∫ x, S.t x ∂D.measure =
      ∫ x, ((x * S.q x - ∫ s in D.lo..x, S.q s) - S.payoff D.lo) ∂D.measure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_type_mem D] with x hx
    have := h.payoff_eq hx
    simp only [Screening.DirectMechanism.payoff] at this ⊢
    linarith
  have i4 : Integrable (fun x => x * S.q x - ∫ s in D.lo..x, S.q s) D.measure := i1.sub i3
  rw [e2, integral_sub i4 (integrable_const _), integral_sub i1 i3, e1, integral_sub i1 i2]
  simp

/-- `E[u(θ)] - u(hi) = -E[(F(θ) / f(θ)) q(θ)]` for one agent, in the form
`E[t] = E[(x + F(x)/f(x)) q] - u(hi)`. -/
theorem single_expected_payment_high (D : TypeDensity) {S : Screening.DirectMechanism}
    (h : S.IsIC (Set.Icc D.lo D.hi)) :
    ∫ x, S.t x ∂D.measure = ∫ x, D.virtualCost x * S.q x ∂D.measure - S.payoff D.hi := by
  have := D.isProbabilityMeasure
  have hle := D.lo_lt_hi.le
  have hm := h.monotoneOn_q
  have hqm : AEStronglyMeasurable S.q D.measure := D.aestronglyMeasurable_of_monotoneOn hm
  have hqb : ∀ᵐ x ∂D.measure, ‖S.q x‖ ≤ |S.q D.lo| + |S.q D.hi| := by
    filter_upwards [ae_type_mem D] with x hx
    exact MWG.MechanismDesign.re_abs_le_of_mem ⟨hm (lo_mem D) hx hx.1, hm hx (hi_mem D) hx.2⟩
  have i1 : Integrable (fun x => D.virtualCost x * S.q x) D.measure :=
    (MWG.MechanismDesign.mss_integrable_virtualCost D).mul_bdd hqm hqb
  have i2 : Integrable (fun x => D.virtualValue x * S.q x) D.measure :=
    (MWG.MechanismDesign.mss_integrable_virtualValue D).mul_bdd hqm hqb
  have e1 : ∫ x, D.virtualCost x * S.q x ∂D.measure - ∫ x, D.virtualValue x * S.q x ∂D.measure =
      ∫ s in D.lo..D.hi, S.q s := by
    rw [← integral_sub i1 i2, D.integral_eq]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle] at hx
    have := (D.dens_pos x hx).ne'
    simp only [TypeDensity.virtualValue, TypeDensity.virtualCost]
    field_simp
    ring
  rw [single_expected_payment D h, h.payoff_eq (hi_mem D)]
  linarith

namespace DirectMechanism

variable {K : DirectMechanism ι} {D : ι → TypeDensity}

/-- **(3.4)** and **(3.5)** for one agent (Börgers, p. 40), without the assumption that the lowest
type's constraint binds:
`E[t_i] = E[ψ_i(θ_i) Q_i(θ_i)] - U_i(lo_i) = E[ψ_i(θ_i) q_i(θ)] - U_i(lo_i)` with the virtual
valuation `ψ_i(x) = x - (1 - F_i(x)) / f_i(x)`. -/
theorem expected_payment_virtualValue (hK : K.IsAdmissible D) (h : K.IsIC D) (i : ι) :
    ∫ θ, K.t θ i ∂prior D =
        ∫ x, (D i).virtualValue x * K.Q D i x ∂(D i).measure - K.U D i (D i).lo ∧
      ∫ θ, K.t θ i ∂prior D =
        ∫ θ, (D i).virtualValue (θ i) * K.q θ i ∂prior D - K.U D i (D i).lo := by
  have h1 : ∫ θ, K.t θ i ∂prior D =
      ∫ x, (D i).virtualValue x * K.Q D i x ∂(D i).measure - K.U D i (D i).lo := by
    rw [(integral_t_eq_interim hK i).2]
    exact single_expected_payment (D i) (h i)
  refine ⟨h1, ?_⟩
  rw [(hK.rule.integral_mul_eq_interim (MWG.MechanismDesign.mss_integrable_virtualValue (D i))).2.2]
  exact h1

/-- The expected payment in terms of the utility of the highest type:
`E[t_i] = E[(θ_i + F_i(θ_i) / f_i(θ_i)) q_i(θ)] - U_i(hi_i)`. This is the form for a seller in
bilateral trade. -/
theorem expected_payment_virtualCost (hK : K.IsAdmissible D) (h : K.IsIC D) (i : ι) :
    ∫ θ, K.t θ i ∂prior D =
        ∫ x, (D i).virtualCost x * K.Q D i x ∂(D i).measure - K.U D i (D i).hi ∧
      ∫ θ, K.t θ i ∂prior D =
        ∫ θ, (D i).virtualCost (θ i) * K.q θ i ∂prior D - K.U D i (D i).hi := by
  have h1 : ∫ θ, K.t θ i ∂prior D =
      ∫ x, (D i).virtualCost x * K.Q D i x ∂(D i).measure - K.U D i (D i).hi := by
    rw [(integral_t_eq_interim hK i).2]
    exact single_expected_payment_high (D i) (h i)
  refine ⟨h1, ?_⟩
  rw [(hK.rule.integral_mul_eq_interim (MWG.MechanismDesign.mss_integrable_virtualCost (D i))).2.2]
  exact h1

end DirectMechanism

omit [DecidableEq ι] in
/-- `ψ_i(θ_i) q_i(θ)` has an expectation. -/
theorem IsAdmissibleRule.integrable_virtualValue_mul {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : IsAdmissibleRule D q) (i : ι) :
    Integrable (fun θ => (D i).virtualValue (θ i) * q θ i) (prior D) := by
  classical
  exact (hq.integral_mul_eq_interim
    (MWG.MechanismDesign.mss_integrable_virtualValue (D i))).1

omit [DecidableEq ι] in
/-- `θ_i q_i(θ)` has an expectation. -/
theorem IsAdmissibleRule.integrable_type_mul {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : IsAdmissibleRule D q) (i : ι) : Integrable (fun θ => θ i * q θ i) (prior D) := by
  classical
  have := (D i).isProbabilityMeasure
  exact (hq.integral_mul_eq_interim (g := fun x => x)
    (Integrable.of_bound continuous_id.aestronglyMeasurable (|(D i).lo| + |(D i).hi|)
      ((ae_type_mem (D i)).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx))).1

namespace DirectMechanism

variable {K : DirectMechanism ι} {D : ι → TypeDensity}

/-- **(3.5)** (Börgers, p. 40), for every incentive compatible mechanism: expected revenue is the
expectation of `∑_i ψ_i(θ_i) q_i(θ)` minus the utilities of the lowest types. -/
theorem revenue_eq (hK : K.IsAdmissible D) (h : K.IsIC D) :
    K.revenue D = ∫ θ, ∑ i, (D i).virtualValue (θ i) * K.q θ i ∂prior D -
      ∑ i, K.U D i (D i).lo := by
  rw [revenue, integral_finsetSum _ fun i _ => hK.rule.integrable_virtualValue_mul i,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (expected_payment_virtualValue hK h i).2

end DirectMechanism

/-! ### Payments for a given rule -/

/-- The payment of type `z` of agent `i` that gives the lowest type the utility `u`; types outside
the interval are moved to its nearest point. -/
noncomputable def interimPayment (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) (i : ι)
    (z : ℝ) : ℝ :=
  Screening.DirectMechanism.extendIcc (D i).lo_lt_hi.le (fun x => x * interimAlloc D q i x -
    (∫ s in (D i).lo..x, interimAlloc D q i s) - u i) z

/-- The mechanism with the rule `q` in which every agent's payment depends on his own type only and
the lowest type of agent `i` has the utility `u i`. With `u = 0` these are the payments
`t_i(θ) = T_i(θ_i)` of (3.3) suggested on p. 41. -/
noncomputable def canonical (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) :
    DirectMechanism ι where
  q := q
  t θ i := interimPayment D q u i (θ i)

theorem interimPayment_of_mem {D : ι → TypeDensity} (q : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) {i : ι}
    {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    interimPayment D q u i z = z * interimAlloc D q i z -
      (∫ s in (D i).lo..z, interimAlloc D q i s) - u i :=
  Screening.DirectMechanism.extendIcc_of_mem _ _ hz

namespace IsAdmissibleRule

variable {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}

theorem integrableOn_interimAlloc (hq : IsAdmissibleRule D q) (i : ι) :
    IntegrableOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi) := by
  obtain ⟨B, hB⟩ := hq.interimAlloc_bounded i
  exact Integrable.of_bound (hq.measurable_interimAlloc i).aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Icc).mono fun z hz => hB z hz)

/-- The payments `interimPayment` are measurable and bounded. -/
theorem interimPayment_regular (hq : IsAdmissibleRule D q) (u : ι → ℝ) (i : ι) :
    Measurable (interimPayment D q u i) ∧ ∃ B, ∀ z, |interimPayment D q u i z| ≤ B := by
  have hle := (D i).lo_lt_hi.le
  have hc : ContinuousOn (fun x => ∫ s in (D i).lo..x, interimAlloc D q i s)
      (Set.Icc (D i).lo (D i).hi) := by
    have h1 := hq.integrableOn_interimAlloc i
    rw [← Set.uIcc_of_le hle] at h1 ⊢
    exact intervalIntegral.continuousOn_primitive_interval h1
  have hproj : Measurable fun z : ℝ => (Set.projIcc (D i).lo (D i).hi hle z : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).measurable
  constructor
  · have h2 : Continuous fun z : ℝ => ∫ s in (D i).lo..(Set.projIcc (D i).lo (D i).hi hle z : ℝ),
        interimAlloc D q i s :=
      hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun z => Subtype.coe_prop _
    exact ((hproj.mul ((hq.measurable_interimAlloc i).comp hproj)).sub h2.measurable).sub_const _
  · obtain ⟨B, hB⟩ := hq.interimAlloc_bounded i
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨(|(D i).lo| + |(D i).hi|) * B + C + |u i|, fun z => ?_⟩
    have hz := Subtype.coe_prop (Set.projIcc (D i).lo (D i).hi hle z)
    set x : ℝ := (Set.projIcc (D i).lo (D i).hi hle z : ℝ)
    change |x * interimAlloc D q i x - (∫ s in (D i).lo..x, interimAlloc D q i s) - u i| ≤ _
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ (hC x hz))) le_rfl)
    rw [abs_mul]
    exact mul_le_mul (MWG.MechanismDesign.re_abs_le_of_mem hz) (hB x hz) (abs_nonneg _)
      (by positivity)

/-- The mechanism `canonical D q u` is admissible. -/
theorem canonical_isAdmissible (hq : IsAdmissibleRule D q) (u : ι → ℝ) :
    (canonical D q u).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hm : ∀ i, Measurable fun θ : ι → ℝ => interimPayment D q u i (θ i) := fun i =>
    (hq.interimPayment_regular u i).1.comp (measurable_pi_apply i)
  refine ⟨hq, hm, fun i => ?_, fun i z hz => ?_⟩
  · obtain ⟨B, hB⟩ := (hq.interimPayment_regular u i).2
    exact Integrable.of_bound (hm i).aestronglyMeasurable B (Eventually.of_forall fun θ => hB _)
  · simp only [canonical, Function.update_self]
    exact integrable_const _

end IsAdmissibleRule

/-- The interim payments and utilities of `canonical D q u`. -/
theorem canonical_interim (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    (canonical D q u).T D i z = z * interimAlloc D q i z -
        (∫ s in (D i).lo..z, interimAlloc D q i s) - u i ∧
      (canonical D q u).U D i z = u i + ∫ s in (D i).lo..z, interimAlloc D q i s := by
  have := isProbabilityMeasure_prior D
  have h1 : (canonical D q u).T D i z = z * interimAlloc D q i z -
      (∫ s in (D i).lo..z, interimAlloc D q i s) - u i := by
    rw [← interimPayment_of_mem q u hz]
    simp [DirectMechanism.T, canonical]
  refine ⟨h1, ?_⟩
  rw [DirectMechanism.U, h1]
  change z * interimAlloc D q i z - _ = _
  ring

theorem canonical_U_lowest (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) (i : ι) :
    (canonical D q u).U D i (D i).lo = u i := by
  rw [(canonical_interim D q u i (lo_mem _)).2]; simp

/-- Börgers, pp. 38-39: for every rule with increasing `Q_i` and every choice of the lowest types'
utilities (or payments) there is a transfer scheme that makes the rule incentive compatible. -/
theorem canonical_isIC (D : ι → TypeDensity) {q : (ι → ℝ) → ι → ℝ}
    (hq : ∀ i, MonotoneOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi)) (u : ι → ℝ) :
    (canonical D q u).IsIC D := by
  refine DirectMechanism.isIC_iff_utility.2 fun i => ⟨hq i, fun x hx => ?_⟩
  rw [(canonical_interim D q u i hx).2, canonical_U_lowest]
  rfl

/-- With `u ≥ 0` and nonnegative interim allocations `canonical D q u` is individually rational. -/
theorem canonical_isIR {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ interimAlloc D q i z) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) : (canonical D q u).IsIR D := fun i x hx => by
  change 0 ≤ (canonical D q u).U D i x
  rw [(canonical_interim D q u i hx).2]
  exact add_nonneg (hu i) (intervalIntegral.integral_nonneg hx.1 fun s hs =>
    hq i s ⟨hs.1, hs.2.trans hx.2⟩)

namespace DirectMechanism

variable {K : DirectMechanism ι} {D : ι → TypeDensity}

/-- Every incentive compatible mechanism has the interim payments and utilities of the canonical
mechanism with the same rule and the same utilities of the lowest types. -/
theorem interim_eq_canonical (h : K.IsIC D) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    K.U D i x = (canonical D K.q fun j => K.U D j (D j).lo).U D i x ∧
      K.T D i x = (canonical D K.q fun j => K.U D j (D j).lo).T D i x := by
  have h1 : K.U D i x = (canonical D K.q fun j => K.U D j (D j).lo).U D i x := by
    rw [(canonical_interim D K.q _ i hx).2]
    exact lemma_3_3 h i x hx
  refine ⟨h1, ?_⟩
  have h2 : (canonical D K.q fun j => K.U D j (D j).lo).Q D i x = K.Q D i x := rfl
  rw [U, U, h2] at h1
  linarith

/-- **Lemma 3.4 for two mechanisms** (Börgers, pp. 37-38), the revenue equivalence theorem: two
incentive compatible mechanisms with the same interim allocations and the same interim payments of
the lowest types have the same interim payments of all types and the same expected revenue. -/
theorem revenue_equivalence {K' : DirectMechanism ι} (h : K.IsIC D) (h' : K'.IsIC D)
    (hQ : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.Q D i x = K'.Q D i x)
    (hT : ∀ i, K.T D i (D i).lo = K'.T D i (D i).lo) :
    (∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.T D i x = K'.T D i x) ∧
      (K.IsAdmissible D → K'.IsAdmissible D → K.revenue D = K'.revenue D) := by
  have h1 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.T D i x = K'.T D i x := fun i =>
    Screening.claim_2_2_same_payments (h i) (h' i) (hQ i) (hT i)
  refine ⟨h1, fun hK hK' => ?_⟩
  rw [revenue_eq_interim hK, revenue_eq_interim hK']
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_type_mem (D i)] with x hx using h1 i x hx

/-- Let `w i` be a type of agent `i` with the lowest utility. If no feasible mechanism with the same
rule raises more revenue, the type `w i` has utility zero. -/
theorem worst_type_binds (hK : K.IsAdmissible D) (h : K.IsIC D) (hIR : K.IsIR D)
    (hmax : ∀ K' : DirectMechanism ι, K'.q = K.q → K'.IsAdmissible D → K'.IsIC D → K'.IsIR D →
      K'.revenue D ≤ K.revenue D) {w : ι → ℝ} (hw : IsProfile D w)
    (hworst : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.U D i (w i) ≤ K.U D i x) :
    ∀ i, K.U D i (w i) = 0 := by
  set u : ι → ℝ := fun i => K.U D i (D i).lo - K.U D i (w i)
  have hU : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      (canonical D K.q u).U D i x = K.U D i x - K.U D i (w i) := fun i x hx => by
    rw [(canonical_interim D K.q u i hx).2, lemma_3_3 h i x hx]
    simp only [u, Q]
    ring
  have hA := hK.rule.canonical_isAdmissible u
  have hC : (canonical D K.q u).IsIC D := canonical_isIC D (fun i => lemma_3_1 h i) u
  have h1 := hmax (canonical D K.q u) rfl hA hC fun i x hx => by
    change 0 ≤ (canonical D K.q u).U D i x
    rw [hU i x hx]
    exact sub_nonneg.2 (hworst i x hx)
  rw [revenue_eq hA hC, revenue_eq hK h] at h1
  have h2 : ∑ i, (canonical D K.q u).U D i (D i).lo =
      ∑ i, K.U D i (D i).lo - ∑ i, K.U D i (w i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hU i _ (lo_mem _)
  have h3 : (canonical D K.q u).q = K.q := rfl
  rw [h2, h3] at h1
  have h4 : ∀ i ∈ Finset.univ, 0 ≤ K.U D i (w i) := fun i _ => hIR i _ (hw i)
  have h5 : ∑ i, K.U D i (w i) = 0 := le_antisymm (by linarith) (Finset.sum_nonneg h4)
  exact fun i => (Finset.sum_eq_zero_iff_of_nonneg h4).1 h5 i (Finset.mem_univ i)

/-- **Lemma 3.5** (Börgers, p. 39), in a form that holds for every class of mechanisms: if an
incentive compatible, individually rational mechanism with nonnegative interim allocations raises at
least as much revenue as all such mechanisms with the same rule, then
`T_i(lo_i) = lo_i Q_i(lo_i)` for every agent. -/
theorem lemma_3_5 (hK : K.IsAdmissible D) (h : K.IsIC D) (hIR : K.IsIR D)
    (hq : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.Q D i z)
    (hmax : ∀ K' : DirectMechanism ι, K'.q = K.q → K'.IsAdmissible D → K'.IsIC D → K'.IsIR D →
      K'.revenue D ≤ K.revenue D) (i : ι) :
    K.T D i (D i).lo = (D i).lo * K.Q D i (D i).lo := by
  have := worst_type_binds hK h hIR hmax (w := fun i => (D i).lo) (fun i => lo_mem _)
    (fun i x hx => U_lowest_le h (hq i) hx) i
  simp only [U] at this
  linarith

end DirectMechanism

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The auction that maximises expected revenue

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.4 (pp. 39-42).

* `IsFeasibleAuction D K`: the direct mechanism `K` sells one good (its allocations lie in the set
  `Δ` of the book), is incentive compatible and individually rational. `IsRevenueOptimal D K`: it
  maximises expected revenue among all such mechanisms.
* `winnerRule v`: the good goes to the agent with the highest value `v_i(θ_i)` if it is positive,
  and to nobody in a tie. `winnerRule_optimal`: when ties are null it maximises
  `E[∑ v_i(θ_i) q_i(θ)]`, and every other maximiser agrees with it almost surely. This serves
  revenue maximisation (`v_i = ψ_i`) and welfare maximisation (`v_i(x) = x`).
* `lemma_3_5_auction`, `equation_3_3`, `equation_3_4`, `equation_3_5`.
* `Assumption31`: every virtual valuation is strictly increasing on `[lo, hi]`. `IsRegular`: the
  same on `(lo, hi]` only, which is all that is needed for the characterisation.
* `proposition_3_4`: a mechanism with the rule (3.7) and the payments (3.3) maximises expected
  revenue. `proposition_3_4_exists`: there is such a mechanism. `proposition_3_4_iff`: a feasible
  mechanism is optimal iff its rule agrees with (3.7) almost surely and its interim payments are
  (3.3).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

/-! ### The rule that gives the good to the highest positive value -/

/-- No tie: the values `v_i(θ_i)` are different from zero and from each other. -/
def NoTie (v : ι → ℝ → ℝ) (θ : ι → ℝ) : Prop :=
  (∀ i, v i (θ i) ≠ 0) ∧ ∀ i j, i ≠ j → v i (θ i) ≠ v j (θ j)

open Classical in
/-- The good goes to agent `i` if `v_i(θ_i)` is positive and larger than the values of all other
agents; otherwise agent `i` does not get it. With `v_i = ψ_i` this is (3.7) (Börgers, p. 40). -/
noncomputable def winnerRule (v : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  if 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i) then 1 else 0

theorem winnerRule_eq_one {v : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} (h0 : 0 < v i (θ i))
    (h : ∀ j, j ≠ i → v j (θ j) < v i (θ i)) : winnerRule v θ i = 1 := by
  classical exact ite_eq_left_iff.2 fun h' => absurd ⟨h0, h⟩ h'

theorem winnerRule_eq_zero {v : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}
    (h : ¬(0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i))) : winnerRule v θ i = 0 := by
  classical exact ite_eq_right_iff.2 fun h' => absurd h' h

theorem winnerRule_congr {v w : ι → ℝ → ℝ} {θ : ι → ℝ} (h : ∀ j, v j (θ j) = w j (θ j)) :
    winnerRule v θ = winnerRule w θ := by
  funext i
  by_cases h' : 0 < w i (θ i) ∧ ∀ j, j ≠ i → w j (θ j) < w i (θ i)
  · rw [winnerRule_eq_one h'.1 h'.2, winnerRule_eq_one (by rw [h]; exact h'.1) fun j hj => by
      rw [h, h]; exact h'.2 j hj]
  · rw [winnerRule_eq_zero h', winnerRule_eq_zero (by simpa only [h] using h')]

variable [Fintype ι]

/-! ### Auctions -/

/-- A rule for the sale of one good: `q(θ) ∈ Δ` for every profile of types (Börgers, p. 34), with
measurable components. -/
structure IsSaleRule (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) : Prop where
  measurable : ∀ i, Measurable fun θ => q θ i
  alloc : ∀ θ, IsProfile D θ → q θ ∈ saleAlloc ι

theorem saleAlloc_mem {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (i : ι) : a i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ha.1 i, (Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)).trans ha.2⟩

theorem IsSaleRule.admissible {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ} (hq : IsSaleRule D q) :
    IsAdmissibleRule D q :=
  ⟨hq.measurable, fun i => ⟨1, fun θ hθ => by
    have := saleAlloc_mem (hq.alloc θ hθ) i
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩⟩⟩

/-- `∑_i v_i(θ_i) q_i(θ)` has an expectation. -/
theorem IsSaleRule.integrable_sum {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : IsSaleRule D q) {v : ι → ℝ → ℝ} (hv : ∀ i, Integrable (v i) (D i).measure) :
    Integrable (fun θ => ∑ i, v i (θ i) * q θ i) (prior D) := by
  classical
  exact integrable_finsetSum _ fun i _ => (hq.admissible.integral_mul_eq_interim (hv i)).1

variable [DecidableEq ι]

theorem IsSaleRule.interim_mem {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ} (hq : IsSaleRule D q)
    (i : ι) {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    interimAlloc D q i z ∈ Set.Icc (0 : ℝ) 1 :=
  hq.admissible.interimAlloc_mem (fun θ hθ => saleAlloc_mem (hq.alloc θ hθ) i) hz

/-- The mechanisms among which the seller chooses (Börgers, pp. 35, 39): direct mechanisms for the
sale of one good that are incentive compatible and individually rational. -/
structure IsFeasibleAuction (D : ι → TypeDensity) (K : DirectMechanism ι) : Prop where
  admissible : K.IsAdmissible D
  alloc : ∀ θ, IsProfile D θ → K.q θ ∈ saleAlloc ι
  ic : K.IsIC D
  ir : K.IsIR D

/-- The mechanism maximises expected revenue among all feasible auctions. -/
def IsRevenueOptimal (D : ι → TypeDensity) (K : DirectMechanism ι) : Prop :=
  IsFeasibleAuction D K ∧
    ∀ K' : DirectMechanism ι, IsFeasibleAuction D K' → K'.revenue D ≤ K.revenue D

namespace IsFeasibleAuction

variable {D : ι → TypeDensity} {K : DirectMechanism ι}

theorem saleRule (h : IsFeasibleAuction D K) : IsSaleRule D K.q :=
  ⟨h.admissible.rule.measurable, h.alloc⟩

theorem Q_mem (h : IsFeasibleAuction D K) (i : ι) {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    K.Q D i z ∈ Set.Icc (0 : ℝ) 1 := h.saleRule.interim_mem i hz

theorem U_lowest_nonneg (h : IsFeasibleAuction D K) (i : ι) : 0 ≤ K.U D i (D i).lo :=
  h.ir i _ (lo_mem _)

/-- The interim payments are at most (3.3), with equality for all types iff the lowest type has
utility zero. -/
theorem payment_le (h : IsFeasibleAuction D K) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    K.T D i x = x * K.Q D i x - (∫ s in (D i).lo..x, K.Q D i s) - K.U D i (D i).lo := by
  have := DirectMechanism.lemma_3_3 h.ic i x hx
  simp only [DirectMechanism.U] at this ⊢
  linarith

end IsFeasibleAuction

/-- A sale rule with increasing interim probabilities gives a feasible auction if the payments are
those of `canonical D q u` with `u ≥ 0`. -/
theorem canonical_isFeasibleAuction {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : IsSaleRule D q)
    (hm : ∀ i, MonotoneOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi)) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) : IsFeasibleAuction D (canonical D q u) :=
  ⟨hq.admissible.canonical_isAdmissible u, hq.alloc, canonical_isIC D hm u,
    canonical_isIR (fun i _ hz => (hq.interim_mem i hz).1) hu⟩

/-! ### Optimality of the rule `winnerRule` -/

omit [DecidableEq ι] in
theorem winnerRule_mem (v : ι → ℝ → ℝ) (θ : ι → ℝ) : winnerRule v θ ∈ saleAlloc ι := by
  refine ⟨fun i => by simp only [winnerRule]; split_ifs <;> norm_num, ?_⟩
  by_cases h : ∃ i, 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => winnerRule_eq_zero fun h' =>
      absurd (h'.2 i hj.symm) (hi.2 j hj).not_gt) (by simp), winnerRule_eq_one hi.1 hi.2]
  · push Not at h
    have h0 : ∀ i ∈ Finset.univ, winnerRule v θ i = 0 := fun i _ => winnerRule_eq_zero fun h' => by
      obtain ⟨j, hj, hj'⟩ := h i h'.1
      exact absurd (h'.2 j hj) hj'.not_gt
    rw [Finset.sum_eq_zero h0]
    exact zero_le_one

omit [Fintype ι] [DecidableEq ι] in
theorem winnerRule_measurable [Finite ι] {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i)) (i : ι) :
    Measurable fun θ : ι → ℝ => winnerRule v θ i := by
  have h1 : ∀ k, Measurable fun θ : ι → ℝ => v k (θ k) := fun k =>
    (hv k).comp (measurable_pi_apply k)
  have h2 : MeasurableSet {θ : ι → ℝ | 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i)} := by
    have h3 : {θ : ι → ℝ | ∀ j, j ≠ i → v j (θ j) < v i (θ i)} =
        ⋂ j, ⋂ (_ : j ≠ i), {θ : ι → ℝ | v j (θ j) < v i (θ i)} := by ext; simp
    have h4 : MeasurableSet {θ : ι → ℝ | ∀ j, j ≠ i → v j (θ j) < v i (θ i)} := by
      rw [h3]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (h1 j) (h1 i)
    exact (measurableSet_lt measurable_const (h1 i)).inter h4
  classical
  exact Measurable.ite h2 measurable_const measurable_const

omit [DecidableEq ι] in
theorem winnerRule_isSaleRule (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i)) :
    IsSaleRule D (winnerRule v) := ⟨winnerRule_measurable hv, fun θ _ => winnerRule_mem v θ⟩

omit [DecidableEq ι] in
/-- Without a tie `winnerRule v` maximises `∑ v_i(θ_i) a_i` over the allocations `a ∈ Δ`, and it is
the only maximiser. -/
theorem winnerRule_pointwise {v : ι → ℝ → ℝ} {θ : ι → ℝ} (hθ : NoTie v θ) {a : ι → ℝ}
    (ha : a ∈ saleAlloc ι) :
    ∑ i, v i (θ i) * a i ≤ ∑ i, v i (θ i) * winnerRule v θ i ∧
      (∑ i, v i (θ i) * a i = ∑ i, v i (θ i) * winnerRule v θ i → a = winnerRule v θ) := by
  classical
  set J : ι → ℝ := fun i => v i (θ i)
  have hnt : (∃ i, 0 < J i ∧ ∀ k ≠ i, J k < J i) ∨ ∀ i, J i < 0 := by
    by_cases h : ∃ i, 0 < J i
    · obtain ⟨i₀, hi₀⟩ := h
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i, hi⟩ := Finite.exists_max J
      exact Or.inl ⟨i, hi₀.trans_le (hi i₀), fun k hk => lt_of_le_of_ne (hi k) (hθ.2 k i hk)⟩
    · push Not at h
      exact Or.inr fun i => lt_of_le_of_ne (h i) (hθ.1 i)
  have hopt : MWG.MechanismDesign.PointwiseOptAlloc J (winnerRule v θ) := by
    refine MWG.MechanismDesign.eq_23_F_9_converse (winnerRule_mem v θ) (fun i => ⟨fun h =>
      winnerRule_eq_one h.1 h.2, fun h => winnerRule_eq_zero fun h' => ?_⟩) hnt
    rcases h with h | ⟨k, hk, hlt⟩
    · exact absurd h'.1 h.not_gt
    · exact absurd (h'.2 k hk) hlt.not_gt
  have h1 : ∑ i, a i * J i ≤ ∑ i, winnerRule v θ i * J i := hopt.2 a ha
  simp only [mul_comm (a _), mul_comm (winnerRule v θ _)] at h1
  refine ⟨h1, fun he => ?_⟩
  have hopt' : MWG.MechanismDesign.PointwiseOptAlloc J a := by
    refine ⟨ha, fun w' hw' => (hopt.2 w' hw').trans (le_of_eq ?_)⟩
    simp only [mul_comm (a _), mul_comm (winnerRule v θ _)]
    exact he.symm
  funext i
  have h2 := MWG.MechanismDesign.eq_23_F_9 hopt' i
  by_cases hw : 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i)
  · rw [winnerRule_eq_one hw.1 hw.2]
    exact h2.1 hw
  · rw [winnerRule_eq_zero hw]
    refine h2.2 ?_
    by_cases h0 : 0 < v i (θ i)
    · have : ∃ k, k ≠ i ∧ v i (θ i) ≤ v k (θ k) := by
        by_contra hc
        push Not at hc
        exact hw ⟨h0, hc⟩
      obtain ⟨k, hk, hle⟩ := this
      exact Or.inr ⟨k, hk, lt_of_le_of_ne hle (hθ.2 i k hk.symm)⟩
    · exact Or.inl (lt_of_le_of_ne (not_lt.1 h0) (hθ.1 i))

omit [DecidableEq ι] in
/-- Ties have probability zero if no value `v_i(θ_i)` has an atom. -/
theorem noTie_ae (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i))
    (hlev : ∀ i c, (D i).measure {x | v i x = c} = 0) : ∀ᵐ θ ∂prior D, NoTie v θ := by
  classical
  have h1 : ∀ᵐ θ ∂prior D, ∀ i, v i (θ i) ≠ 0 := ae_all_iff.2 fun i =>
    ae_prior_of_ae D (p := fun x => v i x ≠ 0) (ae_iff.2 (by simpa using hlev i 0))
  have h2 : ∀ᵐ θ ∂prior D, ∀ i j, i ≠ j → v i (θ i) ≠ v j (θ j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have := ae_notMem_of_sections D i (S := {θ | v i (θ i) = v j (θ j)})
      (measurableSet_eq_fun ((hv i).comp (measurable_pi_apply i))
        ((hv j).comp (measurable_pi_apply j))) (Eventually.of_forall fun y => ?_)
    · filter_upwards [this] with θ hθ _ using hθ
    · simpa [Function.update_of_ne (Ne.symm hij)] using hlev i (v j (y j))
  filter_upwards [h1, h2] with θ h h' using ⟨h, h'⟩

omit [Fintype ι] [DecidableEq ι] in
theorem level_null_of_strictMonoOn {D : TypeDensity} {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioc D.lo D.hi)) (c : ℝ) : D.measure {x | f x = c} = 0 := by
  have h1 : {x | f x = c} ⊆
      ({x | f x = c} ∩ Set.Ioc D.lo D.hi) ∪ ({D.lo} ∪ (Set.Icc D.lo D.hi)ᶜ) := by
    intro x hx
    by_cases h : x ∈ Set.Icc D.lo D.hi
    · rcases h.1.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inl ⟨hx, h', h.2⟩
    · exact Or.inr (Or.inr h)
  have h2 : ({x | f x = c} ∩ Set.Ioc D.lo D.hi).Subsingleton := fun x hx y hy =>
    hf.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  refine measure_mono_null h1 (measure_union_null ?_
    (measure_union_null (D.measure_singleton _) D.measure_compl_Icc))
  rcases h2.eq_empty_or_singleton with h | ⟨x, h⟩
  · rw [h, measure_empty]
  · rw [h, D.measure_singleton]

omit [DecidableEq ι] in
/-- When ties are null, `winnerRule v` maximises `E[∑ v_i(θ_i) q_i(θ)]` over all sale rules, and a
sale rule attains the maximum iff it agrees with `winnerRule v` almost surely. -/
theorem winnerRule_optimal (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i))
    (hvi : ∀ i, Integrable (v i) (D i).measure) (hnt : ∀ᵐ θ ∂prior D, NoTie v θ)
    {q : (ι → ℝ) → ι → ℝ} (hq : IsSaleRule D q) :
    ∫ θ, ∑ i, v i (θ i) * q θ i ∂prior D ≤ ∫ θ, ∑ i, v i (θ i) * winnerRule v θ i ∂prior D ∧
      (∫ θ, ∑ i, v i (θ i) * q θ i ∂prior D = ∫ θ, ∑ i, v i (θ i) * winnerRule v θ i ∂prior D ↔
        ∀ᵐ θ ∂prior D, q θ = winnerRule v θ) := by
  have i1 := hq.integrable_sum hvi
  have i2 : Integrable (fun θ => ∑ i, v i (θ i) * winnerRule v θ i) (prior D) :=
    (winnerRule_isSaleRule D hv).integrable_sum hvi
  have hle : ∀ᵐ θ ∂prior D, ∑ i, v i (θ i) * q θ i ≤ ∑ i, v i (θ i) * winnerRule v θ i := by
    filter_upwards [hnt, ae_isProfile D] with θ h h' using
      (winnerRule_pointwise h (hq.alloc θ h')).1
  refine ⟨integral_mono_ae i1 i2 hle, ?_⟩
  rw [integral_eq_iff_of_ae_le i1 i2 hle]
  constructor
  · intro h
    filter_upwards [h, hnt, ae_isProfile D] with θ h1 h2 h3 using
      (winnerRule_pointwise h2 (hq.alloc θ h3)).2 h1
  · intro h
    filter_upwards [h] with θ h1
    simp only [h1]

/-- The interim probabilities of `winnerRule v` are increasing if positive values `v_i` do not fall
when the type rises. -/
theorem winnerRule_monotoneOn (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i))
    {i : ι} (hi : ∀ a ∈ Set.Icc (D i).lo (D i).hi, ∀ b ∈ Set.Icc (D i).lo (D i).hi, a ≤ b →
      0 < v i a → v i a ≤ v i b) :
    MonotoneOn (interimAlloc D (winnerRule v) i) (Set.Icc (D i).lo (D i).hi) := by
  refine (winnerRule_isSaleRule D hv).admissible.monotoneOn_interimAlloc
    fun y _ a ha b hb hab => ?_
  change winnerRule v _ i ≤ winnerRule v _ i
  by_cases h : 0 < v i (Function.update y i a i) ∧
      ∀ j, j ≠ i → v j (Function.update y i a j) < v i (Function.update y i a i)
  · rw [Function.update_self] at h
    have h1 := hi a ha b hb hab h.1
    rw [winnerRule_eq_one (θ := Function.update y i b) (by rw [Function.update_self]; linarith)
      fun j hj => ?_]
    · exact (saleAlloc_mem (winnerRule_mem v _) i).2
    · have h2 := h.2 j hj
      rw [Function.update_of_ne hj] at h2
      rw [Function.update_self, Function.update_of_ne hj]
      exact h2.trans_le h1
  · rw [winnerRule_eq_zero h]
    exact (winnerRule_mem v _).1 i

/-! ### Lemma 3.5 and the formulas (3.3)-(3.5) -/

variable {D : ι → TypeDensity} {K : DirectMechanism ι}

/-- **Lemma 3.5** (Börgers, p. 39) for auctions: if a feasible auction maximises expected revenue,
then `T_i(lo_i) = lo_i Q_i(lo_i)` for every buyer. -/
theorem lemma_3_5_auction (h : IsRevenueOptimal D K) (i : ι) :
    K.T D i (D i).lo = (D i).lo * K.Q D i (D i).lo :=
  DirectMechanism.lemma_3_5 h.1.admissible h.1.ic h.1.ir (fun i _ hz => (h.1.Q_mem i hz).1)
    (fun K' he hA hC hR => h.2 K' ⟨hA, fun θ hθ => he ▸ h.1.alloc θ hθ, hC, hR⟩) i

/-- **(3.3)** (Börgers, p. 39): in an optimal auction `T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i(x) dx`, the
integral being over `[lo_i, θ_i]`. -/
theorem equation_3_3 (h : IsRevenueOptimal D K) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  rw [h.1.payment_le i hx, DirectMechanism.U, lemma_3_5_auction h i]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **(3.6)** (Börgers, p. 40): the virtual valuation `ψ(x) = x - (1 - F(x)) / f(x)`. -/
theorem equation_3_6 (D : TypeDensity) (x : ℝ) :
    D.virtualValue x = x - (1 - D.cdf x) / D.dens x := rfl

/-- **(3.4)** (Börgers, p. 40): if the lowest type of buyer `i` has utility zero, the expected
revenue from buyer `i` is `∫ Q_i(θ_i) (θ_i - (1 - F_i(θ_i)) / f_i(θ_i)) f_i(θ_i) dθ_i`. -/
theorem equation_3_4 (hK : IsFeasibleAuction D K) {i : ι} (h0 : K.U D i (D i).lo = 0) :
    ∫ θ, K.t θ i ∂prior D = ∫ x in (D i).lo..(D i).hi,
      K.Q D i x * (x - (1 - (D i).cdf x) / (D i).dens x) * (D i).dens x := by
  rw [(DirectMechanism.expected_payment_virtualValue hK.admissible hK.ic i).1, h0, sub_zero,
    (D i).integral_eq]
  simp only [TypeDensity.virtualValue, mul_comm (K.Q D i _)]

/-- **(3.5)** (Börgers, p. 40): if the lowest types have utility zero, expected revenue is
`∑_i E[Q_i(θ_i) ψ_i(θ_i)] = ∑_i E[q_i(θ) ψ_i(θ_i)]`. -/
theorem equation_3_5 (hK : IsFeasibleAuction D K) (h0 : ∀ i, K.U D i (D i).lo = 0) :
    K.revenue D = ∑ i, ∫ x, K.Q D i x * (D i).virtualValue x ∂(D i).measure ∧
      K.revenue D = ∑ i, ∫ θ, K.q θ i * (D i).virtualValue (θ i) ∂prior D := by
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_
  · have := (DirectMechanism.expected_payment_virtualValue hK.admissible hK.ic i).1
    rw [h0, sub_zero] at this
    simpa only [mul_comm (K.Q D i _)] using this
  · have := (DirectMechanism.expected_payment_virtualValue hK.admissible hK.ic i).2
    rw [h0, sub_zero] at this
    simpa only [mul_comm (K.q _ i)] using this

/-! ### Assumption 3.1 and Proposition 3.4 -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Assumption 3.1** (Börgers, p. 41): for every buyer the virtual valuation is strictly
increasing on `[lo, hi]`. -/
def Assumption31 (D : ι → TypeDensity) : Prop :=
  ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)

omit [Fintype ι] [DecidableEq ι] in
/-- Assumption 3.1 without a condition on the lowest type, whose density can be changed without
changing the distribution. Example 3.2 satisfies this condition, but not Assumption 3.1. -/
def IsRegular (D : ι → TypeDensity) : Prop :=
  ∀ i, StrictMonoOn (D i).virtualValue (Set.Ioc (D i).lo (D i).hi)

omit [Fintype ι] [DecidableEq ι] in
theorem Assumption31.isRegular {D : ι → TypeDensity} (h : Assumption31 D) : IsRegular D :=
  fun i => (h i).mono Set.Ioc_subset_Icc_self

omit [Fintype ι] [DecidableEq ι] in
/-- **(3.7)** (Börgers, p. 40): the good goes to buyer `i` if `ψ_i(θ_i) > 0` and
`ψ_i(θ_i) > ψ_j(θ_j)` for all `j ≠ i`. -/
noncomputable def revenueRule (D : ι → TypeDensity) : (ι → ℝ) → ι → ℝ :=
  winnerRule fun i => (D i).virtualValue

omit [DecidableEq ι] in
theorem revenueRule_isSaleRule (D : ι → TypeDensity) : IsSaleRule D (revenueRule D) :=
  winnerRule_isSaleRule D fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)

omit [DecidableEq ι] in
/-- Börgers, p. 40: a tie `ψ_i(θ_i) = ψ_j(θ_j)` has probability zero, and so has
`ψ_i(θ_i) = 0`. -/
theorem claim_3_2_ties_null (hD : IsRegular D) :
    ∀ᵐ θ ∂prior D, NoTie (fun i => (D i).virtualValue) θ :=
  noTie_ae D (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    fun i => level_null_of_strictMonoOn (hD i)

/-- Börgers, p. 41: under Assumption 3.1 the rule (3.7) has increasing `Q_i`. -/
theorem claim_3_2_monotone (hD : Assumption31 D) (i : ι) :
    MonotoneOn (interimAlloc D (revenueRule D) i) (Set.Icc (D i).lo (D i).hi) :=
  winnerRule_monotoneOn D (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    fun _ ha _ hb hab _ => (hD i).monotoneOn ha hb hab

/-- Upper bound: no feasible auction raises more than `E[∑_i ψ_i(θ_i) q*_i(θ)]` with the rule (3.7);
the bound is attained iff the rule agrees with (3.7) almost surely and the lowest types have utility
zero. -/
theorem revenue_bound (hD : IsRegular D) (hK : IsFeasibleAuction D K) :
    K.revenue D ≤ ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ∧
      (K.revenue D = ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ↔
        (∀ᵐ θ ∂prior D, K.q θ = revenueRule D θ) ∧ ∀ i, K.U D i (D i).lo = 0) := by
  have h1 := winnerRule_optimal D
    (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    (fun i => MWG.MechanismDesign.mss_integrable_virtualValue (D i)) (claim_3_2_ties_null hD)
    hK.saleRule
  have h2 := DirectMechanism.revenue_eq hK.admissible hK.ic
  have h3 : 0 ≤ ∑ i, K.U D i (D i).lo := Finset.sum_nonneg fun i _ => hK.U_lowest_nonneg i
  change _ ≤ ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ∧
    (_ = ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ↔ _) at h1
  refine ⟨by linarith [h1.1], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h4 : ∑ i, K.U D i (D i).lo = 0 := by linarith [h1.1]
    refine ⟨h1.2.1 (by linarith), fun i => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hK.U_lowest_nonneg i).1 h4 i
      (Finset.mem_univ i)
  · rw [h2, Finset.sum_eq_zero fun i _ => h.2 i, sub_zero]
    exact h1.2.2 h.1

/-- The virtual valuation, set to zero at the lowest type. -/
noncomputable def trimmedVirtual (D : ι → TypeDensity) (i : ι) (x : ℝ) : ℝ :=
  (Set.Ioi (D i).lo).indicator (D i).virtualValue x

/-- **Proposition 3.4**, existence: a feasible auction attains the bound of `revenue_bound`. Its
rule is (3.7), except that a buyer with the lowest type never wins. -/
theorem proposition_3_4_exists (hD : IsRegular D) :
    ∃ K : DirectMechanism ι, IsRevenueOptimal D K ∧
      K.revenue D = ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D := by
  have hv : ∀ i, Measurable (trimmedVirtual D i) := fun i =>
    (MWG.MechanismDesign.mss_measurable_virtualValue (D i)).indicator measurableSet_Ioi
  have hf : IsFeasibleAuction D (canonical D (winnerRule (trimmedVirtual D)) 0) := by
    refine canonical_isFeasibleAuction (winnerRule_isSaleRule D hv) (fun i => ?_) fun i => le_rfl
    refine winnerRule_monotoneOn D hv fun a ha b hb hab h0 => ?_
    rcases ha.1.eq_or_lt with h | h
    · simp [trimmedVirtual, ← h] at h0
    · simp only [trimmedVirtual, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_mem (Set.mem_Ioi.2 (h.trans_le hab))]
      exact (hD i).monotoneOn ⟨h, ha.2⟩ ⟨h.trans_le hab, hb.2⟩ hab
  have he : (canonical D (winnerRule (trimmedVirtual D)) 0).revenue D =
      ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D := by
    refine (revenue_bound hD hf).2.2 ⟨?_, fun i => canonical_U_lowest D _ _ i⟩
    have h1 : ∀ᵐ θ ∂prior D, ∀ i, (D i).lo < θ i := by
      have h2 : ∀ᵐ θ ∂prior D, ∀ i, θ i ≠ (D i).lo := ae_all_iff.2 fun i =>
        ae_type_ne D i measurable_const fun _ _ => rfl
      filter_upwards [h2, ae_isProfile D] with θ h h' i
      exact lt_of_le_of_ne (h' i).1 (h i).symm
    filter_upwards [h1] with θ hθ
    have h3 : ∀ j, trimmedVirtual D j (θ j) = (D j).virtualValue (θ j) := fun j =>
      Set.indicator_of_mem (Set.mem_Ioi.2 (hθ j)) _
    exact winnerRule_congr h3
  exact ⟨_, ⟨hf, fun K' hK' => he ▸ (revenue_bound hD hK').1⟩, he⟩

/-- **Proposition 3.4** (Börgers, p. 41), characterisation. If the virtual valuations are strictly
increasing on `(lo, hi]`, a feasible auction maximises expected revenue among all feasible auctions
iff (i) its rule agrees with (3.7) outside a set of probability zero and (ii) its interim payments
are `T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i(x) dx` for all types. -/
theorem proposition_3_4_iff (hD : IsRegular D) (hK : IsFeasibleAuction D K) :
    IsRevenueOptimal D K ↔ (∀ᵐ θ ∂prior D, K.q θ = revenueRule D θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
        K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  obtain ⟨K₀, h0, he⟩ := proposition_3_4_exists hD
  have hb := revenue_bound hD hK
  constructor
  · intro h
    exact ⟨(hb.2.1 (le_antisymm hb.1 (he ▸ h.2 K₀ h0.1))).1, fun i x hx => equation_3_3 h i hx⟩
  · rintro ⟨h1, h2⟩
    have h3 := hb.2.2 ⟨h1, fun i => by
      rw [DirectMechanism.U, h2 i _ (lo_mem _)]; simp⟩
    exact ⟨hK, fun K' hK' => h3 ▸ (revenue_bound hD hK').1⟩

/-- A direct mechanism with a sale rule, increasing `Q_i` and the payments (3.3) is feasible. -/
theorem isFeasibleAuction_of_payments (hA : K.IsAdmissible D)
    (hs : ∀ θ, IsProfile D θ → K.q θ ∈ saleAlloc ι)
    (hm : ∀ i, MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi))
    (hT : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s) : IsFeasibleAuction D K := by
  have h0 : ∀ i, K.T D i (D i).lo = (D i).lo * K.Q D i (D i).lo := fun i => by
    rw [hT i _ (lo_mem _)]; simp
  have hq : IsSaleRule D K.q := ⟨hA.rule.measurable, hs⟩
  have hic : K.IsIC D := DirectMechanism.proposition_3_2.2 fun i => ⟨hm i, fun x hx => by
    rw [hT i x hx, h0 i]; ring⟩
  exact ⟨hA, hs, hic, (DirectMechanism.proposition_3_3 hic fun i _ hz =>
    (hq.interim_mem i hz).1).2 fun i => (h0 i).le⟩

/-- **Proposition 3.4 (Myerson, 1981)** (Börgers, p. 41), as printed. Under Assumption 3.1 every
direct mechanism with (i) the rule (3.7) at all profiles of types and (ii) the interim payments
`T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i(x) dx` is incentive compatible and individually rational and
maximises expected revenue among all incentive compatible and individually rational mechanisms. -/
theorem proposition_3_4 (hD : Assumption31 D) (hA : K.IsAdmissible D)
    (hi : ∀ θ, IsProfile D θ → K.q θ = revenueRule D θ)
    (hii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s) : IsRevenueOptimal D K := by
  have hQ : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, interimAlloc D (revenueRule D) i x =
      K.Q D i x := fun i x hx => integral_congr_ae (by
    filter_upwards [ae_isProfile_update D hx] with y hy using by rw [hi _ hy])
  have hK : IsFeasibleAuction D K := isFeasibleAuction_of_payments hA
    (fun θ hθ => by rw [hi θ hθ]; exact winnerRule_mem _ θ)
    (fun i => (claim_3_2_monotone hD i).congr (hQ i)) hii
  exact (proposition_3_4_iff hD.isRegular hK).2 ⟨(ae_isProfile D).mono hi, hii⟩

/-- Börgers, p. 41: transfers for Proposition 3.4 can be found by setting `t_i(θ) = T_i(θ_i)`. -/
theorem claim_3_2_transfers (hD : Assumption31 D) :
    IsRevenueOptimal D (canonical D (revenueRule D) 0) ∧
      ∀ θ, IsProfile D θ → ∀ i, (canonical D (revenueRule D) 0).t θ i =
        (canonical D (revenueRule D) 0).T D i (θ i) := by
  have h1 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, (canonical D (revenueRule D) 0).T D i x =
      x * interimAlloc D (revenueRule D) i x -
        ∫ s in (D i).lo..x, interimAlloc D (revenueRule D) i s := fun i x hx => by
    rw [(canonical_interim D _ _ i hx).1]; simp
  refine ⟨proposition_3_4 hD ((revenueRule_isSaleRule D).admissible.canonical_isAdmissible 0)
    (fun _ _ => rfl) h1, fun θ hθ i => ?_⟩
  rw [h1 i _ (hθ i)]
  change interimPayment D (revenueRule D) 0 i (θ i) = _
  rw [interimPayment_of_mem _ _ (hθ i)]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Börgers, p. 41: with symmetric buyers `ψ_i(θ_i) > ψ_j(θ_j)` iff `θ_i > θ_j`, so that the optimal
auction gives the good, if it is sold, to the buyer with the highest value. -/
theorem claim_3_2_symmetric {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {θ : ι → ℝ}
    (hθ : IsProfile (fun _ => D₀) θ) (i j : ι) :
    (D₀.virtualValue (θ j) < D₀.virtualValue (θ i) ↔ θ j < θ i) ∧
      (revenueRule (fun _ => D₀) θ i = 1 ↔
        0 < D₀.virtualValue (θ i) ∧ ∀ k, k ≠ i → θ k < θ i) := by
  have h : ∀ k, D₀.virtualValue (θ k) < D₀.virtualValue (θ i) ↔ θ k < θ i := fun k =>
    hD.lt_iff_lt (hθ k) (hθ i)
  refine ⟨h j, ?_⟩
  simp only [← h]
  by_cases h' : 0 < D₀.virtualValue (θ i) ∧
      ∀ k, k ≠ i → D₀.virtualValue (θ k) < D₀.virtualValue (θ i)
  · exact ⟨fun _ => h', fun _ => winnerRule_eq_one h'.1 h'.2⟩
  · refine ⟨fun h1 => ?_, fun h1 => absurd h1 h'⟩
    rw [revenueRule, winnerRule_eq_zero h'] at h1
    exact absurd h1 zero_ne_one

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The auction that maximises expected welfare

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.5 (pp. 42-43).

* `DirectMechanism.welfare D K`: the expectation of (3.8), `∑_i q_i(θ) θ_i`; `IsWelfareOptimal D K`:
  the feasible auction `K` maximises it among all feasible auctions.
* `welfareRule`: the good goes to the buyer whose value exceeds the values of all others.
* `proposition_3_5`: a feasible auction maximises welfare iff its rule agrees with `welfareRule`
  almost surely; the inequality (ii) of the book holds in every feasible auction.
  `proposition_3_5_sufficient` is the "if" part as printed.
* `proposition_3_5_printed_false`: the "only if" part for all `θ` is false. With two buyers whose
  values are uniform on `[0, 1]`, giving the good to buyer 1 when the values are equal is optimal
  too.

No regularity assumption is used.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

open Classical in
/-- Part (i) of Proposition 3.5 (Börgers, p. 42): buyer `i` gets the good iff `θ_i > θ_j` for all
`j ≠ i`. -/
noncomputable def welfareRule (θ : ι → ℝ) (i : ι) : ℝ := if ∀ j, j ≠ i → θ j < θ i then 1 else 0

theorem welfareRule_eq_one {θ : ι → ℝ} {i : ι} (h : ∀ j, j ≠ i → θ j < θ i) :
    welfareRule θ i = 1 := by
  classical exact ite_eq_left_iff.2 fun h' => absurd h h'

theorem welfareRule_eq_zero {θ : ι → ℝ} {i : ι} (h : ¬∀ j, j ≠ i → θ j < θ i) :
    welfareRule θ i = 0 := by
  classical exact ite_eq_right_iff.2 fun h' => absurd h' h

theorem welfareRule_nonneg (θ : ι → ℝ) (i : ι) : 0 ≤ welfareRule θ i := by
  by_cases h : ∀ j, j ≠ i → θ j < θ i
  · rw [welfareRule_eq_one h]; exact zero_le_one
  · rw [welfareRule_eq_zero h]

/-- If the values are nonnegative and there are at least two buyers, or if all values are positive,
`welfareRule` is `winnerRule` with `v_i(x) = x`. -/
theorem welfareRule_eq_winnerRule {θ : ι → ℝ}
    (h : ∀ i, (∀ j, j ≠ i → θ j < θ i) → 0 < θ i) :
    welfareRule θ = winnerRule (fun _ x => x) θ := by
  funext i
  by_cases h' : ∀ j, j ≠ i → θ j < θ i
  · rw [welfareRule_eq_one h', winnerRule_eq_one (h i h') h']
  · rw [welfareRule_eq_zero h', winnerRule_eq_zero fun h'' => h' h''.2]

variable [Fintype ι]

/-- Expected welfare, the expectation of **(3.8)** (Börgers, p. 42), `∑_i q_i(θ) θ_i`. -/
noncomputable def DirectMechanism.welfare (D : ι → TypeDensity) (K : DirectMechanism ι) : ℝ :=
  ∫ θ, ∑ i, θ i * K.q θ i ∂prior D

variable [DecidableEq ι]

/-- The mechanism maximises expected welfare among all feasible auctions. -/
def IsWelfareOptimal (D : ι → TypeDensity) (K : DirectMechanism ι) : Prop :=
  IsFeasibleAuction D K ∧
    ∀ K' : DirectMechanism ι, IsFeasibleAuction D K' → K'.welfare D ≤ K.welfare D

variable {D : ι → TypeDensity} {K : DirectMechanism ι}

omit [DecidableEq ι] in
/-- Almost surely all values are positive and different. -/
theorem ae_pos_noTie (h0 : ∀ i, 0 ≤ (D i).lo) :
    ∀ᵐ θ ∂prior D, (∀ i, 0 < θ i) ∧ NoTie (fun _ x => x) θ := by
  have h1 : ∀ᵐ θ ∂prior D, NoTie (fun _ x => x) θ :=
    noTie_ae D (fun _ => measurable_id) fun i c => by simpa using (D i).measure_singleton c
  filter_upwards [h1, ae_isProfile D] with θ h h' using
    ⟨fun i => lt_of_le_of_ne ((h0 i).trans (h' i).1) (h.1 i).symm, h⟩

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_id_type (D : TypeDensity) : Integrable (fun x : ℝ => x) D.measure := by
  have := D.isProbabilityMeasure
  exact Integrable.of_bound continuous_id.aestronglyMeasurable (|D.lo| + |D.hi|)
    ((ae_type_mem D).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)

omit [DecidableEq ι] in
/-- Among all sale rules `welfareRule` maximises expected welfare; a rule attains the maximum iff
it agrees with it almost surely. -/
theorem welfare_bound (h0 : ∀ i, 0 ≤ (D i).lo) (hK : IsSaleRule D K.q) :
    K.welfare D ≤ ∫ θ, ∑ i, θ i * welfareRule θ i ∂prior D ∧
      (K.welfare D = ∫ θ, ∑ i, θ i * welfareRule θ i ∂prior D ↔
        ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) := by
  have hae := ae_pos_noTie h0
  have h1 := winnerRule_optimal D (v := fun _ x => x) (fun _ => measurable_id)
    (fun i => integrable_id_type (D i)) (hae.mono fun _ h => h.2) hK
  have h2 : ∀ᵐ θ ∂prior D, welfareRule θ = winnerRule (fun _ x => x) θ :=
    hae.mono fun _ h => welfareRule_eq_winnerRule fun i _ => h.1 i
  have h3 : ∫ θ, ∑ i, θ i * welfareRule θ i ∂prior D =
      ∫ θ, ∑ i, θ i * winnerRule (fun _ x => x) θ i ∂prior D := integral_congr_ae (by
    filter_upwards [h2] with θ h
    simp only [h])
  rw [h3]
  refine ⟨h1.1, h1.2.trans ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    filter_upwards [h, h2] with θ a b <;> rw [a, b]

omit [DecidableEq ι] in
theorem welfareRule_isSaleRule [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) :
    IsSaleRule D welfareRule := by
  constructor
  · intro i
    have h2 : MeasurableSet {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i} := by
      have : {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i} =
          ⋂ j, ⋂ (_ : j ≠ i), {θ : ι → ℝ | θ j < θ i} := by
        ext; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    classical
    exact Measurable.ite h2 measurable_const measurable_const
  · intro θ hθ
    have : welfareRule θ = winnerRule (fun _ x => x) θ := welfareRule_eq_winnerRule fun i h => by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ((h0 j).trans (hθ j).1).trans_lt (h j hj)
    rw [this]
    exact winnerRule_mem _ θ

/-- Börgers, p. 42: giving the good to the buyer with the highest value makes the `Q_i`
increasing. -/
theorem claim_3_2_welfare_monotone [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) (i : ι) :
    MonotoneOn (interimAlloc D welfareRule i) (Set.Icc (D i).lo (D i).hi) := by
  refine (welfareRule_isSaleRule h0).admissible.monotoneOn_interimAlloc fun y _ a _ b _ hab => ?_
  change welfareRule _ i ≤ welfareRule _ i
  by_cases h : ∀ j, j ≠ i → Function.update y i a j < Function.update y i a i
  · have h' : ∀ j, j ≠ i → Function.update y i b j < Function.update y i b i := fun j hj => by
      have := h j hj
      rw [Function.update_of_ne hj, Function.update_self] at this ⊢
      exact this.trans_le hab
    rw [welfareRule_eq_one h, welfareRule_eq_one h']
  · rw [welfareRule_eq_zero h]
    exact welfareRule_nonneg _ i

/-- There is a feasible auction with the rule `welfareRule`, and it maximises welfare. -/
theorem proposition_3_5_exists [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) :
    IsWelfareOptimal D (canonical D welfareRule 0) :=
  ⟨canonical_isFeasibleAuction (welfareRule_isSaleRule h0) (claim_3_2_welfare_monotone h0)
    fun _ => le_rfl, fun _ hK' => (welfare_bound h0 hK'.saleRule).1⟩

/-- Börgers, p. 43: the welfare-maximising mechanism always sells the good, almost surely. -/
theorem claim_3_2_welfare_sells [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo)
    (hK : IsWelfareOptimal D K) : ∀ᵐ θ ∂prior D, ∑ i, K.q θ i = 1 := by
  have hq := (welfare_bound h0 hK.1.saleRule).2.1
    (le_antisymm (welfare_bound h0 hK.1.saleRule).1 (hK.2 _ (proposition_3_5_exists h0).1))
  filter_upwards [hq, ae_pos_noTie h0] with θ h1 h2
  obtain ⟨i, hi⟩ := Finite.exists_max θ
  have h3 : ∀ j, j ≠ i → θ j < θ i := fun j hj => lt_of_le_of_ne (hi j) (h2.2.2 j i hj)
  rw [h1, Finset.sum_eq_single i (fun j _ hj => welfareRule_eq_zero fun h =>
    absurd (h i hj.symm) (h3 j hj).not_gt) (by simp), welfareRule_eq_one h3]

/-- **Proposition 3.5** (Börgers, p. 42), corrected. Let there be at least two buyers with
nonnegative values. A feasible auction maximises expected welfare among all feasible auctions iff
(i) its rule gives the good to the buyer with the highest value, outside a set of probability zero.
Part (ii) of the book, `T_i(θ_i) ≤ θ_i Q_i(θ_i) - ∫ Q_i(x) dx`, holds in every feasible auction. -/
theorem proposition_3_5 [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) (hK : IsFeasibleAuction D K) :
    (IsWelfareOptimal D K ↔ ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
        K.T D i x ≤ x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  have hb := welfare_bound h0 hK.saleRule
  refine ⟨⟨fun h => hb.2.1 (le_antisymm hb.1 (h.2 _ (proposition_3_5_exists h0).1)), fun h =>
    ⟨hK, fun K' hK' => (welfare_bound h0 hK'.saleRule).1.trans (hb.2.2 h).ge⟩⟩, fun i x hx => ?_⟩
  rw [hK.payment_le i hx]
  linarith [hK.U_lowest_nonneg i]

/-- **Proposition 3.5**, the "if" part as printed (Börgers, p. 42): an incentive compatible
mechanism that satisfies (i) and (ii) for all types is individually rational and maximises expected
welfare. -/
theorem proposition_3_5_sufficient [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo)
    (hA : K.IsAdmissible D) (hIC : K.IsIC D)
    (hi : ∀ θ, IsProfile D θ → K.q θ = welfareRule θ)
    (hii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x ≤ x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s) : IsWelfareOptimal D K := by
  have hs : ∀ θ, IsProfile D θ → K.q θ ∈ saleAlloc ι := fun θ hθ => by
    rw [hi θ hθ]; exact (welfareRule_isSaleRule h0).alloc θ hθ
  have hq : IsSaleRule D K.q := ⟨hA.rule.measurable, hs⟩
  have hK : IsFeasibleAuction D K := ⟨hA, hs, hIC,
    (DirectMechanism.proposition_3_3 hIC fun i _ hz => (hq.interim_mem i hz).1).2 fun i => by
      simpa using hii i _ (lo_mem _)⟩
  exact (proposition_3_5 h0 hK).1.2 ((ae_isProfile D).mono hi)

/-! ### The printed "only if" part -/

/-- Two buyers with values uniform on `[0, 1]` (Example 3.1). -/
noncomputable def twoUniform : Fin 2 → TypeDensity := fun _ => MWG.MechanismDesign.uniform01

theorem twoUniform_profile {θ : Fin 2 → ℝ} :
    IsProfile twoUniform θ ↔ ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The good goes to the buyer with the higher value, and to buyer `0` if the values are equal. -/
noncomputable def tieToFirst (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (if θ 1 ≤ θ 0 then 1 else 0) else (if θ 1 ≤ θ 0 then 0 else 1)

/-- **Proposition 3.5 as printed is false** (Börgers, p. 42). With two buyers whose values are
uniform on `[0, 1]`, there is a feasible auction that maximises expected welfare but gives the good
to the first buyer at the profile `(1/2, 1/2)`, where (i) requires that nobody gets it. -/
theorem proposition_3_5_printed_false : ∃ K : DirectMechanism (Fin 2),
    IsWelfareOptimal twoUniform K ∧ ∃ θ, IsProfile twoUniform θ ∧ K.q θ 0 = 1 ∧
      welfareRule θ 0 = 0 := by
  have h0 : ∀ i, 0 ≤ (twoUniform i).lo := fun _ => le_rfl
  have hs : MeasurableSet {θ : Fin 2 → ℝ | θ 1 ≤ θ 0} :=
    measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  have hq : IsSaleRule twoUniform tieToFirst := by
    refine ⟨fun i => ?_, fun θ _ => ⟨fun i => ?_, ?_⟩⟩
    · by_cases hi : i = 0 <;> simp only [tieToFirst, hi, ↓reduceIte]
      · exact Measurable.ite hs measurable_const measurable_const
      · exact Measurable.ite hs measurable_const measurable_const
    · simp only [tieToFirst]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_two]
      simp only [tieToFirst]
      split_ifs <;> simp_all
  have hm : ∀ i, MonotoneOn (interimAlloc twoUniform tieToFirst i)
      (Set.Icc (twoUniform i).lo (twoUniform i).hi) := by
    intro i
    refine hq.admissible.monotoneOn_interimAlloc fun y _ a _ b _ hab => ?_
    fin_cases i
    · simp only [tieToFirst, Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero,
        not_false_eq_true, Function.update_of_ne, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [tieToFirst, Fin.mk_one, Function.update_self, ne_eq, zero_ne_one,
        not_false_eq_true, Function.update_of_ne, one_ne_zero, ↓reduceIte]
      split_ifs <;> linarith
  have hK := canonical_isFeasibleAuction (u := 0) hq hm fun _ => le_rfl
  refine ⟨canonical twoUniform tieToFirst 0, (proposition_3_5 h0 hK).1.2 ?_, fun _ => 1 / 2,
    twoUniform_profile.2 fun _ => by constructor <;> norm_num, by simp [canonical, tieToFirst], ?_⟩
  · filter_upwards [ae_pos_noTie h0] with θ hθ
    have h1 := hθ.2.2 0 1 (by decide)
    change tieToFirst θ = _
    funext i
    fin_cases i
    · rcases lt_or_gt_of_ne h1 with h | h
      · rw [Fin.zero_eta, welfareRule_eq_zero fun h' => absurd (h' 1 (by decide)) h.not_gt]
        simp [tieToFirst, h.not_ge]
      · rw [Fin.zero_eta, welfareRule_eq_one fun j hj => by
          rw [Fin.eq_one_of_ne_zero j hj]; exact h]
        simp [tieToFirst, h.le]
    · rcases lt_or_gt_of_ne h1 with h | h
      · rw [Fin.mk_one, welfareRule_eq_one fun j hj => by
          have : j = 0 := by fin_cases j <;> simp_all
          rw [this]; exact h]
        simp [tieToFirst, h.not_ge]
      · rw [Fin.mk_one, welfareRule_eq_zero fun h' => absurd (h' 0 (by decide)) h.not_gt]
        simp [tieToFirst, h.le]
  · exact welfareRule_eq_zero fun h => lt_irrefl _ (h 1 (by decide))

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Standard auctions as indirect mechanisms; the second-price auction

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2 (pp. 37-38, 41-43).

* The auctions are the `Format`s of the project on Krishna, Chapter 2: the highest bid wins if it
  reaches the reserve price `r`, ties are broken with equal probabilities.
  `auctionMechanism A β` is the direct mechanism that bids `β_i(θ_i)` for the buyers.
  `isIC_of_isEquilibrium`: if the bids form a Bayesian Nash equilibrium, it is incentive compatible.
* `rivalsCdf D i z = ∏_{j ≠ i} F_j(z)`: the probability that all rivals of buyer `i` have types
  below `z`; it is the interim probability of winning if the highest type wins
  (`interimAlloc_welfareRule`).
* `reserveRule s`: the highest type wins if it is at least `s`. `winProb_eq_reserveRule`: increasing
  bids lead to this rule.
* `IsReserveType D₀ r`: the virtual valuation is negative below `r` and positive above `r`, so that
  `r` is the book's `ψ⁻¹(0)` (`isReserveType_of_zero`); it always exists when `ψ` is strictly
  increasing (`exists_isReserveType`).
* `secondPrice_isEquilibrium`, `secondPrice_isFeasible`, `claim_3_2_second_price_revenue` (optimal
  for symmetric buyers with the reserve price `ψ⁻¹(0)`), `claim_3_2_second_price_welfare` (without a
  reserve price it maximises welfare, for all distributions).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc ofFormat)
open Krishna.PrivateValues (Format winProb secondPrice firstPrice highestRival)

variable {ι : Type*} [Fintype ι]

/-! ### Direct mechanisms from auctions -/

/-- The direct mechanism that makes the bids `β_i(θ_i)` in the auction `A` for the buyers. -/
noncomputable def auctionMechanism (A : Format ι) (β : ι → ℝ → ℝ) : DirectMechanism ι where
  q θ i := winProb A.reserve (fun j => β j (θ j)) i
  t θ i := A.payment (fun j => β j (θ j)) i

theorem winProb_mem_saleAlloc (r : ℝ) (b : ι → ℝ) : winProb r b ∈ saleAlloc ι := by
  refine ⟨Krishna.PrivateValues.winProb_nonneg r b, ?_⟩
  by_cases h : ∃ i, r ≤ b i
  · exact (Krishna.PrivateValues.sum_winProb h).le
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => Krishna.PrivateValues.winProb_eq_zero_of_forall_lt h i]
    exact zero_le_one

theorem auctionMechanism_isSaleRule (D : ι → TypeDensity) (A : Format ι) {β : ι → ℝ → ℝ}
    (hβ : ∀ i, Measurable (β i)) : IsSaleRule D (auctionMechanism A β).q :=
  ⟨fun i => (Krishna.PrivateValues.measurable_winProb _ i).comp
    (measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j)),
    fun _ _ => winProb_mem_saleAlloc _ _⟩

variable [DecidableEq ι]

/-- The direct mechanism of an auction is admissible if the payment of a buyer of a possible type
is bounded, whatever the others do. -/
theorem auctionMechanism_isAdmissible {D : ι → TypeDensity} {A : Format ι} (hA : A.IsMeasurable)
    {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i)) {B : ℝ}
    (hB : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ b : ι → ℝ, b i = β i x → |A.payment b i| ≤ B) :
    (auctionMechanism A β).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hm : ∀ i, Measurable fun θ => (auctionMechanism A β).t θ i := fun i =>
    (hA.payment i).comp (measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j))
  refine ⟨(auctionMechanism_isSaleRule D A hβ).admissible, hm, fun i => ?_, fun i z hz => ?_⟩
  · refine Integrable.of_bound (hm i).aestronglyMeasurable B ?_
    filter_upwards [ae_isProfile D] with θ hθ using hB i _ (hθ i) _ rfl
  · refine Integrable.of_bound ((hm i).comp ((measurable_replace i).comp
      measurable_prodMk_left)).aestronglyMeasurable B (Eventually.of_forall fun y => ?_)
    exact hB i z hz _ (by simp)

/-- The expected payoff of the bid `β_i(z)` in the auction is that of the report `z` in the direct
mechanism. -/
theorem auctionMechanism_expectedUtility (D : ι → TypeDensity) (A : Format ι) (β : ι → ℝ → ℝ)
    (i : ι) (x z : ℝ) : (auctionMechanism A β).expectedUtility D i x z =
      (ofFormat A).interimPayoff (env D) β i x (β i z) := by
  rw [← Krishna.MechanismDesign.Mechanism.direct_interimPayoff]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [mul_comm x]
  rfl

/-- If the bids `β` form a Bayesian Nash equilibrium of the auction, the direct mechanism that makes
these bids is incentive compatible. -/
theorem isIC_of_isEquilibrium {D : ι → TypeDensity} {A : Format ι} {β : ι → ℝ → ℝ}
    (hA : (auctionMechanism A β).IsAdmissible D)
    (h : (ofFormat A).IsEquilibrium (env D) β) : (auctionMechanism A β).IsIC D := by
  refine (DirectMechanism.isIC_iff_equilibrium hA).2 fun i x hx z _ => ?_
  rw [auctionMechanism_expectedUtility, auctionMechanism_expectedUtility]
  exact h i x hx _

/-- The interim utilities in the direct mechanism are the equilibrium payoffs. -/
theorem auctionMechanism_U {D : ι → TypeDensity} {A : Format ι} {β : ι → ℝ → ℝ}
    (hA : (auctionMechanism A β).IsAdmissible D) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) : (auctionMechanism A β).U D i x =
      (ofFormat A).interimPayoff (env D) β i x (β i x) := by
  rw [← auctionMechanism_expectedUtility, DirectMechanism.expectedUtility_eq hA x hx]
  rfl

/-! ### The probability that the highest type wins -/

omit [Fintype ι] [DecidableEq ι] in
theorem measureReal_Iio (D : TypeDensity) (z : ℝ) : D.measure.real (Set.Iio z) = D.cdf z := by
  have := D.isProbabilityMeasure
  rcases lt_or_ge z D.lo with h | h
  · have h1 : Set.Iio z ⊆ (Set.Icc D.lo D.hi)ᶜ := fun x hx hx' =>
      absurd hx'.1 (lt_trans hx h).not_ge
    rw [MWG.MechanismDesign.mss_cdf_of_le D h.le, measureReal_def,
      measure_mono_null h1 D.measure_compl_Icc]
    rfl
  rcases le_or_gt z D.hi with h' | h'
  · rw [measureReal_congr (Iio_ae_eq_Iic' (D.measure_singleton z)), D.measureReal_Iic ⟨h, h'⟩]
  · have h1 : (Set.Iio z)ᶜ ⊆ (Set.Icc D.lo D.hi)ᶜ := fun x hx hx' =>
      hx (lt_of_le_of_lt hx'.2 h')
    rw [MWG.MechanismDesign.mss_cdf_of_ge D h'.le, measureReal_def,
      (prob_compl_eq_zero_iff measurableSet_Iio).1 (measure_mono_null h1 D.measure_compl_Icc)]
    rfl

/-- The product of the distribution functions of the rivals of buyer `i`. -/
noncomputable def rivalsCdf (D : ι → TypeDensity) (i : ι) (z : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (D j).cdf z

theorem rivalsCdf_symmetric (D₀ : TypeDensity) (i : ι) (z : ℝ) :
    rivalsCdf (fun _ => D₀) i z = D₀.cdf z ^ (Fintype.card ι - 1) := by
  simp [rivalsCdf]

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_rivals [Finite ι] (i : ι) (z : ℝ) :
    MeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → y j < z} := by
  have : {y : ι → ℝ | ∀ j, j ≠ i → y j < z} = ⋂ j, ⋂ (_ : j ≠ i), {y : ι → ℝ | y j < z} := by
    ext; simp
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) measurable_const

/-- The probability that all rivals of buyer `i` have types below `z` is `∏_{j ≠ i} F_j(z)`. -/
theorem prior_rivals (D : ι → TypeDensity) (i : ι) (z : ℝ) :
    (prior D).real {y | ∀ j, j ≠ i → y j < z} = rivalsCdf D i z := by
  have := fun j => (D j).isProbabilityMeasure
  have h1 : {y : ι → ℝ | ∀ j, j ≠ i → y j < z} =
      Set.univ.pi fun j => if j = i then Set.univ else Set.Iio z := by
    ext y
    simp only [Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases h : j = i <;> simp [h]
  rw [h1, measureReal_def, prior, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  exact measureReal_Iio (D j) z

omit [Fintype ι] in
theorem welfareRule_update (y : ι → ℝ) (i : ι) (z : ℝ) :
    welfareRule (Function.update y i z) i =
      {y : ι → ℝ | ∀ j, j ≠ i → y j < z}.indicator (fun _ => (1 : ℝ)) y := by
  by_cases h : ∀ j, j ≠ i → y j < z
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → y j < z} from h),
      welfareRule_eq_one fun j hj => by
        rw [Function.update_of_ne hj, Function.update_self]; exact h j hj]
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → y j < z} from h),
      welfareRule_eq_zero fun h' => h fun j hj => by
        have := h' j hj
        rwa [Function.update_of_ne hj, Function.update_self] at this]

/-- If the highest type wins, type `z` of buyer `i` wins with probability `∏_{j ≠ i} F_j(z)`. -/
theorem interimAlloc_welfareRule (D : ι → TypeDensity) (i : ι) (z : ℝ) :
    interimAlloc D welfareRule i z = rivalsCdf D i z := by
  simp only [interimAlloc, welfareRule_update]
  rw [integral_indicator_const _ (measurableSet_rivals i z), prior_rivals, smul_eq_mul, mul_one]

theorem rivalsCdf_mem (D : ι → TypeDensity) (i : ι) (z : ℝ) :
    rivalsCdf D i z ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_prior D
  rw [← prior_rivals]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem rivalsCdf_mono (D : ι → TypeDensity) (i : ι) : Monotone (rivalsCdf D i) := by
  have := isProbabilityMeasure_prior D
  intro a b hab
  rw [← prior_rivals, ← prior_rivals]
  exact measureReal_mono fun y hy j hj => (hy j hj).trans_le hab

theorem rivalsCdf_continuous (D : ι → TypeDensity) (i : ι) : Continuous (rivalsCdf D i) :=
  continuous_finsetProd _ fun j _ => (D j).continuous_cdf

/-- With at least two buyers the lowest type never has the highest value. -/
theorem rivalsCdf_lowest [Nontrivial ι] (D₀ : TypeDensity) (i : ι) :
    rivalsCdf (fun _ => D₀) i D₀.lo = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    (MWG.MechanismDesign.mss_cdf_of_le D₀ le_rfl)

/-! ### Increasing bids -/

omit [Fintype ι] [DecidableEq ι] in
/-- The highest type wins, provided that it is at least `s`. -/
noncomputable def reserveRule (s : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  if s ≤ θ i then welfareRule θ i else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The bids `β` separate the types in `S`: a type bids at least the reserve price `r` iff it is at
least `s`, and among these types higher types bid more. -/
structure Separates (β : ℝ → ℝ) (S : Set ℝ) (r s : ℝ) : Prop where
  enter : ∀ x ∈ S, r ≤ β x ↔ s ≤ x
  mono : ∀ x ∈ S, ∀ y ∈ S, s ≤ x → x < y → β x < β y

omit [DecidableEq ι] in
/-- With bids that separate the types the highest type wins, if it is at least `s`. -/
theorem winProb_eq_reserveRule {β : ℝ → ℝ} {S : Set ℝ} {r s : ℝ} (hβ : Separates β S r s)
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ S) (hne : ∀ i j, i ≠ j → θ i ≠ θ j) (i : ι) :
    winProb r (fun j => β (θ j)) i = reserveRule s θ i := by
  by_cases hs : s ≤ θ i
  · simp only [reserveRule, hs, ↓reduceIte]
    by_cases h : ∀ j, j ≠ i → θ j < θ i
    · rw [welfareRule_eq_one h]
      refine Krishna.PrivateValues.winProb_of_forall_lt ((hβ.enter _ (hθ i)).2 hs) fun j hj => ?_
      rcases le_or_gt s (θ j) with h' | h'
      · exact hβ.mono _ (hθ j) _ (hθ i) h' (h j hj)
      · have h1 : β (θ j) < r := not_le.1 fun h2 => h'.not_ge ((hβ.enter _ (hθ j)).1 h2)
        exact h1.trans_le ((hβ.enter _ (hθ i)).2 hs)
    · rw [welfareRule_eq_zero h]
      push Not at h
      obtain ⟨j, hj, hle⟩ := h
      exact Krishna.PrivateValues.winProb_of_lt (j := j)
        (hβ.mono _ (hθ i) _ (hθ j) hs (lt_of_le_of_ne hle (hne i j hj.symm)))
  · simp only [reserveRule, hs, ↓reduceIte]
    exact Krishna.PrivateValues.winProb_of_lt_reserve
      (not_le.1 fun h2 => hs ((hβ.enter _ (hθ i)).1 h2))

omit [DecidableEq ι] in
theorem ae_types_ne (D : ι → TypeDensity) : ∀ᵐ θ ∂prior D, ∀ i j, i ≠ j → θ i ≠ θ j :=
  (noTie_ae D (v := fun _ x => x) (fun _ => measurable_id) fun i c => by
    simpa using (D i).measure_singleton c).mono fun _ h => h.2

/-- For a given type of buyer `i` ties have probability zero. -/
theorem ae_update_ne (D : ι → TypeDensity) (i : ι) (z : ℝ) : ∀ᵐ y ∂prior D,
    ∀ j k, j ≠ k → Function.update y i z j ≠ Function.update y i z k := by
  have h1 : ∀ᵐ y ∂prior D, ∀ j, y j ≠ z := ae_all_iff.2 fun j =>
    ae_type_ne D j measurable_const fun _ _ => rfl
  filter_upwards [h1, ae_types_ne D] with y hy hy' j k hjk
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_of_ne hjk.symm]
    exact (hy k).symm
  · by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Function.update_of_ne hj]
      exact hy j
    · rw [Function.update_of_ne hj, Function.update_of_ne hk]
      exact hy' j k hjk

/-- The probability of winning with the bid `β(z)` against rivals who bid `β`. -/
theorem interim_winProb {D₀ : TypeDensity} {β : ℝ → ℝ} {r s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) r s) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc D₀.lo D₀.hi) :
    ∫ y, winProb r (Function.update (fun j => β (y j)) i (β z)) i ∂prior (fun _ : ι => D₀) =
      if s ≤ z then rivalsCdf (fun _ => D₀) i z else 0 := by
  have h1 : ∀ᵐ y ∂prior (fun _ : ι => D₀),
      winProb r (Function.update (fun j => β (y j)) i (β z)) i =
        if s ≤ z then welfareRule (Function.update y i z) i else 0 := by
    filter_upwards [ae_update_ne (fun _ : ι => D₀) i z,
      ae_isProfile_update (fun _ : ι => D₀) (i := i) hz] with y h2 h3
    rw [← Krishna.MechanismDesign.Mechanism.play_update (fun _ => β) y i z,
      winProb_eq_reserveRule hβ h3 h2 i, reserveRule, Function.update_self]
  rw [integral_congr_ae h1]
  split_ifs
  · exact interimAlloc_welfareRule _ i z
  · simp

/-- `Q_i(z)` in the direct mechanism of an auction in which symmetric buyers use bids that separate
the types. -/
theorem auctionMechanism_Q {D₀ : TypeDensity} {A : Format ι} {β : ℝ → ℝ} {s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) A.reserve s) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc D₀.lo D₀.hi) : (auctionMechanism A fun _ => β).Q (fun _ => D₀) i z =
      if s ≤ z then D₀.cdf z ^ (Fintype.card ι - 1) else 0 := by
  rw [← rivalsCdf_symmetric D₀ i z, ← interim_winProb hβ i hz]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact congrArg (fun b => winProb A.reserve b i)
    (Krishna.MechanismDesign.Mechanism.play_update (fun _ => β) y i z)

/-- If a direct mechanism with increasing `Q_i` gives the good to the highest type almost surely,
then `Q_i = ∏_{j ≠ i} F_j` inside the interval of types, with `≤` at the lowest type and `≥` at the
highest type. -/
theorem Q_eq_rivalsCdf {D : ι → TypeDensity} {K : DirectMechanism ι} (hK : K.IsAdmissible D)
    (hm : ∀ i, MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi))
    (hq : ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    (x < (D i).hi → K.Q D i x ≤ rivalsCdf D i x) ∧
      ((D i).lo < x → rivalsCdf D i x ≤ K.Q D i x) := by
  have hw : Measurable fun θ : ι → ℝ => welfareRule θ i := by
    have h1 : (fun θ : ι → ℝ => welfareRule θ i) = {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i}.indicator
        fun _ => (1 : ℝ) := by
      funext θ
      by_cases h : ∀ j, j ≠ i → θ j < θ i
      · rw [welfareRule_eq_one h, Set.indicator_of_mem (by exact h)]
      · rw [welfareRule_eq_zero h, Set.indicator_of_notMem (by exact h)]
    have h2 : {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i} =
        ⋂ j, ⋂ (_ : j ≠ i), {θ : ι → ℝ | θ j < θ i} := by ext; simp
    rw [h1, h2]
    exact measurable_const.indicator (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
  have hae : ∀ᵐ z ∂(D i).measure, K.Q D i z = rivalsCdf D i z := by
    filter_upwards [interimAlloc_ae_eq (hK.rule.measurable i) hw
      (hq.mono fun θ h => congrFun h i)] with z hz
    exact hz.trans (interimAlloc_welfareRule D i z)
  -- in every interval of types there is a type at which the two functions agree
  have hex : ∀ a b, (D i).lo ≤ a → a < b → b ≤ (D i).hi → ∃ z ∈ Set.Ioo a b,
      K.Q D i z = rivalsCdf D i z := fun a b h1 h2 h3 => by
    by_contra hc
    push Not at hc
    exact ((D i).measure_Ioo_pos h1 h2 h3).ne' (measure_mono_null (fun z hz => hc z hz) hae)
  have hc := (rivalsCdf_continuous D i).tendsto x
  constructor
  · intro h
    by_contra hlt
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h).1
      (mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (not_le.1 hlt))))
    obtain ⟨z, hz, he⟩ := hex x (min b (D i).hi) hx.1 (lt_min hb h) (min_le_right _ _)
    have h1 : rivalsCdf D i z < K.Q D i x := hb' ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have h2 := hm i hx ⟨hx.1.trans hz.1.le, hz.2.le.trans (min_le_right _ _)⟩ hz.1.le
    exact absurd (he ▸ h2) h1.not_ge
  · intro h
    by_contra hlt
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1
      (mem_nhdsWithin_of_mem_nhds (hc.eventually (lt_mem_nhds (not_le.1 hlt))))
    obtain ⟨z, hz, he⟩ := hex (max b (D i).lo) x (le_max_right _ _) (max_lt hb h) hx.2
    have h1 : K.Q D i x < rivalsCdf D i z := hb' ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
    have h2 := hm i ⟨(le_max_right _ _).trans hz.1.le, hz.2.le.trans hx.2⟩ hx hz.2.le
    exact absurd (he ▸ h2) h1.not_ge

/-- In a feasible auction in which the highest type wins almost surely, `Q_i = ∏_{j ≠ i} F_j` at all
types of buyer `i`, if his lowest type never and his highest type always has the highest value. -/
theorem Q_eq_rivalsCdf_all {D : ι → TypeDensity} {K : DirectMechanism ι}
    (hK : IsFeasibleAuction D K) (hq : ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) {i : ι}
    (hlo : rivalsCdf D i (D i).lo = 0) (hhi : rivalsCdf D i (D i).hi = 1) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) : K.Q D i x = rivalsCdf D i x := by
  have h := Q_eq_rivalsCdf hK.admissible (DirectMechanism.lemma_3_1 hK.ic) hq i hx
  have h1 := hK.Q_mem i hx
  refine le_antisymm ?_ ?_
  · rcases hx.2.eq_or_lt with h2 | h2
    · rw [h2] at h1 ⊢; rw [hhi]; exact h1.2
    · exact h.1 h2
  · rcases hx.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1 ⊢; rw [hlo]; exact h1.1
    · exact h.2 h2

omit [DecidableEq ι] in
/-- An auction in which symmetric buyers use bids that separate the types gives the good to the
highest type that is at least `s`, almost surely. -/
theorem auctionMechanism_ae_eq {D₀ : TypeDensity} {A : Format ι} {β : ℝ → ℝ} {s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) A.reserve s) :
    ∀ᵐ θ ∂prior (fun _ : ι => D₀), (auctionMechanism A fun _ => β).q θ = reserveRule s θ := by
  filter_upwards [ae_types_ne (fun _ : ι => D₀), ae_isProfile (fun _ : ι => D₀)] with θ h1 h2
  funext i
  exact winProb_eq_reserveRule hβ h2 h1 i

/-! ### The reserve price `ψ⁻¹(0)` -/

omit [Fintype ι] [DecidableEq ι] in
/-- `r` separates the types with a negative from those with a positive virtual valuation. If `ψ` has
a zero, `r` is the book's `ψ⁻¹(0)`. The density need not be continuous, and then `ψ` may jump over
zero. -/
structure IsReserveType (D₀ : TypeDensity) (r : ℝ) : Prop where
  mem : r ∈ Set.Icc D₀.lo D₀.hi
  below : ∀ x ∈ Set.Icc D₀.lo D₀.hi, x < r → D₀.virtualValue x < 0
  above : ∀ x ∈ Set.Icc D₀.lo D₀.hi, r < x → 0 < D₀.virtualValue x

omit [Fintype ι] [DecidableEq ι] in
/-- With a strictly increasing virtual valuation `ψ⁻¹(0)` is a reserve type. -/
theorem isReserveType_of_zero {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ}
    (hr : r ∈ Set.Icc D₀.lo D₀.hi) (h0 : D₀.virtualValue r = 0) : IsReserveType D₀ r :=
  ⟨hr, fun _ hx h => h0 ▸ hD hx hr h, fun _ hx h => h0 ▸ hD hr hx h⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A reserve type exists whenever `ψ` is strictly increasing and the highest type is positive. -/
theorem exists_isReserveType {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) (h0 : 0 < D₀.hi) :
    ∃ r, IsReserveType D₀ r := by
  set A := {x | x ∈ Set.Icc D₀.lo D₀.hi ∧ 0 ≤ D₀.virtualValue x}
  have hhi : D₀.hi ∈ A := by
    refine ⟨hi_mem D₀, ?_⟩
    rw [TypeDensity.virtualValue, MWG.MechanismDesign.mss_cdf_of_ge D₀ le_rfl]
    simpa using h0.le
  have hb : BddBelow A := ⟨D₀.lo, fun x hx => hx.1.1⟩
  have hmem : sInf A ∈ Set.Icc D₀.lo D₀.hi :=
    ⟨le_csInf ⟨_, hhi⟩ fun x hx => hx.1.1, csInf_le hb hhi⟩
  refine ⟨sInf A, hmem, fun x hx h => ?_, fun x hx h => ?_⟩
  · by_contra hc
    exact absurd (csInf_le hb ⟨hx, not_lt.1 hc⟩) h.not_ge
  · obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨_, hhi⟩ h
    exact hy.2.trans_lt (hD hy.1 hx hyx)

omit [DecidableEq ι] in
/-- With symmetric buyers and a reserve type `r` the rule (3.7) is `reserveRule r` almost surely. -/
theorem reserveRule_ae_eq {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ} (hr : IsReserveType D₀ r) :
    ∀ᵐ θ ∂prior (fun _ : ι => D₀), reserveRule r θ = revenueRule (fun _ => D₀) θ := by
  classical
  have h1 : ∀ᵐ θ ∂prior (fun _ : ι => D₀), ∀ i, θ i ≠ r := ae_all_iff.2 fun i =>
    ae_type_ne _ i measurable_const fun _ _ => rfl
  filter_upwards [h1, ae_isProfile (fun _ : ι => D₀)] with θ h2 h3
  funext i
  have h4 := (claim_3_2_symmetric hD h3 i i).2
  by_cases h : 0 < D₀.virtualValue (θ i) ∧ ∀ k, k ≠ i → θ k < θ i
  · have h5 : r ≤ θ i := by
      by_contra hc
      exact absurd h.1 (hr.below _ (h3 i) (not_le.1 hc)).not_gt
    rw [h4.2 h, reserveRule, welfareRule_eq_one h.2]
    simp [h5]
  · have h6 : revenueRule (fun _ : ι => D₀) θ i = 0 := winnerRule_eq_zero fun h' =>
      h (h4.1 (winnerRule_eq_one h'.1 h'.2))
    rw [h6, reserveRule]
    split_ifs with h7
    · refine welfareRule_eq_zero fun h8 => h ⟨hr.above _ (h3 i) ?_, h8⟩
      exact lt_of_le_of_ne h7 (h2 i).symm
    · rfl

/-- An auction for symmetric buyers whose direct mechanism is feasible, gives the good to the
highest type if it is at least the reserve type `r`, and leaves the lowest types utility zero
maximises expected revenue. -/
theorem isRevenueOptimal_of_reserveRule {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ} (hr : IsReserveType D₀ r)
    {K : DirectMechanism ι} (hK : IsFeasibleAuction (fun _ => D₀) K)
    (hq : ∀ᵐ θ ∂prior (fun _ : ι => D₀), K.q θ = reserveRule r θ)
    (h0 : ∀ i, K.U (fun _ => D₀) i D₀.lo = 0) : IsRevenueOptimal (fun _ => D₀) K := by
  have hA : Assumption31 fun _ : ι => D₀ := fun _ => hD
  refine (proposition_3_4_iff hA.isRegular hK).2 ⟨?_, fun i x hx => ?_⟩
  · filter_upwards [hq, reserveRule_ae_eq hD hr] with θ a b using a.trans b
  · rw [hK.payment_le i hx, h0 i, sub_zero]

/-! ### The second-price auction -/

omit [Fintype ι] [DecidableEq ι] in
theorem separates_id (S : Set ℝ) (r : ℝ) : Separates (fun x => x) S r r :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩

theorem secondPrice_payment_bound [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) :
    |(secondPrice ι r).payment b i| ≤ |r| + |b i| := by
  rw [Krishna.PrivateValues.secondPrice_payment]
  by_cases h : i ∈ Krishna.PrivateValues.winners r b
  · have h1 := Krishna.PrivateValues.reserve_le_of_mem_winners h
    have h2 := Krishna.PrivateValues.highestRival_le_of_mem_winners h
    have h3 : |max r (highestRival b i)| ≤ |r| + |b i| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le r, le_max_left r (highestRival b i), abs_nonneg (b i)],
        (max_le h1 h2).trans (by linarith [le_abs_self (b i), abs_nonneg r])⟩
    rw [abs_mul, abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg r b i)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Krishna.PrivateValues.winProb_le_one r b i)).trans h3
  · rw [Krishna.PrivateValues.winProb_of_notMem h, zero_mul, abs_zero]
    positivity

/-- The truthful second-price auction, seen as a direct mechanism, is admissible. -/
theorem secondPrice_isAdmissible [Nontrivial ι] (D : ι → TypeDensity) (r : ℝ) :
    (auctionMechanism (secondPrice ι r) fun _ x => x).IsAdmissible D := by
  refine auctionMechanism_isAdmissible (Krishna.PrivateValues.secondPrice_isMeasurable r)
    (fun _ => measurable_id) (B := |r| + ∑ j, (|(D j).lo| + |(D j).hi|)) fun i x hx b hb => ?_
  refine (secondPrice_payment_bound r b i).trans (add_le_add le_rfl ?_)
  rw [hb]
  refine (MWG.MechanismDesign.re_abs_le_of_mem hx).trans ?_
  exact Finset.single_le_sum (f := fun j => |(D j).lo| + |(D j).hi|)
    (fun j _ => by positivity) (Finset.mem_univ i)

/-- Börgers, p. 38: in the second-price auction bidding the true value is a weakly dominant
strategy: whatever the others bid, no bid `z` gives a buyer with value `v` a higher payoff than the
bid `v`. -/
theorem claim_3_2_second_price_dominant [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (secondPrice ι r).payoff (Function.update b i z) i v ≤
      (secondPrice ι r).payoff (Function.update b i v) i v :=
  Krishna.PrivateValues.secondPrice_payoff_le_self r b i v z

/-- Börgers, p. 38: hence truthful bidding is a Bayesian Nash equilibrium of the second-price
auction, for all distributions and all reserve prices. -/
theorem secondPrice_isEquilibrium [Nontrivial ι] (D : ι → TypeDensity) (r : ℝ) :
    (ofFormat (secondPrice ι r)).IsEquilibrium (env D) fun _ x => x := by
  have := isProbabilityMeasure_prior D
  intro i x hx b
  have hint : ∀ c : ℝ, Integrable (fun y : ι → ℝ =>
      (secondPrice ι r).payoff (Function.update y i c) i x) (prior D) := fun c => by
    have hm : Measurable fun y : ι → ℝ => Function.update y i c :=
      (measurable_replace i).comp measurable_prodMk_left
    refine Integrable.of_bound (C := |x| + (|r| + |c|))
      (((Krishna.PrivateValues.secondPrice_isMeasurable r).payoff i).comp
        (hm.prodMk measurable_const)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have := Krishna.PrivateValues.abs_secondPrice_payoff_le r (Function.update y i c) i x
    rwa [Function.update_self] at this
  have h1 : ∀ c, (ofFormat (secondPrice ι r)).interimPayoff (env D) (fun _ x => x) i x c =
      ∫ y, (secondPrice ι r).payoff (Function.update y i c) i x ∂prior D := fun c => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Format.payoff_eq]
    rfl
  rw [h1, h1]
  exact integral_mono (hint b) (hint x) fun y =>
    claim_3_2_second_price_dominant r y i x b

/-- The second-price auction with truthful bids is incentive compatible and individually rational,
for all distributions and all reserve prices. -/
theorem secondPrice_isFeasible [Nontrivial ι] (D : ι → TypeDensity) (r : ℝ) :
    IsFeasibleAuction D (auctionMechanism (secondPrice ι r) fun _ x => x) := by
  have hA := secondPrice_isAdmissible D r
  refine ⟨hA, fun θ _ => winProb_mem_saleAlloc _ _,
    isIC_of_isEquilibrium hA (secondPrice_isEquilibrium D r), fun i x hx => ?_⟩
  change 0 ≤ (auctionMechanism (secondPrice ι r) fun _ x => x).U D i x
  rw [auctionMechanism_U hA i hx]
  refine integral_nonneg fun y => ?_
  have h1 := Krishna.PrivateValues.secondPrice_payoff_self r y i x
  rw [Format.payoff_eq] at h1
  change 0 ≤ winProb r (Function.update y i x) i * x -
    (secondPrice ι r).payment (Function.update y i x) i
  have h2 : winProb (secondPrice ι r).reserve (Function.update y i x) i * x -
    (secondPrice ι r).payment (Function.update y i x) i = _ := h1
  exact (le_max_right _ _).trans_eq h2.symm

/-- If symmetric buyers use bids that separate the types, the lowest type wins with probability
zero. -/
theorem Q_lowest_eq_zero [Nontrivial ι] {D₀ : TypeDensity} {A : Format ι} {β : ℝ → ℝ} {s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) A.reserve s) (i : ι) :
    (auctionMechanism A fun _ => β).Q (fun _ => D₀) i D₀.lo = 0 ∧
      ∀ᵐ y ∂prior (fun _ : ι => D₀),
        winProb A.reserve (fun j => β (Function.update y i D₀.lo j)) i = 0 := by
  have h1 : (auctionMechanism A fun _ => β).Q (fun _ => D₀) i D₀.lo = 0 := by
    have h2 := interim_winProb (ι := ι) hβ i (lo_mem D₀)
    rw [rivalsCdf_lowest, ite_self] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact congrArg (fun b => winProb A.reserve b i)
      (Krishna.MechanismDesign.Mechanism.play_update (fun _ => β) y i D₀.lo)
  refine ⟨h1, ?_⟩
  filter_upwards [ae_update_ne (fun _ : ι => D₀) i D₀.lo, ae_isProfile (fun _ : ι => D₀),
    ae_isProfile_update (fun _ : ι => D₀) (i := i) (lo_mem D₀)] with y h4 h5 h6
  rw [winProb_eq_reserveRule hβ h6 h4 i, reserveRule]
  split_ifs
  · obtain ⟨j, hj⟩ := exists_ne i
    refine welfareRule_eq_zero fun h => absurd (h j hj) ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact (h5 j).1.not_gt
  · rfl

/-- Börgers, p. 41: with symmetric buyers and a strictly increasing virtual valuation, the
second-price auction with the minimum bid `ψ⁻¹(0)` maximises expected revenue. -/
theorem claim_3_2_second_price_revenue [Nontrivial ι] {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ}
    (hr : IsReserveType D₀ r) :
    IsRevenueOptimal (fun _ => D₀) (auctionMechanism (secondPrice ι r) fun _ x => x) := by
  have hs : Separates (fun x => x) (Set.Icc D₀.lo D₀.hi) (secondPrice ι r).reserve r :=
    separates_id _ r
  refine isRevenueOptimal_of_reserveRule hD hr (secondPrice_isFeasible _ r)
    (auctionMechanism_ae_eq hs) fun i => ?_
  have h1 := Q_lowest_eq_zero hs i
  rw [DirectMechanism.U, h1.1, mul_zero, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1.2] with y hy
  change (secondPrice ι r).payment _ i = 0
  rw [Krishna.PrivateValues.secondPrice_payment]
  exact mul_eq_zero_of_left hy _

/-- Börgers, p. 43: the second-price auction with reserve price zero is a feasible auction that
maximises expected welfare. The buyers need not be symmetric. -/
theorem claim_3_2_second_price_welfare [Nontrivial ι] {D : ι → TypeDensity}
    (h0 : ∀ i, 0 ≤ (D i).lo) :
    IsWelfareOptimal D (auctionMechanism (secondPrice ι 0) fun _ x => x) := by
  refine (proposition_3_5 h0 (secondPrice_isFeasible D 0)).1.2 ?_
  filter_upwards [ae_types_ne D, ae_isProfile D] with θ h1 h2
  funext i
  have h3 := winProb_eq_reserveRule (separates_id Set.univ 0) (fun _ => Set.mem_univ _) h1 i
  refine h3.trans ?_
  simp [reserveRule, (h0 i).trans (h2 i).1]

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payment rules and revenue equivalence for indirect mechanisms

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.3 (pp. 37-39).

* `claim_3_2_payments_not_unique`: different payment rules `t_i` lead to the same `T_i`.
* `claim_3_2_revenue_equivalence_indirect`: two indirect mechanisms with equilibria that lead to the
  same interim probabilities of getting the good and the same expected payment of the lowest types
  lead to the same interim expected payments of all types and to the same expected revenue.
* `claim_3_2_choice_of_payments`: for a rule with increasing `Q_i` the seller can choose the interim
  expected payments of the lowest types freely; they and the rule determine expected revenue.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity}

/-- Börgers, p. 37: the interim expected payments `T_i` do not determine the payment rules `t_i`. If
`θ_j - E[θ_j]`, for another agent `j`, is added to `t_i`, the payments change at every type vector
with `θ_j ≠ E[θ_j]`, but the interim expected payments of all agents stay the same. -/
theorem claim_3_2_payments_not_unique {K : DirectMechanism ι} (hK : K.IsAdmissible D) {i j : ι}
    (hij : j ≠ i) : ∃ K' : DirectMechanism ι, K'.IsAdmissible D ∧ K'.q = K.q ∧
      (∀ k, ∀ z ∈ Set.Icc (D k).lo (D k).hi, K'.T D k z = K.T D k z) ∧
      ∀ θ, θ j ≠ ∫ x, x ∂(D j).measure → K'.t θ i ≠ K.t θ i := by
  have := isProbabilityMeasure_prior D
  set e := ∫ x, x ∂(D j).measure with he
  set K' : DirectMechanism ι :=
    ⟨K.q, fun θ k => K.t θ k + if k = i then θ j - e else 0⟩ with hK'
  have hmp := measurePreserving_type D j
  have h0 : Integrable (fun θ : ι → ℝ => θ j) (prior D) :=
    hmp.integrable_comp_of_integrable (integrable_id_type (D j))
  have h1 : Integrable (fun θ : ι → ℝ => θ j - e) (prior D) := h0.sub (integrable_const e)
  have h2 : ∫ θ, (θ j - e) ∂prior D = 0 := by
    have h3 : ∫ θ : ι → ℝ, θ j ∂prior D = e := by
      rw [he, ← hmp.map_eq]
      exact (integral_map (f := fun x : ℝ => x) hmp.measurable.aemeasurable
        continuous_id.aestronglyMeasurable).symm
    rw [integral_sub h0 (integrable_const e), h3]
    simp
  have hsec : ∀ k z (y : ι → ℝ), K'.t (Function.update y k z) k =
      K.t (Function.update y k z) k + if k = i then y j - e else 0 := fun k z y => by
    by_cases h : k = i
    · subst h
      simp only [hK', ↓reduceIte, Function.update_of_ne hij]
    · simp only [hK', h, ↓reduceIte]
  have h4 : ∀ k, Integrable (fun y : ι → ℝ => if k = i then y j - e else 0) (prior D) ∧
      ∫ y : ι → ℝ, (if k = i then y j - e else 0) ∂prior D = 0 := fun k => by
    by_cases h : k = i
    · simp only [h, ↓reduceIte]; exact ⟨h1, h2⟩
    · simp [h]
  refine ⟨K', ⟨hK.rule, fun k => (hK.measurable_t k).add ?_, fun k =>
    (hK.integrable_t k).add (h4 k).1, fun k z hz => ?_⟩, rfl, fun k z hz => ?_, fun θ hθ h => ?_⟩
  · by_cases h : k = i
    · simp only [h, ↓reduceIte]; exact (measurable_pi_apply (X := fun _ : ι => ℝ) j).sub_const e
    · simp only [h, ↓reduceIte]; exact measurable_const
  · simp only [hsec]
    exact (hK.interim_t k z hz).add (h4 k).1
  · simp only [DirectMechanism.T, hsec]
    rw [integral_add (hK.interim_t k z hz) (h4 k).1, (h4 k).2, add_zero]
  · simp only [hK', ↓reduceIte, add_eq_left] at h
    exact hθ (sub_eq_zero.1 h)

/-- **Revenue equivalence for indirect mechanisms** (Börgers, pp. 37-38). Let `β₁` and `β₂` be
Bayesian Nash equilibria of two mechanisms, with the same interim probability of getting the good
for each type of each buyer and with the same expected payment of the lowest type of each buyer.
Then all types' interim expected payments are the same, and so is the expected revenue. -/
theorem claim_3_2_revenue_equivalence_indirect {B₁ B₂ : ι → Type*}
    {Γ₁ : Krishna.MechanismDesign.Mechanism B₁} {Γ₂ : Krishna.MechanismDesign.Mechanism B₂}
    {β₁ : ∀ i, ℝ → B₁ i} {β₂ : ∀ i, ℝ → B₂ i} {K₁ K₂ : DirectMechanism ι}
    (h₁ : Γ₁.IsEquilibrium (env D) β₁) (h₂ : Γ₂.IsEquilibrium (env D) β₂)
    (e₁ : K₁ = ⟨fun θ => Γ₁.alloc fun j => β₁ j (θ j), fun θ => Γ₁.pay fun j => β₁ j (θ j)⟩)
    (e₂ : K₂ = ⟨fun θ => Γ₂.alloc fun j => β₂ j (θ j), fun θ => Γ₂.pay fun j => β₂ j (θ j)⟩)
    (a₁ : K₁.IsAdmissible D) (a₂ : K₂.IsAdmissible D)
    (hQ : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K₁.Q D i x = K₂.Q D i x)
    (hT : ∀ i, K₁.T D i (D i).lo = K₂.T D i (D i).lo) :
    (∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K₁.T D i x = K₂.T D i x) ∧
      K₁.revenue D = K₂.revenue D := by
  have hIC : K₁.IsIC D ∧ K₂.IsIC D := by
    obtain ⟨L₁, i1, j1, -⟩ := proposition_3_1_pure h₁ (e₁ ▸ a₁)
    obtain ⟨L₂, i2, j2, -⟩ := proposition_3_1_pure h₂ (e₂ ▸ a₂)
    have k1 : L₁ = K₁ := by
      rw [e₁, DirectMechanism.mk.injEq]
      exact ⟨funext fun θ => (j1 θ).1, funext fun θ => (j1 θ).2⟩
    have k2 : L₂ = K₂ := by
      rw [e₂, DirectMechanism.mk.injEq]
      exact ⟨funext fun θ => (j2 θ).1, funext fun θ => (j2 θ).2⟩
    exact ⟨k1 ▸ i1, k2 ▸ i2⟩
  have h := DirectMechanism.revenue_equivalence hIC.1 hIC.2 hQ hT
  exact ⟨h.1, h.2 a₁ a₂⟩

/-- Börgers, pp. 38-39: let `q` be an admissible rule with increasing `Q_i`. For every choice `τ_i`
of the interim expected payments of the lowest types there is a payment rule that makes `q`
incentive compatible with `T_i(lo_i) = τ_i`, and all such payment rules lead to the same expected
revenue. -/
theorem claim_3_2_choice_of_payments {q : (ι → ℝ) → ι → ℝ} (hq : IsAdmissibleRule D q)
    (hm : ∀ i, MonotoneOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi)) (τ : ι → ℝ) :
    (∃ K : DirectMechanism ι, K.q = q ∧ K.IsAdmissible D ∧ K.IsIC D ∧
      ∀ i, K.T D i (D i).lo = τ i) ∧
    ∀ K K' : DirectMechanism ι, K.q = q → K'.q = q → K.IsAdmissible D → K'.IsAdmissible D →
      K.IsIC D → K'.IsIC D → (∀ i, K.T D i (D i).lo = τ i) → (∀ i, K'.T D i (D i).lo = τ i) →
      K.revenue D = K'.revenue D := by
  set u : ι → ℝ := fun i => (D i).lo * interimAlloc D q i (D i).lo - τ i
  refine ⟨⟨canonical D q u, rfl, hq.canonical_isAdmissible u, canonical_isIC D hm u, fun i => ?_⟩,
    fun K K' e e' a a' c c' t t' => ?_⟩
  · rw [(canonical_interim D q u i (lo_mem _)).1, intervalIntegral.integral_same]
    simp only [u]; ring
  · refine (DirectMechanism.revenue_equivalence c c' (fun i x _ => ?_)
      fun i => (t i).trans (t' i).symm).2 a a'
    rw [DirectMechanism.Q, DirectMechanism.Q, e, e']

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-price auction with symmetric buyers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2 (pp. 37-38, 41-42).

The buyers' types have the same distribution function `F` with a positive density on `[lo, hi]`;
`G(x) = F(x)^(N-1)` is the distribution function of the highest of `N - 1` types (`rivalPower`).

* `firstPriceBid D₀ N s x = x - (∫_s^x G) / G(x)` for `x > s`, and `x` for `x ≤ s`.
* `firstPrice_isEquilibrium`: it is a Bayesian Nash equilibrium of the first-price auction with
  reserve price `r`, where `s = max r lo` is the lowest type that takes part; every bid is allowed
  as a deviation.
* `firstPrice_equilibrium_isFeasible`: every equilibrium without a reserve price, also with
  asymmetric buyers, leads to a feasible auction.
* `claim_3_2_revenue_equivalence`: the equilibria of the first- and the second-price auction with
  minimum bid `0` give the same interim payments and the same expected revenue.
* `claim_3_2_first_price_revenue`: with the minimum bid `ψ⁻¹(0)` the first-price auction maximises
  expected revenue; `claim_3_2_first_price_welfare`: with minimum bid `0` it maximises welfare.

The project on Krishna, Chapter 2, has the same equilibrium for values in `[0, ω]` with a continuous
density. Here the lowest type may be positive and the density need only be measurable.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc ofFormat)
open Krishna.PrivateValues (Format winProb secondPrice firstPrice highestRival)

/-! ### The distribution of the highest rival type -/

theorem cdf_strictMonoOn (D₀ : TypeDensity) : StrictMonoOn D₀.cdf (Set.Icc D₀.lo D₀.hi) := by
  intro a ha b hb hab
  have h1 : D₀.cdf b - D₀.cdf a = ∫ x in a..b, D₀.dens x := by
    rw [TypeDensity.cdf, TypeDensity.cdf]
    exact intervalIntegral.integral_interval_sub_left
      D₀.integrable_dens.intervalIntegrable D₀.integrable_dens.intervalIntegrable
  have h2 : 0 < ∫ x in a..b, D₀.dens x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on D₀.integrable_dens.intervalIntegrable
      (fun x hx => D₀.dens_pos x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩) hab
  linarith

/-- `G(x) = F(x)^(N-1)`: the probability that `N - 1` rivals have types below `x`. -/
noncomputable def rivalPower (D₀ : TypeDensity) (N : ℕ) (x : ℝ) : ℝ := D₀.cdf x ^ (N - 1)

variable {D₀ : TypeDensity} {N : ℕ}

theorem rivalPower_continuous (D₀ : TypeDensity) (N : ℕ) : Continuous (rivalPower D₀ N) :=
  D₀.continuous_cdf.pow _

theorem rivalPower_nonneg (D₀ : TypeDensity) (N : ℕ) (x : ℝ) : 0 ≤ rivalPower D₀ N x :=
  pow_nonneg (MWG.MechanismDesign.mss_cdf_mem D₀ x).1 _

theorem rivalPower_pos {x : ℝ} (hx : D₀.lo < x) : 0 < rivalPower D₀ N x :=
  pow_pos (MWG.MechanismDesign.mss_cdf_pos D₀ hx) _

theorem rivalPower_hi (D₀ : TypeDensity) (N : ℕ) : rivalPower D₀ N D₀.hi = 1 := by
  rw [rivalPower, MWG.MechanismDesign.mss_cdf_of_ge D₀ le_rfl, one_pow]

theorem rivalPower_lo (hN : 2 ≤ N) : rivalPower D₀ N D₀.lo = 0 := by
  rw [rivalPower, MWG.MechanismDesign.mss_cdf_of_le D₀ le_rfl, zero_pow (by omega)]

theorem rivalPower_strictMonoOn (hN : 2 ≤ N) :
    StrictMonoOn (rivalPower D₀ N) (Set.Icc D₀.lo D₀.hi) := fun a ha _ hb hab =>
  pow_lt_pow_left₀ (cdf_strictMonoOn D₀ ha hb hab) (MWG.MechanismDesign.mss_cdf_mem D₀ a).1
    (by omega)

theorem rivalPower_intervalIntegrable (D₀ : TypeDensity) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (rivalPower D₀ N) volume a b :=
  (rivalPower_continuous D₀ N).intervalIntegrable a b

/-- `(b - a) G(a) ≤ ∫_a^b G < (b - a) G(b)` for types `a < b`. -/
theorem rivalPower_integral_bounds (hN : 2 ≤ N) {a b : ℝ} (ha : a ∈ Set.Icc D₀.lo D₀.hi)
    (hb : b ∈ Set.Icc D₀.lo D₀.hi) (hab : a < b) :
    (b - a) * rivalPower D₀ N a ≤ ∫ x in a..b, rivalPower D₀ N x ∧
      ∫ x in a..b, rivalPower D₀ N x < (b - a) * rivalPower D₀ N b := by
  have hm := rivalPower_strictMonoOn (D₀ := D₀) hN
  have hmem : ∀ x ∈ Set.Icc a b, x ∈ Set.Icc D₀.lo D₀.hi := fun x hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  constructor
  · have := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (c := rivalPower D₀ N a)) (rivalPower_intervalIntegrable D₀ N a b)
      fun x hx => hm.monotoneOn ha (hmem x hx) hx.1
    simpa using this
  · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (rivalPower_continuous D₀ N).continuousOn (continuousOn_const (c := rivalPower D₀ N b))
      (fun x hx => hm.monotoneOn (hmem x ⟨hx.1.le, hx.2⟩) hb hx.2)
      ⟨a, ⟨le_rfl, hab.le⟩, hm ha hb hab⟩
    simpa using this

theorem rivalPower_integral_sub (D₀ : TypeDensity) (N : ℕ) (s a b : ℝ) :
    (∫ x in s..b, rivalPower D₀ N x) - (∫ x in s..a, rivalPower D₀ N x) =
      ∫ x in a..b, rivalPower D₀ N x :=
  intervalIntegral.integral_interval_sub_left (rivalPower_intervalIntegrable D₀ N s b)
    (rivalPower_intervalIntegrable D₀ N s a)

/-- The incentive constraint behind the first-price and the all-pay auction: type `x` does not gain
by behaving like type `z`. -/
theorem rivalPower_ic (hN : 2 ≤ N) (s : ℝ) {x z : ℝ} (hx : x ∈ Set.Icc D₀.lo D₀.hi)
    (hz : z ∈ Set.Icc D₀.lo D₀.hi) :
    rivalPower D₀ N z * (x - z) + ∫ t in s..z, rivalPower D₀ N t ≤
      ∫ t in s..x, rivalPower D₀ N t := by
  rcases lt_trichotomy x z with h | h | h
  · have h1 := (rivalPower_integral_bounds hN hx hz h).2
    rw [← rivalPower_integral_sub D₀ N s] at h1
    linarith
  · rw [h]; simp
  · have h1 := (rivalPower_integral_bounds hN hz hx h).1
    rw [← rivalPower_integral_sub D₀ N s] at h1
    linarith

/-! ### The equilibrium bid -/

/-- The equilibrium bid in the first-price auction when `s` is the lowest type that takes part:
`β(x) = x - (∫_s^x G) / G(x)` for `x > s`. Types below `s` bid their value, which is less than the
reserve price. -/
noncomputable def firstPriceBid (D₀ : TypeDensity) (N : ℕ) (s x : ℝ) : ℝ :=
  if x ≤ s then x else x - (∫ t in s..x, rivalPower D₀ N t) / rivalPower D₀ N x

theorem firstPriceBid_of_le {s x : ℝ} (h : x ≤ s) : firstPriceBid D₀ N s x = x := by
  simp [firstPriceBid, h]

theorem firstPriceBid_measurable (D₀ : TypeDensity) (N : ℕ) (s : ℝ) :
    Measurable (firstPriceBid D₀ N s) := by
  refine Measurable.ite measurableSet_Iic measurable_id (measurable_id.sub (Measurable.div ?_
    (rivalPower_continuous D₀ N).measurable))
  exact (intervalIntegral.continuous_primitive (rivalPower_intervalIntegrable D₀ N) s).measurable

/-- `G(x) β(x) = x G(x) - ∫_s^x G` for `x ≥ s`. -/
theorem firstPriceBid_mul {s x : ℝ} (hs : D₀.lo ≤ s) (hx : s ≤ x) :
    rivalPower D₀ N x * firstPriceBid D₀ N s x =
      x * rivalPower D₀ N x - ∫ t in s..x, rivalPower D₀ N t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_le le_rfl]; simp [mul_comm]
  · have h1 : 0 < rivalPower D₀ N x := rivalPower_pos (hs.trans_lt h)
    simp only [firstPriceBid, h.not_ge, ↓reduceIte]
    field_simp

/-- The bid lies between `s` and the value. -/
theorem firstPriceBid_mem (hN : 2 ≤ N) {s x : ℝ} (hs : s ∈ Set.Icc D₀.lo D₀.hi)
    (hx : x ∈ Set.Icc D₀.lo D₀.hi) (hsx : s ≤ x) : firstPriceBid D₀ N s x ∈ Set.Icc s x := by
  rcases hsx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_le le_rfl]; exact ⟨le_rfl, le_rfl⟩
  · have h1 : 0 < rivalPower D₀ N x := rivalPower_pos (hs.1.trans_lt h)
    have h2 := firstPriceBid_mul (N := N) hs.1 hsx
    have h3 := rivalPower_integral_bounds hN hs hx h
    have h4 : 0 ≤ (x - s) * rivalPower D₀ N s :=
      mul_nonneg (sub_nonneg.2 hsx) (rivalPower_nonneg D₀ N s)
    constructor
    · refine le_of_mul_le_mul_left ?_ h1
      linarith [h3.2]
    · refine le_of_mul_le_mul_left ?_ h1
      linarith [h3.1]

theorem firstPriceBid_strictMono (hN : 2 ≤ N) {s a b : ℝ} (hs : s ∈ Set.Icc D₀.lo D₀.hi)
    (ha : a ∈ Set.Icc D₀.lo D₀.hi) (hb : b ∈ Set.Icc D₀.lo D₀.hi) (hsa : s ≤ a) (hab : a < b) :
    firstPriceBid D₀ N s a < firstPriceBid D₀ N s b := by
  have h1 : 0 < rivalPower D₀ N b := rivalPower_pos (ha.1.trans_lt hab)
  have h2 := firstPriceBid_mul (N := N) hs.1 hsa
  have h3 := firstPriceBid_mul (N := N) hs.1 (hsa.trans hab.le)
  have h4 := (rivalPower_integral_bounds hN ha hb hab).2
  rw [← rivalPower_integral_sub D₀ N s] at h4
  have h5 := (rivalPower_strictMonoOn (D₀ := D₀) hN).monotoneOn ha hb hab.le
  have h6 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 (firstPriceBid_mem hN hs ha hsa).2)
  refine lt_of_mul_lt_mul_left ?_ h1.le
  nlinarith

/-- Every bid between `s` and the highest equilibrium bid is the bid of some type. -/
theorem firstPriceBid_surj (hN : 2 ≤ N) {s b : ℝ} (hs : s ∈ Set.Icc D₀.lo D₀.hi) (hb : s ≤ b)
    (hb' : b ≤ firstPriceBid D₀ N s D₀.hi) :
    ∃ z ∈ Set.Icc D₀.lo D₀.hi, s ≤ z ∧ firstPriceBid D₀ N s z = b := by
  rcases hb.eq_or_lt with h | h
  · exact ⟨s, hs, le_rfl, by rw [firstPriceBid_of_le le_rfl, h]⟩
  have hbh : b ≤ D₀.hi := hb'.trans (firstPriceBid_mem hN hs (hi_mem D₀) hs.2).2
  have hbm : b ∈ Set.Icc D₀.lo D₀.hi := ⟨hs.1.trans hb, hbh⟩
  set φ : ℝ → ℝ := fun z => z * rivalPower D₀ N z - (∫ t in s..z, rivalPower D₀ N t) -
    b * rivalPower D₀ N z
  have hφ : ∀ z, s ≤ z → φ z = rivalPower D₀ N z * (firstPriceBid D₀ N s z - b) := fun z hz => by
    simp only [φ]; rw [mul_sub, firstPriceBid_mul hs.1 hz]; ring
  have hc : Continuous φ := ((continuous_id.mul (rivalPower_continuous D₀ N)).sub
    (intervalIntegral.continuous_primitive (rivalPower_intervalIntegrable D₀ N) s)).sub
      (continuous_const.mul (rivalPower_continuous D₀ N))
  have h1 : φ b ≤ 0 := by
    rw [hφ b hb]
    exact mul_nonpos_of_nonneg_of_nonpos (rivalPower_nonneg _ _ _)
      (sub_nonpos.2 (firstPriceBid_mem hN hs hbm hb).2)
  have h2 : 0 ≤ φ D₀.hi := by
    rw [hφ _ hs.2]
    exact mul_nonneg (rivalPower_nonneg _ _ _) (sub_nonneg.2 hb')
  obtain ⟨z, hz, h0⟩ := intermediate_value_Icc hbh hc.continuousOn ⟨h1, h2⟩
  have hsz := hb.trans hz.1
  refine ⟨z, ⟨hs.1.trans hsz, hz.2⟩, hsz, ?_⟩
  rw [hφ z hsz] at h0
  have h3 : rivalPower D₀ N z ≠ 0 := (rivalPower_pos (hs.1.trans_lt (h.trans_le hz.1))).ne'
  linarith [(mul_eq_zero.1 h0).resolve_left h3]

/-- The equilibrium bids separate the types: with reserve price `r` the types above
`s = max r lo` take part, and higher types bid more. -/
theorem firstPriceBid_separates (hN : 2 ≤ N) {r : ℝ} (hr : r ≤ D₀.hi) :
    Separates (firstPriceBid D₀ N (max r D₀.lo)) (Set.Icc D₀.lo D₀.hi) r (max r D₀.lo) := by
  have hs : max r D₀.lo ∈ Set.Icc D₀.lo D₀.hi := ⟨le_max_right _ _, max_le hr D₀.lo_lt_hi.le⟩
  refine ⟨fun x hx => ⟨fun h => ?_, fun h => ?_⟩, fun x hx y hy h h' =>
    firstPriceBid_strictMono hN hs hx hy h h'⟩
  · by_contra hc
    rw [firstPriceBid_of_le (not_le.1 hc).le] at h
    exact hc (max_le h hx.1)
  · exact (le_max_left _ _).trans (firstPriceBid_mem hN hs hx h).1

/-! ### Equilibrium -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

omit [Nontrivial ι] in
theorem rivalsCdf_eq_rivalPower (D₀ : TypeDensity) (i : ι) :
    rivalsCdf (fun _ => D₀) i = rivalPower D₀ (Fintype.card ι) :=
  funext fun z => rivalsCdf_symmetric D₀ i z

omit [Nontrivial ι] in
/-- The payoff of a bid in the first-price auction: the probability of winning times the profit. -/
theorem firstPrice_interimPayoff (D : ι → TypeDensity) (r : ℝ) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    (ofFormat (firstPrice ι r)).interimPayoff (env D) β i x b =
      (∫ y, winProb r (Function.update (fun j => β j (y j)) i b) i ∂prior D) * (x - b) := by
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change winProb r _ i * x - (firstPrice ι r).payment _ i = _
  rw [Krishna.PrivateValues.firstPrice_payment, Function.update_self]
  ring

omit [Nontrivial ι] in
theorem winChance_mem (D : ι → TypeDensity) (r : ℝ) {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (i : ι) (b : ℝ) :
    ∫ y, winProb r (Function.update (fun j => β j (y j)) i b) i ∂prior D ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_prior D
  have hm : Measurable fun y : ι → ℝ => winProb r (Function.update (fun j => β j (y j)) i b) i :=
    (Krishna.PrivateValues.measurable_winProb r i).comp (((measurable_replace i).comp
      measurable_prodMk_left).comp (measurable_pi_iff.2 fun j =>
        (hβ j).comp (measurable_pi_apply j)))
  refine ⟨integral_nonneg fun y => Krishna.PrivateValues.winProb_nonneg _ _ _, ?_⟩
  have h1 : Integrable (fun y : ι → ℝ => winProb r (Function.update (fun j => β j (y j)) i b) i)
      (prior D) := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    exact Krishna.PrivateValues.winProb_le_one _ _ _)
  have := integral_mono h1 (integrable_const 1) fun y =>
    Krishna.PrivateValues.winProb_le_one r (Function.update (fun j => β j (y j)) i b) i
  simpa using this

/-- The equilibrium payoff in the first-price auction: `∫_s^x G` for the types that take part, zero
for the others. -/
theorem firstPrice_equilibrium_payoff {r : ℝ} (hr : r ≤ D₀.hi) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc D₀.lo D₀.hi) :
    (ofFormat (firstPrice ι r)).interimPayoff (env fun _ => D₀)
      (fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)) i x
      (firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo) x) =
      if max r D₀.lo ≤ x then ∫ t in (max r D₀.lo)..x, rivalPower D₀ (Fintype.card ι) t else 0 := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [firstPrice_interimPayoff, interim_winProb (firstPriceBid_separates hN hr) i hx,
    rivalsCdf_eq_rivalPower]
  split_ifs with h
  · rw [mul_sub, firstPriceBid_mul (le_max_right _ _) h]; ring
  · rw [zero_mul]

/-- The bids `firstPriceBid` form a Bayesian Nash equilibrium of the first-price auction with
reserve price `r ≤ hi` and `N ≥ 2` symmetric buyers: no type gains by any other bid. Börgers, p. 38,
refers to Krishna's book for this equilibrium. -/
theorem firstPrice_isEquilibrium {r : ℝ} (hr : r ≤ D₀.hi) :
    (ofFormat (firstPrice ι r)).IsEquilibrium (env fun _ => D₀)
      (fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  intro i x hx b
  rw [firstPrice_equilibrium_payoff hr i hx]
  set s := max r D₀.lo with hsdef
  have hs : s ∈ Set.Icc D₀.lo D₀.hi := ⟨le_max_right _ _, max_le hr D₀.lo_lt_hi.le⟩
  have hsep := firstPriceBid_separates (D₀ := D₀) hN hr
  rw [← hsdef] at hsep
  set β := firstPriceBid D₀ (Fintype.card ι) s with hβdef
  have hW := winChance_mem (fun _ : ι => D₀) r (β := fun _ => β)
    (fun _ => firstPriceBid_measurable D₀ _ s) i b
  rw [firstPrice_interimPayoff]
  have hU : 0 ≤ if s ≤ x then ∫ t in s..x, rivalPower D₀ (Fintype.card ι) t else 0 := by
    split_ifs with h
    · exact intervalIntegral.integral_nonneg h fun t _ => rivalPower_nonneg _ _ _
    · exact le_rfl
  rcases lt_or_ge b s with hb | hb
  · -- such a bid never wins
    have h0 : ∫ y, winProb r (Function.update (fun j => β (y j)) i b) i ∂prior (fun _ => D₀) =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_isProfile (fun _ : ι => D₀)] with y hy
      rcases lt_or_ge b r with h | h
      · exact Krishna.PrivateValues.winProb_of_lt_reserve (by rwa [Function.update_self])
      · obtain ⟨j, hj⟩ := exists_ne i
        have h1 : s = D₀.lo := by
          rcases max_cases r D₀.lo with h2 | h2
          · exact absurd (hsdef.trans h2.1 ▸ hb) h.not_gt
          · exact hsdef.trans h2.1
        refine Krishna.PrivateValues.winProb_of_lt (j := j) ?_
        rw [Function.update_self, Function.update_of_ne hj]
        exact hb.trans_le (firstPriceBid_mem hN hs (hy j) (h1 ▸ (hy j).1)).1
    rw [h0, zero_mul]
    exact hU
  rcases lt_or_ge x b with hxb | hxb
  · exact (mul_nonpos_of_nonneg_of_nonpos hW.1 (by linarith)).trans hU
  have hsx := hb.trans hxb
  simp only [hsx, ↓reduceIte]
  have key : ∀ z ∈ Set.Icc D₀.lo D₀.hi, s ≤ z →
      rivalPower D₀ (Fintype.card ι) z * (x - β z) ≤
        ∫ t in s..x, rivalPower D₀ (Fintype.card ι) t := fun z hz hsz => by
    rw [mul_sub, hβdef, firstPriceBid_mul hs.1 hsz]
    linarith [rivalPower_ic (D₀ := D₀) hN s hx hz]
  rcases le_or_gt b (β D₀.hi) with hbh | hbh
  · obtain ⟨z, hz, hsz, rfl⟩ := firstPriceBid_surj hN hs hb hbh
    rw [interim_winProb hsep i hz, rivalsCdf_eq_rivalPower]
    simp only [hsz, ↓reduceIte]
    exact key z hz hsz
  · have h1 := key D₀.hi (hi_mem D₀) hs.2
    rw [rivalPower_hi, one_mul] at h1
    calc _ ≤ 1 * (x - b) := mul_le_mul_of_nonneg_right hW.2 (sub_nonneg.2 hxb)
      _ ≤ x - β D₀.hi := by linarith
      _ ≤ _ := h1

/-- The first-price auction with the equilibrium bids is a feasible auction: the direct mechanism is
incentive compatible and individually rational, and the lowest type has utility zero. -/
theorem firstPrice_isFeasible {r : ℝ} (hr : r ≤ D₀.hi) :
    IsFeasibleAuction (fun _ : ι => D₀) (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)) ∧
    ∀ i, (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).U (fun _ => D₀) i D₀.lo = 0 := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hs : max r D₀.lo ∈ Set.Icc D₀.lo D₀.hi := ⟨le_max_right _ _, max_le hr D₀.lo_lt_hi.le⟩
  have hA : (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).IsAdmissible fun _ => D₀ := by
    refine auctionMechanism_isAdmissible (Krishna.PrivateValues.firstPrice_isMeasurable r)
      (fun _ => firstPriceBid_measurable D₀ _ _) (B := |D₀.lo| + |D₀.hi|) fun i x hx b hb => ?_
    rw [Krishna.PrivateValues.firstPrice_payment, abs_mul,
      abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (Krishna.PrivateValues.winProb_le_one _ _ _)).trans ?_
    rw [hb]
    refine MWG.MechanismDesign.re_abs_le_of_mem ?_
    rcases le_or_gt x (max r D₀.lo) with h | h
    · rwa [firstPriceBid_of_le h]
    · have := firstPriceBid_mem hN hs hx h.le
      exact ⟨hs.1.trans this.1, this.2.trans hx.2⟩
  have hU : ∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi, (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).U (fun _ => D₀) i x =
      if max r D₀.lo ≤ x then ∫ t in (max r D₀.lo)..x, rivalPower D₀ (Fintype.card ι) t
      else 0 := fun i x hx => by
    rw [auctionMechanism_U hA i hx, firstPrice_equilibrium_payoff hr i hx]
  refine ⟨⟨hA, fun θ _ => winProb_mem_saleAlloc _ _,
    isIC_of_isEquilibrium hA (firstPrice_isEquilibrium hr), fun i x hx => ?_⟩, fun i => ?_⟩
  · change 0 ≤ (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).U (fun _ => D₀) i x
    rw [hU i x hx]
    split_ifs with h
    · exact intervalIntegral.integral_nonneg h fun t _ => rivalPower_nonneg _ _ _
    · exact le_rfl
  · rw [hU i _ (lo_mem D₀)]
    split_ifs with h
    · rw [le_antisymm h (le_max_right _ _), intervalIntegral.integral_same]
    · rfl

omit [Nontrivial ι] in
/-- Every Bayesian Nash equilibrium of the first-price auction without a reserve price leads to a
feasible auction. The buyers have nonnegative values and need not be symmetric. -/
theorem firstPrice_equilibrium_isFeasible {D : ι → TypeDensity} (h0 : ∀ i, 0 ≤ (D i).lo)
    {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (h : (ofFormat (firstPrice ι 0)).IsEquilibrium (env D) β) :
    IsFeasibleAuction D (auctionMechanism (firstPrice ι 0) β) := by
  have := isProbabilityMeasure_prior D
  have := fun i => (D i).isProbabilityMeasure
  set W : ι → ℝ → ℝ := fun i b =>
    ∫ y, winProb 0 (Function.update (fun j => β j (y j)) i b) i ∂prior D
  have hW : ∀ i b, W i b ∈ Set.Icc (0 : ℝ) 1 := fun i b => winChance_mem D 0 hβ i b
  have hpos : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ W i (β i x) * (x - β i x) :=
    fun i x hx => by
      have h1 := h i x hx 0
      rw [firstPrice_interimPayoff, firstPrice_interimPayoff, sub_zero] at h1
      exact (mul_nonneg (hW i 0).1 ((h0 i).trans hx.1)).trans h1
  have hbd : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, W i (β i x) * |β i x| ≤ (D i).hi :=
    fun i x hx => by
      have hx0 := (h0 i).trans hx.1
      rcases lt_or_ge (β i x) 0 with hb | hb
      · have h1 : W i (β i x) = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun y =>
          Krishna.PrivateValues.winProb_of_lt_reserve (by rwa [Function.update_self]))
        rw [h1, zero_mul]; exact hx0.trans hx.2
      · rw [abs_of_nonneg hb]
        have h1 := hpos i x hx
        have h2 := mul_le_of_le_one_left hx0 (hW i (β i x)).2
        linarith [hx.2]
  have hmt : ∀ i, Measurable fun θ => (auctionMechanism (firstPrice ι 0) β).t θ i := fun i =>
    ((Krishna.PrivateValues.firstPrice_isMeasurable 0).payment i).comp
      (measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j))
  have hsec : ∀ i x (y : ι → ℝ),
      (auctionMechanism (firstPrice ι 0) β).t (Function.update y i x) i =
        winProb 0 (Function.update (fun j => β j (y j)) i (β i x)) i * β i x := fun i x y => by
    change (firstPrice ι 0).payment (fun j => β j (Function.update y i x j)) i = _
    rw [Krishna.MechanismDesign.Mechanism.play_update β y i x,
      Krishna.PrivateValues.firstPrice_payment, Function.update_self]
  have hint : ∀ i x, Integrable (fun y =>
      (auctionMechanism (firstPrice ι 0) β).t (Function.update y i x) i) (prior D) := fun i x => by
    refine Integrable.of_bound ((hmt i).comp ((measurable_replace i).comp
      measurable_prodMk_left)).aestronglyMeasurable |β i x| (Eventually.of_forall fun y => ?_)
    rw [hsec, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Krishna.PrivateValues.winProb_le_one _ _ _)
  have hA : (auctionMechanism (firstPrice ι 0) β).IsAdmissible D := by
    refine ⟨(auctionMechanism_isSaleRule D _ hβ).admissible, hmt, fun i => ?_,
      fun i z _ => hint i z⟩
    have hp := measurePreserving_replace D i
    rw [← hp.integrable_comp (hmt i).aestronglyMeasurable]
    have hm := ((hmt i).comp hp.measurable).aestronglyMeasurable
      (μ := (D i).measure.prod (prior D))
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x => hint i x, ?_⟩
    refine Integrable.of_bound hm.norm.integral_prod_right' (D i).hi ?_
    filter_upwards [ae_type_mem (D i)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (hbd i x hx)
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ‖(auctionMechanism (firstPrice ι 0) β).t (Function.update y i x) i‖ = _
    rw [hsec, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
  refine ⟨hA, fun θ _ => winProb_mem_saleAlloc _ _, isIC_of_isEquilibrium hA h,
    DirectMechanism.isIR_iff_forall.2 fun i x hx => ?_⟩
  rw [auctionMechanism_U hA i hx, firstPrice_interimPayoff]
  exact hpos i x hx

/-- Börgers, pp. 41-42: with symmetric buyers and a strictly increasing virtual valuation, the
first-price auction with the minimum bid `ψ⁻¹(0)` maximises expected revenue. -/
theorem claim_3_2_first_price_revenue
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ}
    (hr : IsReserveType D₀ r) :
    IsRevenueOptimal (fun _ => D₀) (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) r) := by
  have hm : max r D₀.lo = r := max_eq_left hr.mem.1
  have h1 := firstPrice_isFeasible (ι := ι) hr.mem.2
  have h2 := firstPriceBid_separates (N := Fintype.card ι) Fintype.one_lt_card hr.mem.2
  rw [hm] at h1 h2
  exact isRevenueOptimal_of_reserveRule hD hr h1.1
    (auctionMechanism_ae_eq (A := firstPrice ι r) h2) h1.2

/-- Börgers, p. 44, for all symmetric buyers with nonnegative values: the first-price auction with
minimum bid zero maximises expected welfare. -/
theorem claim_3_2_first_price_welfare (h0 : 0 ≤ D₀.lo) :
    IsWelfareOptimal (fun _ => D₀) (auctionMechanism (firstPrice ι 0)
      fun _ => firstPriceBid D₀ (Fintype.card ι) D₀.lo) := by
  have hm : max 0 D₀.lo = D₀.lo := max_eq_right h0
  have h1 := firstPrice_isFeasible (ι := ι) (D₀ := D₀) (r := 0) (h0.trans D₀.lo_lt_hi.le)
  have h2 := firstPriceBid_separates (D₀ := D₀) (N := Fintype.card ι) (r := 0)
    Fintype.one_lt_card (h0.trans D₀.lo_lt_hi.le)
  rw [hm] at h1 h2
  refine (proposition_3_5 (fun _ => h0) h1.1).1.2 ?_
  filter_upwards [auctionMechanism_ae_eq (ι := ι) (A := firstPrice ι 0) h2,
    ae_isProfile (fun _ : ι => D₀)] with θ h3 h4
  rw [h3]
  funext i
  simp [reserveRule, (h4 i).1]

/-- **The revenue equivalence theorem applied to auctions** (Börgers, pp. 37-38). With symmetric
buyers with nonnegative values, the first-price and the second-price auction with minimum bid `0`
have equilibria (the bids `x - (∫ G) / G(x)`, and the true values) with the same interim
probabilities of winning, the same interim expected payments, zero for the lowest type, and the same
expected revenue. -/
theorem claim_3_2_revenue_equivalence (h0 : 0 ≤ D₀.lo) :
    let K₁ := auctionMechanism (firstPrice ι 0) fun _ => firstPriceBid D₀ (Fintype.card ι) D₀.lo
    let K₂ := auctionMechanism (secondPrice ι 0) fun _ x => x
    ((ofFormat (firstPrice ι 0)).IsEquilibrium (env fun _ => D₀)
        fun _ => firstPriceBid D₀ (Fintype.card ι) D₀.lo) ∧
      ((ofFormat (secondPrice ι 0)).IsEquilibrium (env fun _ => D₀) fun _ x => x) ∧
      (∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi,
        K₁.Q (fun _ => D₀) i x = D₀.cdf x ^ (Fintype.card ι - 1) ∧
        K₂.Q (fun _ => D₀) i x = D₀.cdf x ^ (Fintype.card ι - 1)) ∧
      (∀ i, K₁.T (fun _ => D₀) i D₀.lo = 0 ∧ K₂.T (fun _ => D₀) i D₀.lo = 0) ∧
      (∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi, K₁.T (fun _ => D₀) i x = K₂.T (fun _ => D₀) i x) ∧
      K₁.revenue (fun _ => D₀) = K₂.revenue (fun _ => D₀) := by
  intro K₁ K₂
  have hm : max 0 D₀.lo = D₀.lo := max_eq_right h0
  have hhi : (0 : ℝ) ≤ D₀.hi := h0.trans D₀.lo_lt_hi.le
  have e1 := firstPrice_isEquilibrium (ι := ι) hhi
  have h1 := firstPrice_isFeasible (ι := ι) hhi
  have h2 := firstPriceBid_separates (D₀ := D₀) (N := Fintype.card ι) Fintype.one_lt_card hhi
  rw [hm] at e1 h1 h2
  have h3 := secondPrice_isFeasible (fun _ : ι => D₀) 0
  have h4 : Separates (fun x => x) (Set.Icc D₀.lo D₀.hi) 0 D₀.lo :=
    ⟨fun x hx => ⟨fun _ => hx.1, fun h => h0.trans h⟩, fun _ _ _ _ _ h => h⟩
  have hQ : ∀ (A : Format ι) (β : ℝ → ℝ), Separates β (Set.Icc D₀.lo D₀.hi) A.reserve D₀.lo →
      ∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi, (auctionMechanism A fun _ => β).Q (fun _ => D₀) i x =
        D₀.cdf x ^ (Fintype.card ι - 1) := fun A β hβ i x hx => by
    rw [auctionMechanism_Q hβ i hx, ite_eq_left hx.1]
  have hQ₁ := hQ (firstPrice ι 0) _ h2
  have hQ₂ := hQ (secondPrice ι 0) _ h4
  have hT₁ : ∀ i, K₁.T (fun _ => D₀) i D₀.lo = 0 := fun i => by
    have h5 := h1.2 i
    rw [DirectMechanism.U, (Q_lowest_eq_zero (A := firstPrice ι 0) h2 i).1] at h5
    linarith
  have hT₂ : ∀ i, K₂.T (fun _ => D₀) i D₀.lo = 0 := fun i => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(Q_lowest_eq_zero (A := secondPrice ι 0) h4 i).2] with y hy
    change (secondPrice ι 0).payment _ i = 0
    rw [Krishna.PrivateValues.secondPrice_payment]
    exact mul_eq_zero_of_left hy _
  have hR := DirectMechanism.revenue_equivalence h1.1.ic h3.ic
    (fun i x hx => (hQ₁ i x hx).trans (hQ₂ i x hx).symm) fun i => (hT₁ i).trans (hT₂ i).symm
  exact ⟨e1, secondPrice_isEquilibrium _ 0, fun i x hx => ⟨hQ₁ i x hx, hQ₂ i x hx⟩,
    fun i => ⟨hT₁ i, hT₂ i⟩, hR.1, hR.2 h1.1.admissible h3.admissible⟩

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The all-pay auction (Problem 3.6 (a))

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.6, Problem (a) (p. 75). The
buyers' types have the same distribution function `F` on `[lo, hi]`, `lo ≥ 0`, and there are `N ≥ 2`
buyers. The highest bidder gets the good and all bidders pay their bids.

* `problem_3_a_necessary`: by revenue equivalence, in every Bayesian Nash equilibrium that gives the
  good to the highest type, type `x` bids `x F(x)^(N-1) - ∫_lo^x F(t)^(N-1) dt`.
* `problem_3_a_equilibrium`: these bids form an equilibrium, against all other bids, and the highest
  type wins. `problem_3_a_revenue`: the expected revenue is that of the second-price auction.
* `problem_3_a_uniform`: with two buyers and uniform values on `[0, 1]` the bid is `x^2 / 2`.

A negative bid never wins and pays nothing. The lowest type wins with probability zero, and so it
may make any bid that is not positive.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (ofFormat)
open Krishna.PrivateValues (Format winProb secondPrice)

/-- The all-pay auction: the highest bidder gets the good, and every bidder pays his bid. Negative
bids never win, and nothing is paid for them. -/
def allPayAuction (ι : Type*) : Format ι where
  reserve := 0
  payWin b i := max (b i) 0
  payLose b i := max (b i) 0

variable {D₀ : TypeDensity} {N : ℕ}

/-- The equilibrium bid in the all-pay auction, `β(x) = x F(x)^(N-1) - ∫_lo^x F(t)^(N-1) dt`. -/
noncomputable def allPayBid (D₀ : TypeDensity) (N : ℕ) (x : ℝ) : ℝ :=
  x * rivalPower D₀ N x - ∫ t in D₀.lo..x, rivalPower D₀ N t

theorem allPayBid_continuous (D₀ : TypeDensity) (N : ℕ) : Continuous (allPayBid D₀ N) :=
  (continuous_id.mul (rivalPower_continuous D₀ N)).sub
    (intervalIntegral.continuous_primitive (rivalPower_intervalIntegrable D₀ N) D₀.lo)

theorem allPayBid_lo (hN : 2 ≤ N) : allPayBid D₀ N D₀.lo = 0 := by
  rw [allPayBid, rivalPower_lo hN, intervalIntegral.integral_same]; ring

theorem allPayBid_strictMonoOn (hN : 2 ≤ N) (h0 : 0 ≤ D₀.lo) :
    StrictMonoOn (allPayBid D₀ N) (Set.Icc D₀.lo D₀.hi) := fun a ha b hb hab => by
  have h1 := (rivalPower_integral_bounds hN ha hb hab).2
  rw [← rivalPower_integral_sub D₀ N D₀.lo] at h1
  have h2 := mul_nonneg (h0.trans ha.1)
    (sub_nonneg.2 ((rivalPower_strictMonoOn (D₀ := D₀) hN).monotoneOn ha hb hab.le))
  simp only [allPayBid]
  linarith

theorem allPayBid_nonneg (hN : 2 ≤ N) (h0 : 0 ≤ D₀.lo) {x : ℝ} (hx : x ∈ Set.Icc D₀.lo D₀.hi) :
    0 ≤ allPayBid D₀ N x := by
  rw [← allPayBid_lo (D₀ := D₀) hN]
  exact (allPayBid_strictMonoOn hN h0).monotoneOn (lo_mem D₀) hx hx.1

theorem allPayBid_separates (hN : 2 ≤ N) (h0 : 0 ≤ D₀.lo) :
    Separates (allPayBid D₀ N) (Set.Icc D₀.lo D₀.hi) 0 D₀.lo :=
  ⟨fun _ hx => ⟨fun _ => hx.1, fun _ => allPayBid_nonneg hN h0 hx⟩,
    fun _ hx _ hy _ h => allPayBid_strictMonoOn hN h0 hx hy h⟩

variable {ι : Type*} [Fintype ι]

theorem allPayAuction_payment (b : ι → ℝ) (i : ι) :
    (allPayAuction ι).payment b i = max (b i) 0 := by
  simp only [Format.payment, allPayAuction]; ring

omit [Fintype ι] in
theorem allPayAuction_isMeasurable : (allPayAuction ι).IsMeasurable :=
  ⟨fun i => (measurable_pi_apply i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

variable [DecidableEq ι]

/-- The payoff of a bid in the all-pay auction: the value times the probability of winning, less the
bid. -/
theorem allPay_interimPayoff (D : ι → TypeDensity) {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (i : ι) (x b : ℝ) : (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x b =
      x * (∫ y, winProb 0 (Function.update (fun j => β j (y j)) i b) i ∂prior D) - max b 0 := by
  have := isProbabilityMeasure_prior D
  have hm : Measurable fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i b) i :=
    (Krishna.PrivateValues.measurable_winProb 0 i).comp (((measurable_replace i).comp
      measurable_prodMk_left).comp (measurable_pi_iff.2 fun j =>
        (hβ j).comp (measurable_pi_apply j)))
  have h1 : Integrable (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i b) i)
      (prior D) := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    exact Krishna.PrivateValues.winProb_le_one _ _ _)
  have h2 : (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x b =
      ∫ y, (x * winProb 0 (Function.update (fun j => β j (y j)) i b) i - max b 0) ∂prior D := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change winProb 0 _ i * x - (allPayAuction ι).payment _ i = _
    rw [allPayAuction_payment, Function.update_self]
    ring
  rw [h2, integral_sub (h1.const_mul x) (integrable_const _), integral_const_mul]
  simp

/-- A nonpositive bid has a nonnegative payoff for a buyer with a nonnegative value. -/
theorem allPay_payoff_zero_nonneg (D : ι → TypeDensity) {β : ι → ℝ → ℝ}
    (hβ : ∀ i, Measurable (β i)) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x 0 := by
  rw [allPay_interimPayoff D hβ, max_self, sub_zero]
  exact mul_nonneg hx (winChance_mem D 0 hβ i 0).1

/-- The direct mechanism of an equilibrium of the all-pay auction is a feasible auction, with
interim payments `max(β_i(x), 0)`. -/
theorem allPay_isFeasible {D : ι → TypeDensity} (h0 : ∀ i, 0 ≤ (D i).lo) {β : ι → ℝ → ℝ}
    (hβ : ∀ i, Measurable (β i)) (h : (ofFormat (allPayAuction ι)).IsEquilibrium (env D) β) :
    IsFeasibleAuction D (auctionMechanism (allPayAuction ι) β) ∧
      ∀ i x, (auctionMechanism (allPayAuction ι) β).T D i x = max (β i x) 0 := by
  have := isProbabilityMeasure_prior D
  have hpos : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      0 ≤ (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x (β i x) := fun i x hx =>
    (allPay_payoff_zero_nonneg D hβ i ((h0 i).trans hx.1)).trans (h i x hx 0)
  have hA : (auctionMechanism (allPayAuction ι) β).IsAdmissible D := by
    refine auctionMechanism_isAdmissible allPayAuction_isMeasurable hβ
      (B := ∑ j, (D j).hi) fun i x hx b hb => ?_
    have h1 := hpos i x hx
    rw [allPay_interimPayoff D hβ] at h1
    have h2 := winChance_mem D 0 hβ i (β i x)
    have h3 : x * (∫ y, winProb 0 (Function.update (fun j => β j (y j)) i (β i x)) i
        ∂prior D) ≤ x := mul_le_of_le_one_right ((h0 i).trans hx.1) h2.2
    rw [allPayAuction_payment, hb, abs_of_nonneg (le_max_right _ _)]
    have h4 : (D i).hi ≤ ∑ j, (D j).hi := Finset.single_le_sum
      (f := fun j => (D j).hi) (fun j _ => (h0 j).trans (D j).lo_lt_hi.le) (Finset.mem_univ i)
    linarith [hx.2]
  refine ⟨⟨hA, fun θ _ => winProb_mem_saleAlloc _ _, isIC_of_isEquilibrium hA h,
    DirectMechanism.isIR_iff_forall.2 fun i x hx => ?_⟩, fun i x => ?_⟩
  · rw [auctionMechanism_U hA i hx]
    exact hpos i x hx
  · have h1 : ∀ y : ι → ℝ, (auctionMechanism (allPayAuction ι) β).t (Function.update y i x) i =
        max (β i x) 0 := fun y => by
      change (allPayAuction ι).payment _ i = _
      rw [allPayAuction_payment, Function.update_self]
    simp only [DirectMechanism.T, h1]
    simp

variable [Nontrivial ι]

/-- **Problem 3.6 (a)** (Börgers, p. 75), the bids. Let `β` be a Bayesian Nash equilibrium of the
all-pay auction with `N ≥ 2` symmetric buyers in which the buyer with the highest type gets the good
with probability one. The equilibrium need not be symmetric. By revenue equivalence every type `x`
pays `β_i(x) = x F(x)^(N-1) - ∫_lo^x F(t)^(N-1) dt`. Only the lowest type may also make a negative
bid, for which it pays nothing. -/
theorem problem_3_a_necessary (h0 : 0 ≤ D₀.lo) {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (h : (ofFormat (allPayAuction ι)).IsEquilibrium (env fun _ => D₀) β)
    (hq : ∀ᵐ θ ∂prior (fun _ : ι => D₀), winProb 0 (fun j => β j (θ j)) = welfareRule θ) (i : ι) :
    (∀ x ∈ Set.Icc D₀.lo D₀.hi, max (β i x) 0 = allPayBid D₀ (Fintype.card ι) x) ∧
      ∀ x ∈ Set.Ioc D₀.lo D₀.hi, β i x = allPayBid D₀ (Fintype.card ι) x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨hK, hT⟩ := allPay_isFeasible (fun _ => h0) hβ h
  set K := auctionMechanism (allPayAuction ι) β
  have hlo : rivalsCdf (fun _ : ι => D₀) i D₀.lo = 0 := rivalsCdf_lowest D₀ i
  have hhi : rivalsCdf (fun _ : ι => D₀) i D₀.hi = 1 := by
    rw [rivalsCdf_eq_rivalPower, rivalPower_hi]
  have hQ' : ∀ x ∈ Set.Icc D₀.lo D₀.hi, K.Q (fun _ => D₀) i x =
      rivalPower D₀ (Fintype.card ι) x := fun x hx => by
    rw [Q_eq_rivalsCdf_all hK hq hlo hhi hx, rivalsCdf_eq_rivalPower]
  have hU : K.U (fun _ => D₀) i D₀.lo = 0 := by
    refine le_antisymm ?_ (hK.U_lowest_nonneg i)
    rw [DirectMechanism.U, hQ' _ (lo_mem D₀), rivalPower_lo hN, hT, mul_zero, zero_sub]
    exact neg_nonpos.2 (le_max_right _ _)
  have h1 : ∀ x ∈ Set.Icc D₀.lo D₀.hi, max (β i x) 0 = allPayBid D₀ (Fintype.card ι) x :=
    fun x hx => by
      rw [← hT i x, hK.payment_le i hx, hU, sub_zero, hQ' x hx, allPayBid]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx.1] at ht
      exact hQ' t ⟨ht.1, ht.2.trans hx.2⟩
  refine ⟨h1, fun x hx => ?_⟩
  have h2 : 0 < allPayBid D₀ (Fintype.card ι) x := by
    rw [← allPayBid_lo (D₀ := D₀) hN]
    exact allPayBid_strictMonoOn hN h0 (lo_mem D₀) ⟨hx.1.le, hx.2⟩ hx.1
  have h3 := h1 x ⟨hx.1.le, hx.2⟩
  rcases max_cases (β i x) 0 with h4 | h4
  · rw [← h3, h4.1]
  · rw [h4.1] at h3; exact absurd h3 h2.ne

/-- **Problem 3.6 (a)** (Börgers, p. 75), existence. The bids found in `problem_3_a_necessary` form
a Bayesian Nash equilibrium of the all-pay auction: no type gains by any other bid. They are
strictly increasing in the type, and so the buyer with the highest type gets the good, almost
surely. -/
theorem problem_3_a_equilibrium (h0 : 0 ≤ D₀.lo) :
    (ofFormat (allPayAuction ι)).IsEquilibrium (env fun _ => D₀)
        (fun _ => allPayBid D₀ (Fintype.card ι)) ∧
      StrictMonoOn (allPayBid D₀ (Fintype.card ι)) (Set.Icc D₀.lo D₀.hi) ∧
      ∀ᵐ θ ∂prior (fun _ : ι => D₀),
        winProb 0 (fun j => allPayBid D₀ (Fintype.card ι) (θ j)) = welfareRule θ := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hs := allPayBid_separates (D₀ := D₀) hN h0
  have hm : ∀ _ : ι, Measurable (allPayBid D₀ (Fintype.card ι)) := fun _ =>
    (allPayBid_continuous D₀ _).measurable
  refine ⟨fun i x hx b => ?_, allPayBid_strictMonoOn hN h0, ?_⟩
  · have hx0 : 0 ≤ x := h0.trans hx.1
    have hpay : ∀ z ∈ Set.Icc D₀.lo D₀.hi, (ofFormat (allPayAuction ι)).interimPayoff
        (env fun _ => D₀) (fun _ => allPayBid D₀ (Fintype.card ι)) i x
          (allPayBid D₀ (Fintype.card ι) z) =
        rivalPower D₀ (Fintype.card ι) z * (x - z) +
          ∫ t in D₀.lo..z, rivalPower D₀ (Fintype.card ι) t := fun z hz => by
      rw [allPay_interimPayoff _ hm, interim_winProb hs i hz, ite_eq_left hz.1,
        rivalsCdf_eq_rivalPower, max_eq_left (allPayBid_nonneg hN h0 hz), allPayBid]
      ring
    have hle : ∀ z ∈ Set.Icc D₀.lo D₀.hi, (ofFormat (allPayAuction ι)).interimPayoff
        (env fun _ => D₀) (fun _ => allPayBid D₀ (Fintype.card ι)) i x
          (allPayBid D₀ (Fintype.card ι) z) ≤ (ofFormat (allPayAuction ι)).interimPayoff
        (env fun _ => D₀) (fun _ => allPayBid D₀ (Fintype.card ι)) i x
          (allPayBid D₀ (Fintype.card ι) x) := fun z hz => by
      rw [hpay z hz, hpay x hx, sub_self, mul_zero, zero_add]
      exact rivalPower_ic hN D₀.lo hx hz
    rcases lt_or_ge b 0 with hb | hb
    · -- a negative bid never wins
      refine le_trans ?_ (hle D₀.lo (lo_mem D₀))
      rw [allPayBid_lo hN, allPay_interimPayoff _ hm, max_eq_right hb.le, sub_zero]
      have h1 : ∀ y : ι → ℝ, winProb 0 (Function.update
          (fun j => allPayBid D₀ (Fintype.card ι) (y j)) i b) i = 0 := fun y =>
        Krishna.PrivateValues.winProb_of_lt_reserve (by rwa [Function.update_self])
      simp only [h1, integral_zero, mul_zero]
      exact allPay_payoff_zero_nonneg _ hm i hx0
    rcases le_or_gt b (allPayBid D₀ (Fintype.card ι) D₀.hi) with hb' | hb'
    · obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc D₀.lo_lt_hi.le
        (allPayBid_continuous D₀ (Fintype.card ι)).continuousOn
        ⟨(allPayBid_lo (D₀ := D₀) hN).trans_le hb, hb'⟩
      exact hle z hz
    · refine le_trans ?_ (hle D₀.hi (hi_mem D₀))
      rw [allPay_interimPayoff _ hm, allPay_interimPayoff _ hm,
        interim_winProb hs i (hi_mem D₀), ite_eq_left D₀.lo_lt_hi.le, rivalsCdf_eq_rivalPower,
        rivalPower_hi, max_eq_left hb, max_eq_left (allPayBid_nonneg hN h0 (hi_mem D₀))]
      have h1 := mul_le_mul_of_nonneg_left (winChance_mem (fun _ : ι => D₀) 0 hm i b).2 hx0
      linarith
  · filter_upwards [auctionMechanism_ae_eq (ι := ι) (A := allPayAuction ι) hs,
      ae_isProfile (fun _ : ι => D₀)] with θ h3 h4
    refine h3.trans ?_
    funext i
    simp [reserveRule, (h4 i).1]

/-- **Problem 3.6 (a)**, revenue: the equilibrium of the all-pay auction gives the seller the same
expected revenue as truthful bids in the second-price auction without a reserve price. -/
theorem problem_3_a_revenue (h0 : 0 ≤ D₀.lo) :
    (auctionMechanism (allPayAuction ι) fun _ => allPayBid D₀ (Fintype.card ι)).revenue
        (fun _ => D₀) =
      (auctionMechanism (secondPrice ι 0) fun _ x => x).revenue (fun _ => D₀) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : ∀ _ : ι, Measurable (allPayBid D₀ (Fintype.card ι)) := fun _ =>
    (allPayBid_continuous D₀ _).measurable
  obtain ⟨hK, hT⟩ := allPay_isFeasible (fun _ => h0) hm (problem_3_a_equilibrium (ι := ι) h0).1
  have hK' := secondPrice_isFeasible (fun _ : ι => D₀) 0
  have h4 : Separates (fun x => x) (Set.Icc D₀.lo D₀.hi) (secondPrice ι 0).reserve D₀.lo :=
    ⟨fun x hx => ⟨fun _ => hx.1, fun h => h0.trans h⟩, fun _ _ _ _ _ h => h⟩
  refine (DirectMechanism.revenue_equivalence hK.ic hK'.ic (fun i x hx => ?_) fun i => ?_).2
    hK.admissible hK'.admissible
  · rw [auctionMechanism_Q (A := allPayAuction ι) (allPayBid_separates hN h0) i hx,
      auctionMechanism_Q h4 i hx]
  · rw [hT, allPayBid_lo hN, max_self]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [(Q_lowest_eq_zero (A := secondPrice ι 0) h4 i).2] with y hy
    change (secondPrice ι 0).payment _ i = 0
    rw [Krishna.PrivateValues.secondPrice_payment]
    exact mul_eq_zero_of_left hy _

omit ι [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- With two buyers and values uniform on `[0, 1]` the bid in the all-pay auction is `x^2 / 2`. -/
theorem problem_3_a_uniform {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    allPayBid MWG.MechanismDesign.uniform01 2 x = x ^ 2 / 2 := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, rivalPower MWG.MechanismDesign.uniform01 2 t = t :=
    fun t ht => by simp [rivalPower, MWG.MechanismDesign.uniform01_cdf ht]
  have h2 : ∫ t in (0 : ℝ)..x, rivalPower MWG.MechanismDesign.uniform01 2 t = x ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => ?_, integral_id]
    · ring
    · rw [Set.uIcc_of_le hx.1] at ht
      exact h1 t ⟨ht.1, ht.2.trans hx.2⟩
  change x * rivalPower MWG.MechanismDesign.uniform01 2 x -
    ∫ t in (0 : ℝ)..x, rivalPower MWG.MechanismDesign.uniform01 2 t = _
  rw [h1 x hx, h2]
  ring

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions in which the winner pays a personal price

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.2 and 3.6, Problem (d).

In `thresholdMechanism p` buyer `i` gets the good if his report exceeds the price `p θ i`, which
depends on the reports of the others only, and then he pays this price. Telling the truth is
optimal whatever the others report (`thresholdMechanism_dominant`), and the mechanism is a feasible
auction in which the lowest types have utility zero (`thresholdMechanism_isFeasible`). It maximises
expected revenue if it follows the rule (3.7) (`thresholdMechanism_isRevenueOptimal`). The
second-price auction is the case in which `p θ i` is the highest report of the others; with prices
from the virtual valuations this gives an indirect implementation for asymmetric buyers.

`exists_mem_rectangle`: an event of probability one meets every open rectangle of types.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

/-- Buyer `i` gets the good at the price `p θ i` if his report is above it. -/
noncomputable def thresholdMechanism (p : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  q θ i := if p θ i < θ i then 1 else 0
  t θ i := if p θ i < θ i then p θ i else 0

/-- The conditions on the prices: the price of buyer `i` does not depend on his report, is bounded,
and is not below his lowest type; at most one buyer reports more than his price. -/
structure IsThreshold [DecidableEq ι] (D : ι → TypeDensity) (p : (ι → ℝ) → ι → ℝ) : Prop where
  measurable : ∀ i, Measurable fun θ => p θ i
  own : ∀ θ i z, p (Function.update θ i z) i = p θ i
  lowest_le : ∀ θ, IsProfile D θ → ∀ i, (D i).lo ≤ p θ i
  bounded : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |p θ i| ≤ B
  single : ∀ θ, IsProfile D θ → ∀ i j, i ≠ j → p θ i < θ i → ¬p θ j < θ j

variable [DecidableEq ι] {D : ι → TypeDensity} {p : (ι → ℝ) → ι → ℝ}

/-- The utility of value `x` from the report `z`. -/
theorem thresholdMechanism_utility (hp : IsThreshold D p) (θ : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (thresholdMechanism p).q (Function.update θ i z) i -
        (thresholdMechanism p).t (Function.update θ i z) i =
      if p θ i < z then x - p θ i else 0 := by
  simp only [thresholdMechanism, hp.own, Function.update_self]
  split_ifs <;> ring

/-- Whatever the others report, no report is better than the true value, whose utility is
`max (x - p, 0)`. -/
theorem thresholdMechanism_dominant (hp : IsThreshold D p) (θ : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (thresholdMechanism p).q (Function.update θ i z) i -
        (thresholdMechanism p).t (Function.update θ i z) i ≤
      x * (thresholdMechanism p).q (Function.update θ i x) i -
        (thresholdMechanism p).t (Function.update θ i x) i ∧
    0 ≤ x * (thresholdMechanism p).q (Function.update θ i x) i -
        (thresholdMechanism p).t (Function.update θ i x) i := by
  rw [thresholdMechanism_utility hp, thresholdMechanism_utility hp]
  constructor <;> split_ifs <;> linarith

variable [Fintype ι]

theorem thresholdMechanism_isAdmissible (hp : IsThreshold D p) :
    (thresholdMechanism p).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hs : ∀ i, MeasurableSet {θ : ι → ℝ | p θ i < θ i} := fun i =>
    measurableSet_lt (hp.measurable i) (measurable_pi_apply i)
  have hm : ∀ i, Measurable fun θ => (thresholdMechanism p).t θ i := fun i =>
    Measurable.ite (hs i) (hp.measurable i) measurable_const
  have hb : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |(thresholdMechanism p).t θ i| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hp.bounded i
    refine ⟨B, fun θ hθ => ?_⟩
    simp only [thresholdMechanism]
    split_ifs
    · exact hB θ hθ
    · rw [abs_zero]; exact (abs_nonneg _).trans (hB θ hθ)
  refine ⟨⟨fun i => Measurable.ite (hs i) measurable_const measurable_const, fun i =>
    ⟨1, fun θ _ => ?_⟩⟩, hm, fun i => ?_, fun i z hz => ?_⟩
  · simp only [thresholdMechanism]; split_ifs <;> simp
  · obtain ⟨B, hB⟩ := hb i
    exact Integrable.of_bound (hm i).aestronglyMeasurable B ((ae_isProfile D).mono hB)
  · obtain ⟨B, hB⟩ := hb i
    exact Integrable.of_bound ((hm i).comp ((measurable_replace i).comp
      measurable_prodMk_left)).aestronglyMeasurable B
      ((ae_isProfile_update D hz).mono fun y hy => hB _ hy)

/-- The mechanism is a feasible auction, and the lowest types have utility zero. -/
theorem thresholdMechanism_isFeasible (hp : IsThreshold D p) :
    IsFeasibleAuction D (thresholdMechanism p) ∧
      ∀ i, (thresholdMechanism p).U D i (D i).lo = 0 := by
  have hA := thresholdMechanism_isAdmissible hp
  have hU : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, (thresholdMechanism p).U D i x =
      (thresholdMechanism p).expectedUtility D i x x := fun i x hx =>
    (DirectMechanism.expectedUtility_eq hA x hx).symm
  have hi : ∀ i x, ∀ z ∈ Set.Icc (D i).lo (D i).hi, Integrable (fun y =>
      x * (thresholdMechanism p).q (Function.update y i z) i -
        (thresholdMechanism p).t (Function.update y i z) i) (prior D) := fun i x z hz =>
    ((hA.rule.integrable_interim hz).const_mul x).sub (hA.interim_t i z hz)
  refine ⟨⟨hA, fun θ hθ => ⟨fun i => ?_, ?_⟩, ?_, ?_⟩, fun i => ?_⟩
  · simp only [thresholdMechanism]; split_ifs <;> simp
  · change ∑ i, (if p θ i < θ i then (1 : ℝ) else 0) ≤ 1
    by_cases h : ∃ i, p θ i < θ i
    · obtain ⟨i, h1⟩ := h
      rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (hp.single θ hθ i j hj.symm h1))
        (by simp)]
      rw [ite_eq_left h1]
    · push Not at h
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (h i).not_gt]
      exact zero_le_one
  · refine (DirectMechanism.isIC_iff_equilibrium hA).2 fun i x hx z hz => ?_
    exact integral_mono (hi i x z hz) (hi i x x hx) fun y =>
      (thresholdMechanism_dominant hp y i x z).1
  · refine DirectMechanism.isIR_iff_forall.2 fun i x hx => ?_
    rw [hU i x hx]
    exact integral_nonneg fun y => (thresholdMechanism_dominant hp y i x x).2
  · rw [hU i _ (lo_mem _)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_isProfile D] with y hy
    exact (thresholdMechanism_utility hp y i _ _).trans
      (ite_eq_right (hp.lowest_le y hy i).not_gt)

/-- If the good goes to the buyer with the highest positive virtual valuation, the mechanism
maximises expected revenue. -/
theorem thresholdMechanism_isRevenueOptimal (hD : IsRegular D) (hp : IsThreshold D p)
    (hq : ∀ᵐ θ ∂prior D, (thresholdMechanism p).q θ = revenueRule D θ) :
    IsRevenueOptimal D (thresholdMechanism p) := by
  obtain ⟨hK, h0⟩ := thresholdMechanism_isFeasible hp
  refine (proposition_3_4_iff hD hK).2 ⟨hq, fun i x hx => ?_⟩
  rw [hK.payment_le i hx, h0 i, sub_zero]

omit [DecidableEq ι] in
/-- An event of probability one contains a point of every open rectangle of types. -/
theorem exists_mem_rectangle (D : ι → TypeDensity) {a b : ι → ℝ} (ha : ∀ i, (D i).lo ≤ a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ (D i).hi) {P : (ι → ℝ) → Prop}
    (hP : ∀ᵐ θ ∂prior D, P θ) : ∃ θ, (∀ i, θ i ∈ Set.Ioo (a i) (b i)) ∧ IsProfile D θ ∧ P θ := by
  have := fun j => (D j).isProbabilityMeasure
  by_contra hc
  push Not at hc
  have h1 : prior D (Set.univ.pi fun i => Set.Ioo (a i) (b i)) = 0 := by
    refine measure_mono_null (fun θ hθ => ?_) hP
    have h2 : ∀ i, θ i ∈ Set.Ioo (a i) (b i) := fun i => hθ i (Set.mem_univ i)
    exact hc θ h2 fun i => ⟨(ha i).trans (h2 i).1.le, (h2 i).2.le.trans (hb i)⟩
  rw [prior, Measure.pi_pi, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, _, h2⟩ := h1
  exact ((D i).measure_Ioo_pos (ha i) (hab i) (hb i)).ne' h2

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 3.1: two buyers with uniform values

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.6, Example 3.1
(pp. 43-44). Two buyers have values uniform on `[0, 1]` (`twoUniform`).

* `example_3_1_virtual`, `equation_3_9`, `equation_3_10`, `equation_3_11`.
* `example_3_1`: a feasible auction maximises expected revenue iff the good goes to the buyer with
  the higher value, provided that this value is above `1/2`.
* `example_3_1_auctions`: the first- and second-price auctions with reserve price `1/2` maximise
  expected revenue, and those with reserve price `0` maximise expected welfare;
  `example_3_1_bids` has the bids in the first-price auctions.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01)
open Krishna.PrivateValues (secondPrice firstPrice)

/-- **(3.9)** (Börgers, p. 43): `ψ_i(θ_i) = 2 θ_i - 1`. -/
theorem equation_3_9 (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (twoUniform i).virtualValue x = 2 * x - 1 :=
  MWG.MechanismDesign.oa_uniform01_virtualValue hx

/-- **(3.10)** (Börgers, p. 43): `ψ_i(θ_i) < 0` iff `θ_i < 1/2`. -/
theorem equation_3_10 (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (twoUniform i).virtualValue x < 0 ↔ x < 1 / 2 := by
  rw [equation_3_9 i hx]
  constructor <;> intro h <;> linarith

/-- **(3.11)** (Börgers, p. 43): `ψ_1(θ_1) > ψ_2(θ_2)` iff `θ_1 > θ_2`. -/
theorem equation_3_11 {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (twoUniform 1).virtualValue y < (twoUniform 0).virtualValue x ↔ y < x := by
  rw [equation_3_9 0 hx, equation_3_9 1 hy]
  constructor <;> intro h <;> linarith

theorem uniform01_virtual_strictMonoOn :
    StrictMonoOn uniform01.virtualValue (Set.Icc uniform01.lo uniform01.hi) :=
  fun a ha b hb hab => by
    have h1 : uniform01.virtualValue a = 2 * a - 1 := equation_3_9 0 ha
    have h2 : uniform01.virtualValue b = 2 * b - 1 := equation_3_9 0 hb
    rw [h1, h2]; linarith

/-- Börgers, p. 43: Assumption 3.1 holds in Example 3.1. -/
theorem example_3_1_assumption : Assumption31 twoUniform := fun _ => uniform01_virtual_strictMonoOn

/-- The reserve price `ψ⁻¹(0)` is `1/2`. -/
theorem example_3_1_reserve : IsReserveType uniform01 (1 / 2) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine isReserveType_of_zero uniform01_virtual_strictMonoOn h ?_
  exact (equation_3_9 0 h).trans (by norm_num)

/-- **Example 3.1** (Börgers, pp. 43-44). A feasible auction maximises expected revenue iff,
outside a set of probability zero, buyer `i` gets the good if his value is above `1/2` and above the
value of the other buyer, and not otherwise, and the interim payments are (3.3). -/
theorem example_3_1 {K : DirectMechanism (Fin 2)} (hK : IsFeasibleAuction twoUniform K) :
    IsRevenueOptimal twoUniform K ↔
      (∀ᵐ θ ∂prior twoUniform,
        K.q θ 0 = (if 1 / 2 < θ 0 ∧ θ 1 < θ 0 then 1 else 0) ∧
        K.q θ 1 = if 1 / 2 < θ 1 ∧ θ 0 < θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        K.T twoUniform i x = x * K.Q twoUniform i x - ∫ s in (0 : ℝ)..x, K.Q twoUniform i s := by
  rw [proposition_3_4_iff example_3_1_assumption.isRegular hK]
  refine and_congr (eventually_congr ?_) Iff.rfl
  filter_upwards [ae_isProfile twoUniform] with θ hθ
  have h0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
  have h1 : θ 1 ∈ Set.Icc (0 : ℝ) 1 := hθ 1
  have e0 : revenueRule twoUniform θ 0 = if 1 / 2 < θ 0 ∧ θ 1 < θ 0 then 1 else 0 := by
    split_ifs with h
    · refine winnerRule_eq_one (by rw [equation_3_9 0 h0]; linarith [h.1]) fun j hj => ?_
      obtain rfl : j = 1 := by omega
      exact (equation_3_11 h0 h1).2 h.2
    · refine winnerRule_eq_zero fun h' => h ⟨?_, (equation_3_11 h0 h1).1 (h'.2 1 (by decide))⟩
      have := h'.1
      rw [equation_3_9 0 h0] at this
      linarith
  have e1 : revenueRule twoUniform θ 1 = if 1 / 2 < θ 1 ∧ θ 0 < θ 1 then 1 else 0 := by
    split_ifs with h
    · refine winnerRule_eq_one (by rw [equation_3_9 1 h1]; linarith [h.1]) fun j hj => ?_
      obtain rfl : j = 0 := by omega
      exact (equation_3_11 h1 h0).2 h.2
    · refine winnerRule_eq_zero fun h' => h ⟨?_, (equation_3_11 h1 h0).1 (h'.2 0 (by decide))⟩
      have := h'.1
      rw [equation_3_9 1 h1] at this
      linarith
  rw [← e0, ← e1]
  exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => funext fun i => by
    fin_cases i
    · exact h.1
    · exact h.2⟩

/-- Börgers, p. 43: the revenue-maximising mechanism sometimes does not sell the good. In
Example 3.1 no optimal auction sells it when both values are below `1/2`, which has positive
probability. -/
theorem example_3_1_not_sold {K : DirectMechanism (Fin 2)} (hK : IsRevenueOptimal twoUniform K) :
    ¬∀ᵐ θ ∂prior twoUniform, ¬(θ 0 < 1 / 2 ∧ θ 1 < 1 / 2 ∧ ∀ i, K.q θ i = 0) := by
  intro hc
  obtain ⟨θ, h1, -, h2, h3, h4⟩ := exists_mem_rectangle twoUniform (a := fun _ => 0)
    (b := fun _ => 1 / 2) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => by change (1 / 2 : ℝ) ≤ 1; norm_num) (hc.and ((example_3_1 hK.1).1 hK).1)
  refine h2 ⟨(h1 0).2, (h1 1).2, fun i => ?_⟩
  fin_cases i
  · exact h3.trans (ite_eq_right fun h => absurd h.1 (h1 0).2.not_gt)
  · exact h4.trans (ite_eq_right fun h => absurd h.1 (h1 1).2.not_gt)

/-- **Example 3.1**, implementation (Börgers, p. 44). The first- and the second-price auction with
reserve price `1/2` maximise expected revenue, and the first- and the second-price auction with
reserve price `0` maximise expected welfare. The bids are the equilibrium bids `firstPriceBid`, and
the true values. -/
theorem example_3_1_auctions :
    IsRevenueOptimal twoUniform
        (auctionMechanism (firstPrice (Fin 2) (1 / 2)) fun _ => firstPriceBid uniform01 2 (1 / 2)) ∧
      IsRevenueOptimal twoUniform (auctionMechanism (secondPrice (Fin 2) (1 / 2)) fun _ x => x) ∧
      IsWelfareOptimal twoUniform
        (auctionMechanism (firstPrice (Fin 2) 0) fun _ => firstPriceBid uniform01 2 0) ∧
      IsWelfareOptimal twoUniform (auctionMechanism (secondPrice (Fin 2) 0) fun _ x => x) :=
  ⟨claim_3_2_first_price_revenue (ι := Fin 2) uniform01_virtual_strictMonoOn example_3_1_reserve,
    claim_3_2_second_price_revenue uniform01_virtual_strictMonoOn example_3_1_reserve,
    claim_3_2_first_price_welfare (ι := Fin 2) (D₀ := uniform01) le_rfl,
    claim_3_2_second_price_welfare fun _ => le_rfl⟩

/-- The equilibrium bids in the first-price auctions of Example 3.1: `x / 2` without a reserve
price, and `x / 2 + 1 / (8 x)` for the values `x ≥ 1/2` with the reserve price `1/2`. -/
theorem example_3_1_bids :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, firstPriceBid uniform01 2 0 x = x / 2) ∧
      ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, firstPriceBid uniform01 2 (1 / 2) x = x / 2 + 1 / (8 * x) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, rivalPower uniform01 2 t = t :=
    fun t ht => by simp [rivalPower, MWG.MechanismDesign.uniform01_cdf ht]
  have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, s ≤ x →
      ∫ t in s..x, rivalPower uniform01 2 t = (x ^ 2 - s ^ 2) / 2 := fun s hs x hx hsx => by
    rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => ?_, integral_id]
    rw [Set.uIcc_of_le hsx] at ht
    exact h1 t ⟨hs.1.trans ht.1, ht.2.trans hx.2⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, firstPriceBid_of_le le_rfl]; norm_num
    · rw [firstPriceBid, ite_eq_right h.not_ge, h2 0 h0 x hx hx.1, h1 x hx]
      field_simp
      ring
  · intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hh.1.trans hx.1, hx.2⟩
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, firstPriceBid_of_le le_rfl]; norm_num
    · have h3 : 0 < x := by linarith
      rw [firstPriceBid, ite_eq_right h.not_ge, h2 _ hh x hx' hx.1, h1 x hx']
      field_simp
      ring

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 3.2: two buyers with different distributions

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.6, Example 3.2
(pp. 44-45). The distribution functions are `F_1(x) = x^2` and `F_2(x) = 2x - x^2` on `[0, 1]`.
Buyer `0` here is buyer 1 of the book, and buyer `1` is buyer 2.

The densities `2x` and `2 - 2x` vanish at `0` and at `1`, so the assumption `f_i > 0` on `[0, 1]`
of Section 3.2 fails (`example_3_2_density_printed_false`). We change each density at this single
point, which does not change the distribution (`example_3_2_cdf`). Then `ψ_1(x)` tends to `-∞` as
`x → 0`, and so Assumption 3.1 fails on `[0, 1]` whatever the density at `0` is
(`example_3_2_regular_printed_false`); it holds on `(0, 1]` (`example_3_2_regular`), which is
enough for Proposition 3.4 (`proposition_3_4_iff`).

* `equation_3_12`, …, `equation_3_16`, `example_3_2`: the optimal auction (Figure 3.1);
  `example_3_2_bias`, `example_3_2_inefficient`: it is biased against buyer 1.
* `example_3_2_welfare_second_price`, `example_3_2_welfare_first_price`: the second-price auction
  maximises expected welfare; no equilibrium of the first-price auction does.
* `example_3_2_handicap`: an auction with a handicap that maximises expected revenue
  (Problem (d)).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (ofFormat)
open Krishna.PrivateValues (winProb secondPrice firstPrice)

/-! ### The distributions -/

/-- The density `2x` on `[0, 1]`, with the value `1` at `x = 0`. -/
noncomputable def highDens : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator fun x => if x = 0 then 1 else 2 * x

/-- The density `2 - 2x` on `[0, 1]`, with the value `1` at `x = 1`. -/
noncomputable def lowDens : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator fun x => if x = 1 then 1 else 2 - 2 * x

theorem highDens_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, highDens s = x ^ 2 := by
  rw [intervalIntegral.integral_congr_ae (g := fun s => 2 * s)
    (Eventually.of_forall fun s hs => ?_)]
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · rw [Set.uIoc_of_le hx.1] at hs
    rw [highDens, Set.indicator_of_mem (show s ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hs.1.le, hs.2.trans hx.2⟩), ite_eq_right hs.1.ne']

theorem lowDens_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, lowDens s = 2 * x - x ^ 2 := by
  have h1 : ∀ᵐ s : ℝ, s ≠ 1 := compl_mem_ae_iff.2 (measure_singleton 1)
  have h2 : IntervalIntegrable (fun s : ℝ => 2 * s) volume 0 x :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr_ae (g := fun s => 2 - 2 * s) (h1.mono fun s h hs => ?_)]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [Set.uIoc_of_le hx.1] at hs
    rw [lowDens, Set.indicator_of_mem (show s ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hs.1.le, hs.2.trans hx.2⟩), ite_eq_right h]

/-- The distribution `F(x) = x^2` on `[0, 1]`. -/
noncomputable def highDist : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := highDens
  measurable_dens := (Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.mul measurable_id)).indicator measurableSet_Icc
  dens_pos x hx := by
    rw [highDens, Set.indicator_of_mem hx]
    split_ifs with h
    · exact one_pos
    · have := lt_of_le_of_ne hx.1 (Ne.symm h)
      positivity
  dens_eq_zero _ hx := Set.indicator_of_notMem hx _
  integral_dens := by rw [highDens_integral ⟨zero_le_one, le_rfl⟩]; norm_num

/-- The distribution `F(x) = 2x - x^2` on `[0, 1]`. -/
noncomputable def lowDist : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  dens := lowDens
  measurable_dens := (Measurable.ite (measurableSet_singleton 1) measurable_const
    (measurable_const.sub (measurable_const.mul measurable_id))).indicator measurableSet_Icc
  dens_pos x hx := by
    rw [lowDens, Set.indicator_of_mem hx]
    split_ifs with h
    · exact one_pos
    · have := lt_of_le_of_ne hx.2 h
      linarith
  dens_eq_zero _ hx := Set.indicator_of_notMem hx _
  integral_dens := by rw [lowDens_integral ⟨zero_le_one, le_rfl⟩]; norm_num

/-- The distributions of Example 3.2 (Börgers, p. 44). -/
noncomputable def asymmetric (i : Fin 2) : TypeDensity := if i = 0 then highDist else lowDist

theorem asymmetric_zero : asymmetric 0 = highDist := rfl

theorem asymmetric_one : asymmetric 1 = lowDist := rfl

theorem asymmetric_lo (i : Fin 2) : (asymmetric i).lo = 0 := by fin_cases i <;> rfl

theorem asymmetric_hi (i : Fin 2) : (asymmetric i).hi = 1 := by fin_cases i <;> rfl

/-- **Example 3.2** (Börgers, p. 44), the distribution functions `F_1(x) = x^2` and
`F_2(x) = 2x - x^2`. -/
theorem example_3_2_cdf {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (asymmetric 0).cdf x = x ^ 2 ∧ (asymmetric 1).cdf x = 2 * x - x ^ 2 :=
  ⟨highDens_integral hx, lowDens_integral hx⟩

/-- Börgers, p. 44: "player 1 is more likely to have high values than player 2". For every `x`
inside `[0, 1]` the value of buyer 1 is above `x` with a larger probability. -/
theorem example_3_2_dominance {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - (asymmetric 1).cdf x < 1 - (asymmetric 0).cdf x := by
  rw [(example_3_2_cdf ⟨hx.1.le, hx.2.le⟩).1, (example_3_2_cdf ⟨hx.1.le, hx.2.le⟩).2]
  nlinarith [mul_pos hx.1 (sub_pos.2 hx.2)]

/-- **Example 3.2 violates the assumptions of Section 3.2** (Börgers, pp. 32, 44). No density that
is positive on `[0, 1]` equals `2x` there, and none equals `2 - 2x`. -/
theorem example_3_2_density_printed_false :
    (¬∃ D : TypeDensity, D.lo = 0 ∧ D.hi = 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, D.dens x = 2 * x) ∧
      ¬∃ D : TypeDensity, D.lo = 0 ∧ D.hi = 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, D.dens x = 2 - 2 * x := by
  constructor
  · rintro ⟨D, h0, h1, h⟩
    have h2 := D.dens_pos 0 ⟨h0.le, by rw [h1]; exact zero_le_one⟩
    rw [h 0 ⟨le_rfl, zero_le_one⟩] at h2
    norm_num at h2
  · rintro ⟨D, h0, h1, h⟩
    have h2 := D.dens_pos 1 ⟨by rw [h0]; exact zero_le_one, h1.ge⟩
    rw [h 1 ⟨zero_le_one, le_rfl⟩] at h2
    norm_num at h2

/-! ### Virtual valuations -/

/-- **(3.12)** (Börgers, p. 44): `ψ_1(θ_1) = (3/2) θ_1 - 1 / (2 θ_1)`, for `θ_1 > 0`. -/
theorem equation_3_12 {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (asymmetric 0).virtualValue x = 3 / 2 * x - 1 / (2 * x) := by
  have h1 : (asymmetric 0).dens x = 2 * x := by
    change highDens x = _
    rw [highDens, Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩),
      ite_eq_right hx.1.ne']
  rw [equation_3_6, (example_3_2_cdf ⟨hx.1.le, hx.2⟩).1, h1]
  have := hx.1
  field_simp
  ring

/-- **(3.13)** (Börgers, p. 44): `ψ_2(θ_2) = (3/2) θ_2 - 1/2`. -/
theorem equation_3_13 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (asymmetric 1).virtualValue x = 3 / 2 * x - 1 / 2 := by
  rw [equation_3_6, (example_3_2_cdf hx).2]
  rcases hx.2.eq_or_lt with h | h
  · rw [h]; norm_num
  · have h1 : (asymmetric 1).dens x = 2 - 2 * x := by
      change lowDens x = _
      rw [lowDens, Set.indicator_of_mem hx, ite_eq_right h.ne]
    rw [h1]
    have h2 : (2 : ℝ) - 2 * x ≠ 0 := by linarith
    field_simp
    ring

/-- The value of buyer 2 that has the same virtual valuation as the value `x` of buyer 1:
`g(x) = x - 1 / (3x) + 1/3`, the right side of (3.16). -/
noncomputable def rivalValue (x : ℝ) : ℝ := x - 1 / (3 * x) + 1 / 3

theorem highVirtual_eq {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (asymmetric 0).virtualValue x = 3 / 2 * (rivalValue x - 1 / 3) := by
  rw [equation_3_12 hx, rivalValue]
  have := hx.1
  field_simp
  ring

/-- **(3.14)** (Börgers, p. 44): `ψ_1(θ_1) < 0` iff `θ_1 < √(1/3)`, for `θ_1 > 0`. -/
theorem equation_3_14 {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ((asymmetric 0).virtualValue x < 0 ↔ x < √(1 / 3)) ∧
      (0 < (asymmetric 0).virtualValue x ↔ √(1 / 3) < x) := by
  have h0 := hx.1
  have h1 : (asymmetric 0).virtualValue x = (x ^ 2 - 1 / 3) * (3 / (2 * x)) := by
    rw [equation_3_12 hx]; field_simp
  have h2 : 0 < 3 / (2 * x) := by positivity
  rw [h1, Real.lt_sqrt h0.le, Real.sqrt_lt' h0, mul_pos_iff_of_pos_right h2, sub_pos]
  refine ⟨⟨fun h => ?_, fun h => mul_neg_of_neg_of_pos (sub_neg.2 h) h2⟩, Iff.rfl⟩
  by_contra hc
  exact absurd (mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) h2.le) h.not_ge

/-- **(3.15)** (Börgers, p. 44): `ψ_2(θ_2) < 0` iff `θ_2 < 1/3`. -/
theorem equation_3_15 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((asymmetric 1).virtualValue x < 0 ↔ x < 1 / 3) ∧
      (0 < (asymmetric 1).virtualValue x ↔ 1 / 3 < x) := by
  rw [equation_3_13 hx]
  constructor <;> constructor <;> intro h <;> linarith

/-- **(3.16)** (Börgers, p. 44): `ψ_1(θ_1) > ψ_2(θ_2)` iff `θ_2 < θ_1 - 1 / (3 θ_1) + 1/3`, for
`θ_1 > 0`; and the same with the opposite inequalities. -/
theorem equation_3_16 {x y : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ((asymmetric 1).virtualValue y < (asymmetric 0).virtualValue x ↔
        y < x - 1 / (3 * x) + 1 / 3) ∧
      ((asymmetric 0).virtualValue x < (asymmetric 1).virtualValue y ↔
        x - 1 / (3 * x) + 1 / 3 < y) := by
  rw [highVirtual_eq hx, equation_3_13 hy, rivalValue]
  constructor <;> constructor <;> intro h <;> linarith

/-- Regularity in Example 3.2 (Börgers, p. 44): both virtual valuations are strictly increasing on
`(0, 1]`. -/
theorem example_3_2_regular : IsRegular asymmetric := by
  intro i
  rw [asymmetric_lo, asymmetric_hi]
  intro a ha b hb hab
  fin_cases i
  · change (asymmetric 0).virtualValue a < (asymmetric 0).virtualValue b
    rw [equation_3_12 ha, equation_3_12 hb]
    have h1 : 1 / (2 * b) < 1 / (2 * a) :=
      one_div_lt_one_div_of_lt (by linarith [ha.1]) (by linarith)
    linarith
  · change (asymmetric 1).virtualValue a < (asymmetric 1).virtualValue b
    rw [equation_3_13 ⟨ha.1.le, ha.2⟩, equation_3_13 ⟨hb.1.le, hb.2⟩]
    linarith

/-- **"Again the regularity assumption is satisfied" (Börgers, p. 44) is false on the closed
interval.** Whatever positive value the density of the distribution `F_1(x) = x^2` has at the lowest
type `0`, the virtual valuation is not strictly increasing on `[0, 1]`. -/
theorem example_3_2_regular_printed_false (D : TypeDensity) (h0 : D.lo = 0) (h1 : D.hi = 1)
    (hd : ∀ x ∈ Set.Ioc (0 : ℝ) 1, D.dens x = 2 * x) :
    ¬StrictMonoOn D.virtualValue (Set.Icc D.lo D.hi) := by
  rw [h0, h1]
  intro h
  have hf : 0 < D.dens 0 := D.dens_pos 0 ⟨h0.le, by rw [h1]; exact zero_le_one⟩
  set f := D.dens 0 with hfdef
  set x := min (1 / 4) (f / 4)
  have hx0 : 0 < x := lt_min (by norm_num) (by linarith)
  have hx1 : x ≤ 1 / 4 := min_le_left _ _
  have hx2 : x ≤ f / 4 := min_le_right _ _
  have hc : D.cdf x = x ^ 2 := by
    rw [TypeDensity.cdf, h0, intervalIntegral.integral_congr_ae (g := fun s => 2 * s)
      (Eventually.of_forall fun s hs => ?_)]
    · rw [intervalIntegral.integral_const_mul, integral_id]; ring
    · rw [Set.uIoc_of_le hx0.le] at hs
      exact hd s ⟨hs.1, by linarith [hs.2]⟩
  have hc0 : D.cdf 0 = 0 := MWG.MechanismDesign.mss_cdf_of_le D h0.ge
  have h2 := h ⟨le_rfl, zero_le_one⟩ ⟨hx0.le, by linarith⟩ hx0
  rw [equation_3_6, equation_3_6, hc, hc0, ← hfdef, hd x ⟨hx0, by linarith⟩] at h2
  have h3 : (1 - x ^ 2) / (2 * x) = 1 / (2 * x) - x / 2 := by field_simp
  have h4 : 1 / (2 * x) = 1 / (4 * x) + 1 / (4 * x) := by field_simp; norm_num
  have h5 : 1 / f ≤ 1 / (4 * x) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h6 : 1 ≤ 1 / (4 * x) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [h3] at h2
  simp only [sub_zero, zero_sub] at h2
  linarith

/-! ### The optimal auction -/

/-- The allocation in Figure 3.1 (Börgers, p. 45): buyer 1 gets the good if `θ_1 > √(1/3)` and
`θ_2 < θ_1 - 1 / (3 θ_1) + 1/3`; buyer 2 gets it if `θ_2 > 1/3` and
`θ_2 > θ_1 - 1 / (3 θ_1) + 1/3`; otherwise it is not sold. -/
noncomputable def asymmetricRule (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (if √(1 / 3) < θ 0 ∧ θ 1 < θ 0 - 1 / (3 * θ 0) + 1 / 3 then 1 else 0)
  else if 1 / 3 < θ 1 ∧ θ 0 - 1 / (3 * θ 0) + 1 / 3 < θ 1 then 1 else 0

theorem asymmetric_ae_mem : ∀ᵐ θ ∂prior asymmetric,
    θ 0 ∈ Set.Ioc (0 : ℝ) 1 ∧ θ 1 ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_isProfile asymmetric,
    ae_type_ne asymmetric 0 (measurable_const (a := (0 : ℝ))) fun _ _ => rfl] with θ h1 h2
  have h3 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := h1 0
  exact ⟨⟨lt_of_le_of_ne h3.1 (Ne.symm h2), h3.2⟩, h1 1⟩

theorem asymmetricRule_eq {θ : Fin 2 → ℝ} (h0 : θ 0 ∈ Set.Ioc (0 : ℝ) 1)
    (h1 : θ 1 ∈ Set.Icc (0 : ℝ) 1) : revenueRule asymmetric θ = asymmetricRule θ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  funext i
  fin_cases i
  · change revenueRule asymmetric θ 0 = if _ ∧ _ then 1 else 0
    split_ifs with h
    · refine winnerRule_eq_one ((equation_3_14 h0).2.2 h.1) fun j hj => ?_
      obtain rfl : j = 1 := by omega
      exact (equation_3_16 h0 h1).1.2 h.2
    · exact winnerRule_eq_zero fun h' =>
        h ⟨(equation_3_14 h0).2.1 h'.1, (equation_3_16 h0 h1).1.1 (h'.2 1 h10)⟩
  · change revenueRule asymmetric θ 1 = if _ ∧ _ then 1 else 0
    split_ifs with h
    · refine winnerRule_eq_one ((equation_3_15 h1).2.2 h.1) fun j hj => ?_
      obtain rfl : j = 0 := by omega
      exact (equation_3_16 h0 h1).2.2 h.2
    · exact winnerRule_eq_zero fun h' =>
        h ⟨(equation_3_15 h1).2.1 h'.1, (equation_3_16 h0 h1).2.1 (h'.2 0 h10.symm)⟩

/-- **Example 3.2** (Börgers, pp. 44-45). A feasible auction maximises expected revenue iff its rule
is the one of Figure 3.1, outside a set of probability zero, and the interim payments are (3.3). -/
theorem example_3_2 {K : DirectMechanism (Fin 2)} (hK : IsFeasibleAuction asymmetric K) :
    IsRevenueOptimal asymmetric K ↔ (∀ᵐ θ ∂prior asymmetric, K.q θ = asymmetricRule θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, K.T asymmetric i x =
        x * K.Q asymmetric i x - ∫ s in (0 : ℝ)..x, K.Q asymmetric i s := by
  rw [proposition_3_4_iff example_3_2_regular hK]
  refine and_congr (eventually_congr ?_) ?_
  · filter_upwards [asymmetric_ae_mem] with θ hθ
    rw [asymmetricRule_eq hθ.1 hθ.2]
  · simp only [asymmetric_lo, asymmetric_hi]

theorem rivalValue_le {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : rivalValue x ≤ x := by
  have h1 : 1 / 3 ≤ 1 / (3 * x) :=
    one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2])
  rw [rivalValue]; linarith

/-- Börgers, pp. 44-45: "the mechanism is biased against buyer 1". Buyer 1 gets the good only if his
value is higher than that of buyer 2. -/
theorem example_3_2_bias {θ : Fin 2 → ℝ} (h0 : θ 0 ∈ Set.Ioc (0 : ℝ) 1)
    (h : asymmetricRule θ 0 = 1) : θ 1 < θ 0 := by
  have h1 : (if √(1 / 3) < θ 0 ∧ θ 1 < θ 0 - 1 / (3 * θ 0) + 1 / 3 then (1 : ℝ) else 0) = 1 := h
  split_ifs at h1 with h2
  · exact h2.2.trans_le (rivalValue_le h0)
  · norm_num at h1

/-- Börgers, pp. 41, 43, 45: with asymmetric buyers the optimal auction may give the good to a buyer
who does not have the highest value. In Example 3.2 every optimal auction gives it to buyer 2 with
positive probability when buyer 1 has the higher value. -/
theorem example_3_2_inefficient {K : DirectMechanism (Fin 2)}
    (hK : IsRevenueOptimal asymmetric K) :
    ¬∀ᵐ θ ∂prior asymmetric, ¬(θ 1 < θ 0 ∧ K.q θ 0 = 0 ∧ K.q θ 1 = 1) := by
  intro hc
  obtain ⟨θ, h1, -, h2, h3⟩ := exists_mem_rectangle asymmetric (a := ![3 / 5, 11 / 20])
    (b := ![13 / 20, 3 / 5]) (fun i => by rw [asymmetric_lo]; fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by rw [asymmetric_hi]; fin_cases i <;> norm_num)
    (hc.and ((example_3_2 hK.1).1 hK).1)
  have h4 : θ 0 ∈ Set.Ioo (3 / 5 : ℝ) (13 / 20) := h1 0
  have h5 : θ 1 ∈ Set.Ioo (11 / 20 : ℝ) (3 / 5) := h1 1
  have h6 : θ 0 - 1 / (3 * θ 0) + 1 / 3 < θ 1 := by
    have : 1 / (3 * (13 / 20)) < 1 / (3 * θ 0) :=
      one_div_lt_one_div_of_lt (by linarith [h4.1]) (by linarith [h4.2])
    norm_num at this ⊢
    linarith [h4.2, h5.1]
  refine h2 ⟨h5.2.trans h4.1, ?_, ?_⟩
  · have h7 : ¬(√(1 / 3) < θ 0 ∧ θ 1 < θ 0 - 1 / (3 * θ 0) + 1 / 3) := fun h =>
      absurd h.2 h6.not_gt
    rw [h3]
    exact ite_eq_right h7
  · have h7 : 1 / 3 < θ 1 ∧ θ 0 - 1 / (3 * θ 0) + 1 / 3 < θ 1 := ⟨by linarith [h5.1], h6⟩
    rw [h3]
    exact ite_eq_left h7

/-! ### Welfare -/

/-- Börgers, p. 45: a second-price auction, with reserve price zero, maximises expected welfare in
Example 3.2. -/
theorem example_3_2_welfare_second_price :
    IsWelfareOptimal asymmetric (auctionMechanism (secondPrice (Fin 2) 0) fun _ x => x) :=
  claim_3_2_second_price_welfare fun i => (asymmetric_lo i).ge

/-- Börgers, p. 45: "a first price auction will not necessarily" maximise expected welfare. In
Example 3.2 no equilibrium of the first-price auction without a reserve price does: by revenue
equivalence buyer 1 would have to bid `(x - 2x^2/3) / (2 - x)`, which is at most `1/2`, and buyer 2
would have to bid `2x/3`, so that buyer 2 would win with the values `θ_1 > 19/20 > θ_2 > 9/10`. -/
theorem example_3_2_welfare_first_price {β : Fin 2 → ℝ → ℝ} (hm : ∀ i, Measurable (β i))
    (hβ : (ofFormat (firstPrice (Fin 2) 0)).IsEquilibrium (env asymmetric) β) :
    IsFeasibleAuction asymmetric (auctionMechanism (firstPrice (Fin 2) 0) β) ∧
      ¬IsWelfareOptimal asymmetric (auctionMechanism (firstPrice (Fin 2) 0) β) := by
  refine ⟨firstPrice_equilibrium_isFeasible (fun i => (asymmetric_lo i).ge) hm hβ, fun hopt => ?_⟩
  set K := auctionMechanism (firstPrice (Fin 2) 0) β with hKdef
  have hK := hopt.1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0 : ∀ i, 0 ≤ (asymmetric i).lo := fun i => (asymmetric_lo i).ge
  have hq := (proposition_3_5 h0 hK).1.1 hopt
  -- the probability of winning
  have hR0 : ∀ x, rivalsCdf asymmetric 0 x = (asymmetric 1).cdf x := fun x => by
    have : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [rivalsCdf, this, Finset.prod_singleton]
  have hR1 : ∀ x, rivalsCdf asymmetric 1 x = (asymmetric 0).cdf x := fun x => by
    have : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [rivalsCdf, this, Finset.prod_singleton]
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hQ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, K.Q asymmetric 0 x = 2 * x - x ^ 2 := fun x hx => by
    rw [Q_eq_rivalsCdf_all hK hq (i := 0) (x := x) ?_ ?_ hx, hR0, (example_3_2_cdf hx).2]
    · rw [asymmetric_lo, hR0, (example_3_2_cdf m0).2]; norm_num
    · rw [asymmetric_hi, hR0, (example_3_2_cdf m1).2]; norm_num
  have hQ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, K.Q asymmetric 1 x = x ^ 2 := fun x hx => by
    rw [Q_eq_rivalsCdf_all hK hq (i := 1) (x := x) ?_ ?_ hx, hR1, (example_3_2_cdf hx).1]
    · rw [asymmetric_lo, hR1, (example_3_2_cdf m0).1]; norm_num
    · rw [asymmetric_hi, hR1, (example_3_2_cdf m1).1]; norm_num
  -- the winner pays his bid
  have hT : ∀ i x, K.T asymmetric i x = K.Q asymmetric i x * β i x := fun i x => by
    rw [DirectMechanism.Q, interimAlloc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (firstPrice (Fin 2) 0).payment _ i = _
    rw [Krishna.PrivateValues.firstPrice_payment, Function.update_self]
    rfl
  have hP0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (2 * x - x ^ 2) * β 0 x = x * (2 * x - x ^ 2) - (x ^ 2 - x ^ 3 / 3) := fun x hx => by
    have h1 := hK.payment_le 0 (x := x) hx
    rw [DirectMechanism.U, asymmetric_lo, hT, hT, hQ0 x hx, hQ0 0 m0,
      intervalIntegral.integral_congr (g := fun s => 2 * s - s ^ 2) fun t ht => ?_] at h1
    · have i1 : IntervalIntegrable (fun s : ℝ => 2 * s) volume 0 x :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 x :=
        (continuous_pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, integral_id,
        integral_pow] at h1
      norm_num at h1
      linarith
    · rw [Set.uIcc_of_le hx.1] at ht
      exact hQ0 t ⟨ht.1, ht.2.trans hx.2⟩
  have hP1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 * β 1 x = x * x ^ 2 - x ^ 3 / 3 := fun x hx => by
    have h1 := hK.payment_le 1 (x := x) hx
    rw [DirectMechanism.U, asymmetric_lo, hT, hT, hQ1 x hx, hQ1 0 m0,
      intervalIntegral.integral_congr (g := fun s => s ^ 2) fun t ht => ?_, integral_pow] at h1
    · norm_num at h1
      linarith
    · rw [Set.uIcc_of_le hx.1] at ht
      exact hQ1 t ⟨ht.1, ht.2.trans hx.2⟩
  -- the values at which the wrong buyer wins
  obtain ⟨θ, h1, -, h2⟩ := exists_mem_rectangle asymmetric (a := ![19 / 20, 9 / 10])
    (b := ![1, 19 / 20]) (fun i => by rw [asymmetric_lo]; fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by rw [asymmetric_hi]; fin_cases i <;> norm_num) hq
  have h3 : θ 0 ∈ Set.Ioo (19 / 20 : ℝ) 1 := h1 0
  have h4 : θ 1 ∈ Set.Ioo (9 / 10 : ℝ) (19 / 20) := h1 1
  have b0 : β 0 (θ 0) ≤ 1 / 2 := by
    have h5 := hP0 (θ 0) ⟨by linarith [h3.1], h3.2.le⟩
    have h6 : 0 < 2 * θ 0 - θ 0 ^ 2 := by nlinarith [h3.1, h3.2]
    refine le_of_mul_le_mul_left ?_ h6
    rw [h5]
    nlinarith [mul_nonneg (by linarith [h3.1] : (0 : ℝ) ≤ θ 0) (sq_nonneg (8 * θ 0 - 9)), h3.1]
  have b1 : 3 / 5 < β 1 (θ 1) := by
    have h5 := hP1 (θ 1) ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have h6 : 0 < θ 1 ^ 2 := by have := h4.1; positivity
    refine lt_of_mul_lt_mul_left ?_ h6.le
    rw [h5]
    nlinarith [mul_pos h6 (by linarith [h4.1] : (0 : ℝ) < θ 1 - 9 / 10)]
  have h7 : K.q θ 0 = 1 := by
    rw [h2]
    refine welfareRule_eq_one fun j hj => ?_
    obtain rfl : j = 1 := by omega
    exact h4.2.trans h3.1
  have h8 : K.q θ 0 = 0 :=
    Krishna.PrivateValues.winProb_of_lt (j := 1) (lt_of_le_of_lt b0 (by linarith))
  rw [h7] at h8
  exact one_ne_zero h8

/-! ### An indirect implementation: a handicap for buyer 1 -/

/-- The inverse of `rivalValue`: the positive root of `3 x^2 + (1 - 3y) x - 1`. -/
noncomputable def handicapPrice (y : ℝ) : ℝ := (3 * y - 1 + √((3 * y - 1) ^ 2 + 12)) / 6

theorem handicapPrice_spec (y : ℝ) : 0 < handicapPrice y ∧
    3 * handicapPrice y ^ 2 + (1 - 3 * y) * handicapPrice y - 1 = 0 := by
  have h1 : 0 ≤ (3 * y - 1) ^ 2 + 12 := by positivity
  have h2 := Real.sq_sqrt h1
  have h3 : |3 * y - 1| < √((3 * y - 1) ^ 2 + 12) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h4 := (abs_lt.1 h3).1
  constructor
  · rw [handicapPrice]; linarith
  · rw [handicapPrice]; linear_combination h2 / 12

/-- A value of buyer 1 is above the price `handicapPrice y` iff `rivalValue` of it is above `y`. -/
theorem handicapPrice_lt_iff {x : ℝ} (hx : 0 < x) (y : ℝ) :
    handicapPrice y < x ↔ y < rivalValue x := by
  obtain ⟨hu, he⟩ := handicapPrice_spec y
  set u := handicapPrice y
  have h1 : (rivalValue x - y) * (3 * x * u) = (x - u) * (3 * x * u + 1) := by
    rw [rivalValue]
    field_simp
    linear_combination x * he
  have h2 : 0 < 3 * x * u := by positivity
  have h3 : 0 < 3 * x * u + 1 := by positivity
  rw [← sub_pos, ← mul_pos_iff_of_pos_right h3, ← h1, mul_pos_iff_of_pos_right h2, sub_pos]

/-- The prices in the auction with a handicap. The bid `x` of buyer 1 counts as
`g(x) = x - 1 / (3x) + 1/3`, the bid of buyer 2 counts in full. The winner is the buyer whose bid
counts more, if it counts more than `1/3`, and he pays the smallest bid with which he would still
have won. -/
noncomputable def handicapPrices (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then handicapPrice (max (θ 1) (1 / 3)) else max (rivalValue (θ 0)) (1 / 3)

theorem handicapPrices_isThreshold : IsThreshold asymmetric handicapPrices := by
  have hm : Measurable handicapPrice := by unfold handicapPrice; fun_prop
  have hr : Measurable rivalValue := by unfold rivalValue; fun_prop
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsingle : ∀ θ, IsProfile asymmetric θ → handicapPrices θ 0 < θ 0 →
      ¬handicapPrices θ 1 < θ 1 := fun θ _ h1 h2 => by
    have h3 : handicapPrice (max (θ 1) (1 / 3)) < θ 0 := h1
    have h4 : max (rivalValue (θ 0)) (1 / 3) < θ 1 := h2
    have h5 := (handicapPrice_lt_iff ((handicapPrice_spec _).1.trans h3) _).1 h3
    exact absurd ((le_max_left _ _).trans_lt h5) ((le_max_left _ _).trans_lt h4).not_gt
  refine ⟨fun i => ?_, fun θ i z => ?_, fun θ hθ i => ?_, fun i => ⟨2, fun θ hθ => ?_⟩,
    fun θ hθ i j hij => ?_⟩
  · fin_cases i
    · exact hm.comp ((measurable_pi_apply 1).max measurable_const)
    · exact (hr.comp (measurable_pi_apply 0)).max measurable_const
  · fin_cases i
    · change handicapPrice (max (Function.update θ 0 z 1) (1 / 3)) = _
      rw [Function.update_of_ne h10]; rfl
    · change max (rivalValue (Function.update θ 1 z 0)) (1 / 3) = _
      rw [Function.update_of_ne h10.symm]; rfl
  · rw [asymmetric_lo]
    fin_cases i
    · exact (handicapPrice_spec _).1.le
    · exact le_trans (by norm_num) (le_max_right _ _)
  · have h0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
    have h1 : θ 1 ∈ Set.Icc (0 : ℝ) 1 := hθ 1
    fin_cases i
    · change |handicapPrice (max (θ 1) (1 / 3))| ≤ 2
      rw [abs_of_pos (handicapPrice_spec _).1]
      by_contra hc
      have h2 := (handicapPrice_lt_iff (x := 2) two_pos (max (θ 1) (1 / 3))).2 (by
        rw [rivalValue]
        exact lt_of_le_of_lt (max_le h1.2 (by norm_num)) (by norm_num))
      exact hc h2.le
    · change |max (rivalValue (θ 0)) (1 / 3)| ≤ 2
      rw [abs_of_nonneg (le_trans (by norm_num) (le_max_right _ _))]
      refine max_le ?_ (by norm_num)
      have : 0 ≤ 1 / (3 * θ 0) := by have := h0.1; positivity
      rw [rivalValue]; linarith [h0.2]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsingle θ hθ
    · exact fun h1 h2 => hsingle θ hθ h2 h1
    · exact absurd rfl hij

/-- **Problem 3.6 (d) for Example 3.2** (Börgers, p. 75). A sealed-bid auction with a handicap for
buyer 1 maximises expected revenue: the bid `x` of buyer 1 counts as `x - 1 / (3x) + 1/3`, the bid
of buyer 2 counts in full, the higher of the two wins if it counts more than `1/3`, and the winner
pays the smallest bid with which he would still have won. To bid the true value is optimal for each
buyer, whatever the other bids. -/
theorem example_3_2_handicap :
    IsRevenueOptimal asymmetric (thresholdMechanism handicapPrices) ∧
      ∀ θ i x z, x * (thresholdMechanism handicapPrices).q (Function.update θ i z) i -
          (thresholdMechanism handicapPrices).t (Function.update θ i z) i ≤
        x * (thresholdMechanism handicapPrices).q (Function.update θ i x) i -
          (thresholdMechanism handicapPrices).t (Function.update θ i x) i := by
  refine ⟨thresholdMechanism_isRevenueOptimal example_3_2_regular handicapPrices_isThreshold ?_,
    fun θ i x z => (thresholdMechanism_dominant handicapPrices_isThreshold θ i x z).1⟩
  filter_upwards [asymmetric_ae_mem] with θ hθ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hpos : 0 < (asymmetric 0).virtualValue (θ 0) ↔ 1 / 3 < rivalValue (θ 0) := by
    rw [highVirtual_eq hθ.1]; constructor <;> intro h <;> linarith
  funext i
  fin_cases i
  · change (if handicapPrice (max (θ 1) (1 / 3)) < θ 0 then (1 : ℝ) else 0) =
      revenueRule asymmetric θ 0
    have e := handicapPrice_lt_iff hθ.1.1 (max (θ 1) (1 / 3))
    split_ifs with h
    · refine (winnerRule_eq_one (hpos.2 ((le_max_right _ _).trans_lt (e.1 h)))
        fun j hj => ?_).symm
      obtain rfl : j = 1 := by omega
      exact (equation_3_16 hθ.1 hθ.2).1.2 ((le_max_left _ _).trans_lt (e.1 h))
    · exact (winnerRule_eq_zero fun h' =>
        h (e.2 (max_lt ((equation_3_16 hθ.1 hθ.2).1.1 (h'.2 1 h10)) (hpos.1 h'.1)))).symm
  · change (if max (rivalValue (θ 0)) (1 / 3) < θ 1 then (1 : ℝ) else 0) =
      revenueRule asymmetric θ 1
    split_ifs with h
    · refine (winnerRule_eq_one ((equation_3_15 hθ.2).2.2 ((le_max_right _ _).trans_lt h))
        fun j hj => ?_).symm
      obtain rfl : j = 0 := by omega
      exact (equation_3_16 hθ.1 hθ.2).2.2 ((le_max_left _ _).trans_lt h)
    · exact (winnerRule_eq_zero fun h' => h (max_lt
        ((equation_3_16 hθ.1 hθ.2).2.1 (h'.2 0 h10.symm)) ((equation_3_15 hθ.2).2.1 h'.1))).symm

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex ante and ex post budget balance

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.3.3 (pp. 47-49).

* The payments have to cover a cost `C θ` that depends on the types. For the public good of Section
  3.3 the cost is `c q(θ)`, for bilateral trade (Section 3.4) it is `0`.
* `IsExPostBalanced` (Definition 3.5), `IsExAnteBalanced` (Definition 3.6), `IsEquivalent`
  (Definition 3.7); equivalent mechanisms are incentive compatible, or individually rational,
  together (`claim_3_3_equivalent_isIC`, `claim_3_3_equivalent_isIR`).
* `balancedMechanism K D C a b`: the construction (3.18), (3.19) of the book, in which agent `a`
  covers the unexpected part of the deficit and agent `b` insures her.
* `proposition_3_6`: every ex ante balanced mechanism with at least two agents has an equivalent ex
  post balanced one. `proposition_3_6_exact` gives the sum of the new payments at every `θ`.
* `proposition_3_6_one_agent_false`: with one agent the claim is false.

The conditional expectation of the deficit given agent `a`'s type exists for almost every type only.
At the remaining types agent `b` pays the whole deficit.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions 3.5-3.7 -/

omit [DecidableEq ι] in
/-- **Definition 3.5** (Börgers, p. 47), for a cost `C`: the payments cover the cost at every
profile of possible types. -/
def IsExPostBalanced (D : ι → TypeDensity) (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → C θ ≤ ∑ i, K.t θ i

omit [DecidableEq ι] in
/-- **Definition 3.6** (Börgers, p. 48), for a cost `C`: the expected payments cover the expected
cost. -/
def IsExAnteBalanced (D : ι → TypeDensity) (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) : Prop :=
  ∫ θ, C θ ∂prior D ≤ ∫ θ, ∑ i, K.t θ i ∂prior D

/-- **Definition 3.7** (Börgers, p. 48): the two mechanisms have the same decision rule and every
report of every agent leads to the same expected payment in both. Types are independent, so that the
expected payment does not depend on the true type of the agent. -/
def IsEquivalent (D : ι → TypeDensity) (K K' : DirectMechanism ι) : Prop :=
  K'.q = K.q ∧ ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, K'.T D i z = K.T D i z

variable {K K' : DirectMechanism ι} {D : ι → TypeDensity} {C : (ι → ℝ) → ℝ}

/-- The expectation of the sum of the payments is `K.revenue D`. -/
theorem integral_sum_payments (hK : K.IsAdmissible D) : ∫ θ, ∑ i, K.t θ i ∂prior D = K.revenue D :=
  integral_finsetSum _ fun i _ => hK.integrable_t i

theorem isExAnteBalanced_iff (hK : K.IsAdmissible D) :
    IsExAnteBalanced D K C ↔ ∫ θ, C θ ∂prior D ≤ K.revenue D := by
  rw [IsExAnteBalanced, integral_sum_payments hK]

/-- "Clearly, ex post budget balance implies ex ante budget balance" (Börgers, p. 48). -/
theorem claim_3_3_expost_imp_exante (hK : K.IsAdmissible D) (hC : Integrable C (prior D))
    (h : IsExPostBalanced D K C) : IsExAnteBalanced D K C :=
  integral_mono_ae hC (integrable_finsetSum _ fun i _ => hK.integrable_t i)
    ((ae_isProfile D).mono fun θ hθ => h θ hθ)

theorem IsEquivalent.symm (h : IsEquivalent D K K') : IsEquivalent D K' K :=
  ⟨h.1.symm, fun i z hz => (h.2 i z hz).symm⟩

theorem IsEquivalent.Q_eq (h : IsEquivalent D K K') (i : ι) (z : ℝ) : K'.Q D i z = K.Q D i z := by
  rw [DirectMechanism.Q, DirectMechanism.Q, h.1]

theorem IsEquivalent.U_eq (h : IsEquivalent D K K') {i : ι} {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) : K'.U D i z = K.U D i z := by
  rw [DirectMechanism.U, DirectMechanism.U, h.Q_eq, h.2 i z hz]

/-- Börgers, p. 48: a mechanism that is equivalent to an incentive compatible mechanism is incentive
compatible. -/
theorem claim_3_3_equivalent_isIC (h : IsEquivalent D K K') : K'.IsIC D ↔ K.IsIC D := by
  rw [DirectMechanism.isIC_iff_forall, DirectMechanism.isIC_iff_forall]
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun z hz => ?_
  rw [h.Q_eq, h.2 i z hz, h.U_eq hx]

/-- Börgers, p. 48: a mechanism that is equivalent to an individually rational mechanism is
individually rational. -/
theorem claim_3_3_equivalent_isIR (h : IsEquivalent D K K') : K'.IsIR D ↔ K.IsIR D := by
  rw [DirectMechanism.isIR_iff_forall, DirectMechanism.isIR_iff_forall]
  refine forall_congr' fun i => forall₂_congr fun x hx => ?_
  rw [h.U_eq hx]

/-- Equivalent mechanisms have the same expected payments of every agent. -/
theorem IsEquivalent.integral_t_eq (h : IsEquivalent D K K') (hK : K.IsAdmissible D)
    (hK' : K'.IsAdmissible D) (i : ι) : ∫ θ, K'.t θ i ∂prior D = ∫ θ, K.t θ i ∂prior D := by
  rw [(DirectMechanism.integral_t_eq_interim hK i).2,
    (DirectMechanism.integral_t_eq_interim hK' i).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_type_mem (D i)] with x hx using h.2 i x hx

theorem IsEquivalent.revenue_eq (h : IsEquivalent D K K') (hK : K.IsAdmissible D)
    (hK' : K'.IsAdmissible D) : K'.revenue D = K.revenue D :=
  Finset.sum_congr rfl fun i _ => h.integral_t_eq hK hK' i

/-! ### The construction -/

omit [DecidableEq ι] in
/-- The ex post deficit `C(θ) - ∑_i t_i(θ)`. -/
def deficit (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ := C θ - ∑ i, K.t θ i

/-- The unexpected part of the deficit for agent `a`: the deficit minus its expectation conditional
on her type, wherever this expectation exists. -/
noncomputable def deficitNews (K : DirectMechanism ι) (D : ι → TypeDensity) (C : (ι → ℝ) → ℝ)
    (a : ι) : (ι → ℝ) → ℝ :=
  {θ | Integrable (fun y => deficit K C (Function.update y a (θ a))) (prior D)}.indicator
    fun θ => deficit K C θ - ∫ y, deficit K C (Function.update y a (θ a)) ∂prior D

/-- **(3.18)** and **(3.19)** (Börgers, pp. 48-49): agent `a` pays in addition the unexpected part
of the deficit, agent `b` the part that is expected given agent `a`'s type; an ex ante surplus stays
with the designer. -/
noncomputable def balancedMechanism (K : DirectMechanism ι) (D : ι → TypeDensity)
    (C : (ι → ℝ) → ℝ) (a b : ι) : DirectMechanism ι where
  q := K.q
  t θ i := K.t θ i + (if i = a then deficitNews K D C a θ else 0) +
    if i = b then deficit K C θ - deficitNews K D C a θ - ∫ y, deficit K C y ∂prior D else 0

variable {K : DirectMechanism ι} {D : ι → TypeDensity} {C : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem measurable_deficit (hK : ∀ i, Measurable fun θ => K.t θ i) (hC : Measurable C) :
    Measurable (deficit K C) := hC.sub (Finset.measurable_fun_sum _ fun i _ => hK i)

theorem measurable_deficitNews (h : Measurable (deficit K C)) (a : ι) :
    Measurable (deficitNews K D C a) := by
  have := isProbabilityMeasure_prior D
  have h1 : StronglyMeasurable
      (Function.uncurry fun (z : ℝ) y => deficit K C (Function.update y a z)) :=
    (h.comp (measurable_replace a)).stronglyMeasurable
  refine Measurable.indicator (h.sub ?_) ?_
  · exact h1.integral_prod_right.measurable.comp (measurable_pi_apply a)
  · exact (measurableSet_integrable h1).preimage (measurable_pi_apply a)

/-- Agent `a` expects the news to be zero, whatever she reports. -/
theorem deficitNews_interim (K : DirectMechanism ι) (D : ι → TypeDensity) (C : (ι → ℝ) → ℝ)
    (a : ι) (z : ℝ) :
    Integrable (fun y => deficitNews K D C a (Function.update y a z)) (prior D) ∧
      ∫ y, deficitNews K D C a (Function.update y a z) ∂prior D = 0 := by
  have := isProbabilityMeasure_prior D
  by_cases h : Integrable (fun y => deficit K C (Function.update y a z)) (prior D)
  · have e : (fun y => deficitNews K D C a (Function.update y a z)) = fun y =>
        deficit K C (Function.update y a z) -
          ∫ y, deficit K C (Function.update y a z) ∂prior D := by
      funext y
      rw [deficitNews, Set.indicator_of_mem (by simpa using h)]
      simp
    rw [e]
    refine ⟨h.sub (integrable_const _), ?_⟩
    rw [integral_sub h (integrable_const _)]
    simp
  · have e : (fun y => deficitNews K D C a (Function.update y a z)) = fun _ => 0 := by
      funext y
      rw [deficitNews, Set.indicator_of_notMem (by simpa using h)]
    rw [e]
    simp

/-- The remaining part of the deficit is almost surely a function of agent `a`'s type. -/
theorem deficit_sub_news (h : Integrable (deficit K C) (prior D)) (a : ι) :
    ∀ᵐ z ∂(D a).measure, ∀ θ : ι → ℝ, θ a = z → deficit K C θ - deficitNews K D C a θ =
      ∫ y, deficit K C (Function.update y a z) ∂prior D := by
  have := isProbabilityMeasure_prior D
  have := (D a).isProbabilityMeasure
  have h1 : ∀ᵐ z ∂(D a).measure,
      Integrable (fun y => deficit K C (Function.update y a z)) (prior D) :=
    ((measurePreserving_replace D a).integrable_comp_of_integrable h).prod_right_ae
  filter_upwards [h1] with z hz θ hθ
  subst hθ
  rw [deficitNews, Set.indicator_of_mem (by simpa using hz)]
  ring

/-- Agent `b` expects to pay the ex ante deficit in addition, whatever he reports. -/
theorem deficit_sub_news_interim (h : Integrable (deficit K C) (prior D)) {a b : ι} (hab : a ≠ b)
    (z : ℝ) :
    Integrable (fun y => deficit K C (Function.update y b z) -
        deficitNews K D C a (Function.update y b z)) (prior D) ∧
      ∫ y, (deficit K C (Function.update y b z) -
        deficitNews K D C a (Function.update y b z)) ∂prior D = ∫ y, deficit K C y ∂prior D := by
  have h1 := integral_prior_eq_interim D a h
  have h2 : (fun y => deficit K C (Function.update y b z) -
      deficitNews K D C a (Function.update y b z)) =ᵐ[prior D]
        fun y => ∫ x, deficit K C (Function.update x a (y a)) ∂prior D := by
    filter_upwards [ae_prior_of_ae D (deficit_sub_news h a)] with y hy
    exact hy _ (Function.update_of_ne hab _ _)
  have h3 := (measurePreserving_type D a).integrable_comp_of_integrable h1.1
  refine ⟨h3.congr h2.symm, ?_⟩
  rw [integral_congr_ae h2, h1.2, ← (measurePreserving_type D a).map_eq, integral_map
    (measurable_pi_apply a).aemeasurable]
  rw [(measurePreserving_type D a).map_eq]
  exact h1.1.aestronglyMeasurable

/-- **Proposition 3.6, exact form** (Börgers, pp. 48-49). For two agents `a ≠ b` the mechanism
`balancedMechanism K D C a b` is admissible and equivalent to `K`; at every `θ` its payments add up
to the cost plus the ex ante surplus of `K`; and the payments of the other agents are unchanged. -/
theorem proposition_3_6_exact (hK : K.IsAdmissible D) (hCm : Measurable C)
    (hC : Integrable C (prior D)) {a b : ι} (hab : a ≠ b) :
    (balancedMechanism K D C a b).IsAdmissible D ∧
      IsEquivalent D K (balancedMechanism K D C a b) ∧
      (∀ θ, ∑ i, (balancedMechanism K D C a b).t θ i =
        C θ + (K.revenue D - ∫ θ, C θ ∂prior D)) ∧
      ∀ θ i, i ≠ a → i ≠ b → (balancedMechanism K D C a b).t θ i = K.t θ i := by
  have := isProbabilityMeasure_prior D
  have hdm := measurable_deficit hK.measurable_t hCm
  have hsum := integrable_finsetSum Finset.univ fun i _ => hK.integrable_t i
  have hdi : Integrable (deficit K C) (prior D) := hC.sub hsum
  have hm : ∫ y, deficit K C y ∂prior D = ∫ θ, C θ ∂prior D - K.revenue D := by
    simp only [deficit]
    rw [integral_sub hC hsum, integral_sum_payments hK]
  have hnm := measurable_deficitNews (D := D) hdm a
  have hni : Integrable (deficitNews K D C a) (prior D) := by
    have h1 := integral_prior_eq_interim D a hdi
    have h3 := (measurePreserving_type D a).integrable_comp_of_integrable h1.1
    refine (hdi.sub h3).congr ?_
    filter_upwards [ae_prior_of_ae D (deficit_sub_news hdi a)] with y hy
    have := hy y rfl
    simp only [Pi.sub_apply, Function.comp_apply]
    linarith
  have hT : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi,
      Integrable (fun y => (balancedMechanism K D C a b).t (Function.update y i z) i) (prior D) ∧
        (balancedMechanism K D C a b).T D i z = K.T D i z := by
    intro i z hz
    have h0 := hK.interim_t i z hz
    by_cases h1 : i = a
    · subst h1
      obtain ⟨h2, h3⟩ := deficitNews_interim K D C i z
      simp only [DirectMechanism.T, balancedMechanism, ↓reduceIte, hab, add_zero]
      exact ⟨h0.add h2, by rw [integral_add h0 h2, h3, add_zero]⟩
    by_cases h2 : i = b
    · subst h2
      obtain ⟨h3, h4⟩ := deficit_sub_news_interim hdi hab z
      simp only [DirectMechanism.T, balancedMechanism, ↓reduceIte, h1, add_zero]
      have h5 : Integrable (fun y => deficit K C (Function.update y i z) -
          deficitNews K D C a (Function.update y i z) - ∫ y, deficit K C y ∂prior D) (prior D) :=
        h3.sub (integrable_const _)
      refine ⟨h0.add h5, ?_⟩
      rw [integral_add h0 h5, integral_sub h3 (integrable_const _), h4]
      simp
    · simp only [DirectMechanism.T, balancedMechanism, ↓reduceIte, h1, h2, add_zero]
      exact ⟨h0, trivial⟩
  refine ⟨⟨hK.rule, fun i => ?_, fun i => ?_, fun i z hz => (hT i z hz).1⟩,
    ⟨rfl, fun i z hz => (hT i z hz).2⟩, fun θ => ?_, fun θ i h1 h2 => ?_⟩
  · refine ((hK.measurable_t i).add ?_).add ?_
    · split_ifs
      · exact hnm
      · exact measurable_const
    · split_ifs
      · exact (hdm.sub hnm).sub_const _
      · exact measurable_const
  · refine ((hK.integrable_t i).add ?_).add ?_
    · split_ifs
      · exact hni
      · exact integrable_const _
    · split_ifs
      · exact (hdi.sub hni).sub (integrable_const _)
      · exact integrable_const _
  · simp only [balancedMechanism, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [hm, deficit]
    ring
  · simp [balancedMechanism, h1, h2]

/-- **Proposition 3.6** (Börgers, p. 48). For every ex ante budget balanced direct mechanism there
is an equivalent direct mechanism that is ex post budget balanced; there are at least two agents.
The cost `C` is any random variable with an expectation; `C θ = c q(θ)` is the case of the book. -/
theorem proposition_3_6 [Nontrivial ι] (hK : K.IsAdmissible D) (hCm : Measurable C)
    (hC : Integrable C (prior D)) (hB : IsExAnteBalanced D K C) :
    ∃ K' : DirectMechanism ι, K'.IsAdmissible D ∧ IsEquivalent D K K' ∧
      IsExPostBalanced D K' C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨h1, h2, h3, -⟩ := proposition_3_6_exact hK hCm hC hab
  refine ⟨_, h1, h2, fun θ _ => ?_⟩
  rw [h3]
  have := (isExAnteBalanced_iff hK).1 hB
  linarith

/-- The first case of the proof (Börgers, p. 48): if the expected payments are equal to the expected
cost, the payments of the equivalent mechanism are equal to the cost at every `θ`. -/
theorem proposition_3_6_equality [Nontrivial ι] (hK : K.IsAdmissible D) (hCm : Measurable C)
    (hC : Integrable C (prior D)) (hB : K.revenue D = ∫ θ, C θ ∂prior D) :
    ∃ K' : DirectMechanism ι, K'.IsAdmissible D ∧ IsEquivalent D K K' ∧
      ∀ θ, ∑ i, K'.t θ i = C θ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨h1, h2, h3, -⟩ := proposition_3_6_exact hK hCm hC hab
  exact ⟨_, h1, h2, fun θ => by rw [h3, hB, sub_self, add_zero]⟩

/-- Proposition 3.6 needs two agents: a single agent with a type uniform on `[0, 1]` who always pays
`1/2` covers the cost `C θ = θ` ex ante, but no equivalent mechanism covers it ex post. -/
theorem proposition_3_6_one_agent_false :
    ∃ (D : Unit → TypeDensity) (K : DirectMechanism Unit) (C : (Unit → ℝ) → ℝ),
      K.IsAdmissible D ∧ Measurable C ∧ Integrable C (prior D) ∧ IsExAnteBalanced D K C ∧
        ¬∃ K' : DirectMechanism Unit, IsEquivalent D K K' ∧ IsExPostBalanced D K' C := by
  set D : Unit → TypeDensity := fun _ => MWG.MechanismDesign.uniform01
  have := isProbabilityMeasure_prior D
  have hi : Integrable (fun x : ℝ => x) (D ()).measure := by
    have := (D ()).isProbabilityMeasure
    exact Integrable.of_bound continuous_id.aestronglyMeasurable (|(D ()).lo| + |(D ()).hi|)
      ((ae_type_mem _).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)
  have hC := (measurePreserving_type D ()).integrable_comp_of_integrable hi
  have hE : ∫ θ : Unit → ℝ, θ () ∂prior D = 1 / 2 := by
    have h1 := integral_map (μ := prior D) (measurable_pi_apply ()).aemeasurable
      (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
    rw [(measurePreserving_type D ()).map_eq] at h1
    rw [← h1]
    change ∫ x, x ∂MWG.MechanismDesign.uniform01.measure = _
    rw [MWG.MechanismDesign.uniform01_integral]
    simp
  refine ⟨D, ⟨fun _ _ => 0, fun _ _ => 1 / 2⟩, fun θ => θ (), ⟨⟨fun _ => measurable_const,
    fun _ => ⟨0, fun _ _ => by simp⟩⟩, fun _ => measurable_const, fun _ => integrable_const _,
    fun _ _ _ => integrable_const _⟩, measurable_pi_apply (), hC, ?_, ?_⟩
  · rw [IsExAnteBalanced, hE]
    simp
  · rintro ⟨K', h1, h2⟩
    have h3 : (1 : ℝ) ∈ Set.Icc (D ()).lo (D ()).hi := hi_mem (D ())
    have h4 := h2 (fun _ => 1) fun _ => h3
    have h5 := h1.2 () 1 h3
    have e : ∀ y : Unit → ℝ, Function.update y () (1 : ℝ) = fun _ => 1 := fun y => by
      funext j; simp
    simp only [DirectMechanism.T, e, integral_const, probReal_univ, one_smul] at h5
    simp only [Finset.univ_unique, Finset.sum_singleton] at h4
    have h6 : K'.t (fun _ => 1) () = 1 / 2 := h5
    have h7 : (1 : ℝ) ≤ K'.t (fun _ => 1) () := h4
    rw [h6] at h7
    norm_num at h7

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maximisation of an expected value under one expected constraint

(public goods), which is used again on pp. 70-71 (bilateral trade). The book cites Luenberger
(1969); here everything is proved.
here everything is proved.

A rule `g : Ω → [0, 1]` is a probability of producing (or of trade) in each state. It yields the
expected welfare `∫ g W` and has to satisfy the constraint `0 ≤ ∫ g B`. In both applications `W`
is the first-best surplus and `B` is the surplus computed with virtual valuations.

* `kkt_iff`: under Slater's condition a rule solves the problem iff for some multiplier `l ≥ 0` it
  maximises `∫ g W + l ∫ g B`, is feasible, and `l ∫ g B = 0`. This is the correct form of the
  condition (3.31), (3.32), in which the complementary slackness is printed the wrong way round.
* `lagrangeRule W B l`: the rule `g = 1` where `W + l B > 0` and `g = 0` elsewhere; it maximises the
  Lagrange function (`lagrangeRule_max`), and is the only maximiser up to ties.
* `exists_multiplier`: if the first-best rule violates the constraint, some rule satisfies it
  strictly, and ties have probability zero, then a multiplier `l > 0` exists for which the
  constraint holds with equality (intermediate value theorem).
* `lagrangeRule_optimal`, `second_best`: then `lagrangeRule W B l` is optimal among all rules,
  random ones included, and every optimal rule agrees with it outside a set of probability zero.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable rule with values in `[0, 1]` (almost everywhere). -/
structure IsUnitRule (μ : Measure Ω) (g : Ω → ℝ) : Prop where
  measurable : Measurable g
  mem_Icc : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (0 : ℝ) 1

/-- The rule that is `1` where the Lagrange function has a positive coefficient `W + l B`, and `0`
elsewhere; the form of (3.34). -/
noncomputable def lagrangeRule (W B : Ω → ℝ) (l : ℝ) : Ω → ℝ :=
  {ω | 0 < W ω + l * B ω}.indicator 1

variable {μ : Measure Ω} {W B g g' : Ω → ℝ} {l : ℝ}

namespace IsUnitRule

theorem integrable_mul (hg : IsUnitRule μ g) (hW : Integrable W μ) :
    Integrable (fun ω => g ω * W ω) μ := by
  refine hW.bdd_mul (c := 1) hg.measurable.aestronglyMeasurable ?_
  filter_upwards [hg.mem_Icc] with ω h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem indicator {S : Set Ω} (hS : MeasurableSet S) : IsUnitRule μ (S.indicator 1) := by
  refine ⟨measurable_one.indicator hS, Eventually.of_forall fun ω => ?_⟩
  by_cases h : ω ∈ S <;> simp [h]

/-- Two rules are mixed with the probabilities `a` and `b`: the set of random rules is convex. -/
theorem mix (hg : IsUnitRule μ g) (hg' : IsUnitRule μ g') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsUnitRule μ fun ω => a * g ω + b * g' ω := by
  refine ⟨(hg.measurable.const_mul a).add (hg'.measurable.const_mul b), ?_⟩
  filter_upwards [hg.mem_Icc, hg'.mem_Icc] with ω h h'
  exact convex_Icc (0 : ℝ) 1 h h' ha hb hab

end IsUnitRule

theorem isUnitRule_lagrangeRule (hW : Measurable W) (hB : Measurable B) (l : ℝ) :
    IsUnitRule μ (lagrangeRule W B l) :=
  IsUnitRule.indicator (measurableSet_lt measurable_const (hW.add (hB.const_mul l)))

omit [MeasurableSpace Ω] in
theorem lagrangeRule_of_pos {ω : Ω} (h : 0 < W ω + l * B ω) : lagrangeRule W B l ω = 1 :=
  Set.indicator_of_mem (s := {ω | 0 < W ω + l * B ω}) h 1

omit [MeasurableSpace Ω] in
theorem lagrangeRule_of_nonpos {ω : Ω} (h : W ω + l * B ω ≤ 0) : lagrangeRule W B l ω = 0 :=
  Set.indicator_of_notMem (s := {ω | 0 < W ω + l * B ω}) (not_lt.2 h) 1

omit [MeasurableSpace Ω] in
/-- Pointwise maximisation of the Lagrange function (Börgers, pp. 55-56). -/
theorem lagrangeRule_pointwise {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    x * (W ω + l * B ω) ≤ lagrangeRule W B l ω * (W ω + l * B ω) := by
  rcases lt_or_ge 0 (W ω + l * B ω) with h | h
  · rw [lagrangeRule_of_pos h]
    exact mul_le_mul_of_nonneg_right hx.2 h.le
  · rw [lagrangeRule_of_nonpos h, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hx.1 h

theorem lagrange_integral (hg : IsUnitRule μ g) (hW : Integrable W μ) (hB : Integrable B μ)
    (l : ℝ) : ∫ ω, g ω * (W ω + l * B ω) ∂μ = ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ := by
  rw [← integral_const_mul, ← integral_add (hg.integrable_mul hW)
    ((hg.integrable_mul hB).const_mul l)]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- `lagrangeRule W B l` maximises the Lagrange function (3.31) among all rules, and every maximiser
agrees with it almost everywhere where `W + l B ≠ 0`. -/
theorem lagrangeRule_max (hWm : Measurable W) (hBm : Measurable B) (hW : Integrable W μ)
    (hB : Integrable B μ) (l : ℝ) (hg : IsUnitRule μ g) :
    ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ ≤
        ∫ ω, lagrangeRule W B l ω * W ω ∂μ + l * ∫ ω, lagrangeRule W B l ω * B ω ∂μ ∧
      (∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ =
        ∫ ω, lagrangeRule W B l ω * W ω ∂μ + l * ∫ ω, lagrangeRule W B l ω * B ω ∂μ →
        ∀ᵐ ω ∂μ, W ω + l * B ω ≠ 0 → g ω = lagrangeRule W B l ω) := by
  have hr : IsUnitRule μ (lagrangeRule W B l) := isUnitRule_lagrangeRule hWm hBm l
  have hL := hW.add (hB.const_mul l)
  rw [← lagrange_integral hg hW hB, ← lagrange_integral hr hW hB]
  have hle : ∀ᵐ ω ∂μ, g ω * (W ω + l * B ω) ≤ lagrangeRule W B l ω * (W ω + l * B ω) :=
    hg.mem_Icc.mono fun ω h => lagrangeRule_pointwise h ω
  refine ⟨integral_mono_ae (hg.integrable_mul hL) (hr.integrable_mul hL) hle, fun h => ?_⟩
  have := (integral_eq_iff_of_ae_le (hg.integrable_mul hL) (hr.integrable_mul hL) hle).1 h
  filter_upwards [this] with ω h1 h2 using mul_right_cancel₀ h2 h1

/-! ### Kuhn-Tucker conditions -/

/-- `g` solves the relaxed problem of p. 55: it maximises `∫ g W` among the rules with
`0 ≤ ∫ g B`. -/
def IsConstrainedMax (μ : Measure Ω) (W B g : Ω → ℝ) : Prop :=
  IsUnitRule μ g ∧ 0 ≤ ∫ ω, g ω * B ω ∂μ ∧
    ∀ g', IsUnitRule μ g' → 0 ≤ ∫ ω, g' ω * B ω ∂μ → ∫ ω, g' ω * W ω ∂μ ≤ ∫ ω, g ω * W ω ∂μ

/-- Sufficiency of the Kuhn-Tucker conditions. -/
theorem kkt_sufficient (hg : IsUnitRule μ g) (hl : 0 ≤ l)
    (hmax : ∀ g', IsUnitRule μ g' → ∫ ω, g' ω * W ω ∂μ + l * ∫ ω, g' ω * B ω ∂μ ≤
      ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ)
    (hfeas : 0 ≤ ∫ ω, g ω * B ω ∂μ) (hslack : l * ∫ ω, g ω * B ω ∂μ = 0) :
    IsConstrainedMax μ W B g := by
  refine ⟨hg, hfeas, fun g' hg' h => ?_⟩
  have h1 := hmax g' hg'
  have h2 := mul_nonneg hl h
  linarith

/-- Necessity of the Kuhn-Tucker conditions under Slater's condition: some rule satisfies the
constraint strictly. -/
theorem kkt_necessary (hW : Integrable W μ) (hB : Integrable B μ)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ) (h : IsConstrainedMax μ W B g) :
    ∃ l : ℝ, 0 ≤ l ∧ (∀ g', IsUnitRule μ g' →
        ∫ ω, g' ω * W ω ∂μ + l * ∫ ω, g' ω * B ω ∂μ ≤
          ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ) ∧
      l * ∫ ω, g ω * B ω ∂μ = 0 := by
  obtain ⟨hg, hfeas, hopt⟩ := h
  set V := ∫ ω, g ω * W ω ∂μ
  set S : Set (ℝ × ℝ) := {p | ∃ g', IsUnitRule μ g' ∧ p.1 < ∫ ω, g' ω * W ω ∂μ ∧
    p.2 < ∫ ω, g' ω * B ω ∂μ}
  have hSo : IsOpen S := by
    have : S = ⋃ g' ∈ {g' | IsUnitRule μ g'},
        Set.Iio (∫ ω, g' ω * W ω ∂μ) ×ˢ Set.Iio (∫ ω, g' ω * B ω ∂μ) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Iio, exists_prop]
    rw [this]
    exact isOpen_biUnion fun g' _ => isOpen_Iio.prod isOpen_Iio
  have hSc : Convex ℝ S := by
    rintro p ⟨g₁, hg₁, h1, h2⟩ p' ⟨g₂, hg₂, h3, h4⟩ a b ha hb hab
    have key : ∀ {H : Ω → ℝ}, Integrable H μ → ∫ ω, (a * g₁ ω + b * g₂ ω) * H ω ∂μ =
        a * ∫ ω, g₁ ω * H ω ∂μ + b * ∫ ω, g₂ ω * H ω ∂μ := fun {H} hH => by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hg₁.integrable_mul hH).const_mul a) ((hg₂.integrable_mul hH).const_mul b)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have aux : ∀ {x y X Y : ℝ}, x < X → y < Y → a * x + b * y < a * X + b * Y := by
      intro x y X Y hx hy
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
          (mul_le_mul_of_nonneg_left hy.le hb)
    refine ⟨_, hg₁.mix hg₂ ha hb hab, ?_, ?_⟩
    · rw [key hW]; exact aux h1 h3
    · rw [key hB]; exact aux h2 h4
  have hnot : ((V, 0) : ℝ × ℝ) ∉ S := by
    rintro ⟨g', hg', h1, h2⟩
    exact absurd (hopt g' hg' h2.le) (not_le.2 h1)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hSo hnot
  set α := f (1, 0)
  set β := f (0, 1)
  have hfe : ∀ x y : ℝ, f (x, y) = x * α + y * β := fun x y => by
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hS : ∀ g', IsUnitRule μ g' → ∀ x y, x < ∫ ω, g' ω * W ω ∂μ → y < ∫ ω, g' ω * B ω ∂μ →
      x * α + y * β < V * α := fun g' hg' x y hx hy => by
    have := hf (x, y) ⟨g', hg', hx, hy⟩
    rw [hfe, hfe] at this
    linarith
  have hα : 0 ≤ α := by
    by_contra hneg
    have hneg := not_le.1 hneg
    have h1 := hS g hg (V - (|β| + 1) / (-α)) (-1)
      (by have : 0 < (|β| + 1) / (-α) := by
            have := abs_nonneg β
            exact div_pos (by linarith) (by linarith)
          linarith) (by linarith)
    have h2 : (|β| + 1) / (-α) * α = -(|β| + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    have := le_abs_self β
    linarith
  have hβ : 0 ≤ β := by
    by_contra hneg
    have hneg := not_le.1 hneg
    have h1 := hS g hg (V - 1) (-((α + 1) / (-β))) (by linarith)
      (by have : 0 < (α + 1) / (-β) := div_pos (by linarith) (by linarith)
          linarith)
    have h2 : (α + 1) / (-β) * β = -(α + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    linarith
  have hcl : ∀ g', IsUnitRule μ g' →
      α * ∫ ω, g' ω * W ω ∂μ + β * ∫ ω, g' ω * B ω ∂μ ≤ α * V := fun g' hg' => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hd : 0 < α + β + 1 := by linarith
    have h1 := hS g' hg' (∫ ω, g' ω * W ω ∂μ - ε / (α + β + 1))
      (∫ ω, g' ω * B ω ∂μ - ε / (α + β + 1)) (by linarith [div_pos hε hd])
      (by linarith [div_pos hε hd])
    have h2 : ε / (α + β + 1) * (α + β) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith
    linarith
  have hα' : 0 < α := by
    refine lt_of_le_of_ne hα fun h0 => ?_
    obtain ⟨g₀, hg₀, h1⟩ := hslater
    have h2 := hcl g₀ hg₀
    rw [← h0, zero_mul, zero_mul, zero_add] at h2
    have hβ0 : β = 0 := by
      by_contra hne
      exact absurd h2 (not_le.2 (mul_pos (lt_of_le_of_ne hβ (Ne.symm hne)) h1))
    have h3 := hS g hg (V - 1) (-1) (by linarith) (by linarith)
    rw [← h0, hβ0] at h3
    simp at h3
  have hmul : ∀ g', IsUnitRule μ g' →
      ∫ ω, g' ω * W ω ∂μ + β / α * ∫ ω, g' ω * B ω ∂μ ≤ V := fun g' hg' => by
    have h1 := hcl g' hg'
    have h2 : α * (∫ ω, g' ω * W ω ∂μ + β / α * ∫ ω, g' ω * B ω ∂μ) =
        α * ∫ ω, g' ω * W ω ∂μ + β * ∫ ω, g' ω * B ω ∂μ := by field_simp
    exact le_of_mul_le_mul_left (h2.trans_le h1) hα'
  have h0 : 0 ≤ β / α := div_nonneg hβ hα
  have hs : β / α * ∫ ω, g ω * B ω ∂μ = 0 :=
    le_antisymm (by linarith [hmul g hg]) (mul_nonneg h0 hfeas)
  exact ⟨β / α, h0, fun g' hg' => by rw [hs, add_zero]; exact hmul g' hg', hs⟩

/-- **(3.31), (3.32), corrected** (Börgers, p. 55). Under Slater's condition a rule solves the
relaxed problem iff it is feasible and for some multiplier `l ≥ 0` it maximises the Lagrange
function and satisfies `l ∫ g B = 0`: the multiplier is positive only if the constraint binds. The
set of rules is convex because random rules are allowed. -/
theorem kkt_iff (hW : Integrable W μ) (hB : Integrable B μ)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ) (hg : IsUnitRule μ g) :
    IsConstrainedMax μ W B g ↔ 0 ≤ ∫ ω, g ω * B ω ∂μ ∧ ∃ l : ℝ, 0 ≤ l ∧
      (∀ g', IsUnitRule μ g' → ∫ ω, g' ω * W ω ∂μ + l * ∫ ω, g' ω * B ω ∂μ ≤
        ∫ ω, g ω * W ω ∂μ + l * ∫ ω, g ω * B ω ∂μ) ∧
      (0 < l → ∫ ω, g ω * B ω ∂μ = 0) := by
  constructor
  · intro h
    obtain ⟨l, h1, h2, h3⟩ := kkt_necessary hW hB hslater h
    exact ⟨h.2.1, l, h1, h2, fun hl => (mul_eq_zero.1 h3).resolve_left hl.ne'⟩
  · rintro ⟨h1, l, h2, h3, h4⟩
    refine kkt_sufficient hg h2 h3 h1 ?_
    rcases h2.eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [h4 h, mul_zero]

/-! ### Existence of the multiplier, and the optimal rule -/

/-- **Existence of the multiplier.** Suppose the first-best rule `1{W > 0}` violates the constraint,
some rule satisfies it strictly, and for every weight `m ∈ [0, 1]` the event `(1 - m) W + m B = 0`
has probability zero. Then for some `l > 0` the constraint binds at `lagrangeRule W B l`. -/
theorem exists_multiplier (hWm : Measurable W) (hBm : Measurable B) (hB : Integrable B μ)
    (hfirst : ∫ ω, lagrangeRule W B 0 ω * B ω ∂μ < 0)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ)
    (hties : ∀ m ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, (1 - m) * W ω + m * B ω ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∫ ω, lagrangeRule W B l ω * B ω ∂μ = 0 := by
  set r : ℝ → Ω → ℝ := fun m => {ω | 0 < (1 - m) * W ω + m * B ω}.indicator 1 with hr
  have hrm : ∀ m, IsUnitRule μ (r m) := fun m => IsUnitRule.indicator
    (measurableSet_lt measurable_const ((hWm.const_mul (1 - m)).add (hBm.const_mul m)))
  have hcont : ContinuousOn (fun m => ∫ ω, r m ω * B ω ∂μ) (Set.Icc 0 1) := by
    intro m hm
    refine continuousWithinAt_of_dominated (bound := fun ω => ‖B ω‖)
      (Eventually.of_forall fun m' => ((hrm m').integrable_mul hB).aestronglyMeasurable)
      (Eventually.of_forall fun m' => Eventually.of_forall fun ω => ?_) hB.norm ?_
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases h : ω ∈ {ω | 0 < (1 - m') * W ω + m' * B ω} <;> simp [hr, h]
    · filter_upwards [hties m hm] with ω hω
      refine (ContinuousAt.mul ?_ continuousAt_const).continuousWithinAt
      have hc : Continuous fun m : ℝ => (1 - m) * W ω + m * B ω := by fun_prop
      rcases lt_or_gt_of_ne hω with h | h
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with m' h'
        exact (Set.indicator_of_notMem (s := {ω | 0 < (1 - m') * W ω + m' * B ω})
          (not_lt.2 h'.le) 1).symm
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with m' h'
        exact (Set.indicator_of_mem (s := {ω | 0 < (1 - m') * W ω + m' * B ω}) h' 1).symm
  have h0 : ∫ ω, r 0 ω * B ω ∂μ < 0 := by
    have : r 0 = lagrangeRule W B 0 := by simp [hr, lagrangeRule]
    rwa [this]
  have h1 : 0 < ∫ ω, r 1 ω * B ω ∂μ := by
    obtain ⟨g₀, hg₀, h⟩ := hslater
    refine h.trans_le (integral_mono_ae (hg₀.integrable_mul hB) ((hrm 1).integrable_mul hB) ?_)
    filter_upwards [hg₀.mem_Icc] with ω hω
    rcases lt_or_ge 0 (B ω) with h' | h'
    · have : r 1 ω = 1 := Set.indicator_of_mem (by simpa using h') 1
      rw [this]
      exact mul_le_mul_of_nonneg_right hω.2 h'.le
    · have : r 1 ω = 0 := Set.indicator_of_notMem (by simpa using h') 1
      rw [this, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hω.1 h'
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0.le, h1.le⟩
  have hm0' : m ≠ 0 := by rintro rfl; exact h0.ne hm0
  have hm1' : m ≠ 1 := by rintro rfl; exact h1.ne' hm0
  have hmp : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0')
  have hmq : 0 < 1 - m := sub_pos.2 (lt_of_le_of_ne hm.2 hm1')
  refine ⟨m / (1 - m), div_pos hmp hmq, ?_⟩
  have : lagrangeRule W B (m / (1 - m)) = r m := by
    have hset : {ω | 0 < W ω + m / (1 - m) * B ω} = {ω | 0 < (1 - m) * W ω + m * B ω} := by
      ext ω
      have : (1 - m) * W ω + m * B ω = (1 - m) * (W ω + m / (1 - m) * B ω) := by field_simp
      simp only [Set.mem_ofPred_eq, this]
      exact (mul_pos_iff_of_pos_left hmq).symm
    rw [lagrangeRule, hset]
  rw [this]
  exact hm0

/-- **The Lagrange argument.** If `l > 0` and the constraint binds at `lagrangeRule W B l`, this
rule solves the constrained problem, and every feasible rule with the same value agrees with it
almost everywhere where `W + l B ≠ 0`. -/
theorem lagrangeRule_optimal (hWm : Measurable W) (hBm : Measurable B) (hW : Integrable W μ)
    (hB : Integrable B μ) (hl : 0 < l) (hbind : ∫ ω, lagrangeRule W B l ω * B ω ∂μ = 0)
    (hg : IsUnitRule μ g) (hfeas : 0 ≤ ∫ ω, g ω * B ω ∂μ) :
    ∫ ω, g ω * W ω ∂μ ≤ ∫ ω, lagrangeRule W B l ω * W ω ∂μ ∧
      (∫ ω, g ω * W ω ∂μ = ∫ ω, lagrangeRule W B l ω * W ω ∂μ →
        ∀ᵐ ω ∂μ, W ω + l * B ω ≠ 0 → g ω = lagrangeRule W B l ω) := by
  obtain ⟨h1, h2⟩ := lagrangeRule_max hWm hBm hW hB l hg
  rw [hbind, mul_zero, add_zero] at h1 h2
  have h3 := mul_nonneg hl.le hfeas
  refine ⟨by linarith, fun h => h2 ?_⟩
  linarith

/-- **The second-best rule.** Under the hypotheses of `exists_multiplier` there is `l > 0` such that
the deterministic rule `lagrangeRule W B l` satisfies the constraint with equality, solves the
constrained problem among all rules, and is the only solution outside a set of probability zero. -/
theorem second_best (hWm : Measurable W) (hBm : Measurable B) (hW : Integrable W μ)
    (hB : Integrable B μ) (hfirst : ∫ ω, lagrangeRule W B 0 ω * B ω ∂μ < 0)
    (hslater : ∃ g₀, IsUnitRule μ g₀ ∧ 0 < ∫ ω, g₀ ω * B ω ∂μ)
    (hties : ∀ m ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, (1 - m) * W ω + m * B ω ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∫ ω, lagrangeRule W B l ω * B ω ∂μ = 0 ∧
      IsConstrainedMax μ W B (lagrangeRule W B l) ∧
      ∀ g, IsConstrainedMax μ W B g → g =ᵐ[μ] lagrangeRule W B l := by
  obtain ⟨l, hl, hbind⟩ := exists_multiplier hWm hBm hB hfirst hslater hties
  have hr : IsUnitRule μ (lagrangeRule W B l) := isUnitRule_lagrangeRule hWm hBm l
  refine ⟨l, hl, hbind, ⟨hr, hbind.ge, fun g hg h =>
    (lagrangeRule_optimal hWm hBm hW hB hl hbind hg h).1⟩, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := lagrangeRule_optimal hWm hBm hW hB hl hbind hg.1 hg.2.1
  have hp : 0 < 1 + l := by linarith
  filter_upwards [h2 (le_antisymm h1 (hg.2.2 _ hr hbind.ge)),
    hties (l / (1 + l)) ⟨(div_pos hl hp).le, (div_le_one hp).2 (by linarith)⟩] with ω h3 h4
  refine h3 fun h5 => h4 ?_
  have : (1 - l / (1 + l)) * W ω + l / (1 + l) * B ω = (W ω + l * B ω) / (1 + l) := by
    field_simp; ring
  rw [this, h5, zero_div]

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mechanisms for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.3.1-3.3.4 (pp. 45-50, 54).

* `PublicMechanism` (Definition 3.4): one decision `q θ` for all agents and a payment for every
  agent. `IsDecisionRule` allows random decisions `q θ ∈ [0, 1]`; `IsDeterministic` is the condition
  `q θ ∈ {0, 1}` of the book. All optimality results of this section compare with random rules too,
  as announced on p. 47.
* `welfare` (3.17), `profit`, `equation_3_20`: the expected budget surplus of an incentive
  compatible mechanism is `E[q (∑ ψ_i(θ_i) - c)] - ∑ U_i(lo_i)`.
* `firstBestRule` (3.21), `IsFirstBest` ((3.21) and (3.22)), `claim_3_3_first_best`: these
  mechanisms maximise welfare at every type vector among those that cover the cost.
* `exists_balanced_mechanism`: a decision rule with increasing `Q_i` can be combined with payments
  that make it incentive compatible, add up to the cost at every type vector, and give the lowest
  types any utilities with the sum `E[q (∑ ψ_i - c)]`.
* `welfare_le`, `claim_3_3_exact_balance`: exact budget balance is no loss (p. 54).

The agents may have different type intervals `[lo_i, hi_i]`; the book has a common interval. The
sign of the types does not matter.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

/-- **Definition 3.4** (Börgers, p. 47). A direct mechanism for the public good: the decision `q θ`
and the payment `t θ i` of every agent. -/
structure PublicMechanism (ι : Type*) where
  q : (ι → ℝ) → ℝ
  t : (ι → ℝ) → ι → ℝ

/-- The mechanism in the notation of Section 3.2: every agent has the same allocation. -/
def PublicMechanism.toDirect {ι : Type*} (M : PublicMechanism ι) : DirectMechanism ι :=
  ⟨fun θ _ => M.q θ, M.t⟩

variable {ι : Type*}

/-- A measurable decision rule, possibly random: `g θ` is the probability that the public good is
produced. -/
structure IsDecisionRule (D : ι → TypeDensity) (g : (ι → ℝ) → ℝ) : Prop where
  measurable : Measurable g
  mem_Icc : ∀ θ, IsProfile D θ → g θ ∈ Set.Icc (0 : ℝ) 1

/-- The condition `q : Θ → {0, 1}` of Definition 3.4. -/
def IsDeterministic (D : ι → TypeDensity) (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → g θ = 0 ∨ g θ = 1

variable [Fintype ι]

/-- The social surplus of the public good, `∑_i θ_i - c`. -/
def socialSurplus (c : ℝ) (θ : ι → ℝ) : ℝ := ∑ i, θ i - c

/-- The surplus in terms of the virtual valuations, `∑_i (θ_i - (1 - F_i(θ_i)) / f_i(θ_i)) - c`. -/
noncomputable def virtualSurplus (D : ι → TypeDensity) (c : ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ i, (D i).virtualValue (θ i) - c

theorem measurable_socialSurplus (c : ℝ) : Measurable (socialSurplus (ι := ι) c) :=
  (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).sub_const c

theorem measurable_virtualSurplus (D : ι → TypeDensity) (c : ℝ) :
    Measurable (virtualSurplus D c) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    (MWG.MechanismDesign.mss_measurable_virtualValue (D i)).comp
      (measurable_pi_apply i)).sub_const c

theorem integrable_socialSurplus (D : ι → TypeDensity) (c : ℝ) :
    Integrable (socialSurplus c) (prior D) := by
  have := isProbabilityMeasure_prior D
  refine (integrable_finsetSum _ fun i _ => ?_).sub (integrable_const c)
  refine Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable
    (|(D i).lo| + |(D i).hi|) ?_
  filter_upwards [ae_isProfile D] with θ hθ using MWG.MechanismDesign.re_abs_le_of_mem (hθ i)

theorem integrable_virtualSurplus (D : ι → TypeDensity) (c : ℝ) :
    Integrable (virtualSurplus D c) (prior D) := by
  have := isProbabilityMeasure_prior D
  exact (integrable_finsetSum _ fun i _ =>
    (measurePreserving_type D i).integrable_comp_of_integrable
      (MWG.MechanismDesign.mss_integrable_virtualValue (D i))).sub (integrable_const c)

namespace IsDecisionRule

variable {D : ι → TypeDensity} {g : (ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem isAdmissibleRule (hg : IsDecisionRule D g) : IsAdmissibleRule D fun θ (_ : ι) => g θ :=
  ⟨fun _ => hg.measurable, fun _ => ⟨1, fun θ hθ => abs_le.2
    ⟨by linarith [(hg.mem_Icc θ hθ).1], (hg.mem_Icc θ hθ).2⟩⟩⟩

theorem integrable_mul (hg : IsDecisionRule D g) {W : (ι → ℝ) → ℝ} (hW : Integrable W (prior D)) :
    Integrable (fun θ => g θ * W θ) (prior D) := by
  refine hW.bdd_mul (c := 1) hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_isProfile D] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.mem_Icc θ hθ).1]
  exact (hg.mem_Icc θ hθ).2

theorem integrable (hg : IsDecisionRule D g) : Integrable g (prior D) := by
  have := isProbabilityMeasure_prior D
  simpa using hg.integrable_mul (integrable_const (1 : ℝ))

omit [Fintype ι] in
theorem indicator {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    IsDecisionRule D (S.indicator 1) ∧ IsDeterministic D (S.indicator 1) := by
  refine ⟨⟨measurable_one.indicator hS, fun θ _ => ?_⟩, fun θ _ => ?_⟩ <;>
    by_cases h : θ ∈ S <;> simp [h]

end IsDecisionRule

namespace PublicMechanism

/-- Welfare (3.17) at a type vector: `(∑_i θ_i) g - ∑_i t_i`. -/
def welfareAt (θ : ι → ℝ) (g : ℝ) (t : ι → ℝ) : ℝ := (∑ i, θ i) * g - ∑ i, t i

/-- The expected value of (3.17) (Börgers, p. 46). -/
noncomputable def welfare (D : ι → TypeDensity) (M : PublicMechanism ι) : ℝ :=
  ∫ θ, welfareAt θ (M.q θ) (M.t θ) ∂prior D

/-- The expected budget surplus, which is the designer's expected profit: revenue minus cost. -/
noncomputable def profit (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : ℝ :=
  M.toDirect.revenue D - ∫ θ, c * M.q θ ∂prior D

variable [DecidableEq ι] {D : ι → TypeDensity} {c : ℝ} {M : PublicMechanism ι}

/-- The mechanisms among which the designer of Section 3.3.5 chooses: the decision is a probability,
expectations exist, and the mechanism is incentive compatible and individually rational. -/
structure IsImplementable (D : ι → TypeDensity) (M : PublicMechanism ι) : Prop where
  rule : IsDecisionRule D M.q
  admissible : M.toDirect.IsAdmissible D
  isIC : M.toDirect.IsIC D
  isIR : M.toDirect.IsIR D

/-- The mechanisms of Section 3.3.4: they are also ex ante budget balanced. -/
structure IsFeasible (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop where
  implementable : M.IsImplementable D
  balanced : IsExAnteBalanced D M.toDirect fun θ => c * M.q θ

omit [DecidableEq ι] in
/-- `E[q (∑ ψ_i - c)]` is the expectation of `∑ ψ_i q` minus the expected cost. -/
theorem integral_mul_virtualSurplus (hg : IsDecisionRule D M.q) :
    ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D =
      ∫ θ, ∑ i, (D i).virtualValue (θ i) * M.q θ ∂prior D - ∫ θ, c * M.q θ ∂prior D := by
  rw [← integral_sub (integrable_finsetSum _ fun i _ =>
    hg.isAdmissibleRule.integrable_virtualValue_mul i) (hg.integrable.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [virtualSurplus, ← Finset.sum_mul]
  ring

/-- **(3.20)** (Börgers, p. 50): the expected revenue minus the expected cost of an incentive
compatible mechanism is `-∑ U_i(lo_i) + E[q(θ) (∑ (θ_i - (1 - F_i) / f_i) - c)]`. -/
theorem equation_3_20 (hg : IsDecisionRule D M.q) (hM : M.toDirect.IsAdmissible D)
    (h : M.toDirect.IsIC D) : M.profit D c =
      ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D - ∑ i, M.toDirect.U D i (D i).lo := by
  rw [profit, DirectMechanism.revenue_eq hM h, integral_mul_virtualSurplus hg]
  simp only [toDirect]
  ring

theorem isExAnteBalanced_iff_profit (hM : M.toDirect.IsAdmissible D) :
    (IsExAnteBalanced D M.toDirect fun θ => c * M.q θ) ↔ 0 ≤ M.profit D c := by
  rw [isExAnteBalanced_iff hM, profit, sub_nonneg]

/-- Expected welfare is the expected social surplus minus the budget surplus. If the budget is
balanced exactly, it is (3.26). -/
theorem welfare_eq (hg : IsDecisionRule D M.q) (hM : M.toDirect.IsAdmissible D) :
    M.welfare D = ∫ θ, M.q θ * socialSurplus c θ ∂prior D - M.profit D c := by
  have h1 := hg.integrable_mul (integrable_socialSurplus D c)
  have h2 := hg.integrable.const_mul c
  have h3 := integrable_finsetSum Finset.univ fun i _ => hM.integrable_t i
  have h4 : ∫ θ, ∑ i, M.t θ i ∂prior D = M.toDirect.revenue D := integral_sum_payments hM
  rw [profit, ← h4, welfare]
  have h5 : ∀ θ, welfareAt θ (M.q θ) (M.t θ) =
      M.q θ * socialSurplus c θ + c * M.q θ - ∑ i, M.t θ i := fun θ => by
    simp only [welfareAt, socialSurplus]; ring
  simp only [h5]
  have h6 : ∫ θ, (M.q θ * socialSurplus c θ + c * M.q θ - ∑ i, M.t θ i) ∂prior D =
      ∫ θ, (M.q θ * socialSurplus c θ + c * M.q θ) ∂prior D - ∫ θ, ∑ i, M.t θ i ∂prior D :=
    integral_sub (h1.add h2) h3
  rw [h6, integral_add h1 h2]
  ring

/-- **(3.26)** (Börgers, p. 54): welfare is at most the expected social surplus, with equality iff
the budget is balanced exactly ex ante. -/
theorem welfare_le (h : M.IsFeasible D c) :
    M.welfare D ≤ ∫ θ, M.q θ * socialSurplus c θ ∂prior D ∧
      (M.welfare D = ∫ θ, M.q θ * socialSurplus c θ ∂prior D ↔ M.profit D c = 0) := by
  have h1 := welfare_eq (c := c) h.implementable.rule h.implementable.admissible
  have h2 := (isExAnteBalanced_iff_profit h.implementable.admissible).1 h.balanced
  exact ⟨by linarith, ⟨fun h3 => by linarith, fun h3 => by linarith⟩⟩

/-- For individually rational mechanisms (3.30) follows from (3.28) and budget balance. -/
theorem profit_le (h : M.IsImplementable D) :
    M.profit D c ≤ ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D := by
  rw [equation_3_20 h.rule h.admissible h.isIC]
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.isIR i _ (lo_mem (D i))
  change 0 ≤ ∑ i, M.toDirect.U D i (D i).lo at this
  linarith

end PublicMechanism

open PublicMechanism

variable [DecidableEq ι] {D : ι → TypeDensity} {c : ℝ}

/-! ### Mechanisms with bounded payments, ex post conditions -/

/-- Payments that are measurable and bounded at the possible profiles have all expectations. -/
theorem admissible_of_bounded {K : DirectMechanism ι} (hq : IsAdmissibleRule D K.q)
    (hm : ∀ i, Measurable fun θ => K.t θ i)
    (hb : ∀ i, ∃ B, ∀ θ, IsProfile D θ → |K.t θ i| ≤ B) : K.IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have ht : IsAdmissibleRule D K.t := ⟨hm, hb⟩
  refine ⟨hq, hm, fun i => ?_, fun i z hz => ht.integrable_interim hz⟩
  obtain ⟨B, hB⟩ := hb i
  refine Integrable.of_bound (hm i).aestronglyMeasurable B ?_
  filter_upwards [ae_isProfile D] with θ hθ using hB θ hθ

/-- If truth telling is optimal whatever the types of the others, it is a Bayesian equilibrium
(Börgers, p. 51). -/
theorem isIC_of_expost {K : DirectMechanism ι} (hK : K.IsAdmissible D)
    (h : ∀ i, ∀ y, IsProfile D y → ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      ∀ z ∈ Set.Icc (D i).lo (D i).hi,
        x * K.q (Function.update y i z) i - K.t (Function.update y i z) i ≤
          x * K.q (Function.update y i x) i - K.t (Function.update y i x) i) : K.IsIC D := by
  rw [DirectMechanism.isIC_iff_equilibrium hK]
  intro i x hx z hz
  refine integral_mono_ae (((hK.rule.integrable_interim hz).const_mul x).sub (hK.interim_t i z hz))
    (((hK.rule.integrable_interim hx).const_mul x).sub (hK.interim_t i x hx)) ?_
  filter_upwards [ae_isProfile D] with y hy using h i y hy x hx z hz

/-- Ex post individual rationality implies interim individual rationality. -/
theorem isIR_of_expost {K : DirectMechanism ι} (hK : K.IsAdmissible D)
    (h : ∀ θ, IsProfile D θ → ∀ i, 0 ≤ θ i * K.q θ i - K.t θ i) : K.IsIR D := by
  rw [DirectMechanism.isIR_iff_forall]
  intro i x hx
  have h1 := DirectMechanism.expectedUtility_eq hK x hx
  change 0 ≤ x * K.Q D i x - K.T D i x
  rw [← h1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_isProfile_update D hx] with y hy
  have := h _ hy i
  rwa [Function.update_self] at this

/-! ### The first best -/

omit [DecidableEq ι] in
/-- **(3.21)** (Börgers, p. 50): produce iff `∑ θ_i ≥ c`. Endnote 2: that the good is produced in
the case of equality is arbitrary. -/
noncomputable def firstBestRule (c : ℝ) : (ι → ℝ) → ℝ := {θ | c ≤ ∑ i, θ i}.indicator 1

omit [DecidableEq ι] in
theorem firstBestRule_of_le {θ : ι → ℝ} (h : c ≤ ∑ i, θ i) : firstBestRule c θ = 1 :=
  Set.indicator_of_mem (s := {θ : ι → ℝ | c ≤ ∑ i, θ i}) h 1

omit [DecidableEq ι] in
theorem firstBestRule_of_lt {θ : ι → ℝ} (h : ∑ i, θ i < c) : firstBestRule c θ = 0 :=
  Set.indicator_of_notMem (s := {θ : ι → ℝ | c ≤ ∑ i, θ i}) (not_le.2 h) 1

omit [DecidableEq ι] in
theorem firstBestRule_isDecisionRule (D : ι → TypeDensity) (c : ℝ) :
    IsDecisionRule D (firstBestRule c) ∧ IsDeterministic D (firstBestRule c) :=
  IsDecisionRule.indicator (measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i))

omit [DecidableEq ι] in
/-- **(3.21)** and **(3.22)** (Börgers, p. 50): the first best direct mechanisms. -/
def IsFirstBest (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  ∀ θ, IsProfile D θ → M.q θ = firstBestRule c θ ∧ ∑ i, M.t θ i = c * firstBestRule c θ

omit [DecidableEq ι] in
/-- Börgers, p. 50: at the types `θ`, a decision `g ∈ [0, 1]` and payments that cover the cost give
at most the welfare `max(∑ θ_i - c, 0)`. The maximum is attained exactly if the payments are equal
to the cost, the good is produced when `∑ θ_i > c` and is not produced when `∑ θ_i < c`. -/
theorem claim_3_3_first_best (θ : ι → ℝ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) {t : ι → ℝ}
    (ht : c * g ≤ ∑ i, t i) : welfareAt θ g t ≤ max (∑ i, θ i - c) 0 ∧
      (welfareAt θ g t = max (∑ i, θ i - c) 0 ↔
        ∑ i, t i = c * g ∧ (c < ∑ i, θ i → g = 1) ∧ (∑ i, θ i < c → g = 0)) := by
  have h1 : welfareAt θ g t = (∑ i, θ i - c) * g - (∑ i, t i - c * g) := by
    simp only [welfareAt]; ring
  set S := ∑ i, θ i
  set P := ∑ i, t i
  rw [h1]
  obtain ⟨h2, h3⟩ := hg
  rcases lt_trichotomy S c with h | h | h
  · rw [max_eq_right (by linarith)]
    have h4 : (S - c) * g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
    refine ⟨by linarith, fun h5 => ⟨by linarith, fun h6 => absurd h h6.not_gt, fun _ => ?_⟩, ?_⟩
    · exact (mul_eq_zero.1 (show (S - c) * g = 0 by linarith)).resolve_left (by linarith)
    · rintro ⟨h5, -, h6⟩
      rw [h6 h] at h5 ⊢
      linarith
  · rw [h, sub_self, max_self]
    refine ⟨by linarith, fun h5 => ⟨by linarith, fun h6 => absurd h6 (lt_irrefl _),
      fun h6 => absurd h6 (lt_irrefl _)⟩, fun h5 => by linarith [h5.1]⟩
  · rw [max_eq_left (by linarith)]
    have h4 : (S - c) * g ≤ S - c := mul_le_of_le_one_right (by linarith) h3
    refine ⟨by linarith, fun h5 => ⟨by linarith, fun _ => ?_, fun h6 => absurd h h6.not_gt⟩, ?_⟩
    · have h6 : (S - c) * (g - 1) = 0 := by linarith
      have := (mul_eq_zero.1 h6).resolve_left (by linarith)
      linarith
    · rintro ⟨h5, h6, -⟩
      rw [h6 h] at h5 ⊢
      linarith

omit [DecidableEq ι] in
/-- Börgers, p. 50: first best mechanisms maximise welfare at every type vector among all mechanisms
that are ex post budget balanced. -/
theorem claim_3_3_first_best_optimal {M : PublicMechanism ι} (hM : IsFirstBest D c M)
    {M' : PublicMechanism ι} (hg : IsDecisionRule D M'.q)
    (hb : IsExPostBalanced D M'.toDirect fun θ => c * M'.q θ) {θ : ι → ℝ} (hθ : IsProfile D θ) :
    welfareAt θ (M'.q θ) (M'.t θ) ≤ welfareAt θ (M.q θ) (M.t θ) := by
  obtain ⟨h1, h2⟩ := hM θ hθ
  refine (claim_3_3_first_best θ (hg.mem_Icc θ hθ) (hb θ hθ)).1.trans_eq ?_
  have h3 := (firstBestRule_isDecisionRule D c).1.mem_Icc θ hθ
  rw [h1]
  refine ((claim_3_3_first_best θ h3 h2.ge).2.2 ⟨h2, fun h => firstBestRule_of_le h.le,
    fun h => firstBestRule_of_lt h⟩).symm

/-! ### Payments for a given decision rule -/

/-- A decision rule that is increasing in the type of agent `i`, whatever the types of the others,
has an increasing `Q_i`. -/
theorem monotoneOn_interimAlloc_public {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g) {i : ι}
    (h : ∀ y, IsProfile D y →
      MonotoneOn (fun z => g (Function.update y i z)) (Set.Icc (D i).lo (D i).hi)) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => g θ) i) (Set.Icc (D i).lo (D i).hi) :=
  hg.isAdmissibleRule.monotoneOn_interimAlloc h

theorem interimAlloc_public_nonneg {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g) (i : ι) :
    ∀ z ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ interimAlloc D (fun θ (_ : ι) => g θ) i z := fun _ hz =>
  (hg.isAdmissibleRule.interimAlloc_mem (a := 0) (b := 1) hg.mem_Icc hz).1

/-- Every decision rule with increasing `Q_i` is part of an incentive compatible mechanism whose
payments are equal to the cost at every type vector. The utilities `u i` of the lowest types can be
chosen freely, as long as their sum is `E[g (∑ ψ_i - c)]`; if they are nonnegative, the mechanism is
individually rational. -/
theorem exists_balanced_mechanism [Nontrivial ι] {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g)
    (hmono : ∀ i, MonotoneOn (interimAlloc D (fun θ (_ : ι) => g θ) i)
      (Set.Icc (D i).lo (D i).hi)) {u : ι → ℝ}
    (hu : ∑ i, u i = ∫ θ, g θ * virtualSurplus D c θ ∂prior D) :
    ∃ M : PublicMechanism ι, M.q = g ∧ M.toDirect.IsAdmissible D ∧ M.toDirect.IsIC D ∧
      ((∀ i, 0 ≤ u i) → M.toDirect.IsIR D) ∧ (∀ i, M.toDirect.U D i (D i).lo = u i) ∧
      ∀ θ, ∑ i, M.t θ i = c * g θ := by
  set K := canonical D (fun θ (_ : ι) => g θ) u
  have hA : K.IsAdmissible D := hg.isAdmissibleRule.canonical_isAdmissible u
  have hC : K.IsIC D := canonical_isIC D hmono u
  have hrev : K.revenue D = ∫ θ, c * g θ ∂prior D := by
    have h1 := equation_3_20 (c := c) (M := ⟨g, K.t⟩) hg hA hC
    have h2 : ∀ i, (PublicMechanism.toDirect ⟨g, K.t⟩).U D i (D i).lo = u i := fun i =>
      canonical_U_lowest D _ u i
    simp only [h2, hu, sub_self] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨K', h1, h2, h3⟩ := proposition_3_6_equality hA (hg.measurable.const_mul c)
    (hg.integrable.const_mul c) hrev
  have h4 : (⟨g, K'.t⟩ : PublicMechanism ι).toDirect = K' := by
    have : K'.q = fun θ _ => g θ := h2.1
    simp only [PublicMechanism.toDirect, ← this]
  refine ⟨⟨g, K'.t⟩, rfl, ?_, ?_, ?_, ?_, h3⟩
  · rw [h4]; exact h1
  · rw [h4]; exact (claim_3_3_equivalent_isIC h2).2 hC
  · intro h
    rw [h4]
    exact (claim_3_3_equivalent_isIR h2).2 (canonical_isIR (interimAlloc_public_nonneg hg) h)
  · intro i
    rw [h4, h2.U_eq (lo_mem _)]
    exact canonical_U_lowest D _ u i

/-- Börgers, p. 54: it is no loss to balance the budget exactly at every type vector. For every
feasible mechanism there is a feasible one with the same decision rule and at least the same welfare
whose payments are equal to the cost in every state: a surplus is returned to the agents, whose
lowest types then have a higher utility (p. 55 says that the utilities are reduced). -/
theorem claim_3_3_exact_balance [Nontrivial ι] {M : PublicMechanism ι} (hM : M.IsFeasible D c) :
    ∃ M' : PublicMechanism ι, M'.q = M.q ∧ M'.IsFeasible D c ∧
      (∀ θ, ∑ i, M'.t θ i = c * M'.q θ) ∧ M'.profit D c = 0 ∧ M.welfare D ≤ M'.welfare D ∧
      ∀ i, M.toDirect.U D i (D i).lo ≤ M'.toDirect.U D i (D i).lo := by
  obtain ⟨⟨hg, hA, hC, hR⟩, hB⟩ := hM
  have h0 := (isExAnteBalanced_iff_profit hA).1 hB
  have h1 := equation_3_20 (c := c) hg hA hC
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set u : ι → ℝ := fun i => M.toDirect.U D i (D i).lo + M.profit D c / Fintype.card ι
  have hle : ∀ i, M.toDirect.U D i (D i).lo ≤ u i := fun i =>
    le_add_of_nonneg_right (div_nonneg h0 hN.le)
  have hu : ∑ i, u i = ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D := by
    simp only [u, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN.ne', h1]
    ring
  obtain ⟨M', h2, h3, h4, h5, h6, h7⟩ := exists_balanced_mechanism hg
    (fun i => DirectMechanism.lemma_3_1 hC i) hu
  have hg' : IsDecisionRule D M'.q := h2 ▸ hg
  have hp : M'.profit D c = 0 := by
    have h8 := equation_3_20 (c := c) hg' h3 h4
    rw [h8, h2, ← hu]
    simp only [h6, sub_self]
  have h8 := welfare_eq (c := c) hg hA
  have h9 := welfare_eq (c := c) hg' h3
  refine ⟨M', h2, ⟨⟨hg', h3, h4, h5 fun i => (hR i _ (lo_mem _)).trans (hle i)⟩,
    (isExAnteBalanced_iff_profit h3).2 hp.ge⟩, fun θ => by rw [h7, h2], hp, ?_, fun i => ?_⟩
  · rw [h9, h2, hp, h8]
    linarith
  · rw [h6]; exact hle i

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The pivot mechanism and the impossibility of the first best

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.3.4 (pp. 50-54), and the
public goods part of Problem (b) (p. 75).

* `pivotMechanism` (Definition 3.8), `lemma_3_6`, `lemma_3_7`, `lemma_3_8`; `equation_3_24`.
* `groves_expost`: a mechanism with the first best rule in which the payment of each agent is
  `q*(θ) (c - ∑_{j ≠ i} θ_j)` plus any function of the other agents' types makes truth telling a
  dominant strategy (the remark on VCG mechanisms, p. 52).
* `proposition_3_7`: a first best mechanism that is incentive compatible and individually rational
  exists iff `∑ lo_i ≥ c` or `∑ hi_i ≤ c`. `proposition_3_7_ae` excludes also mechanisms that are
  first best with probability one only and balance the budget ex ante.
* `problem_3_b_public_IC_IR` and its variants: the first best rule can be combined with any
  two of incentive compatibility, individual rationality and ex post budget balance.

**Repair of the proof of Lemma 3.8** (p. 54). The printed argument for a strict deficit relies on
types `θ_i > lo_i` of the agents who are not pivotal. There need not be any: with two agents,
uniform types on `[0, 1]` and `c = 3/2`, everybody is pivotal whenever the good is produced
(`lemma_3_8_all_pivotal`). The deficit is strict whenever `∑ θ_i > c` and `θ_i > lo_i` for all `i`
(`pivot_deficit`), and this event has positive probability.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sums over the other agents -/

/-- The sum of the other agents' types, `∑_{j ≠ i} θ_j`. -/
def othersSum (θ : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ Finset.univ.erase i, θ j

theorem add_othersSum (θ : ι → ℝ) (i : ι) : θ i + othersSum θ i = ∑ j, θ j :=
  Finset.add_sum_erase _ _ (Finset.mem_univ i)

theorem othersSum_update (θ : ι → ℝ) (i : ι) (z : ℝ) :
    othersSum (Function.update θ i z) i = othersSum θ i :=
  Finset.sum_congr rfl fun _ hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

theorem sum_update_eq (θ : ι → ℝ) (i : ι) (z : ℝ) :
    ∑ j, Function.update θ i z j = z + othersSum θ i := by
  rw [← add_othersSum _ i, othersSum_update, Function.update_self]

theorem measurable_othersSum (i : ι) : Measurable fun θ : ι → ℝ => othersSum θ i :=
  Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j

theorem othersSum_bounded (D : ι → TypeDensity) (i : ι) :
    ∃ B, ∀ θ, IsProfile D θ → |othersSum θ i| ≤ B := by
  refine ⟨∑ j ∈ Finset.univ.erase i, (|(D j).lo| + |(D j).hi|), fun θ hθ => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => MWG.MechanismDesign.re_abs_le_of_mem (hθ j))

/-- The first best rule after a report `z` of agent `i`. -/
theorem firstBestRule_update (c : ℝ) (θ : ι → ℝ) (i : ι) (z : ℝ) :
    firstBestRule c (Function.update θ i z) = if c ≤ z + othersSum θ i then 1 else 0 := by
  split_ifs with h
  · exact firstBestRule_of_le (by rwa [sum_update_eq])
  · exact firstBestRule_of_lt (by rw [sum_update_eq]; exact not_le.1 h)

theorem measurable_firstBestRule_update (c : ℝ) (i : ι) (z : ℝ) :
    Measurable fun θ : ι → ℝ => firstBestRule c (Function.update θ i z) := by
  have hm : Measurable (firstBestRule (ι := ι) c) :=
    measurable_one.indicator (measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j))
  exact hm.comp ((measurable_replace i).comp measurable_prodMk_left)

/-- The social surplus at the first best: `q*(z, θ_{-i}) (z + ∑_{j ≠ i} θ_j - c)` is the positive
part of the bracket. -/
theorem firstBestRule_update_mul (c : ℝ) (θ : ι → ℝ) (i : ι) (z : ℝ) :
    firstBestRule c (Function.update θ i z) * (z + othersSum θ i - c) =
      max (z + othersSum θ i - c) 0 := by
  rw [firstBestRule_update]
  split_ifs with h
  · rw [one_mul, max_eq_left (by linarith)]
  · rw [zero_mul, max_eq_right (by linarith)]

/-! ### The pivot mechanism -/

/-- **Definition 3.8** (Börgers, p. 51): the pivot mechanism,
`t_i(θ) = lo_i q*(lo_i, θ_{-i}) + (q*(θ) - q*(lo_i, θ_{-i})) (c - ∑_{j ≠ i} θ_j)`. -/
noncomputable def pivotMechanism (D : ι → TypeDensity) (c : ℝ) : PublicMechanism ι where
  q := firstBestRule c
  t θ i := (D i).lo * firstBestRule c (Function.update θ i (D i).lo) +
    (firstBestRule c θ - firstBestRule c (Function.update θ i (D i).lo)) * (c - othersSum θ i)

/-- The remark on VCG mechanisms (Börgers, p. 52): if the payment of agent `i` is the term
`q*(θ) (c - ∑_{j ≠ i} θ_j)`, which aligns her interest with social welfare, plus a term `h i θ` that
does not depend on her report, then truth telling is optimal whatever the others' types are. -/
theorem groves_expost (c : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : ∀ i θ z, h i (Function.update θ i z) = h i θ) (i : ι) (y : ι → ℝ) (x z : ℝ) :
    x * firstBestRule c (Function.update y i z) -
        (firstBestRule c (Function.update y i z) * (c - othersSum (Function.update y i z) i) +
          h i (Function.update y i z)) ≤
      x * firstBestRule c (Function.update y i x) -
        (firstBestRule c (Function.update y i x) * (c - othersSum (Function.update y i x) i) +
          h i (Function.update y i x)) := by
  rw [hh, hh, othersSum_update, othersSum_update]
  have h1 := firstBestRule_update_mul c y i x
  have h2 : firstBestRule c (Function.update y i z) * (x + othersSum y i - c) ≤
      max (x + othersSum y i - c) 0 := by
    rw [firstBestRule_update]
    split_ifs
    · rw [one_mul]; exact le_max_left _ _
    · rw [zero_mul]; exact le_max_right _ _
  linarith

/-- The payoff of type `x` of agent `i` in the pivot mechanism when she tells the truth: the part of
the social surplus that is due to the difference between `x` and the lowest type. -/
theorem pivot_payoff (D : ι → TypeDensity) (c : ℝ) (y : ι → ℝ) (i : ι) (x : ℝ) :
    x * (pivotMechanism D c).q (Function.update y i x) -
        (pivotMechanism D c).t (Function.update y i x) i =
      max (x + othersSum y i - c) 0 - max ((D i).lo + othersSum y i - c) 0 := by
  rw [← firstBestRule_update_mul c y i x, ← firstBestRule_update_mul c y i (D i).lo]
  simp only [pivotMechanism, Function.update_idem, othersSum_update]
  ring

theorem pivot_dominant (D : ι → TypeDensity) (c : ℝ) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    x * (pivotMechanism D c).q (Function.update y i z) -
        (pivotMechanism D c).t (Function.update y i z) i ≤
      x * (pivotMechanism D c).q (Function.update y i x) -
        (pivotMechanism D c).t (Function.update y i x) i := by
  have := groves_expost c (h := fun i θ => firstBestRule c (Function.update θ i (D i).lo) *
    ((D i).lo - (c - othersSum θ i)))
    (fun i θ z => by simp only [Function.update_idem, othersSum_update]) i y x z
  simp only [pivotMechanism]
  linarith

theorem pivot_admissible (D : ι → TypeDensity) (c : ℝ) :
    (pivotMechanism D c).toDirect.IsAdmissible D := by
  have hq := (firstBestRule_isDecisionRule D c).1
  have h01 : ∀ θ : ι → ℝ, |firstBestRule c θ| ≤ 1 := fun θ => by
    rcases le_or_gt c (∑ i, θ i) with h | h
    · rw [firstBestRule_of_le h, abs_one]
    · rw [firstBestRule_of_lt h, abs_zero]; exact zero_le_one
  refine admissible_of_bounded hq.isAdmissibleRule (fun i => ?_) fun i => ?_
  · have h1 := measurable_firstBestRule_update c i (D i).lo
    exact (h1.const_mul _).add ((hq.measurable.sub h1).mul
      ((measurable_othersSum i).const_sub c))
  · obtain ⟨B, hB⟩ := othersSum_bounded D i
    refine ⟨|(D i).lo| * 1 + (1 + 1) * (|c| + B), fun θ hθ => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h01 _) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (h01 _) (h01 _)))
        ((abs_sub _ _).trans (add_le_add le_rfl (hB θ hθ))) (abs_nonneg _) (by norm_num)

/-- **Lemma 3.6** (Börgers, p. 51). The pivot mechanism is incentive compatible and individually
rational. Moreover truth telling is a dominant strategy, no type ever gets a negative utility, and
the lowest types have expected utility zero. -/
theorem lemma_3_6 (D : ι → TypeDensity) (c : ℝ) :
    (pivotMechanism D c).IsImplementable D ∧
      (∀ i y x z, x * (pivotMechanism D c).q (Function.update y i z) -
          (pivotMechanism D c).t (Function.update y i z) i ≤
        x * (pivotMechanism D c).q (Function.update y i x) -
          (pivotMechanism D c).t (Function.update y i x) i) ∧
      (∀ θ, IsProfile D θ → ∀ i, 0 ≤
        θ i * (pivotMechanism D c).q θ - (pivotMechanism D c).t θ i) ∧
      ∀ i, (pivotMechanism D c).toDirect.U D i (D i).lo = 0 := by
  have hA := pivot_admissible D c
  have h1 : ∀ θ, IsProfile D θ → ∀ i, 0 ≤
      θ i * (pivotMechanism D c).q θ - (pivotMechanism D c).t θ i := fun θ hθ i => by
    have := pivot_payoff D c θ i (θ i)
    rw [Function.update_eq_self] at this
    rw [this]
    exact sub_nonneg.2 (max_le_max_right 0 (by linarith [(hθ i).1]))
  refine ⟨⟨(firstBestRule_isDecisionRule D c).1, hA,
    isIC_of_expost hA fun i y _ x _ z _ => pivot_dominant D c y i x z,
    isIR_of_expost hA h1⟩, fun i y x z => pivot_dominant D c y i x z, h1, fun i => ?_⟩
  have h2 := DirectMechanism.expectedUtility_eq hA (D i).lo (lo_mem (D i))
  change (D i).lo * _ - _ = _
  rw [← h2]
  have h3 : ∀ y, (D i).lo * (pivotMechanism D c).toDirect.q (Function.update y i (D i).lo) i -
      (pivotMechanism D c).toDirect.t (Function.update y i (D i).lo) i = 0 := fun y => by
    have := pivot_payoff D c y i (D i).lo
    rw [sub_self] at this
    exact this
  simp only [DirectMechanism.expectedUtility, h3, integral_zero]

/-- **Lemma 3.7** (Börgers, p. 52). No incentive compatible, individually rational mechanism that
implements the first best rule has a larger expected budget surplus than the pivot mechanism. It is
enough that the rule is first best with probability one. -/
theorem lemma_3_7 {D : ι → TypeDensity} {c : ℝ} {M : PublicMechanism ι} (hM : M.IsImplementable D)
    (hq : ∀ᵐ θ ∂prior D, M.q θ = firstBestRule c θ) :
    M.profit D c ≤ (pivotMechanism D c).profit D c := by
  obtain ⟨h1, -, -, h2⟩ := lemma_3_6 D c
  have h3 := PublicMechanism.equation_3_20 (c := c) h1.rule h1.admissible h1.isIC
  simp only [h2, Finset.sum_const_zero, sub_zero] at h3
  refine (PublicMechanism.profit_le hM).trans_eq ?_
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [hq] with θ hθ
  rw [hθ]; rfl

/-- The payments in the pivot mechanism when the good is produced: a pivotal agent, whose lowest
type would lead to no production, pays `c - ∑_{j ≠ i} θ_j`; the others pay `lo_i`. -/
theorem pivot_payment_of_le (D : ι → TypeDensity) {c : ℝ} {θ : ι → ℝ} (h : c ≤ ∑ i, θ i) (i : ι) :
    (pivotMechanism D c).t θ i =
      if (D i).lo + othersSum θ i < c then c - othersSum θ i else (D i).lo := by
  simp only [pivotMechanism, firstBestRule_of_le h, firstBestRule_update]
  by_cases h1 : (D i).lo + othersSum θ i < c
  · simp [h1, not_le.2 h1]
  · simp [h1, not_lt.1 h1]

/-- If the good is not produced nobody pays (Börgers, p. 53). -/
theorem pivot_payment_of_lt (D : ι → TypeDensity) {c : ℝ} {θ : ι → ℝ} (hθ : IsProfile D θ)
    (h : ∑ i, θ i < c) (i : ι) : (pivotMechanism D c).t θ i = 0 := by
  have h1 : ¬c ≤ (D i).lo + othersSum θ i := by
    have := add_othersSum θ i
    have := (hθ i).1
    linarith
  simp [pivotMechanism, firstBestRule_of_lt h, firstBestRule_update, h1]

/-- **(3.24)** (Börgers, p. 53). If the good is produced and `P` is the set of the pivotal agents,
the payments add up to `|P| c - (|P| - 1) ∑ θ_j - ∑_{i ∉ P} (θ_i - lo_i)`. -/
theorem equation_3_24 (D : ι → TypeDensity) {c : ℝ} {θ : ι → ℝ} (h : c ≤ ∑ i, θ i)
    {P : Finset ι} (hP : ∀ i, i ∈ P ↔ (D i).lo + othersSum θ i < c) :
    ∑ i, (pivotMechanism D c).t θ i =
      P.card * c - (P.card - 1) * ∑ j, θ j - ∑ i ∈ Pᶜ, (θ i - (D i).lo) := by
  have h1 : ∑ i ∈ P, (pivotMechanism D c).t θ i = ∑ i ∈ P, (c - ∑ j, θ j + θ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pivot_payment_of_le D h, ← add_othersSum θ i]
    simp only [(hP i).1 hi, ↓reduceIte]
    ring
  have h2 : ∑ i ∈ Pᶜ, (pivotMechanism D c).t θ i = ∑ i ∈ Pᶜ, (D i).lo := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pivot_payment_of_le D h]
    simp only [mt (hP i).2 (Finset.mem_compl.1 hi), ↓reduceIte]
  have h3 := Finset.sum_add_sum_compl P θ
  rw [← Finset.sum_add_sum_compl P, h1, h2, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_sub_distrib, nsmul_eq_mul, ← h3]
  ring

/-- The ex post deficit of the pivot mechanism (Börgers, pp. 53-54). If `∑ lo_i < c` the payments
never exceed the cost. They are smaller than the cost whenever `∑ θ_i > c` and every type is above
the lowest one. The second part repairs the proof of Lemma 3.8. -/
theorem pivot_deficit [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ} (hc : ∑ i, (D i).lo < c)
    {θ : ι → ℝ} (hθ : IsProfile D θ) :
    ∑ i, (pivotMechanism D c).t θ i ≤ c * (pivotMechanism D c).q θ ∧
      (c < ∑ i, θ i → (∀ i, (D i).lo < θ i) →
        ∑ i, (pivotMechanism D c).t θ i < c * (pivotMechanism D c).q θ) := by
  rcases lt_or_ge (∑ i, θ i) c with h | h
  · refine ⟨?_, fun h' => absurd h h'.not_gt⟩
    have : (pivotMechanism D c).q θ = 0 := firstBestRule_of_lt h
    simp [pivot_payment_of_lt D hθ h, this]
  have hq : (pivotMechanism D c).q θ = 1 := firstBestRule_of_le h
  rw [hq, mul_one]
  set e := ∑ i, θ i - c
  have he : 0 ≤ e := sub_nonneg.2 h
  have ht : ∀ i, (pivotMechanism D c).t θ i = θ i - min (θ i - (D i).lo) e := fun i => by
    have h1 := add_othersSum θ i
    rw [pivot_payment_of_le D h]
    split_ifs with h2
    · rw [min_eq_right (by simp only [e]; linarith)]; simp only [e]; linarith
    · rw [min_eq_left (by simp only [e]; linarith)]; linarith
  have hsum : ∑ i, (pivotMechanism D c).t θ i = c + e - ∑ i, min (θ i - (D i).lo) e := by
    simp only [ht, Finset.sum_sub_distrib, e]; ring
  have hm : ∀ i ∈ Finset.univ, 0 ≤ min (θ i - (D i).lo) e := fun i _ =>
    le_min (sub_nonneg.2 (hθ i).1) he
  rw [hsum]
  by_cases hbig : ∃ i, e ≤ θ i - (D i).lo
  · obtain ⟨i, hi⟩ := hbig
    have h1 := Finset.single_le_sum hm (Finset.mem_univ i)
    rw [min_eq_right hi] at h1
    refine ⟨by linarith, fun h2 h3 => ?_⟩
    obtain ⟨j, hj⟩ := exists_ne i
    have h4 : e + min (θ j - (D j).lo) e ≤ ∑ i, min (θ i - (D i).lo) e := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
        fun k hk _ => hm k hk
      rwa [Finset.sum_pair hj.symm, min_eq_right hi] at this
    have h5 : 0 < min (θ j - (D j).lo) e := lt_min (sub_pos.2 (h3 j)) (sub_pos.2 h2)
    linarith
  · have h1 : ∑ i, min (θ i - (D i).lo) e = ∑ i, θ i - ∑ i, (D i).lo := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => min_eq_left (not_le.1 fun h => hbig ⟨i, h⟩).le
    have h2 : c + e = ∑ i, θ i := by simp only [e]; ring
    rw [h1, h2]
    exact ⟨by linarith, fun _ _ => by linarith⟩

/-- The gap in the printed proof of Lemma 3.8 (Börgers, p. 54): with two agents, types in `[0, 1]`
and `c = 3/2`, whenever the good is produced both agents are pivotal, so that no agent `i ∉ P` with
`θ_i > lo_i` exists, on whom the printed argument relies. -/
theorem lemma_3_8_all_pivotal {θ : Fin 2 → ℝ}
    (hθ : IsProfile (fun _ => MWG.MechanismDesign.uniform01) θ) (i : Fin 2) :
    MWG.MechanismDesign.uniform01.lo + othersSum θ i < 3 / 2 := by
  have h0 : MWG.MechanismDesign.uniform01.lo = 0 := rfl
  have h1 : ∀ j, θ j ≤ 1 := fun j => (hθ j).2
  have h2 := add_othersSum θ i
  rw [Fin.sum_univ_two] at h2
  have := h1 0
  have := h1 1
  fin_cases i <;> simp at h2 ⊢ <;> linarith

/-! ### Events of positive probability -/

omit [DecidableEq ι] in
/-- Every number in `[∑ lo_i, ∑ hi_i)` is the sum of types `lo_i ≤ r_i < hi_i`. -/
theorem exists_types_with_sum (D : ι → TypeDensity) {v : ℝ} (h1 : ∑ i, (D i).lo ≤ v)
    (h2 : v < ∑ i, (D i).hi) : ∃ r : ι → ℝ, (∀ i, (D i).lo ≤ r i ∧ r i < (D i).hi) ∧
      ∑ i, r i = v := by
  set L := ∑ i, (D i).lo
  set H := ∑ i, (D i).hi
  have hd : 0 < H - L := by linarith
  set s := (H - v) / (H - L)
  have hs0 : 0 < s := div_pos (by linarith) hd
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨fun i => (D i).hi - s * ((D i).hi - (D i).lo), fun i => ?_, ?_⟩
  · have := sub_pos.2 (D i).lo_lt_hi
    exact ⟨by nlinarith, by linarith [mul_pos hs0 this]⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change H - (H - v) / (H - L) * (H - L) = v
    rw [div_mul_cancel₀ _ hd.ne']
    ring

omit [DecidableEq ι] in
/-- With positive probability every type is above a given `r_i < hi_i`. -/
theorem prior_above_pos (D : ι → TypeDensity) {r : ι → ℝ}
    (hr : ∀ i, (D i).lo ≤ r i ∧ r i < (D i).hi) :
    0 < prior D (Set.univ.pi fun i => Set.Ioo (r i) (D i).hi) := by
  have := fun j => (D j).isProbabilityMeasure
  rw [prior, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    ((D i).measure_Ioo_pos (hr i).1 (hr i).2 le_rfl).ne')

/-- **Lemma 3.8** (Börgers, p. 53). If `∑ lo_i < c < ∑ hi_i`, the expected budget surplus of the
pivot mechanism is negative. -/
theorem lemma_3_8 [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ} (h1 : ∑ i, (D i).lo < c)
    (h2 : c < ∑ i, (D i).hi) : (pivotMechanism D c).profit D c < 0 := by
  have hA := pivot_admissible D c
  have hs : Integrable (fun θ => ∑ i, (pivotMechanism D c).t θ i) (prior D) :=
    integrable_finsetSum _ fun i _ => hA.integrable_t i
  have hq := ((firstBestRule_isDecisionRule D c).1.integrable).const_mul c
  have hle : ∀ᵐ θ ∂prior D,
      ∑ i, (pivotMechanism D c).t θ i ≤ c * (pivotMechanism D c).q θ := by
    filter_upwards [ae_isProfile D] with θ hθ using (pivot_deficit h1 hθ).1
  have e : (pivotMechanism D c).toDirect.revenue D =
      ∫ θ, ∑ i, (pivotMechanism D c).t θ i ∂prior D := (integral_sum_payments hA).symm
  rw [PublicMechanism.profit, e, sub_neg]
  refine lt_of_le_of_ne (integral_mono_ae hs hq hle) fun h3 => ?_
  have h4 := (integral_eq_iff_of_ae_le hs hq hle).1 h3
  obtain ⟨r, hr, hrs⟩ := exists_types_with_sum D h1.le h2
  refine (prior_above_pos D hr).ne' (measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h4))
  have h5 : ∀ i, r i < θ i ∧ θ i < (D i).hi := fun i => hθ i (Set.mem_univ i)
  have h6 : IsProfile D θ := fun i => ⟨(hr i).1.trans (h5 i).1.le, (h5 i).2.le⟩
  refine ((pivot_deficit h1 h6).2 ?_ fun i => (hr i).1.trans_lt (h5 i).1).ne
  rw [← hrs]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (h5 i).1

omit [DecidableEq ι] in
/-- The first best rule violates the constraint (3.30) in the nontrivial case. -/
theorem firstBest_virtual_neg [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ}
    (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi) :
    ∫ θ, firstBestRule c θ * virtualSurplus D c θ ∂prior D < 0 := by
  classical
  obtain ⟨h3, -, -, h4⟩ := lemma_3_6 D c
  have h5 := PublicMechanism.equation_3_20 (c := c) h3.rule h3.admissible h3.isIC
  simp only [h4, Finset.sum_const_zero, sub_zero] at h5
  have := lemma_3_8 h1 h2
  rw [h5] at this
  exact this

/-! ### Proposition 3.7 -/

/-- **Proposition 3.7, impossibility** (Börgers, p. 50). If `∑ lo_i < c < ∑ hi_i`, no incentive
compatible, individually rational and ex ante budget balanced mechanism has a decision rule that is
first best with probability one. -/
theorem proposition_3_7_ae [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ}
    (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi) {M : PublicMechanism ι}
    (hM : M.IsFeasible D c) : ¬∀ᵐ θ ∂prior D, M.q θ = firstBestRule c θ := fun hq => by
  have h3 := (PublicMechanism.isExAnteBalanced_iff_profit hM.implementable.admissible).1
    hM.balanced
  have h4 := lemma_3_7 hM.implementable hq
  have h5 := lemma_3_8 h1 h2
  linarith

/-- The first trivial case (Börgers, p. 51): if `∑ lo_i ≥ c`, the good is always produced and agent
`i` pays a fixed share of the cost, `c/N` if all lowest types are equal. -/
theorem proposition_3_7_always [Nonempty ι] {D : ι → TypeDensity} {c : ℝ}
    (h : c ≤ ∑ i, (D i).lo) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D ∧
      (∀ θ, M.q θ = 1) ∧
      ∀ θ i, M.t θ i = (D i).lo - (∑ j, (D j).lo - c) / Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set p : ι → ℝ := fun i => (D i).lo - (∑ j, (D j).lo - c) / Fintype.card ι
  have hp : ∀ i, p i ≤ (D i).lo := fun i =>
    sub_le_self _ (div_nonneg (sub_nonneg.2 h) hN.le)
  have hr : IsDecisionRule D fun _ : ι → ℝ => (1 : ℝ) :=
    ⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hA : (PublicMechanism.toDirect ⟨fun _ => 1, fun _ => p⟩).IsAdmissible D :=
    admissible_of_bounded hr.isAdmissibleRule (fun _ => measurable_const)
      fun i => ⟨|p i|, fun _ _ => le_rfl⟩
  refine ⟨⟨fun _ => 1, fun _ => p⟩, fun θ hθ => ?_, ⟨hr, hA,
    isIC_of_expost hA fun _ _ _ _ _ _ _ => le_rfl,
    isIR_of_expost hA fun θ hθ i => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  · have h1 : firstBestRule c θ = 1 :=
      firstBestRule_of_le (h.trans (Finset.sum_le_sum fun i _ => (hθ i).1))
    rw [h1]
    refine ⟨rfl, ?_⟩
    simp only [p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN.ne']
    ring
  · change 0 ≤ θ i * 1 - p i
    linarith [hp i, (hθ i).1]

/-- The second trivial case (Börgers, p. 51): if `∑ hi_i ≤ c`, the good is produced with probability
zero and with probability one nobody pays anything. (If `∑ hi_i = c`, rule (3.21) produces the good
when all agents have the highest type; they pay their valuations then.) -/
theorem proposition_3_7_never [Nontrivial ι] {D : ι → TypeDensity} {c : ℝ}
    (h : ∑ i, (D i).hi ≤ c) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D ∧
      ∀ᵐ θ ∂prior D, M.q θ = 0 ∧ ∀ i, M.t θ i = 0 := by
  have := isProbabilityMeasure_prior D
  have hr := (firstBestRule_isDecisionRule D c).1
  have hA : (PublicMechanism.toDirect ⟨firstBestRule c, fun θ i => θ i * firstBestRule c θ⟩
      ).IsAdmissible D := by
    refine admissible_of_bounded hr.isAdmissibleRule
      (fun i => (measurable_pi_apply i).mul hr.measurable)
      fun i => ⟨(|(D i).lo| + |(D i).hi|) * 1, fun θ hθ => ?_⟩
    change |θ i * firstBestRule c θ| ≤ _
    rw [abs_mul]
    refine mul_le_mul (MWG.MechanismDesign.re_abs_le_of_mem (hθ i)) ?_ (abs_nonneg _)
      (by positivity)
    have := hr.mem_Icc θ hθ
    rw [abs_of_nonneg this.1]; exact this.2
  have hzero : ∀ (i : ι), ∀ z ∈ Set.Icc (D i).lo (D i).hi, ∀ᵐ y ∂prior D,
      firstBestRule c (Function.update y i z) = 0 := fun i z hz => by
    obtain ⟨j, hj⟩ := exists_ne i
    filter_upwards [ae_isProfile D, ae_type_ne D j (g := fun _ => (D j).hi) measurable_const
      fun _ _ => rfl] with y hy hyj
    refine firstBestRule_of_lt ((Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      ).trans_le h)
    · exact (isProfile_update hy hz k).2
    · rw [Function.update_of_ne hj]
      exact lt_of_le_of_ne (hy j).2 hyj
  refine ⟨⟨firstBestRule c, fun θ i => θ i * firstBestRule c θ⟩, fun θ hθ => ⟨rfl, ?_⟩,
    ⟨hr, hA, ?_, isIR_of_expost hA fun θ _ i => ?_⟩, ?_⟩
  · change ∑ i, θ i * firstBestRule c θ = _
    rw [← Finset.sum_mul]
    rcases lt_or_ge (∑ i, θ i) c with h1 | h1
    · rw [firstBestRule_of_lt h1]; simp
    · rw [le_antisymm ((Finset.sum_le_sum fun i _ => (hθ i).2).trans h) h1]
  · rw [DirectMechanism.isIC_iff_equilibrium hA]
    have h0 : ∀ i, ∀ x, ∀ z ∈ Set.Icc (D i).lo (D i).hi, (PublicMechanism.toDirect
        ⟨firstBestRule c, fun θ i => θ i * firstBestRule c θ⟩).expectedUtility D i x z = 0 :=
      fun i x z hz => by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hzero i z hz] with y hy
        simp [PublicMechanism.toDirect, hy]
    intro i x hx z hz
    rw [h0 i x z hz, h0 i x x hx]
  · change 0 ≤ θ i * firstBestRule c θ - θ i * firstBestRule c θ
    rw [sub_self]
  · obtain ⟨i, -⟩ := exists_pair_ne ι
    have hm : MeasurableSet {θ : ι → ℝ | firstBestRule c θ = 0} :=
      measurableSet_eq_fun hr.measurable measurable_const
    have := (ae_prior_iff_interim D i hm).2 (by
      filter_upwards [ae_type_mem (D i)] with z hz using hzero i z hz)
    filter_upwards [this] with θ hθ
    have hθ : firstBestRule c θ = 0 := hθ
    exact ⟨hθ, fun i => mul_eq_zero_of_right (θ i) hθ⟩

/-- **Proposition 3.7** (Börgers, p. 50). An incentive compatible and individually rational first
best mechanism exists iff `∑ lo_i ≥ c` or `∑ hi_i ≤ c`. -/
theorem proposition_3_7 [Nontrivial ι] (D : ι → TypeDensity) (c : ℝ) :
    (∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D) ↔
      c ≤ ∑ i, (D i).lo ∨ ∑ i, (D i).hi ≤ c := by
  constructor
  · rintro ⟨M, hM, hI⟩
    by_contra! h
    refine proposition_3_7_ae h.1 h.2 (M := M) ⟨hI, ?_⟩ ?_
    · refine claim_3_3_expost_imp_exante hI.admissible (hI.rule.integrable.const_mul c)
        fun θ hθ => ?_
      obtain ⟨h1, h2⟩ := hM θ hθ
      change c * M.q θ ≤ ∑ i, M.t θ i
      rw [h1, h2]
    · filter_upwards [ae_isProfile D] with θ hθ using (hM θ hθ).1
  · rintro (h | h)
    · obtain ⟨M, h1, h2, -⟩ := proposition_3_7_always h
      exact ⟨M, h1, h2⟩
    · obtain ⟨M, h1, h2, -⟩ := proposition_3_7_never h
      exact ⟨M, h1, h2⟩

/-- **Proposition 3.7** in the notation of the book: all agents have the type interval `[lo, hi]`,
and the condition is `N lo ≥ c` or `N hi ≤ c`. -/
theorem proposition_3_7_common [Nontrivial ι] (D : ι → TypeDensity) (c lo hi : ℝ)
    (hlo : ∀ i, (D i).lo = lo) (hhi : ∀ i, (D i).hi = hi) :
    (∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.IsImplementable D) ↔
      c ≤ Fintype.card ι * lo ∨ Fintype.card ι * hi ≤ c := by
  rw [proposition_3_7]
  simp only [hlo, hhi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Problem (b): two of the three properties -/

/-- **Problem (b), public good** (Börgers, p. 75), incentive compatibility and individual
rationality: the pivot mechanism, whatever the cost is. -/
theorem problem_3_b_public_IC_IR (D : ι → TypeDensity) (c : ℝ) :
    ∃ M : PublicMechanism ι, M.q = firstBestRule c ∧ M.IsImplementable D :=
  ⟨pivotMechanism D c, rfl, (lemma_3_6 D c).1⟩

/-- **Problem (b), public good** (Börgers, p. 75), incentive compatibility and ex post budget
balance: the payments of a VCG mechanism are shifted by constants until it has no expected deficit,
and then Proposition 3.6 is applied. (That this is possible without individual rationality is a
result of d'Aspremont and Gérard-Varet, 1979, mentioned on p. 73.) -/
theorem problem_3_b_public_IC_BB [Nontrivial ι] (D : ι → TypeDensity) (c : ℝ) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.q = firstBestRule c ∧
      M.toDirect.IsAdmissible D ∧ M.toDirect.IsIC D := by
  obtain ⟨h1, -⟩ := lemma_3_6 D c
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set I := ∫ θ, firstBestRule c θ * virtualSurplus D c θ ∂prior D
  obtain ⟨M, h2, h3, h4, -, -, h5⟩ := exists_balanced_mechanism (c := c) h1.rule
    (fun i => DirectMechanism.lemma_3_1 h1.isIC i) (u := fun _ => I / Fintype.card ι) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']; rfl)
  exact ⟨M, fun θ _ => ⟨by rw [h2]; rfl, h5 θ⟩, h2, h3, h4⟩

/-- **Problem (b), public good** (Börgers, p. 75), individual rationality and ex post budget
balance: when the good is produced everybody pays her valuation minus an equal share of the social
surplus. No type vector gives any agent a negative utility. -/
theorem problem_3_b_public_IR_BB [Nonempty ι] (D : ι → TypeDensity) (c : ℝ) :
    ∃ M : PublicMechanism ι, IsFirstBest D c M ∧ M.q = firstBestRule c ∧
      M.toDirect.IsAdmissible D ∧ M.toDirect.IsIR D ∧
      ∀ θ i, 0 ≤ θ i * M.q θ - M.t θ i := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr := (firstBestRule_isDecisionRule D c).1
  set M : PublicMechanism ι := ⟨firstBestRule c,
    fun θ i => firstBestRule c θ * (θ i - socialSurplus c θ / Fintype.card ι)⟩ with hMdef
  have hA : M.toDirect.IsAdmissible D := by
    refine admissible_of_bounded hr.isAdmissibleRule (fun i => hr.measurable.mul
      ((measurable_pi_apply i).sub ((measurable_socialSurplus c).div_const _))) fun i => ?_
    refine ⟨1 * (|(D i).lo| + |(D i).hi| +
      ((∑ j, (|(D j).lo| + |(D j).hi|)) + |c|) / Fintype.card ι), fun θ hθ => ?_⟩
    change |firstBestRule c θ * (θ i - socialSurplus c θ / Fintype.card ι)| ≤ _
    rw [abs_mul]
    have h01 := hr.mem_Icc θ hθ
    refine mul_le_mul (by rw [abs_of_nonneg h01.1]; exact h01.2) ?_ (abs_nonneg _) zero_le_one
    refine (abs_sub _ _).trans
      (add_le_add (MWG.MechanismDesign.re_abs_le_of_mem (hθ i)) ?_)
    rw [abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) hN.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => MWG.MechanismDesign.re_abs_le_of_mem (hθ j))
  have h0 : ∀ θ i, 0 ≤ θ i * M.q θ - M.t θ i := fun θ i => by
    have e : θ i * M.q θ - M.t θ i =
        firstBestRule c θ * (socialSurplus c θ / Fintype.card ι) := by
      simp only [hMdef]; ring
    rw [e]
    rcases lt_or_ge (∑ i, θ i) c with h | h
    · rw [firstBestRule_of_lt h, zero_mul]
    · rw [firstBestRule_of_le h, one_mul]
      exact div_nonneg (sub_nonneg.2 h) hN.le
  refine ⟨M, fun θ _ => ⟨rfl, ?_⟩, rfl, hA, isIR_of_expost hA fun θ _ i => h0 θ i, h0⟩
  change ∑ i, firstBestRule c θ * (θ i - socialSurplus c θ / Fintype.card ι) = _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hN.ne', socialSurplus, sub_sub_cancel, mul_comm]

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second best rule for a public good and its multiplier

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.3.4 (pp. 54-56). Assumption
3.2 (regularity) is the hypothesis that every virtual valuation is strictly increasing.

* `secondBestRule D c l` (3.34), `profitRule D c` (p. 57), `equation_3_33`.
* `equation_3_35`: under Assumption 3.2 the weighted virtual valuations are strictly increasing, and
  therefore the rules satisfy the monotonicity constraint (3.27): `secondBestRule_monotone`,
  `profitRule_monotone`.
* `unanimityMechanism`: the good is produced iff every agent agrees to pay a fixed share. Its
  positive expected surplus gives Slater's condition (`slater_public`).
* `claim_3_3_kkt`: the Kuhn-Tucker conditions for the relaxed problem, corrected.
* `claim_3_3_multiplier`: if `∑ lo_i < c < ∑ hi_i`, there is `l > 0` for which (3.34) satisfies the
  budget constraint with equality.
* `isIC_and_lowest_zero_iff`: the payment formula (iii) of Proposition 3.8.

**Corrections.** The complementary slackness on p. 55 is printed the wrong way round
(`claim_3_3_kkt`; a counterexample is `claim_3_3_kkt_printed_false` in `PublicExample`). The set of
rules with values in `{0, 1}` is not convex (`claim_3_3_deterministic_not_convex`); random rules are
allowed here.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] {D : ι → TypeDensity} {c l : ℝ}

/-! ### The rules -/

/-- **(3.34)** (Börgers, p. 56), the second best rule for the multiplier `l`: produce iff
`∑ θ_i > c + ∑ (l / (1 + l)) (1 - F_i(θ_i)) / f_i(θ_i)`. -/
noncomputable def secondBestRule (D : ι → TypeDensity) (c l : ℝ) : (ι → ℝ) → ℝ :=
  {θ | c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i}.indicator 1

/-- The profit maximising rule (Börgers, p. 57): produce iff
`∑ θ_i > c + ∑ (1 - F_i(θ_i)) / f_i(θ_i)`. -/
noncomputable def profitRule (D : ι → TypeDensity) (c : ℝ) : (ι → ℝ) → ℝ :=
  {θ | c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i}.indicator 1

theorem virtualSurplus_eq (D : ι → TypeDensity) (c : ℝ) (θ : ι → ℝ) :
    virtualSurplus D c θ =
      ∑ i, θ i - ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) - c := by
  rw [← Finset.sum_sub_distrib]; rfl

/-- **(3.33)** (Börgers, p. 55): the integrand of the Lagrange function. -/
theorem equation_3_33 (D : ι → TypeDensity) (c : ℝ) (hl : 0 ≤ l) (θ : ι → ℝ) :
    socialSurplus c θ + l * virtualSurplus D c θ = (1 + l) *
      (∑ i, (θ i - l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i))) - c) := by
  have h : 1 + l ≠ 0 := by linarith
  rw [virtualSurplus_eq, socialSurplus, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- Rule (3.34) maximises the Lagrange function pointwise. -/
theorem secondBestRule_eq (D : ι → TypeDensity) (c : ℝ) (hl : 0 ≤ l) :
    secondBestRule D c l = lagrangeRule (socialSurplus c) (virtualSurplus D c) l := by
  have : {θ : ι → ℝ | c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) <
      ∑ i, θ i} = {θ | 0 < socialSurplus c θ + l * virtualSurplus D c θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    rw [equation_3_33 D c hl, mul_pos_iff_of_pos_left (by linarith), Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  rw [secondBestRule, lagrangeRule, this]

theorem profitRule_eq (D : ι → TypeDensity) (c : ℝ) :
    profitRule D c = lagrangeRule (virtualSurplus D c) (virtualSurplus D c) 0 := by
  have : {θ : ι → ℝ | c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i} =
      {θ | 0 < virtualSurplus D c θ + 0 * virtualSurplus D c θ} := by
    ext θ
    simp only [Set.mem_ofPred_eq, zero_mul, add_zero, virtualSurplus_eq]
    constructor <;> intro h <;> linarith
  rw [profitRule, lagrangeRule, this]

/-- `(1 - F(x)) / f(x)` is positive below the highest type and zero at the highest type. -/
theorem inverseHazard_nonneg (E : TypeDensity) {x : ℝ} (hx : x ∈ Set.Icc E.lo E.hi) :
    0 ≤ (1 - E.cdf x) / E.dens x ∧ (x < E.hi → 0 < (1 - E.cdf x) / E.dens x) ∧
      (1 - E.cdf E.hi) / E.dens E.hi = 0 := by
  refine ⟨div_nonneg (sub_nonneg.2 (MWG.MechanismDesign.mss_cdf_mem E x).2) (E.dens_nonneg x),
    fun h => div_pos (MWG.MechanismDesign.mss_one_sub_cdf_pos E h) (E.dens_pos x hx), ?_⟩
  rw [MWG.MechanismDesign.mss_cdf_hi, sub_self, zero_div]

/-- **(3.35)** (Börgers, p. 56): if `ψ_i` is strictly increasing, so is
`θ_i - (l / (1 + l)) (1 - F_i) / f_i` for every `l ≥ 0`. -/
theorem equation_3_35 {E : TypeDensity}
    (hE : StrictMonoOn E.virtualValue (Set.Icc E.lo E.hi)) (hl : 0 ≤ l) :
    StrictMonoOn (fun x => x - l / (1 + l) * ((1 - E.cdf x) / E.dens x))
      (Set.Icc E.lo E.hi) := by
  intro x hx y hy hxy
  have h1 := hE hx hy hxy
  simp only [TypeDensity.virtualValue] at h1
  have h2 : 0 ≤ l / (1 + l) := by positivity
  have h3 : l / (1 + l) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e : ∀ x, x - l / (1 + l) * ((1 - E.cdf x) / E.dens x) =
      (1 - l / (1 + l)) * x + l / (1 + l) * (x - (1 - E.cdf x) / E.dens x) := fun x => by ring
  simp only [e]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sub_pos.2 h3))
    (mul_le_mul_of_nonneg_left h1.le h2)

/-- Rules of the form "produce iff `∑ w_i(θ_i) > c`". -/
theorem sumRule_facts {w : ι → ℝ → ℝ} (hwm : ∀ i, Measurable (w i)) (D : ι → TypeDensity)
    (c : ℝ) : IsDecisionRule D ({θ | c < ∑ i, w i (θ i)}.indicator 1) ∧
      IsDeterministic D ({θ | c < ∑ i, w i (θ i)}.indicator 1) :=
  IsDecisionRule.indicator (measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => (hwm i).comp (measurable_pi_apply i)))

variable [DecidableEq ι]

theorem sumRule_monotone {w : ι → ℝ → ℝ} (hwm : ∀ i, Measurable (w i))
    (hw : ∀ i, MonotoneOn (w i) (Set.Icc (D i).lo (D i).hi)) (c : ℝ) (i : ι) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => {θ | c < ∑ i, w i (θ i)}.indicator 1 θ) i)
      (Set.Icc (D i).lo (D i).hi) := by
  refine monotoneOn_interimAlloc_public (sumRule_facts hwm D c).1 fun y _ a ha b hb hab => ?_
  have h1 : ∑ j, w j (Function.update y i a j) ≤ ∑ j, w j (Function.update y i b j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simpa using hw j ha hb hab
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  by_cases h2 : c < ∑ j, w j (Function.update y i a j)
  · simp only [Set.indicator, Set.mem_ofPred_eq, h2, h2.trans_le h1, ↓reduceIte, Pi.one_apply,
      le_refl]
  · simp only [Set.indicator, Set.mem_ofPred_eq, h2, ↓reduceIte]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

omit [DecidableEq ι] in
/-- A sum of strictly increasing functions of the types is equal to a given number with probability
zero. -/
theorem sum_strictMono_ne [Nonempty ι] {w : ι → ℝ → ℝ} (hwm : ∀ i, Measurable (w i))
    (hw : ∀ i, StrictMonoOn (w i) (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∀ᵐ θ ∂prior D, ∑ i, w i (θ i) ≠ c := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ae_notMem_of_sections D i (S := {θ | ∑ i, w i (θ i) = c}) (measurableSet_eq_fun
    (Finset.measurable_fun_sum _ fun i _ => (hwm i).comp (measurable_pi_apply i))
    measurable_const) (Eventually.of_forall fun y => ?_)
  set S := {z | Function.update y i z ∈ {θ : ι → ℝ | ∑ i, w i (θ i) = c}}
  have e : ∀ z, ∑ j, w j (Function.update y i z j) =
      w i z + ∑ j ∈ Finset.univ.erase i, w j (y j) := fun z => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 : (S ∩ Set.Icc (D i).lo (D i).hi).Subsingleton := by
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    have ha : ∑ j, w j (Function.update y i a j) = c := ha
    have hb : ∑ j, w j (Function.update y i b j) = c := hb
    rw [e] at ha hb
    exact (hw i).injOn ha' hb' (by linarith)
  have h2 : (D i).measure (S ∩ Set.Icc (D i).lo (D i).hi) = 0 := by
    rcases h1.eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h, measure_empty]
    · rw [h, (D i).measure_singleton]
  refine measure_mono_null (t := (S ∩ Set.Icc (D i).lo (D i).hi) ∪
    (Set.Icc (D i).lo (D i).hi)ᶜ) (fun z hz => ?_)
    (measure_union_null h2 (D i).measure_compl_Icc)
  by_cases h : z ∈ Set.Icc (D i).lo (D i).hi
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr h

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_weighted (D : ι → TypeDensity) (l : ℝ) (i : ι) :
    Measurable fun x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x) :=
  measurable_id.sub ((((D i).continuous_cdf.measurable.const_sub 1).div
    (D i).measurable_dens).const_mul _)

omit [DecidableEq ι] in
theorem secondBestRule_eq_sumRule (D : ι → TypeDensity) (c l : ℝ) :
    secondBestRule D c l = {θ | c < ∑ i, (fun i x =>
      x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) i (θ i)}.indicator 1 := by
  have : {θ : ι → ℝ | c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) <
      ∑ i, θ i} = {θ | c < ∑ i, (fun i x =>
        x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) i (θ i)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]
    exact lt_sub_iff_add_lt.symm
  rw [secondBestRule, this]

omit [DecidableEq ι] in
theorem profitRule_eq_sumRule (D : ι → TypeDensity) (c : ℝ) :
    profitRule D c = {θ | c < ∑ i, (D i).virtualValue (θ i)}.indicator 1 := by
  have : {θ : ι → ℝ | c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i} =
      {θ | c < ∑ i, (D i).virtualValue (θ i)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, TypeDensity.virtualValue, Finset.sum_sub_distrib]
    exact lt_sub_iff_add_lt.symm
  rw [profitRule, this]

omit [DecidableEq ι] in
theorem secondBestRule_isDecisionRule (D : ι → TypeDensity) (c l : ℝ) :
    IsDecisionRule D (secondBestRule D c l) ∧ IsDeterministic D (secondBestRule D c l) := by
  rw [secondBestRule_eq_sumRule]
  exact sumRule_facts (measurable_weighted D l) D c

omit [DecidableEq ι] in
theorem profitRule_isDecisionRule (D : ι → TypeDensity) (c : ℝ) :
    IsDecisionRule D (profitRule D c) ∧ IsDeterministic D (profitRule D c) := by
  rw [profitRule_eq_sumRule]
  exact sumRule_facts (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)) D c

/-- Under Assumption 3.2 the rule (3.34) satisfies the monotonicity constraint (3.27) (Börgers,
p. 56). -/
theorem secondBestRule_monotone
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ)
    (hl : 0 ≤ l) (i : ι) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => secondBestRule D c l θ) i)
      (Set.Icc (D i).lo (D i).hi) := by
  rw [secondBestRule_eq_sumRule]
  exact sumRule_monotone (measurable_weighted D l) (fun i => (equation_3_35 (hreg i) hl).monotoneOn)
    c i

theorem profitRule_monotone
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) (i : ι) :
    MonotoneOn (interimAlloc D (fun θ (_ : ι) => profitRule D c θ) i)
      (Set.Icc (D i).lo (D i).hi) := by
  rw [profitRule_eq_sumRule]
  exact sumRule_monotone (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    (fun i => (hreg i).monotoneOn) c i

omit [DecidableEq ι] in
theorem IsDecisionRule.isUnitRule {g : (ι → ℝ) → ℝ} (hg : IsDecisionRule D g) :
    IsUnitRule (prior D) g :=
  ⟨hg.measurable, (ae_isProfile D).mono fun θ hθ => hg.mem_Icc θ hθ⟩

/-! ### A mechanism with a positive expected surplus -/

/-- The unanimity mechanism: agent `i` is asked whether she is willing to pay `r i`, and the good is
produced, and paid for, iff everybody agrees. -/
noncomputable def unanimityMechanism (r : ι → ℝ) : PublicMechanism ι where
  q := {θ | ∀ i, r i ≤ θ i}.indicator 1
  t θ i := r i * {θ | ∀ i, r i ≤ θ i}.indicator 1 θ

omit [Fintype ι] [DecidableEq ι] in
theorem unanimity_q_apply (r θ : ι → ℝ) [Decidable (∀ i, r i ≤ θ i)] :
    (unanimityMechanism r).q θ = if ∀ i, r i ≤ θ i then 1 else 0 := by
  simp only [unanimityMechanism, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem unanimity_isDecisionRule [Finite ι] (D : ι → TypeDensity) (r : ι → ℝ) :
    IsDecisionRule D (unanimityMechanism r).q := by
  refine (IsDecisionRule.indicator (S := {θ : ι → ℝ | ∀ i, r i ≤ θ i}) ?_).1
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

/-- The unanimity mechanism is incentive compatible and individually rational, and its expected
surplus is `(∑ r_i - c)` times the probability of production. -/
theorem unanimity_implementable (D : ι → TypeDensity) (r : ι → ℝ) (c : ℝ) :
    (unanimityMechanism r).IsImplementable D ∧ (unanimityMechanism r).profit D c =
      (∑ i, r i - c) * ∫ θ, (unanimityMechanism r).q θ ∂prior D := by
  classical
  have hr := unanimity_isDecisionRule D r
  have hA : (unanimityMechanism r).toDirect.IsAdmissible D := by
    refine admissible_of_bounded hr.isAdmissibleRule (fun i => hr.measurable.const_mul (r i))
      fun i => ⟨|r i| * 1, fun θ hθ => ?_⟩
    change |r i * (unanimityMechanism r).q θ| ≤ _
    have := hr.mem_Icc θ hθ
    rw [abs_mul, abs_of_nonneg this.1]
    exact mul_le_mul_of_nonneg_left this.2 (abs_nonneg _)
  refine ⟨⟨hr, hA, isIC_of_expost hA fun i y _ x _ z _ => ?_,
    isIR_of_expost hA fun θ _ i => ?_⟩, ?_⟩
  · change x * (unanimityMechanism r).q _ - r i * (unanimityMechanism r).q _ ≤
      x * (unanimityMechanism r).q _ - r i * (unanimityMechanism r).q _
    have hup : ∀ z, (∀ j, r j ≤ Function.update y i z j) ↔
        r i ≤ z ∧ ∀ j, j ≠ i → r j ≤ y j := fun z => by
      constructor
      · intro h
        exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h1
        · simpa [hj] using h2 j hj
    rw [unanimity_q_apply, unanimity_q_apply]
    simp only [hup]
    by_cases h2 : ∀ j, j ≠ i → r j ≤ y j
    · simp only [eq_true h2, and_true]
      split_ifs <;> linarith
    · simp [h2]
  · change 0 ≤ θ i * (unanimityMechanism r).q θ - r i * (unanimityMechanism r).q θ
    rw [unanimity_q_apply]
    split_ifs with h
    · linarith [h i]
    · simp
  · have h1 : (unanimityMechanism r).toDirect.revenue D =
        ∫ θ, ∑ i, r i * (unanimityMechanism r).q θ ∂prior D := (integral_sum_payments hA).symm
    rw [PublicMechanism.profit, h1]
    simp only [← Finset.sum_mul, integral_const_mul]
    ring

omit [DecidableEq ι] in
/-- Slater's condition for the relaxed problem: if `c < ∑ hi_i`, some decision rule has a positive
expected virtual surplus. -/
theorem slater_public [Nonempty ι] (h : c < ∑ i, (D i).hi) : ∃ g, IsUnitRule (prior D) g ∧
    0 < ∫ θ, g θ * virtualSurplus D c θ ∂prior D := by
  classical
  have := isProbabilityMeasure_prior D
  have hlt : ∑ i, (D i).lo < ∑ i, (D i).hi :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (D i).lo_lt_hi
  obtain ⟨r, hr, hrs⟩ := exists_types_with_sum D
    (v := max (∑ i, (D i).lo) ((c + ∑ i, (D i).hi) / 2)) (le_max_left _ _)
    (max_lt hlt (by linarith))
  have hv : c < ∑ i, r i := by
    rw [hrs]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨h1, h2⟩ := unanimity_implementable D r c
  have hq := h1.rule
  have h3 : 0 < ∫ θ, (unanimityMechanism r).q θ ∂prior D := by
    have h0 : 0 ≤ᵐ[prior D] (unanimityMechanism r).q :=
      (ae_isProfile D).mono fun θ hθ => (hq.mem_Icc θ hθ).1
    refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun h4 => ?_
    have h5 := (integral_eq_zero_iff_of_nonneg_ae h0 hq.integrable).1 h4.symm
    refine (prior_above_pos D hr).ne' (measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h5))
    have h6 : ∀ i, r i ≤ θ i := fun i => (hθ i (Set.mem_univ i)).1.le
    simp [unanimity_q_apply, h6]
  refine ⟨_, hq.isUnitRule, ?_⟩
  refine lt_of_lt_of_le ?_ (PublicMechanism.profit_le (c := c) h1)
  rw [h2]
  exact mul_pos (by linarith) h3

omit [DecidableEq ι] in
/-- **The Kuhn-Tucker conditions of p. 55, corrected.** If `c < ∑ hi_i`, a decision rule `g`
maximises (3.26) subject to (3.30) iff it satisfies (3.30) and for some `l ≥ 0` it maximises the
Lagrange function (3.31), where `l > 0` only if (3.30) holds with equality. The book prints "`l = 0`
only if (3.30) is strict" and does not mention (3.30) itself. -/
theorem claim_3_3_kkt [Nonempty ι] (h : c < ∑ i, (D i).hi) {g : (ι → ℝ) → ℝ}
    (hg : IsDecisionRule D g) :
    IsConstrainedMax (prior D) (socialSurplus c) (virtualSurplus D c) g ↔
      0 ≤ ∫ θ, g θ * virtualSurplus D c θ ∂prior D ∧ ∃ l : ℝ, 0 ≤ l ∧
        (∀ g', IsUnitRule (prior D) g' →
          ∫ θ, g' θ * socialSurplus c θ ∂prior D + l * ∫ θ, g' θ * virtualSurplus D c θ ∂prior D ≤
          ∫ θ, g θ * socialSurplus c θ ∂prior D + l * ∫ θ, g θ * virtualSurplus D c θ ∂prior D) ∧
        (0 < l → ∫ θ, g θ * virtualSurplus D c θ ∂prior D = 0) :=
  kkt_iff (integrable_socialSurplus D c) (integrable_virtualSurplus D c) (slater_public h)
    hg.isUnitRule

omit [Fintype ι] [DecidableEq ι] in
/-- The set of the rules with values in `{0, 1}` is not convex, contrary to p. 55 with Definition
3.4: never and always producing are such rules, but their average is not. The set of random rules is
convex (`IsUnitRule.mix`). -/
theorem claim_3_3_deterministic_not_convex (D : ι → TypeDensity) :
    ¬Convex ℝ {g : (ι → ℝ) → ℝ | IsDecisionRule D g ∧ IsDeterministic D g} := fun h => by
  have h0 : (fun _ => 0 : (ι → ℝ) → ℝ) ∈ {g | IsDecisionRule D g ∧ IsDeterministic D g} :=
    ⟨⟨measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, fun _ _ => Or.inl rfl⟩
  have h1 : (fun _ => 1 : (ι → ℝ) → ℝ) ∈ {g | IsDecisionRule D g ∧ IsDeterministic D g} :=
    ⟨⟨measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩, fun _ _ => Or.inr rfl⟩
  have h2 := h h0 h1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.2 (fun i => (D i).lo) fun i => lo_mem (D i)
  norm_num at h3

/-! ### Payments that give the lowest types utility zero -/

/-- Condition (iii) of Proposition 3.8, together with increasing `Q_i`, says that the mechanism is
incentive compatible and that the lowest types have utility zero. -/
theorem isIC_and_lowest_zero_iff {K : DirectMechanism ι} :
    (K.IsIC D ∧ ∀ i, K.U D i (D i).lo = 0) ↔
      (∀ i, MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
        ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
          K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  rw [DirectMechanism.isIC_iff_utility]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (h1 i).1, fun i x hx => ?_⟩
    have h3 := (h1 i).2 x hx
    rw [h2 i, zero_add, DirectMechanism.U] at h3
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, K.U D i x = ∫ s in (D i).lo..x, K.Q D i s :=
      fun i x hx => by rw [DirectMechanism.U, h2 i x hx]; ring
    have h4 : ∀ i, K.U D i (D i).lo = 0 := fun i => by rw [h3 i _ (lo_mem _)]; simp
    exact ⟨fun i => ⟨h1 i, fun x hx => by rw [h4 i, zero_add, h3 i x hx]⟩, h4⟩

theorem isIR_of_lowest_nonneg {M : PublicMechanism ι} (hg : IsDecisionRule D M.q)
    (h : M.toDirect.IsIC D) (h0 : ∀ i, 0 ≤ M.toDirect.U D i (D i).lo) : M.toDirect.IsIR D :=
  fun i _ hx => (h0 i).trans
    (DirectMechanism.U_lowest_le h (interimAlloc_public_nonneg hg i) hx)

/-! ### Welfare maximisation: Proposition 3.8 -/

/-- A second best mechanism (Börgers, p. 54): it maximises expected welfare among all incentive
compatible, individually rational and ex ante budget balanced mechanisms. -/
def IsSecondBest (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  M.IsFeasible D c ∧ ∀ M' : PublicMechanism ι, M'.IsFeasible D c → M'.welfare D ≤ M.welfare D

omit [DecidableEq ι] in
/-- Under Assumption 3.2 ties have probability zero, for every weight of the virtual valuations. -/
theorem weighted_ne [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂prior D, (1 - m) * socialSurplus c θ + m * virtualSurplus D c θ ≠ 0 := by
  have h1 := sum_strictMono_ne (D := D) (w := fun i x => (1 - m) * x + m * (D i).virtualValue x)
    (fun i => (measurable_id.const_mul _).add
      ((MWG.MechanismDesign.mss_measurable_virtualValue (D i)).const_mul m))
    (fun i x hx y hy hxy => by
      have h2 := hreg i hx hy hxy
      rcases hm.2.eq_or_lt with h | h
      · subst h; simpa using h2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sub_pos.2 h))
          (mul_le_mul_of_nonneg_left h2.le hm.1)) c
  filter_upwards [h1] with θ hθ h0
  refine hθ ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [socialSurplus, virtualSurplus] at h0
  linarith

omit [DecidableEq ι] in
theorem lagrange_ne [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ)
    (hl : 0 ≤ l) : ∀ᵐ θ ∂prior D, socialSurplus c θ + l * virtualSurplus D c θ ≠ 0 := by
  have hp : 0 < 1 + l := by linarith
  filter_upwards [weighted_ne hreg c (m := l / (1 + l))
    ⟨div_nonneg hl hp.le, (div_le_one hp).2 (by linarith)⟩] with θ hθ h0
  refine hθ ?_
  have : (1 - l / (1 + l)) * socialSurplus c θ + l / (1 + l) * virtualSurplus D c θ =
      (socialSurplus c θ + l * virtualSurplus D c θ) / (1 + l) := by field_simp; ring
  rw [this, h0, zero_div]

omit [DecidableEq ι] in
/-- With `l = 0` rule (3.34) is the first best rule except for ties. -/
theorem lagrangeRule_zero_ae [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∀ᵐ θ ∂prior D, lagrangeRule (socialSurplus c) (virtualSurplus D c) 0 θ =
      firstBestRule c θ := by
  filter_upwards [lagrange_ne hreg c le_rfl] with θ hθ
  rw [zero_mul, add_zero] at hθ
  rcases lt_or_gt_of_ne hθ with h | h
  · rw [lagrangeRule_of_nonpos (by rw [zero_mul, add_zero]; exact h.le),
      firstBestRule_of_lt (sub_neg.1 h)]
  · rw [lagrangeRule_of_pos (by rwa [zero_mul, add_zero]), firstBestRule_of_le (sub_pos.1 h).le]

omit [DecidableEq ι] in
/-- **Existence of the multiplier** (Börgers, pp. 55-56). If `∑ lo_i < c < ∑ hi_i` and Assumption
3.2 holds, there is `l > 0` such that rule (3.34) satisfies the budget constraint (3.30) with
equality. -/
theorem claim_3_3_multiplier [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) :
    ∃ l : ℝ, 0 < l ∧ ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0 := by
  have h3 : ∫ θ, lagrangeRule (socialSurplus c) (virtualSurplus D c) 0 θ *
      virtualSurplus D c θ ∂prior D < 0 := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) (firstBest_virtual_neg h1 h2)
    filter_upwards [lagrangeRule_zero_ae hreg c] with θ hθ
    rw [hθ]
  obtain ⟨l, hl, h4⟩ := exists_multiplier (measurable_socialSurplus c)
    (measurable_virtualSurplus D c) (integrable_virtualSurplus D c) h3 (slater_public h2)
    fun m hm => weighted_ne hreg c hm
  exact ⟨l, hl, by rw [secondBestRule_eq D c hl.le]; exact h4⟩

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Second best and profit maximising mechanisms for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.3.4-3.3.5 (pp. 54-58).

* `proposition_3_8`: a mechanism maximises expected welfare among all incentive compatible,
  individually rational, ex ante budget balanced mechanisms (random decisions included) iff every
  `Q_i` is increasing and for some `l > 0` (i) the decision rule is (3.34) with probability one,
  (ii) the budget is balanced, (iii) the interim payments are those of the book.
* `proposition_3_8_if`: the "if" part as printed, with (i) at every type vector.
* `proposition_3_8_exists`: a solution exists, with a deterministic rule and exact ex post budget
  balance. `proposition_3_8_unique`: two solutions have the same rule with probability one and the
  same interim payments with probability one.
* `proposition_3_9`, `proposition_3_9_if`, `proposition_3_9_exists`: the same for expected profit,
  without a condition on the cost.
* `claim_3_3_undersupply`, `claim_3_3_profit_undersupply`: the profit maximiser produces less often
  than the second best mechanism, which produces less often than the first best.

**Correction.** The printed "only if (i) for all `θ`" is false in every environment: the decision
can be changed at the vector of the highest types without any effect on interim expectations
(`proposition_3_8_printed_false`, `proposition_3_9_printed_false`).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity} {c l : ℝ}

/-- For a mechanism with increasing `Q_i` and the payments (iii), the expected budget surplus is
the left-hand side of (3.30), and the mechanism is incentive compatible and individually
rational. -/
theorem implementable_of_payments {M : PublicMechanism ι} (hg : IsDecisionRule D M.q)
    (hA : M.toDirect.IsAdmissible D)
    (hmono : ∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi))
    (hT : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
      x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s) (c : ℝ) :
    M.IsImplementable D ∧
      M.profit D c = ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D := by
  obtain ⟨h1, h2⟩ := isIC_and_lowest_zero_iff.2 ⟨hmono, hT⟩
  refine ⟨⟨hg, hA, h1, isIR_of_lowest_nonneg hg h1 fun i => (h2 i).ge⟩, ?_⟩
  rw [PublicMechanism.equation_3_20 hg hA h1]
  simp only [h2, Finset.sum_const_zero, sub_zero]

/-- If the surplus of an implementable mechanism is all of `E[q (∑ ψ_i - c)]`, its payments are
those of (iii). -/
theorem payments_of_profit {M : PublicMechanism ι} (hM : M.IsImplementable D)
    (h : M.profit D c = ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D) :
    (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  rw [PublicMechanism.equation_3_20 hM.rule hM.admissible hM.isIC] at h
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ M.toDirect.U D i (D i).lo := fun i _ =>
    hM.isIR i _ (lo_mem (D i))
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith)
  exact isIC_and_lowest_zero_iff.1 ⟨hM.isIC, fun i => h2 i (Finset.mem_univ i)⟩

/-! ### Proposition 3.8 -/

/-- The bound in the proof of Proposition 3.8: if the budget constraint binds at rule (3.34), no
feasible mechanism has a higher welfare than the social surplus of this rule, and equality requires
this rule (with probability one) and exact budget balance. -/
theorem welfare_le_secondBest [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (hl : 0 < l)
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0)
    {M : PublicMechanism ι} (hM : M.IsFeasible D c) :
    M.welfare D ≤ ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D ∧
      (M.welfare D = ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D →
        M.q =ᵐ[prior D] secondBestRule D c l ∧ M.profit D c = 0) := by
  obtain ⟨h1, h2⟩ := PublicMechanism.welfare_le hM
  have h3 := (PublicMechanism.isExAnteBalanced_iff_profit hM.implementable.admissible).1
    hM.balanced
  have h4 := h3.trans (PublicMechanism.profit_le hM.implementable)
  rw [secondBestRule_eq D c hl.le] at hbind ⊢
  obtain ⟨h5, h6⟩ := lagrangeRule_optimal (measurable_socialSurplus c)
    (measurable_virtualSurplus D c) (integrable_socialSurplus D c)
    (integrable_virtualSurplus D c) hl hbind hM.implementable.rule.isUnitRule h4
  refine ⟨h1.trans h5, fun h => ⟨?_, h2.1 (le_antisymm h1 (h5.trans_eq h.symm))⟩⟩
  filter_upwards [h6 (le_antisymm h5 (h.symm.trans_le h1)), lagrange_ne hreg c hl.le]
    with θ h7 h8 using h7 h8

/-- **Existence of the second best mechanism.** If the budget constraint binds at rule (3.34),
there is a second best mechanism with this deterministic rule whose payments are equal to the cost
at every type vector. -/
theorem secondBest_attained [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (hl : 0 < l)
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0) :
    ∃ M : PublicMechanism ι, M.q = secondBestRule D c l ∧ IsSecondBest D c M ∧
      (∀ θ, ∑ i, M.t θ i = c * M.q θ) ∧
      M.welfare D = ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D := by
  have hr := (secondBestRule_isDecisionRule D c l).1
  obtain ⟨M, h1, h2, h3, h4, h5, h6⟩ := exists_balanced_mechanism (c := c) hr
    (secondBestRule_monotone hreg c hl.le) (u := fun _ => 0) (by simp [hbind])
  have hg : IsDecisionRule D M.q := h1 ▸ hr
  have h7 : M.profit D c = 0 := by
    rw [PublicMechanism.equation_3_20 hg h2 h3, h1, hbind]
    simp [h5]
  have hF : M.IsFeasible D c := ⟨⟨hg, h2, h3, h4 fun _ => le_rfl⟩,
    (PublicMechanism.isExAnteBalanced_iff_profit h2).2 h7.ge⟩
  have h8 : M.welfare D = ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D := by
    rw [(PublicMechanism.welfare_le hF).2.2 h7, h1]
  refine ⟨M, h1, ⟨hF, fun M' hM' => ?_⟩, fun θ => by rw [h6, h1], h8⟩
  rw [h8]
  exact (welfare_le_secondBest hreg hl hbind hM').1

/-- Proposition 3.8 for a given multiplier at which the budget constraint binds. -/
theorem isSecondBest_iff [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (hl : 0 < l)
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0)
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D) :
    IsSecondBest D c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      M.q =ᵐ[prior D] secondBestRule D c l ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨M₀, -, h3, -, h4⟩ := secondBest_attained hreg hl hbind
    obtain ⟨h5, h6⟩ := welfare_le_secondBest hreg hl hbind h1
    obtain ⟨h7, h8⟩ := h6 (le_antisymm h5 (h4 ▸ h2 M₀ h3.1))
    have h9 : ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D = 0 := by
      rw [← hbind]
      refine integral_congr_ae ?_
      filter_upwards [h7] with θ hθ
      rw [hθ]
    obtain ⟨h10, h11⟩ := payments_of_profit h1.implementable (h8.trans h9.symm)
    exact ⟨h10, h7, h11⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := implementable_of_payments hg hA h1 h3 c
    have h6 : M.profit D c = 0 := by
      rw [h5, ← hbind]
      refine integral_congr_ae ?_
      filter_upwards [h2] with θ hθ
      rw [hθ]
    have hF : M.IsFeasible D c :=
      ⟨h4, (PublicMechanism.isExAnteBalanced_iff_profit hA).2 h6.ge⟩
    refine ⟨hF, fun M' hM' => ((welfare_le_secondBest hreg hl hbind hM').1).trans_eq ?_⟩
    rw [(PublicMechanism.welfare_le hF).2.2 h6]
    refine integral_congr_ae ?_
    filter_upwards [h2] with θ hθ
    rw [hθ]

/-- **Proposition 3.8** (Börgers, pp. 56-57), corrected. Suppose `∑ lo_i < c < ∑ hi_i` and that
Assumption 3.2 holds. A direct mechanism is incentive compatible, individually rational and ex ante
budget balanced, and maximises expected welfare among all such mechanisms, iff every `Q_i` is
increasing and for some `l > 0`
(i) with probability one the good is produced iff
`∑ θ_i > c + ∑ (l / (1 + l)) (1 - F_i(θ_i)) / f_i(θ_i)`,
(ii) `E[q (∑ (θ_i - (1 - F_i) / f_i) - c)] = 0`, and
(iii) `T_i(θ_i) = θ_i Q_i(θ_i) - ∫_{lo_i}^{θ_i} Q_i(x) dx` for all `i` and `θ_i`.
The competing mechanisms may use random decisions. -/
theorem proposition_3_8 [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D) :
    IsSecondBest D c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      (∃ l : ℝ, 0 < l ∧ ∀ᵐ θ ∂prior D, M.q θ = secondBestRule D c l θ) ∧
      ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D = 0 ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  have key : ∀ {l : ℝ}, (∀ᵐ θ ∂prior D, M.q θ = secondBestRule D c l θ) →
      ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D =
        ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D := fun {l} h => by
    refine integral_congr_ae ?_
    filter_upwards [h] with θ hθ
    rw [hθ]
  constructor
  · intro h
    obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
    obtain ⟨h3, h4, h5⟩ := (isSecondBest_iff hreg hl hbind hg hA).1 h
    exact ⟨h3, ⟨l, hl, h4⟩, (key h4).trans hbind, h5⟩
  · rintro ⟨h3, ⟨l, hl, h4⟩, h5, h6⟩
    exact (isSecondBest_iff hreg hl ((key h4).symm.trans h5) hg hA).2 ⟨h3, h4, h6⟩

/-- **Proposition 3.8, "if"** (Börgers, pp. 56-57), as printed: a mechanism that satisfies (i) at
every possible type vector, (ii) and (iii) is second best. -/
theorem proposition_3_8_if [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D)
    (hl : 0 < l) (hi : ∀ θ, IsProfile D θ → M.q θ = secondBestRule D c l θ)
    (hii : ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D = 0)
    (hiii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
      x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s) :
    IsSecondBest D c M := by
  have h1 : M.q =ᵐ[prior D] secondBestRule D c l :=
    (ae_isProfile D).mono fun θ hθ => hi θ hθ
  have hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0 := by
    rw [← hii]
    refine integral_congr_ae ?_
    filter_upwards [h1] with θ hθ
    rw [hθ]
  refine (isSecondBest_iff hreg hl hbind hg hA).2 ⟨fun i => ?_, h1, hiii⟩
  refine (secondBestRule_monotone hreg c hl.le i).congr fun x hx => ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_isProfile_update D hx] with y hy using (hi _ hy).symm

/-- A second best mechanism exists in the nontrivial case. Its rule is deterministic and equal to
(3.34) at every type vector, and its payments are equal to the cost at every type vector; it is
therefore second best also among the ex post budget balanced mechanisms with values in `{0, 1}`. -/
theorem proposition_3_8_exists [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) :
    ∃ l : ℝ, 0 < l ∧ ∃ M : PublicMechanism ι, M.q = secondBestRule D c l ∧
      IsDeterministic D M.q ∧ IsSecondBest D c M ∧ ∀ θ, ∑ i, M.t θ i = c * M.q θ := by
  obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
  obtain ⟨M, h3, h4, h5, -⟩ := secondBest_attained hreg hl hbind
  exact ⟨l, hl, M, h3, h3 ▸ (secondBestRule_isDecisionRule D c l).2, h4, h5⟩

/-- Uniqueness: two second best mechanisms have the same decision rule outside a set of probability
zero, and each agent's interim payments agree at almost every type. -/
theorem proposition_3_8_unique [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M M' : PublicMechanism ι} (hM : IsSecondBest D c M) (hM' : IsSecondBest D c M') :
    M.q =ᵐ[prior D] M'.q ∧
      ∀ i, ∀ᵐ x ∂(D i).measure, M.toDirect.T D i x = M'.toDirect.T D i x := by
  obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
  obtain ⟨-, h3, h4⟩ := (isSecondBest_iff hreg hl hbind hM.1.implementable.rule
    hM.1.implementable.admissible).1 hM
  obtain ⟨-, h5, h6⟩ := (isSecondBest_iff hreg hl hbind hM'.1.implementable.rule
    hM'.1.implementable.admissible).1 hM'
  have h7 : M.q =ᵐ[prior D] M'.q := h3.trans h5.symm
  refine ⟨h7, fun i => ?_⟩
  have h8 : ∀ᵐ z ∂(D i).measure, M.toDirect.Q D i z = M'.toDirect.Q D i z :=
    interimAlloc_ae_eq hM.1.implementable.rule.measurable hM'.1.implementable.rule.measurable h7
  have h9 : ∀ᵐ z ∂volume, z ∈ Set.Icc (D i).lo (D i).hi →
      M.toDirect.Q D i z = M'.toDirect.Q D i z := by
    rw [TypeDensity.measure,
      ae_withDensity_iff (D i).measurable_dens.real_toNNReal.coe_nnreal_ennreal] at h8
    filter_upwards [h8] with z hz hz'
    refine hz ?_
    simpa using (D i).dens_pos z hz'
  filter_upwards [h8, ae_type_mem (D i)] with x hx hx'
  rw [h4 i x hx', h6 i x hx', hx]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h9] with z hz hz'
  rw [Set.uIoc_of_le hx'.1] at hz'
  exact hz ⟨hz'.1.le, hz'.2.trans hx'.2⟩

/-! ### Changing the decision at one type vector -/

/-- With at least two agents, changing a rule at a single vector `p` changes no interim
probability. -/
theorem interimAlloc_change_at [Nontrivial ι] (p : ι → ℝ) {g g' : (ι → ℝ) → ℝ}
    (h : ∀ θ, θ ≠ p → g' θ = g θ) (i : ι) (z : ℝ) :
    interimAlloc D (fun θ (_ : ι) => g' θ) i z = interimAlloc D (fun θ (_ : ι) => g θ) i z := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine integral_congr_ae ?_
  filter_upwards [ae_type_ne D j (g := fun _ => p j) measurable_const fun _ _ => rfl] with y hy
  refine h _ fun h1 => hy ?_
  rw [← h1, Function.update_of_ne hj]

omit [DecidableEq ι] in
theorem ae_ne_point [Nonempty ι] (D : ι → TypeDensity) (p : ι → ℝ) : ∀ᵐ θ ∂prior D, θ ≠ p := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  filter_upwards [ae_type_ne D j (g := fun _ => p j) measurable_const fun _ _ => rfl] with y hy h
  exact hy (congrFun h j)

/-- The mechanism with the decision `v` at the type vector `p`. -/
noncomputable def changeAt (M : PublicMechanism ι) (p : ι → ℝ) (v : ℝ) : PublicMechanism ι :=
  ⟨Function.update M.q p v, M.t⟩

theorem changeAt_facts [Nontrivial ι] {M : PublicMechanism ι} (hg : IsDecisionRule D M.q)
    (hA : M.toDirect.IsAdmissible D) (p : ι → ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IsDecisionRule D (changeAt M p v).q ∧ (changeAt M p v).toDirect.IsAdmissible D ∧
      (changeAt M p v).q =ᵐ[prior D] M.q ∧
      (∀ i, (changeAt M p v).toDirect.Q D i = M.toDirect.Q D i) ∧
      (∀ i, (changeAt M p v).toDirect.T D i = M.toDirect.T D i) ∧ (changeAt M p v).q p = v := by
  have h0 : ∀ θ, θ ≠ p → (changeAt M p v).q θ = M.q θ := fun θ hθ => Function.update_of_ne hθ _ _
  have hp : (changeAt M p v).q p = v := Function.update_self _ _ _
  have hg' : IsDecisionRule D (changeAt M p v).q := by
    refine ⟨?_, fun θ hθ => ?_⟩
    · have e : (changeAt M p v).q = ({p} : Set (ι → ℝ)).piecewise (fun _ => v) M.q := by
        funext θ
        by_cases h : θ = p
        · subst h; rw [hp]; simp
        · rw [h0 θ h, Set.piecewise_eq_of_notMem _ _ _ (by simpa using h)]
      rw [e]
      exact Measurable.piecewise (measurableSet_singleton p) measurable_const hg.measurable
    · by_cases h : θ = p
      · subst h; rw [hp]; exact hv
      · rw [h0 θ h]; exact hg.mem_Icc θ hθ
  exact ⟨hg', ⟨hg'.isAdmissibleRule, hA.measurable_t, hA.integrable_t, hA.interim_t⟩,
    (ae_ne_point D p).mono h0, fun i => funext fun z => interimAlloc_change_at p h0 i z,
    fun _ => rfl, hp⟩

/-- **Proposition 3.8 is false as printed** (Börgers, p. 56): in every environment that satisfies
its hypotheses there is a second best mechanism, with decisions in `{0, 1}`, for which no `l > 0`
satisfies (i) for all `θ ∈ Θ`. -/
theorem proposition_3_8_printed_false [Nontrivial ι] (h1 : ∑ i, (D i).lo < c)
    (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) :
    ∃ M : PublicMechanism ι, IsDeterministic D M.q ∧ IsSecondBest D c M ∧
      ¬∃ l : ℝ, 0 < l ∧ ∀ θ, IsProfile D θ → M.q θ = secondBestRule D c l θ := by
  obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
  obtain ⟨M, h3, h4, -, -⟩ := secondBest_attained hreg hl hbind
  set p : ι → ℝ := fun i => (D i).hi
  obtain ⟨h5, h6, h7⟩ := (isSecondBest_iff hreg hl hbind h4.1.implementable.rule
    h4.1.implementable.admissible).1 h4
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := changeAt_facts h4.1.implementable.rule
    h4.1.implementable.admissible p (v := 0) ⟨le_rfl, zero_le_one⟩
  refine ⟨changeAt M p 0, fun θ hθ => ?_, (isSecondBest_iff hreg hl hbind f1 f2).2
    ⟨fun i => by rw [f4]; exact h5 i, f3.trans h6, fun i => by rw [f4, f5]; exact h7 i⟩, ?_⟩
  · by_cases h : θ = p
    · subst h; exact Or.inl f6
    · have : (changeAt M p 0).q θ = M.q θ := Function.update_of_ne h _ _
      rw [this, h3]
      exact (secondBestRule_isDecisionRule D c l).2 θ hθ
  · rintro ⟨l', hl', h8⟩
    have h9 := h8 p fun i => hi_mem (D i)
    rw [f6] at h9
    have h10 : secondBestRule D c l' p = 1 := by
      refine Set.indicator_of_mem (s := {θ : ι → ℝ | c + ∑ i, l' / (1 + l') *
        ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i}) ?_ 1
      have h11 : ∀ i, (1 - (D i).cdf (p i)) / (D i).dens (p i) = 0 := fun i =>
        (inverseHazard_nonneg (D i) (hi_mem (D i))).2.2
      simpa [h11] using h2
    rw [h10] at h9
    exact zero_ne_one h9

omit [DecidableEq ι] in
/-- Börgers, p. 57: the second best mechanism undersupplies the public good. At every type vector
other than that of the highest types the good is produced only if the sum of the valuations exceeds
a bound that is larger than `c`; it is never produced when the first best rule does not produce; and
the probability of production is smaller than in the first best. -/
theorem claim_3_3_undersupply [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hl : 0 < l) (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0) :
    (∀ θ, IsProfile D θ → (∃ i, θ i ≠ (D i).hi) →
      c < c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i))) ∧
    (∀ θ, IsProfile D θ → secondBestRule D c l θ ≤ firstBestRule c θ) ∧
    ∫ θ, secondBestRule D c l θ ∂prior D < ∫ θ, firstBestRule c θ ∂prior D := by
  have hw : 0 < l / (1 + l) := by positivity
  have h3 : ∀ θ, IsProfile D θ →
      ∀ i, 0 ≤ l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) := fun θ hθ i =>
    mul_nonneg hw.le (inverseHazard_nonneg (D i) (hθ i)).1
  have hle : ∀ θ, IsProfile D θ → secondBestRule D c l θ ≤ firstBestRule c θ := fun θ hθ => by
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h3 θ hθ i
    by_cases h : c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i
    · rw [firstBestRule_of_le (by linarith)]
      exact ((secondBestRule_isDecisionRule D c l).1.mem_Icc θ hθ).2
    · have : secondBestRule D c l θ = 0 := Set.indicator_of_notMem h 1
      rw [this]
      exact ((firstBestRule_isDecisionRule D c).1.mem_Icc θ hθ).1
  refine ⟨fun θ hθ ⟨i, hi⟩ => ?_, hle, ?_⟩
  · refine lt_add_of_pos_right c (Finset.sum_pos' (fun j _ => h3 θ hθ j) ⟨i, Finset.mem_univ i, ?_⟩)
    exact mul_pos hw ((inverseHazard_nonneg (D i) (hθ i)).2.1 (lt_of_le_of_ne (hθ i).2 hi))
  · have hs := (secondBestRule_isDecisionRule D c l).1.integrable
    have hf := (firstBestRule_isDecisionRule D c).1.integrable
    have hae : ∀ᵐ θ ∂prior D, secondBestRule D c l θ ≤ firstBestRule c θ :=
      (ae_isProfile D).mono hle
    refine lt_of_le_of_ne (integral_mono_ae hs hf hae) fun h => ?_
    have h4 := (integral_eq_iff_of_ae_le hs hf hae).1 h
    refine (firstBest_virtual_neg h1 h2).ne ?_
    rw [← hbind]
    refine integral_congr_ae ?_
    filter_upwards [h4] with θ hθ
    rw [hθ]

/-! ### Profit maximisation: Proposition 3.9 -/

/-- A profit maximising mechanism (Börgers, p. 57): it maximises the expected profit among all
incentive compatible and individually rational mechanisms. -/
def IsProfitMaximizing (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  M.IsImplementable D ∧
    ∀ M' : PublicMechanism ι, M'.IsImplementable D → M'.profit D c ≤ M.profit D c

omit [DecidableEq ι] in
/-- **(3.36)** and its pointwise maximisation: no mechanism has a higher profit than
`E[q (∑ ψ_i - c)]` at the profit maximising rule, and equality requires this rule with probability
one. -/
theorem profit_le_max [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {g : (ι → ℝ) → ℝ} (hg : IsUnitRule (prior D) g) :
    ∫ θ, g θ * virtualSurplus D c θ ∂prior D ≤
        ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D ∧
      (∫ θ, g θ * virtualSurplus D c θ ∂prior D =
        ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D →
        g =ᵐ[prior D] profitRule D c) := by
  obtain ⟨h1, h2⟩ := lagrangeRule_max (measurable_virtualSurplus D c)
    (measurable_virtualSurplus D c) (integrable_virtualSurplus D c)
    (integrable_virtualSurplus D c) 0 hg
  rw [zero_mul, zero_mul, add_zero, add_zero, ← profitRule_eq] at h1 h2
  refine ⟨h1, fun h => ?_⟩
  filter_upwards [h2 h, weighted_ne hreg c (m := 1) ⟨zero_le_one, le_rfl⟩] with θ h3 h4
  refine h3 ?_
  simpa using h4

/-- A profit maximising mechanism exists. Its decisions are in `{0, 1}`, and every agent's payment
depends on her own report only. -/
theorem proposition_3_9_exists [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∃ M : PublicMechanism ι, M.q = profitRule D c ∧ IsDeterministic D M.q ∧
      IsProfitMaximizing D c M ∧
      M.profit D c = ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D := by
  have hr := (profitRule_isDecisionRule D c).1
  set K := canonical D (fun θ (_ : ι) => profitRule D c θ) fun _ => 0
  have hA : K.IsAdmissible D := hr.isAdmissibleRule.canonical_isAdmissible _
  have hC : K.IsIC D := canonical_isIC D (profitRule_monotone hreg c) _
  have hI : (⟨profitRule D c, K.t⟩ : PublicMechanism ι).IsImplementable D :=
    ⟨hr, hA, hC, canonical_isIR (interimAlloc_public_nonneg hr) fun _ => le_rfl⟩
  have hp : (⟨profitRule D c, K.t⟩ : PublicMechanism ι).profit D c =
      ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D := by
    rw [PublicMechanism.equation_3_20 (M := ⟨profitRule D c, K.t⟩) hr hA hC]
    have : ∀ i, (PublicMechanism.toDirect ⟨profitRule D c, K.t⟩).U D i (D i).lo = 0 := fun i =>
      canonical_U_lowest D _ (fun _ => 0) i
    simp [this]
  refine ⟨_, rfl, (profitRule_isDecisionRule D c).2, ⟨hI, fun M' hM' => ?_⟩, hp⟩
  rw [hp]
  exact (PublicMechanism.profit_le hM').trans (profit_le_max hreg hM'.rule.isUnitRule).1

/-- **Proposition 3.9** (Börgers, pp. 57-58), corrected. Under Assumption 3.2 a direct mechanism is
incentive compatible and individually rational and maximises expected profit among all such
mechanisms iff every `Q_i` is increasing,
(i) with probability one the good is produced iff `∑ θ_i > c + ∑ (1 - F_i(θ_i)) / f_i(θ_i)`, and
(ii) `T_i(θ_i) = θ_i Q_i(θ_i) - ∫_{lo_i}^{θ_i} Q_i(x) dx` for all `i` and `θ_i`. -/
theorem proposition_3_9 [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D) :
    IsProfitMaximizing D c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      (∀ᵐ θ ∂prior D, M.q θ = profitRule D c θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨M₀, -, -, h3, h4⟩ := proposition_3_9_exists hreg c
    obtain ⟨h5, h6⟩ := profit_le_max (c := c) hreg h1.rule.isUnitRule
    have h7 := PublicMechanism.profit_le (c := c) h1
    have h8 := h4 ▸ h2 M₀ h3.1
    obtain ⟨h9, h10⟩ := payments_of_profit h1 (le_antisymm h7 (h5.trans h8))
    exact ⟨h9, h6 (le_antisymm h5 (h8.trans h7)), h10⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := implementable_of_payments hg hA h1 h3 c
    refine ⟨h4, fun M' hM' => (PublicMechanism.profit_le hM').trans
      ((profit_le_max hreg hM'.rule.isUnitRule).1.trans_eq ?_)⟩
    rw [h5]
    refine integral_congr_ae ?_
    filter_upwards [h2] with θ hθ
    rw [hθ]

/-- **Proposition 3.9, "if"** (Börgers, p. 57), as printed, with (i) at every possible type
vector. -/
theorem proposition_3_9_if [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D)
    (hi : ∀ θ, IsProfile D θ → M.q θ = profitRule D c θ)
    (hii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
      x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s) :
    IsProfitMaximizing D c M := by
  refine (proposition_3_9 hreg hg hA).2 ⟨fun i => ?_, (ae_isProfile D).mono hi, hii⟩
  refine (profitRule_monotone hreg c i).congr fun x hx => ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_isProfile_update D hx] with y hy using (hi _ hy).symm

/-- **Proposition 3.9 is false as printed** (Börgers, p. 57): in every environment with at least two
agents that satisfies Assumption 3.2 there is a profit maximising mechanism, with decisions in
`{0, 1}`, that violates (i) at some type vector. -/
theorem proposition_3_9_printed_false [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∃ M : PublicMechanism ι, IsDeterministic D M.q ∧ IsProfitMaximizing D c M ∧
      ¬∀ θ, IsProfile D θ → M.q θ = profitRule D c θ := by
  obtain ⟨M, h3, h3', h4, -⟩ := proposition_3_9_exists hreg c
  set p : ι → ℝ := fun i => (D i).hi
  have hpp : IsProfile D p := fun i => hi_mem (D i)
  have hpv := (profitRule_isDecisionRule D c).2 p hpp
  have hv : 1 - profitRule D c p ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hpv with h | h <;> rw [h] <;> norm_num
  obtain ⟨h5, h6, h7⟩ := (proposition_3_9 hreg h4.1.rule h4.1.admissible).1 h4
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := changeAt_facts h4.1.rule h4.1.admissible p hv
  refine ⟨changeAt M p (1 - profitRule D c p), fun θ hθ => ?_, (proposition_3_9 hreg f1 f2).2
    ⟨fun i => by rw [f4]; exact h5 i, f3.trans h6, fun i => by rw [f4, f5]; exact h7 i⟩, ?_⟩
  · by_cases h : θ = p
    · subst h
      rw [f6]
      rcases hpv with h | h <;> rw [h] <;> norm_num
    · have : (changeAt M p (1 - profitRule D c p)).q θ = M.q θ := Function.update_of_ne h _ _
      rw [this]
      exact h3' θ hθ
  · intro h
    have h8 := h p hpp
    rw [f6] at h8
    rcases hpv with h | h <;> rw [h] at h8 <;> norm_num at h8

omit [DecidableEq ι] in
/-- Börgers, p. 58, comparing Propositions 3.8 and 3.9: the profit maximising supplier produces the
public good only if the second best mechanism does, and with a smaller probability. -/
theorem claim_3_3_profit_undersupply [Nonempty ι] (h2 : c < ∑ i, (D i).hi) (hl : 0 < l)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0) :
    (∀ θ, IsProfile D θ → profitRule D c θ ≤ secondBestRule D c l θ) ∧
      ∫ θ, profitRule D c θ ∂prior D < ∫ θ, secondBestRule D c l θ ∂prior D := by
  have hp : 0 < 1 + l := by linarith
  have hw : l / (1 + l) ≤ 1 := (div_le_one hp).2 (by linarith)
  have hle : ∀ θ, IsProfile D θ → profitRule D c θ ≤ secondBestRule D c l θ := fun θ hθ => by
    by_cases h : c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i
    · have h4 : c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) <
          ∑ i, θ i := lt_of_le_of_lt (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (inverseHazard_nonneg (D i) (hθ i)).1 hw)) h
      have h5 : secondBestRule D c l θ = 1 := Set.indicator_of_mem (s := {θ : ι → ℝ | c + ∑ i,
        l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i}) h4 1
      rw [h5]
      exact ((profitRule_isDecisionRule D c).1.mem_Icc θ hθ).2
    · have : profitRule D c θ = 0 := Set.indicator_of_notMem h 1
      rw [this]
      exact ((secondBestRule_isDecisionRule D c l).1.mem_Icc θ hθ).1
  refine ⟨hle, ?_⟩
  have hs := (secondBestRule_isDecisionRule D c l).1.integrable
  have hf := (profitRule_isDecisionRule D c).1.integrable
  have hae : ∀ᵐ θ ∂prior D, profitRule D c θ ≤ secondBestRule D c l θ :=
    (ae_isProfile D).mono hle
  refine lt_of_le_of_ne (integral_mono_ae hf hs hae) fun h => ?_
  have h4 := (integral_eq_iff_of_ae_le hf hs hae).1 h
  obtain ⟨g, hg, h5⟩ := slater_public h2
  have h6 := h5.trans_le (profit_le_max hreg hg).1
  refine h6.ne' ?_
  rw [← hbind]
  refine integral_congr_ae ?_
  filter_upwards [h4] with θ hθ
  rw [hθ]

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The public good example with two agents and uniform types

Börgers, *An Introduction to the Theory of Mechanism Design*, Example 3.3 with Propositions 3.10 and
3.11 (pp. 58-63).

* `publicUniform`: two agents with independent types, uniform on `[0, 1]`; `thresholdRule s`:
  produce iff `θ_1 + θ_2 > s`; `equation_3_37`.
* `equation_3_38`, ..., `equation_3_51`: cost, revenue and surplus `D(s)` of the rule with threshold
  `s`; `example_3_3_two_solutions`: `D(s) = 0` has exactly two solutions in `(0, 2]`.
* `IsUtilitarianThreshold c s` is the condition of Proposition 3.10. For `0 < c < 2` exactly one `s`
  satisfies it (`utilitarianThreshold_unique`), and `c < s < 1 + c/2` (`utilitarianThreshold_mem`).
* `proposition_3_10`, `proposition_3_11`: the mechanisms that maximise expected welfare, or expected
  profit, are those with the threshold `s`, or `1 + c/2`, up to events of probability zero, and with
  the payments determined by incentive compatibility. Such mechanisms exist.
* `figure_3_2`: the comparison of the thresholds, and their limits as `c → 0` and `c → 2`.
* `claim_3_3_kkt_printed_false`: the conditions (3.31), (3.32) as printed on p. 55 are satisfied by
  a rule that is not optimal (`c = 1`, `λ = 1`).

**Correction.** The rewriting of the derivative in (3.50) and the bound `-1/4` are wrong
(`equation_3_50_printed_false`): the derivative is `-(1 - c/2)² / 2` (`equation_3_50`). It is
negative for `c < 2`, so that the conclusion `D(1 + c/2) > 0` is correct (`equation_3_49`).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 uniform01_integral uniform01_cdf)

/-! ### The environment -/

/-- Two agents whose types are uniform on `[0, 1]` (Börgers, p. 58). -/
noncomputable def publicUniform : Fin 2 → TypeDensity := fun _ => uniform01

theorem publicUniform_profile {θ : Fin 2 → ℝ} :
    IsProfile publicUniform θ ↔ ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem publicUniform_dens {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : uniform01.dens x = 1 := by
  change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) x = 1
  rw [Set.indicator_of_mem hx]; norm_num

/-- `ψ(x) = 2x - 1` for the uniform distribution. -/
theorem publicUniform_virtual {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniform01.virtualValue x = 2 * x - 1 := by
  rw [TypeDensity.virtualValue, publicUniform_dens hx, uniform01_cdf hx]; ring

/-- Assumption 3.2 holds in Example 3.3. -/
theorem publicUniform_regular (i : Fin 2) : StrictMonoOn (publicUniform i).virtualValue
    (Set.Icc (publicUniform i).lo (publicUniform i).hi) := by
  intro x hx y hy hxy
  change uniform01.virtualValue x < uniform01.virtualValue y
  rw [publicUniform_virtual hx, publicUniform_virtual hy]
  linarith

theorem publicUniform_sums : ∑ i, (publicUniform i).lo = 0 ∧ ∑ i, (publicUniform i).hi = 2 := by
  constructor
  · change ∑ _i : Fin 2, (0 : ℝ) = 0; simp
  · change ∑ _i : Fin 2, (1 : ℝ) = 2; simp

/-- Produce iff `θ_1 + θ_2 > s`. -/
noncomputable def thresholdRule (s : ℝ) : (Fin 2 → ℝ) → ℝ := {θ | s < ∑ i, θ i}.indicator 1

theorem thresholdRule_apply (s : ℝ) (θ : Fin 2 → ℝ) :
    thresholdRule s θ = if s < θ 0 + θ 1 then 1 else 0 := by
  simp only [thresholdRule, Set.indicator, Set.mem_ofPred_eq, Fin.sum_univ_two, Pi.one_apply]

theorem thresholdRule_facts (s : ℝ) : IsDecisionRule publicUniform (thresholdRule s) ∧
    IsDeterministic publicUniform (thresholdRule s) :=
  sumRule_facts (w := fun _ x => x) (fun _ => measurable_id) publicUniform s

theorem thresholdRule_monotone (s : ℝ) (i : Fin 2) :
    MonotoneOn (interimAlloc publicUniform (fun θ (_ : Fin 2) => thresholdRule s θ) i)
      (Set.Icc (publicUniform i).lo (publicUniform i).hi) :=
  sumRule_monotone (w := fun _ x => x) (fun _ => measurable_id)
    (fun _ _ _ _ _ h => h) s i

/-- **(3.37)** (Börgers, p. 58): rule (3.34) for the multiplier `l` has the threshold
`((1 + l) c + 2 l) / (1 + 2 l)`. -/
theorem equation_3_37 (c : ℝ) {l : ℝ} (hl : 0 ≤ l) {θ : Fin 2 → ℝ}
    (hθ : IsProfile publicUniform θ) : secondBestRule publicUniform c l θ =
      thresholdRule ((1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2) θ := by
  have h : c + ∑ i, l / (1 + l) * ((1 - (publicUniform i).cdf (θ i)) /
      (publicUniform i).dens (θ i)) < ∑ i, θ i ↔
      (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 < ∑ i, θ i := by
    have e : ∀ i, (1 - (publicUniform i).cdf (θ i)) / (publicUniform i).dens (θ i) = 1 - θ i :=
      fun i => by
        change (1 - uniform01.cdf (θ i)) / uniform01.dens (θ i) = _
        rw [publicUniform_dens (hθ i), uniform01_cdf (hθ i), div_one]
    simp only [e, Fin.sum_univ_two]
    have h1 : 0 < 1 + l := by linarith
    have h2 : 0 < 1 + 2 * l := by linarith
    have e1 : c + (l / (1 + l) * (1 - θ 0) + l / (1 + l) * (1 - θ 1)) =
        ((1 + l) * c + l * (2 - (θ 0 + θ 1))) / (1 + l) := by field_simp; ring
    have e2 : (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 =
        ((1 + l) * c + 2 * l) / (1 + 2 * l) := by field_simp
    rw [e1, e2, div_lt_iff₀ h1, div_lt_iff₀ h2]
    constructor <;> intro h <;> linarith
  simp only [secondBestRule, thresholdRule, Set.indicator, Set.mem_ofPred_eq, h]

/-! ### Expected cost and revenue -/

/-- The interim probability `Q_i(z)` of production for the threshold `s`: the probability that the
other type exceeds `s - z`. -/
noncomputable def thresholdProb (s z : ℝ) : ℝ := max 0 (min 1 (1 - s + z))

theorem continuous_thresholdProb (s : ℝ) : Continuous (thresholdProb s) := by
  unfold thresholdProb; fun_prop

/-- The probability that a uniform type exceeds `a`. -/
theorem uniform01_exceeds (a : ℝ) :
    ∫ x, (if a < x then (1 : ℝ) else 0) ∂uniform01.measure = max 0 (min 1 (1 - a)) := by
  rw [uniform01_integral]
  have hm : Monotone fun x : ℝ => if a < x then (1 : ℝ) else 0 := fun x y hxy => by
    by_cases h : a < x
    · simp [h, h.trans_le hxy]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have h1 : ∀ {u v : ℝ}, u ≤ v → a ≤ u →
      ∫ x in u..v, (if a < x then (1 : ℝ) else 0) = v - u := fun {u v} huv hau => by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le huv] at hx
      simp [hau.trans_lt hx.1]
  have h2 : ∀ {u v : ℝ}, u ≤ v → v ≤ a →
      ∫ x in u..v, (if a < x then (1 : ℝ) else 0) = 0 := fun {u v} huv hva => by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le huv] at hx
      simp [(hx.2.trans hva).not_gt]
  rcases le_total a 0 with h | h
  · rw [h1 zero_le_one h, min_eq_left (by linarith), max_eq_right zero_le_one, sub_zero]
  rcases le_total 1 a with h' | h'
  · rw [h2 zero_le_one h', min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) hm.intervalIntegrable
      hm.intervalIntegrable, h2 h le_rfl, h1 h' le_rfl, min_eq_right (by linarith),
      max_eq_right (by linarith), zero_add]

theorem thresholdRule_interim (s : ℝ) (i : Fin 2) (z : ℝ) :
    interimAlloc publicUniform (fun θ (_ : Fin 2) => thresholdRule s θ) i z =
      thresholdProb s z := by
  have e : ∀ y : Fin 2 → ℝ, thresholdRule s (Function.update y i z) =
      (fun x => if s - z < x then (1 : ℝ) else 0) (y (1 - i)) := fun y => by
    rw [thresholdRule_apply]
    fin_cases i
    · simp [sub_lt_iff_lt_add']
    · simp [sub_lt_iff_lt_add]
  simp only [interimAlloc, e]
  have hm : Measurable fun x : ℝ => if s - z < x then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have h := integral_map (μ := prior publicUniform) (measurable_pi_apply (1 - i)).aemeasurable
    (f := fun x : ℝ => if s - z < x then (1 : ℝ) else 0) hm.aestronglyMeasurable
  rw [(measurePreserving_type publicUniform (1 - i)).map_eq] at h
  rw [← h]
  change ∫ x, (if s - z < x then (1 : ℝ) else 0) ∂uniform01.measure = _
  rw [uniform01_exceeds, thresholdProb, sub_sub_eq_add_sub, add_sub_right_comm]

theorem integral_quadratic (a b A B C : ℝ) : ∫ z in a..b, (A + B * z + C * z ^ 2) =
    A * (b - a) + B * (b ^ 2 - a ^ 2) / 2 + C * (b ^ 3 - a ^ 3) / 3 := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => A * x + B * x ^ 2 / 2 + C * x ^ 3 / 3)
      (A + B * x + C * x ^ 2) x := fun x _ => by
    have h1 := ((hasDerivAt_id' x).const_mul A).add
      ((((hasDerivAt_pow 2 x).const_mul B).div_const 2).add
        (((hasDerivAt_pow 3 x).const_mul C).div_const 3))
    convert h1 using 1
    · funext y; simp only [Pi.add_apply]; ring
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x => A + B * x + C * x ^ 2).intervalIntegrable _ _)]
  ring

/-- The integrals behind (3.38)-(3.40), `s ≤ 1`. -/
theorem thresholdProb_integral_low {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (A B : ℝ) :
    ∫ z in (0 : ℝ)..1, (A + B * z) * thresholdProb s z =
      A * (1 - s ^ 2 / 2) + B * (1 / 2 - s ^ 3 / 6) := by
  have hc : Continuous fun z => (A + B * z) * thresholdProb s z :=
    (by fun_prop : Continuous fun z => A + B * z).mul (continuous_thresholdProb s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ z in (0 : ℝ)..s, (A + B * z) * thresholdProb s z =
      ∫ z in (0 : ℝ)..s, (A * (1 - s) + (A + B * (1 - s)) * z + B * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le h0] at hz
    simp only [thresholdProb]
    rw [min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
    ring
  have e2 : ∫ z in s..(1 : ℝ), (A + B * z) * thresholdProb s z =
      ∫ z in s..(1 : ℝ), (A + B * z + 0 * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le h1] at hz
    simp only [thresholdProb]
    rw [min_eq_left (by linarith [hz.1]), max_eq_right zero_le_one]
    ring
  rw [e1, e2, integral_quadratic, integral_quadratic]
  ring

/-- The integrals behind (3.41)-(3.43), `1 ≤ s ≤ 2`. -/
theorem thresholdProb_integral_high {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) (A B : ℝ) :
    ∫ z in (0 : ℝ)..1, (A + B * z) * thresholdProb s z =
      A * (2 - s) ^ 2 / 2 + B * ((2 - s) ^ 2 / 2 - (2 - s) ^ 3 / 6) := by
  have hc : Continuous fun z => (A + B * z) * thresholdProb s z :=
    (by fun_prop : Continuous fun z => A + B * z).mul (continuous_thresholdProb s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - 1) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ z in (0 : ℝ)..(s - 1), (A + B * z) * thresholdProb s z =
      ∫ z in (0 : ℝ)..(s - 1), (0 + 0 * z + 0 * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    simp only [thresholdProb]
    rw [max_eq_left (min_le_of_right_le (by linarith [hz.2]))]
    ring
  have e2 : ∫ z in (s - 1)..(1 : ℝ), (A + B * z) * thresholdProb s z =
      ∫ z in (s - 1)..(1 : ℝ), (A * (1 - s) + (A + B * (1 - s)) * z + B * z ^ 2) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    simp only [thresholdProb]
    rw [min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
    ring
  rw [e1, e2, integral_quadratic, integral_quadratic]
  ring

/-- `E[g(θ_i) q(θ)]` for a function that is linear in the type of agent `i`. -/
theorem thresholdRule_expect (s : ℝ) (i : Fin 2) {g : ℝ → ℝ} (A B : ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = A + B * x) (hgi : Integrable g uniform01.measure) :
    ∫ θ, g (θ i) * thresholdRule s θ ∂prior publicUniform =
      ∫ z in (0 : ℝ)..1, (A + B * z) * thresholdProb s z := by
  have h := ((thresholdRule_facts s).1.isAdmissibleRule.integral_mul_eq_interim (i := i)
    (g := g) hgi).2.2
  refine h.trans ?_
  change ∫ z, g z * interimAlloc publicUniform _ i z ∂uniform01.measure = _
  simp only [thresholdRule_interim]
  rw [uniform01_integral]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le zero_le_one] at hz
  simp only [hg z hz]

theorem thresholdRule_prob (s : ℝ) : ∫ θ, thresholdRule s θ ∂prior publicUniform =
    ∫ z in (0 : ℝ)..1, (1 + 0 * z) * thresholdProb s z := by
  have := uniform01.isProbabilityMeasure
  have h := thresholdRule_expect s 0 (g := fun _ => 1) 1 0 (fun x _ => by ring)
    (integrable_const _)
  simpa using h

/-- **(3.38)** and **(3.41)** (Börgers, pp. 58-59): the expected cost `C(s)`. -/
noncomputable def exampleCost (c s : ℝ) : ℝ :=
  if s ≤ 1 then (1 - s ^ 2 / 2) * c else (2 - s) ^ 2 / 2 * c

/-- **(3.40)** and **(3.43)** (Börgers, p. 59): the expected revenue `R(s)`. -/
noncomputable def exampleRevenue (s : ℝ) : ℝ :=
  if s ≤ 1 then -(2 / 3) * s ^ 3 + s ^ 2 else 1 / 3 - (s - 1) ^ 2 + 2 / 3 * (s - 1) ^ 3

/-- `D(s) = R(s) - C(s)` (Börgers, p. 59). -/
noncomputable def exampleSurplus (c s : ℝ) : ℝ := exampleRevenue s - exampleCost c s

/-- **(3.38)**, **(3.41)** (Börgers, pp. 58-59): the expected cost for the threshold
`s`. -/
theorem equation_3_38 (c : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    ∫ θ, c * thresholdRule s θ ∂prior publicUniform = exampleCost c s := by
  rw [integral_const_mul, thresholdRule_prob, exampleCost]
  split_ifs with h
  · rw [thresholdProb_integral_low h0 h]; ring
  · rw [thresholdProb_integral_high (not_le.1 h).le h2]; ring

/-- **(3.39)**, **(3.42)** (Börgers, p. 59): the expected payment of each agent,
`E[q(θ) (θ_i - (1 - F_i) / f_i)]`, is `-s³/3 + s²/2` for `s ≤ 1` and
`1/6 - (s-1)²/2 + (s-1)³/3` for `s > 1`. -/
theorem equation_3_39 {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) (i : Fin 2) :
    ∫ θ, uniform01.virtualValue (θ i) * thresholdRule s θ ∂prior publicUniform =
      if s ≤ 1 then -(1 / 3) * s ^ 3 + 1 / 2 * s ^ 2
      else 1 / 6 - 1 / 2 * (s - 1) ^ 2 + 1 / 3 * (s - 1) ^ 3 := by
  rw [thresholdRule_expect s i (-1) 2 (fun x hx => by rw [publicUniform_virtual hx]; ring)
    (MWG.MechanismDesign.mss_integrable_virtualValue uniform01)]
  split_ifs with h
  · rw [thresholdProb_integral_low h0 h]; ring
  · rw [thresholdProb_integral_high (not_le.1 h).le h2]; ring

/-- **(3.40)**, **(3.43)** (Börgers, p. 59) and the definition of `D`: the expected budget surplus
of the rule with threshold `s`, if the lowest types have utility zero, is `D(s) = R(s) - C(s)`. -/
theorem equation_3_40 (c : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    ∫ θ, thresholdRule s θ * virtualSurplus publicUniform c θ ∂prior publicUniform =
      exampleSurplus c s := by
  have hg := (thresholdRule_facts s).1
  have h := PublicMechanism.integral_mul_virtualSurplus (c := c)
    (M := ⟨thresholdRule s, fun _ _ => 0⟩) hg
  refine h.trans ?_
  rw [integral_finsetSum _ fun i _ => hg.isAdmissibleRule.integrable_virtualValue_mul i]
  change ∑ i : Fin 2, ∫ θ, uniform01.virtualValue (θ i) * thresholdRule s θ ∂prior publicUniform -
    ∫ θ, c * thresholdRule s θ ∂prior publicUniform = _
  rw [equation_3_38 c h0 h2]
  simp only [equation_3_39 h0 h2, Fin.sum_univ_two, exampleSurplus, exampleRevenue]
  split_ifs <;> ring

/-- Börgers, p. 58: for `0 < c < 2` the threshold in (3.37) is in `(c, 2)` for every `l > 0`. -/
theorem equation_3_37_range {c l : ℝ} (hc2 : c < 2) (hl : 0 < l) :
    (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 ∈ Set.Ioo c 2 := by
  have h : 0 < 1 + 2 * l := by linarith
  have e : (1 + l) / (1 + 2 * l) * c + l / (1 + 2 * l) * 2 =
      ((1 + l) * c + 2 * l) / (1 + 2 * l) := by field_simp
  rw [e]
  exact ⟨(lt_div_iff₀ h).2 (by nlinarith), (div_lt_iff₀ h).2 (by nlinarith)⟩

/-- Börgers, p. 58: in Example 3.3 with `0 < c < 2` the first best rule produces the good with a
probability strictly between zero and one, and no incentive compatible, individually rational and
ex ante budget balanced mechanism has this rule with probability one. -/
theorem example_3_3_first_best {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    ∫ θ, firstBestRule c θ ∂prior publicUniform ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ M : PublicMechanism (Fin 2), M.IsFeasible publicUniform c →
        ¬∀ᵐ θ ∂prior publicUniform, M.q θ = firstBestRule c θ := by
  refine ⟨?_, fun M hM => proposition_3_7_ae (by rw [publicUniform_sums.1]; exact hc)
    (by rw [publicUniform_sums.2]; exact hc2) hM⟩
  have h1 : ∫ θ, firstBestRule c θ ∂prior publicUniform =
      ∫ θ, thresholdRule c θ ∂prior publicUniform := by
    refine integral_congr_ae ?_
    filter_upwards [sum_strictMono_ne (D := publicUniform) (w := fun _ x => x)
      (fun _ => measurable_id) (fun _ _ _ _ _ h => h) c] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [firstBestRule_of_lt h, thresholdRule, Set.indicator_of_notMem]
      exact not_lt.2 h.le
    · rw [firstBestRule_of_le h.le, thresholdRule, Set.indicator_of_mem]
      · rfl
      · exact h
  rw [h1, thresholdRule_prob]
  rcases le_total c 1 with h | h
  · rw [thresholdProb_integral_low hc.le h]
    constructor <;> nlinarith
  · rw [thresholdProb_integral_high h hc2.le]
    constructor <;> nlinarith

/-! ### The equation `D(s) = 0` -/

/-- **(3.44)** (Börgers, p. 59): `D'(s) = s (2 (1 - s) + c) > 0` for `0 < s < 1`, `c > 0`. -/
theorem equation_3_44 {c s : ℝ} (hc : 0 < c) (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt (exampleSurplus c) (s * (2 * (1 - s) + c)) s ∧ 0 < s * (2 * (1 - s) + c) := by
  refine ⟨?_, mul_pos h0 (by linarith)⟩
  have h2 : HasDerivAt (fun s => -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c)
      (s * (2 * (1 - s) + c)) s := by
    have h3 := (((hasDerivAt_pow 3 s).const_mul (-(2 / 3))).add (hasDerivAt_pow 2 s)).sub
      ((((hasDerivAt_pow 2 s).div_const 2).const_sub 1).mul_const c)
    convert h3 using 1
    norm_num; ring
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h1] with x hx
  simp [exampleSurplus, exampleRevenue, exampleCost, (Set.mem_Iio.1 hx).le]

/-- **(3.45)**, **(3.46)** (Börgers, pp. 59-60): `D'(s) = (2 - s) (c - 2 (s - 1))` for `1 < s < 2`,
which is positive iff `s < 1 + c/2`. -/
theorem equation_3_45 (c : ℝ) {s : ℝ} (h1 : 1 < s) (h2 : s < 2) :
    HasDerivAt (exampleSurplus c) ((2 - s) * (c - 2 * (s - 1))) s ∧
      (0 < (2 - s) * (c - 2 * (s - 1)) ↔ s < 1 + c / 2) := by
  constructor
  · have h0 : HasDerivAt (fun s : ℝ => s - 1) 1 s := (hasDerivAt_id' s).sub_const 1
    have h0' : HasDerivAt (fun s : ℝ => 2 - s) (-1) s := (hasDerivAt_id' s).const_sub 2
    have h3 : HasDerivAt
        (fun s => 1 / 3 - (s - 1) ^ 2 + 2 / 3 * (s - 1) ^ 3 - (2 - s) ^ 2 / 2 * c)
        ((2 - s) * (c - 2 * (s - 1))) s := by
      have h4 := (((h0.fun_pow 2).const_sub (1 / 3)).add ((h0.fun_pow 3).const_mul (2 / 3))).sub
        (((h0'.fun_pow 2).div_const 2).mul_const c)
      convert h4 using 1
      norm_num; ring
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with x hx
    simp [exampleSurplus, exampleRevenue, exampleCost, not_le.2 (Set.mem_Ioi.1 hx)]
  · rw [mul_pos_iff_of_pos_left (by linarith)]
    constructor <;> intro h <;> linarith

/-- For `s ≥ 1`, `D(s) = (2 - s)² (1 - (2/3) (2 - s) - c/2)`. -/
theorem exampleSurplus_high (c : ℝ) {s : ℝ} (h1 : 1 ≤ s) :
    exampleSurplus c s = (2 - s) ^ 2 * (1 - 2 / 3 * (2 - s) - c / 2) := by
  rcases h1.eq_or_lt with rfl | h
  · simp only [exampleSurplus, exampleRevenue, exampleCost, le_refl, ↓reduceIte]; ring
  · simp only [exampleSurplus, exampleRevenue, exampleCost, not_le.2 h, ↓reduceIte]; ring

theorem exampleSurplus_low (c : ℝ) {s : ℝ} (h1 : s ≤ 1) :
    exampleSurplus c s = -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c := by
  simp only [exampleSurplus, exampleRevenue, exampleCost, h1, ↓reduceIte]

/-- **(3.47)**, **(3.48)** (Börgers, p. 60): `D(0) = -c` and `D(2) = 0`. -/
theorem equation_3_47 (c : ℝ) : exampleSurplus c 0 = -c ∧ exampleSurplus c 2 = 0 := by
  constructor
  · rw [exampleSurplus_low c zero_le_one]; ring
  · rw [exampleSurplus_high c (by norm_num)]; ring

/-- **(3.49)** (Börgers, p. 60): the value of `D` at `1 + c/2`. It is `(1 - c/2)³ / 3`, which is
positive for `c < 2`. -/
theorem equation_3_49 {c : ℝ} (hc : 0 ≤ c) :
    exampleSurplus c (1 + c / 2) =
        1 / 3 - 1 / 2 * c + (c / 2) ^ 2 - 1 / 3 * (c / 2) ^ 3 ∧
      exampleSurplus c (1 + c / 2) = (1 - c / 2) ^ 3 / 3 ∧
      (c < 2 → 0 < exampleSurplus c (1 + c / 2)) := by
  have h := exampleSurplus_high c (s := 1 + c / 2) (by linarith)
  refine ⟨by rw [h]; ring, by rw [h]; ring, fun h2 => ?_⟩
  have e : exampleSurplus c (1 + c / 2) = (1 - c / 2) ^ 3 / 3 := by rw [h]; ring
  rw [e]
  have : 0 < 1 - c / 2 := by linarith
  positivity

/-- **(3.50), corrected** (Börgers, p. 60): the derivative of the expression (3.49) with respect to
`c` is `-1/2 + c/2 - (c/2)²/2 = -(1 - c/2)²/2`, which is negative for `c < 2`. -/
theorem equation_3_50 (c : ℝ) :
    HasDerivAt (fun c : ℝ => 1 / 3 - 1 / 2 * c + (c / 2) ^ 2 - 1 / 3 * (c / 2) ^ 3)
        (-(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2) c ∧
      -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 = -(1 / 2) * (1 - c / 2) ^ 2 ∧
      (c < 2 → -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 < 0) := by
  have e : -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 = -(1 / 2) * (1 - c / 2) ^ 2 := by ring
  refine ⟨?_, e, fun h => ?_⟩
  · have h0 : HasDerivAt (fun c : ℝ => c / 2) (1 / 2) c := (hasDerivAt_id' c).div_const 2
    have h1 := ((((hasDerivAt_id' c).const_mul (1 / 2)).const_sub (1 / 3)).add
      (h0.fun_pow 2)).sub ((h0.fun_pow 3).const_mul (1 / 3))
    convert h1 using 1
    norm_num; ring
  · rw [e]
    have : 0 < 1 - c / 2 := by linarith
    nlinarith [pow_pos this 2]

/-- **(3.50) is wrong as printed** (Börgers, p. 60): the derivative is not
`(c/2) (1 - c/2) - 1/2`, and it is not at most `-1/4`; both fail at `c = 1`, where the derivative
is `-1/8`. -/
theorem equation_3_50_printed_false :
    ¬(∀ c : ℝ, 0 < c → c < 2 →
      -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 = c / 2 * (1 - c / 2) - 1 / 2) ∧
    ¬∀ c : ℝ, 0 < c → c < 2 → -(1 / 2) + c / 2 - 1 / 2 * (c / 2) ^ 2 ≤ -(1 / 4) := by
  constructor
  · intro h; have := h 1 (by norm_num) (by norm_num); norm_num at this
  · intro h; have := h 1 (by norm_num) (by norm_num); norm_num at this

/-- **(3.51)** (Börgers, p. 60): `D(1) = 1/3 - c/2`, which is positive iff `c < 2/3`. -/
theorem equation_3_51 (c : ℝ) :
    exampleSurplus c 1 = 1 / 3 - 1 / 2 * c ∧ (0 < exampleSurplus c 1 ↔ c < 2 / 3) := by
  have h : exampleSurplus c 1 = 1 / 3 - 1 / 2 * c := by
    rw [exampleSurplus_low c le_rfl]; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor <;> intro h <;> linarith

/-- The threshold of Proposition 3.10 (Börgers, p. 61): (i) for `c < 2/3` the solution in `[0, 1]`
of `-(2/3) s³ + s² - (1 - s²/2) c = 0`, (ii) for `c ≥ 2/3` the number `1/2 + (3/4) c`. -/
def IsUtilitarianThreshold (c s : ℝ) : Prop :=
  (c < 2 / 3 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
    -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c = 0) ∨ (2 / 3 ≤ c ∧ s = 1 / 2 + 3 / 4 * c)

/-- `D` is strictly increasing on `[0, 1]`. -/
theorem exampleSurplus_strictMono {c : ℝ} (hc : 0 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : -(2 / 3) * a ^ 3 + a ^ 2 - (1 - a ^ 2 / 2) * c <
      -(2 / 3) * b ^ 3 + b ^ 2 - (1 - b ^ 2 / 2) * c := by
  have e : (-(2 / 3) * b ^ 3 + b ^ 2 - (1 - b ^ 2 / 2) * c) -
      (-(2 / 3) * a ^ 3 + a ^ 2 - (1 - a ^ 2 / 2) * c) =
      (b - a) * ((a + b) - 2 / 3 * (a ^ 2 + a * b + b ^ 2) + c / 2 * (a + b)) := by ring
  have h1 : 0 < b := by linarith
  have h2 : a ^ 2 ≤ a := by nlinarith
  have h3 : b ^ 2 ≤ b := by nlinarith
  have h4 : a * b ≤ a := by nlinarith
  have h5 : 0 ≤ c / 2 * (a + b) := by positivity
  have h6 : 0 < (a + b) - 2 / 3 * (a ^ 2 + a * b + b ^ 2) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; nlinarith
    · have h7 : a * b < b := by nlinarith
      nlinarith
  have := mul_pos (sub_pos.2 hab) (show 0 < (a + b) - 2 / 3 * (a ^ 2 + a * b + b ^ 2) +
    c / 2 * (a + b) by linarith)
  linarith

/-- For `0 ≤ c` exactly one number satisfies the condition of Proposition 3.10; in particular the
solution in (i) is unique in `[0, 1]`. -/
theorem utilitarianThreshold_unique {c : ℝ} (hc : 0 ≤ c) : ∃! s, IsUtilitarianThreshold c s := by
  rcases lt_or_ge c (2 / 3) with h | h
  · have hcont : ContinuousOn (fun s : ℝ => -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c)
        (Set.Icc 0 1) := by fun_prop
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc zero_le_one hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; exact hc, by norm_num; linarith⟩)
    refine ⟨s, Or.inl ⟨h, hs, h0⟩, ?_⟩
    rintro s' (⟨-, hs', h0'⟩ | ⟨h', -⟩)
    · have h0 : -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c = 0 := h0
      rcases lt_trichotomy s' s with h1 | h1 | h1
      · have := exampleSurplus_strictMono hc hs'.1 h1 hs.2; linarith
      · exact h1
      · have := exampleSurplus_strictMono hc hs.1 h1 hs'.2; linarith
    · linarith
  · refine ⟨1 / 2 + 3 / 4 * c, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro s' (⟨h', -⟩ | ⟨-, h'⟩)
    · linarith
    · exact h'

/-- For `0 < c < 2` the threshold of Proposition 3.10 is larger than the first best threshold `c`
and smaller than `1 + c/2`, and `D(s) = 0`. -/
theorem utilitarianThreshold_mem {c s : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs : IsUtilitarianThreshold c s) :
    c < s ∧ s < 1 + c / 2 ∧ exampleSurplus c s = 0 := by
  rcases hs with ⟨h, h1, h2⟩ | ⟨h, h1⟩
  · refine ⟨?_, by linarith [h1.2], by rw [exampleSurplus_low c h1.2]; exact h2⟩
    by_contra! h3
    have h4 : -(2 / 3) * s ^ 3 + s ^ 2 - (1 - s ^ 2 / 2) * c ≤
        -(2 / 3) * c ^ 3 + c ^ 2 - (1 - c ^ 2 / 2) * c := by
      rcases h3.eq_or_lt with h5 | h5
      · rw [h5]
      · exact (exampleSurplus_strictMono hc.le h1.1 h5 (by linarith)).le
    have h5 : -(2 / 3) * c ^ 3 + c ^ 2 - (1 - c ^ 2 / 2) * c = c * (c - c ^ 2 / 6 - 1) := by ring
    have h6 : c * (c - c ^ 2 / 6 - 1) < 0 := mul_neg_of_pos_of_neg hc (by nlinarith)
    linarith
  · subst h1
    refine ⟨by linarith, by linarith, ?_⟩
    rw [exampleSurplus_high c (by linarith)]
    ring

/-- Börgers, p. 60: for `0 < c < 2` the equation `D(s) = 0` has exactly two solutions in `(0, 2]`:
the threshold of Proposition 3.10, which is in `(0, 1 + c/2)`, and `s = 2`. The first solution is
smaller than `1` iff `c < 2/3` (p. 61). -/
theorem example_3_3_two_solutions {c s₀ : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs₀ : IsUtilitarianThreshold c s₀) :
    (∀ s, 0 < s → s ≤ 2 → (exampleSurplus c s = 0 ↔ s = s₀ ∨ s = 2)) ∧
      s₀ ∈ Set.Ioo 0 (1 + c / 2) ∧ (s₀ < 1 ↔ c < 2 / 3) := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs₀
  have huniq : ∀ {a b : ℝ}, IsUtilitarianThreshold c a → IsUtilitarianThreshold c b → a = b :=
    fun ha hb => (utilitarianThreshold_unique hc.le).unique ha hb
  refine ⟨fun s hs hs2 => ⟨fun h => ?_, ?_⟩, ⟨hc.trans h1, h2⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases le_total s 1 with h4 | h4
    · rcases lt_or_ge c (2 / 3) with h5 | h5
      · exact Or.inl (huniq (Or.inl ⟨h5, ⟨hs.le, h4⟩, by rwa [exampleSurplus_low c h4] at h⟩) hs₀)
      · have h6 : s = 1 := by
          by_contra hne
          have := exampleSurplus_strictMono hc.le hs.le (lt_of_le_of_ne h4 hne) le_rfl
          rw [exampleSurplus_low c h4] at h
          linarith
        rw [h6, (equation_3_51 c).1] at h
        exact Or.inl (huniq (Or.inr ⟨h5, by linarith⟩) hs₀)
    · rw [exampleSurplus_high c h4] at h
      rcases mul_eq_zero.1 h with h5 | h5
      · exact Or.inr (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5])
      · rcases lt_or_ge c (2 / 3) with h6 | h6
        · linarith
        · exact Or.inl (huniq (Or.inr ⟨h6, by linarith⟩) hs₀)
  · rintro (h | h)
    · rw [h, h3]
    · rw [h, (equation_3_47 c).2]
  · by_contra! h4
    rcases hs₀ with ⟨h5, -⟩ | ⟨-, h5⟩ <;> linarith
  · rcases hs₀ with ⟨-, h5, h6⟩ | ⟨h5, -⟩
    · refine lt_of_le_of_ne h5.2 fun h7 => ?_
      rw [h7] at h6
      linarith
    · linarith

/-! ### Propositions 3.10 and 3.11 -/

/-- The multiplier for the threshold `s ∈ (c, 1 + c/2)` is `(s - c) / (2 + c - 2 s)`. -/
theorem secondBestRule_threshold {c s : ℝ} (h1 : c < s) (h2 : s < 1 + c / 2) :
    0 < (s - c) / (2 + c - 2 * s) ∧ ∀ θ, IsProfile publicUniform θ →
      secondBestRule publicUniform c ((s - c) / (2 + c - 2 * s)) θ = thresholdRule s θ := by
  have h3 : 0 < 2 + c - 2 * s := by linarith
  have hl : 0 < (s - c) / (2 + c - 2 * s) := div_pos (by linarith) h3
  refine ⟨hl, fun θ hθ => ?_⟩
  rw [equation_3_37 c hl.le hθ]
  congr 1
  have h4 : 0 < 2 - c := by linarith
  have e1 : 1 + 2 * ((s - c) / (2 + c - 2 * s)) = (2 - c) / (2 + c - 2 * s) := by
    field_simp; ring
  have e2 : 1 + (s - c) / (2 + c - 2 * s) = (2 - s) / (2 + c - 2 * s) := by
    rw [eq_div_iff h3.ne', add_mul, div_mul_cancel₀ _ h3.ne']; ring
  rw [e1, e2, div_div_div_cancel_right₀ h3.ne', div_div_div_cancel_right₀ h3.ne']
  field_simp
  ring

/-- **Proposition 3.10** (Börgers, p. 61). Let `0 < c < 2`, and let `s` be the solution in `[0, 1]`
of `-(2/3) s³ + s² - (1 - s²/2) c = 0` if `c < 2/3`, and `s = 1/2 + (3/4) c` if `c ≥ 2/3`. A
mechanism maximises expected welfare among the incentive compatible, individually rational and
ex ante budget balanced mechanisms iff, with probability one, the good is produced exactly if
`θ_1 + θ_2 > s`, every `Q_i` is increasing, and `T_i(θ_i) = θ_i Q_i(θ_i) - ∫_0^{θ_i} Q_i`. -/
theorem proposition_3_10 {c s : ℝ} (hc : 0 < c) (hc2 : c < 2) (hs : IsUtilitarianThreshold c s)
    {M : PublicMechanism (Fin 2)} (hg : IsDecisionRule publicUniform M.q)
    (hA : M.toDirect.IsAdmissible publicUniform) :
    IsSecondBest publicUniform c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q publicUniform i) (Set.Icc 0 1)) ∧
      (∀ᵐ θ ∂prior publicUniform, M.q θ = if s < θ 0 + θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, M.toDirect.T publicUniform i x =
        x * M.toDirect.Q publicUniform i x -
          ∫ z in (0 : ℝ)..x, M.toDirect.Q publicUniform i z := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs
  obtain ⟨hl, h4⟩ := secondBestRule_threshold h1 h2
  have h4' : ∀ᵐ θ ∂prior publicUniform,
      secondBestRule publicUniform c ((s - c) / (2 + c - 2 * s)) θ = thresholdRule s θ :=
    (ae_isProfile publicUniform).mono h4
  have hbind : ∫ θ, secondBestRule publicUniform c ((s - c) / (2 + c - 2 * s)) θ *
      virtualSurplus publicUniform c θ ∂prior publicUniform = 0 := by
    rw [← h3, ← equation_3_40 c (by linarith) (by linarith : s ≤ 2)]
    refine integral_congr_ae ?_
    filter_upwards [h4'] with θ hθ
    rw [hθ]
  refine (isSecondBest_iff publicUniform_regular hl hbind hg hA).trans
    (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  constructor
  · intro h
    filter_upwards [h, h4'] with θ h5 h6
    rw [h5, h6, thresholdRule_apply]
  · intro h
    filter_upwards [h, h4'] with θ h5 h6
    rw [h5, h6, thresholdRule_apply]

/-- The existence part of Proposition 3.10: "the utilitarian mechanism designer will choose" a
mechanism with this rule, and she can balance the budget at every type vector. -/
theorem proposition_3_10_exists {c s : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs : IsUtilitarianThreshold c s) : ∃ M : PublicMechanism (Fin 2), M.q = thresholdRule s ∧
      IsSecondBest publicUniform c M ∧ ∀ θ, ∑ i, M.t θ i = c * M.q θ := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs
  have h0 : ∑ _i : Fin 2, (0 : ℝ) = ∫ θ, thresholdRule s θ *
      virtualSurplus publicUniform c θ ∂prior publicUniform := by
    rw [equation_3_40 c (by linarith) (by linarith), h3]; simp
  obtain ⟨M, h4, h5, h6, -, h7, h8⟩ := exists_balanced_mechanism (thresholdRule_facts s).1
    (thresholdRule_monotone s) h0
  refine ⟨M, h4, (proposition_3_10 hc hc2 hs (h4 ▸ (thresholdRule_facts s).1) h5).2
    ⟨fun i => DirectMechanism.lemma_3_1 h6 i, Eventually.of_forall fun θ => ?_,
      (isIC_and_lowest_zero_iff.1 ⟨h6, h7⟩).2⟩, fun θ => by rw [h8, h4]⟩
  rw [h4, thresholdRule_apply]

theorem profitRule_publicUniform (c : ℝ) {θ : Fin 2 → ℝ} (hθ : IsProfile publicUniform θ) :
    profitRule publicUniform c θ = if 1 + c / 2 < θ 0 + θ 1 then 1 else 0 := by
  rw [profitRule_eq_sumRule]
  have e : ∑ i, (publicUniform i).virtualValue (θ i) = 2 * (θ 0 + θ 1) - 2 := by
    rw [Fin.sum_univ_two]
    change uniform01.virtualValue (θ 0) + uniform01.virtualValue (θ 1) = _
    rw [publicUniform_virtual (hθ 0), publicUniform_virtual (hθ 1)]; ring
  simp only [Set.indicator, Set.mem_ofPred_eq, e, Pi.one_apply]
  congr 1
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Proposition 3.11** (Börgers, p. 62). A mechanism maximises expected profit among the incentive
compatible and individually rational mechanisms iff, with probability one, the good is produced
exactly if `θ_1 + θ_2 > 1 + c/2`, every `Q_i` is increasing, and the payments are determined as in
Proposition 3.9. The cost may be any number. -/
theorem proposition_3_11 (c : ℝ) {M : PublicMechanism (Fin 2)}
    (hg : IsDecisionRule publicUniform M.q) (hA : M.toDirect.IsAdmissible publicUniform) :
    IsProfitMaximizing publicUniform c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q publicUniform i) (Set.Icc 0 1)) ∧
      (∀ᵐ θ ∂prior publicUniform, M.q θ = if 1 + c / 2 < θ 0 + θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, M.toDirect.T publicUniform i x =
        x * M.toDirect.Q publicUniform i x -
          ∫ z in (0 : ℝ)..x, M.toDirect.Q publicUniform i z := by
  refine (proposition_3_9 publicUniform_regular hg hA).trans
    (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  constructor
  · intro h
    filter_upwards [h, ae_isProfile publicUniform] with θ h5 h6
    rw [h5, profitRule_publicUniform c h6]
  · intro h
    filter_upwards [h, ae_isProfile publicUniform] with θ h5 h6
    rw [h5, profitRule_publicUniform c h6]

/-- The existence part of Proposition 3.11. -/
theorem proposition_3_11_exists (c : ℝ) : ∃ M : PublicMechanism (Fin 2),
    IsProfitMaximizing publicUniform c M ∧
      ∀ θ, IsProfile publicUniform θ → M.q θ = if 1 + c / 2 < θ 0 + θ 1 then 1 else 0 := by
  obtain ⟨M, h1, -, h2, -⟩ := proposition_3_9_exists publicUniform_regular c
  exact ⟨M, h2, fun θ hθ => by rw [h1, profitRule_publicUniform c hθ]⟩

/-- **Figure 3.2** (Börgers, pp. 61-63). For `0 < c < 2` the first best threshold `c`, the second
best threshold `s` and the profit maximising threshold `1 + c/2` satisfy `c < s < 1 + c/2`. The
inefficiency of the second best is small near `c = 0`, because `s² ≤ 3 c`, and near `c = 2`, where
`s - c = (2 - c)/4`. At `c = 0` the thresholds are `0`, `0` and `1`, at `c = 2` all are `2`. -/
theorem figure_3_2 :
    (∀ c s, 0 < c → c < 2 → IsUtilitarianThreshold c s →
      c < s ∧ s < 1 + c / 2 ∧ (c < 2 / 3 → s ^ 2 ≤ 3 * c) ∧ (2 / 3 ≤ c → s - c = (2 - c) / 4)) ∧
    (∀ s, IsUtilitarianThreshold 0 s ↔ s = 0) ∧ (∀ s, IsUtilitarianThreshold 2 s ↔ s = 2) ∧
    (1 : ℝ) + 0 / 2 = 1 ∧ (1 : ℝ) + 2 / 2 = 2 := by
  refine ⟨fun c s hc hc2 hs => ?_, fun s => ?_, fun s => ?_, by norm_num, by norm_num⟩
  · obtain ⟨h1, h2, -⟩ := utilitarianThreshold_mem hc hc2 hs
    refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
    · rcases hs with ⟨-, h3, h4⟩ | ⟨h3, -⟩
      · have h5 : 0 ≤ s ^ 2 * (1 - s) := mul_nonneg (sq_nonneg s) (by linarith [h3.2])
        have h6 : 0 ≤ s ^ 2 * c := mul_nonneg (sq_nonneg s) hc.le
        nlinarith
      · linarith
    · rcases hs with ⟨h3, -⟩ | ⟨-, h3⟩ <;> linarith
  · have h0 : IsUtilitarianThreshold 0 0 := Or.inl ⟨by norm_num, by norm_num, by norm_num⟩
    exact ⟨fun h => (utilitarianThreshold_unique le_rfl).unique h h0, fun h => h ▸ h0⟩
  · constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · norm_num at h
      · rw [h]; norm_num
    · rintro rfl
      exact Or.inr ⟨by norm_num, by norm_num⟩

/-- **Figure 3.2, limits**: along costs `c → 0`, or `c → 2`, in `(0, 2)` the difference between the
second best and the first best threshold tends to zero. -/
theorem figure_3_2_limits {s : ℝ → ℝ}
    (hs : ∀ c ∈ Set.Ioo (0 : ℝ) 2, IsUtilitarianThreshold c (s c)) :
    Tendsto (fun c => s c - c) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun c => s c - c) (𝓝[<] 2) (𝓝 0) := by
  constructor
  · have h1 : Tendsto (fun c : ℝ => √(3 * c)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun c : ℝ => √(3 * c) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with c hc
      linarith [(figure_3_2.1 c _ hc.1 hc.2 (hs c hc)).1]
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 / 3 by norm_num)] with c hc
      have h2 := figure_3_2.1 c _ hc.1 (by linarith [hc.2]) (hs c ⟨hc.1, by linarith [hc.2]⟩)
      have h3 := Real.le_sqrt_of_sq_le (h2.2.2.1 hc.2)
      linarith [hc.1]
  · have h1 : Tendsto (fun c : ℝ => (2 - c) / 4) (𝓝[<] 2) (𝓝 0) := by
      have : Continuous fun c : ℝ => (2 - c) / 4 := by fun_prop
      have h := (this.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Set.Iio 2))
      simpa using h
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 2 by norm_num)] with c hc
    have h2 := figure_3_2.1 c _ (by linarith [hc.1]) hc.2 (hs c ⟨by linarith [hc.1], hc.2⟩)
    exact (h2.2.2.2 hc.1.le).symm

/-! ### The printed Kuhn-Tucker conditions -/

/-- **(3.31), (3.32) are wrong as printed** (Börgers, p. 55). In Example 3.3 with `c = 1` the rule
(3.34) for `λ = 1`, with threshold `4/3`, maximises the Lagrange function (3.31), satisfies (3.30)
with strict inequality, and satisfies "`λ = 0` only if (3.32)"; but it does not maximise (3.26)
subject to (3.30). -/
theorem claim_3_3_kkt_printed_false : ∃ g : (Fin 2 → ℝ) → ℝ, ∃ l : ℝ,
    IsDecisionRule publicUniform g ∧ 0 ≤ l ∧
    (∀ g', IsUnitRule (prior publicUniform) g' →
      ∫ θ, g' θ * socialSurplus 1 θ ∂prior publicUniform +
          l * ∫ θ, g' θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform ≤
        ∫ θ, g θ * socialSurplus 1 θ ∂prior publicUniform +
          l * ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform) ∧
    (l = 0 → 0 < ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform) ∧
    0 < ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform ∧
    ¬IsConstrainedMax (prior publicUniform) (socialSurplus 1) (virtualSurplus publicUniform 1)
      g := by
  set g := secondBestRule publicUniform 1 1
  have hg := (secondBestRule_isDecisionRule publicUniform 1 1).1
  have hpos : 0 < ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform := by
    have h1 : ∫ θ, g θ * virtualSurplus publicUniform 1 θ ∂prior publicUniform =
        exampleSurplus 1 (4 / 3) := by
      rw [← equation_3_40 1 (by norm_num) (by norm_num)]
      refine integral_congr_ae ?_
      filter_upwards [ae_isProfile publicUniform] with θ hθ
      have h2 := equation_3_37 1 (l := 1) zero_le_one hθ
      have h3 : (1 + 1 : ℝ) / (1 + 2 * 1) * 1 + 1 / (1 + 2 * 1) * 2 = 4 / 3 := by norm_num
      rw [h3] at h2
      rw [← h2]
    rw [h1, exampleSurplus_high 1 (by norm_num)]
    norm_num
  refine ⟨g, 1, hg, zero_le_one, fun g' hg' => ?_, fun h => absurd h one_ne_zero, hpos,
    fun h => ?_⟩
  · have := (lagrangeRule_max (measurable_socialSurplus 1)
      (measurable_virtualSurplus publicUniform 1) (integrable_socialSurplus publicUniform 1)
      (integrable_virtualSurplus publicUniform 1) 1 hg').1
    rwa [← secondBestRule_eq publicUniform 1 zero_le_one] at this
  · obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier (D := publicUniform) (c := 1)
      (by rw [publicUniform_sums.1]; norm_num) (by rw [publicUniform_sums.2]; norm_num)
      publicUniform_regular
    have hr := (secondBestRule_isDecisionRule publicUniform 1 l).1.isUnitRule
    have h1 := h.2.2 _ hr hbind.ge
    rw [secondBestRule_eq publicUniform 1 hl.le] at h1 hbind
    obtain ⟨h2, h3⟩ := lagrangeRule_optimal (measurable_socialSurplus 1)
      (measurable_virtualSurplus publicUniform 1) (integrable_socialSurplus publicUniform 1)
      (integrable_virtualSurplus publicUniform 1) hl hbind h.1 h.2.1
    refine hpos.ne' ?_
    rw [← hbind]
    refine integral_congr_ae ?_
    filter_upwards [h3 (le_antisymm h2 h1), lagrange_ne publicUniform_regular 1 hl.le]
      with θ h4 h5
    rw [h4 h5]

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payments and indirect mechanisms for the public good example

Börgers, *An Introduction to the Theory of Mechanism Design*, the public goods parts of Problems (c)
and (d) of Section 3.6 (p. 75). The environment is that of Example 3.3: two agents with types
uniform on `[0, 1]`, and the cost `0 < c < 2`.

* `problem_3_c_public`: for every cost, explicit payments that add up to the cost at every type
  vector and make the rule of Proposition 3.10 second best:
  `t_i(θ) = c q(θ)/2 + a(θ_i) - a(θ_j)` with `a = T - c Q/2`.
* `problem_3_c_public_high`: for `c ≥ 2/3` there are simpler ones: if the good is produced, agent
  `i` pays `c/2 + (θ_i - θ_j)/3`; otherwise nobody pays anything.
* `problem_3_d_public_welfare`: for `c ≥ 2/3` the second best is an equilibrium outcome of a simple
  game, the contribution game. Both agents announce a contribution, the good is produced if the
  contributions exceed the cost, and the excess is returned in equal parts. In equilibrium type
  `θ_i` announces `(2/3) θ_i + c/4 - 1/6`.
* `problem_3_d_public_profit`: for every `c` the profit maximum is an equilibrium outcome of the
  subscription game. Both agents pledge an amount; the pledges are collected, and the good is
  produced, only if their sum exceeds the target `1/2 + (3/4) c`. In equilibrium type `θ_i` pledges
  `θ_i/2 + c/4`.

For `c < 2/3` the equilibrium strategies of the contribution game found here do not apply, and no
simple game for the second best is given.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 uniform01_integral)

/-! ### Integrals over the other agent's type -/

/-- The expectation of a function of one agent's type in the example. -/
theorem publicUniform_expect (j : Fin 2) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ y, F (y j) ∂prior publicUniform = ∫ x in (0 : ℝ)..1, F x := by
  have h := integral_map (μ := prior publicUniform) (measurable_pi_apply j).aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [(measurePreserving_type publicUniform j).map_eq] at h
  rw [← h, ← uniform01_integral]
  rfl

theorem update_other (y : Fin 2 → ℝ) (i : Fin 2) (z : ℝ) :
    Function.update y i z (1 - i) = y (1 - i) := by
  refine Function.update_of_ne ?_ _ _
  fin_cases i <;> decide

theorem sum_eq_own_other (θ : Fin 2 → ℝ) (i : Fin 2) : θ 0 + θ 1 = θ i + θ (1 - i) := by
  fin_cases i
  · rfl
  · exact add_comm _ _

/-- The integral over `[0, 1]` of a linear function that is cut off below `a`. -/
theorem integral_cut (a A B : ℝ) :
    (1 ≤ a → ∫ x in (0 : ℝ)..1, (if a < x then A + B * x else 0) = 0) ∧
    (0 ≤ a → a ≤ 1 → ∫ x in (0 : ℝ)..1, (if a < x then A + B * x else 0) =
      A * (1 - a) + B * (1 - a ^ 2) / 2) ∧
    (a ≤ 0 → ∫ x in (0 : ℝ)..1, (if a < x then A + B * x else 0) = A + B / 2) := by
  have h1 : ∀ {u v : ℝ}, u ≤ v → a ≤ u → Set.EqOn
      (fun x => if a < x then A + B * x else 0) (fun x => A + B * x + 0 * x ^ 2)
      (Set.uIoc u v) := fun {u v} huv hau x hx => by
    rw [Set.uIoc_of_le huv] at hx
    simp [hau.trans_lt hx.1]
  have h2 : ∀ {u v : ℝ}, u ≤ v → v ≤ a → Set.EqOn
      (fun x => if a < x then A + B * x else 0) (fun x => 0 + 0 * x + 0 * x ^ 2)
      (Set.uIoc u v) := fun {u v} huv hva x hx => by
    rw [Set.uIoc_of_le huv] at hx
    simp [(hx.2.trans hva).not_gt]
  have e1 : ∀ {u v : ℝ}, u ≤ v → a ≤ u → ∫ x in u..v, (if a < x then A + B * x else 0) =
      A * (v - u) + B * (v ^ 2 - u ^ 2) / 2 := fun {u v} huv hau => by
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => h1 huv hau hx),
      integral_quadratic]
    ring
  have e2 : ∀ {u v : ℝ}, u ≤ v → v ≤ a → ∫ x in u..v, (if a < x then A + B * x else 0) = 0 :=
    fun {u v} huv hva => by
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => h2 huv hva hx),
        integral_quadratic]
      ring
  have hc : Continuous fun x : ℝ => A + B * x + 0 * x ^ 2 := by fun_prop
  have hc' : Continuous fun x : ℝ => (0 : ℝ) + 0 * x + 0 * x ^ 2 := by fun_prop
  refine ⟨fun h => e2 zero_le_one h, fun h h' => ?_, fun h => ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
      ((hc'.intervalIntegrable _ _).congr fun x hx => (h2 h le_rfl hx).symm)
      ((hc.intervalIntegrable _ _).congr fun x hx => (h1 h' le_rfl hx).symm), e2 h le_rfl,
      e1 h' le_rfl]
    ring
  · rw [e1 zero_le_one h]; ring

/-- The interim payments `T(x) = x Q(x) - ∫_0^x Q` for the threshold `s`: `min(x, s)² / 2` if
`s ≤ 1`, and `(x² - (s - 1)²) / 2` for `x ≥ s - 1`, zero below, if `s > 1`. -/
noncomputable def thresholdPayment (s x : ℝ) : ℝ :=
  if s ≤ 1 then min x s ^ 2 / 2 else if x ≤ s - 1 then 0 else (x ^ 2 - (s - 1) ^ 2) / 2

theorem thresholdPayment_eq {s x : ℝ} (h0 : 0 ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * thresholdProb s x - ∫ z in (0 : ℝ)..x, thresholdProb s z = thresholdPayment s x := by
  have hc := continuous_thresholdProb s
  have low : ∀ {u v : ℝ}, u ≤ v → s - 1 ≤ u → v ≤ s → ∫ z in u..v, thresholdProb s z =
      (1 - s) * (v - u) + (v ^ 2 - u ^ 2) / 2 := fun {u v} huv hu hv => by
    rw [intervalIntegral.integral_congr (g := fun z => (1 - s) + 1 * z + 0 * z ^ 2),
      integral_quadratic]
    · ring
    · intro z hz
      rw [Set.uIcc_of_le huv] at hz
      simp only [thresholdProb]
      rw [min_eq_right (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
      ring
  have one : ∀ {u v : ℝ}, u ≤ v → s ≤ u → ∫ z in u..v, thresholdProb s z = v - u :=
    fun {u v} huv hu => by
      rw [intervalIntegral.integral_congr (g := fun z => 1 + 0 * z + 0 * z ^ 2),
        integral_quadratic]
      · ring
      · intro z hz
        rw [Set.uIcc_of_le huv] at hz
        simp only [thresholdProb]
        rw [min_eq_left (by linarith [hz.1]), max_eq_right zero_le_one]
        ring
  have zero : ∀ {u v : ℝ}, u ≤ v → v ≤ s - 1 → ∫ z in u..v, thresholdProb s z = 0 :=
    fun {u v} huv hv => by
      rw [intervalIntegral.integral_congr (g := fun z => 0 + 0 * z + 0 * z ^ 2),
        integral_quadratic]
      · ring
      · intro z hz
        rw [Set.uIcc_of_le huv] at hz
        simp only [thresholdProb]
        rw [max_eq_left (min_le_of_right_le (by linarith [hz.2]))]
        ring
  obtain ⟨hx0, hx1⟩ := hx
  rw [thresholdPayment]
  split_ifs with h1 h2
  · rcases le_total x s with h | h
    · rw [low hx0 (by linarith) h, thresholdProb, min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_left h]
      ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), low h0 (by linarith) le_rfl,
        one h le_rfl, thresholdProb, min_eq_left (by linarith), max_eq_right zero_le_one,
        min_eq_right h]
      ring
  · rw [zero hx0 h2, thresholdProb, max_eq_left (min_le_of_right_le (by linarith))]
    ring
  · have h1 := not_le.1 h1
    have h2 := not_le.1 h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - 1)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), zero (by linarith) le_rfl,
      low h2.le le_rfl (by linarith), thresholdProb, min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

theorem measurable_thresholdPayment (s : ℝ) : Measurable (thresholdPayment s) := by
  unfold thresholdPayment
  split_ifs with h
  · fun_prop
  · exact Measurable.ite measurableSet_Iic measurable_const (by fun_prop)

theorem thresholdPayment_mem {s x : ℝ} (h0 : 0 ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    thresholdPayment s x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  rw [thresholdPayment]
  split_ifs with h1 h2
  · have h3 : 0 ≤ min x s := le_min hx0 h0
    have h4 : min x s ≤ 1 := (min_le_left _ _).trans hx1
    constructor
    · positivity
    · nlinarith
  · exact ⟨le_rfl, zero_le_one⟩
  · have h1 := not_le.1 h1
    have h2 := not_le.1 h2
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (s - 1)]

/-- `2 E[T] = R(s)`. -/
theorem integral_thresholdPayment {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    2 * ∫ x in (0 : ℝ)..1, thresholdPayment s x = exampleRevenue s := by
  have cont : ∀ A B C : ℝ, Continuous fun x : ℝ => A + B * x + C * x ^ 2 := fun A B C => by
    fun_prop
  by_cases h1 : s ≤ 1
  · have e1 : Set.EqOn (thresholdPayment s) (fun x => 0 + 0 * x + 1 / 2 * x ^ 2)
        (Set.uIoc 0 s) := fun x hx => by
      rw [Set.uIoc_of_le h0] at hx
      simp only [thresholdPayment, h1, ↓reduceIte, min_eq_left hx.2]; ring
    have e2 : Set.EqOn (thresholdPayment s) (fun x => s ^ 2 / 2 + 0 * x + 0 * x ^ 2)
        (Set.uIoc s 1) := fun x hx => by
      rw [Set.uIoc_of_le h1] at hx
      simp only [thresholdPayment, h1, ↓reduceIte, min_eq_right hx.1.le]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e1 hx).symm)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e2 hx).symm),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e1 hx),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e2 hx),
      integral_quadratic, integral_quadratic]
    simp only [exampleRevenue, h1, ↓reduceIte]
    ring
  · have h1' := not_le.1 h1
    have e1 : Set.EqOn (thresholdPayment s) (fun x => 0 + 0 * x + 0 * x ^ 2)
        (Set.uIoc 0 (s - 1)) := fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      simp only [thresholdPayment, h1, ↓reduceIte, hx.2]; ring
    have e2 : Set.EqOn (thresholdPayment s)
        (fun x => -(s - 1) ^ 2 / 2 + 0 * x + 1 / 2 * x ^ 2) (Set.uIoc (s - 1) 1) :=
      fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        simp only [thresholdPayment, h1, ↓reduceIte, not_le.2 hx.1]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - 1)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e1 hx).symm)
      (((cont _ _ _).intervalIntegrable _ _).congr fun x hx => (e2 hx).symm),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e1 hx),
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => e2 hx),
      integral_quadratic, integral_quadratic]
    simp only [exampleRevenue, h1, ↓reduceIte]
    ring

/-- A mechanism with the threshold rule is second best, or profit maximising, as soon as its
interim payments are `thresholdPayment s`. -/
theorem threshold_payment_formula {M : PublicMechanism (Fin 2)} {s : ℝ} (h0 : 0 ≤ s)
    (hq : M.q = thresholdRule s) (hT : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      M.toDirect.T publicUniform i x = thresholdPayment s x) :
    (∀ i, MonotoneOn (M.toDirect.Q publicUniform i) (Set.Icc 0 1)) ∧
    (∀ᵐ θ ∂prior publicUniform, M.q θ = if s < θ 0 + θ 1 then 1 else 0) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, M.toDirect.T publicUniform i x =
        x * M.toDirect.Q publicUniform i x -
          ∫ z in (0 : ℝ)..x, M.toDirect.Q publicUniform i z := by
  have hQ : ∀ i z, M.toDirect.Q publicUniform i z = thresholdProb s z := fun i z => by
    rw [← thresholdRule_interim s i z, ← hq]; rfl
  refine ⟨fun i => ?_, Eventually.of_forall fun θ => by rw [hq, thresholdRule_apply],
    fun i x hx => ?_⟩
  · have := thresholdRule_monotone s i
    rw [← hq] at this
    exact this
  · simp only [hQ]
    rw [hT i x hx, thresholdPayment_eq h0 hx]

/-! ### Problem (c) -/

/-- The function `a = T - (c/2) Q` in the payments of `secondBestPayments`. -/
noncomputable def paymentShift (c s x : ℝ) : ℝ :=
  thresholdPayment s x - c / 2 * thresholdProb s x

/-- Payments for the threshold rule (Problem (c)): the cost is shared equally, and agent `i` pays
`a(θ_i)` to the other agent and receives `a(θ_j)` from her. -/
noncomputable def secondBestPayments (c s : ℝ) : PublicMechanism (Fin 2) where
  q := thresholdRule s
  t θ i := c / 2 * thresholdRule s θ + (paymentShift c s (θ i) - paymentShift c s (θ (1 - i)))

/-- **Problem (c), public good** (Börgers, p. 75). For `0 < c < 2` and the threshold `s` of
Proposition 3.10, the payments `t_i(θ) = c q(θ)/2 + a(θ_i) - a(θ_j)`, where
`a(x) = T(x) - (c/2) Q(x)`, `Q(x) = min(1, 1 - s + x)⁺` and `T = thresholdPayment s`, make the
second best rule incentive compatible, individually rational and ex post budget balanced: their sum
is `c q(θ)` at every `θ`. -/
theorem problem_3_c_public {c s : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hs : IsUtilitarianThreshold c s) :
    IsSecondBest publicUniform c (secondBestPayments c s) ∧
      IsExPostBalanced publicUniform (secondBestPayments c s).toDirect
        (fun θ => c * (secondBestPayments c s).q θ) ∧
      ∀ θ, ∑ i, (secondBestPayments c s).t θ i = c * (secondBestPayments c s).q θ := by
  obtain ⟨h1, h2, h3⟩ := utilitarianThreshold_mem hc hc2 hs
  have h0 : 0 ≤ s := by linarith
  have hs2 : s ≤ 2 := by linarith
  have := isProbabilityMeasure_prior publicUniform
  have hr := thresholdRule_facts s
  have ham : Measurable (paymentShift c s) := (measurable_thresholdPayment s).sub
    ((continuous_thresholdProb s).measurable.const_mul _)
  have hP : ∀ x, thresholdProb s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hab : ∀ x ∈ Set.Icc (0 : ℝ) 1, |paymentShift c s x| ≤ 1 + c / 2 := fun x hx => by
    have h4 := thresholdPayment_mem h0 hx
    have h5 := hP x
    rw [abs_le, paymentShift]
    constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2]
  have hsum : ∀ θ, ∑ i, (secondBestPayments c s).t θ i = c * (secondBestPayments c s).q θ :=
    fun θ => by
      have e0 : (1 : Fin 2) - 0 = 1 := by decide
      have e1 : (1 : Fin 2) - 1 = 0 := by decide
      simp only [secondBestPayments, Fin.sum_univ_two, e0, e1]
      ring
  have hA : (secondBestPayments c s).toDirect.IsAdmissible publicUniform := by
    refine admissible_of_bounded hr.1.isAdmissibleRule (fun i => ?_) fun i => ?_
    · exact (hr.1.measurable.const_mul _).add ((ham.comp (measurable_pi_apply i)).sub
        (ham.comp (measurable_pi_apply (1 - i))))
    · refine ⟨c / 2 * 1 + ((1 + c / 2) + (1 + c / 2)), fun θ hθ => ?_⟩
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans
        (add_le_add (hab _ (hθ i)) (hab _ (hθ (1 - i))))))
      have h4 := hr.1.mem_Icc θ hθ
      rw [abs_mul, abs_of_pos (by linarith : 0 < c / 2), abs_of_nonneg h4.1]
      exact mul_le_mul_of_nonneg_left h4.2 (by linarith)
  have hai : ∀ j : Fin 2, Integrable (fun y : Fin 2 → ℝ => paymentShift c s (y j))
      (prior publicUniform) := fun j => by
    refine Integrable.of_bound (ham.comp (measurable_pi_apply j)).aestronglyMeasurable
      (1 + c / 2) ?_
    filter_upwards [ae_isProfile publicUniform] with θ hθ using hab _ (hθ j)
  have hEa : ∀ j : Fin 2, ∫ y, paymentShift c s (y j) ∂prior publicUniform = 0 := fun j => by
    have ii : ∀ {f : ℝ → ℝ}, Measurable f → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntervalIntegrable f volume 0 1 := fun {f} hf hb => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      have := hb x (Set.Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
    have i1 := ii (measurable_thresholdPayment s) fun x hx => thresholdPayment_mem h0 hx
    have i2 := ii (continuous_thresholdProb s).measurable fun x _ => hP x
    rw [publicUniform_expect j ham]
    simp only [paymentShift]
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul]
    have h4 := integral_thresholdPayment h0 hs2
    have h5 := equation_3_38 c h0 hs2
    rw [integral_const_mul, thresholdRule_prob] at h5
    simp only [zero_mul, add_zero, one_mul] at h5
    simp only [exampleSurplus] at h3
    linarith
  refine ⟨(proposition_3_10 hc hc2 hs hr.1 hA).2 (threshold_payment_formula h0 rfl ?_),
    fun θ _ => (hsum θ).ge, hsum⟩
  intro i x hx
  have hx' : x ∈ Set.Icc (publicUniform i).lo (publicUniform i).hi := hx
  have e : ∀ y : Fin 2 → ℝ, (secondBestPayments c s).toDirect.t (Function.update y i x) i =
      c / 2 * thresholdRule s (Function.update y i x) +
        (paymentShift c s x - paymentShift c s (y (1 - i))) := fun y => by
    simp only [secondBestPayments, PublicMechanism.toDirect, Function.update_self, update_other]
  have i1 := (hr.1.isAdmissibleRule.integrable_interim hx').const_mul (c / 2)
  have hQ : ∫ y, thresholdRule s (Function.update y i x) ∂prior publicUniform =
      thresholdProb s x := thresholdRule_interim s i x
  simp only [DirectMechanism.T, e]
  have i2 : Integrable (fun y : Fin 2 → ℝ => paymentShift c s x - paymentShift c s (y (1 - i)))
      (prior publicUniform) := (integrable_const _).sub (hai (1 - i))
  rw [integral_add i1 i2, integral_const_mul, hQ,
    integral_sub (integrable_const _) (hai (1 - i)), hEa]
  simp [paymentShift]

/-! ### Problem (d): simple games -/

/-- A symmetric game with two agents who announce a number each: `q x x'` is the decision after the
announcements `x` of an agent and `x'` of the other one, `t x x'` the payment of the first. Type
`θ` who announces `x` against the strategy `β` of the other agent gets this expected utility. -/
noncomputable def biddingPayoff (q t : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (θ * q x (β y) - t x (β y))

/-- `β` is a symmetric Bayesian Nash equilibrium of the game: no type can gain by announcing any
other real number. -/
def IsBiddingEquilibrium (q t : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, biddingPayoff q t β θ x ≤ biddingPayoff q t β θ (β θ)

/-- The outcome of the strategies `β`, as a direct mechanism. -/
def biddingOutcome (q t : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : PublicMechanism (Fin 2) where
  q θ := q (β (θ 0)) (β (θ 1))
  t θ i := t (β (θ i)) (β (θ (1 - i)))

/-- The good is produced iff the announcements add up to more than `K`. -/
noncomputable def targetDecision (K x x' : ℝ) : ℝ := if K < x + x' then 1 else 0

/-- The subscription game with target `K`: the pledges are collected only if the good is
produced. -/
noncomputable def subscriptionPayment (K x x' : ℝ) : ℝ := if K < x + x' then x else 0

/-- The contribution game: if the good is produced, the excess of the contributions over the cost
`c` is returned in equal parts. -/
noncomputable def contributionPayment (c x x' : ℝ) : ℝ :=
  if c < x + x' then x - (x + x' - c) / 2 else 0

/-- In the subscription game with target `1/2 + (3/4) c` the strategies `θ/2 + c/4` are an
equilibrium. -/
theorem subscription_equilibrium {c : ℝ} (hc : 0 ≤ c) :
    IsBiddingEquilibrium (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) fun θ => θ / 2 + c / 4 := by
  intro θ hθ x
  have e : ∀ x, biddingPayoff (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) (fun θ => θ / 2 + c / 4) θ x =
      ∫ y in (0 : ℝ)..1, (if 1 + c - 2 * x < y then (θ - x) + 0 * y else 0) := fun x => by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [targetDecision, subscriptionPayment]
    by_cases h : 1 + c - 2 * x < y
    · have h' : 1 / 2 + 3 / 4 * c < x + (y / 2 + c / 4) := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬1 / 2 + 3 / 4 * c < x + (y / 2 + c / 4) := fun h'' => h (by linarith)
      simp only [h, h', ↓reduceIte]; ring
  rw [e, e]
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hown : 0 ≤ ∫ y in (0 : ℝ)..1,
      (if 1 + c - 2 * (θ / 2 + c / 4) < y then (θ - (θ / 2 + c / 4)) + 0 * y else 0) ∧
      (θ - c / 2) ^ 2 / 2 * (if c / 2 ≤ θ then 1 else 0) ≤ ∫ y in (0 : ℝ)..1,
      (if 1 + c - 2 * (θ / 2 + c / 4) < y then (θ - (θ / 2 + c / 4)) + 0 * y else 0) := by
    split_ifs with h
    · rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith)]
      have e : (θ - (θ / 2 + c / 4)) * (1 - (1 + c - 2 * (θ / 2 + c / 4))) +
          0 * (1 - (1 + c - 2 * (θ / 2 + c / 4)) ^ 2) / 2 = (θ - c / 2) ^ 2 / 2 := by ring
      rw [e, mul_one]
      exact ⟨by positivity, le_rfl⟩
    · rw [(integral_cut _ _ _).1 (by linarith [not_le.1 h])]
      simp
  obtain ⟨h1, h2⟩ := hown
  rcases le_total 1 (1 + c - 2 * x) with h | h
  · rw [(integral_cut _ _ _).1 h]
    exact h1
  have key : (θ - x) * (2 * x - c) ≤ (θ - c / 2) ^ 2 / 2 * (if c / 2 ≤ θ then 1 else 0) := by
    split_ifs with h3
    · nlinarith [sq_nonneg (θ + c / 2 - 2 * x)]
    · rw [mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h3]) (by linarith)
  rcases le_total 0 (1 + c - 2 * x) with h' | h'
  · rw [(integral_cut _ _ _).2.1 h' h]
    refine le_trans (le_of_eq ?_) (key.trans h2)
    ring
  · rw [(integral_cut _ _ _).2.2 h', zero_div, add_zero]
    rcases le_total θ x with h3 | h3
    · exact (sub_nonpos.2 h3).trans h1
    · refine le_trans ?_ (key.trans h2)
      nlinarith

/-- In the contribution game with `2/3 ≤ c ≤ 2` the strategies `(2/3) θ + c/4 - 1/6` are an
equilibrium. -/
theorem contribution_equilibrium {c : ℝ} (hc : 2 / 3 ≤ c) :
    IsBiddingEquilibrium (targetDecision c) (contributionPayment c)
      fun θ => 2 / 3 * θ + c / 4 - 1 / 6 := by
  intro θ hθ x
  have e : ∀ x, biddingPayoff (targetDecision c) (contributionPayment c)
      (fun θ => 2 / 3 * θ + c / 4 - 1 / 6) θ x =
      ∫ y in (0 : ℝ)..1, (if 9 / 8 * c + 1 / 4 - 3 / 2 * x < y then
        (θ - 3 / 8 * c - x / 2 - 1 / 12) + 1 / 3 * y else 0) := fun x => by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [targetDecision, contributionPayment]
    by_cases h : 9 / 8 * c + 1 / 4 - 3 / 2 * x < y
    · have h' : c < x + (2 / 3 * y + c / 4 - 1 / 6) := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬c < x + (2 / 3 * y + c / 4 - 1 / 6) := fun h'' => h (by linarith)
      simp only [h, h', ↓reduceIte]; ring
  rw [e, e]
  obtain ⟨hθ0, hθ1⟩ := hθ
  set d := θ - 3 / 4 * c with hd
  have hθd : θ = d + 3 / 4 * c := by rw [hd]; ring
  -- the cut-off for the equilibrium announcement is `1/2 - d`
  have hown : (d + 1 / 2) ^ 2 / 2 * (if 0 ≤ d + 1 / 2 then 1 else 0) ≤ ∫ y in (0 : ℝ)..1,
      (if 9 / 8 * c + 1 / 4 - 3 / 2 * (2 / 3 * θ + c / 4 - 1 / 6) < y then
        (θ - 3 / 8 * c - (2 / 3 * θ + c / 4 - 1 / 6) / 2 - 1 / 12) + 1 / 3 * y else 0) := by
    split_ifs with h
    · rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith)]
      refine le_of_eq ?_
      rw [hθd]; ring
    · rw [(integral_cut _ _ _).1 (by linarith [not_le.1 h])]
      simp
  refine le_trans ?_ hown
  set a := 9 / 8 * c + 1 / 4 - 3 / 2 * x with ha
  have hxa : x = 3 / 4 * c + 1 / 6 - 2 / 3 * a := by rw [ha]; ring
  rcases le_total 1 a with h | h
  · rw [(integral_cut _ _ _).1 h]
    split_ifs
    · positivity
    · simp
  rcases le_total 0 a with h' | h'
  · rw [(integral_cut _ _ _).2.1 h' h]
    have e1 : (θ - 3 / 8 * c - x / 2 - 1 / 12) * (1 - a) + 1 / 3 * (1 - a ^ 2) / 2 =
        (1 - a) * (d + a / 2) := by rw [hθd, hxa]; ring
    rw [e1]
    split_ifs with h3
    · nlinarith [sq_nonneg (a - (1 / 2 - d))]
    · rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [not_le.1 h3])
  · rw [(integral_cut _ _ _).2.2 h']
    have e1 : θ - 3 / 8 * c - x / 2 - 1 / 12 + 1 / 3 / 2 = d + a / 3 := by
      rw [hθd, hxa]; ring
    rw [e1]
    split_ifs with h3
    · nlinarith [sq_nonneg (d - 1 / 2)]
    · rw [mul_zero]; linarith [not_le.1 h3]

/-- **Problem (d), profit maximisation in Example 3.3** (Börgers, p. 75). For `0 ≤ c < 2` the
subscription game with target `1/2 + (3/4) c` has the equilibrium `θ_i/2 + c/4`, and its outcome is
a profit maximising mechanism. -/
theorem problem_3_d_public_profit {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 2) :
    IsBiddingEquilibrium (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) (fun θ => θ / 2 + c / 4) ∧
    IsProfitMaximizing publicUniform c (biddingOutcome (targetDecision (1 / 2 + 3 / 4 * c))
      (subscriptionPayment (1 / 2 + 3 / 4 * c)) fun θ => θ / 2 + c / 4) := by
  refine ⟨subscription_equilibrium hc, ?_⟩
  set M := biddingOutcome (targetDecision (1 / 2 + 3 / 4 * c))
    (subscriptionPayment (1 / 2 + 3 / 4 * c)) fun θ => θ / 2 + c / 4 with hM
  have hcut : ∀ u v : ℝ, 1 / 2 + 3 / 4 * c < u / 2 + c / 4 + (v / 2 + c / 4) ↔
      1 + c / 2 < u + v := fun u v => by constructor <;> intro h <;> linarith
  have hq : M.q = thresholdRule (1 + c / 2) := by
    funext θ
    rw [thresholdRule_apply]
    simp only [hM, biddingOutcome, targetDecision, hcut]
  have ht : ∀ θ i, M.t θ i = (θ i / 2 + c / 4) * thresholdRule (1 + c / 2) θ := fun θ i => by
    rw [thresholdRule_apply]
    simp only [hM, biddingOutcome, subscriptionPayment, hcut, ← sum_eq_own_other θ i, mul_ite,
      mul_one, mul_zero]
  have hr := (thresholdRule_facts (1 + c / 2)).1
  have hA : M.toDirect.IsAdmissible publicUniform := by
    refine admissible_of_bounded (?_ : IsAdmissibleRule publicUniform fun θ _ => M.q θ)
      (fun i => ?_) fun i => ⟨(1 / 2 + c / 4) * 1, fun θ hθ => ?_⟩
    · rw [hq]; exact hr.isAdmissibleRule
    · simp only [PublicMechanism.toDirect, ht]
      exact (((measurable_pi_apply i).div_const 2).add_const _).mul hr.measurable
    · simp only [PublicMechanism.toDirect, ht]
      have h1 := hr.mem_Icc θ hθ
      have h2 : θ i ∈ Set.Icc (0 : ℝ) 1 := hθ i
      have h3 : 0 ≤ θ i / 2 + c / 4 := by linarith [h2.1]
      rw [abs_of_nonneg (mul_nonneg h3 h1.1)]
      exact mul_le_mul (by linarith [h2.2]) h1.2 h1.1 (by linarith)
  refine (proposition_3_11 c (hq ▸ hr) hA).2 (threshold_payment_formula (by linarith) hq ?_)
  intro i x hx
  have hQ : ∫ y, thresholdRule (1 + c / 2) (Function.update y i x) ∂prior publicUniform =
      thresholdProb (1 + c / 2) x := thresholdRule_interim _ i x
  simp only [DirectMechanism.T, PublicMechanism.toDirect, ht, Function.update_self]
  rw [integral_const_mul, hQ, thresholdPayment, thresholdProb]
  obtain ⟨hx0, hx1⟩ := hx
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [zero_div, add_zero, le_refl, ↓reduceIte, min_eq_left hx1]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have h1 : ¬1 + c / 2 ≤ 1 := by linarith
    simp only [h1, ↓reduceIte]
    split_ifs with h2
    · rw [max_eq_left (min_le_of_right_le (by linarith)), mul_zero]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith [not_le.1 h2])]
      ring

/-- The outcome of the contribution game: the threshold `1/2 + (3/4) c`, and the payments
`c/2 + (θ_i - θ_j)/3` if the good is produced. -/
theorem contribution_outcome (c : ℝ) :
    (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).q = thresholdRule (1 / 2 + 3 / 4 * c) ∧
      ∀ θ i, (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).t θ i =
          if 1 / 2 + 3 / 4 * c < θ 0 + θ 1 then c / 2 + (θ i - θ (1 - i)) / 3 else 0 := by
  have hcut : ∀ u v : ℝ, c < 2 / 3 * u + c / 4 - 1 / 6 + (2 / 3 * v + c / 4 - 1 / 6) ↔
      1 / 2 + 3 / 4 * c < u + v := fun u v => by constructor <;> intro h <;> linarith
  constructor
  · funext θ
    rw [thresholdRule_apply]
    simp only [biddingOutcome, targetDecision, hcut]
  · intro θ i
    simp only [biddingOutcome, contributionPayment, hcut, ← sum_eq_own_other θ i]
    split_ifs
    · ring
    · rfl

/-- **Problem (d), welfare maximisation in Example 3.3** (Börgers, p. 75). For `2/3 ≤ c < 2` the
contribution game has the equilibrium `(2/3) θ_i + c/4 - 1/6`, its outcome is a second best
mechanism, and the payments are equal to the cost whatever the types are. -/
theorem problem_3_d_public_welfare {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2) :
    IsBiddingEquilibrium (targetDecision c) (contributionPayment c)
      (fun θ => 2 / 3 * θ + c / 4 - 1 / 6) ∧
    IsSecondBest publicUniform c (biddingOutcome (targetDecision c) (contributionPayment c)
      fun θ => 2 / 3 * θ + c / 4 - 1 / 6) ∧
    ∀ θ, ∑ i, (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).t θ i =
      c * (biddingOutcome (targetDecision c) (contributionPayment c)
        fun θ => 2 / 3 * θ + c / 4 - 1 / 6).q θ := by
  refine ⟨contribution_equilibrium hc, ?_⟩
  obtain ⟨hq, ht⟩ := contribution_outcome c
  set M := biddingOutcome (targetDecision c) (contributionPayment c)
    fun θ => 2 / 3 * θ + c / 4 - 1 / 6
  have hs : IsUtilitarianThreshold c (1 / 2 + 3 / 4 * c) := Or.inr ⟨hc, rfl⟩
  have hr := (thresholdRule_facts (1 / 2 + 3 / 4 * c)).1
  constructor
  swap
  · intro θ
    have e0 : (1 : Fin 2) - 0 = 1 := by decide
    have e1 : (1 : Fin 2) - 1 = 0 := by decide
    rw [hq, thresholdRule_apply, Fin.sum_univ_two, ht, ht, e0, e1]
    split_ifs <;> ring
  have ht' : ∀ θ i, M.t θ i =
      thresholdRule (1 / 2 + 3 / 4 * c) θ * (c / 2 + (θ i - θ (1 - i)) / 3) := fun θ i => by
    rw [ht, thresholdRule_apply, ite_mul, one_mul, zero_mul]
  have hA : M.toDirect.IsAdmissible publicUniform := by
    refine admissible_of_bounded (?_ : IsAdmissibleRule publicUniform fun θ _ => M.q θ)
      (fun i => ?_) fun i => ⟨1 * (c / 2 + 1 / 3), fun θ hθ => ?_⟩
    · rw [hq]; exact hr.isAdmissibleRule
    · simp only [PublicMechanism.toDirect, ht']
      exact hr.measurable.mul ((((measurable_pi_apply i).sub
        (measurable_pi_apply (1 - i))).div_const 3).const_add _)
    · simp only [PublicMechanism.toDirect, ht']
      have h1 := hr.mem_Icc θ hθ
      have h2 : θ i ∈ Set.Icc (0 : ℝ) 1 := hθ i
      have h3 : θ (1 - i) ∈ Set.Icc (0 : ℝ) 1 := hθ (1 - i)
      rw [abs_mul, abs_of_nonneg h1.1]
      refine mul_le_mul h1.2 ?_ (abs_nonneg _) zero_le_one
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  refine (proposition_3_10 (by linarith) hc2 hs (hq ▸ hr) hA).2
    (threshold_payment_formula (by linarith) hq ?_)
  intro i x hx
  have hF : ∀ y : Fin 2 → ℝ, M.toDirect.t (Function.update y i x) i =
      (fun v => if 1 / 2 + 3 / 4 * c - x < v then (c / 2 + x / 3) + -(1 / 3) * v else 0)
        (y (1 - i)) := fun y => by
    simp only [PublicMechanism.toDirect, ht]
    rw [sum_eq_own_other _ i, Function.update_self, update_other]
    by_cases h : 1 / 2 + 3 / 4 * c - x < y (1 - i)
    · have h' : 1 / 2 + 3 / 4 * c < x + y (1 - i) := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬1 / 2 + 3 / 4 * c < x + y (1 - i) := fun h'' => h (by linarith)
      simp only [h, h', ↓reduceIte]
  simp only [DirectMechanism.T, hF]
  rw [publicUniform_expect (1 - i) (F := fun v => if 1 / 2 + 3 / 4 * c - x < v then
    (c / 2 + x / 3) + -(1 / 3) * v else 0)
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const), thresholdPayment]
  obtain ⟨hx0, hx1⟩ := hx
  split_ifs with h1 h2
  · have h3 : c = 2 / 3 := by linarith
    subst h3
    rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith), min_eq_left (by linarith)]
    ring
  · exact (integral_cut _ _ _).1 (by linarith)
  · rw [(integral_cut _ _ _).2.1 (by linarith) (by linarith [not_le.1 h2])]
    ring

/-- **Problem (c), public good, `c ≥ 2/3`**: simple payments for case (ii) of Proposition 3.10. If
`θ_1 + θ_2 > 1/2 + (3/4) c`, the good is produced and agent `i` pays `c/2 + (θ_i - θ_j)/3`; if not,
nobody pays. These payments are equal to the cost at every type vector, and the mechanism is second
best. -/
theorem problem_3_c_public_high {c : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2) :
    ∃ M : PublicMechanism (Fin 2), M.q = thresholdRule (1 / 2 + 3 / 4 * c) ∧
      (∀ θ i, M.t θ i =
        if 1 / 2 + 3 / 4 * c < θ 0 + θ 1 then c / 2 + (θ i - θ (1 - i)) / 3 else 0) ∧
      IsSecondBest publicUniform c M ∧ ∀ θ, ∑ i, M.t θ i = c * M.q θ := by
  obtain ⟨-, h1, h2⟩ := problem_3_d_public_welfare hc hc2
  obtain ⟨h3, h4⟩ := contribution_outcome c
  exact ⟨_, h3, h4, h1, h2⟩

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mechanisms for bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.4.1 and 3.4.2 (pp. 63-65)
and the reduction of the designer's problem on pp. 69-70.

* Agent `0` is the seller, agent `1` the buyer; `θ = (θ_S, θ_B)`. The types have positive densities
  on intervals that may differ (`D 0`, `D 1`).
* `TradeMechanism` (Definition 3.9): the trading rule `q`, the seller's receipt `tS` and the buyer's
  payment `tB`. `IsTradeRule` allows random rules `q θ ∈ [0, 1]`; the condition `q θ ∈ {0, 1}` of
  the book is `IsYesNo`. Optimality is proved against the larger class, by rules in the smaller one.
* `QS`, `QB`, `TS`, `TB`, `US`, `UB`: the interim quantities. `IsIC`, `IsIR`: Definitions 3.2,
  3.3 for the two traders; the outside option of the seller is to keep the good.
* `claim_3_4_seller_isIC` ((3.55)), `claim_3_4_buyer_isIC`, `claim_3_4_isIR`,
  `claim_3_4_seller_gain_antitone`.
* `equation_3_58`, `equation_3_59`: the expected transfers; `surplus_eq`: the expected surplus of
  the buyer's payments over the seller's receipts. The number `K` of p. 70 is zero
  (`claim_3_4_K_zero`).
* `claim_3_4_exante_to_expost`, `claim_3_4_surplus_to_expost`: it is enough to look at the expected
  budget.
* `tradeCanonical D g`: the payments (iii) of Proposition 3.13; `claim_3_4_implementable`: a trading
  rule belongs to an incentive compatible, individually rational and balanced mechanism iff `Q_S` is
  decreasing, `Q_B` is increasing, and `0 ≤ E[q (ψ_B(θ_B) - ψ_S(θ_S))]`.

A trade mechanism is a mechanism of Section 3.2 in which the seller gets `-q` and pays `-tS`
(`TradeMechanism.toDirect`), so that the results of that section apply.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

/-! ### Definition 3.9 -/

/-- **Definition 3.9** (Börgers, pp. 63-64). A direct mechanism for bilateral trade at the types
`θ = (θ_S, θ_B)`: the trading rule `q`, the transfer `tS` that the seller receives and the transfer
`tB` that the buyer makes. -/
structure TradeMechanism where
  q : (Fin 2 → ℝ) → ℝ
  tS : (Fin 2 → ℝ) → ℝ
  tB : (Fin 2 → ℝ) → ℝ

/-- A measurable trading rule, possibly random: `g θ` is the probability of trade. -/
structure IsTradeRule (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) : Prop where
  measurable : Measurable g
  mem_Icc : ∀ θ, IsProfile D θ → g θ ∈ Set.Icc (0 : ℝ) 1

/-- The condition `q : Θ → {0, 1}` of Definition 3.9. -/
def IsYesNo (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → g θ = 0 ∨ g θ = 1

/-- The allocation of Section 3.2: the seller gets `-g`, the buyer `g`. -/
def tradeAlloc (g : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun θ => ![-g θ, g θ]

/-- The expectation of `g` conditional on the report `z` of agent `i`. -/
noncomputable def interimMean (D : Fin 2 → TypeDensity) (i : Fin 2) (g : (Fin 2 → ℝ) → ℝ)
    (z : ℝ) : ℝ := ∫ y, g (Function.update y i z) ∂prior D

theorem isProfile_two {D : Fin 2 → TypeDensity} {θ : Fin 2 → ℝ} : IsProfile D θ ↔
    θ 0 ∈ Set.Icc (D 0).lo (D 0).hi ∧ θ 1 ∈ Set.Icc (D 1).lo (D 1).hi := Fin.forall_fin_two

theorem update_zero (y : Fin 2 → ℝ) (z : ℝ) : Function.update y 0 z = ![z, y 1] := by
  funext j; fin_cases j <;> simp

theorem update_one (y : Fin 2 → ℝ) (z : ℝ) : Function.update y 1 z = ![y 0, z] := by
  funext j; fin_cases j <;> simp

theorem measurable_pair_right (z : ℝ) : Measurable fun x : ℝ => (![z, x] : Fin 2 → ℝ) :=
  measurable_pi_iff.2 fun j => by fin_cases j <;> simp [measurable_id']

theorem measurable_pair_left (z : ℝ) : Measurable fun x : ℝ => (![x, z] : Fin 2 → ℝ) :=
  measurable_pi_iff.2 fun j => by fin_cases j <;> simp [measurable_id']

/-- The seller's interim expectation is an integral over the buyer's type. -/
theorem interimMean_zero (D : Fin 2 → TypeDensity) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (z : ℝ) : interimMean D 0 g z = ∫ x, g ![z, x] ∂(D 1).measure := by
  rw [← (measurePreserving_type D 1).map_eq, integral_map (measurable_pi_apply 1).aemeasurable
    (hg.comp (measurable_pair_right z)).aestronglyMeasurable]
  simp only [interimMean, update_zero]

/-- The buyer's interim expectation is an integral over the seller's type. -/
theorem interimMean_one (D : Fin 2 → TypeDensity) {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g)
    (z : ℝ) : interimMean D 1 g z = ∫ x, g ![x, z] ∂(D 0).measure := by
  rw [← (measurePreserving_type D 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
    (hg.comp (measurable_pair_left z)).aestronglyMeasurable]
  simp only [interimMean, update_one]

theorem integrable_id_measure (D : TypeDensity) : Integrable (fun x : ℝ => x) D.measure := by
  have := D.isProbabilityMeasure
  exact Integrable.of_bound continuous_id.aestronglyMeasurable (|D.lo| + |D.hi|)
    ((ae_type_mem D).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)

namespace IsTradeRule

variable {D : Fin 2 → TypeDensity} {g : (Fin 2 → ℝ) → ℝ}

theorem isAdmissibleRule (hg : IsTradeRule D g) : IsAdmissibleRule D (tradeAlloc g) := by
  refine ⟨fun i => ?_, fun i => ⟨1, fun θ hθ => ?_⟩⟩
  · fin_cases i
    · exact hg.measurable.neg
    · exact hg.measurable
  · obtain ⟨h0, h1⟩ := hg.mem_Icc θ hθ
    fin_cases i
    · change |-g θ| ≤ 1
      rwa [abs_neg, abs_of_nonneg h0]
    · change |g θ| ≤ 1
      rwa [abs_of_nonneg h0]

theorem integrable_mul (hg : IsTradeRule D g) {W : (Fin 2 → ℝ) → ℝ} (hW : Integrable W (prior D)) :
    Integrable (fun θ => g θ * W θ) (prior D) := by
  refine hW.bdd_mul (c := 1) hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_isProfile D] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.mem_Icc θ hθ).1]
  exact (hg.mem_Icc θ hθ).2

theorem integrable (hg : IsTradeRule D g) : Integrable g (prior D) := by
  have := isProbabilityMeasure_prior D
  simpa using hg.integrable_mul (integrable_const (1 : ℝ))

theorem interimMean_mem (hg : IsTradeRule D g) (i : Fin 2) {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) : interimMean D i g z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : IsAdmissibleRule D fun θ (_ : Fin 2) => g θ := ⟨fun _ => hg.measurable, fun _ =>
    ⟨1, fun θ hθ => abs_le.2 ⟨by linarith [(hg.mem_Icc θ hθ).1], (hg.mem_Icc θ hθ).2⟩⟩⟩
  exact h.interimAlloc_mem (fun θ hθ => hg.mem_Icc θ hθ) hz

/-- For a function `f` of the type of agent `i`: `E[f(θ_i) g(θ)] = E[f(θ_i) Q_i(θ_i)]`. -/
theorem integral_mul_eq (hg : IsTradeRule D g) (i : Fin 2) {f : ℝ → ℝ}
    (hf : Integrable f (D i).measure) : ∫ θ, g θ * f (θ i) ∂prior D =
      ∫ z, f z * interimMean D i g z ∂(D i).measure := by
  have h : IsAdmissibleRule D fun θ (_ : Fin 2) => g θ := ⟨fun _ => hg.measurable, fun _ =>
    ⟨1, fun θ hθ => abs_le.2 ⟨by linarith [(hg.mem_Icc θ hθ).1], (hg.mem_Icc θ hθ).2⟩⟩⟩
  rw [integral_congr_ae (Eventually.of_forall fun θ => mul_comm (g θ) (f (θ i)))]
  exact (h.integral_mul_eq_interim (i := i) hf).2.2

/-- A rule that is monotone in the buyer's type has an increasing `Q_B`. -/
theorem monotoneOn_buyer (hg : IsTradeRule D g) (h : ∀ s ∈ Set.Icc (D 0).lo (D 0).hi,
    MonotoneOn (fun z => g ![s, z]) (Set.Icc (D 1).lo (D 1).hi)) :
    MonotoneOn (interimMean D 1 g) (Set.Icc (D 1).lo (D 1).hi) := by
  refine hg.isAdmissibleRule.monotoneOn_interimAlloc (i := 1) fun y hy => ?_
  simp only [update_one]
  exact h _ (hy 0)

/-- A rule that is decreasing in the seller's type has a decreasing `Q_S`. -/
theorem antitoneOn_seller (hg : IsTradeRule D g) (h : ∀ b ∈ Set.Icc (D 1).lo (D 1).hi,
    AntitoneOn (fun z => g ![z, b]) (Set.Icc (D 0).lo (D 0).hi)) :
    AntitoneOn (interimMean D 0 g) (Set.Icc (D 0).lo (D 0).hi) := by
  have h1 := hg.isAdmissibleRule.monotoneOn_interimAlloc (i := 0) fun y hy => by
    simp only [update_zero]
    exact (h _ (hy 1)).neg
  intro a ha b hb hab
  have h2 := h1 ha hb hab
  simp only [interimAlloc, tradeAlloc, Matrix.cons_val_zero, integral_neg] at h2
  exact neg_le_neg_iff.1 h2

end IsTradeRule

theorem isTradeRule_indicator {D : Fin 2 → TypeDensity} {S : Set (Fin 2 → ℝ)}
    (hS : MeasurableSet S) : IsTradeRule D (S.indicator 1) ∧ IsYesNo D (S.indicator 1) := by
  refine ⟨⟨measurable_one.indicator hS, fun θ _ => ?_⟩, fun θ _ => ?_⟩ <;>
    by_cases h : θ ∈ S <;> simp [h]

/-! ### One seller -/

/-- **(3.55)** (Börgers, p. 64) for functions `Q`, `T` of one variable: truth telling is optimal for
a seller who trades with probability `Q` and receives `T` iff `Q` is decreasing and the receipts
satisfy (3.55). -/
theorem single_seller_isIC_iff {Q T : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi) :
    (∀ x ∈ Set.Icc lo hi, ∀ z ∈ Set.Icc lo hi, x * (1 - Q z) + T z ≤ T x + (1 - Q x) * x) ↔
      AntitoneOn Q (Set.Icc lo hi) ∧ ∀ x ∈ Set.Icc lo hi,
        T x = T hi + (1 - Q hi) * hi - (1 - Q x) * x - ∫ s in x..hi, (1 - Q s) := by
  have h1 : (∀ x ∈ Set.Icc lo hi, ∀ z ∈ Set.Icc lo hi,
      x * (1 - Q z) + T z ≤ T x + (1 - Q x) * x) ↔
      (⟨fun z => -Q z, fun z => -T z⟩ : Screening.DirectMechanism).IsIC (Set.Icc lo hi) := by
    refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
    simp only [Screening.DirectMechanism.payoff]
    constructor <;> intro h <;> linarith
  rw [h1, Screening.DirectMechanism.isIC_iff_payoff]
  have h2 : MonotoneOn (fun z => -Q z) (Set.Icc lo hi) ↔ AntitoneOn Q (Set.Icc lo hi) :=
    ⟨fun h a ha b hb hab => neg_le_neg_iff.1 (h ha hb hab), fun h => h.neg⟩
  rw [h2]
  refine and_congr_right fun hQ => ?_
  have hii : ∀ a ∈ Set.Icc lo hi, ∀ b ∈ Set.Icc lo hi, IntervalIntegrable Q volume a b :=
    fun a ha b hb => (hQ.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hle⟩
  have hhi : hi ∈ Set.Icc lo hi := ⟨hle, le_rfl⟩
  have h3 : ∀ x ∈ Set.Icc lo hi, ∫ s in x..hi, (1 - Q s) =
      hi - x - ((∫ s in lo..hi, Q s) - ∫ s in lo..x, Q s) := fun x hx => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hii x hx hi hhi),
      ← intervalIntegral.integral_add_adjacent_intervals (hii lo hlo x hx) (hii x hx hi hhi)]
    simp
  simp only [Screening.DirectMechanism.payoff, intervalIntegral.integral_neg]
  constructor
  · intro h x hx
    have e1 := h x hx
    have e2 := h hi hhi
    rw [h3 x hx]
    linarith
  · intro h x hx
    have e1 := h x hx
    have e2 := h lo hlo
    rw [h3 x hx] at e1
    rw [h3 lo hlo, intervalIntegral.integral_same] at e2
    linarith

namespace TradeMechanism

/-- The trade mechanism as a mechanism of Section 3.2: the seller gets `-q` and pays `-tS`. -/
def toDirect (M : TradeMechanism) : DirectMechanism (Fin 2) :=
  ⟨tradeAlloc M.q, fun θ => ![-M.tS θ, M.tB θ]⟩

variable (D : Fin 2 → TypeDensity) (M : TradeMechanism)

/-- `Q_S(θ_S)`: the probability of trade conditional on the seller's type (Börgers, p. 64). -/
noncomputable def QS : ℝ → ℝ := interimMean D 0 M.q

/-- `Q_B(θ_B)`: the probability of trade conditional on the buyer's type (Börgers, p. 64). -/
noncomputable def QB : ℝ → ℝ := interimMean D 1 M.q

/-- `T_S(θ_S)`: the expected receipt of the seller conditional on her type (Börgers, p. 64). -/
noncomputable def TS : ℝ → ℝ := interimMean D 0 M.tS

/-- `T_B(θ_B)`: the expected payment of the buyer conditional on his type (Börgers, p. 64). -/
noncomputable def TB : ℝ → ℝ := interimMean D 1 M.tB

/-- `U_S(θ_S) = T_S(θ_S) + (1 - Q_S(θ_S)) θ_S` (Börgers, p. 64). -/
noncomputable def US (x : ℝ) : ℝ := M.TS D x + (1 - M.QS D x) * x

/-- `U_B(θ_B) = Q_B(θ_B) θ_B - T_B(θ_B)` (Börgers, p. 64). -/
noncomputable def UB (x : ℝ) : ℝ := M.QB D x * x - M.TB D x

/-- Incentive compatibility for the seller; the left side is (3.56) (Börgers, p. 65). -/
def IsSellerIC : Prop := ∀ x ∈ Set.Icc (D 0).lo (D 0).hi, ∀ z ∈ Set.Icc (D 0).lo (D 0).hi,
  x * (1 - M.QS D z) + M.TS D z ≤ M.US D x

/-- Incentive compatibility for the buyer (Börgers, p. 64). -/
def IsBuyerIC : Prop := ∀ x ∈ Set.Icc (D 1).lo (D 1).hi, ∀ z ∈ Set.Icc (D 1).lo (D 1).hi,
  x * M.QB D z - M.TB D z ≤ M.UB D x

/-- Incentive compatibility of a trade mechanism (Börgers, p. 64). -/
def IsIC : Prop := M.IsSellerIC D ∧ M.IsBuyerIC D

/-- Individual rationality of a trade mechanism (Börgers, p. 64): the seller expects at least the
value of the good, the buyer at least zero. -/
def IsIR : Prop := (∀ x ∈ Set.Icc (D 0).lo (D 0).hi, x ≤ M.US D x) ∧
  ∀ x ∈ Set.Icc (D 1).lo (D 1).hi, 0 ≤ M.UB D x

/-- Ex post budget balance (Börgers, p. 65): the seller receives what the buyer pays. -/
def IsBalanced : Prop := ∀ θ, IsProfile D θ → M.tS θ = M.tB θ

/-- Ex ante budget balance (Börgers, p. 65): the expected transfers are equal. -/
def IsExAnteBalanced : Prop := ∫ θ, M.tS θ ∂prior D = ∫ θ, M.tB θ ∂prior D

/-- The rule is a measurable probability of trade, and the expected transfers exist, also
conditional on every type of the agent concerned. -/
structure IsAdmissible : Prop where
  rule : IsTradeRule D M.q
  direct : M.toDirect.IsAdmissible D

/-- The expected surplus `E[tB - tS]` of the buyer's payments over the seller's receipts. -/
noncomputable def surplus : ℝ := ∫ θ, (M.tB θ - M.tS θ) ∂prior D

/-- **(3.60)** (Börgers, p. 65): the sum of the utilities at a type vector. -/
def welfareAt (θ : Fin 2 → ℝ) : ℝ :=
  M.q θ * θ 1 - M.tB θ + (1 - M.q θ) * θ 0 + M.tS θ

/-- Expected welfare, the expectation of (3.60). -/
noncomputable def welfare : ℝ := ∫ θ, M.welfareAt θ ∂prior D

/-- **(3.60)**, the second line. -/
theorem equation_3_60 (θ : Fin 2 → ℝ) :
    M.welfareAt θ = θ 0 + M.q θ * (θ 1 - θ 0) + M.tS θ - M.tB θ := by
  rw [welfareAt]; ring

variable {D M}

theorem toDirect_zero (z : ℝ) : M.toDirect.Q D 0 z = -M.QS D z ∧ M.toDirect.T D 0 z = -M.TS D z ∧
    M.toDirect.U D 0 z = M.US D z - z := by
  have h1 : M.toDirect.Q D 0 z = -M.QS D z := by
    simp only [DirectMechanism.Q, interimAlloc, toDirect, tradeAlloc, Matrix.cons_val_zero,
      integral_neg, QS, interimMean]
  have h2 : M.toDirect.T D 0 z = -M.TS D z := by
    simp only [DirectMechanism.T, toDirect, Matrix.cons_val_zero, integral_neg, TS, interimMean]
  refine ⟨h1, h2, ?_⟩
  rw [DirectMechanism.U, h1, h2, US]
  ring

theorem toDirect_one (z : ℝ) : M.toDirect.Q D 1 z = M.QB D z ∧ M.toDirect.T D 1 z = M.TB D z ∧
    M.toDirect.U D 1 z = M.UB D z := by
  have h1 : M.toDirect.Q D 1 z = M.QB D z := rfl
  have h2 : M.toDirect.T D 1 z = M.TB D z := rfl
  refine ⟨h1, h2, ?_⟩
  rw [DirectMechanism.U, h1, h2, UB]
  ring

theorem isIC_toDirect : M.toDirect.IsIC D ↔ M.IsIC D := by
  rw [DirectMechanism.isIC_iff_forall, Fin.forall_fin_two]
  refine and_congr (forall₂_congr fun x _ => forall₂_congr fun z _ => ?_)
    (forall₂_congr fun x _ => forall₂_congr fun z _ => ?_)
  · rw [(toDirect_zero z).1, (toDirect_zero z).2.1, (toDirect_zero x).2.2]
    constructor <;> intro h <;> linarith
  · rw [(toDirect_one z).1, (toDirect_one z).2.1, (toDirect_one x).2.2]

theorem isIR_toDirect : M.toDirect.IsIR D ↔ M.IsIR D := by
  rw [DirectMechanism.isIR_iff_forall, Fin.forall_fin_two]
  refine and_congr (forall₂_congr fun x _ => ?_) (forall₂_congr fun x _ => ?_)
  · rw [(toDirect_zero x).2.2, sub_nonneg]
  · rw [(toDirect_one x).2.2]

/-! ### Characterisation of incentive compatibility and individual rationality -/

/-- **(3.55)** (Börgers, p. 64). The mechanism is incentive compatible for the seller iff `Q_S` is
decreasing and `T_S(θ_S) = T_S(hi) + (1 - Q_S(hi)) hi - (1 - Q_S(θ_S)) θ_S -
∫_{θ_S}^{hi} (1 - Q_S)`, where `hi` is the highest type of the seller. -/
theorem claim_3_4_seller_isIC : M.IsSellerIC D ↔
    AntitoneOn (M.QS D) (Set.Icc (D 0).lo (D 0).hi) ∧ ∀ x ∈ Set.Icc (D 0).lo (D 0).hi,
      M.TS D x = M.TS D (D 0).hi + (1 - M.QS D (D 0).hi) * (D 0).hi - (1 - M.QS D x) * x -
        ∫ s in x..(D 0).hi, (1 - M.QS D s) := single_seller_isIC_iff (D 0).lo_lt_hi.le

/-- Börgers, p. 64: for the buyer the conditions of Proposition 3.2 apply. -/
theorem claim_3_4_buyer_isIC : M.IsBuyerIC D ↔
    MonotoneOn (M.QB D) (Set.Icc (D 1).lo (D 1).hi) ∧ ∀ x ∈ Set.Icc (D 1).lo (D 1).hi,
      M.TB D x = M.TB D (D 1).lo + (x * M.QB D x - (D 1).lo * M.QB D (D 1).lo) -
        ∫ s in (D 1).lo..x, M.QB D s := by
  rw [← Screening.DirectMechanism.isIC_iff (K := ⟨M.QB D, M.TB D⟩)]
  refine forall₂_congr fun x _ => forall₂_congr fun z _ => ?_
  rw [UB, Screening.DirectMechanism.payoff, mul_comm (M.QB D x)]

/-- Börgers, p. 65: in an incentive compatible mechanism the seller's gain from participation,
`U_S(θ_S) - θ_S`, is decreasing in her type. By (3.57) it is a maximum of the functions
`T_S(z) - θ_S Q_S(z)` of `θ_S`. -/
theorem claim_3_4_seller_gain_antitone (hM : IsTradeRule D M.q) (h : M.IsSellerIC D) :
    AntitoneOn (fun x => M.US D x - x) (Set.Icc (D 0).lo (D 0).hi) := by
  intro a ha b hb hab
  have h1 := h a ha b hb
  have h2 : a * M.QS D b ≤ b * M.QS D b :=
    mul_le_mul_of_nonneg_right hab (hM.interimMean_mem 0 hb).1
  have h3 : M.US D b = M.TS D b + (1 - M.QS D b) * b := rfl
  change M.US D b - b ≤ M.US D a - a
  linarith

/-- **(3.57)** (Börgers, p. 65): the gain of a seller of type `x` who reports `z`, over the value of
the good. -/
theorem equation_3_57 (x z : ℝ) :
    x * (1 - M.QS D z) + M.TS D z - x = M.TS D z - x * M.QS D z := by ring

/-- Börgers, pp. 64-65: an incentive compatible mechanism is individually rational iff the highest
type of the seller and the lowest type of the buyer participate; (3.65). -/
theorem claim_3_4_isIR (hM : IsTradeRule D M.q) (h : M.IsIC D) :
    M.IsIR D ↔ (D 0).hi ≤ M.US D (D 0).hi ∧ 0 ≤ M.UB D (D 1).lo := by
  refine ⟨fun h' => ⟨h'.1 _ (hi_mem _), h'.2 _ (lo_mem _)⟩,
    fun h' => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have := claim_3_4_seller_gain_antitone hM h.1 hx (hi_mem _) hx.2
    simp only at this
    linarith [h'.1]
  · have h1 := DirectMechanism.U_lowest_le (isIC_toDirect.2 h) (i := 1)
      (fun z hz => by rw [(toDirect_one z).1]; exact (hM.interimMean_mem 1 hz).1) hx
    rw [(toDirect_one x).2.2, (toDirect_one _).2.2] at h1
    exact h'.2.trans h1

/-! ### Expected transfers -/

namespace IsAdmissible

variable (hM : M.IsAdmissible D)
include hM

theorem measurable_tS : Measurable M.tS := by
  have := (hM.direct.measurable_t 0).neg
  simpa [toDirect, Pi.neg_def] using this

theorem measurable_tB : Measurable M.tB := hM.direct.measurable_t 1

theorem integrable_tS : Integrable M.tS (prior D) := by
  have := (hM.direct.integrable_t 0).neg
  simpa [toDirect, Pi.neg_def] using this

theorem integrable_tB : Integrable M.tB (prior D) := hM.direct.integrable_t 1

theorem interim_tS {z : ℝ} (hz : z ∈ Set.Icc (D 0).lo (D 0).hi) :
    Integrable (fun y => M.tS (Function.update y 0 z)) (prior D) := by
  have := (hM.direct.interim_t 0 z hz).neg
  simpa [toDirect, Pi.neg_def] using this

theorem interim_tB {z : ℝ} (hz : z ∈ Set.Icc (D 1).lo (D 1).hi) :
    Integrable (fun y => M.tB (Function.update y 1 z)) (prior D) := hM.direct.interim_t 1 z hz

end IsAdmissible

theorem isAdmissible_mk (hq : IsTradeRule D M.q) (h1 : Measurable M.tS) (h2 : Measurable M.tB)
    (h3 : Integrable M.tS (prior D)) (h4 : Integrable M.tB (prior D))
    (h5 : ∀ z ∈ Set.Icc (D 0).lo (D 0).hi,
      Integrable (fun y => M.tS (Function.update y 0 z)) (prior D))
    (h6 : ∀ z ∈ Set.Icc (D 1).lo (D 1).hi,
      Integrable (fun y => M.tB (Function.update y 1 z)) (prior D)) : M.IsAdmissible D := by
  refine ⟨hq, hq.isAdmissibleRule, ?_, ?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  exacts [⟨h1.neg, h2⟩, ⟨h3.neg, h4⟩, ⟨fun z hz => (h5 z hz).neg, h6⟩]

/-- Bounded measurable transfers have all expectations. -/
theorem isAdmissible_of_bdd (hq : IsTradeRule D M.q) (h1 : Measurable M.tS) (h2 : Measurable M.tB)
    {B : ℝ} (h3 : ∀ θ, IsProfile D θ → |M.tS θ| ≤ B ∧ |M.tB θ| ≤ B) : M.IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hup : ∀ (i : Fin 2) (z : ℝ), Measurable fun y : Fin 2 → ℝ => Function.update y i z :=
    fun i z => (measurable_replace i).comp measurable_prodMk_left
  refine isAdmissible_mk hq h1 h2 ?_ ?_ (fun z hz => ?_) fun z hz => ?_
  · exact Integrable.of_bound h1.aestronglyMeasurable B
      ((ae_isProfile D).mono fun θ hθ => (h3 θ hθ).1)
  · exact Integrable.of_bound h2.aestronglyMeasurable B
      ((ae_isProfile D).mono fun θ hθ => (h3 θ hθ).2)
  · exact Integrable.of_bound (h1.comp (hup 0 z)).aestronglyMeasurable B
      ((ae_isProfile_update D hz).mono fun θ hθ => (h3 _ hθ).1)
  · exact Integrable.of_bound (h2.comp (hup 1 z)).aestronglyMeasurable B
      ((ae_isProfile_update D hz).mono fun θ hθ => (h3 _ hθ).2)

theorem surplus_eq_sub (hM : M.IsAdmissible D) :
    M.surplus D = ∫ θ, M.tB θ ∂prior D - ∫ θ, M.tS θ ∂prior D :=
  integral_sub hM.integrable_tB hM.integrable_tS

theorem isExAnteBalanced_iff (hM : M.IsAdmissible D) : M.IsExAnteBalanced D ↔ M.surplus D = 0 := by
  rw [IsExAnteBalanced, surplus_eq_sub hM, sub_eq_zero, eq_comm]

/-- Ex post budget balance implies ex ante budget balance. -/
theorem IsBalanced.exAnte (h : M.IsBalanced D) : M.IsExAnteBalanced D :=
  integral_congr_ae ((ae_isProfile D).mono fun θ hθ => h θ hθ)

end TradeMechanism

/-- The gains from trade `θ_B - θ_S`. -/
def tradeGain (θ : Fin 2 → ℝ) : ℝ := θ 1 - θ 0

/-- The gains from trade in terms of the functions `ψ_B`, `ψ_S` of Assumption 3.3 (Börgers, p. 70):
`ψ_B(θ_B) - ψ_S(θ_S)` with `ψ_B(x) = x - (1 - F_B(x)) / f_B(x)`, `ψ_S(x) = x + F_S(x) / f_S(x)`. -/
noncomputable def virtualGain (D : Fin 2 → TypeDensity) (θ : Fin 2 → ℝ) : ℝ :=
  (D 1).virtualValue (θ 1) - (D 0).virtualCost (θ 0)

theorem measurable_tradeGain : Measurable tradeGain :=
  (measurable_pi_apply 1).sub (measurable_pi_apply 0)

theorem measurable_virtualGain (D : Fin 2 → TypeDensity) : Measurable (virtualGain D) :=
  ((MWG.MechanismDesign.mss_measurable_virtualValue (D 1)).comp (measurable_pi_apply 1)).sub
    ((MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).comp (measurable_pi_apply 0))

theorem integrable_type (D : Fin 2 → TypeDensity) (i : Fin 2) :
    Integrable (fun θ => θ i) (prior D) :=
  (measurePreserving_type D i).integrable_comp_of_integrable (integrable_id_measure (D i))

theorem integrable_tradeGain (D : Fin 2 → TypeDensity) : Integrable tradeGain (prior D) :=
  (integrable_type D 1).sub (integrable_type D 0)

theorem integrable_value (D : Fin 2 → TypeDensity) :
    Integrable (fun θ => (D 1).virtualValue (θ 1)) (prior D) :=
  (measurePreserving_type D 1).integrable_comp_of_integrable
    (MWG.MechanismDesign.mss_integrable_virtualValue (D 1))

theorem integrable_cost (D : Fin 2 → TypeDensity) :
    Integrable (fun θ => (D 0).virtualCost (θ 0)) (prior D) :=
  (measurePreserving_type D 0).integrable_comp_of_integrable
    (MWG.MechanismDesign.mss_integrable_virtualCost (D 0))

theorem integrable_virtualGain (D : Fin 2 → TypeDensity) : Integrable (virtualGain D) (prior D) :=
  (integrable_value D).sub (integrable_cost D)

theorem integral_cost (D : Fin 2 → TypeDensity) :
    ∫ θ, (D 0).virtualCost (θ 0) ∂prior D = (D 0).hi := by
  obtain ⟨h1, h2, h3⟩ := MWG.MechanismDesign.mss_integral_virtualCost (D 0)
  rw [← h3, ← h2, ← h1, ← (measurePreserving_type D 0).map_eq]
  refine (integral_map (measurable_pi_apply 0).aemeasurable ?_).symm
  exact (MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).aestronglyMeasurable

/-- The right side `K = hi_S - E[θ_S + F_S(θ_S)/f_S(θ_S)]` of the budget constraint (3.68)
(Börgers, p. 70) is zero, whatever the distributions. -/
theorem claim_3_4_K_zero (D : Fin 2 → TypeDensity) :
    (D 0).hi - ∫ θ, (D 0).virtualCost (θ 0) ∂prior D = 0 := by rw [integral_cost, sub_self]

namespace TradeMechanism

variable {D : Fin 2 → TypeDensity} {M : TradeMechanism}

/-- **(3.58)** (Börgers, p. 65): the expected receipt of the seller in an incentive compatible
mechanism, and the shorter form `E[q ψ_S(θ_S)] + U_S(hi) - hi`. -/
theorem equation_3_58 (hM : M.IsAdmissible D) (h : M.IsIC D) :
    ∫ θ, M.tS θ ∂prior D = M.US D (D 0).hi -
        ∫ θ, (1 - M.q θ) * (D 0).virtualCost (θ 0) ∂prior D ∧
      ∫ θ, M.tS θ ∂prior D = ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D +
        (M.US D (D 0).hi - (D 0).hi) := by
  have h1 := (DirectMechanism.expected_payment_virtualCost hM.direct (isIC_toDirect.2 h) 0).2
  rw [(toDirect_zero _).2.2] at h1
  have e1 : ∫ θ, M.toDirect.t θ 0 ∂prior D = -∫ θ, M.tS θ ∂prior D := by
    simp only [toDirect, Matrix.cons_val_zero, integral_neg]
  have e2 : ∫ θ, (D 0).virtualCost (θ 0) * M.toDirect.q θ 0 ∂prior D =
      -∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [toDirect, tradeAlloc, Matrix.cons_val_zero]
    ring
  rw [e1, e2] at h1
  have h2 : ∫ θ, M.tS θ ∂prior D = ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D +
      (M.US D (D 0).hi - (D 0).hi) := by linarith
  refine ⟨?_, h2⟩
  have e3 : ∫ θ, (1 - M.q θ) * (D 0).virtualCost (θ 0) ∂prior D =
      ∫ θ, (D 0).virtualCost (θ 0) ∂prior D - ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D := by
    rw [← integral_sub (integrable_cost D) (hM.rule.integrable_mul (integrable_cost D))]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  rw [e3, integral_cost, h2]
  ring

/-- **(3.59)** (Börgers, p. 65): the expected payment of the buyer in an incentive compatible
mechanism. -/
theorem equation_3_59 (hM : M.IsAdmissible D) (h : M.IsIC D) :
    ∫ θ, M.tB θ ∂prior D = -M.UB D (D 1).lo + ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D := by
  have h1 := (DirectMechanism.expected_payment_virtualValue hM.direct (isIC_toDirect.2 h) 1).2
  rw [(toDirect_one _).2.2] at h1
  have e1 : ∫ θ, M.toDirect.t θ 1 ∂prior D = ∫ θ, M.tB θ ∂prior D := rfl
  have e2 : ∫ θ, (D 1).virtualValue (θ 1) * M.toDirect.q θ 1 ∂prior D =
      ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D :=
    integral_congr_ae (Eventually.of_forall fun θ => mul_comm _ _)
  rw [e1, e2] at h1
  linarith

/-- The budget of an incentive compatible mechanism (Börgers, (3.66), (3.67), p. 69):
`E[tB - tS] = E[q (ψ_B(θ_B) - ψ_S(θ_S))] - U_B(lo_B) - (U_S(hi_S) - hi_S)`. -/
theorem surplus_eq (hM : M.IsAdmissible D) (h : M.IsIC D) :
    M.surplus D = ∫ θ, M.q θ * virtualGain D θ ∂prior D - M.UB D (D 1).lo -
      (M.US D (D 0).hi - (D 0).hi) := by
  have e : ∫ θ, M.q θ * virtualGain D θ ∂prior D =
      ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D -
        ∫ θ, M.q θ * (D 0).virtualCost (θ 0) ∂prior D := by
    rw [← integral_sub (hM.rule.integrable_mul (integrable_value D))
      (hM.rule.integrable_mul (integrable_cost D))]
    exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [virtualGain]; ring)
  rw [surplus_eq_sub hM, (equation_3_58 hM h).2, equation_3_59 hM h, e]
  ring

/-- **(3.68)** (Börgers, pp. 69-70): in an incentive compatible and individually rational mechanism
the surplus is at most `E[q (ψ_B(θ_B) - ψ_S(θ_S))]`, with equality iff the highest type of the
seller and the lowest type of the buyer do not gain from participation. -/
theorem surplus_le (hM : M.IsAdmissible D) (h : M.IsIC D) (hIR : M.IsIR D) :
    M.surplus D ≤ ∫ θ, M.q θ * virtualGain D θ ∂prior D ∧
      (M.surplus D = ∫ θ, M.q θ * virtualGain D θ ∂prior D ↔
        M.US D (D 0).hi = (D 0).hi ∧ M.UB D (D 1).lo = 0) := by
  have h1 := hIR.1 _ (hi_mem _)
  have h2 := hIR.2 _ (lo_mem _)
  rw [surplus_eq hM h]
  refine ⟨by linarith, fun h' => ⟨by linarith, by linarith⟩, fun h' => ?_⟩
  rw [h'.1, h'.2]
  ring

/-- Expected welfare is the expected value of the seller's good plus the realised gains from trade
minus the surplus that the designer keeps (Börgers, (3.60) and p. 69). -/
theorem welfare_eq (hM : M.IsAdmissible D) :
    M.welfare D = ∫ θ, θ 0 ∂prior D + ∫ θ, M.q θ * tradeGain θ ∂prior D - M.surplus D := by
  have h1 := hM.rule.integrable_mul (integrable_tradeGain D)
  have h2 : Integrable (fun θ => θ 0 + M.q θ * tradeGain θ) (prior D) :=
    (integrable_type D 0).add h1
  have h3 : Integrable (fun θ => M.tB θ - M.tS θ) (prior D) :=
    hM.integrable_tB.sub hM.integrable_tS
  rw [surplus, ← integral_add (integrable_type D 0) h1, ← integral_sub h2 h3]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [welfareAt, tradeGain]
  ring

/-! ### Ex ante and ex post budget balance -/

/-- Constants are added to the seller's receipt and the buyer's payment. -/
def shift (M : TradeMechanism) (a b : ℝ) : TradeMechanism :=
  ⟨M.q, fun θ => M.tS θ + a, fun θ => M.tB θ + b⟩

theorem shift_isAdmissible (hM : M.IsAdmissible D) (a b : ℝ) : (M.shift a b).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  exact isAdmissible_mk hM.rule (hM.measurable_tS.add_const a) (hM.measurable_tB.add_const b)
    (hM.integrable_tS.add (integrable_const a)) (hM.integrable_tB.add (integrable_const b))
    (fun z hz => (hM.interim_tS hz).add (integrable_const a))
    fun z hz => (hM.interim_tB hz).add (integrable_const b)

theorem shift_interim (hM : M.IsAdmissible D) (a b : ℝ) :
    (∀ z ∈ Set.Icc (D 0).lo (D 0).hi, (M.shift a b).TS D z = M.TS D z + a) ∧
      ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, (M.shift a b).TB D z = M.TB D z + b := by
  have := isProbabilityMeasure_prior D
  constructor <;> intro z hz
  · simp only [TS, interimMean, shift]
    rw [integral_add (hM.interim_tS hz) (integrable_const a)]
    simp
  · simp only [TB, interimMean, shift]
    rw [integral_add (hM.interim_tB hz) (integrable_const b)]
    simp

theorem shift_surplus (hM : M.IsAdmissible D) (a b : ℝ) :
    (M.shift a b).surplus D = M.surplus D + b - a := by
  have := isProbabilityMeasure_prior D
  have e : ∀ θ, (M.shift a b).tB θ - (M.shift a b).tS θ = (M.tB θ - M.tS θ) + (b - a) :=
    fun θ => by simp only [shift]; ring
  have h3 : Integrable (fun θ => M.tB θ - M.tS θ) (prior D) :=
    hM.integrable_tB.sub hM.integrable_tS
  simp only [surplus, e]
  rw [integral_add h3 (integrable_const _)]
  simp
  ring

theorem shift_isIC (hM : M.IsAdmissible D) (a b : ℝ) : (M.shift a b).IsIC D ↔ M.IsIC D := by
  obtain ⟨h1, h2⟩ := shift_interim hM a b
  have e1 : (M.shift a b).QS D = M.QS D := rfl
  have e2 : (M.shift a b).QB D = M.QB D := rfl
  refine and_congr (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_)
    (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_)
  · rw [US, US, h1 x hx, h1 z hz, e1]
    constructor <;> intro h <;> linarith
  · rw [UB, UB, h2 x hx, h2 z hz, e2]
    constructor <;> intro h <;> linarith

/-- Two mechanisms with the same rule and the same interim transfers are incentive compatible, and
individually rational, together. -/
theorem same_interim {M' : TradeMechanism} (hq : M'.q = M.q)
    (h0 : ∀ z ∈ Set.Icc (D 0).lo (D 0).hi, M'.TS D z = M.TS D z)
    (h1 : ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, M'.TB D z = M.TB D z) :
    (M'.IsIC D ↔ M.IsIC D) ∧ (M'.IsIR D ↔ M.IsIR D) := by
  have e1 : M'.QS D = M.QS D := by rw [QS, QS, hq]
  have e2 : M'.QB D = M.QB D := by rw [QB, QB, hq]
  refine ⟨and_congr (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_)
    (forall₂_congr fun x hx => forall₂_congr fun z hz => ?_),
    and_congr (forall₂_congr fun x hx => ?_) (forall₂_congr fun x hx => ?_)⟩
  · rw [US, US, h0 x hx, h0 z hz, e1]
  · rw [UB, UB, h1 x hx, h1 z hz, e2]
  · rw [US, US, h0 x hx, e1]
  · rw [UB, UB, h1 x hx, e2]

/-- Börgers, p. 65: it suffices to find ex ante budget balanced mechanisms. For each of them some
mechanism with the same trading rule and the same interim expected transfers is budget balanced at
every type vector, and it is incentive compatible, or individually rational, together with the
given one. -/
theorem claim_3_4_exante_to_expost (hM : M.IsAdmissible D) (h : M.IsExAnteBalanced D) :
    ∃ M' : TradeMechanism, M'.IsAdmissible D ∧ M'.q = M.q ∧ (∀ θ, M'.tS θ = M'.tB θ) ∧
      (∀ z ∈ Set.Icc (D 0).lo (D 0).hi, M'.TS D z = M.TS D z) ∧
      (∀ z ∈ Set.Icc (D 1).lo (D 1).hi, M'.TB D z = M.TB D z) ∧
      (M'.IsIC D ↔ M.IsIC D) ∧ (M'.IsIR D ↔ M.IsIR D) := by
  have hrev : M.toDirect.revenue D = ∫ θ, (fun _ => (0 : ℝ)) θ ∂prior D := by
    rw [DirectMechanism.revenue, Fin.sum_univ_two]
    have e1 : ∫ θ, M.toDirect.t θ 0 ∂prior D = -∫ θ, M.tS θ ∂prior D := by
      simp only [toDirect, Matrix.cons_val_zero, integral_neg]
    have e2 : ∫ θ, M.toDirect.t θ 1 ∂prior D = ∫ θ, M.tB θ ∂prior D := rfl
    rw [e1, e2, h]
    simp
  obtain ⟨K, hK, ⟨hq, hT⟩, hsum'⟩ := proposition_3_6_equality hM.direct measurable_const
    (integrable_zero _ _ _) hrev
  have hsum : ∀ θ, ∑ i, K.t θ i = (0 : ℝ) := hsum'
  set M' : TradeMechanism := ⟨M.q, fun θ => -K.t θ 0, fun θ => K.t θ 1⟩ with hM'
  have hd : M'.toDirect = K := by
    have h1 : M'.toDirect.q = K.q := hq.symm
    have h2 : M'.toDirect.t = K.t := by
      funext θ j
      fin_cases j <;> simp [toDirect, hM']
    cases K
    simp only [toDirect] at h1 h2 ⊢
    rw [h1, h2]
  have h0 : ∀ z ∈ Set.Icc (D 0).lo (D 0).hi, M'.TS D z = M.TS D z := fun z hz => by
    have := hT 0 z hz
    rw [← hd, (toDirect_zero z).2.1, (toDirect_zero z).2.1] at this
    linarith
  have h1 : ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, M'.TB D z = M.TB D z := fun z hz => by
    have := hT 1 z hz
    rwa [← hd, (toDirect_one z).2.1, (toDirect_one z).2.1] at this
  obtain ⟨h2, h3⟩ := same_interim (M := M) (M' := M') rfl h0 h1
  refine ⟨M', ⟨hM.rule, by rw [hd]; exact hK⟩, rfl, fun θ => ?_, h0, h1, h2, h3⟩
  have := hsum θ
  rw [Fin.sum_univ_two] at this
  change -K.t θ 0 = K.t θ 1
  linarith

/-- Börgers, pp. 69-70: if the budget of an incentive compatible and individually rational mechanism
has an expected surplus, the surplus can be given to the traders. The new mechanism has the same
trading rule, balances the budget at every type vector, and yields at least the same welfare. -/
theorem claim_3_4_surplus_to_expost (hM : M.IsAdmissible D) (h : M.IsIC D) (hIR : M.IsIR D)
    (hs : 0 ≤ M.surplus D) :
    ∃ M' : TradeMechanism, M'.IsAdmissible D ∧ M'.q = M.q ∧ (∀ θ, M'.tS θ = M'.tB θ) ∧
      M'.IsIC D ∧ M'.IsIR D ∧ M'.welfare D = M.welfare D + M.surplus D := by
  have h1 := shift_isAdmissible hM (M.surplus D) 0
  have h2 : (M.shift (M.surplus D) 0).surplus D = 0 := by rw [shift_surplus hM]; ring
  obtain ⟨M', a1, a2, a3, -, -, a4, a5⟩ :=
    claim_3_4_exante_to_expost h1 ((isExAnteBalanced_iff h1).2 h2)
  refine ⟨M', a1, a2, a3, a4.2 ((shift_isIC hM _ _).2 h), a5.2 ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have e : (M.shift (M.surplus D) 0).QS D = M.QS D := rfl
    have := hIR.1 x hx
    rw [US] at this ⊢
    rw [(shift_interim hM _ _).1 x hx, e]
    linarith
  · have e : (M.shift (M.surplus D) 0).QB D = M.QB D := rfl
    have := hIR.2 x hx
    rw [UB] at this ⊢
    rw [(shift_interim hM _ _).2 x hx, e]
    linarith
  · have e : M'.surplus D = 0 := by simp [surplus, a3]
    rw [welfare_eq a1, welfare_eq hM, e, a2]
    simp only [shift]
    ring

end TradeMechanism

/-! ### Payments for a given trading rule -/

/-- The mechanism with the trading rule `g` in which each trader's transfer depends on the own type
only, the highest type of the seller gets the utility `hi_S`, and the lowest type of the buyer gets
the utility zero. -/
noncomputable def tradeCanonical (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) :
    TradeMechanism where
  q := g
  tS θ := -(canonical D (tradeAlloc g)
    ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).t θ 0
  tB θ := (canonical D (tradeAlloc g)
    ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).t θ 1

theorem tradeCanonical_toDirect (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) :
    (tradeCanonical D g).toDirect = canonical D (tradeAlloc g)
      ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0] := by
  have h2 : (tradeCanonical D g).toDirect.t = (canonical D (tradeAlloc g)
      ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).t := by
    funext θ j
    fin_cases j <;> simp [TradeMechanism.toDirect, tradeCanonical]
  have h1 : (tradeCanonical D g).toDirect.q = (canonical D (tradeAlloc g)
      ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0]).q := rfl
  calc (tradeCanonical D g).toDirect
      = ⟨(tradeCanonical D g).toDirect.q, (tradeCanonical D g).toDirect.t⟩ := rfl
    _ = _ := by rw [h1, h2]

/-- The mechanism `tradeCanonical D g` for a rule with decreasing `Q_S` and increasing `Q_B`: it is
incentive compatible and individually rational, and the constraints of the highest type of the
seller and the lowest type of the buyer bind. -/
theorem tradeCanonical_spec {D : Fin 2 → TypeDensity} {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g)
    (hS : AntitoneOn (interimMean D 0 g) (Set.Icc (D 0).lo (D 0).hi))
    (hB : MonotoneOn (interimMean D 1 g) (Set.Icc (D 1).lo (D 1).hi)) :
    (tradeCanonical D g).IsAdmissible D ∧ (tradeCanonical D g).IsIC D ∧
      (tradeCanonical D g).IsIR D ∧ (tradeCanonical D g).US D (D 0).hi = (D 0).hi ∧
      (tradeCanonical D g).UB D (D 1).lo = 0 := by
  set u : Fin 2 → ℝ := ![∫ s in (D 0).lo..(D 0).hi, interimMean D 0 g s, 0] with hu
  have hd : (tradeCanonical D g).toDirect = canonical D (tradeAlloc g) u :=
    tradeCanonical_toDirect D g
  have hQ0 : ∀ z, interimAlloc D (tradeAlloc g) 0 z = -interimMean D 0 g z := fun z => by
    simp only [interimAlloc, tradeAlloc, Matrix.cons_val_zero, integral_neg, interimMean]
  have hA : (tradeCanonical D g).IsAdmissible D :=
    ⟨hg, by rw [hd]; exact hg.isAdmissibleRule.canonical_isAdmissible u⟩
  have hIC : (tradeCanonical D g).IsIC D := by
    rw [← TradeMechanism.isIC_toDirect, hd]
    refine canonical_isIC D (q := tradeAlloc g) (Fin.forall_fin_two.2 ⟨?_, hB⟩) u
    intro a ha b hb hab
    rw [hQ0, hQ0]
    exact neg_le_neg (hS ha hb hab)
  have h1 : (tradeCanonical D g).US D (D 0).hi = (D 0).hi := by
    have h := (TradeMechanism.toDirect_zero (M := tradeCanonical D g) (D := D) (D 0).hi).2.2
    rw [hd, (canonical_interim D _ u 0 (hi_mem _)).2] at h
    simp only [hQ0, intervalIntegral.integral_neg, hu, Matrix.cons_val_zero] at h
    linarith
  have h2 : (tradeCanonical D g).UB D (D 1).lo = 0 := by
    have h := (TradeMechanism.toDirect_one (M := tradeCanonical D g) (D := D) (D 1).lo).2.2
    rw [hd, canonical_U_lowest] at h
    simpa [hu] using h.symm
  exact ⟨hA, hIC, (TradeMechanism.claim_3_4_isIR hg hIC).2 ⟨h1.ge, h2.ge⟩, h1, h2⟩

namespace TradeMechanism

variable {D : Fin 2 → TypeDensity} {M : TradeMechanism}

/-- The payment formulas (iii) of Proposition 3.13 and (ii) of Proposition 3.14 (Börgers, pp. 71,
72): `T_S(θ_S) = hi_S - (1 - Q_S(θ_S)) θ_S - ∫_{θ_S}^{hi_S} (1 - Q_S)` and
`T_B(θ_B) = θ_B Q_B(θ_B) - ∫_{lo_B}^{θ_B} Q_B`. -/
def HasTightPayments (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  (∀ x ∈ Set.Icc (D 1).lo (D 1).hi,
      M.TB D x = x * M.QB D x - ∫ s in (D 1).lo..x, M.QB D s) ∧
    ∀ x ∈ Set.Icc (D 0).lo (D 0).hi,
      M.TS D x = (D 0).hi - (1 - M.QS D x) * x - ∫ s in x..(D 0).hi, (1 - M.QS D s)

/-- The payment formulas say that the highest type of the seller and the lowest type of the buyer
do not gain from participation, provided that the mechanism is incentive compatible. -/
theorem hasTightPayments_iff (h : M.IsIC D) : M.HasTightPayments D ↔
    M.US D (D 0).hi = (D 0).hi ∧ M.UB D (D 1).lo = 0 := by
  constructor
  · intro h'
    have h1 := h'.2 _ (hi_mem _)
    have h2 := h'.1 _ (lo_mem _)
    rw [intervalIntegral.integral_same] at h1 h2
    exact ⟨by rw [US]; linarith, by rw [UB]; linarith⟩
  · rintro ⟨h1, h2⟩
    rw [US] at h1
    rw [UB] at h2
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [(claim_3_4_buyer_isIC.1 h.2).2 x hx]
      linarith
    · rw [(claim_3_4_seller_isIC.1 h.1).2 x hx]
      linarith

/-- With monotone `Q_S` and `Q_B` the payment formulas give incentive compatibility and individual
rationality. -/
theorem HasTightPayments.isIC (h : M.HasTightPayments D)
    (hS : AntitoneOn (M.QS D) (Set.Icc (D 0).lo (D 0).hi))
    (hB : MonotoneOn (M.QB D) (Set.Icc (D 1).lo (D 1).hi)) : M.IsIC D := by
  have h1 := h.2 _ (hi_mem _)
  have h2 := h.1 _ (lo_mem _)
  rw [intervalIntegral.integral_same] at h1 h2
  refine ⟨claim_3_4_seller_isIC.2 ⟨hS, fun x hx => ?_⟩, claim_3_4_buyer_isIC.2 ⟨hB, fun x hx => ?_⟩⟩
  · rw [h.2 x hx]; linarith
  · rw [h.1 x hx]; linarith

/-- **The designer's choice variables** (Börgers, (3.64)-(3.68), pp. 69-70, with the monotonicities
in (3.64) corrected). A measurable trading rule belongs to some incentive compatible, individually
rational and ex post budget balanced mechanism iff `Q_S` is decreasing, `Q_B` is increasing, and
`0 ≤ E[q (ψ_B(θ_B) - ψ_S(θ_S))]`. -/
theorem claim_3_4_implementable {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    (∃ M : TradeMechanism, M.q = g ∧ M.IsAdmissible D ∧ M.IsIC D ∧ M.IsIR D ∧ M.IsBalanced D) ↔
      AntitoneOn (interimMean D 0 g) (Set.Icc (D 0).lo (D 0).hi) ∧
        MonotoneOn (interimMean D 1 g) (Set.Icc (D 1).lo (D 1).hi) ∧
        0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D := by
  constructor
  · rintro ⟨M, rfl, hM, hIC, hIR, hbal⟩
    refine ⟨(claim_3_4_seller_isIC.1 hIC.1).1, (claim_3_4_buyer_isIC.1 hIC.2).1, ?_⟩
    rw [← (isExAnteBalanced_iff hM).1 hbal.exAnte]
    exact (surplus_le hM hIC hIR).1
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec hg h1 h2
    have hs := (surplus_le a1 a2 a3).2.2 ⟨a4, a5⟩
    obtain ⟨M', b1, b2, b3, b4, b5, -⟩ :=
      claim_3_4_surplus_to_expost a1 a2 a3 (by rw [hs]; exact h3)
    exact ⟨M', b2, b1, b4, b5, fun θ _ => b3 θ⟩

end TradeMechanism

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Myerson-Satterthwaite theorem

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.4.3 (pp. 65-68), and the
trade part of Problem (b) of Section 3.6 (p. 75).

* `efficientTrade` (3.61) and `IsEfficientRule` (any decision in the case of equal values);
  `claim_3_4_first_best`: these rules are the first best.
* `tradePrices p r`: the seller is offered the price `p`, the buyer the price `r`, and they trade
  iff both accept. This is incentive compatible and individually rational. The posted price
  `tradePostedPrice p = tradePrices p p` is also balanced; it proves the "if" part of Proposition
  3.12.
* `tradePivot` (Definition 3.10), `lemma_3_9`, `lemma_3_10`, `lemma_3_11_cases`, `lemma_3_11`.
* `proposition_3_12`: the first-best rule belongs to an incentive compatible, individually rational
  and ex post budget balanced mechanism iff `hi_S ≤ lo_B` or `hi_B ≤ lo_S`; `proposition_3_12_ties`
  is the same for every other decision in the case of equal values. The project on MWG, Chapter 23,
  proves the "only if" part in another way (`proposition_23_E_1`).
* `problem_3_b_trade_ic_ir`, `problem_3_b_trade_ic_bb`, `problem_3_b_trade_ir_bb`: any two of the
  three properties are compatible with the first best.

Misprints of the text on pp. 67-68: the constraints that bind in the pivot mechanism are those of
the *highest* type of the seller and the *lowest* type of the buyer, and the region with a deficit
in the proof of Lemma 3.11 is `θ_S < θ_B`.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {D : Fin 2 → TypeDensity}

/-! ### Rectangles of types -/

/-- An event of probability one contains a point of every nondegenerate rectangle of types. -/
theorem exists_types_in_rect {a b c d : ℝ} (ha : (D 0).lo ≤ a) (hab : a < b) (hb : b ≤ (D 0).hi)
    (hc : (D 1).lo ≤ c) (hcd : c < d) (hd : d ≤ (D 1).hi) {p : (Fin 2 → ℝ) → Prop}
    (h : ∀ᵐ θ ∂prior D, p θ) : ∃ θ, θ 0 ∈ Set.Ioo a b ∧ θ 1 ∈ Set.Ioo c d ∧ p θ := by
  have := fun j => (D j).isProbabilityMeasure
  by_contra hne
  push Not at hne
  set S : Fin 2 → Set ℝ := ![Set.Ioo a b, Set.Ioo c d] with hS
  have h1 : prior D (Set.univ.pi S) = 0 := by
    refine measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h)
    exact hne θ (hθ 0 (Set.mem_univ _)) (hθ 1 (Set.mem_univ _))
  rw [prior, Measure.pi_pi, Fin.prod_univ_two] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((D 0).measure_Ioo_pos ha hab hb).ne' h2
  · exact ((D 1).measure_Ioo_pos hc hcd hd).ne' h2

/-- The two values are almost surely different. -/
theorem ae_values_ne (D : Fin 2 → TypeDensity) : ∀ᵐ θ ∂prior D, θ 1 ≠ θ 0 :=
  ae_type_ne D 1 (g := fun θ => θ 0) (measurable_pi_apply 0) fun θ z => by simp

/-! ### The first best -/

/-- **(3.61)** (Börgers, p. 65): trade iff `θ_B ≥ θ_S`. -/
noncomputable def efficientTrade : (Fin 2 → ℝ) → ℝ := {θ | θ 0 ≤ θ 1}.indicator 1

theorem efficientTrade_of_le {θ : Fin 2 → ℝ} (h : θ 0 ≤ θ 1) : efficientTrade θ = 1 :=
  Set.indicator_of_mem (s := {θ : Fin 2 → ℝ | θ 0 ≤ θ 1}) h 1

theorem efficientTrade_of_lt {θ : Fin 2 → ℝ} (h : θ 1 < θ 0) : efficientTrade θ = 0 :=
  Set.indicator_of_notMem (s := {θ : Fin 2 → ℝ | θ 0 ≤ θ 1}) (not_le.2 h) 1

/-- A first-best rule with an arbitrary decision in the case of equal values (Börgers, p. 66). -/
def IsEfficientRule (D : Fin 2 → TypeDensity) (g : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → (θ 0 < θ 1 → g θ = 1) ∧ (θ 1 < θ 0 → g θ = 0)

theorem efficientTrade_isEfficientRule (D : Fin 2 → TypeDensity) :
    IsEfficientRule D efficientTrade :=
  fun _ _ => ⟨fun h => efficientTrade_of_le h.le, efficientTrade_of_lt⟩

theorem efficientTrade_isTradeRule (D : Fin 2 → TypeDensity) :
    IsTradeRule D efficientTrade ∧ IsYesNo D efficientTrade :=
  isTradeRule_indicator (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1))

theorem IsEfficientRule.ae_eq {g : (Fin 2 → ℝ) → ℝ} (h : IsEfficientRule D g) :
    g =ᵐ[prior D] efficientTrade := by
  filter_upwards [ae_isProfile D, ae_values_ne D] with θ h1 h2
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · rw [(h θ h1).2 h3, efficientTrade_of_lt h3]
  · rw [(h θ h1).1 h3, efficientTrade_of_le h3.le]

/-- Börgers, pp. 65-66: a first-best rule maximises the gains from trade at every type vector among
all probabilities of trade, and the maximisers are exactly the first-best rules. -/
theorem claim_3_4_first_best_pointwise {g : (Fin 2 → ℝ) → ℝ} (h : IsEfficientRule D g)
    {θ : Fin 2 → ℝ} (hθ : IsProfile D θ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * tradeGain θ ≤ g θ * tradeGain θ ∧
      (x * tradeGain θ = g θ * tradeGain θ ↔ (θ 0 ≠ θ 1 → x = g θ)) := by
  rcases lt_trichotomy (θ 0) (θ 1) with h1 | h1 | h1
  · have h2 : 0 < tradeGain θ := sub_pos.2 h1
    rw [(h θ hθ).1 h1]
    refine ⟨mul_le_mul_of_nonneg_right hx.2 h2.le, fun h3 _ => mul_right_cancel₀ h2.ne' h3,
      fun h3 => by rw [h3 h1.ne]⟩
  · have h2 : tradeGain θ = 0 := sub_eq_zero.2 h1.symm
    rw [h2]
    simp [h1]
  · have h2 : tradeGain θ < 0 := sub_neg.2 h1
    rw [(h θ hθ).2 h1]
    refine ⟨mul_le_mul_of_nonpos_right hx.1 h2.le, fun h3 _ => mul_right_cancel₀ h2.ne h3,
      fun h3 => by rw [h3 h1.ne']⟩

/-- The gains from trade are maximal under `efficientTrade`, and only under rules that agree with it
almost surely. -/
theorem efficientTrade_max {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    ∫ θ, g θ * tradeGain θ ∂prior D ≤ ∫ θ, efficientTrade θ * tradeGain θ ∂prior D ∧
      (∫ θ, g θ * tradeGain θ ∂prior D = ∫ θ, efficientTrade θ * tradeGain θ ∂prior D ↔
        g =ᵐ[prior D] efficientTrade) := by
  have h1 := hg.integrable_mul (integrable_tradeGain D)
  have h2 := (efficientTrade_isTradeRule D).1.integrable_mul (integrable_tradeGain D)
  have h3 : ∀ᵐ θ ∂prior D, g θ * tradeGain θ ≤ efficientTrade θ * tradeGain θ := by
    filter_upwards [ae_isProfile D] with θ hθ
    exact (claim_3_4_first_best_pointwise (efficientTrade_isEfficientRule D) hθ
      (hg.mem_Icc θ hθ)).1
  refine ⟨integral_mono_ae h1 h2 h3, fun h => ?_, fun h => ?_⟩
  · filter_upwards [(integral_eq_iff_of_ae_le h1 h2 h3).1 h, ae_isProfile D, ae_values_ne D]
      with θ h4 h5 h6
    exact (claim_3_4_first_best_pointwise (efficientTrade_isEfficientRule D) h5
      (hg.mem_Icc θ h5)).2.1 h4 h6.symm
  · exact integral_congr_ae (h.mono fun θ hθ => by simp only [hθ])

namespace TradeMechanism

variable {M M' : TradeMechanism}

/-- **The first best** (Börgers, pp. 65-66). If only ex post budget balance has to be respected, a
mechanism with a first-best rule and any balanced transfers yields at every type vector at least the
welfare of every other mechanism. In expectation the maximisers are the mechanisms whose rule agrees
with (3.61) almost surely. -/
theorem claim_3_4_first_best (hM : M.IsAdmissible D) (hM' : M'.IsAdmissible D)
    (hbal : M.IsBalanced D) (hbal' : M'.IsBalanced D) (h : IsEfficientRule D M'.q) :
    (∀ θ, IsProfile D θ → M.welfareAt θ ≤ M'.welfareAt θ) ∧ M.welfare D ≤ M'.welfare D ∧
      (M.welfare D = M'.welfare D ↔ M.q =ᵐ[prior D] efficientTrade) := by
  have e1 := (isExAnteBalanced_iff hM).1 hbal.exAnte
  have e2 := (isExAnteBalanced_iff hM').1 hbal'.exAnte
  have e3 : ∫ θ, M'.q θ * tradeGain θ ∂prior D = ∫ θ, efficientTrade θ * tradeGain θ ∂prior D :=
    (efficientTrade_max hM'.rule).2.2 h.ae_eq
  obtain ⟨h1, h2⟩ := efficientTrade_max hM.rule
  refine ⟨fun θ hθ => ?_, ?_, ?_⟩
  · have := (claim_3_4_first_best_pointwise h hθ (hM.rule.mem_Icc θ hθ)).1
    rw [equation_3_60, equation_3_60, hbal θ hθ, hbal' θ hθ]
    simp only [tradeGain] at this
    linarith
  · rw [welfare_eq hM, welfare_eq hM', e1, e2, e3]
    linarith
  · rw [welfare_eq hM, welfare_eq hM', e1, e2, e3, ← h2]
    constructor <;> intro h <;> linarith

/-! ### Dominant strategies -/

/-- Truth telling is optimal for each trader whatever the type of the other trader. -/
def IsDominant (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  (∀ b ∈ Set.Icc (D 1).lo (D 1).hi, ∀ x ∈ Set.Icc (D 0).lo (D 0).hi,
      ∀ z ∈ Set.Icc (D 0).lo (D 0).hi, x * (1 - M.q ![z, b]) + M.tS ![z, b] ≤
        x * (1 - M.q ![x, b]) + M.tS ![x, b]) ∧
    ∀ s ∈ Set.Icc (D 0).lo (D 0).hi, ∀ x ∈ Set.Icc (D 1).lo (D 1).hi,
      ∀ z ∈ Set.Icc (D 1).lo (D 1).hi, x * M.q ![s, z] - M.tB ![s, z] ≤
        x * M.q ![s, x] - M.tB ![s, x]

/-- Both traders gain from participation at every type vector. -/
def IsExPostIR (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  ∀ θ, IsProfile D θ → θ 0 ≤ θ 0 * (1 - M.q θ) + M.tS θ ∧ 0 ≤ θ 1 * M.q θ - M.tB θ

theorem seller_utility (hM : M.IsAdmissible D) (x : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (D 0).lo (D 0).hi) :
    Integrable (fun y : Fin 2 → ℝ => x * (1 - M.q ![z, y 1]) + M.tS ![z, y 1]) (prior D) ∧
      ∫ y, (x * (1 - M.q ![z, y 1]) + M.tS ![z, y 1]) ∂prior D =
        x * (1 - M.QS D z) + M.TS D z := by
  have := isProbabilityMeasure_prior D
  have h1 := (hM.rule.isAdmissibleRule.integrable_interim hz).neg
  have h2 := hM.interim_tS hz
  simp only [update_zero, tradeAlloc, Matrix.cons_val_zero, Pi.neg_def, neg_neg] at h1 h2
  have h3 : Integrable (fun y : Fin 2 → ℝ => x * (1 - M.q ![z, y 1])) (prior D) :=
    ((integrable_const 1).sub h1).const_mul x
  refine ⟨h3.add h2, ?_⟩
  rw [integral_add h3 h2, integral_const_mul, integral_sub (integrable_const 1) h1]
  simp [QS, TS, interimMean, update_zero]

theorem buyer_utility (hM : M.IsAdmissible D) (x : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (D 1).lo (D 1).hi) :
    Integrable (fun y : Fin 2 → ℝ => x * M.q ![y 0, z] - M.tB ![y 0, z]) (prior D) ∧
      ∫ y, (x * M.q ![y 0, z] - M.tB ![y 0, z]) ∂prior D = x * M.QB D z - M.TB D z := by
  have h1 := hM.rule.isAdmissibleRule.integrable_interim hz
  have h2 := hM.interim_tB hz
  simp only [update_one, tradeAlloc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  refine ⟨(h1.const_mul x).sub h2, ?_⟩
  rw [integral_sub (h1.const_mul x) h2, integral_const_mul]
  simp only [QB, TB, interimMean, update_one]

theorem IsDominant.isIC (hM : M.IsAdmissible D) (h : M.IsDominant D) : M.IsIC D := by
  refine ⟨fun x hx z hz => ?_, fun x hx z hz => ?_⟩
  · obtain ⟨a1, a2⟩ := seller_utility hM x hz
    obtain ⟨b1, b2⟩ := seller_utility hM x hx
    rw [US, ← a2, mul_comm, add_comm (M.TS D x), mul_comm, mul_comm (1 - M.QS D x), ← b2]
    exact integral_mono_ae a1 b1 ((ae_isProfile D).mono fun y hy => h.1 _ (hy 1) x hx z hz)
  · obtain ⟨a1, a2⟩ := buyer_utility hM x hz
    obtain ⟨b1, b2⟩ := buyer_utility hM x hx
    rw [UB, ← a2, mul_comm, ← b2]
    exact integral_mono_ae a1 b1 ((ae_isProfile D).mono fun y hy => h.2 _ (hy 0) x hx z hz)

theorem IsExPostIR.isIR (hM : M.IsAdmissible D) (h : M.IsExPostIR D) : M.IsIR D := by
  have := isProbabilityMeasure_prior D
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨b1, b2⟩ := seller_utility hM x hx
    rw [US, add_comm, mul_comm, ← b2]
    have h1 := integral_mono_ae (integrable_const x) b1 ((ae_isProfile D).mono fun y hy => by
      simpa using (h ![x, y 1] (isProfile_two.2 ⟨by simpa using hx, by simpa using hy 1⟩)).1)
    simpa using h1
  · obtain ⟨b1, b2⟩ := buyer_utility hM x hx
    rw [UB, mul_comm, ← b2]
    refine integral_nonneg_of_ae ((ae_isProfile D).mono fun y hy => ?_)
    simpa using (h ![y 0, x] (isProfile_two.2 ⟨by simpa using hy 0, by simpa using hx⟩)).2

end TradeMechanism

/-! ### Posted prices -/

/-- The designer offers the seller the price `p` and the buyer the price `r`; the good is traded iff
both accept, `θ_S ≤ p` and `r ≤ θ_B`. -/
noncomputable def tradePrices (p r : ℝ) : TradeMechanism where
  q := {θ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1
  tS θ := p * {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1 θ
  tB θ := r * {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1 θ

theorem tradePrices_q (p r : ℝ) (θ : Fin 2 → ℝ) :
    (tradePrices p r).q θ = if θ 0 ≤ p ∧ r ≤ θ 1 then 1 else 0 := by
  simp [tradePrices, Set.indicator_apply]

theorem tradePrices_t (p r : ℝ) (θ : Fin 2 → ℝ) :
    (tradePrices p r).tS θ = (if θ 0 ≤ p ∧ r ≤ θ 1 then p else 0) ∧
      (tradePrices p r).tB θ = if θ 0 ≤ p ∧ r ≤ θ 1 then r else 0 := by
  simp [tradePrices, Set.indicator_apply]

/-- Trade at two posted prices is deterministic, incentive compatible (in dominant strategies) and
individually rational (at every type vector). -/
theorem tradePrices_spec (D : Fin 2 → TypeDensity) (p r : ℝ) :
    (tradePrices p r).IsAdmissible D ∧ IsYesNo D (tradePrices p r).q ∧
      (tradePrices p r).IsDominant D ∧ (tradePrices p r).IsExPostIR D ∧
      (tradePrices p r).IsIC D ∧ (tradePrices p r).IsIR D := by
  have hS : MeasurableSet {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le measurable_const (measurable_pi_apply 1))
  have hm : ∀ c : ℝ, Measurable fun θ : Fin 2 → ℝ =>
      c * {θ : Fin 2 → ℝ | θ 0 ≤ p ∧ r ≤ θ 1}.indicator 1 θ := fun c =>
    (measurable_one.indicator hS).const_mul c
  have hA : (tradePrices p r).IsAdmissible D := by
    refine TradeMechanism.isAdmissible_of_bdd (isTradeRule_indicator hS).1 (hm p) (hm r)
      (B := |p| + |r|) fun θ _ => ?_
    rw [(tradePrices_t p r θ).1, (tradePrices_t p r θ).2]
    have h1 := abs_nonneg p
    have h2 := abs_nonneg r
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · rw [abs_zero]; exact ⟨by linarith, by linarith⟩
  have hdom : (tradePrices p r).IsDominant D := by
    refine ⟨fun b _ x _ z _ => ?_, fun s _ x _ z _ => ?_⟩
    · simp only [tradePrices_q, (tradePrices_t p r _).1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs with h1 h2 h2
      · linarith
      · have : p < x := by by_contra h; exact h2 ⟨not_lt.1 h, h1.2⟩
        linarith
      · linarith [h2.1]
      · linarith
    · simp only [tradePrices_q, (tradePrices_t p r _).2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      split_ifs with h1 h2 h2
      · linarith
      · have : x < r := by by_contra h; exact h2 ⟨h1.1, not_lt.1 h⟩
        linarith
      · linarith [h2.2]
      · linarith
  have hir : (tradePrices p r).IsExPostIR D := by
    intro θ _
    rw [tradePrices_q, (tradePrices_t p r θ).1, (tradePrices_t p r θ).2]
    split_ifs with h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp
  exact ⟨hA, (isTradeRule_indicator hS).2, hdom, hir, hdom.isIC hA, hir.isIR hA⟩

/-- The designer announces the price `p`; the good is traded at this price iff `θ_S ≤ p ≤ θ_B`. -/
noncomputable abbrev tradePostedPrice (p : ℝ) : TradeMechanism := tradePrices p p

/-- Trade at one posted price is also ex post budget balanced. -/
theorem tradePostedPrice_spec (D : Fin 2 → TypeDensity) (p : ℝ) :
    (tradePostedPrice p).IsAdmissible D ∧ IsYesNo D (tradePostedPrice p).q ∧
      (tradePostedPrice p).IsDominant D ∧ (tradePostedPrice p).IsExPostIR D ∧
      (tradePostedPrice p).IsIC D ∧ (tradePostedPrice p).IsIR D ∧
      (tradePostedPrice p).IsBalanced D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tradePrices_spec D p p
  exact ⟨h1, h2, h3, h4, h5, h6, fun _ _ => rfl⟩

/-! ### The pivot mechanism -/

/-- **Definition 3.10** (Börgers, p. 66): the pivot mechanism, with the first-best rule `q*` and
`t_S(θ) = q*(hi_S, θ_B) hi_S + (q*(θ) - q*(hi_S, θ_B)) θ_B`,
`t_B(θ) = q*(θ_S, lo_B) lo_B + (q*(θ) - q*(θ_S, lo_B)) θ_S`. -/
noncomputable def tradePivot (D : Fin 2 → TypeDensity) : TradeMechanism where
  q := efficientTrade
  tS θ := efficientTrade ![(D 0).hi, θ 1] * (D 0).hi +
    (efficientTrade θ - efficientTrade ![(D 0).hi, θ 1]) * θ 1
  tB θ := efficientTrade ![θ 0, (D 1).lo] * (D 1).lo +
    (efficientTrade θ - efficientTrade ![θ 0, (D 1).lo]) * θ 0

theorem efficientTrade_mem (θ : Fin 2 → ℝ) : efficientTrade θ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt (θ 0) (θ 1) with h | h
  · rw [efficientTrade_of_le h]; simp
  · rw [efficientTrade_of_lt h]; simp

theorem measurable_efficientTrade : Measurable efficientTrade :=
  measurable_one.indicator (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1))

theorem efficientTrade_mul_le (θ : Fin 2 → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * (θ 1 - θ 0) ≤ efficientTrade θ * (θ 1 - θ 0) := by
  rcases le_or_gt (θ 0) (θ 1) with h | h
  · rw [efficientTrade_of_le h]
    exact mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.2 h)
  · rw [efficientTrade_of_lt h]
    exact mul_le_mul_of_nonpos_right hx.1 (sub_neg.2 h).le

theorem tradePivot_isAdmissible (D : Fin 2 → TypeDensity) : (tradePivot D).IsAdmissible D := by
  have m0 : Measurable fun θ : Fin 2 → ℝ => efficientTrade ![(D 0).hi, θ 1] :=
    measurable_efficientTrade.comp ((measurable_pair_right _).comp (measurable_pi_apply 1))
  have m1 : Measurable fun θ : Fin 2 → ℝ => efficientTrade ![θ 0, (D 1).lo] :=
    measurable_efficientTrade.comp ((measurable_pair_left _).comp (measurable_pi_apply 0))
  have key : ∀ {a b x y C : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → |x| ≤ C → |y| ≤ C →
      |a * x + (b - a) * y| ≤ C + C := by
    intro a b x y C ha hb hx hy
    have h1 : |a| ≤ 1 := abs_le.2 ⟨by linarith [ha.1], ha.2⟩
    have h2 : |b - a| ≤ 1 := abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_mul h1 hx (abs_nonneg _) zero_le_one).trans (one_mul C).le
    · exact (mul_le_mul h2 hy (abs_nonneg _) zero_le_one).trans (one_mul C).le
  set C := (|(D 0).lo| + |(D 0).hi|) + (|(D 1).lo| + |(D 1).hi|)
  have c0 : ∀ x ∈ Set.Icc (D 0).lo (D 0).hi, |x| ≤ C := fun x hx =>
    (MWG.MechanismDesign.re_abs_le_of_mem hx).trans (le_add_of_nonneg_right (by positivity))
  have c1 : ∀ x ∈ Set.Icc (D 1).lo (D 1).hi, |x| ≤ C := fun x hx =>
    (MWG.MechanismDesign.re_abs_le_of_mem hx).trans (le_add_of_nonneg_left (by positivity))
  refine TradeMechanism.isAdmissible_of_bdd (efficientTrade_isTradeRule D).1
    ((m0.mul_const _).add ((measurable_efficientTrade.sub m0).mul (measurable_pi_apply 1)))
    ((m1.mul_const _).add ((measurable_efficientTrade.sub m1).mul (measurable_pi_apply 0)))
    (B := C + C) fun θ hθ => ⟨?_, ?_⟩
  · exact key (efficientTrade_mem _) (efficientTrade_mem _) (c0 _ (hi_mem _)) (c1 _ (hθ 1))
  · exact key (efficientTrade_mem _) (efficientTrade_mem _) (c1 _ (lo_mem _)) (c0 _ (hθ 0))

/-- **(3.62)** (Börgers, pp. 67-68): in the pivot mechanism each trader's utility is the social
surplus at the reported types, evaluated with her own true type, plus a term that does not depend
on her report. -/
theorem equation_3_62 (D : Fin 2 → TypeDensity) (x z b : ℝ) :
    x * (1 - (tradePivot D).q ![z, b]) + (tradePivot D).tS ![z, b] =
        efficientTrade ![z, b] * (b - x) + (x + efficientTrade ![(D 0).hi, b] * ((D 0).hi - b)) ∧
      x * (tradePivot D).q ![b, z] - (tradePivot D).tB ![b, z] =
        efficientTrade ![b, z] * (x - b) - efficientTrade ![b, (D 1).lo] * ((D 1).lo - b) := by
  simp only [tradePivot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> ring

/-- **Lemma 3.9** (Börgers, p. 67). The pivot mechanism is incentive compatible and individually
rational. Truth telling is optimal whatever the type of the other trader; the highest type of the
seller gets `hi_S` and the lowest type of the buyer gets zero, again whatever the type of the other
trader (the book has the lowest type of the seller and the highest type of the buyer on p. 67, and
the correct types in the proof). -/
theorem lemma_3_9 (D : Fin 2 → TypeDensity) :
    (tradePivot D).IsIC D ∧ (tradePivot D).IsIR D ∧ (tradePivot D).IsDominant D ∧
      (tradePivot D).IsExPostIR D ∧
      (∀ b, (D 0).hi * (1 - (tradePivot D).q ![(D 0).hi, b]) + (tradePivot D).tS ![(D 0).hi, b] =
        (D 0).hi) ∧
      ∀ s, (D 1).lo * (tradePivot D).q ![s, (D 1).lo] - (tradePivot D).tB ![s, (D 1).lo] = 0 := by
  have hA := tradePivot_isAdmissible D
  have hdom : (tradePivot D).IsDominant D := by
    refine ⟨fun b _ x _ z _ => ?_, fun s _ x _ z _ => ?_⟩
    · rw [(equation_3_62 D x z b).1, (equation_3_62 D x x b).1]
      have := efficientTrade_mul_le ![x, b] (efficientTrade_mem ![z, b])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
    · rw [(equation_3_62 D x z s).2, (equation_3_62 D x x s).2]
      have := efficientTrade_mul_le ![s, x] (efficientTrade_mem ![s, z])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      linarith
  have hhi : ∀ b, (D 0).hi * (1 - (tradePivot D).q ![(D 0).hi, b]) +
      (tradePivot D).tS ![(D 0).hi, b] = (D 0).hi := fun b => by
    rw [(equation_3_62 D _ _ b).1]; ring
  have hlo : ∀ s, (D 1).lo * (tradePivot D).q ![s, (D 1).lo] -
      (tradePivot D).tB ![s, (D 1).lo] = 0 := fun s => by
    rw [(equation_3_62 D _ _ s).2]; ring
  have hir : (tradePivot D).IsExPostIR D := by
    intro θ hθ
    have e : θ = ![θ 0, θ 1] := by funext j; fin_cases j <;> rfl
    constructor
    · -- truth telling is at least as good as the report `hi_S`
      have h1 := hdom.1 _ (hθ 1) _ (hθ 0) _ (hi_mem _)
      have h2 := hhi (θ 1)
      have h3 := mul_nonneg (sub_nonneg.2 (hθ 0).2) (efficientTrade_mem ![(D 0).hi, θ 1]).1
      have h4 : (tradePivot D).q ![(D 0).hi, θ 1] = efficientTrade ![(D 0).hi, θ 1] := rfl
      rw [← e] at h1
      rw [h4] at h1 h2
      linarith
    · have h1 := hdom.2 _ (hθ 0) _ (hθ 1) _ (lo_mem _)
      have h2 := hlo (θ 0)
      have h3 := mul_nonneg (sub_nonneg.2 (hθ 1).1) (efficientTrade_mem ![θ 0, (D 1).lo]).1
      have h4 : (tradePivot D).q ![θ 0, (D 1).lo] = efficientTrade ![θ 0, (D 1).lo] := rfl
      rw [← e] at h1
      rw [h4] at h1 h2
      linarith
  exact ⟨hdom.isIC hA, hir.isIR hA, hdom, hir, hhi, hlo⟩

/-- In the pivot mechanism the individual rationality constraints of the highest type of the seller
and the lowest type of the buyer hold with equality (corrected from p. 67). -/
theorem tradePivot_binds (D : Fin 2 → TypeDensity) :
    (tradePivot D).US D (D 0).hi = (D 0).hi ∧ (tradePivot D).UB D (D 1).lo = 0 := by
  have := isProbabilityMeasure_prior D
  have hA := tradePivot_isAdmissible D
  obtain ⟨-, -, -, -, h1, h2⟩ := lemma_3_9 D
  constructor
  · rw [TradeMechanism.US, add_comm, mul_comm,
      ← (TradeMechanism.seller_utility hA _ (hi_mem _)).2]
    simp [h1]
  · rw [TradeMechanism.UB, mul_comm, ← (TradeMechanism.buyer_utility hA _ (lo_mem _)).2]
    simp [h2]

theorem tradePivot_surplus (D : Fin 2 → TypeDensity) :
    (tradePivot D).surplus D = ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D :=
  (TradeMechanism.surplus_le (tradePivot_isAdmissible D) (lemma_3_9 D).1 (lemma_3_9 D).2.1).2.2
    (tradePivot_binds D)

/-- **Lemma 3.10** (Börgers, pp. 67-68). Among the incentive compatible and individually rational
mechanisms with a first-best trading rule the pivot mechanism has the largest expected difference
between the buyer's payment and the seller's receipt. -/
theorem lemma_3_10 {M : TradeMechanism} (hM : M.IsAdmissible D) (hq : IsEfficientRule D M.q)
    (hIC : M.IsIC D) (hIR : M.IsIR D) : M.surplus D ≤ (tradePivot D).surplus D := by
  rw [tradePivot_surplus]
  refine (TradeMechanism.surplus_le hM hIC hIR).1.trans (le_of_eq ?_)
  exact integral_congr_ae (hq.ae_eq.mono fun θ hθ => by simp only [hθ])

/-- The four cases in the proof of **Lemma 3.11** (Börgers, p. 68), and the case without trade: the
surplus `t_B(θ) - t_S(θ)` of the pivot mechanism, which the book calls the deficit. -/
theorem lemma_3_11_cases (D : Fin 2 → TypeDensity) (θ : Fin 2 → ℝ) (hθ : IsProfile D θ) :
    (efficientTrade θ = 0 → (tradePivot D).tB θ = 0 ∧ (tradePivot D).tS θ = 0) ∧
      (efficientTrade θ = 1 →
        (efficientTrade ![(D 0).hi, θ 1] = 1 → efficientTrade ![θ 0, (D 1).lo] = 1 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = (D 1).lo - (D 0).hi) ∧
        (efficientTrade ![(D 0).hi, θ 1] = 1 → efficientTrade ![θ 0, (D 1).lo] = 0 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = θ 0 - (D 0).hi) ∧
        (efficientTrade ![(D 0).hi, θ 1] = 0 → efficientTrade ![θ 0, (D 1).lo] = 1 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = (D 1).lo - θ 1) ∧
        (efficientTrade ![(D 0).hi, θ 1] = 0 → efficientTrade ![θ 0, (D 1).lo] = 0 →
          (tradePivot D).tB θ - (tradePivot D).tS θ = θ 0 - θ 1)) := by
  refine ⟨fun h => ?_, fun h => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩⟩
  · have h0 : θ 1 < θ 0 := by
      by_contra h'
      rw [efficientTrade_of_le (not_lt.1 h')] at h
      exact one_ne_zero h
    have h1 : efficientTrade ![(D 0).hi, θ 1] = 0 :=
      efficientTrade_of_lt (by simpa using h0.trans_le (hθ 0).2)
    have h2 : efficientTrade ![θ 0, (D 1).lo] = 0 :=
      efficientTrade_of_lt (by simpa using (hθ 1).1.trans_lt h0)
    simp [tradePivot, h, h1, h2]
  all_goals
    simp only [tradePivot, h, h1, h2]
    ring

theorem tradePivot_surplus_nonpos (h : (D 1).lo ≤ (D 0).hi) {θ : Fin 2 → ℝ} (hθ : IsProfile D θ) :
    (tradePivot D).tB θ - (tradePivot D).tS θ ≤ 0 := by
  have h01 : ∀ θ, efficientTrade θ = 0 ∨ efficientTrade θ = 1 := fun θ => by
    rcases le_or_gt (θ 0) (θ 1) with h | h
    · exact Or.inr (efficientTrade_of_le h)
    · exact Or.inl (efficientTrade_of_lt h)
  obtain ⟨c0, c1⟩ := lemma_3_11_cases D θ hθ
  rcases h01 θ with h1 | h1
  · rw [(c0 h1).1, (c0 h1).2, sub_zero]
  obtain ⟨d1, d2, d3, d4⟩ := c1 h1
  have h2 : θ 0 ≤ θ 1 := by
    by_contra h'
    rw [efficientTrade_of_lt (not_le.1 h')] at h1
    exact zero_ne_one h1
  rcases h01 ![(D 0).hi, θ 1] with h3 | h3 <;> rcases h01 ![θ 0, (D 1).lo] with h4 | h4
  · rw [d4 h3 h4]; linarith
  · rw [d3 h3 h4]; linarith [(hθ 1).1]
  · rw [d2 h3 h4]; linarith [(hθ 0).2]
  · rw [d1 h3 h4]; linarith

/-- **Lemma 3.11** (Börgers, p. 68). If `lo_B < hi_S` and `lo_S < hi_B`, the pivot mechanism has an
expected deficit. The deficit is positive where `max lo < θ_S < θ_B < min hi`; the book prints
`θ_S > θ_B`, where there is no trade and no transfer. -/
theorem lemma_3_11 (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi) :
    (tradePivot D).surplus D < 0 := by
  have hA := tradePivot_isAdmissible D
  have hle : ∀ᵐ θ ∂prior D, (tradePivot D).tB θ - (tradePivot D).tS θ ≤ 0 :=
    (ae_isProfile D).mono fun θ hθ => tradePivot_surplus_nonpos h1.le hθ
  refine lt_of_le_of_ne (integral_nonpos_of_ae hle) fun h0 => ?_
  have hint : Integrable (fun θ => (tradePivot D).tS θ - (tradePivot D).tB θ) (prior D) :=
    hA.integrable_tS.sub hA.integrable_tB
  have h3 : ∫ θ, ((tradePivot D).tS θ - (tradePivot D).tB θ) ∂prior D = 0 := by
    have e : ∀ θ, (tradePivot D).tS θ - (tradePivot D).tB θ =
        -((tradePivot D).tB θ - (tradePivot D).tS θ) := fun θ => by ring
    simp only [e]
    rw [integral_neg]
    exact neg_eq_zero.2 h0
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun θ hθ => by
    simp only [Pi.zero_apply]; linarith) hint).1 h3
  have h5 : max (D 0).lo (D 1).lo < min (D 0).hi (D 1).hi :=
    max_lt (lt_min (D 0).lo_lt_hi h2) (lt_min h1 (D 1).lo_lt_hi)
  obtain ⟨m, h6, h7⟩ := exists_between h5
  obtain ⟨θ, h8, h9, h10⟩ := exists_types_in_rect (D := D) (le_max_left _ _) h6
    (h7.le.trans (min_le_left _ _)) ((le_max_right _ _).trans h6.le) h7 (min_le_right _ _)
    (h4.and (ae_isProfile D))
  have h11 : θ 0 < θ 1 := h8.2.trans h9.1
  have h12 := ((lemma_3_11_cases D θ h10.2).2 (efficientTrade_of_le h11.le)).2.2.2
    (efficientTrade_of_lt (by simpa using h9.2.trans_le (min_le_left _ _)))
    (efficientTrade_of_lt (by simpa using (le_max_right _ _).trans_lt h8.1))
  have h13 : (tradePivot D).tS θ - (tradePivot D).tB θ = 0 := h10.1
  linarith

/-- With overlapping intervals the first-best rule violates the budget constraint (3.68). -/
theorem efficientTrade_virtual_neg (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi) :
    ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D < 0 := by
  rw [← tradePivot_surplus]
  exact lemma_3_11 h1 h2

/-! ### Proposition 3.12 -/

/-- **Proposition 3.12** (Myerson-Satterthwaite; Börgers, p. 66) for every first-best rule, whatever
its decision in the case of equal values. If `lo_B < hi_S` and `lo_S < hi_B`, no incentive
compatible, individually rational mechanism with such a rule is budget balanced, not even ex ante
(and the receipts exceed the payments in expectation). -/
theorem proposition_3_12_ties (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    {M : TradeMechanism} (hM : M.IsAdmissible D) (hq : M.q =ᵐ[prior D] efficientTrade)
    (hIC : M.IsIC D) (hIR : M.IsIR D) :
    M.surplus D < 0 ∧ ¬M.IsExAnteBalanced D ∧ ¬M.IsBalanced D := by
  have h : M.surplus D < 0 := by
    refine (TradeMechanism.surplus_le hM hIC hIR).1.trans_lt (lt_of_eq_of_lt ?_
      (efficientTrade_virtual_neg h1 h2))
    exact integral_congr_ae (hq.mono fun θ hθ => by simp only [hθ])
  have h' : ¬M.IsExAnteBalanced D := fun hb =>
    h.ne ((TradeMechanism.isExAnteBalanced_iff hM).1 hb)
  exact ⟨h, h', fun hb => h' hb.exAnte⟩

/-- The "if" part of Proposition 3.12 (Börgers, p. 66): trade at any price in `[hi_S, lo_B]` in the
first case, no trade in the second case. If `hi_B = lo_S`, the posted price at this value trades
only at the one type vector with equal values, as (3.61) requires. -/
theorem proposition_3_12_if (D : Fin 2 → TypeDensity) :
    (∀ p ∈ Set.Icc (D 0).hi (D 1).lo, ∀ θ, IsProfile D θ →
        (tradePostedPrice p).q θ = efficientTrade θ ∧ (tradePostedPrice p).q θ = 1) ∧
      ((D 1).hi ≤ (D 0).lo → ∀ θ, IsProfile D θ →
        (tradePostedPrice (D 0).lo).q θ = efficientTrade θ ∧
          (θ 0 ≠ θ 1 → (tradePostedPrice (D 0).lo).q θ = 0)) := by
  refine ⟨fun p hp θ hθ => ?_, fun h θ hθ => ?_⟩
  · have h1 : θ 0 ≤ p := (hθ 0).2.trans hp.1
    have h2 : p ≤ θ 1 := hp.2.trans (hθ 1).1
    rw [tradePrices_q, efficientTrade_of_le (h1.trans h2)]
    simp [h1, h2]
  · rw [tradePrices_q]
    have h3 : θ 1 ≤ θ 0 := (hθ 1).2.trans (h.trans (hθ 0).1)
    rcases h3.eq_or_lt with h4 | h4
    · have h5 : θ 0 = (D 0).lo := le_antisymm (by linarith [(hθ 1).2]) (hθ 0).1
      rw [efficientTrade_of_le h4.ge]
      simp [h4, h5]
    · have h5 : ¬(θ 0 ≤ (D 0).lo ∧ (D 0).lo ≤ θ 1) := fun h5 => by linarith [h5.1, h5.2]
      rw [efficientTrade_of_lt h4]
      simp [h5]

/-- **Proposition 3.12** (Myerson and Satterthwaite; Börgers, p. 66). An incentive compatible,
individually rational and ex post budget balanced direct mechanism with the decision rule `q*` of
(3.61) exists iff `lo_B ≥ hi_S` or `lo_S ≥ hi_B`. -/
theorem proposition_3_12 (D : Fin 2 → TypeDensity) :
    (∃ M : TradeMechanism, M.IsAdmissible D ∧ (∀ θ, IsProfile D θ → M.q θ = efficientTrade θ) ∧
      M.IsIC D ∧ M.IsIR D ∧ M.IsBalanced D) ↔ (D 0).hi ≤ (D 1).lo ∨ (D 1).hi ≤ (D 0).lo := by
  constructor
  · rintro ⟨M, hM, hq, hIC, hIR, hb⟩
    by_contra h
    push Not at h
    exact (proposition_3_12_ties h.1 h.2 hM ((ae_isProfile D).mono hq) hIC hIR).2.2 hb
  · obtain ⟨h1, h2⟩ := proposition_3_12_if D
    rintro (h | h)
    · obtain ⟨a1, -, -, -, a2, a3, a4⟩ := tradePostedPrice_spec D (D 0).hi
      exact ⟨_, a1, fun θ hθ => (h1 _ ⟨le_rfl, h⟩ θ hθ).1, a2, a3, a4⟩
    · obtain ⟨a1, -, -, -, a2, a3, a4⟩ := tradePostedPrice_spec D (D 0).lo
      exact ⟨_, a1, fun θ hθ => (h2 h θ hθ).1, a2, a3, a4⟩

/-! ### Problem (b): two of the three properties -/

/-- **Problem (b)** of Section 3.6 for trade (Börgers, p. 75): the first-best rule with incentive
compatibility and individual rationality, but without budget balance. -/
theorem problem_3_b_trade_ic_ir (D : Fin 2 → TypeDensity) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.q = efficientTrade ∧ M.IsIC D ∧ M.IsIR D :=
  ⟨tradePivot D, tradePivot_isAdmissible D, rfl, (lemma_3_9 D).1, (lemma_3_9 D).2.1⟩

/-- **Problem (b)** for trade: the first-best rule with incentive compatibility and ex post budget
balance, but without individual rationality. The expected deficit of the pivot mechanism is charged
to the seller, and the budget is then balanced at every type vector as in Proposition 3.6. -/
theorem problem_3_b_trade_ic_bb (D : Fin 2 → TypeDensity) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.q = efficientTrade ∧ M.IsIC D ∧ M.IsBalanced D := by
  have hA := tradePivot_isAdmissible D
  have h1 := TradeMechanism.shift_isAdmissible hA ((tradePivot D).surplus D) 0
  have h2 : ((tradePivot D).shift ((tradePivot D).surplus D) 0).surplus D = 0 := by
    rw [TradeMechanism.shift_surplus hA]; ring
  obtain ⟨M', a1, a2, a3, -, -, a4, -⟩ := TradeMechanism.claim_3_4_exante_to_expost h1
    ((TradeMechanism.isExAnteBalanced_iff h1).2 h2)
  exact ⟨M', a1, a2, a4.2 ((TradeMechanism.shift_isIC hA _ _).2 (lemma_3_9 D).1), fun θ _ => a3 θ⟩

/-- Trade whenever it is efficient, at the price halfway between the reported values. -/
noncomputable def splitDifference : TradeMechanism where
  q := efficientTrade
  tS θ := (θ 0 + θ 1) / 2 * efficientTrade θ
  tB θ := (θ 0 + θ 1) / 2 * efficientTrade θ

/-- **Problem (b)** for trade: the first-best rule with individual rationality (at every type
vector) and ex post budget balance, but without incentive compatibility. -/
theorem problem_3_b_trade_ir_bb (D : Fin 2 → TypeDensity) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.q = efficientTrade ∧ M.IsIR D ∧ M.IsExPostIR D ∧
      M.IsBalanced D := by
  have hm : Measurable fun θ : Fin 2 → ℝ => (θ 0 + θ 1) / 2 * efficientTrade θ :=
    (((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2).mul
      measurable_efficientTrade
  have hA : splitDifference.IsAdmissible D := by
    refine TradeMechanism.isAdmissible_of_bdd (efficientTrade_isTradeRule D).1 hm hm
      (B := (|(D 0).lo| + |(D 0).hi| + (|(D 1).lo| + |(D 1).hi|)) / 2) fun θ hθ => ?_
    have h : |(θ 0 + θ 1) / 2 * efficientTrade θ| ≤
        (|(D 0).lo| + |(D 0).hi| + (|(D 1).lo| + |(D 1).hi|)) / 2 := by
      have h0 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 0)
      have h1 := MWG.MechanismDesign.re_abs_le_of_mem (hθ 1)
      rw [abs_mul, abs_of_nonneg (efficientTrade_mem θ).1]
      refine (mul_le_of_le_one_right (abs_nonneg _) (efficientTrade_mem θ).2).trans ?_
      rw [abs_div, abs_two]
      linarith [abs_add_le (θ 0) (θ 1)]
    exact ⟨h, h⟩
  have hir : splitDifference.IsExPostIR D := by
    intro θ _
    simp only [splitDifference]
    rcases le_or_gt (θ 0) (θ 1) with h | h
    · rw [efficientTrade_of_le h]
      exact ⟨by linarith, by linarith⟩
    · rw [efficientTrade_of_lt h]
      simp
  exact ⟨_, hA, rfl, hir.isIR hA, hir, fun _ _ => rfl⟩

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Second-best bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.4.3 (pp. 69-71).

* `Assumption33`: `ψ_S` and `ψ_B` are increasing, in the weak sense.
* `discountedTrade D l`: the rule (3.70) with the multiplier `l`; `discountedTrade_iff` relates it
  to `lagrangeRule`, `Assumption33.ties_multiplier` shows that its ties have probability zero.
* `IsFeasible`, `IsSecondBest`: the mechanism maximises expected welfare among all incentive
  compatible, individually rational and ex ante budget balanced mechanisms.
* `equation_3_69`, `claim_3_4_multiplier_pos`, `proposition_3_13_multiplier`: the Kuhn-Tucker
  conditions, and a positive multiplier for which the budget constraint binds.
* `proposition_3_13_if` ("if"), `proposition_3_13` (an exact characterisation, with the rule
  determined outside a set of probability zero), `proposition_3_13_exists`,
  `proposition_3_13_unique`; `proposition_3_13_printed_false`: "only if, for all `θ`" is false.
* `claim_3_4_less_trade_than_first_best`: the remark after the proposition.

The rules `q` may be random; the optimal rule is deterministic, so that the restriction
`q ∈ {0, 1}` of the book does not matter (`proposition_3_13_deterministic`).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {D : Fin 2 → TypeDensity}

/-! ### Regularity and monotone rules -/

/-- **Assumption 3.3** (Börgers, p. 70): the distributions are regular, that is,
`ψ_S(x) = x + F_S(x) / f_S(x)` and `ψ_B(x) = x - (1 - F_B(x)) / f_B(x)` are increasing. -/
structure Assumption33 (D : Fin 2 → TypeDensity) : Prop where
  seller : MonotoneOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi)
  buyer : MonotoneOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi)

theorem virtualValue_le (E : TypeDensity) {x : ℝ} (hx : x ∈ Set.Icc E.lo E.hi) :
    E.virtualValue x ≤ x := by
  have := div_nonneg (sub_nonneg.2 (MWG.MechanismDesign.mss_cdf_mem E x).2) (E.dens_pos x hx).le
  rw [TypeDensity.virtualValue]
  linarith

theorem le_virtualCost (E : TypeDensity) {x : ℝ} (hx : x ∈ Set.Icc E.lo E.hi) :
    x ≤ E.virtualCost x := by
  have := div_nonneg (MWG.MechanismDesign.mss_cdf_mem E x).1 (E.dens_pos x hx).le
  rw [TypeDensity.virtualCost]
  linarith

/-- The gains from trade in terms of virtual values are at most the true gains. -/
theorem virtualGain_le {θ : Fin 2 → ℝ} (hθ : IsProfile D θ) : virtualGain D θ ≤ tradeGain θ :=
  sub_le_sub (virtualValue_le _ (hθ 1)) (le_virtualCost _ (hθ 0))

/-- If trade at `(s, b)` implies trade for every lower type of the seller and every higher type of
the buyer, `Q_S` is decreasing and `Q_B` is increasing. -/
theorem monotone_trade_set {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (h : ∀ s ∈ Set.Icc (D 0).lo (D 0).hi, ∀ s' ∈ Set.Icc (D 0).lo (D 0).hi,
      ∀ b ∈ Set.Icc (D 1).lo (D 1).hi, ∀ b' ∈ Set.Icc (D 1).lo (D 1).hi, s' ≤ s → b ≤ b' →
        ![s, b] ∈ S → ![s', b'] ∈ S) :
    AntitoneOn (interimMean D 0 (S.indicator 1)) (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (interimMean D 1 (S.indicator 1)) (Set.Icc (D 1).lo (D 1).hi) := by
  have hr := (isTradeRule_indicator (D := D) hS).1
  have key : ∀ θ θ' : Fin 2 → ℝ, (θ ∈ S → θ' ∈ S) →
      S.indicator (1 : (Fin 2 → ℝ) → ℝ) θ ≤ S.indicator 1 θ' := by
    intro θ θ' h1
    by_cases h2 : θ ∈ S
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h1 h2)]; simp
    · rw [Set.indicator_of_notMem h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  exact ⟨hr.antitoneOn_seller fun b hb x hx y hy hxy => key _ _ (h y hy x hx b hb b hb hxy le_rfl),
    hr.monotoneOn_buyer fun s hs x hx y hy hxy => key _ _ (h s hs s hs x hx y hy le_rfl hxy)⟩

/-- If `f` is strictly increasing in the buyer's type, `f(θ_B)` almost surely differs from every
function of the seller's type. -/
theorem ae_ne_of_strictMonoOn {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hs : StrictMonoOn f (Set.Icc (D 1).lo (D 1).hi)) : ∀ᵐ θ ∂prior D, f (θ 1) ≠ g (θ 0) := by
  refine ae_notMem_of_sections D 1 (S := {θ | f (θ 1) = g (θ 0)})
    (measurableSet_eq_fun (hf.comp (measurable_pi_apply 1)) (hg.comp (measurable_pi_apply 0)))
    (Eventually.of_forall fun y => ?_)
  have h1 : {z | Function.update y 1 z ∈ {θ : Fin 2 → ℝ | f (θ 1) = g (θ 0)}} ⊆
      (Set.Icc (D 1).lo (D 1).hi)ᶜ ∪ {z ∈ Set.Icc (D 1).lo (D 1).hi | f z = g (y 0)} := by
    intro z hz
    by_cases h : z ∈ Set.Icc (D 1).lo (D 1).hi
    · exact Or.inr ⟨h, by simpa [update_one] using hz⟩
    · exact Or.inl h
  refine measure_mono_null h1 (measure_union_null (D 1).measure_compl_Icc ?_)
  have h2 : {z ∈ Set.Icc (D 1).lo (D 1).hi | f z = g (y 0)}.Subsingleton :=
    fun a ha b hb => hs.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  rcases h2.eq_empty_or_singleton with h3 | ⟨a, h3⟩
  · rw [h3, measure_empty]
  · rw [h3, (D 1).measure_singleton]

/-! ### The rule (3.70) -/

/-- **(3.70)** (Börgers, p. 70): with `k = l / (1 + l)`, trade iff
`θ_B - k (1 - F_B(θ_B)) / f_B(θ_B) ≥ θ_S + k F_S(θ_S) / f_S(θ_S)`. -/
noncomputable def discountedTrade (D : Fin 2 → TypeDensity) (l : ℝ) : (Fin 2 → ℝ) → ℝ :=
  {θ | θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
    θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))}.indicator 1

/-- The condition in (3.70) says that `(θ_B - θ_S) + l (ψ_B(θ_B) - ψ_S(θ_S)) ≥ 0`. -/
theorem discountedTrade_iff (D : Fin 2 → TypeDensity) {l : ℝ} (hl : 0 < l) (θ : Fin 2 → ℝ) :
    θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
        θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1)) ↔
      0 ≤ tradeGain θ + l * virtualGain D θ := by
  have hp : 0 < 1 + l := by linarith
  have e : tradeGain θ + l * virtualGain D θ = (1 + l) *
      (θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1)) -
        (θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)))) := by
    simp only [tradeGain, virtualGain, TypeDensity.virtualValue, TypeDensity.virtualCost]
    generalize (D 0).cdf (θ 0) / (D 0).dens (θ 0) = x
    generalize (1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1) = y
    field_simp
    ring
  rw [e, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

theorem discountedTrade_of_nonneg {l : ℝ} (hl : 0 < l) {θ : Fin 2 → ℝ}
    (h : 0 ≤ tradeGain θ + l * virtualGain D θ) : discountedTrade D l θ = 1 :=
  Set.indicator_of_mem (s := {θ : Fin 2 → ℝ |
    θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
    θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))})
    ((discountedTrade_iff D hl θ).2 h) 1

theorem discountedTrade_of_neg {l : ℝ} (hl : 0 < l) {θ : Fin 2 → ℝ}
    (h : tradeGain θ + l * virtualGain D θ < 0) : discountedTrade D l θ = 0 :=
  Set.indicator_of_notMem (s := {θ : Fin 2 → ℝ |
    θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
    θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))})
    (fun h' => absurd ((discountedTrade_iff D hl θ).1 h') (not_le.2 h)) 1

theorem discountedTrade_measurableSet (D : Fin 2 → TypeDensity) (l : ℝ) :
    MeasurableSet {θ : Fin 2 → ℝ | θ 0 + l / (1 + l) * ((D 0).cdf (θ 0) / (D 0).dens (θ 0)) ≤
      θ 1 - l / (1 + l) * ((1 - (D 1).cdf (θ 1)) / (D 1).dens (θ 1))} := by
  have h0 : Measurable fun x => x + l / (1 + l) * ((D 0).cdf x / (D 0).dens x) :=
    measurable_id.add (((D 0).continuous_cdf.measurable.div (D 0).measurable_dens).const_mul _)
  have h1 : Measurable fun x => x - l / (1 + l) * ((1 - (D 1).cdf x) / (D 1).dens x) :=
    measurable_id.sub ((((continuous_const.sub (D 1).continuous_cdf).measurable).div
      (D 1).measurable_dens).const_mul _)
  exact measurableSet_le (h0.comp (measurable_pi_apply 0)) (h1.comp (measurable_pi_apply 1))

theorem discountedTrade_isTradeRule (D : Fin 2 → TypeDensity) (l : ℝ) :
    IsTradeRule D (discountedTrade D l) ∧ IsYesNo D (discountedTrade D l) :=
  isTradeRule_indicator (discountedTrade_measurableSet D l)

namespace Assumption33

/-- With weights `1 - m > 0` and `m ≥ 0` the mixture of `θ_B` and `ψ_B` is strictly increasing. -/
theorem buyer_strictMonoOn (h : Assumption33 D) {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    StrictMonoOn (fun x => (1 - m) * x + m * (D 1).virtualValue x)
      (Set.Icc (D 1).lo (D 1).hi) := fun _ hx _ hy hxy =>
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sub_pos.2 h1))
    (mul_le_mul_of_nonneg_left (h.buyer hx hy hxy.le) h0)

/-- For a weight `m < 1` the event `(1 - m) (θ_B - θ_S) + m (ψ_B(θ_B) - ψ_S(θ_S)) = 0` has
probability zero. -/
theorem ties (h : Assumption33 D) {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    ∀ᵐ θ ∂prior D, (1 - m) * tradeGain θ + m * virtualGain D θ ≠ 0 := by
  have hf : Measurable fun x => (1 - m) * x + m * (D 1).virtualValue x :=
    (measurable_id.const_mul _).add
      ((MWG.MechanismDesign.mss_measurable_virtualValue (D 1)).const_mul m)
  have hg : Measurable fun x => (1 - m) * x + m * (D 0).virtualCost x :=
    (measurable_id.const_mul _).add
      ((MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).const_mul m)
  filter_upwards [ae_ne_of_strictMonoOn hf hg (h.buyer_strictMonoOn h0 h1)] with θ hθ h2
  refine hθ ?_
  simp only [tradeGain, virtualGain] at h2
  linarith

theorem ties_multiplier (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ θ ∂prior D, tradeGain θ + l * virtualGain D θ ≠ 0 := by
  have hp : 0 < 1 + l := by linarith
  filter_upwards [h.ties (div_pos hl hp).le ((div_lt_one hp).2 (by linarith))] with θ hθ h2
  refine hθ ?_
  have : (1 - l / (1 + l)) * tradeGain θ + l / (1 + l) * virtualGain D θ =
      (tradeGain θ + l * virtualGain D θ) / (1 + l) := by field_simp; ring
  rw [this, h2, zero_div]

/-- The rule (3.70) differs from the rule with a strict inequality only with probability zero. -/
theorem discountedTrade_ae_eq (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    discountedTrade D l =ᵐ[prior D] lagrangeRule tradeGain (virtualGain D) l := by
  filter_upwards [h.ties_multiplier hl] with θ hθ
  rcases lt_or_gt_of_ne hθ with h1 | h1
  · rw [discountedTrade_of_neg hl h1, lagrangeRule_of_nonpos h1.le]
  · rw [discountedTrade_of_nonneg hl h1.le, lagrangeRule_of_pos h1]

/-- **(3.71)** (Börgers, p. 71): under Assumption 3.3 the two sides of (3.70) are increasing in the
types, so that the rule has a decreasing `Q_S` and an increasing `Q_B`. -/
theorem discountedTrade_monotone (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    AntitoneOn (interimMean D 0 (discountedTrade D l)) (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (interimMean D 1 (discountedTrade D l)) (Set.Icc (D 1).lo (D 1).hi) := by
  refine monotone_trade_set (discountedTrade_measurableSet D l)
    fun s hs s' hs' b hb b' hb' h1 h2 h3 => ?_
  have h4 := (discountedTrade_iff D hl _).1 h3
  refine (discountedTrade_iff D hl _).2 (h4.trans ?_)
  have h5 := h.seller hs' hs h1
  have h6 := h.buyer hb hb' h2
  simp only [tradeGain, virtualGain, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have h7 : (D 1).virtualValue b - (D 0).virtualCost s ≤
      (D 1).virtualValue b' - (D 0).virtualCost s' := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hl.le
  linarith

end Assumption33

/-- **(3.71)** (Börgers, p. 71), as printed: with `k = l / (1 + l)` and `l > 0` both functions are
increasing under Assumption 3.3. -/
theorem equation_3_71 (h : Assumption33 D) {l : ℝ} (hl : 0 < l) :
    MonotoneOn (fun x => x + l / (1 + l) * ((D 0).cdf x / (D 0).dens x))
        (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (fun x => x - l / (1 + l) * ((1 - (D 1).cdf x) / (D 1).dens x))
        (Set.Icc (D 1).lo (D 1).hi) := by
  have hp : 0 < 1 + l := by linarith
  have h0 : 0 ≤ l / (1 + l) := (div_pos hl hp).le
  have h1 : 0 ≤ 1 - l / (1 + l) := sub_nonneg.2 ((div_le_one hp).2 (by linarith))
  constructor <;> intro x hx y hy hxy
  · have e : ∀ z, z + l / (1 + l) * ((D 0).cdf z / (D 0).dens z) =
        (1 - l / (1 + l)) * z + l / (1 + l) * (D 0).virtualCost z := fun z => by
      rw [TypeDensity.virtualCost]; ring
    simp only [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy h1)
      (mul_le_mul_of_nonneg_left (h.seller hx hy hxy) h0)
  · have e : ∀ z, z - l / (1 + l) * ((1 - (D 1).cdf z) / (D 1).dens z) =
        (1 - l / (1 + l)) * z + l / (1 + l) * (D 1).virtualValue z := fun z => by
      rw [TypeDensity.virtualValue]; ring
    simp only [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy h1)
      (mul_le_mul_of_nonneg_left (h.buyer hx hy hxy) h0)

/-! ### The multiplier -/

theorem IsTradeRule.isUnitRule {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    IsUnitRule (prior D) g := ⟨hg.measurable, (ae_isProfile D).mono hg.mem_Icc⟩

/-- With overlapping intervals some mechanism leaves the designer a strict surplus: she buys at a
price `p` and sells at a price `r > p`. -/
theorem exists_strict_surplus (h2 : (D 0).lo < (D 1).hi) :
    ∃ M : TradeMechanism, M.IsAdmissible D ∧ M.IsIC D ∧ M.IsIR D ∧ 0 < M.surplus D := by
  obtain ⟨a, ha1, ha2⟩ := exists_between h2
  obtain ⟨r, hr1, hr2⟩ := exists_between ha2
  obtain ⟨hA, -, -, -, hIC, hIR⟩ := tradePrices_spec D a r
  refine ⟨tradePrices a r, hA, hIC, hIR, ?_⟩
  have h0 : ∀ θ, 0 ≤ (tradePrices a r).tB θ - (tradePrices a r).tS θ := fun θ => by
    rw [(tradePrices_t a r θ).1, (tradePrices_t a r θ).2]
    split_ifs
    · linarith
    · simp
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => ?_
  have h3 := (integral_eq_zero_iff_of_nonneg h0 (hA.integrable_tB.sub hA.integrable_tS)).1 h.symm
  obtain ⟨θ, h4, h5, h6⟩ := exists_types_in_rect (D := D) (a := (D 0).lo) (b := min a (D 0).hi)
    (c := max r (D 1).lo) (d := (D 1).hi) le_rfl (lt_min ha1 (D 0).lo_lt_hi) (min_le_right _ _)
    (le_max_right _ _) (max_lt hr2 (D 1).lo_lt_hi) le_rfl h3
  have h7 : θ 0 ≤ a ∧ r ≤ θ 1 :=
    ⟨h4.2.le.trans (min_le_left _ _), (le_max_left _ _).trans h5.1.le⟩
  simp only [Pi.zero_apply, (tradePrices_t a r θ).1, (tradePrices_t a r θ).2, h7, and_self,
    ↓reduceIte] at h6
  linarith

theorem trade_slater (h2 : (D 0).lo < (D 1).hi) :
    ∃ g₀, IsUnitRule (prior D) g₀ ∧ 0 < ∫ θ, g₀ θ * virtualGain D θ ∂prior D := by
  obtain ⟨M, hA, hIC, hIR, hs⟩ := exists_strict_surplus h2
  exact ⟨M.q, hA.rule.isUnitRule, hs.trans_le (TradeMechanism.surplus_le hA hIC hIR).1⟩

/-- **(3.69)** (Börgers, p. 70), the conditions of Kuhn and Tucker, where `K = 0`. If
`lo_S < hi_B`, a trading rule maximises the gains from trade subject to the budget constraint
(3.68), the monotonicity constraints being neglected, iff it is feasible and for some `l ≥ 0` it
maximises the Lagrange function, where `l > 0` only if the budget constraint holds with equality. -/
theorem equation_3_69 (h2 : (D 0).lo < (D 1).hi) {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    IsConstrainedMax (prior D) tradeGain (virtualGain D) g ↔
      0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D ∧ ∃ l : ℝ, 0 ≤ l ∧
        (∀ g', IsUnitRule (prior D) g' →
          ∫ θ, g' θ * tradeGain θ ∂prior D + l * ∫ θ, g' θ * virtualGain D θ ∂prior D ≤
            ∫ θ, g θ * tradeGain θ ∂prior D + l * ∫ θ, g θ * virtualGain D θ ∂prior D) ∧
        (0 < l → ∫ θ, g θ * virtualGain D θ ∂prior D = 0) :=
  kkt_iff (integrable_tradeGain D) (integrable_virtualGain D) (trade_slater h2) hg.isUnitRule

/-- Börgers, p. 70: the multiplier is not zero. With `l = 0` the rule would be the first-best rule,
which violates the budget constraint. -/
theorem claim_3_4_multiplier_pos (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g)
    (hfeas : 0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D) {l : ℝ} (hl : 0 ≤ l)
    (hmax : ∀ g', IsUnitRule (prior D) g' →
      ∫ θ, g' θ * tradeGain θ ∂prior D + l * ∫ θ, g' θ * virtualGain D θ ∂prior D ≤
        ∫ θ, g θ * tradeGain θ ∂prior D + l * ∫ θ, g θ * virtualGain D θ ∂prior D) : 0 < l := by
  refine lt_of_le_of_ne hl fun h0 => ?_
  subst h0
  have h3 := hmax _ (efficientTrade_isTradeRule D).1.isUnitRule
  rw [zero_mul, zero_mul, add_zero, add_zero] at h3
  obtain ⟨h4, h5⟩ := efficientTrade_max hg
  have h6 := h5.1 (le_antisymm h4 h3)
  have h7 : ∫ θ, g θ * virtualGain D θ ∂prior D =
      ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (h6.mono fun θ hθ => by simp only [hθ])
  have h8 := efficientTrade_virtual_neg h1 h2
  linarith

/-- **The multiplier of Proposition 3.13** (Börgers, pp. 70-71). If the intervals overlap and the
distributions are regular, there is `l > 0` for which the rule (3.70) satisfies the budget
constraint with equality. The book takes this from the general theory of Lagrange multipliers. -/
theorem proposition_3_13_multiplier (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) :
    ∃ l : ℝ, 0 < l ∧ ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D = 0 := by
  have hBm := measurable_virtualGain D
  have hWm := measurable_tradeGain
  -- states with `ψ_B = ψ_S` do not matter for the constraint
  set A : Set (Fin 2 → ℝ) := {θ | virtualGain D θ ≠ 0} with hA
  have hAm : MeasurableSet A := (measurableSet_eq_fun hBm measurable_const).compl
  have hres : ∀ g : (Fin 2 → ℝ) → ℝ, ∫ θ, g θ * virtualGain D θ ∂(prior D).restrict A =
      ∫ θ, g θ * virtualGain D θ ∂prior D := fun g =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ => by
      have : virtualGain D θ = 0 := by simpa [hA] using hθ
      rw [this, mul_zero]
  have hfirst : lagrangeRule tradeGain (virtualGain D) 0 =ᵐ[prior D] efficientTrade := by
    filter_upwards [ae_values_ne D] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [efficientTrade_of_lt h, lagrangeRule_of_nonpos (by
        rw [zero_mul, add_zero]; exact (sub_neg.2 h).le)]
    · rw [efficientTrade_of_le h.le, lagrangeRule_of_pos (by
        rw [zero_mul, add_zero]; exact sub_pos.2 h)]
  obtain ⟨g₀, hg₀, hpos⟩ := trade_slater h2
  obtain ⟨l, hl, hbind⟩ := exists_multiplier (μ := (prior D).restrict A) hWm hBm
    (integrable_virtualGain D).restrict
    (by
      rw [hres]
      refine lt_of_eq_of_lt ?_ (efficientTrade_virtual_neg h1 h2)
      exact integral_congr_ae (hfirst.mono fun θ hθ => by simp only [hθ]))
    ⟨g₀, ⟨hg₀.measurable, ae_restrict_of_ae hg₀.mem_Icc⟩, by rwa [hres]⟩
    (fun m hm => by
      rcases hm.2.eq_or_lt with h | h
      · filter_upwards [ae_restrict_mem hAm] with θ hθ
        rw [h, sub_self, zero_mul, zero_add, one_mul]
        exact hθ
      · exact ae_restrict_of_ae (hD.ties hm.1 h))
  refine ⟨l, hl, ?_⟩
  rw [hres] at hbind
  rw [← hbind]
  exact integral_congr_ae ((hD.discountedTrade_ae_eq hl).mono fun θ hθ => by simp only [hθ])

/-- **The Lagrange argument for trade.** If the budget constraint binds at the rule (3.70) with
`l > 0`, this rule has the largest gains from trade among all rules that satisfy the constraint, and
every other rule with the same gains agrees with it almost surely. -/
theorem discountedTrade_optimal (hD : Assumption33 D) {l : ℝ} (hl : 0 < l)
    (hbind : ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D = 0) {g : (Fin 2 → ℝ) → ℝ}
    (hg : IsTradeRule D g) (hfeas : 0 ≤ ∫ θ, g θ * virtualGain D θ ∂prior D) :
    ∫ θ, g θ * tradeGain θ ∂prior D ≤ ∫ θ, discountedTrade D l θ * tradeGain θ ∂prior D ∧
      (∫ θ, g θ * tradeGain θ ∂prior D = ∫ θ, discountedTrade D l θ * tradeGain θ ∂prior D →
        g =ᵐ[prior D] discountedTrade D l) := by
  have he := hD.discountedTrade_ae_eq hl
  have e1 : ∫ θ, discountedTrade D l θ * tradeGain θ ∂prior D =
      ∫ θ, lagrangeRule tradeGain (virtualGain D) l θ * tradeGain θ ∂prior D :=
    integral_congr_ae (he.mono fun θ hθ => by simp only [hθ])
  have e2 : ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D =
      ∫ θ, lagrangeRule tradeGain (virtualGain D) l θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (he.mono fun θ hθ => by simp only [hθ])
  rw [e2] at hbind
  obtain ⟨h1, h2⟩ := lagrangeRule_optimal measurable_tradeGain (measurable_virtualGain D)
    (integrable_tradeGain D) (integrable_virtualGain D) hl hbind hg.isUnitRule hfeas
  rw [e1]
  refine ⟨h1, fun h => ?_⟩
  filter_upwards [h2 h, hD.ties_multiplier hl, he] with θ h3 h4 h5
  rw [h3 h4, h5]

/-! ### Proposition 3.13 -/

/-- Rules that agree at the possible types have the same interim expectations. -/
theorem interimMean_congr {g g' : (Fin 2 → ℝ) → ℝ} (h : ∀ θ, IsProfile D θ → g θ = g' θ)
    (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    interimMean D i g z = interimMean D i g' z :=
  integral_congr_ae ((ae_isProfile_update D hz).mono fun _ hy => h _ hy)

namespace TradeMechanism

variable {M M' : TradeMechanism}

/-- The mechanisms among which the designer of Section 3.4.3 chooses. -/
structure IsFeasible (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop where
  admissible : M.IsAdmissible D
  isIC : M.IsIC D
  isIR : M.IsIR D
  balanced : M.IsExAnteBalanced D

/-- A second-best mechanism (Börgers, p. 69): it maximises expected welfare among all incentive
compatible, individually rational and ex ante budget balanced mechanisms. -/
def IsSecondBest (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  M.IsFeasible D ∧ ∀ M' : TradeMechanism, M'.IsFeasible D → M'.welfare D ≤ M.welfare D

theorem IsFeasible.surplus_eq_zero (h : M.IsFeasible D) : M.surplus D = 0 :=
  (isExAnteBalanced_iff h.admissible).1 h.balanced

/-- **(3.63)** (Börgers, p. 69): up to the constant `E[θ_S]` the designer maximises
`E[q(θ) (θ_B - θ_S)]`. -/
theorem equation_3_63 (h : M.IsFeasible D) :
    M.welfare D = ∫ θ, θ 0 ∂prior D + ∫ θ, M.q θ * tradeGain θ ∂prior D := by
  rw [welfare_eq h.admissible, h.surplus_eq_zero, sub_zero]

/-- The budget constraint in the form (3.68) with `K = 0`. -/
theorem IsFeasible.virtual_nonneg (h : M.IsFeasible D) :
    0 ≤ ∫ θ, M.q θ * virtualGain D θ ∂prior D := by
  rw [← h.surplus_eq_zero]
  exact (surplus_le h.admissible h.isIC h.isIR).1

/-- An incentive compatible mechanism with the payments (iii) and an exactly binding constraint
(ii) is feasible. -/
theorem HasTightPayments.isFeasible (hM : M.IsAdmissible D) (hIC : M.IsIC D)
    (h : M.HasTightPayments D) (hb : ∫ θ, M.q θ * virtualGain D θ ∂prior D = 0) :
    M.IsFeasible D := by
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 h
  have hIR := (claim_3_4_isIR hM.rule hIC).2 ⟨h1.ge, h2.ge⟩
  refine ⟨hM, hIC, hIR, (isExAnteBalanced_iff hM).2 ?_⟩
  rw [(surplus_le hM hIC hIR).2.2 ⟨h1, h2⟩, hb]

/-- **Proposition 3.13**, the "if" part as printed (Börgers, p. 71). Let the distributions be
regular and let `(q, t_S, t_B)` satisfy (i) the rule (3.70) for some `l > 0` at every type vector,
(ii) the budget constraint with equality, (iii) the payment formulas. Then the mechanism is
incentive compatible, individually rational and ex ante budget balanced, and it maximises expected
welfare among all such mechanisms. This direction does not need overlapping intervals. -/
theorem proposition_3_13_if (hD : Assumption33 D) (hM : M.IsAdmissible D) {l : ℝ} (hl : 0 < l)
    (hq : ∀ θ, IsProfile D θ → M.q θ = discountedTrade D l θ)
    (hb : ∫ θ, M.q θ * virtualGain D θ ∂prior D =
      (D 0).hi - ∫ θ, (D 0).virtualCost (θ 0) ∂prior D)
    (hT : M.HasTightPayments D) : M.IsSecondBest D := by
  rw [claim_3_4_K_zero] at hb
  have hqa : M.q =ᵐ[prior D] discountedTrade D l := (ae_isProfile D).mono hq
  obtain ⟨m1, m2⟩ := hD.discountedTrade_monotone hl
  have hIC : M.IsIC D := by
    refine hT.isIC (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · rw [QS, interimMean_congr hq 0 hx, interimMean_congr hq 0 hy]
      exact m1 hx hy hxy
    · rw [QB, interimMean_congr hq 1 hx, interimMean_congr hq 1 hy]
      exact m2 hx hy hxy
  have hF := hT.isFeasible hM hIC hb
  refine ⟨hF, fun M' h' => ?_⟩
  have e : ∀ W : (Fin 2 → ℝ) → ℝ, ∫ θ, M.q θ * W θ ∂prior D =
      ∫ θ, discountedTrade D l θ * W θ ∂prior D := fun W =>
    integral_congr_ae (hqa.mono fun θ hθ => by simp only [hθ])
  rw [equation_3_63 hF, equation_3_63 h', e]
  rw [e] at hb
  have := (discountedTrade_optimal hD hl hb h'.admissible.rule h'.virtual_nonneg).1
  linarith

/-- **Proposition 3.13, existence.** With overlapping intervals and regular distributions a
second-best mechanism exists. It has the rule (3.70) at every type vector, for some `l > 0`; the
budget constraint (3.68) binds; and its transfers can be chosen to balance the budget at every type
vector. -/
theorem proposition_3_13_exists (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) : ∃ (l : ℝ) (M : TradeMechanism), 0 < l ∧ M.IsSecondBest D ∧
      M.q = discountedTrade D l ∧ ∫ θ, M.q θ * virtualGain D θ ∂prior D = 0 ∧
      M.HasTightPayments D ∧ ∀ θ, M.tS θ = M.tB θ := by
  obtain ⟨l, hl, hbind⟩ := proposition_3_13_multiplier h1 h2 hD
  obtain ⟨m1, m2⟩ := hD.discountedTrade_monotone hl
  obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec (discountedTrade_isTradeRule D l).1 m1 m2
  have hs := (surplus_le a1 a2 a3).2.2 ⟨a4, a5⟩
  have hbal : (tradeCanonical D (discountedTrade D l)).IsExAnteBalanced D := by
    rw [isExAnteBalanced_iff a1, hs]
    exact hbind
  obtain ⟨M', b1, b2, b3, b4, b5, b6, -⟩ := claim_3_4_exante_to_expost a1 hbal
  have hq : M'.q = discountedTrade D l := b2
  have hIC := b6.2 a2
  have hT : M'.HasTightPayments D := by
    have hc := (hasTightPayments_iff a2).2 ⟨a4, a5⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [b5 x hx, hc.1 x hx, QB, QB, b2]
    · rw [b4 x hx, hc.2 x hx, QS, QS, b2]
  refine ⟨l, M', hl, proposition_3_13_if hD b1 hl (fun θ _ => by rw [hq]) ?_ hT, hq, ?_, hT, b3⟩
  · rw [claim_3_4_K_zero, hq]; exact hbind
  · rw [hq]; exact hbind

/-- **Proposition 3.13** (Börgers, p. 71), in exact form. Let the intervals overlap and the
distributions be regular. An incentive compatible mechanism is individually rational and ex ante
budget balanced and maximises expected welfare among all such mechanisms iff
(i) for some `l > 0` its rule agrees with (3.70) outside a set of probability zero,
(ii) the budget constraint (3.68) holds with equality, and
(iii) the payment formulas hold at all types. -/
theorem proposition_3_13 (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) (hM : M.IsAdmissible D) (hIC : M.IsIC D) :
    M.IsSecondBest D ↔ (∃ l : ℝ, 0 < l ∧ M.q =ᵐ[prior D] discountedTrade D l) ∧
      ∫ θ, M.q θ * virtualGain D θ ∂prior D =
        (D 0).hi - ∫ θ, (D 0).virtualCost (θ 0) ∂prior D ∧
      M.HasTightPayments D := by
  rw [claim_3_4_K_zero]
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨l, M₀, hl, ⟨hF₀, -⟩, hq₀, hb₀, -, -⟩ := proposition_3_13_exists h1 h2 hD
    have h3 := hmax M₀ hF₀
    rw [equation_3_63 hF, equation_3_63 hF₀, hq₀] at h3
    rw [hq₀] at hb₀
    obtain ⟨h4, h5⟩ := discountedTrade_optimal hD hl hb₀ hM.rule hF.virtual_nonneg
    have h6 := h5 (le_antisymm h4 (by linarith))
    have h7 : ∫ θ, M.q θ * virtualGain D θ ∂prior D = 0 := by
      rw [← hb₀]
      exact integral_congr_ae (h6.mono fun θ hθ => by simp only [hθ])
    refine ⟨⟨l, hl, h6⟩, h7, (hasTightPayments_iff hIC).2 ?_⟩
    exact (surplus_le hM hIC hF.isIR).2.1 (by rw [hF.surplus_eq_zero, h7])
  · rintro ⟨⟨l, hl, hq⟩, hb, hT⟩
    have hF := hT.isFeasible hM hIC hb
    refine ⟨hF, fun M' h' => ?_⟩
    have e : ∀ W : (Fin 2 → ℝ) → ℝ, ∫ θ, M.q θ * W θ ∂prior D =
        ∫ θ, discountedTrade D l θ * W θ ∂prior D := fun W =>
      integral_congr_ae (hq.mono fun θ hθ => by simp only [hθ])
    rw [equation_3_63 hF, equation_3_63 h', e]
    rw [e] at hb
    have := (discountedTrade_optimal hD hl hb h'.admissible.rule h'.virtual_nonneg).1
    linarith

/-- **Proposition 3.13, uniqueness**: two second-best mechanisms have the same rule outside a set of
probability zero. -/
theorem proposition_3_13_unique (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) (h : M.IsSecondBest D) (h' : M'.IsSecondBest D) :
    M.q =ᵐ[prior D] M'.q := by
  obtain ⟨l, M₀, hl, hM₀, hq₀, hb₀, -, -⟩ := proposition_3_13_exists h1 h2 hD
  rw [hq₀] at hb₀
  have key : ∀ {N : TradeMechanism}, N.IsSecondBest D → N.q =ᵐ[prior D] discountedTrade D l := by
    intro N hN
    have h3 := hN.2 M₀ hM₀.1
    rw [equation_3_63 hN.1, equation_3_63 hM₀.1, hq₀] at h3
    obtain ⟨h4, h5⟩ := discountedTrade_optimal hD hl hb₀ hN.1.admissible.rule hN.1.virtual_nonneg
    exact h5 (le_antisymm h4 (by linarith))
  exact (key h).trans (key h').symm

/-- The restriction to deterministic rules `q ∈ {0, 1}` of Definition 3.9 does not matter: a
deterministic mechanism is second best iff no feasible deterministic mechanism is better. -/
theorem proposition_3_13_deterministic (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) : M.IsSecondBest D ↔ M.IsFeasible D ∧
      ∀ M' : TradeMechanism, M'.IsFeasible D → IsYesNo D M'.q → M'.welfare D ≤ M.welfare D := by
  refine ⟨fun h => ⟨h.1, fun M' h' _ => h.2 M' h'⟩, fun h => ⟨h.1, fun M' h' => ?_⟩⟩
  obtain ⟨l, M₀, -, hM₀, hq₀, -, -, -⟩ := proposition_3_13_exists h1 h2 hD
  exact (hM₀.2 M' h').trans (h.2 M₀ hM₀.1 (by rw [hq₀]; exact (discountedTrade_isTradeRule D l).2))

/-- Börgers, p. 69: it is no loss to balance the budget exactly. A second-best mechanism yields at
least the welfare of every incentive compatible and individually rational mechanism whose expected
receipts do not exceed the expected payments. -/
theorem claim_3_4_exact_balance (h : M.IsSecondBest D) (hM' : M'.IsAdmissible D)
    (hIC : M'.IsIC D) (hIR : M'.IsIR D) (hs : 0 ≤ M'.surplus D) :
    M'.welfare D ≤ M.welfare D := by
  obtain ⟨N, a1, -, a3, a4, a5, a6⟩ := claim_3_4_surplus_to_expost hM' hIC hIR hs
  have := h.2 N ⟨a1, a4, a5, IsBalanced.exAnte fun θ _ => a3 θ⟩
  linarith

/-- Changing the rule at one type vector changes no interim expectation. -/
theorem interimMean_toggle (g : (Fin 2 → ℝ) → ℝ) (c : Fin 2 → ℝ) (x : ℝ) (i : Fin 2) (z : ℝ) :
    interimMean D i (Function.update g c x) z = interimMean D i g z := by
  refine integral_congr_ae ?_
  have h : ∀ j : Fin 2, ∀ᵐ y ∂prior D, y j ≠ c j := fun j =>
    ae_type_ne D j (g := fun _ => c j) measurable_const fun _ _ => rfl
  filter_upwards [h 0, h 1] with y h0 h1
  have h2 : Function.update y i z ≠ c := by
    intro h3
    fin_cases i
    · exact h1 (by simpa using congrFun h3 1)
    · exact h0 (by simpa using congrFun h3 0)
  simp only [Function.update_of_ne h2]

/-- Changing the rule of a mechanism at one type vector to another decision in `{0, 1}`. -/
theorem toggle_spec (hM : M.IsAdmissible D) (c : Fin 2 → ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    (⟨Function.update M.q c x, M.tS, M.tB⟩ : TradeMechanism).IsAdmissible D ∧
      ((⟨Function.update M.q c x, M.tS, M.tB⟩ : TradeMechanism).IsIC D ↔ M.IsIC D) ∧
      ((⟨Function.update M.q c x, M.tS, M.tB⟩ : TradeMechanism).IsIR D ↔ M.IsIR D) ∧
      Function.update M.q c x =ᵐ[prior D] M.q := by
  have hrule : IsTradeRule D (Function.update M.q c x) := by
    refine ⟨?_, fun θ hθ => ?_⟩
    · have : Function.update M.q c x = fun θ => if θ = c then x else M.q θ := by
        funext θ; simp [Function.update_apply]
      rw [this]
      exact Measurable.ite (measurableSet_singleton c) measurable_const hM.rule.measurable
    · rw [Function.update_apply]
      split_ifs
      · rcases hx with h | h <;> simp [h]
      · exact hM.rule.mem_Icc θ hθ
  have e0 : ∀ z, interimMean D 0 (Function.update M.q c x) z = interimMean D 0 M.q z :=
    interimMean_toggle M.q c x 0
  have e1 : ∀ z, interimMean D 1 (Function.update M.q c x) z = interimMean D 1 M.q z :=
    interimMean_toggle M.q c x 1
  refine ⟨isAdmissible_mk hrule hM.measurable_tS hM.measurable_tB hM.integrable_tS
    hM.integrable_tB (fun z hz => hM.interim_tS hz) fun z hz => hM.interim_tB hz, ?_, ?_, ?_⟩
  · simp only [IsIC, IsSellerIC, IsBuyerIC, US, UB, QS, QB, TS, TB, e0, e1]
  · simp only [IsIR, US, UB, QS, QB, TS, TB, e0, e1]
  · filter_upwards [ae_type_ne D 0 (g := fun _ => c 0) measurable_const fun _ _ => rfl] with θ hθ
    exact Function.update_of_ne (fun h => hθ (by rw [h])) _ _

/-- **Proposition 3.13, "only if" with condition (i) for all `θ`, is false** as printed (Börgers,
p. 71), for all overlapping intervals and regular distributions. Take a second-best mechanism and
let trade take place also at the single type vector `(hi_S, lo_B)`: it is still second best, but
(3.70) prescribes no trade there, whatever `l > 0`. -/
theorem proposition_3_13_printed_false (h1 : (D 1).lo < (D 0).hi) (h2 : (D 0).lo < (D 1).hi)
    (hD : Assumption33 D) : ∃ M : TradeMechanism, M.IsSecondBest D ∧ IsYesNo D M.q ∧
      ¬∃ l : ℝ, 0 < l ∧ ∀ θ, IsProfile D θ → M.q θ = discountedTrade D l θ := by
  obtain ⟨l₀, M, hl₀, hM, hq, -, -, -⟩ := proposition_3_13_exists h1 h2 hD
  set c : Fin 2 → ℝ := ![(D 0).hi, (D 1).lo] with hc
  obtain ⟨a1, a2, a3, a4⟩ := toggle_spec hM.1.admissible c (Or.inr rfl : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1)
  set N : TradeMechanism := ⟨Function.update M.q c 1, M.tS, M.tB⟩ with hN
  have hF : N.IsFeasible D := ⟨a1, a2.2 hM.1.isIC, a3.2 hM.1.isIR, hM.1.balanced⟩
  have hcp : IsProfile D c := isProfile_two.2 ⟨hi_mem _, lo_mem _⟩
  refine ⟨N, ⟨hF, fun M' h' => (hM.2 M' h').trans (le_of_eq ?_)⟩, fun θ hθ => ?_, ?_⟩
  · rw [equation_3_63 hM.1, equation_3_63 hF]
    congr 1
    exact integral_congr_ae (a4.mono fun θ hθ => by simp only [hN, hθ])
  · simp only [hN, Function.update_apply]
    split_ifs
    · exact Or.inr rfl
    · rw [hq]; exact (discountedTrade_isTradeRule D l₀).2 θ hθ
  · rintro ⟨l, hl, h⟩
    have h3 := h c hcp
    have h4 : N.q c = 1 := by simp [hN]
    have h5 : tradeGain c < 0 := by simp only [tradeGain, hc]; simpa using h1
    have h6 : virtualGain D c < 0 := (virtualGain_le hcp).trans_lt h5
    rw [h4, discountedTrade_of_neg hl (by nlinarith)] at h3
    exact one_ne_zero h3

end TradeMechanism

/-- Börgers, p. 71: under the rule (3.70) trade takes place only if it is efficient; and if the
intervals overlap and the budget constraint holds, it has a smaller probability than in the first
best. -/
theorem claim_3_4_less_trade_than_first_best {l : ℝ} (hl : 0 < l) :
    (∀ θ, IsProfile D θ → discountedTrade D l θ ≤ efficientTrade θ) ∧
      ((D 1).lo < (D 0).hi → (D 0).lo < (D 1).hi →
        0 ≤ ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D →
        ∫ θ, discountedTrade D l θ ∂prior D < ∫ θ, efficientTrade θ ∂prior D) := by
  have h0 : ∀ θ, IsProfile D θ → discountedTrade D l θ ≤ efficientTrade θ := fun θ hθ => by
    rcases le_or_gt (θ 0) (θ 1) with h | h
    · rw [efficientTrade_of_le h]
      exact ((discountedTrade_isTradeRule D l).1.mem_Icc θ hθ).2
    · have h5 : tradeGain θ < 0 := sub_neg.2 h
      have h6 : virtualGain D θ < 0 := (virtualGain_le hθ).trans_lt h5
      rw [discountedTrade_of_neg hl (by nlinarith)]
      exact (efficientTrade_mem θ).1
  refine ⟨h0, fun h1 h2 hb => ?_⟩
  have i1 := (discountedTrade_isTradeRule D l).1.integrable
  have i2 := (efficientTrade_isTradeRule D).1.integrable
  have h3 := (ae_isProfile D).mono h0
  refine lt_of_le_of_ne (integral_mono_ae i1 i2 h3) fun h4 => ?_
  have h5 := (integral_eq_iff_of_ae_le i1 i2 h3).1 h4
  have h6 := efficientTrade_virtual_neg h1 h2
  have h7 : ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D =
      ∫ θ, efficientTrade θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (h5.mono fun θ hθ => by simp only [hθ])
  linarith

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The profit-maximising intermediary in bilateral trade

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.4.4 (pp. 71-72). The book
states Proposition 3.14 without a proof.

* The profit of the designer is the difference between the buyer's payment and the seller's receipt,
  `TradeMechanism.surplus`. `IsProfitMax`: the mechanism maximises expected profit among all
  incentive compatible and individually rational mechanisms.
* `profitTrade`: trade iff `ψ_B(θ_B) > ψ_S(θ_S)`; `equation_3_72`, `equation_3_73`.
* `proposition_3_14_if` (as printed), `proposition_3_14_exists`, `proposition_3_14` (all optimal
  mechanisms under Assumption 3.3: the rule is determined almost everywhere where
  `ψ_B(θ_B) ≠ ψ_S(θ_S)`), `proposition_3_14_strict` (if one of the two functions is strictly
  increasing, the rule is determined almost everywhere).
* `proposition_3_14_printed_false`: "necessary", with the rule for all `θ`, is false for all regular
  distributions. The module `TradeTies` has an example in which two optimal rules differ with
  positive probability.
* `claim_3_4_less_trade_than_second_best`: the last remark of the section.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {D : Fin 2 → TypeDensity}

/-- The rule (i) of Proposition 3.14 (Börgers, p. 72): trade iff
`θ_B - (1 - F_B(θ_B)) / f_B(θ_B) > θ_S + F_S(θ_S) / f_S(θ_S)`. -/
noncomputable def profitTrade (D : Fin 2 → TypeDensity) : (Fin 2 → ℝ) → ℝ :=
  {θ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)}.indicator 1

theorem profitTrade_measurableSet (D : Fin 2 → TypeDensity) :
    MeasurableSet {θ : Fin 2 → ℝ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)} :=
  measurableSet_lt
    ((MWG.MechanismDesign.mss_measurable_virtualCost (D 0)).comp (measurable_pi_apply 0))
    ((MWG.MechanismDesign.mss_measurable_virtualValue (D 1)).comp (measurable_pi_apply 1))

theorem profitTrade_isTradeRule (D : Fin 2 → TypeDensity) :
    IsTradeRule D (profitTrade D) ∧ IsYesNo D (profitTrade D) :=
  isTradeRule_indicator (profitTrade_measurableSet D)

theorem profitTrade_of_pos {θ : Fin 2 → ℝ} (h : 0 < virtualGain D θ) : profitTrade D θ = 1 :=
  Set.indicator_of_mem
    (s := {θ : Fin 2 → ℝ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)}) (sub_pos.1 h) 1

theorem profitTrade_of_nonpos {θ : Fin 2 → ℝ} (h : virtualGain D θ ≤ 0) : profitTrade D θ = 0 :=
  Set.indicator_of_notMem
    (s := {θ : Fin 2 → ℝ | (D 0).virtualCost (θ 0) < (D 1).virtualValue (θ 1)})
    (not_lt.2 (sub_nonpos.1 h)) 1

theorem Assumption33.profitTrade_monotone (h : Assumption33 D) :
    AntitoneOn (interimMean D 0 (profitTrade D)) (Set.Icc (D 0).lo (D 0).hi) ∧
      MonotoneOn (interimMean D 1 (profitTrade D)) (Set.Icc (D 1).lo (D 1).hi) :=
  monotone_trade_set (profitTrade_measurableSet D) fun _ hs _ hs' _ hb _ hb' h1 h2 h3 =>
    ((h.seller hs' hs h1).trans_lt (show _ < _ from h3)).trans_le (h.buyer hb hb' h2)

/-- `profitTrade` maximises `E[q (ψ_B(θ_B) - ψ_S(θ_S))]` among all rules, and the maximisers are the
rules that agree with it almost everywhere where `ψ_B(θ_B) ≠ ψ_S(θ_S)`. -/
theorem profitTrade_max {g : (Fin 2 → ℝ) → ℝ} (hg : IsTradeRule D g) :
    ∫ θ, g θ * virtualGain D θ ∂prior D ≤ ∫ θ, profitTrade D θ * virtualGain D θ ∂prior D ∧
      (∫ θ, g θ * virtualGain D θ ∂prior D = ∫ θ, profitTrade D θ * virtualGain D θ ∂prior D ↔
        ∀ᵐ θ ∂prior D, virtualGain D θ ≠ 0 → g θ = profitTrade D θ) := by
  have i1 := hg.integrable_mul (integrable_virtualGain D)
  have i2 := (profitTrade_isTradeRule D).1.integrable_mul (integrable_virtualGain D)
  have h3 : ∀ᵐ θ ∂prior D, g θ * virtualGain D θ ≤ profitTrade D θ * virtualGain D θ := by
    filter_upwards [ae_isProfile D] with θ hθ
    have hx := hg.mem_Icc θ hθ
    rcases lt_or_ge 0 (virtualGain D θ) with h | h
    · rw [profitTrade_of_pos h]
      exact mul_le_mul_of_nonneg_right hx.2 h.le
    · rw [profitTrade_of_nonpos h]
      exact mul_le_mul_of_nonpos_right hx.1 h
  refine ⟨integral_mono_ae i1 i2 h3, ?_⟩
  rw [integral_eq_iff_of_ae_le i1 i2 h3]
  constructor <;> intro h
  · filter_upwards [h] with θ h4 h5 using mul_right_cancel₀ h5 h4
  · filter_upwards [h] with θ h4
    by_cases h5 : virtualGain D θ = 0
    · simp only [h5, mul_zero]
    · simp only [h4 h5]

namespace TradeMechanism

variable {M M' : TradeMechanism}

/-- The mechanism maximises expected profit among all incentive compatible and individually rational
mechanisms (Börgers, p. 72). -/
def IsProfitMax (D : Fin 2 → TypeDensity) (M : TradeMechanism) : Prop :=
  (M.IsAdmissible D ∧ M.IsIC D ∧ M.IsIR D) ∧ ∀ M' : TradeMechanism,
    M'.IsAdmissible D → M'.IsIC D → M'.IsIR D → M'.surplus D ≤ M.surplus D

/-- **(3.72)** (Börgers, p. 72): expected profit when the constraints of the highest type of the
seller and the lowest type of the buyer bind. -/
theorem equation_3_72 (hM : M.IsAdmissible D) (hIC : M.IsIC D) (hT : M.HasTightPayments D) :
    M.surplus D = ∫ θ, M.q θ * (D 1).virtualValue (θ 1) ∂prior D -
      ((D 0).hi - ∫ θ, (1 - M.q θ) * (D 0).virtualCost (θ 0) ∂prior D) := by
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
  rw [surplus_eq_sub hM, (equation_3_58 hM hIC).1, equation_3_59 hM hIC, h1, h2]
  ring

/-- **(3.73)** (Börgers, p. 72): the constants in (3.72) add up to zero, so that expected profit is
`E[q (ψ_B(θ_B) - ψ_S(θ_S))]`. -/
theorem equation_3_73 (hM : M.IsAdmissible D) (hIC : M.IsIC D) (hT : M.HasTightPayments D) :
    M.surplus D = ∫ θ, M.q θ * virtualGain D θ ∂prior D := by
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
  rw [surplus_eq hM hIC, h1, h2]
  ring

/-- Börgers, p. 72: a mechanism that maximises expected profit makes the individual rationality
constraints of the highest type of the seller and the lowest type of the buyer bind. -/
theorem claim_3_4_profit_binds (h : M.IsProfitMax D) :
    M.US D (D 0).hi = (D 0).hi ∧ M.UB D (D 1).lo = 0 := by
  obtain ⟨⟨hM, hIC, hIR⟩, hmax⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec hM.rule (claim_3_4_seller_isIC.1 hIC.1).1
    (claim_3_4_buyer_isIC.1 hIC.2).1
  obtain ⟨h1, h2⟩ := surplus_le hM hIC hIR
  have h3 := hmax _ a1 a2 a3
  rw [(surplus_le a1 a2 a3).2.2 ⟨a4, a5⟩] at h3
  exact h2.1 (le_antisymm h1 h3)

/-- **Proposition 3.14, sufficiency** as printed (Börgers, p. 72). Let the distributions be regular.
A mechanism with the rule (i) at every type vector and the payments (ii) is incentive compatible and
individually rational, and it maximises expected profit among all such mechanisms. -/
theorem proposition_3_14_if (hD : Assumption33 D) (hM : M.IsAdmissible D)
    (hq : ∀ θ, IsProfile D θ → M.q θ = profitTrade D θ) (hT : M.HasTightPayments D) :
    M.IsProfitMax D := by
  obtain ⟨m1, m2⟩ := hD.profitTrade_monotone
  have hIC : M.IsIC D := by
    refine hT.isIC (fun x hx y hy hxy => ?_) fun x hx y hy hxy => ?_
    · rw [QS, interimMean_congr hq 0 hx, interimMean_congr hq 0 hy]
      exact m1 hx hy hxy
    · rw [QB, interimMean_congr hq 1 hx, interimMean_congr hq 1 hy]
      exact m2 hx hy hxy
  obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
  refine ⟨⟨hM, hIC, (claim_3_4_isIR hM.rule hIC).2 ⟨h1.ge, h2.ge⟩⟩, fun M' a1 a2 a3 => ?_⟩
  rw [equation_3_73 hM hIC hT]
  refine (surplus_le a1 a2 a3).1.trans ((profitTrade_max a1.rule).1.trans (le_of_eq ?_))
  exact integral_congr_ae ((ae_isProfile D).mono fun θ hθ => by simp only [hq θ hθ])

/-- **Proposition 3.14, existence**: with regular distributions a mechanism with the rule
`profitTrade` at every type vector maximises expected profit. -/
theorem proposition_3_14_exists (hD : Assumption33 D) : ∃ M : TradeMechanism, M.IsProfitMax D ∧
    M.q = profitTrade D ∧ M.HasTightPayments D := by
  obtain ⟨m1, m2⟩ := hD.profitTrade_monotone
  obtain ⟨a1, a2, a3, a4, a5⟩ := tradeCanonical_spec (profitTrade_isTradeRule D).1 m1 m2
  have hT := (hasTightPayments_iff a2).2 ⟨a4, a5⟩
  exact ⟨_, proposition_3_14_if hD a1 (fun _ _ => rfl) hT, rfl, hT⟩

/-- **Proposition 3.14** (Börgers, p. 72), in exact form. Let the distributions be regular, in the
weak sense. An incentive compatible mechanism is individually rational and maximises expected profit
among all incentive compatible and individually rational mechanisms iff (i) its rule agrees with
`profitTrade` almost everywhere where `ψ_B(θ_B) ≠ ψ_S(θ_S)`, and (ii) the payment formulas hold. -/
theorem proposition_3_14 (hD : Assumption33 D) (hM : M.IsAdmissible D) (hIC : M.IsIC D) :
    M.IsProfitMax D ↔ (∀ᵐ θ ∂prior D,
      (D 1).virtualValue (θ 1) ≠ (D 0).virtualCost (θ 0) → M.q θ = profitTrade D θ) ∧
      M.HasTightPayments D := by
  have hne : ∀ θ, (D 1).virtualValue (θ 1) ≠ (D 0).virtualCost (θ 0) ↔ virtualGain D θ ≠ 0 :=
    fun θ => sub_ne_zero.symm
  simp only [hne]
  constructor
  · intro h
    have hT := (hasTightPayments_iff hIC).2 (claim_3_4_profit_binds h)
    refine ⟨?_, hT⟩
    obtain ⟨M₀, ⟨⟨b1, b2, b3⟩, -⟩, hq₀, hT₀⟩ := proposition_3_14_exists hD
    have h1 := h.2 M₀ b1 b2 b3
    rw [equation_3_73 b1 b2 hT₀, equation_3_73 hM hIC hT, hq₀] at h1
    obtain ⟨h2, h3⟩ := profitTrade_max hM.rule
    exact h3.1 (le_antisymm h2 h1)
  · rintro ⟨hq, hT⟩
    obtain ⟨h1, h2⟩ := (hasTightPayments_iff hIC).1 hT
    refine ⟨⟨hM, hIC, (claim_3_4_isIR hM.rule hIC).2 ⟨h1.ge, h2.ge⟩⟩, fun M' a1 a2 a3 => ?_⟩
    rw [equation_3_73 hM hIC hT, (profitTrade_max hM.rule).2.2 hq]
    exact (surplus_le a1 a2 a3).1.trans (profitTrade_max a1.rule).1

end TradeMechanism

/-- If `f` is strictly increasing in the seller's type, `f(θ_S)` almost surely differs from every
function of the buyer's type. -/
theorem ae_ne_of_strictMonoOn_seller {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hs : StrictMonoOn f (Set.Icc (D 0).lo (D 0).hi)) : ∀ᵐ θ ∂prior D, f (θ 0) ≠ g (θ 1) := by
  refine ae_notMem_of_sections D 0 (S := {θ | f (θ 0) = g (θ 1)})
    (measurableSet_eq_fun (hf.comp (measurable_pi_apply 0)) (hg.comp (measurable_pi_apply 1)))
    (Eventually.of_forall fun y => ?_)
  have h1 : {z | Function.update y 0 z ∈ {θ : Fin 2 → ℝ | f (θ 0) = g (θ 1)}} ⊆
      (Set.Icc (D 0).lo (D 0).hi)ᶜ ∪ {z ∈ Set.Icc (D 0).lo (D 0).hi | f z = g (y 1)} := by
    intro z hz
    by_cases h : z ∈ Set.Icc (D 0).lo (D 0).hi
    · exact Or.inr ⟨h, by simpa [update_zero] using hz⟩
    · exact Or.inl h
  refine measure_mono_null h1 (measure_union_null (D 0).measure_compl_Icc ?_)
  have h2 : {z ∈ Set.Icc (D 0).lo (D 0).hi | f z = g (y 1)}.Subsingleton :=
    fun a ha b hb => hs.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  rcases h2.eq_empty_or_singleton with h3 | ⟨a, h3⟩
  · rw [h3, measure_empty]
  · rw [h3, (D 0).measure_singleton]

/-- If one of the functions `ψ_S`, `ψ_B` is strictly increasing, ties have probability zero. -/
theorem ae_virtualGain_ne (h : StrictMonoOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi) ∨
    StrictMonoOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi)) :
    ∀ᵐ θ ∂prior D, (D 1).virtualValue (θ 1) ≠ (D 0).virtualCost (θ 0) := by
  have m0 := MWG.MechanismDesign.mss_measurable_virtualCost (D 0)
  have m1 := MWG.MechanismDesign.mss_measurable_virtualValue (D 1)
  rcases h with h | h
  · exact (ae_ne_of_strictMonoOn_seller m0 m1 h).mono fun θ hθ => hθ.symm
  · exact ae_ne_of_strictMonoOn m1 m0 h

namespace TradeMechanism

variable {M : TradeMechanism}

/-- **Proposition 3.14 with a determinate rule.** If in addition one of the functions `ψ_S`, `ψ_B`
is strictly increasing, an incentive compatible mechanism maximises expected profit iff its rule
agrees with (i) outside a set of probability zero and the payment formulas (ii) hold. -/
theorem proposition_3_14_strict (hD : Assumption33 D)
    (hs : StrictMonoOn (D 0).virtualCost (Set.Icc (D 0).lo (D 0).hi) ∨
      StrictMonoOn (D 1).virtualValue (Set.Icc (D 1).lo (D 1).hi))
    (hM : M.IsAdmissible D) (hIC : M.IsIC D) :
    M.IsProfitMax D ↔ M.q =ᵐ[prior D] profitTrade D ∧ M.HasTightPayments D := by
  rw [proposition_3_14 hD hM hIC]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => h.mono fun θ hθ _ => hθ⟩
  filter_upwards [h, ae_virtualGain_ne hs] with θ h1 h2 using h1 h2

/-- **Proposition 3.14, "necessary" with condition (i) for all `θ`, is false** as printed (Börgers,
p. 72), for all regular distributions: at any single type vector `c` the decision of an optimal
mechanism can be reversed, and the mechanism is still optimal. -/
theorem proposition_3_14_printed_false (hD : Assumption33 D) {c : Fin 2 → ℝ}
    (hc : IsProfile D c) : ∃ M : TradeMechanism, M.IsProfitMax D ∧ IsYesNo D M.q ∧
      ¬∀ θ, IsProfile D θ → M.q θ = profitTrade D θ := by
  obtain ⟨M, ⟨⟨hM, hIC, hIR⟩, hmax⟩, hq, -⟩ := proposition_3_14_exists hD
  have h01 := (profitTrade_isTradeRule D).2 c hc
  have hx : 1 - profitTrade D c = 0 ∨ 1 - profitTrade D c = 1 := by
    rcases h01 with h | h <;> simp [h]
  obtain ⟨a1, a2, a3, a4⟩ := toggle_spec hM c hx
  refine ⟨⟨Function.update M.q c (1 - profitTrade D c), M.tS, M.tB⟩,
    ⟨⟨a1, a2.2 hIC, a3.2 hIR⟩, hmax⟩, fun θ hθ => ?_, fun h => ?_⟩
  · simp only [Function.update_apply]
    split_ifs
    · exact hx
    · rw [hq]; exact (profitTrade_isTradeRule D).2 θ hθ
  · have h1 := h c hc
    simp only [Function.update_self] at h1
    rcases h01 with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

end TradeMechanism

/-- **"The profit-maximising mechanism designer facilitates less trade than the welfare-maximising
mechanism designer"** (Börgers, p. 72). Whenever the rule of Proposition 3.14 prescribes trade, the
rule (3.70) does, for every `l > 0`; and if `lo_S < hi_B` and the budget constraint binds at the
second-best rule, the probability of trade is strictly smaller. -/
theorem claim_3_4_less_trade_than_second_best {l : ℝ} (hl : 0 < l) :
    (∀ θ, IsProfile D θ → profitTrade D θ ≤ discountedTrade D l θ) ∧
      ((D 0).lo < (D 1).hi → ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D = 0 →
        ∫ θ, profitTrade D θ ∂prior D < ∫ θ, discountedTrade D l θ ∂prior D) := by
  have h0 : ∀ θ, IsProfile D θ → profitTrade D θ ≤ discountedTrade D l θ := fun θ hθ => by
    rcases lt_or_ge 0 (virtualGain D θ) with h | h
    · have h1 := h.trans_le (virtualGain_le hθ)
      rw [discountedTrade_of_nonneg hl (by positivity)]
      exact ((profitTrade_isTradeRule D).1.mem_Icc θ hθ).2
    · rw [profitTrade_of_nonpos h]
      exact ((discountedTrade_isTradeRule D l).1.mem_Icc θ hθ).1
  refine ⟨h0, fun h2 hb => ?_⟩
  have i1 := (profitTrade_isTradeRule D).1.integrable
  have i2 := (discountedTrade_isTradeRule D l).1.integrable
  have h3 := (ae_isProfile D).mono h0
  refine lt_of_le_of_ne (integral_mono_ae i1 i2 h3) fun h4 => ?_
  have h5 := (integral_eq_iff_of_ae_le i1 i2 h3).1 h4
  obtain ⟨M, hA, hIC, hIR, hs⟩ := exists_strict_surplus h2
  have h6 := hs.trans_le ((TradeMechanism.surplus_le hA hIC hIR).1.trans
    (profitTrade_max hA.rule).1)
  have h7 : ∫ θ, profitTrade D θ * virtualGain D θ ∂prior D =
      ∫ θ, discountedTrade D l θ * virtualGain D θ ∂prior D :=
    integral_congr_ae (h5.mono fun θ hθ => by simp only [hθ])
  linarith

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Regular distributions with ties of positive probability

A counterexample to the necessity claim of Proposition 3.14 in Börgers, *An Introduction to the
Theory of Mechanism Design* (p. 72). Assumption 3.3 (p. 70) requires `ψ_S` and `ψ_B` to be
increasing, but not strictly.

* The buyer's type lies in `[3, 4]`, with `F_B(x) = 1 - 1/(x - 2)` on `[3, 7/2]` and a uniform
  distribution of the rest of the mass on `[7/2, 4]` (`tiedBuyer`). The seller's type is the mirror
  image on `[0, 1]` (`tiedSeller`). Then `ψ_B = 2` on `[3, 7/2]` and `ψ_S = 2` on `(1/2, 1]`.
* `proposition_3_14_ties_printed_false`: two deterministic mechanisms maximise expected profit, and
  their rules differ with probability `1/9`. The first has the rule (i) of the proposition; in the
  second, trade always takes place, the buyer pays `3` and the seller receives `1`.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

/-- The buyer's density: `1/(x - 2)^2` on `[3, 7/2]`, `4/3` on `(7/2, 4]`. -/
noncomputable def tiedBuyerDens : ℝ → ℝ :=
  (Set.Icc 3 4).indicator fun x => if x ≤ 7 / 2 then ((x - 2) ^ 2)⁻¹ else 4 / 3

/-- The seller's density: `4/3` on `[0, 1/2]`, `1/(2 - x)^2` on `(1/2, 1]`. -/
noncomputable def tiedSellerDens : ℝ → ℝ :=
  (Set.Icc 0 1).indicator fun x => if x ≤ 1 / 2 then 4 / 3 else ((2 - x) ^ 2)⁻¹

theorem tiedBuyerDens_facts : Measurable tiedBuyerDens ∧ (∀ x, |tiedBuyerDens x| ≤ 4 / 3) ∧
    ∀ x ∈ Set.Icc (3 : ℝ) 4, 0 < tiedBuyerDens x := by
  have hpos : ∀ x ∈ Set.Icc (3 : ℝ) 4, 0 < tiedBuyerDens x ∧ tiedBuyerDens x ≤ 4 / 3 := by
    intro x hx
    have h1 : (1 : ℝ) ≤ (x - 2) ^ 2 := by nlinarith [hx.1]
    rw [tiedBuyerDens, Set.indicator_of_mem hx]
    split_ifs
    · exact ⟨inv_pos.2 (by linarith), (inv_le_one_of_one_le₀ h1).trans (by norm_num)⟩
    · norm_num
  refine ⟨?_, fun x => ?_, fun x hx => (hpos x hx).1⟩
  · exact (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const).indicator
      measurableSet_Icc
  · by_cases hx : x ∈ Set.Icc (3 : ℝ) 4
    · rw [abs_of_pos (hpos x hx).1]; exact (hpos x hx).2
    · rw [tiedBuyerDens, Set.indicator_of_notMem hx, abs_zero]; norm_num

theorem tiedSellerDens_facts : Measurable tiedSellerDens ∧ (∀ x, |tiedSellerDens x| ≤ 4 / 3) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < tiedSellerDens x := by
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < tiedSellerDens x ∧ tiedSellerDens x ≤ 4 / 3 := by
    intro x hx
    have h1 : (1 : ℝ) ≤ (2 - x) ^ 2 := by nlinarith [hx.2]
    rw [tiedSellerDens, Set.indicator_of_mem hx]
    split_ifs
    · norm_num
    · exact ⟨inv_pos.2 (by linarith), (inv_le_one_of_one_le₀ h1).trans (by norm_num)⟩
  refine ⟨?_, fun x => ?_, fun x hx => (hpos x hx).1⟩
  · exact (Measurable.ite measurableSet_Iic measurable_const (by fun_prop)).indicator
      measurableSet_Icc
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [abs_of_pos (hpos x hx).1]; exact (hpos x hx).2
    · rw [tiedSellerDens, Set.indicator_of_notMem hx, abs_zero]; norm_num

theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem tiedBuyerDens_integral {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) 4) :
    ∫ s in (3 : ℝ)..x, tiedBuyerDens s =
      if x ≤ 7 / 2 then 1 - (x - 2)⁻¹ else 1 - 4 / 3 * (4 - x) := by
  have key : ∀ y ∈ Set.Icc (3 : ℝ) (7 / 2), ∫ s in (3 : ℝ)..y, tiedBuyerDens s =
      1 - (y - 2)⁻¹ := by
    intro y hy
    have e : ∫ s in (3 : ℝ)..y, tiedBuyerDens s = ∫ s in (3 : ℝ)..y, ((s - 2) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hy.1] at hs
      have h1 : s ≤ 7 / 2 := hs.2.trans hy.2
      simp only [tiedBuyerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨hs.1, by linarith⟩)]
      simp only [h1, ↓reduceIte]
    have hd : ∀ s ∈ Set.uIcc 3 y, HasDerivAt (fun s : ℝ => -(s - 2)⁻¹) ((s - 2) ^ 2)⁻¹ s := by
      intro s hs
      rw [Set.uIcc_of_le hy.1] at hs
      have h2 : s - 2 ≠ 0 := by linarith [hs.1]
      refine (((hasDerivAt_id' s).sub_const 2).inv h2).neg.congr_deriv ?_
      field_simp
    have hc : ContinuousOn (fun s : ℝ => ((s - 2) ^ 2)⁻¹) (Set.uIcc 3 y) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
      rw [Set.uIcc_of_le hy.1] at hs
      have : 0 < s - 2 := by linarith [hs.1]
      positivity
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num
    ring
  obtain ⟨hm, hb, -⟩ := tiedBuyerDens_facts
  split_ifs with h
  · exact key x ⟨hx.1, h⟩
  · have h1 := not_le.1 h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 7 / 2)
      (intervalIntegrable_of_bounded hm hb _ _) (intervalIntegrable_of_bounded hm hb _ _),
      key _ ⟨by norm_num, le_rfl⟩]
    have e : ∫ s in (7 / 2 : ℝ)..x, tiedBuyerDens s = ∫ _ in (7 / 2 : ℝ)..x, (4 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le h1.le] at hs
      have h2 : ¬s ≤ 7 / 2 := not_le.2 hs.1
      simp only [tiedBuyerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith [hs.1], hs.2.trans hx.2⟩)]
      simp only [h2, ↓reduceIte]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
    ring

theorem tiedSellerDens_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, tiedSellerDens s = if x ≤ 1 / 2 then 4 / 3 * x else (2 - x)⁻¹ := by
  have key : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), ∫ s in (0 : ℝ)..y, tiedSellerDens s = 4 / 3 * y := by
    intro y hy
    have e : ∫ s in (0 : ℝ)..y, tiedSellerDens s = ∫ _ in (0 : ℝ)..y, (4 / 3 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hy.1] at hs
      have h1 : s ≤ 1 / 2 := hs.2.trans hy.2
      simp only [tiedSellerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨hs.1, by linarith⟩)]
      simp only [h1, ↓reduceIte]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  obtain ⟨hm, hb, -⟩ := tiedSellerDens_facts
  split_ifs with h
  · exact key x ⟨hx.1, h⟩
  · have h1 := not_le.1 h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (intervalIntegrable_of_bounded hm hb _ _) (intervalIntegrable_of_bounded hm hb _ _),
      key _ ⟨by norm_num, le_rfl⟩]
    have e : ∫ s in (1 / 2 : ℝ)..x, tiedSellerDens s =
        ∫ s in (1 / 2 : ℝ)..x, ((2 - s) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le h1.le] at hs
      have h2 : ¬s ≤ 1 / 2 := not_le.2 hs.1
      simp only [tiedSellerDens]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨by linarith [hs.1], hs.2.trans hx.2⟩)]
      simp only [h2, ↓reduceIte]
    have hd : ∀ s ∈ Set.uIcc (1 / 2) x,
        HasDerivAt (fun s : ℝ => (2 - s)⁻¹) ((2 - s) ^ 2)⁻¹ s := by
      intro s hs
      rw [Set.uIcc_of_le h1.le] at hs
      have h2 : 2 - s ≠ 0 := by linarith [hs.2, hx.2]
      refine (((hasDerivAt_id' s).const_sub 2).inv h2).congr_deriv ?_
      field_simp
    have hc : ContinuousOn (fun s : ℝ => ((2 - s) ^ 2)⁻¹) (Set.uIcc (1 / 2) x) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_
      rw [Set.uIcc_of_le h1.le] at hs
      have : 0 < 2 - s := by linarith [hs.2, hx.2]
      positivity
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    norm_num

/-- The buyer of the example. -/
noncomputable def tiedBuyer : TypeDensity where
  lo := 3
  hi := 4
  lo_lt_hi := by norm_num
  dens := tiedBuyerDens
  measurable_dens := tiedBuyerDens_facts.1
  dens_pos := tiedBuyerDens_facts.2.2
  dens_eq_zero := fun _ hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [tiedBuyerDens_integral ⟨by norm_num, le_rfl⟩]; norm_num

/-- The seller of the example. -/
noncomputable def tiedSeller : TypeDensity where
  lo := 0
  hi := 1
  lo_lt_hi := by norm_num
  dens := tiedSellerDens
  measurable_dens := tiedSellerDens_facts.1
  dens_pos := tiedSellerDens_facts.2.2
  dens_eq_zero := fun _ hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [tiedSellerDens_integral ⟨by norm_num, le_rfl⟩]; norm_num

theorem tiedBuyer_virtual {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) 4) :
    tiedBuyer.virtualValue x = if x ≤ 7 / 2 then 2 else 2 * x - 4 := by
  have h1 : tiedBuyer.cdf x = _ := tiedBuyerDens_integral hx
  have h2 : tiedBuyer.dens x = if x ≤ 7 / 2 then ((x - 2) ^ 2)⁻¹ else 4 / 3 := by
    change tiedBuyerDens x = _
    rw [tiedBuyerDens, Set.indicator_of_mem hx]
  have h3 : x - 2 ≠ 0 := by linarith [hx.1]
  rw [TypeDensity.virtualValue, h1, h2]
  split_ifs
  · field_simp
    ring
  · ring

theorem tiedSeller_virtual {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tiedSeller.virtualCost x = if x ≤ 1 / 2 then 2 * x else 2 := by
  have h1 : tiedSeller.cdf x = _ := tiedSellerDens_integral hx
  have h2 : tiedSeller.dens x = if x ≤ 1 / 2 then 4 / 3 else ((2 - x) ^ 2)⁻¹ := by
    change tiedSellerDens x = _
    rw [tiedSellerDens, Set.indicator_of_mem hx]
  have h3 : 2 - x ≠ 0 := by linarith [hx.2]
  rw [TypeDensity.virtualCost, h1, h2]
  split_ifs
  · ring
  · field_simp
    ring

/-- The two traders of the example. -/
noncomputable def tiedTrade : Fin 2 → TypeDensity := ![tiedSeller, tiedBuyer]

/-- Both distributions of the example are regular in the sense of Assumption 3.3. -/
theorem tiedTrade_assumption : Assumption33 tiedTrade := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · change tiedSeller.virtualCost x ≤ tiedSeller.virtualCost y
    rw [tiedSeller_virtual hx, tiedSeller_virtual hy]
    split_ifs <;> linarith
  · change tiedBuyer.virtualValue x ≤ tiedBuyer.virtualValue y
    rw [tiedBuyer_virtual hx, tiedBuyer_virtual hy]
    split_ifs <;> linarith

theorem tiedTrade_gain {θ : Fin 2 → ℝ} (hθ : IsProfile tiedTrade θ) :
    0 ≤ virtualGain tiedTrade θ ∧
      (virtualGain tiedTrade θ = 0 ↔ 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2) := by
  have h0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
  have h1 : θ 1 ∈ Set.Icc (3 : ℝ) 4 := hθ 1
  change 0 ≤ tiedBuyer.virtualValue (θ 1) - tiedSeller.virtualCost (θ 0) ∧
    (tiedBuyer.virtualValue (θ 1) - tiedSeller.virtualCost (θ 0) = 0 ↔ _)
  rw [tiedBuyer_virtual h1, tiedSeller_virtual h0]
  split_ifs with h2 h3 h3
  · exact ⟨by linarith, fun h => by linarith, fun h => by linarith [h.1]⟩
  · exact ⟨by linarith, fun _ => ⟨not_le.1 h3, h2⟩, fun _ => by ring⟩
  · exact ⟨by linarith, fun h => by linarith, fun h => absurd h.2 h2⟩
  · exact ⟨by linarith, fun h => by linarith, fun h => absurd h.2 h2⟩

/-- The probability of a tie `ψ_B(θ_B) = ψ_S(θ_S)` in the example is `1/9`. -/
theorem tiedTrade_probability :
    (prior tiedTrade).real {θ | 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2} = 1 / 9 := by
  have := fun j => (tiedTrade j).isProbabilityMeasure
  have e : {θ : Fin 2 → ℝ | 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2} =
      Set.univ.pi ![Set.Ioi (1 / 2), Set.Iic (7 / 2)] := by
    ext θ
    simp [Set.mem_pi, Fin.forall_fin_two]
  have h0 : tiedSeller.measure.real (Set.Ioi (1 / 2)) = 1 / 3 := by
    have := tiedSeller.isProbabilityMeasure
    have h1 := tiedSeller.measureReal_Iic (s := 1 / 2) ⟨by norm_num [tiedSeller],
      by norm_num [tiedSeller]⟩
    have h2 : tiedSeller.cdf (1 / 2) = _ :=
      tiedSellerDens_integral (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h1, h2]
    norm_num
  have h1 : tiedBuyer.measure.real (Set.Iic (7 / 2)) = 1 / 3 := by
    have h2 : tiedBuyer.cdf (7 / 2) = _ :=
      tiedBuyerDens_integral (x := 7 / 2) ⟨by norm_num, by norm_num⟩
    rw [tiedBuyer.measureReal_Iic ⟨by norm_num [tiedBuyer], by norm_num [tiedBuyer]⟩, h2]
    norm_num
  rw [e, measureReal_def, prior, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  change tiedSeller.measure.real (Set.Ioi (1 / 2)) * tiedBuyer.measure.real (Set.Iic (7 / 2)) = _
  rw [h0, h1]
  norm_num

/-- Trade at the prices `p` and `r` satisfies the payment formulas if `p` is the highest type of the
seller and `r` the lowest type of the buyer. -/
theorem tradePrices_tight (D : Fin 2 → TypeDensity) :
    (tradePrices (D 0).hi (D 1).lo).HasTightPayments D := by
  obtain ⟨-, -, -, -, hIC, -⟩ := tradePrices_spec D (D 0).hi (D 1).lo
  refine (TradeMechanism.hasTightPayments_iff hIC).2 ⟨?_, ?_⟩
  · have e : (tradePrices (D 0).hi (D 1).lo).TS D (D 0).hi =
        (D 0).hi * (tradePrices (D 0).hi (D 1).lo).QS D (D 0).hi := integral_const_mul _ _
    rw [TradeMechanism.US, e]
    ring
  · have e : (tradePrices (D 0).hi (D 1).lo).TB D (D 1).lo =
        (D 1).lo * (tradePrices (D 0).hi (D 1).lo).QB D (D 1).lo := integral_const_mul _ _
    rw [TradeMechanism.UB, e]
    ring

/-- **Proposition 3.14, "necessary", fails with positive probability** (Börgers, p. 72). In the
example `tiedTrade`, which satisfies Assumption 3.3, two deterministic mechanisms maximise expected
profit. The first has the rule (i) of the proposition. In the second, trade takes place at every
type vector, the seller receives `1` and the buyer pays `3`. The rules differ with probability
`1/9`. -/
theorem proposition_3_14_ties_printed_false : Assumption33 tiedTrade ∧
    ∃ M M' : TradeMechanism, M.IsProfitMax tiedTrade ∧ M'.IsProfitMax tiedTrade ∧
      IsYesNo tiedTrade M.q ∧ IsYesNo tiedTrade M'.q ∧
      (∀ θ, IsProfile tiedTrade θ → M.q θ = profitTrade tiedTrade θ) ∧
      (∀ θ, IsProfile tiedTrade θ → M'.q θ = 1 ∧ M'.tS θ = 1 ∧ M'.tB θ = 3) ∧
      M'.surplus tiedTrade = 2 ∧ (prior tiedTrade).real {θ | M.q θ ≠ M'.q θ} = 1 / 9 := by
  have hp := isProbabilityMeasure_prior tiedTrade
  have hD := tiedTrade_assumption
  obtain ⟨M, hM, hq, -⟩ := TradeMechanism.proposition_3_14_exists hD
  obtain ⟨a1, a2, -, -, a3, -⟩ := tradePrices_spec tiedTrade 1 3
  have hT : (tradePrices 1 3).HasTightPayments tiedTrade := tradePrices_tight tiedTrade
  have h1 : ∀ θ, IsProfile tiedTrade θ → (tradePrices 1 3).q θ = 1 ∧
      (tradePrices 1 3).tS θ = 1 ∧ (tradePrices 1 3).tB θ = 3 := fun θ hθ => by
    have h0 : θ 0 ≤ 1 := (hθ 0).2
    have h1 : 3 ≤ θ 1 := (hθ 1).1
    rw [tradePrices_q, (tradePrices_t 1 3 θ).1, (tradePrices_t 1 3 θ).2]
    simp [h0, h1]
  have h2 : ∀ θ, IsProfile tiedTrade θ →
      (profitTrade tiedTrade θ = 0 ↔ 1 / 2 < θ 0 ∧ θ 1 ≤ 7 / 2) := fun θ hθ => by
    obtain ⟨b1, b2⟩ := tiedTrade_gain hθ
    rw [← b2]
    constructor
    · intro h
      by_contra h'
      rw [profitTrade_of_pos (lt_of_le_of_ne b1 (Ne.symm h'))] at h
      exact one_ne_zero h
    · exact fun h => profitTrade_of_nonpos h.le
  have hM' : (tradePrices 1 3).IsProfitMax tiedTrade := by
    refine (TradeMechanism.proposition_3_14 hD a1 a3).2 ⟨?_, hT⟩
    filter_upwards [ae_isProfile tiedTrade] with θ hθ h
    have h3 : virtualGain tiedTrade θ ≠ 0 := sub_ne_zero.2 h
    rw [(h1 θ hθ).1, profitTrade_of_pos (lt_of_le_of_ne (tiedTrade_gain hθ).1 h3.symm)]
  refine ⟨hD, M, tradePrices 1 3, hM, hM', ?_, a2, fun θ _ => by rw [hq], h1, ?_, ?_⟩
  · rw [hq]; exact (profitTrade_isTradeRule tiedTrade).2
  · have e : ∫ θ, ((tradePrices 1 3).tB θ - (tradePrices 1 3).tS θ) ∂prior tiedTrade =
        ∫ _, (2 : ℝ) ∂prior tiedTrade :=
      integral_congr_ae ((ae_isProfile tiedTrade).mono fun θ hθ => by
        simp only [(h1 θ hθ).2.1, (h1 θ hθ).2.2]; norm_num)
    rw [TradeMechanism.surplus, e]
    simp
  · rw [← tiedTrade_probability]
    refine measureReal_congr ?_
    filter_upwards [ae_isProfile tiedTrade] with θ hθ
    refine propext ?_
    rw [(h1 θ hθ).1, hq, ← h2 θ hθ]
    rcases (profitTrade_isTradeRule tiedTrade).2 θ hθ with h | h <;> simp [h]

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bilateral trade with uniform types

Börgers, *An Introduction to the Theory of Mechanism Design*, Example 3.4 and Propositions 3.15 and
3.16 (pp. 73-74). Both types are uniform on `[0, 1]`.

* `uniformTrade`, `uniformTrade_assumption` (Assumption 3.3, here with strict monotonicity).
* `thresholdTrade s`: trade iff `θ_B - θ_S > s`; `equation_3_76`: the rule (3.70) is of this form
  with `s = l / (1 + 2 l)`.
* `equation_3_77`, `equation_3_78`: the expected transfers; `equation_3_80`: the budget
  balances iff `s = 1/4` or `s = 1`.
* `proposition_3_15`, `proposition_3_16`: the optimal mechanisms have the thresholds `1/4` and
  `1/2`, outside a set of probability zero.
* `example_3_4_values`: probabilities of trade `1/2`, `9/32`, `1/8` and gains from trade `1/6`,
  `9/64`, `1/12` in the first-best, the second-best and the profit-maximising mechanism, and the
  profit `1/24`. These numbers are not in the book.
* `claim_3_4_extreme_types_printed_false`: the sentence on p. 67 about the types whose constraints
  bind in the pivot mechanism names the wrong types.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 clamp01)

/-- Example 3.4 (Börgers, p. 73): both types are uniform on `[0, 1]`. -/
noncomputable def uniformTrade : Fin 2 → TypeDensity := fun _ => uniform01

theorem uniformTrade_lo (i : Fin 2) : (uniformTrade i).lo = 0 := rfl

theorem uniformTrade_hi (i : Fin 2) : (uniformTrade i).hi = 1 := rfl

theorem isProfile_uniformTrade {θ : Fin 2 → ℝ} : IsProfile uniformTrade θ ↔
    θ 0 ∈ Set.Icc (0 : ℝ) 1 ∧ θ 1 ∈ Set.Icc (0 : ℝ) 1 := isProfile_two

theorem uniformTrade_virtual (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (uniformTrade i).virtualValue x = 2 * x - 1 ∧ (uniformTrade i).virtualCost x = 2 * x := by
  have h1 : uniform01.dens x = 1 := by
    change (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 - 0 : ℝ)⁻¹) x = 1
    rw [Set.indicator_of_mem hx]; norm_num
  have h2 := MWG.MechanismDesign.uniform01_cdf hx
  simp only [uniformTrade, TypeDensity.virtualValue, TypeDensity.virtualCost, h1, h2]
  constructor <;> ring

/-- "Note that this satisfies the regularity condition" (Börgers, p. 73); both functions are
strictly increasing. -/
theorem uniformTrade_assumption : Assumption33 uniformTrade ∧
    StrictMonoOn (uniformTrade 0).virtualCost
      (Set.Icc (uniformTrade 0).lo (uniformTrade 0).hi) ∧
    StrictMonoOn (uniformTrade 1).virtualValue
      (Set.Icc (uniformTrade 1).lo (uniformTrade 1).hi) := by
  have h0 : StrictMonoOn (uniformTrade 0).virtualCost
      (Set.Icc (uniformTrade 0).lo (uniformTrade 0).hi) := fun x hx y hy hxy => by
    rw [(uniformTrade_virtual 0 hx).2, (uniformTrade_virtual 0 hy).2]; linarith
  have h1 : StrictMonoOn (uniformTrade 1).virtualValue
      (Set.Icc (uniformTrade 1).lo (uniformTrade 1).hi) := fun x hx y hy hxy => by
    rw [(uniformTrade_virtual 1 hx).1, (uniformTrade_virtual 1 hy).1]; linarith
  exact ⟨⟨h0.monotoneOn, h1.monotoneOn⟩, h0, h1⟩

theorem uniformTrade_overlap : (uniformTrade 1).lo < (uniformTrade 0).hi ∧
    (uniformTrade 0).lo < (uniformTrade 1).hi := ⟨zero_lt_one, zero_lt_one⟩

/-! ### Threshold rules -/

/-- Trade iff the buyer's value exceeds the seller's value by more than `s`. -/
noncomputable def thresholdTrade (s : ℝ) : (Fin 2 → ℝ) → ℝ :=
  {θ | s < θ 1 - θ 0}.indicator 1

theorem thresholdTrade_apply (s : ℝ) (θ : Fin 2 → ℝ) :
    thresholdTrade s θ = if s < θ 1 - θ 0 then 1 else 0 := by
  simp [thresholdTrade, Set.indicator_apply]

theorem measurable_thresholdTrade (s : ℝ) : Measurable (thresholdTrade s) :=
  measurable_one.indicator (measurableSet_lt measurable_const measurable_tradeGain)

theorem thresholdTrade_isTradeRule (D : Fin 2 → TypeDensity) (s : ℝ) :
    IsTradeRule D (thresholdTrade s) ∧ IsYesNo D (thresholdTrade s) :=
  isTradeRule_indicator (measurableSet_lt measurable_const measurable_tradeGain)

theorem uniform_virtualGain {θ : Fin 2 → ℝ} (hθ : IsProfile uniformTrade θ) :
    virtualGain uniformTrade θ = 2 * (θ 1 - θ 0) - 1 := by
  rw [virtualGain, (uniformTrade_virtual 1 (hθ 1)).1, (uniformTrade_virtual 0 (hθ 0)).2]
  ring

/-- **(3.74)-(3.76)** (Börgers, p. 73): for `l > 0` trade takes place under the welfare-maximising
rule iff `θ_B - θ_S > l / (1 + 2 l)`. -/
theorem equation_3_76 {l : ℝ} (hl : 0 < l) {θ : Fin 2 → ℝ} (hθ : IsProfile uniformTrade θ) :
    (θ 0 + l / (1 + l) * ((uniformTrade 0).cdf (θ 0) / (uniformTrade 0).dens (θ 0)) <
        θ 1 - l / (1 + l) * ((1 - (uniformTrade 1).cdf (θ 1)) / (uniformTrade 1).dens (θ 1)) ↔
      θ 0 + l / (1 + l) * θ 0 < θ 1 - l / (1 + l) * (1 - θ 1)) ∧
    (θ 0 + l / (1 + l) * θ 0 < θ 1 - l / (1 + l) * (1 - θ 1) ↔
      l / (1 + 2 * l) < θ 1 - θ 0) := by
  have h0 := (uniformTrade_virtual 0 (hθ 0)).2
  have h1 := (uniformTrade_virtual 1 (hθ 1)).1
  rw [TypeDensity.virtualCost] at h0
  rw [TypeDensity.virtualValue] at h1
  have e0 : (uniformTrade 0).cdf (θ 0) / (uniformTrade 0).dens (θ 0) = θ 0 := by linarith
  have e1 : (1 - (uniformTrade 1).cdf (θ 1)) / (uniformTrade 1).dens (θ 1) = 1 - θ 1 := by
    linarith
  rw [e0, e1]
  refine ⟨Iff.rfl, ?_⟩
  have hp : 0 < 1 + l := by linarith
  have hr : 0 < 1 + 2 * l := by linarith
  have e : (θ 1 - l / (1 + l) * (1 - θ 1)) - (θ 0 + l / (1 + l) * θ 0) =
      ((θ 1 - θ 0) * (1 + 2 * l) - l) / (1 + l) := by field_simp; ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right hp, sub_pos, div_lt_iff₀ hr]

theorem discountedTrade_uniform {l : ℝ} (hl : 0 < l) :
    discountedTrade uniformTrade l =ᵐ[prior uniformTrade] thresholdTrade (l / (1 + 2 * l)) := by
  have hr : 0 < 1 + 2 * l := by linarith
  filter_upwards [ae_isProfile uniformTrade, uniformTrade_assumption.1.ties_multiplier hl]
    with θ hθ h
  have e : tradeGain θ + l * virtualGain uniformTrade θ = (θ 1 - θ 0) * (1 + 2 * l) - l := by
    rw [uniform_virtualGain hθ, tradeGain]; ring
  rw [e] at h
  rw [thresholdTrade_apply]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [discountedTrade_of_neg hl (by rw [e]; exact h1)]
    have h2 : ¬l / (1 + 2 * l) < θ 1 - θ 0 := by rw [div_lt_iff₀ hr]; linarith
    simp only [h2, ↓reduceIte]
  · rw [discountedTrade_of_nonneg hl (by rw [e]; exact h1.le)]
    have h2 : l / (1 + 2 * l) < θ 1 - θ 0 := by rw [div_lt_iff₀ hr]; linarith
    simp only [h2, ↓reduceIte]

/-! ### Interim probabilities and expected values -/

/-- Under a threshold rule the buyer of type `z` trades with probability `max(z - s, 0)`. -/
theorem thresholdTrade_buyer {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 1 (thresholdTrade s) z = if s < z then z - s else 0 := by
  rw [interimMean_one _ (measurable_thresholdTrade s)]
  change ∫ x, thresholdTrade s ![x, z] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, thresholdTrade s ![x, z] = if x < z - s then (1 : ℝ) else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [e]
  rw [MWG.MechanismDesign.au_int_lt (z - s) fun _ => 1]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith, by linarith [hz.2, hs.1]⟩]; simp
  · rw [MWG.MechanismDesign.clamp01_of_nonpos (by linarith)]; simp

/-- Under a threshold rule the seller of type `z` trades with probability `max(1 - s - z, 0)`. -/
theorem thresholdTrade_seller {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    interimMean uniformTrade 0 (thresholdTrade s) z = if z < 1 - s then 1 - s - z else 0 := by
  rw [interimMean_zero _ (measurable_thresholdTrade s)]
  change ∫ x, thresholdTrade s ![z, x] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, thresholdTrade s ![z, x] = if z + s < x then (1 : ℝ) else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [e]
  rw [MWG.MechanismDesign.au_int_gt (z + s) fun _ => 1]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith [hz.1, hs.1], by linarith⟩]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [MWG.MechanismDesign.clamp01_of_one_le (by linarith)]; simp

theorem trade_integral_quadratic (a b c u v : ℝ) : ∫ x in u..v, (a + b * x + c * x ^ 2) =
    a * (v - u) + b * (v ^ 2 - u ^ 2) / 2 + c * (v ^ 3 - u ^ 3) / 3 := by
  have h : ∀ x ∈ Set.uIcc u v, HasDerivAt
      (fun x : ℝ => a * x + b * x ^ 2 / 2 + c * x ^ 3 / 3) (a + b * x + c * x ^ 2) x := by
    intro x _
    have h1 := (((hasDerivAt_id x).const_mul a).add (((hasDerivAt_pow 2 x).const_mul b).div_const
      2)).add (((hasDerivAt_pow 3 x).const_mul c).div_const 3)
    refine (h1.congr_deriv ?_)
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x : ℝ => a + b * x + c * x ^ 2).intervalIntegrable _ _)]
  ring

/-- `E[q (a + b θ_B)]` for a threshold rule. -/
theorem thresholdTrade_integral_buyer {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    ∫ θ, thresholdTrade s θ * (a + b * θ 1) ∂prior uniformTrade =
      a * ((1 - s) ^ 2 / 2) + b * ((1 - s ^ 3) / 3 - s * (1 - s ^ 2) / 2) := by
  have := (uniformTrade 1).isProbabilityMeasure
  have hi : Integrable (fun z => a + b * z) (uniformTrade 1).measure :=
    (integrable_const a).add ((integrable_id_measure uniform01).const_mul b)
  rw [(thresholdTrade_isTradeRule uniformTrade s).1.integral_mul_eq 1 (f := fun z => a + b * z) hi]
  change ∫ z, (a + b * z) * _ ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral,
    intervalIntegral.integral_congr (g := fun z => if s < z then
      (-(a * s)) + (a - b * s) * z + b * z ^ 2 else 0) fun z hz => by
        rw [Set.uIcc_of_le zero_le_one] at hz
        simp only [thresholdTrade_buyer hs hz]
        split_ifs <;> ring,
    MWG.MechanismDesign.au_int_gt, MWG.MechanismDesign.clamp01_of_mem hs, trade_integral_quadratic]
  ring

/-- `E[q (a + b θ_S)]` for a threshold rule. -/
theorem thresholdTrade_integral_seller {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    ∫ θ, thresholdTrade s θ * (a + b * θ 0) ∂prior uniformTrade =
      a * ((1 - s) ^ 2 / 2) + b * ((1 - s) ^ 3 / 6) := by
  have := (uniformTrade 0).isProbabilityMeasure
  have hi : Integrable (fun z => a + b * z) (uniformTrade 0).measure :=
    (integrable_const a).add ((integrable_id_measure uniform01).const_mul b)
  rw [(thresholdTrade_isTradeRule uniformTrade s).1.integral_mul_eq 0 (f := fun z => a + b * z) hi]
  change ∫ z, (a + b * z) * _ ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral,
    intervalIntegral.integral_congr (g := fun z => if z < 1 - s then
      (a * (1 - s)) + (b * (1 - s) - a) * z + (-b) * z ^ 2 else 0) fun z hz => by
        rw [Set.uIcc_of_le zero_le_one] at hz
        simp only [thresholdTrade_seller hs hz]
        split_ifs <;> ring,
    MWG.MechanismDesign.au_int_lt,
    MWG.MechanismDesign.clamp01_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    trade_integral_quadratic]
  ring

/-- **(3.77)** (Börgers, p. 73): the buyer's expected payment under a threshold rule, with the
payments of Proposition 3.13. -/
theorem equation_3_77 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, thresholdTrade s θ * (uniformTrade 1).virtualValue (θ 1) ∂prior uniformTrade =
      1 / 3 * s ^ 3 - 1 / 2 * s ^ 2 + 1 / 6 := by
  have e : ∫ θ, thresholdTrade s θ * (uniformTrade 1).virtualValue (θ 1) ∂prior uniformTrade =
      ∫ θ, thresholdTrade s θ * (-1 + 2 * θ 1) ∂prior uniformTrade :=
    integral_congr_ae ((ae_isProfile uniformTrade).mono fun θ hθ => by
      simp only [(uniformTrade_virtual 1 (hθ 1)).1]; ring)
  rw [e, thresholdTrade_integral_buyer hs]
  ring

/-- **(3.78)** (Börgers, p. 73): the seller's expected receipt under a threshold rule, with the
payments of Proposition 3.13. -/
theorem equation_3_78 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (uniformTrade 0).hi - ∫ θ, (1 - thresholdTrade s θ) * (uniformTrade 0).virtualCost (θ 0)
        ∂prior uniformTrade = 1 / 3 * (1 - s) ^ 3 ∧
      ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade =
        1 / 3 * (1 - s) ^ 3 := by
  have hc := integrable_cost uniformTrade
  have hq := (thresholdTrade_isTradeRule uniformTrade s).1
  have e : ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade =
      ∫ θ, thresholdTrade s θ * (0 + 2 * θ 0) ∂prior uniformTrade :=
    integral_congr_ae ((ae_isProfile uniformTrade).mono fun θ hθ => by
      simp only [(uniformTrade_virtual 0 (hθ 0)).2]; ring)
  have h2 : ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade =
      1 / 3 * (1 - s) ^ 3 := by
    rw [e, thresholdTrade_integral_seller hs]; ring
  refine ⟨?_, h2⟩
  have e3 : ∫ θ, (1 - thresholdTrade s θ) * (uniformTrade 0).virtualCost (θ 0)
      ∂prior uniformTrade = ∫ θ, (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade -
        ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade := by
    rw [← integral_sub hc (hq.integrable_mul hc)]
    exact integral_congr_ae (Eventually.of_forall fun θ => by ring)
  rw [e3, h2, integral_cost]
  ring

/-- The designer's expected surplus under a threshold rule: (3.77) minus (3.78). -/
theorem thresholdTrade_surplus {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, thresholdTrade s θ * virtualGain uniformTrade θ ∂prior uniformTrade =
      (1 - s) ^ 2 * (4 * s - 1) / 6 := by
  have hq := (thresholdTrade_isTradeRule uniformTrade s).1
  have e : ∫ θ, thresholdTrade s θ * virtualGain uniformTrade θ ∂prior uniformTrade =
      ∫ θ, thresholdTrade s θ * (uniformTrade 1).virtualValue (θ 1) ∂prior uniformTrade -
        ∫ θ, thresholdTrade s θ * (uniformTrade 0).virtualCost (θ 0) ∂prior uniformTrade := by
    rw [← integral_sub (hq.integrable_mul (integrable_value uniformTrade))
      (hq.integrable_mul (integrable_cost uniformTrade))]
    exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [virtualGain]; ring)
  rw [e, equation_3_77 hs, (equation_3_78 hs).2]
  ring

/-- **(3.79), (3.80)** (Börgers, pp. 73-74): the budget balances iff `s = 1/4` or `s = 1`. -/
theorem equation_3_80 (s : ℝ) :
    1 / 3 * s ^ 3 - 1 / 2 * s ^ 2 + 1 / 6 = 1 / 3 * (1 - s) ^ 3 ↔ s = 1 / 4 ∨ s = 1 := by
  have e : 1 / 3 * s ^ 3 - 1 / 2 * s ^ 2 + 1 / 6 - 1 / 3 * (1 - s) ^ 3 =
      2 / 3 * ((s - 1 / 4) * (s - 1) ^ 2) := by ring
  rw [← sub_eq_zero, e]
  simp [sub_eq_zero]

/-- Börgers, p. 74: the solution `s = 1/4` is of the form `l / (1 + 2 l)` with `l > 0`, namely for
`l = 1/2` only; the solution `s = 1` is not of this form. -/
theorem claim_3_4_threshold_multiplier {l : ℝ} (hl : 0 < l) :
    (l / (1 + 2 * l) = 1 / 4 ↔ l = 1 / 2) ∧ l / (1 + 2 * l) ≠ 1 := by
  have hr : 0 < 1 + 2 * l := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hr.ne']
    constructor <;> intro h <;> linarith
  · rw [Ne, div_eq_iff hr.ne']
    intro h
    linarith

/-! ### Propositions 3.15 and 3.16 -/

namespace TradeMechanism

variable {M : TradeMechanism}

/-- **Proposition 3.15** (Börgers, p. 74), with all optimal mechanisms. Let both types be uniform on
`[0, 1]`. An incentive compatible mechanism is individually rational and budget balanced and
maximises expected welfare among all such mechanisms iff trade takes place, outside a set of
probability zero, exactly when `θ_B - θ_S > 1/4`, and the payment formulas of Proposition 3.13
hold. -/
theorem proposition_3_15 (hM : M.IsAdmissible uniformTrade) (hIC : M.IsIC uniformTrade) :
    M.IsSecondBest uniformTrade ↔
      M.q =ᵐ[prior uniformTrade] thresholdTrade (1 / 4) ∧ M.HasTightPayments uniformTrade := by
  have hq4 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [proposition_3_13 uniformTrade_overlap.1 uniformTrade_overlap.2 uniformTrade_assumption.1 hM
    hIC, claim_3_4_K_zero]
  have hval : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → M.q =ᵐ[prior uniformTrade] thresholdTrade s →
      ∫ θ, M.q θ * virtualGain uniformTrade θ ∂prior uniformTrade =
        (1 - s) ^ 2 * (4 * s - 1) / 6 := fun hs h => by
    rw [← thresholdTrade_surplus hs]
    exact integral_congr_ae (h.mono fun θ hθ => by simp only [hθ])
  constructor
  · rintro ⟨⟨l, hl, h⟩, hb, hT⟩
    have h1 := h.trans (discountedTrade_uniform hl)
    have hr : 0 < 1 + 2 * l := by linarith
    have hs : l / (1 + 2 * l) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hl hr).le, (div_le_one hr).2 (by linarith)⟩
    rw [hval hs h1] at hb
    have h2 : l / (1 + 2 * l) = 1 / 4 := by
      have h3 : (1 - l / (1 + 2 * l)) ≠ 0 := fun h3 =>
        (claim_3_4_threshold_multiplier hl).2 (by linarith)
      have h4 : (1 - l / (1 + 2 * l)) ^ 2 * (4 * (l / (1 + 2 * l)) - 1) = 0 := by linarith
      have := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 h3)
      linarith
    rw [h2] at h1
    exact ⟨h1, hT⟩
  · rintro ⟨h, hT⟩
    have hl : (0 : ℝ) < 1 / 2 := by norm_num
    have h1 := discountedTrade_uniform hl
    rw [(claim_3_4_threshold_multiplier hl).1.2 rfl] at h1
    refine ⟨⟨1 / 2, hl, h.trans h1.symm⟩, ?_, hT⟩
    rw [hval hq4 h]
    norm_num

/-- **Proposition 3.16** (Börgers, p. 74), with all optimal mechanisms. Let both types be uniform on
`[0, 1]`. An incentive compatible mechanism is individually rational and maximises expected profit
among all such mechanisms iff trade takes place, outside a set of probability zero, exactly when
`θ_B - θ_S > 1/2`, and the payment formulas of Proposition 3.14 hold. -/
theorem proposition_3_16 (hM : M.IsAdmissible uniformTrade) (hIC : M.IsIC uniformTrade) :
    M.IsProfitMax uniformTrade ↔
      M.q =ᵐ[prior uniformTrade] thresholdTrade (1 / 2) ∧ M.HasTightPayments uniformTrade := by
  rw [proposition_3_14_strict uniformTrade_assumption.1 (Or.inl uniformTrade_assumption.2.1) hM hIC]
  have h : profitTrade uniformTrade =ᵐ[prior uniformTrade] thresholdTrade (1 / 2) := by
    filter_upwards [ae_isProfile uniformTrade] with θ hθ
    rw [thresholdTrade_apply]
    have e := uniform_virtualGain hθ
    split_ifs with h
    · exact profitTrade_of_pos (by rw [e]; linarith)
    · exact profitTrade_of_nonpos (by rw [e]; linarith)
  exact and_congr_left fun _ => ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

end TradeMechanism

/-- With uniform types the first-best rule is the threshold rule with `s = 0`, almost surely. -/
theorem efficientTrade_uniform : efficientTrade =ᵐ[prior uniformTrade] thresholdTrade 0 := by
  filter_upwards [ae_values_ne uniformTrade] with θ hθ
  rw [thresholdTrade_apply]
  rcases lt_or_gt_of_ne hθ with h | h
  · rw [efficientTrade_of_lt h]
    simp [not_lt.2 h.le]
  · rw [efficientTrade_of_le h.le]
    simp [h]

/-- The probability of trade and the expected gains from trade under a threshold rule. -/
theorem thresholdTrade_values {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, thresholdTrade s θ ∂prior uniformTrade = (1 - s) ^ 2 / 2 ∧
      ∫ θ, thresholdTrade s θ * tradeGain θ ∂prior uniformTrade =
        1 / 6 - s ^ 2 / 2 + s ^ 3 / 3 := by
  have hq := (thresholdTrade_isTradeRule uniformTrade s).1
  constructor
  · have h := thresholdTrade_integral_seller hs 1 0
    simp only [zero_mul, add_zero, mul_one, one_mul] at h
    exact h
  · have h1 := thresholdTrade_integral_buyer hs 0 1
    have h0 := thresholdTrade_integral_seller hs 0 1
    simp only [zero_add, one_mul, zero_mul] at h1 h0
    have e : ∫ θ, thresholdTrade s θ * tradeGain θ ∂prior uniformTrade =
        ∫ θ, thresholdTrade s θ * θ 1 ∂prior uniformTrade -
          ∫ θ, thresholdTrade s θ * θ 0 ∂prior uniformTrade := by
      rw [← integral_sub (hq.integrable_mul (integrable_type uniformTrade 1))
        (hq.integrable_mul (integrable_type uniformTrade 0))]
      exact integral_congr_ae (Eventually.of_forall fun θ => by simp only [tradeGain]; ring)
    rw [e, h1, h0]
    ring

/-- "In both mechanisms, trade takes place less frequently than in the first best, but an expected
profit-maximising mechanism designer arranges for less trade than an expected welfare-maximising
mechanism designer" (Börgers, p. 74), in numbers: the probabilities of trade are `1/2`, `9/32` and
`1/8`, the expected gains from trade `1/6`, `9/64` and `1/12`, and the largest profit is `1/24`. -/
theorem example_3_4_values :
    ∫ θ, efficientTrade θ ∂prior uniformTrade = 1 / 2 ∧
      ∫ θ, thresholdTrade (1 / 4) θ ∂prior uniformTrade = 9 / 32 ∧
      ∫ θ, thresholdTrade (1 / 2) θ ∂prior uniformTrade = 1 / 8 ∧
      ∫ θ, efficientTrade θ * tradeGain θ ∂prior uniformTrade = 1 / 6 ∧
      ∫ θ, thresholdTrade (1 / 4) θ * tradeGain θ ∂prior uniformTrade = 9 / 64 ∧
      ∫ θ, thresholdTrade (1 / 2) θ * tradeGain θ ∂prior uniformTrade = 1 / 12 ∧
      ∀ M : TradeMechanism, M.IsProfitMax uniformTrade → M.surplus uniformTrade = 1 / 24 := by
  have h0 := thresholdTrade_values (s := 0) ⟨le_rfl, zero_le_one⟩
  have h4 := thresholdTrade_values (s := 1 / 4) ⟨by norm_num, by norm_num⟩
  have h2 := thresholdTrade_values (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 : ∫ θ, efficientTrade θ ∂prior uniformTrade =
      ∫ θ, thresholdTrade 0 θ ∂prior uniformTrade := integral_congr_ae efficientTrade_uniform
  have e2 : ∫ θ, efficientTrade θ * tradeGain θ ∂prior uniformTrade =
      ∫ θ, thresholdTrade 0 θ * tradeGain θ ∂prior uniformTrade :=
    integral_congr_ae (efficientTrade_uniform.mono fun θ hθ => by simp only [hθ])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun M hM => ?_⟩
  · rw [e1, h0.1]; norm_num
  · rw [h4.1]; norm_num
  · rw [h2.1]; norm_num
  · rw [e2, h0.2]; norm_num
  · rw [h4.2]; norm_num
  · rw [h2.2]; norm_num
  · obtain ⟨hq, hT⟩ := (TradeMechanism.proposition_3_16 hM.1.1 hM.1.2.1).1 hM
    rw [TradeMechanism.equation_3_73 hM.1.1 hM.1.2.1 hT]
    have e : ∫ θ, M.q θ * virtualGain uniformTrade θ ∂prior uniformTrade =
        ∫ θ, thresholdTrade (1 / 2) θ * virtualGain uniformTrade θ ∂prior uniformTrade :=
      integral_congr_ae (hq.mono fun θ hθ => by simp only [hθ])
    rw [e, thresholdTrade_surplus ⟨by norm_num, by norm_num⟩]
    norm_num

/-- **The sentence on p. 67** (Börgers) that in the pivot mechanism the constraints of "the lowest
type of the seller and the highest type of the buyer" hold with equality **is false** as printed:
with uniform types the lowest type of the seller, `0`, has the expected utility `1/2`, and so has
the highest type of the buyer. The correct types are in `tradePivot_binds`. -/
theorem claim_3_4_extreme_types_printed_false :
    (tradePivot uniformTrade).US uniformTrade (uniformTrade 0).lo = 1 / 2 ∧
      (tradePivot uniformTrade).UB uniformTrade (uniformTrade 1).hi = 1 / 2 := by
  have hA := tradePivot_isAdmissible uniformTrade
  have hp := isProbabilityMeasure_prior uniformTrade
  have hE : ∀ i : Fin 2, ∫ y : Fin 2 → ℝ, y i ∂prior uniformTrade = 1 / 2 := fun i => by
    have h1 := integral_map (μ := prior uniformTrade) (measurable_pi_apply i).aemeasurable
      (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
    rw [(measurePreserving_type uniformTrade i).map_eq] at h1
    rw [← h1]
    change ∫ x, x ∂uniform01.measure = _
    rw [MWG.MechanismDesign.uniform01_integral]
    simp
  constructor
  · have h := (TradeMechanism.seller_utility hA (uniformTrade 0).lo (lo_mem (uniformTrade 0))).2
    rw [TradeMechanism.US, add_comm, mul_comm, ← h, ← hE 1]
    refine integral_congr_ae ?_
    filter_upwards [ae_isProfile uniformTrade] with y hy
    obtain ⟨h1, h2⟩ := (isProfile_uniformTrade.1 hy).2
    simp only [tradePivot, uniformTrade_lo, uniformTrade_hi, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [efficientTrade_of_le (θ := ![0, y 1]) (by simpa using h1)]
    rcases h2.eq_or_lt with h3 | h3
    · rw [h3]; ring
    · rw [efficientTrade_of_lt (θ := ![1, y 1]) (by simpa using h3)]; ring
  · have h := (TradeMechanism.buyer_utility hA (uniformTrade 1).hi (hi_mem (uniformTrade 1))).2
    rw [TradeMechanism.UB, mul_comm, ← h]
    have h4 : ∫ y : Fin 2 → ℝ, (1 - y 0) ∂prior uniformTrade = 1 / 2 := by
      rw [integral_sub (integrable_const _) (integrable_type uniformTrade 0), hE]
      simp
      norm_num
    rw [← h4]
    refine integral_congr_ae ?_
    filter_upwards [ae_isProfile uniformTrade] with y hy
    obtain ⟨h1, h2⟩ := (isProfile_uniformTrade.1 hy).1
    simp only [tradePivot, uniformTrade_lo, uniformTrade_hi, Matrix.cons_val_zero]
    rw [efficientTrade_of_le (θ := ![y 0, 1]) (by simpa using h2)]
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; ring
    · rw [efficientTrade_of_lt (θ := ![y 0, 0]) (by simpa using h3)]; ring

end Borgers.BayesianExamples

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payment rules and simple institutions for trade with uniform types

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.6 (p. 75), the parts of
Problems (c) and (d) about Example 3.4: both types are uniform on `[0, 1]`.

* `threshold_tight`: the interim transfers of Propositions 3.13 and 3.14 for a threshold rule.
* `problem_3_c_trade`: trade iff `θ_B - θ_S > 1/4`, at the price `(θ_S + θ_B)/3 + 1/6`. This
  mechanism is second best, balances the budget at every type vector, and no trader regrets
  participation at any type vector.
* `equation_3_64_printed_false`: the monotonicities in (3.64) are printed the wrong way round.
* `problem_3_d_trade_double_auction`: it is the outcome of an equilibrium in linear bids of the
  double auction in which trade takes place at the average of the two bids (Chatterjee and
  Samuelson; the equilibrium is Exercise 23.B.4 of the project on MWG, Chapter 23).
* `problem_3_d_trade_commission`: the profit-maximising mechanism is the outcome of the following
  institution. The seller posts a price, the buyer accepts or rejects, and the designer keeps half
  of the price as a commission. The seller's optimal price is `θ_S + 1/2`.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity uniform01 clamp01)

theorem integral_posPart_right {c z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    ∫ s in (0 : ℝ)..z, (if c < s then s - c else 0) = if c < z then (z - c) ^ 2 / 2 else 0 := by
  have e : ∀ s : ℝ, (if c < s then s - c else 0) = max (s - c) 0 := fun s => by
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
  have hcont : Continuous fun s : ℝ => if c < s then s - c else 0 := by
    simp only [e]; fun_prop
  split_ifs with h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 c)
      (hcont.intervalIntegrable c z),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := 0) (b := c) fun s hs => by
        rw [Set.uIcc_of_le hc] at hs
        simp only [e]
        exact max_eq_right (by linarith [hs.2]),
      intervalIntegral.integral_congr (g := fun s => -c + 1 * s + 0 * s ^ 2) (a := c) (b := z)
        fun s hs => by
          rw [Set.uIcc_of_le h.le] at hs
          simp only [e]
          rw [max_eq_left (by linarith [hs.1])]
          ring,
      trade_integral_quadratic]
    simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hz.1] at hs
      simp only [e]
      exact max_eq_right (by linarith [hs.2])]
    simp

theorem integral_posPart_left {c z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hc : c ≤ 1) :
    ∫ s in z..1, (if s < c then c - s else 0) = if z < c then (c - z) ^ 2 / 2 else 0 := by
  have e : ∀ s : ℝ, (if s < c then c - s else 0) = max (c - s) 0 := fun s => by
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
  have hcont : Continuous fun s : ℝ => if s < c then c - s else 0 := by
    simp only [e]; fun_prop
  split_ifs with h
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable z c)
      (hcont.intervalIntegrable c 1),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := c) (b := 1) fun s hs => by
        rw [Set.uIcc_of_le hc] at hs
        simp only [e]
        exact max_eq_right (by linarith [hs.1]),
      intervalIntegral.integral_congr (g := fun s => c + (-1) * s + 0 * s ^ 2) (a := z) (b := c)
        fun s hs => by
          rw [Set.uIcc_of_le h.le] at hs
          simp only [e]
          rw [max_eq_left (by linarith [hs.2])]
          ring,
      trade_integral_quadratic]
    simp
    ring
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le hz.2] at hs
      simp only [e]
      exact max_eq_right (by linarith [hs.1])]
    simp

/-- For a threshold rule the payment formulas are `T_B(z) = (z² - s²)/2` for `z > s`,
`T_S(z) = ((1 - s)² - z²)/2` for `z < 1 - s`, and zero otherwise. -/
theorem threshold_tight {M : TradeMechanism} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hq : M.q = thresholdTrade s)
    (hB : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      M.TB uniformTrade z = if s < z then (z ^ 2 - s ^ 2) / 2 else 0)
    (hS : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      M.TS uniformTrade z = if z < 1 - s then ((1 - s) ^ 2 - z ^ 2) / 2 else 0) :
    M.HasTightPayments uniformTrade := by
  have qB : ∀ z ∈ Set.Icc (0 : ℝ) 1, M.QB uniformTrade z = if s < z then z - s else 0 :=
    fun z hz => by rw [TradeMechanism.QB, hq, thresholdTrade_buyer hs hz]
  have qS : ∀ z ∈ Set.Icc (0 : ℝ) 1, M.QS uniformTrade z = if z < 1 - s then 1 - s - z else 0 :=
    fun z hz => by rw [TradeMechanism.QS, hq, thresholdTrade_seller hs hz]
  constructor
  · intro z hz
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := hz
    have e : ∫ x in (uniformTrade 1).lo..z, M.QB uniformTrade x =
        ∫ x in (0 : ℝ)..z, if s < x then x - s else 0 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      change x ∈ Set.uIcc (0 : ℝ) z at hx
      rw [Set.uIcc_of_le hz'.1] at hx
      exact qB x ⟨hx.1, hx.2.trans hz'.2⟩
    rw [e, integral_posPart_right hz' hs.1, hB z hz', qB z hz']
    split_ifs <;> ring
  · intro z hz
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := hz
    have hc : Continuous fun x : ℝ => if x < 1 - s then 1 - s - x else 0 := by
      have : (fun x : ℝ => if x < 1 - s then 1 - s - x else 0) = fun x => max (1 - s - x) 0 := by
        funext x
        split_ifs with h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by linarith)]
      rw [this]; fun_prop
    have e : ∫ x in z..(uniformTrade 0).hi, (1 - M.QS uniformTrade x) =
        ∫ x in z..(1 : ℝ), (1 - if x < 1 - s then 1 - s - x else 0) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      change x ∈ Set.uIcc z 1 at hx
      rw [Set.uIcc_of_le hz'.2] at hx
      simp only [qS x ⟨hz'.1.trans hx.1, hx.2⟩]
    rw [e, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      integral_posPart_left hz' (by linarith [hs.1]), hS z hz', qS z hz', uniformTrade_hi]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    split_ifs <;> ring

/-- The interim transfer of the buyer when he pays `a + b θ_S + c θ_B` in the case of trade. -/
theorem interim_affine_buyer {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (a b c : ℝ) :
    interimMean uniformTrade 1 (fun θ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ) z =
      if s < z then (a + c * z) * (z - s) + b * ((z - s) ^ 2 / 2) else 0 := by
  have hm : Measurable fun θ : Fin 2 → ℝ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ :=
    (((measurable_pi_apply 0).const_mul b).const_add a |>.add
      ((measurable_pi_apply 1).const_mul c)).mul (measurable_thresholdTrade s)
  rw [interimMean_one _ hm]
  change ∫ x, (a + b * (![x, z] : Fin 2 → ℝ) 0 + c * (![x, z] : Fin 2 → ℝ) 1) *
    thresholdTrade s ![x, z] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (a + b * (![x, z] : Fin 2 → ℝ) 0 + c * (![x, z] : Fin 2 → ℝ) 1) *
      thresholdTrade s ![x, z] = if x < z - s then (a + c * z) + b * x else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases h : x < z - s
    · have h' : s < z - x := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬s < z - x := fun h' => h (by linarith)
      simp only [h, h', ↓reduceIte, mul_zero]
  simp only [e]
  rw [MWG.MechanismDesign.au_int_lt, MWG.MechanismDesign.au_int_affine]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith, by linarith [hz.2, hs.1]⟩]; ring
  · rw [MWG.MechanismDesign.clamp01_of_nonpos (by linarith)]; ring

/-- The interim transfer of the seller when she receives `a + b θ_S + c θ_B` in the case of
trade. -/
theorem interim_affine_seller {s z : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (a b c : ℝ) :
    interimMean uniformTrade 0 (fun θ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ) z =
      if z < 1 - s then (a + b * z) * (1 - s - z) + c * ((1 - (z + s) ^ 2) / 2) else 0 := by
  have hm : Measurable fun θ : Fin 2 → ℝ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ :=
    (((measurable_pi_apply 0).const_mul b).const_add a |>.add
      ((measurable_pi_apply 1).const_mul c)).mul (measurable_thresholdTrade s)
  rw [interimMean_zero _ hm]
  change ∫ x, (a + b * (![z, x] : Fin 2 → ℝ) 0 + c * (![z, x] : Fin 2 → ℝ) 1) *
    thresholdTrade s ![z, x] ∂uniform01.measure = _
  rw [MWG.MechanismDesign.uniform01_integral]
  have e : ∀ x : ℝ, (a + b * (![z, x] : Fin 2 → ℝ) 0 + c * (![z, x] : Fin 2 → ℝ) 1) *
      thresholdTrade s ![z, x] = if z + s < x then (a + b * z) + c * x else 0 := fun x => by
    rw [thresholdTrade_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases h : z + s < x
    · have h' : s < x - z := by linarith
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬s < x - z := fun h' => h (by linarith)
      simp only [h, h', ↓reduceIte, mul_zero]
  simp only [e]
  rw [MWG.MechanismDesign.au_int_gt, MWG.MechanismDesign.au_int_affine]
  split_ifs with h
  · rw [MWG.MechanismDesign.clamp01_of_mem ⟨by linarith [hz.1, hs.1], by linarith⟩]; ring
  · rw [MWG.MechanismDesign.clamp01_of_one_le (by linarith)]; ring

/-- The mechanism with a threshold rule and transfers that are affine in the types in the case of
trade is admissible. -/
theorem affine_isAdmissible (s a b c a' b' c' : ℝ) :
    (⟨thresholdTrade s, fun θ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ,
      fun θ => (a' + b' * θ 0 + c' * θ 1) * thresholdTrade s θ⟩ : TradeMechanism).IsAdmissible
        uniformTrade := by
  have hm : ∀ a b c : ℝ,
      Measurable fun θ : Fin 2 → ℝ => (a + b * θ 0 + c * θ 1) * thresholdTrade s θ :=
    fun a b c => (((measurable_pi_apply 0).const_mul b).const_add a |>.add
      ((measurable_pi_apply 1).const_mul c)).mul (measurable_thresholdTrade s)
  have key : ∀ a b c : ℝ, ∀ θ, IsProfile uniformTrade θ →
      |(a + b * θ 0 + c * θ 1) * thresholdTrade s θ| ≤ |a| + |b| + |c| := by
    intro a b c θ hθ
    obtain ⟨h0, h1⟩ := isProfile_uniformTrade.1 hθ
    have hq := (thresholdTrade_isTradeRule uniformTrade s).1.mem_Icc θ hθ
    rw [abs_mul, abs_of_nonneg hq.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_))
    · rw [abs_mul, abs_of_nonneg h0.1]
      exact mul_le_of_le_one_right (abs_nonneg _) h0.2
    · rw [abs_mul, abs_of_nonneg h1.1]
      exact mul_le_of_le_one_right (abs_nonneg _) h1.2
  refine TradeMechanism.isAdmissible_of_bdd (thresholdTrade_isTradeRule uniformTrade s).1
    (hm a b c) (hm a' b' c') (B := (|a| + |b| + |c|) + (|a'| + |b'| + |c'|)) fun θ hθ =>
      ⟨(key a b c θ hθ).trans (le_add_of_nonneg_right (by positivity)),
        (key a' b' c' θ hθ).trans (le_add_of_nonneg_left (by positivity))⟩

/-- A mechanism with a threshold rule and tight payments is incentive compatible. -/
theorem threshold_isIC {M : TradeMechanism} {s : ℝ} (hq : M.q = thresholdTrade s)
    (hT : M.HasTightPayments uniformTrade) : M.IsIC uniformTrade := by
  have h := monotone_trade_set (D := uniformTrade)
    (measurableSet_lt (measurable_const (a := s)) measurable_tradeGain)
    fun x _ x' _ b _ b' _ h1 h2 h3 => by
      have h3' : s < b - x := by simpa [tradeGain] using h3
      have : s < b' - x' := by linarith
      simpa [tradeGain] using this
  refine hT.isIC ?_ ?_
  · rw [TradeMechanism.QS, hq]; exact h.1
  · rw [TradeMechanism.QB, hq]; exact h.2

/-! ### Problem (c) -/

/-- Trade iff `θ_B - θ_S > 1/4`, at the price `(θ_S + θ_B)/3 + 1/6`. -/
noncomputable def linearPriceTrade : TradeMechanism where
  q := thresholdTrade (1 / 4)
  tS θ := (1 / 6 + 1 / 3 * θ 0 + 1 / 3 * θ 1) * thresholdTrade (1 / 4) θ
  tB θ := (1 / 6 + 1 / 3 * θ 0 + 1 / 3 * θ 1) * thresholdTrade (1 / 4) θ

/-- **Problem (c)** of Section 3.6 for Proposition 3.15 (Börgers, p. 75). With uniform types, trade
iff `θ_B - θ_S > 1/4` at the price `(θ_S + θ_B)/3 + 1/6` is incentive compatible, individually
rational (at every type vector) and ex post budget balanced, and it is a second-best mechanism. -/
theorem problem_3_c_trade : linearPriceTrade.IsIC uniformTrade ∧
    linearPriceTrade.IsIR uniformTrade ∧ linearPriceTrade.IsBalanced uniformTrade ∧
    linearPriceTrade.IsExPostIR uniformTrade ∧ linearPriceTrade.IsSecondBest uniformTrade := by
  have hs : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA : linearPriceTrade.IsAdmissible uniformTrade := affine_isAdmissible _ _ _ _ _ _ _
  have hT : linearPriceTrade.HasTightPayments uniformTrade := by
    refine threshold_tight hs rfl (fun z hz => ?_) fun z hz => ?_
    · refine (interim_affine_buyer hs hz (1 / 6) (1 / 3) (1 / 3)).trans ?_
      split_ifs <;> ring
    · refine (interim_affine_seller hs hz (1 / 6) (1 / 3) (1 / 3)).trans ?_
      split_ifs <;> ring
  have hIC := threshold_isIC (s := 1 / 4) rfl hT
  have hSB := (TradeMechanism.proposition_3_15 hA hIC).2 ⟨EventuallyEq.rfl, hT⟩
  refine ⟨hIC, hSB.1.isIR, fun _ _ => rfl, fun θ hθ => ?_, hSB⟩
  obtain ⟨h0, h1⟩ := isProfile_uniformTrade.1 hθ
  simp only [linearPriceTrade, thresholdTrade_apply]
  split_ifs with h
  · exact ⟨by linarith [h1.2], by linarith [h0.1]⟩
  · simp

/-- **(3.64) is false** as printed (Börgers, p. 69), where `Q_S` has to be increasing and `Q_B`
decreasing. In the incentive compatible mechanism `linearPriceTrade` the seller's probability of
trade falls from `3/4` at the type `0` to `0` at the type `1`, and the buyer's rises from `0` to
`3/4`. The correct condition is part of `claim_3_4_seller_isIC` and `claim_3_4_buyer_isIC`. -/
theorem equation_3_64_printed_false : linearPriceTrade.IsIC uniformTrade ∧
    ¬MonotoneOn (linearPriceTrade.QS uniformTrade) (Set.Icc 0 1) ∧
    ¬AntitoneOn (linearPriceTrade.QB uniformTrade) (Set.Icc 0 1) := by
  have hs : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨problem_3_c_trade.1, fun h => ?_, fun h => ?_⟩
  · have h1 : interimMean uniformTrade 0 (thresholdTrade (1 / 4)) 0 ≤
        interimMean uniformTrade 0 (thresholdTrade (1 / 4)) 1 := h m0 m1 zero_le_one
    rw [thresholdTrade_seller hs m0, thresholdTrade_seller hs m1] at h1
    norm_num at h1
  · have h1 : interimMean uniformTrade 1 (thresholdTrade (1 / 4)) 1 ≤
        interimMean uniformTrade 1 (thresholdTrade (1 / 4)) 0 := h m0 m1 zero_le_one
    rw [thresholdTrade_buyer hs m0, thresholdTrade_buyer hs m1] at h1
    norm_num at h1

/-! ### Problem (d) -/

/-- **Problem (d)** of Section 3.6 for the welfare-maximising trade mechanism (Börgers, p. 75). With
uniform types, both traders submit a bid; trade takes place iff the buyer's bid exceeds the seller's
bid, at the average of the two bids. The bids `2 θ_S / 3 + 1/4` and `2 θ_B / 3 + 1/12` form a
Bayesian Nash equilibrium, and its outcome (who has the good, and the net transfers) at every type
vector is that of the second-best mechanism `linearPriceTrade`. -/
theorem problem_3_d_trade_double_auction :
    MWG.MechanismDesign.IsBNEOn
        (MWG.MechanismDesign.indepBeliefs MWG.MechanismDesign.unif2)
        (MWG.MechanismDesign.linU MWG.MechanismDesign.allocV) MWG.MechanismDesign.daMech
        MWG.MechanismDesign.daStrat (fun _ => Set.Icc 0 1) (fun _ => Set.Ici 0) ∧
      MWG.MechanismDesign.unif2 = prior uniformTrade ∧
      (∀ x, MWG.MechanismDesign.daStrat 0 x = 2 / 3 * x + 1 / 4 ∧
        MWG.MechanismDesign.daStrat 1 x = 2 / 3 * x + 1 / 12) ∧
      (∀ θ : Fin 2 → ℝ, MWG.MechanismDesign.daMech.outcome
          (MWG.MechanismDesign.play MWG.MechanismDesign.daStrat θ) =
        (![1 - linearPriceTrade.q θ, linearPriceTrade.q θ],
          ![linearPriceTrade.tS θ, -linearPriceTrade.tB θ])) ∧
      linearPriceTrade.IsSecondBest uniformTrade := by
  refine ⟨MWG.MechanismDesign.exercise_23_B_4a, rfl, fun x => ?_, fun θ => ?_,
    problem_3_c_trade.2.2.2.2⟩
  · simp [MWG.MechanismDesign.daStrat]
  · rw [MWG.MechanismDesign.exercise_23_B_4a_outcome]
    simp only [linearPriceTrade, thresholdTrade_apply]
    by_cases h : θ 0 + 1 / 4 < θ 1
    · have h1 : 1 / 4 < θ 1 - θ 0 := by linarith
      have h2 : ¬θ 1 ≤ θ 0 + 1 / 4 := not_le.2 h
      simp only [h, h1, h2, ↓reduceIte, sub_self, mul_one]
      congr 2
      · ring
      · congr 1; ring
    · have h1 : ¬1 / 4 < θ 1 - θ 0 := fun h1 => h (by linarith)
      have h2 : θ 1 ≤ θ 0 + 1 / 4 := not_lt.1 h
      simp only [h, h1, h2, ↓reduceIte, sub_zero, mul_zero]

/-- The outcome of trade through a broker with a commission of one half: the buyer pays the posted
price `θ_S + 1/2` if his value exceeds it, and the seller receives half of the price. -/
noncomputable def commissionTrade : TradeMechanism where
  q := thresholdTrade (1 / 2)
  tS θ := (1 / 4 + 1 / 2 * θ 0 + 0 * θ 1) * thresholdTrade (1 / 2) θ
  tB θ := (1 / 2 + 1 * θ 0 + 0 * θ 1) * thresholdTrade (1 / 2) θ

/-- The expected utility of a seller of type `x` who posts the price `P`, when the buyer accepts a
price below his value and the seller has to give up half of the price: she gets `P/2` from a sale,
and keeps the good otherwise. -/
noncomputable def commissionPayoff (x P : ℝ) : ℝ :=
  ∫ b, (if P < b then P / 2 else x) ∂uniform01.measure

theorem commissionPayoff_eq (x P : ℝ) :
    commissionPayoff x P = x + (P / 2 - x) * (1 - clamp01 P) := by
  rw [commissionPayoff, MWG.MechanismDesign.uniform01_integral]
  have e : ∀ b : ℝ, (if P < b then P / 2 else x) = x + if P < b then (P / 2 - x) + 0 * b else 0 :=
    fun b => by split_ifs <;> ring
  simp only [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const (MWG.MechanismDesign.au_ii_gt _ _ _),
    MWG.MechanismDesign.au_int_gt, MWG.MechanismDesign.au_int_affine]
  simp

/-- **Problem (d)** of Section 3.6 for the profit-maximising trade mechanism (Börgers, p. 75). With
uniform types, let the seller post a price that the buyer can accept or reject, and let the designer
keep half of the price. (1) The price `θ_S + 1/2` is optimal for the seller among all prices.
(2) The buyer does best by accepting exactly the prices below his value. (3) The outcome at every
type vector is `commissionTrade`: trade iff `θ_B > θ_S + 1/2`, the buyer pays `θ_S + 1/2`, the
seller gets half of it. (4) This mechanism maximises the designer's expected profit among all
incentive compatible and individually rational mechanisms. -/
theorem problem_3_d_trade_commission :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ P : ℝ, commissionPayoff x P ≤ commissionPayoff x (x + 1 / 2)) ∧
      (∀ b P : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, a * (b - P) ≤ (if P < b then 1 else 0) * (b - P)) ∧
      (∀ θ : Fin 2 → ℝ, commissionTrade.q θ = (if θ 0 + 1 / 2 < θ 1 then 1 else 0) ∧
        commissionTrade.tB θ = (if θ 0 + 1 / 2 < θ 1 then θ 0 + 1 / 2 else 0) ∧
        commissionTrade.tS θ = commissionTrade.tB θ / 2) ∧
      commissionTrade.IsProfitMax uniformTrade := by
  refine ⟨fun x hx P => ?_, fun b P a ha => ?_, fun θ => ?_, ?_⟩
  · rw [commissionPayoff_eq, commissionPayoff_eq]
    have hc := MWG.MechanismDesign.clamp01_mem P
    -- the best price yields at least the value of the good
    have hbest : (P / 2 - x) * (1 - clamp01 P) ≤
        ((x + 1 / 2) / 2 - x) * (1 - clamp01 (x + 1 / 2)) := by
      rcases le_or_gt x (1 / 2) with h | h
      · rw [MWG.MechanismDesign.clamp01_of_mem (τ := x + 1 / 2) ⟨by linarith [hx.1], by linarith⟩]
        rcases le_or_gt P 0 with h1 | h1
        · rw [MWG.MechanismDesign.clamp01_of_nonpos h1]
          nlinarith [hx.1, sq_nonneg (1 / 2 - x)]
        rcases le_or_gt P 1 with h2 | h2
        · rw [MWG.MechanismDesign.clamp01_of_mem ⟨h1.le, h2⟩]
          nlinarith [sq_nonneg (P - (x + 1 / 2))]
        · rw [MWG.MechanismDesign.clamp01_of_one_le h2.le]
          nlinarith [sq_nonneg (1 / 2 - x)]
      · rw [MWG.MechanismDesign.clamp01_of_one_le (τ := x + 1 / 2) (by linarith)]
        rcases le_or_gt P 1 with h2 | h2
        · have := mul_nonpos_of_nonpos_of_nonneg (by linarith : P / 2 - x ≤ 0)
            (sub_nonneg.2 hc.2)
          linarith
        · rw [MWG.MechanismDesign.clamp01_of_one_le h2.le]
          linarith
    linarith
  · split_ifs with h
    · exact mul_le_mul_of_nonneg_right ha.2 (by linarith)
    · rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ha.1 (by linarith)
  · simp only [commissionTrade, thresholdTrade_apply]
    by_cases h : θ 0 + 1 / 2 < θ 1
    · have h1 : 1 / 2 < θ 1 - θ 0 := by linarith
      simp only [h, h1, ↓reduceIte]
      exact ⟨trivial, by ring, by ring⟩
    · have h1 : ¬1 / 2 < θ 1 - θ 0 := fun h1 => h (by linarith)
      simp only [h, h1, ↓reduceIte]
      exact ⟨trivial, by ring, by ring⟩
  · have hs : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hA : commissionTrade.IsAdmissible uniformTrade := affine_isAdmissible _ _ _ _ _ _ _
    have hT : commissionTrade.HasTightPayments uniformTrade := by
      refine threshold_tight hs rfl (fun z hz => ?_) fun z hz => ?_
      · refine (interim_affine_buyer hs hz (1 / 2) 1 0).trans ?_
        split_ifs <;> ring
      · refine (interim_affine_seller hs hz (1 / 4) (1 / 2) 0).trans ?_
        split_ifs <;> ring
    exact (TradeMechanism.proposition_3_16 hA (threshold_isIC (s := 1 / 2) rfl hT)).2
      ⟨EventuallyEq.rfl, hT⟩

end Borgers.BayesianExamples

set_option linter.style.longLine false
#print axioms Borgers.BayesianExamples.IsProfile
#print axioms Borgers.BayesianExamples.env
#print axioms Borgers.BayesianExamples.ae_type_mem
#print axioms Borgers.BayesianExamples.lo_mem
#print axioms Borgers.BayesianExamples.hi_mem
#print axioms Borgers.BayesianExamples.isProfile_update
#print axioms Borgers.BayesianExamples.prior
#print axioms Borgers.BayesianExamples.isProbabilityMeasure_prior
#print axioms Borgers.BayesianExamples.ae_isProfile
#print axioms Borgers.BayesianExamples.measurePreserving_type
#print axioms Borgers.BayesianExamples.ae_prior_of_ae
#print axioms Borgers.BayesianExamples.measurable_replace
#print axioms Borgers.BayesianExamples.ae_isProfile_update
#print axioms Borgers.BayesianExamples.measurePreserving_replace
#print axioms Borgers.BayesianExamples.integral_prior_eq_interim
#print axioms Borgers.BayesianExamples.ae_prior_iff_interim
#print axioms Borgers.BayesianExamples.ae_notMem_of_sections
#print axioms Borgers.BayesianExamples.ae_type_ne
#print axioms Borgers.BayesianExamples.IsAdmissibleRule
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.mk
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.measurable
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.bounded
#print axioms Borgers.BayesianExamples.interimAlloc
#print axioms Borgers.BayesianExamples.interimAlloc_eq_others
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.measurable_replace
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.integrable_interim
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.measurable_interimAlloc
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.interimAlloc_mem
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.interimAlloc_bounded
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.integral_mul_eq_interim
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.monotoneOn_interimAlloc
#print axioms Borgers.BayesianExamples.interimAlloc_ae_eq
#print axioms Borgers.BayesianExamples.DirectMechanism
#print axioms Borgers.BayesianExamples.DirectMechanism.mk
#print axioms Borgers.BayesianExamples.DirectMechanism.q
#print axioms Borgers.BayesianExamples.DirectMechanism.t
#print axioms Borgers.BayesianExamples.DirectMechanism.Q
#print axioms Borgers.BayesianExamples.DirectMechanism.T
#print axioms Borgers.BayesianExamples.DirectMechanism.interim
#print axioms Borgers.BayesianExamples.DirectMechanism.U
#print axioms Borgers.BayesianExamples.DirectMechanism.expectedUtility
#print axioms Borgers.BayesianExamples.DirectMechanism.IsIC
#print axioms Borgers.BayesianExamples.DirectMechanism.IsIR
#print axioms Borgers.BayesianExamples.DirectMechanism.revenue
#print axioms Borgers.BayesianExamples.DirectMechanism.IsAdmissible
#print axioms Borgers.BayesianExamples.DirectMechanism.IsAdmissible.mk
#print axioms Borgers.BayesianExamples.DirectMechanism.IsAdmissible.rule
#print axioms Borgers.BayesianExamples.DirectMechanism.IsAdmissible.measurable_t
#print axioms Borgers.BayesianExamples.DirectMechanism.IsAdmissible.integrable_t
#print axioms Borgers.BayesianExamples.DirectMechanism.IsAdmissible.interim_t
#print axioms Borgers.BayesianExamples.DirectMechanism.interim_payoff
#print axioms Borgers.BayesianExamples.DirectMechanism.isIC_iff_forall
#print axioms Borgers.BayesianExamples.DirectMechanism.isIR_iff_forall
#print axioms Borgers.BayesianExamples.DirectMechanism.expectedUtility_eq
#print axioms Borgers.BayesianExamples.DirectMechanism.isIC_iff_equilibrium
#print axioms Borgers.BayesianExamples.DirectMechanism.integral_t_eq_interim
#print axioms Borgers.BayesianExamples.DirectMechanism.revenue_eq_interim
#print axioms Borgers.BayesianExamples.DirectMechanism.lemma_3_1
#print axioms Borgers.BayesianExamples.DirectMechanism.lemma_3_2
#print axioms Borgers.BayesianExamples.DirectMechanism.lemma_3_3
#print axioms Borgers.BayesianExamples.DirectMechanism.lemma_3_4
#print axioms Borgers.BayesianExamples.DirectMechanism.proposition_3_2
#print axioms Borgers.BayesianExamples.DirectMechanism.isIC_iff_utility
#print axioms Borgers.BayesianExamples.DirectMechanism.proposition_3_3
#print axioms Borgers.BayesianExamples.DirectMechanism.U_lowest_le
#print axioms Borgers.BayesianExamples.DirectMechanism.U_highest_le
#print axioms Borgers.BayesianExamples.DirectMechanism.isIR_iff_highest
#print axioms Borgers.BayesianExamples.single_expected_payment
#print axioms Borgers.BayesianExamples.single_expected_payment_high
#print axioms Borgers.BayesianExamples.DirectMechanism.expected_payment_virtualValue
#print axioms Borgers.BayesianExamples.DirectMechanism.expected_payment_virtualCost
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.integrable_virtualValue_mul
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.integrable_type_mul
#print axioms Borgers.BayesianExamples.DirectMechanism.revenue_eq
#print axioms Borgers.BayesianExamples.interimPayment
#print axioms Borgers.BayesianExamples.canonical
#print axioms Borgers.BayesianExamples.interimPayment_of_mem
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.integrableOn_interimAlloc
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.interimPayment_regular
#print axioms Borgers.BayesianExamples.IsAdmissibleRule.canonical_isAdmissible
#print axioms Borgers.BayesianExamples.canonical_interim
#print axioms Borgers.BayesianExamples.canonical_U_lowest
#print axioms Borgers.BayesianExamples.canonical_isIC
#print axioms Borgers.BayesianExamples.canonical_isIR
#print axioms Borgers.BayesianExamples.DirectMechanism.interim_eq_canonical
#print axioms Borgers.BayesianExamples.DirectMechanism.revenue_equivalence
#print axioms Borgers.BayesianExamples.DirectMechanism.worst_type_binds
#print axioms Borgers.BayesianExamples.DirectMechanism.lemma_3_5
#print axioms Borgers.BayesianExamples.NoTie
#print axioms Borgers.BayesianExamples.winnerRule
#print axioms Borgers.BayesianExamples.winnerRule_eq_one
#print axioms Borgers.BayesianExamples.winnerRule_eq_zero
#print axioms Borgers.BayesianExamples.winnerRule_congr
#print axioms Borgers.BayesianExamples.IsSaleRule
#print axioms Borgers.BayesianExamples.IsSaleRule.mk
#print axioms Borgers.BayesianExamples.IsSaleRule.measurable
#print axioms Borgers.BayesianExamples.IsSaleRule.alloc
#print axioms Borgers.BayesianExamples.saleAlloc_mem
#print axioms Borgers.BayesianExamples.IsSaleRule.admissible
#print axioms Borgers.BayesianExamples.IsSaleRule.integrable_sum
#print axioms Borgers.BayesianExamples.IsSaleRule.interim_mem
#print axioms Borgers.BayesianExamples.IsFeasibleAuction
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.mk
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.admissible
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.alloc
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.ic
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.ir
#print axioms Borgers.BayesianExamples.IsRevenueOptimal
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.saleRule
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.Q_mem
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.U_lowest_nonneg
#print axioms Borgers.BayesianExamples.IsFeasibleAuction.payment_le
#print axioms Borgers.BayesianExamples.canonical_isFeasibleAuction
#print axioms Borgers.BayesianExamples.winnerRule_mem
#print axioms Borgers.BayesianExamples.winnerRule_measurable
#print axioms Borgers.BayesianExamples.winnerRule_isSaleRule
#print axioms Borgers.BayesianExamples.winnerRule_pointwise
#print axioms Borgers.BayesianExamples.noTie_ae
#print axioms Borgers.BayesianExamples.level_null_of_strictMonoOn
#print axioms Borgers.BayesianExamples.winnerRule_optimal
#print axioms Borgers.BayesianExamples.winnerRule_monotoneOn
#print axioms Borgers.BayesianExamples.lemma_3_5_auction
#print axioms Borgers.BayesianExamples.equation_3_3
#print axioms Borgers.BayesianExamples.equation_3_6
#print axioms Borgers.BayesianExamples.equation_3_4
#print axioms Borgers.BayesianExamples.equation_3_5
#print axioms Borgers.BayesianExamples.Assumption31
#print axioms Borgers.BayesianExamples.IsRegular
#print axioms Borgers.BayesianExamples.Assumption31.isRegular
#print axioms Borgers.BayesianExamples.revenueRule
#print axioms Borgers.BayesianExamples.revenueRule_isSaleRule
#print axioms Borgers.BayesianExamples.claim_3_2_ties_null
#print axioms Borgers.BayesianExamples.claim_3_2_monotone
#print axioms Borgers.BayesianExamples.revenue_bound
#print axioms Borgers.BayesianExamples.trimmedVirtual
#print axioms Borgers.BayesianExamples.proposition_3_4_exists
#print axioms Borgers.BayesianExamples.proposition_3_4_iff
#print axioms Borgers.BayesianExamples.isFeasibleAuction_of_payments
#print axioms Borgers.BayesianExamples.proposition_3_4
#print axioms Borgers.BayesianExamples.claim_3_2_transfers
#print axioms Borgers.BayesianExamples.claim_3_2_symmetric
#print axioms Borgers.BayesianExamples.welfareRule
#print axioms Borgers.BayesianExamples.welfareRule_eq_one
#print axioms Borgers.BayesianExamples.welfareRule_eq_zero
#print axioms Borgers.BayesianExamples.welfareRule_nonneg
#print axioms Borgers.BayesianExamples.welfareRule_eq_winnerRule
#print axioms Borgers.BayesianExamples.DirectMechanism.welfare
#print axioms Borgers.BayesianExamples.IsWelfareOptimal
#print axioms Borgers.BayesianExamples.ae_pos_noTie
#print axioms Borgers.BayesianExamples.integrable_id_type
#print axioms Borgers.BayesianExamples.welfare_bound
#print axioms Borgers.BayesianExamples.welfareRule_isSaleRule
#print axioms Borgers.BayesianExamples.claim_3_2_welfare_monotone
#print axioms Borgers.BayesianExamples.proposition_3_5_exists
#print axioms Borgers.BayesianExamples.claim_3_2_welfare_sells
#print axioms Borgers.BayesianExamples.proposition_3_5
#print axioms Borgers.BayesianExamples.proposition_3_5_sufficient
#print axioms Borgers.BayesianExamples.twoUniform
#print axioms Borgers.BayesianExamples.twoUniform_profile
#print axioms Borgers.BayesianExamples.tieToFirst
#print axioms Borgers.BayesianExamples.proposition_3_5_printed_false
#print axioms Borgers.BayesianExamples.auctionMechanism
#print axioms Borgers.BayesianExamples.winProb_mem_saleAlloc
#print axioms Borgers.BayesianExamples.auctionMechanism_isSaleRule
#print axioms Borgers.BayesianExamples.auctionMechanism_isAdmissible
#print axioms Borgers.BayesianExamples.auctionMechanism_expectedUtility
#print axioms Borgers.BayesianExamples.isIC_of_isEquilibrium
#print axioms Borgers.BayesianExamples.auctionMechanism_U
#print axioms Borgers.BayesianExamples.measureReal_Iio
#print axioms Borgers.BayesianExamples.rivalsCdf
#print axioms Borgers.BayesianExamples.rivalsCdf_symmetric
#print axioms Borgers.BayesianExamples.measurableSet_rivals
#print axioms Borgers.BayesianExamples.prior_rivals
#print axioms Borgers.BayesianExamples.welfareRule_update
#print axioms Borgers.BayesianExamples.interimAlloc_welfareRule
#print axioms Borgers.BayesianExamples.rivalsCdf_mem
#print axioms Borgers.BayesianExamples.rivalsCdf_mono
#print axioms Borgers.BayesianExamples.rivalsCdf_continuous
#print axioms Borgers.BayesianExamples.rivalsCdf_lowest
#print axioms Borgers.BayesianExamples.reserveRule
#print axioms Borgers.BayesianExamples.Separates
#print axioms Borgers.BayesianExamples.Separates.mk
#print axioms Borgers.BayesianExamples.Separates.enter
#print axioms Borgers.BayesianExamples.Separates.mono
#print axioms Borgers.BayesianExamples.winProb_eq_reserveRule
#print axioms Borgers.BayesianExamples.ae_types_ne
#print axioms Borgers.BayesianExamples.ae_update_ne
#print axioms Borgers.BayesianExamples.interim_winProb
#print axioms Borgers.BayesianExamples.auctionMechanism_Q
#print axioms Borgers.BayesianExamples.Q_eq_rivalsCdf
#print axioms Borgers.BayesianExamples.Q_eq_rivalsCdf_all
#print axioms Borgers.BayesianExamples.auctionMechanism_ae_eq
#print axioms Borgers.BayesianExamples.IsReserveType
#print axioms Borgers.BayesianExamples.IsReserveType.mk
#print axioms Borgers.BayesianExamples.IsReserveType.mem
#print axioms Borgers.BayesianExamples.IsReserveType.below
#print axioms Borgers.BayesianExamples.IsReserveType.above
#print axioms Borgers.BayesianExamples.isReserveType_of_zero
#print axioms Borgers.BayesianExamples.exists_isReserveType
#print axioms Borgers.BayesianExamples.reserveRule_ae_eq
#print axioms Borgers.BayesianExamples.isRevenueOptimal_of_reserveRule
#print axioms Borgers.BayesianExamples.separates_id
#print axioms Borgers.BayesianExamples.secondPrice_payment_bound
#print axioms Borgers.BayesianExamples.secondPrice_isAdmissible
#print axioms Borgers.BayesianExamples.claim_3_2_second_price_dominant
#print axioms Borgers.BayesianExamples.secondPrice_isEquilibrium
#print axioms Borgers.BayesianExamples.secondPrice_isFeasible
#print axioms Borgers.BayesianExamples.Q_lowest_eq_zero
#print axioms Borgers.BayesianExamples.claim_3_2_second_price_revenue
#print axioms Borgers.BayesianExamples.claim_3_2_second_price_welfare
#print axioms Borgers.BayesianExamples.Outcome
#print axioms Borgers.BayesianExamples.Outcome.mk
#print axioms Borgers.BayesianExamples.Outcome.law
#print axioms Borgers.BayesianExamples.Outcome.total
#print axioms Borgers.BayesianExamples.Outcome.integrable_pay
#print axioms Borgers.BayesianExamples.Outcome.win
#print axioms Borgers.BayesianExamples.Outcome.pay
#print axioms Borgers.BayesianExamples.Outcome.law_ne_top
#print axioms Borgers.BayesianExamples.Outcome.sum_win
#print axioms Borgers.BayesianExamples.Outcome.win_mem
#print axioms Borgers.BayesianExamples.Outcome.ofWinner
#print axioms Borgers.BayesianExamples.Outcome.ofWinner_win
#print axioms Borgers.BayesianExamples.Outcome.ofWinner_pay
#print axioms Borgers.BayesianExamples.IndirectMechanism
#print axioms Borgers.BayesianExamples.IndirectMechanism.mk
#print axioms Borgers.BayesianExamples.IndirectMechanism.outcome
#print axioms Borgers.BayesianExamples.MixedStrategies
#print axioms Borgers.BayesianExamples.MixedStrategies.mk
#print axioms Borgers.BayesianExamples.MixedStrategies.P
#print axioms Borgers.BayesianExamples.MixedStrategies.prob
#print axioms Borgers.BayesianExamples.MixedStrategies.play
#print axioms Borgers.BayesianExamples.MixedStrategies.profile
#print axioms Borgers.BayesianExamples.MixedStrategies.devices
#print axioms Borgers.BayesianExamples.MixedStrategies.isProbabilityMeasure_devices
#print axioms Borgers.BayesianExamples.IndirectMechanism.direct
#print axioms Borgers.BayesianExamples.IndirectMechanism.realisedPayoff
#print axioms Borgers.BayesianExamples.IndirectMechanism.payoff
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsBayesianEquilibrium
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsRegularPlay
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsRegularPlay.mk
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsRegularPlay.measurable_win
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsRegularPlay.measurable_pay
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsRegularPlay.integrable_pay
#print axioms Borgers.BayesianExamples.IndirectMechanism.IsRegularPlay.interim_pay
#print axioms Borgers.BayesianExamples.IndirectMechanism.profile_update
#print axioms Borgers.BayesianExamples.IndirectMechanism.win_abs_le
#print axioms Borgers.BayesianExamples.IndirectMechanism.direct_isAdmissible
#print axioms Borgers.BayesianExamples.IndirectMechanism.direct_expectedUtility
#print axioms Borgers.BayesianExamples.proposition_3_1
#print axioms Borgers.BayesianExamples.proposition_3_1_pure
#print axioms Borgers.BayesianExamples.acceptors
#print axioms Borgers.BayesianExamples.postedPrice
#print axioms Borgers.BayesianExamples.postedPrice_win
#print axioms Borgers.BayesianExamples.postedPrice_pay
#print axioms Borgers.BayesianExamples.acceptors_eq_zero
#print axioms Borgers.BayesianExamples.acceptors_nonneg
#print axioms Borgers.BayesianExamples.coinStrategies
#print axioms Borgers.BayesianExamples.postedPrice_equilibrium
#print axioms Borgers.BayesianExamples.postedPrice_direct
#print axioms Borgers.BayesianExamples.betMechanism
#print axioms Borgers.BayesianExamples.betStrategies
#print axioms Borgers.BayesianExamples.claim_3_2_other_equilibria
#print axioms Borgers.BayesianExamples.claim_3_2_payments_not_unique
#print axioms Borgers.BayesianExamples.claim_3_2_revenue_equivalence_indirect
#print axioms Borgers.BayesianExamples.claim_3_2_choice_of_payments
#print axioms Borgers.BayesianExamples.cdf_strictMonoOn
#print axioms Borgers.BayesianExamples.rivalPower
#print axioms Borgers.BayesianExamples.rivalPower_continuous
#print axioms Borgers.BayesianExamples.rivalPower_nonneg
#print axioms Borgers.BayesianExamples.rivalPower_pos
#print axioms Borgers.BayesianExamples.rivalPower_hi
#print axioms Borgers.BayesianExamples.rivalPower_lo
#print axioms Borgers.BayesianExamples.rivalPower_strictMonoOn
#print axioms Borgers.BayesianExamples.rivalPower_intervalIntegrable
#print axioms Borgers.BayesianExamples.rivalPower_integral_bounds
#print axioms Borgers.BayesianExamples.rivalPower_integral_sub
#print axioms Borgers.BayesianExamples.rivalPower_ic
#print axioms Borgers.BayesianExamples.firstPriceBid
#print axioms Borgers.BayesianExamples.firstPriceBid_of_le
#print axioms Borgers.BayesianExamples.firstPriceBid_measurable
#print axioms Borgers.BayesianExamples.firstPriceBid_mul
#print axioms Borgers.BayesianExamples.firstPriceBid_mem
#print axioms Borgers.BayesianExamples.firstPriceBid_strictMono
#print axioms Borgers.BayesianExamples.firstPriceBid_surj
#print axioms Borgers.BayesianExamples.firstPriceBid_separates
#print axioms Borgers.BayesianExamples.rivalsCdf_eq_rivalPower
#print axioms Borgers.BayesianExamples.firstPrice_interimPayoff
#print axioms Borgers.BayesianExamples.winChance_mem
#print axioms Borgers.BayesianExamples.firstPrice_equilibrium_payoff
#print axioms Borgers.BayesianExamples.firstPrice_isEquilibrium
#print axioms Borgers.BayesianExamples.firstPrice_isFeasible
#print axioms Borgers.BayesianExamples.firstPrice_equilibrium_isFeasible
#print axioms Borgers.BayesianExamples.claim_3_2_first_price_revenue
#print axioms Borgers.BayesianExamples.claim_3_2_first_price_welfare
#print axioms Borgers.BayesianExamples.claim_3_2_revenue_equivalence
#print axioms Borgers.BayesianExamples.allPayAuction
#print axioms Borgers.BayesianExamples.allPayBid
#print axioms Borgers.BayesianExamples.allPayBid_continuous
#print axioms Borgers.BayesianExamples.allPayBid_lo
#print axioms Borgers.BayesianExamples.allPayBid_strictMonoOn
#print axioms Borgers.BayesianExamples.allPayBid_nonneg
#print axioms Borgers.BayesianExamples.allPayBid_separates
#print axioms Borgers.BayesianExamples.allPayAuction_payment
#print axioms Borgers.BayesianExamples.allPayAuction_isMeasurable
#print axioms Borgers.BayesianExamples.allPay_interimPayoff
#print axioms Borgers.BayesianExamples.allPay_payoff_zero_nonneg
#print axioms Borgers.BayesianExamples.allPay_isFeasible
#print axioms Borgers.BayesianExamples.problem_3_a_necessary
#print axioms Borgers.BayesianExamples.problem_3_a_equilibrium
#print axioms Borgers.BayesianExamples.problem_3_a_revenue
#print axioms Borgers.BayesianExamples.problem_3_a_uniform
#print axioms Borgers.BayesianExamples.thresholdMechanism
#print axioms Borgers.BayesianExamples.IsThreshold
#print axioms Borgers.BayesianExamples.IsThreshold.mk
#print axioms Borgers.BayesianExamples.IsThreshold.measurable
#print axioms Borgers.BayesianExamples.IsThreshold.own
#print axioms Borgers.BayesianExamples.IsThreshold.lowest_le
#print axioms Borgers.BayesianExamples.IsThreshold.bounded
#print axioms Borgers.BayesianExamples.IsThreshold.single
#print axioms Borgers.BayesianExamples.thresholdMechanism_utility
#print axioms Borgers.BayesianExamples.thresholdMechanism_dominant
#print axioms Borgers.BayesianExamples.thresholdMechanism_isAdmissible
#print axioms Borgers.BayesianExamples.thresholdMechanism_isFeasible
#print axioms Borgers.BayesianExamples.thresholdMechanism_isRevenueOptimal
#print axioms Borgers.BayesianExamples.exists_mem_rectangle
#print axioms Borgers.BayesianExamples.equation_3_9
#print axioms Borgers.BayesianExamples.equation_3_10
#print axioms Borgers.BayesianExamples.equation_3_11
#print axioms Borgers.BayesianExamples.uniform01_virtual_strictMonoOn
#print axioms Borgers.BayesianExamples.example_3_1_assumption
#print axioms Borgers.BayesianExamples.example_3_1_reserve
#print axioms Borgers.BayesianExamples.example_3_1
#print axioms Borgers.BayesianExamples.example_3_1_not_sold
#print axioms Borgers.BayesianExamples.example_3_1_auctions
#print axioms Borgers.BayesianExamples.example_3_1_bids
#print axioms Borgers.BayesianExamples.highDens
#print axioms Borgers.BayesianExamples.lowDens
#print axioms Borgers.BayesianExamples.highDens_integral
#print axioms Borgers.BayesianExamples.lowDens_integral
#print axioms Borgers.BayesianExamples.highDist
#print axioms Borgers.BayesianExamples.lowDist
#print axioms Borgers.BayesianExamples.asymmetric
#print axioms Borgers.BayesianExamples.asymmetric_zero
#print axioms Borgers.BayesianExamples.asymmetric_one
#print axioms Borgers.BayesianExamples.asymmetric_lo
#print axioms Borgers.BayesianExamples.asymmetric_hi
#print axioms Borgers.BayesianExamples.example_3_2_cdf
#print axioms Borgers.BayesianExamples.example_3_2_dominance
#print axioms Borgers.BayesianExamples.example_3_2_density_printed_false
#print axioms Borgers.BayesianExamples.equation_3_12
#print axioms Borgers.BayesianExamples.equation_3_13
#print axioms Borgers.BayesianExamples.rivalValue
#print axioms Borgers.BayesianExamples.highVirtual_eq
#print axioms Borgers.BayesianExamples.equation_3_14
#print axioms Borgers.BayesianExamples.equation_3_15
#print axioms Borgers.BayesianExamples.equation_3_16
#print axioms Borgers.BayesianExamples.example_3_2_regular
#print axioms Borgers.BayesianExamples.example_3_2_regular_printed_false
#print axioms Borgers.BayesianExamples.asymmetricRule
#print axioms Borgers.BayesianExamples.asymmetric_ae_mem
#print axioms Borgers.BayesianExamples.asymmetricRule_eq
#print axioms Borgers.BayesianExamples.example_3_2
#print axioms Borgers.BayesianExamples.rivalValue_le
#print axioms Borgers.BayesianExamples.example_3_2_bias
#print axioms Borgers.BayesianExamples.example_3_2_inefficient
#print axioms Borgers.BayesianExamples.example_3_2_welfare_second_price
#print axioms Borgers.BayesianExamples.example_3_2_welfare_first_price
#print axioms Borgers.BayesianExamples.handicapPrice
#print axioms Borgers.BayesianExamples.handicapPrice_spec
#print axioms Borgers.BayesianExamples.handicapPrice_lt_iff
#print axioms Borgers.BayesianExamples.handicapPrices
#print axioms Borgers.BayesianExamples.handicapPrices_isThreshold
#print axioms Borgers.BayesianExamples.example_3_2_handicap
#print axioms Borgers.BayesianExamples.IsExPostBalanced
#print axioms Borgers.BayesianExamples.IsExAnteBalanced
#print axioms Borgers.BayesianExamples.IsEquivalent
#print axioms Borgers.BayesianExamples.integral_sum_payments
#print axioms Borgers.BayesianExamples.isExAnteBalanced_iff
#print axioms Borgers.BayesianExamples.claim_3_3_expost_imp_exante
#print axioms Borgers.BayesianExamples.IsEquivalent.symm
#print axioms Borgers.BayesianExamples.IsEquivalent.Q_eq
#print axioms Borgers.BayesianExamples.IsEquivalent.U_eq
#print axioms Borgers.BayesianExamples.claim_3_3_equivalent_isIC
#print axioms Borgers.BayesianExamples.claim_3_3_equivalent_isIR
#print axioms Borgers.BayesianExamples.IsEquivalent.integral_t_eq
#print axioms Borgers.BayesianExamples.IsEquivalent.revenue_eq
#print axioms Borgers.BayesianExamples.deficit
#print axioms Borgers.BayesianExamples.deficitNews
#print axioms Borgers.BayesianExamples.balancedMechanism
#print axioms Borgers.BayesianExamples.measurable_deficit
#print axioms Borgers.BayesianExamples.measurable_deficitNews
#print axioms Borgers.BayesianExamples.deficitNews_interim
#print axioms Borgers.BayesianExamples.deficit_sub_news
#print axioms Borgers.BayesianExamples.deficit_sub_news_interim
#print axioms Borgers.BayesianExamples.proposition_3_6_exact
#print axioms Borgers.BayesianExamples.proposition_3_6
#print axioms Borgers.BayesianExamples.proposition_3_6_equality
#print axioms Borgers.BayesianExamples.proposition_3_6_one_agent_false
#print axioms Borgers.BayesianExamples.IsUnitRule
#print axioms Borgers.BayesianExamples.IsUnitRule.mk
#print axioms Borgers.BayesianExamples.IsUnitRule.measurable
#print axioms Borgers.BayesianExamples.IsUnitRule.mem_Icc
#print axioms Borgers.BayesianExamples.lagrangeRule
#print axioms Borgers.BayesianExamples.IsUnitRule.integrable_mul
#print axioms Borgers.BayesianExamples.IsUnitRule.indicator
#print axioms Borgers.BayesianExamples.IsUnitRule.mix
#print axioms Borgers.BayesianExamples.isUnitRule_lagrangeRule
#print axioms Borgers.BayesianExamples.lagrangeRule_of_pos
#print axioms Borgers.BayesianExamples.lagrangeRule_of_nonpos
#print axioms Borgers.BayesianExamples.lagrangeRule_pointwise
#print axioms Borgers.BayesianExamples.lagrange_integral
#print axioms Borgers.BayesianExamples.lagrangeRule_max
#print axioms Borgers.BayesianExamples.IsConstrainedMax
#print axioms Borgers.BayesianExamples.kkt_sufficient
#print axioms Borgers.BayesianExamples.kkt_necessary
#print axioms Borgers.BayesianExamples.kkt_iff
#print axioms Borgers.BayesianExamples.exists_multiplier
#print axioms Borgers.BayesianExamples.lagrangeRule_optimal
#print axioms Borgers.BayesianExamples.second_best
#print axioms Borgers.BayesianExamples.PublicMechanism
#print axioms Borgers.BayesianExamples.PublicMechanism.mk
#print axioms Borgers.BayesianExamples.PublicMechanism.q
#print axioms Borgers.BayesianExamples.PublicMechanism.t
#print axioms Borgers.BayesianExamples.PublicMechanism.toDirect
#print axioms Borgers.BayesianExamples.IsDecisionRule
#print axioms Borgers.BayesianExamples.IsDecisionRule.mk
#print axioms Borgers.BayesianExamples.IsDecisionRule.measurable
#print axioms Borgers.BayesianExamples.IsDecisionRule.mem_Icc
#print axioms Borgers.BayesianExamples.IsDeterministic
#print axioms Borgers.BayesianExamples.socialSurplus
#print axioms Borgers.BayesianExamples.virtualSurplus
#print axioms Borgers.BayesianExamples.measurable_socialSurplus
#print axioms Borgers.BayesianExamples.measurable_virtualSurplus
#print axioms Borgers.BayesianExamples.integrable_socialSurplus
#print axioms Borgers.BayesianExamples.integrable_virtualSurplus
#print axioms Borgers.BayesianExamples.IsDecisionRule.isAdmissibleRule
#print axioms Borgers.BayesianExamples.IsDecisionRule.integrable_mul
#print axioms Borgers.BayesianExamples.IsDecisionRule.integrable
#print axioms Borgers.BayesianExamples.IsDecisionRule.indicator
#print axioms Borgers.BayesianExamples.PublicMechanism.welfareAt
#print axioms Borgers.BayesianExamples.PublicMechanism.welfare
#print axioms Borgers.BayesianExamples.PublicMechanism.profit
#print axioms Borgers.BayesianExamples.PublicMechanism.IsImplementable
#print axioms Borgers.BayesianExamples.PublicMechanism.IsImplementable.mk
#print axioms Borgers.BayesianExamples.PublicMechanism.IsImplementable.rule
#print axioms Borgers.BayesianExamples.PublicMechanism.IsImplementable.admissible
#print axioms Borgers.BayesianExamples.PublicMechanism.IsImplementable.isIC
#print axioms Borgers.BayesianExamples.PublicMechanism.IsImplementable.isIR
#print axioms Borgers.BayesianExamples.PublicMechanism.IsFeasible
#print axioms Borgers.BayesianExamples.PublicMechanism.IsFeasible.mk
#print axioms Borgers.BayesianExamples.PublicMechanism.IsFeasible.implementable
#print axioms Borgers.BayesianExamples.PublicMechanism.IsFeasible.balanced
#print axioms Borgers.BayesianExamples.PublicMechanism.integral_mul_virtualSurplus
#print axioms Borgers.BayesianExamples.PublicMechanism.equation_3_20
#print axioms Borgers.BayesianExamples.PublicMechanism.isExAnteBalanced_iff_profit
#print axioms Borgers.BayesianExamples.PublicMechanism.welfare_eq
#print axioms Borgers.BayesianExamples.PublicMechanism.welfare_le
#print axioms Borgers.BayesianExamples.PublicMechanism.profit_le
#print axioms Borgers.BayesianExamples.admissible_of_bounded
#print axioms Borgers.BayesianExamples.isIC_of_expost
#print axioms Borgers.BayesianExamples.isIR_of_expost
#print axioms Borgers.BayesianExamples.firstBestRule
#print axioms Borgers.BayesianExamples.firstBestRule_of_le
#print axioms Borgers.BayesianExamples.firstBestRule_of_lt
#print axioms Borgers.BayesianExamples.firstBestRule_isDecisionRule
#print axioms Borgers.BayesianExamples.IsFirstBest
#print axioms Borgers.BayesianExamples.claim_3_3_first_best
#print axioms Borgers.BayesianExamples.claim_3_3_first_best_optimal
#print axioms Borgers.BayesianExamples.monotoneOn_interimAlloc_public
#print axioms Borgers.BayesianExamples.interimAlloc_public_nonneg
#print axioms Borgers.BayesianExamples.exists_balanced_mechanism
#print axioms Borgers.BayesianExamples.claim_3_3_exact_balance
#print axioms Borgers.BayesianExamples.othersSum
#print axioms Borgers.BayesianExamples.add_othersSum
#print axioms Borgers.BayesianExamples.othersSum_update
#print axioms Borgers.BayesianExamples.sum_update_eq
#print axioms Borgers.BayesianExamples.measurable_othersSum
#print axioms Borgers.BayesianExamples.othersSum_bounded
#print axioms Borgers.BayesianExamples.firstBestRule_update
#print axioms Borgers.BayesianExamples.measurable_firstBestRule_update
#print axioms Borgers.BayesianExamples.firstBestRule_update_mul
#print axioms Borgers.BayesianExamples.pivotMechanism
#print axioms Borgers.BayesianExamples.groves_expost
#print axioms Borgers.BayesianExamples.pivot_payoff
#print axioms Borgers.BayesianExamples.pivot_dominant
#print axioms Borgers.BayesianExamples.pivot_admissible
#print axioms Borgers.BayesianExamples.lemma_3_6
#print axioms Borgers.BayesianExamples.lemma_3_7
#print axioms Borgers.BayesianExamples.pivot_payment_of_le
#print axioms Borgers.BayesianExamples.pivot_payment_of_lt
#print axioms Borgers.BayesianExamples.equation_3_24
#print axioms Borgers.BayesianExamples.pivot_deficit
#print axioms Borgers.BayesianExamples.lemma_3_8_all_pivotal
#print axioms Borgers.BayesianExamples.exists_types_with_sum
#print axioms Borgers.BayesianExamples.prior_above_pos
#print axioms Borgers.BayesianExamples.lemma_3_8
#print axioms Borgers.BayesianExamples.firstBest_virtual_neg
#print axioms Borgers.BayesianExamples.proposition_3_7_ae
#print axioms Borgers.BayesianExamples.proposition_3_7_always
#print axioms Borgers.BayesianExamples.proposition_3_7_never
#print axioms Borgers.BayesianExamples.proposition_3_7
#print axioms Borgers.BayesianExamples.proposition_3_7_common
#print axioms Borgers.BayesianExamples.problem_3_b_public_IC_IR
#print axioms Borgers.BayesianExamples.problem_3_b_public_IC_BB
#print axioms Borgers.BayesianExamples.problem_3_b_public_IR_BB
#print axioms Borgers.BayesianExamples.secondBestRule
#print axioms Borgers.BayesianExamples.profitRule
#print axioms Borgers.BayesianExamples.virtualSurplus_eq
#print axioms Borgers.BayesianExamples.equation_3_33
#print axioms Borgers.BayesianExamples.secondBestRule_eq
#print axioms Borgers.BayesianExamples.profitRule_eq
#print axioms Borgers.BayesianExamples.inverseHazard_nonneg
#print axioms Borgers.BayesianExamples.equation_3_35
#print axioms Borgers.BayesianExamples.sumRule_facts
#print axioms Borgers.BayesianExamples.sumRule_monotone
#print axioms Borgers.BayesianExamples.sum_strictMono_ne
#print axioms Borgers.BayesianExamples.measurable_weighted
#print axioms Borgers.BayesianExamples.secondBestRule_eq_sumRule
#print axioms Borgers.BayesianExamples.profitRule_eq_sumRule
#print axioms Borgers.BayesianExamples.secondBestRule_isDecisionRule
#print axioms Borgers.BayesianExamples.profitRule_isDecisionRule
#print axioms Borgers.BayesianExamples.secondBestRule_monotone
#print axioms Borgers.BayesianExamples.profitRule_monotone
#print axioms Borgers.BayesianExamples.IsDecisionRule.isUnitRule
#print axioms Borgers.BayesianExamples.unanimityMechanism
#print axioms Borgers.BayesianExamples.unanimity_q_apply
#print axioms Borgers.BayesianExamples.unanimity_isDecisionRule
#print axioms Borgers.BayesianExamples.unanimity_implementable
#print axioms Borgers.BayesianExamples.slater_public
#print axioms Borgers.BayesianExamples.claim_3_3_kkt
#print axioms Borgers.BayesianExamples.claim_3_3_deterministic_not_convex
#print axioms Borgers.BayesianExamples.isIC_and_lowest_zero_iff
#print axioms Borgers.BayesianExamples.isIR_of_lowest_nonneg
#print axioms Borgers.BayesianExamples.IsSecondBest
#print axioms Borgers.BayesianExamples.weighted_ne
#print axioms Borgers.BayesianExamples.lagrange_ne
#print axioms Borgers.BayesianExamples.lagrangeRule_zero_ae
#print axioms Borgers.BayesianExamples.claim_3_3_multiplier
#print axioms Borgers.BayesianExamples.implementable_of_payments
#print axioms Borgers.BayesianExamples.payments_of_profit
#print axioms Borgers.BayesianExamples.welfare_le_secondBest
#print axioms Borgers.BayesianExamples.secondBest_attained
#print axioms Borgers.BayesianExamples.isSecondBest_iff
#print axioms Borgers.BayesianExamples.proposition_3_8
#print axioms Borgers.BayesianExamples.proposition_3_8_if
#print axioms Borgers.BayesianExamples.proposition_3_8_exists
#print axioms Borgers.BayesianExamples.proposition_3_8_unique
#print axioms Borgers.BayesianExamples.interimAlloc_change_at
#print axioms Borgers.BayesianExamples.ae_ne_point
#print axioms Borgers.BayesianExamples.changeAt
#print axioms Borgers.BayesianExamples.changeAt_facts
#print axioms Borgers.BayesianExamples.proposition_3_8_printed_false
#print axioms Borgers.BayesianExamples.claim_3_3_undersupply
#print axioms Borgers.BayesianExamples.IsProfitMaximizing
#print axioms Borgers.BayesianExamples.profit_le_max
#print axioms Borgers.BayesianExamples.proposition_3_9_exists
#print axioms Borgers.BayesianExamples.proposition_3_9
#print axioms Borgers.BayesianExamples.proposition_3_9_if
#print axioms Borgers.BayesianExamples.proposition_3_9_printed_false
#print axioms Borgers.BayesianExamples.claim_3_3_profit_undersupply
#print axioms Borgers.BayesianExamples.publicUniform
#print axioms Borgers.BayesianExamples.publicUniform_profile
#print axioms Borgers.BayesianExamples.publicUniform_dens
#print axioms Borgers.BayesianExamples.publicUniform_virtual
#print axioms Borgers.BayesianExamples.publicUniform_regular
#print axioms Borgers.BayesianExamples.publicUniform_sums
#print axioms Borgers.BayesianExamples.thresholdRule
#print axioms Borgers.BayesianExamples.thresholdRule_apply
#print axioms Borgers.BayesianExamples.thresholdRule_facts
#print axioms Borgers.BayesianExamples.thresholdRule_monotone
#print axioms Borgers.BayesianExamples.equation_3_37
#print axioms Borgers.BayesianExamples.thresholdProb
#print axioms Borgers.BayesianExamples.continuous_thresholdProb
#print axioms Borgers.BayesianExamples.uniform01_exceeds
#print axioms Borgers.BayesianExamples.thresholdRule_interim
#print axioms Borgers.BayesianExamples.integral_quadratic
#print axioms Borgers.BayesianExamples.thresholdProb_integral_low
#print axioms Borgers.BayesianExamples.thresholdProb_integral_high
#print axioms Borgers.BayesianExamples.thresholdRule_expect
#print axioms Borgers.BayesianExamples.thresholdRule_prob
#print axioms Borgers.BayesianExamples.exampleCost
#print axioms Borgers.BayesianExamples.exampleRevenue
#print axioms Borgers.BayesianExamples.exampleSurplus
#print axioms Borgers.BayesianExamples.equation_3_38
#print axioms Borgers.BayesianExamples.equation_3_39
#print axioms Borgers.BayesianExamples.equation_3_40
#print axioms Borgers.BayesianExamples.equation_3_37_range
#print axioms Borgers.BayesianExamples.example_3_3_first_best
#print axioms Borgers.BayesianExamples.equation_3_44
#print axioms Borgers.BayesianExamples.equation_3_45
#print axioms Borgers.BayesianExamples.exampleSurplus_high
#print axioms Borgers.BayesianExamples.exampleSurplus_low
#print axioms Borgers.BayesianExamples.equation_3_47
#print axioms Borgers.BayesianExamples.equation_3_49
#print axioms Borgers.BayesianExamples.equation_3_50
#print axioms Borgers.BayesianExamples.equation_3_50_printed_false
#print axioms Borgers.BayesianExamples.equation_3_51
#print axioms Borgers.BayesianExamples.IsUtilitarianThreshold
#print axioms Borgers.BayesianExamples.exampleSurplus_strictMono
#print axioms Borgers.BayesianExamples.utilitarianThreshold_unique
#print axioms Borgers.BayesianExamples.utilitarianThreshold_mem
#print axioms Borgers.BayesianExamples.example_3_3_two_solutions
#print axioms Borgers.BayesianExamples.secondBestRule_threshold
#print axioms Borgers.BayesianExamples.proposition_3_10
#print axioms Borgers.BayesianExamples.proposition_3_10_exists
#print axioms Borgers.BayesianExamples.profitRule_publicUniform
#print axioms Borgers.BayesianExamples.proposition_3_11
#print axioms Borgers.BayesianExamples.proposition_3_11_exists
#print axioms Borgers.BayesianExamples.figure_3_2
#print axioms Borgers.BayesianExamples.figure_3_2_limits
#print axioms Borgers.BayesianExamples.claim_3_3_kkt_printed_false
#print axioms Borgers.BayesianExamples.publicUniform_expect
#print axioms Borgers.BayesianExamples.update_other
#print axioms Borgers.BayesianExamples.sum_eq_own_other
#print axioms Borgers.BayesianExamples.integral_cut
#print axioms Borgers.BayesianExamples.thresholdPayment
#print axioms Borgers.BayesianExamples.thresholdPayment_eq
#print axioms Borgers.BayesianExamples.measurable_thresholdPayment
#print axioms Borgers.BayesianExamples.thresholdPayment_mem
#print axioms Borgers.BayesianExamples.integral_thresholdPayment
#print axioms Borgers.BayesianExamples.threshold_payment_formula
#print axioms Borgers.BayesianExamples.paymentShift
#print axioms Borgers.BayesianExamples.secondBestPayments
#print axioms Borgers.BayesianExamples.problem_3_c_public
#print axioms Borgers.BayesianExamples.biddingPayoff
#print axioms Borgers.BayesianExamples.IsBiddingEquilibrium
#print axioms Borgers.BayesianExamples.biddingOutcome
#print axioms Borgers.BayesianExamples.targetDecision
#print axioms Borgers.BayesianExamples.subscriptionPayment
#print axioms Borgers.BayesianExamples.contributionPayment
#print axioms Borgers.BayesianExamples.subscription_equilibrium
#print axioms Borgers.BayesianExamples.contribution_equilibrium
#print axioms Borgers.BayesianExamples.problem_3_d_public_profit
#print axioms Borgers.BayesianExamples.contribution_outcome
#print axioms Borgers.BayesianExamples.problem_3_d_public_welfare
#print axioms Borgers.BayesianExamples.problem_3_c_public_high
#print axioms Borgers.BayesianExamples.TradeMechanism
#print axioms Borgers.BayesianExamples.TradeMechanism.mk
#print axioms Borgers.BayesianExamples.TradeMechanism.q
#print axioms Borgers.BayesianExamples.TradeMechanism.tS
#print axioms Borgers.BayesianExamples.TradeMechanism.tB
#print axioms Borgers.BayesianExamples.IsTradeRule
#print axioms Borgers.BayesianExamples.IsTradeRule.mk
#print axioms Borgers.BayesianExamples.IsTradeRule.measurable
#print axioms Borgers.BayesianExamples.IsTradeRule.mem_Icc
#print axioms Borgers.BayesianExamples.IsYesNo
#print axioms Borgers.BayesianExamples.tradeAlloc
#print axioms Borgers.BayesianExamples.interimMean
#print axioms Borgers.BayesianExamples.isProfile_two
#print axioms Borgers.BayesianExamples.update_zero
#print axioms Borgers.BayesianExamples.update_one
#print axioms Borgers.BayesianExamples.measurable_pair_right
#print axioms Borgers.BayesianExamples.measurable_pair_left
#print axioms Borgers.BayesianExamples.interimMean_zero
#print axioms Borgers.BayesianExamples.interimMean_one
#print axioms Borgers.BayesianExamples.integrable_id_measure
#print axioms Borgers.BayesianExamples.IsTradeRule.isAdmissibleRule
#print axioms Borgers.BayesianExamples.IsTradeRule.integrable_mul
#print axioms Borgers.BayesianExamples.IsTradeRule.integrable
#print axioms Borgers.BayesianExamples.IsTradeRule.interimMean_mem
#print axioms Borgers.BayesianExamples.IsTradeRule.integral_mul_eq
#print axioms Borgers.BayesianExamples.IsTradeRule.monotoneOn_buyer
#print axioms Borgers.BayesianExamples.IsTradeRule.antitoneOn_seller
#print axioms Borgers.BayesianExamples.isTradeRule_indicator
#print axioms Borgers.BayesianExamples.single_seller_isIC_iff
#print axioms Borgers.BayesianExamples.TradeMechanism.toDirect
#print axioms Borgers.BayesianExamples.TradeMechanism.QS
#print axioms Borgers.BayesianExamples.TradeMechanism.QB
#print axioms Borgers.BayesianExamples.TradeMechanism.TS
#print axioms Borgers.BayesianExamples.TradeMechanism.TB
#print axioms Borgers.BayesianExamples.TradeMechanism.US
#print axioms Borgers.BayesianExamples.TradeMechanism.UB
#print axioms Borgers.BayesianExamples.TradeMechanism.IsSellerIC
#print axioms Borgers.BayesianExamples.TradeMechanism.IsBuyerIC
#print axioms Borgers.BayesianExamples.TradeMechanism.IsIC
#print axioms Borgers.BayesianExamples.TradeMechanism.IsIR
#print axioms Borgers.BayesianExamples.TradeMechanism.IsBalanced
#print axioms Borgers.BayesianExamples.TradeMechanism.IsExAnteBalanced
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.mk
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.rule
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.direct
#print axioms Borgers.BayesianExamples.TradeMechanism.surplus
#print axioms Borgers.BayesianExamples.TradeMechanism.welfareAt
#print axioms Borgers.BayesianExamples.TradeMechanism.welfare
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_60
#print axioms Borgers.BayesianExamples.TradeMechanism.toDirect_zero
#print axioms Borgers.BayesianExamples.TradeMechanism.toDirect_one
#print axioms Borgers.BayesianExamples.TradeMechanism.isIC_toDirect
#print axioms Borgers.BayesianExamples.TradeMechanism.isIR_toDirect
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_seller_isIC
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_buyer_isIC
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_seller_gain_antitone
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_57
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_isIR
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.measurable_tS
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.measurable_tB
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.integrable_tS
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.integrable_tB
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.interim_tS
#print axioms Borgers.BayesianExamples.TradeMechanism.IsAdmissible.interim_tB
#print axioms Borgers.BayesianExamples.TradeMechanism.isAdmissible_mk
#print axioms Borgers.BayesianExamples.TradeMechanism.isAdmissible_of_bdd
#print axioms Borgers.BayesianExamples.TradeMechanism.surplus_eq_sub
#print axioms Borgers.BayesianExamples.TradeMechanism.isExAnteBalanced_iff
#print axioms Borgers.BayesianExamples.TradeMechanism.IsBalanced.exAnte
#print axioms Borgers.BayesianExamples.tradeGain
#print axioms Borgers.BayesianExamples.virtualGain
#print axioms Borgers.BayesianExamples.measurable_tradeGain
#print axioms Borgers.BayesianExamples.measurable_virtualGain
#print axioms Borgers.BayesianExamples.integrable_type
#print axioms Borgers.BayesianExamples.integrable_tradeGain
#print axioms Borgers.BayesianExamples.integrable_value
#print axioms Borgers.BayesianExamples.integrable_cost
#print axioms Borgers.BayesianExamples.integrable_virtualGain
#print axioms Borgers.BayesianExamples.integral_cost
#print axioms Borgers.BayesianExamples.claim_3_4_K_zero
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_58
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_59
#print axioms Borgers.BayesianExamples.TradeMechanism.surplus_eq
#print axioms Borgers.BayesianExamples.TradeMechanism.surplus_le
#print axioms Borgers.BayesianExamples.TradeMechanism.welfare_eq
#print axioms Borgers.BayesianExamples.TradeMechanism.shift
#print axioms Borgers.BayesianExamples.TradeMechanism.shift_isAdmissible
#print axioms Borgers.BayesianExamples.TradeMechanism.shift_interim
#print axioms Borgers.BayesianExamples.TradeMechanism.shift_surplus
#print axioms Borgers.BayesianExamples.TradeMechanism.shift_isIC
#print axioms Borgers.BayesianExamples.TradeMechanism.same_interim
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_exante_to_expost
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_surplus_to_expost
#print axioms Borgers.BayesianExamples.tradeCanonical
#print axioms Borgers.BayesianExamples.tradeCanonical_toDirect
#print axioms Borgers.BayesianExamples.tradeCanonical_spec
#print axioms Borgers.BayesianExamples.TradeMechanism.HasTightPayments
#print axioms Borgers.BayesianExamples.TradeMechanism.hasTightPayments_iff
#print axioms Borgers.BayesianExamples.TradeMechanism.HasTightPayments.isIC
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_implementable
#print axioms Borgers.BayesianExamples.exists_types_in_rect
#print axioms Borgers.BayesianExamples.ae_values_ne
#print axioms Borgers.BayesianExamples.efficientTrade
#print axioms Borgers.BayesianExamples.efficientTrade_of_le
#print axioms Borgers.BayesianExamples.efficientTrade_of_lt
#print axioms Borgers.BayesianExamples.IsEfficientRule
#print axioms Borgers.BayesianExamples.efficientTrade_isEfficientRule
#print axioms Borgers.BayesianExamples.efficientTrade_isTradeRule
#print axioms Borgers.BayesianExamples.IsEfficientRule.ae_eq
#print axioms Borgers.BayesianExamples.claim_3_4_first_best_pointwise
#print axioms Borgers.BayesianExamples.efficientTrade_max
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_first_best
#print axioms Borgers.BayesianExamples.TradeMechanism.IsDominant
#print axioms Borgers.BayesianExamples.TradeMechanism.IsExPostIR
#print axioms Borgers.BayesianExamples.TradeMechanism.seller_utility
#print axioms Borgers.BayesianExamples.TradeMechanism.buyer_utility
#print axioms Borgers.BayesianExamples.TradeMechanism.IsDominant.isIC
#print axioms Borgers.BayesianExamples.TradeMechanism.IsExPostIR.isIR
#print axioms Borgers.BayesianExamples.tradePrices
#print axioms Borgers.BayesianExamples.tradePrices_q
#print axioms Borgers.BayesianExamples.tradePrices_t
#print axioms Borgers.BayesianExamples.tradePrices_spec
#print axioms Borgers.BayesianExamples.tradePostedPrice
#print axioms Borgers.BayesianExamples.tradePostedPrice_spec
#print axioms Borgers.BayesianExamples.tradePivot
#print axioms Borgers.BayesianExamples.efficientTrade_mem
#print axioms Borgers.BayesianExamples.measurable_efficientTrade
#print axioms Borgers.BayesianExamples.efficientTrade_mul_le
#print axioms Borgers.BayesianExamples.tradePivot_isAdmissible
#print axioms Borgers.BayesianExamples.equation_3_62
#print axioms Borgers.BayesianExamples.lemma_3_9
#print axioms Borgers.BayesianExamples.tradePivot_binds
#print axioms Borgers.BayesianExamples.tradePivot_surplus
#print axioms Borgers.BayesianExamples.lemma_3_10
#print axioms Borgers.BayesianExamples.lemma_3_11_cases
#print axioms Borgers.BayesianExamples.tradePivot_surplus_nonpos
#print axioms Borgers.BayesianExamples.lemma_3_11
#print axioms Borgers.BayesianExamples.efficientTrade_virtual_neg
#print axioms Borgers.BayesianExamples.proposition_3_12_ties
#print axioms Borgers.BayesianExamples.proposition_3_12_if
#print axioms Borgers.BayesianExamples.proposition_3_12
#print axioms Borgers.BayesianExamples.problem_3_b_trade_ic_ir
#print axioms Borgers.BayesianExamples.problem_3_b_trade_ic_bb
#print axioms Borgers.BayesianExamples.splitDifference
#print axioms Borgers.BayesianExamples.problem_3_b_trade_ir_bb
#print axioms Borgers.BayesianExamples.Assumption33
#print axioms Borgers.BayesianExamples.Assumption33.mk
#print axioms Borgers.BayesianExamples.Assumption33.seller
#print axioms Borgers.BayesianExamples.Assumption33.buyer
#print axioms Borgers.BayesianExamples.virtualValue_le
#print axioms Borgers.BayesianExamples.le_virtualCost
#print axioms Borgers.BayesianExamples.virtualGain_le
#print axioms Borgers.BayesianExamples.monotone_trade_set
#print axioms Borgers.BayesianExamples.ae_ne_of_strictMonoOn
#print axioms Borgers.BayesianExamples.discountedTrade
#print axioms Borgers.BayesianExamples.discountedTrade_iff
#print axioms Borgers.BayesianExamples.discountedTrade_of_nonneg
#print axioms Borgers.BayesianExamples.discountedTrade_of_neg
#print axioms Borgers.BayesianExamples.discountedTrade_measurableSet
#print axioms Borgers.BayesianExamples.discountedTrade_isTradeRule
#print axioms Borgers.BayesianExamples.Assumption33.buyer_strictMonoOn
#print axioms Borgers.BayesianExamples.Assumption33.ties
#print axioms Borgers.BayesianExamples.Assumption33.ties_multiplier
#print axioms Borgers.BayesianExamples.Assumption33.discountedTrade_ae_eq
#print axioms Borgers.BayesianExamples.Assumption33.discountedTrade_monotone
#print axioms Borgers.BayesianExamples.equation_3_71
#print axioms Borgers.BayesianExamples.IsTradeRule.isUnitRule
#print axioms Borgers.BayesianExamples.exists_strict_surplus
#print axioms Borgers.BayesianExamples.trade_slater
#print axioms Borgers.BayesianExamples.equation_3_69
#print axioms Borgers.BayesianExamples.claim_3_4_multiplier_pos
#print axioms Borgers.BayesianExamples.proposition_3_13_multiplier
#print axioms Borgers.BayesianExamples.discountedTrade_optimal
#print axioms Borgers.BayesianExamples.interimMean_congr
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.mk
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.admissible
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.isIC
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.isIR
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.balanced
#print axioms Borgers.BayesianExamples.TradeMechanism.IsSecondBest
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.surplus_eq_zero
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_63
#print axioms Borgers.BayesianExamples.TradeMechanism.IsFeasible.virtual_nonneg
#print axioms Borgers.BayesianExamples.TradeMechanism.HasTightPayments.isFeasible
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_13_if
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_13_exists
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_13
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_13_unique
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_13_deterministic
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_exact_balance
#print axioms Borgers.BayesianExamples.TradeMechanism.interimMean_toggle
#print axioms Borgers.BayesianExamples.TradeMechanism.toggle_spec
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_13_printed_false
#print axioms Borgers.BayesianExamples.claim_3_4_less_trade_than_first_best
#print axioms Borgers.BayesianExamples.profitTrade
#print axioms Borgers.BayesianExamples.profitTrade_measurableSet
#print axioms Borgers.BayesianExamples.profitTrade_isTradeRule
#print axioms Borgers.BayesianExamples.profitTrade_of_pos
#print axioms Borgers.BayesianExamples.profitTrade_of_nonpos
#print axioms Borgers.BayesianExamples.Assumption33.profitTrade_monotone
#print axioms Borgers.BayesianExamples.profitTrade_max
#print axioms Borgers.BayesianExamples.TradeMechanism.IsProfitMax
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_72
#print axioms Borgers.BayesianExamples.TradeMechanism.equation_3_73
#print axioms Borgers.BayesianExamples.TradeMechanism.claim_3_4_profit_binds
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_14_if
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_14_exists
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_14
#print axioms Borgers.BayesianExamples.ae_ne_of_strictMonoOn_seller
#print axioms Borgers.BayesianExamples.ae_virtualGain_ne
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_14_strict
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_14_printed_false
#print axioms Borgers.BayesianExamples.claim_3_4_less_trade_than_second_best
#print axioms Borgers.BayesianExamples.tiedBuyerDens
#print axioms Borgers.BayesianExamples.tiedSellerDens
#print axioms Borgers.BayesianExamples.tiedBuyerDens_facts
#print axioms Borgers.BayesianExamples.tiedSellerDens_facts
#print axioms Borgers.BayesianExamples.intervalIntegrable_of_bounded
#print axioms Borgers.BayesianExamples.tiedBuyerDens_integral
#print axioms Borgers.BayesianExamples.tiedSellerDens_integral
#print axioms Borgers.BayesianExamples.tiedBuyer
#print axioms Borgers.BayesianExamples.tiedSeller
#print axioms Borgers.BayesianExamples.tiedBuyer_virtual
#print axioms Borgers.BayesianExamples.tiedSeller_virtual
#print axioms Borgers.BayesianExamples.tiedTrade
#print axioms Borgers.BayesianExamples.tiedTrade_assumption
#print axioms Borgers.BayesianExamples.tiedTrade_gain
#print axioms Borgers.BayesianExamples.tiedTrade_probability
#print axioms Borgers.BayesianExamples.tradePrices_tight
#print axioms Borgers.BayesianExamples.proposition_3_14_ties_printed_false
#print axioms Borgers.BayesianExamples.uniformTrade
#print axioms Borgers.BayesianExamples.uniformTrade_lo
#print axioms Borgers.BayesianExamples.uniformTrade_hi
#print axioms Borgers.BayesianExamples.isProfile_uniformTrade
#print axioms Borgers.BayesianExamples.uniformTrade_virtual
#print axioms Borgers.BayesianExamples.uniformTrade_assumption
#print axioms Borgers.BayesianExamples.uniformTrade_overlap
#print axioms Borgers.BayesianExamples.thresholdTrade
#print axioms Borgers.BayesianExamples.thresholdTrade_apply
#print axioms Borgers.BayesianExamples.measurable_thresholdTrade
#print axioms Borgers.BayesianExamples.thresholdTrade_isTradeRule
#print axioms Borgers.BayesianExamples.uniform_virtualGain
#print axioms Borgers.BayesianExamples.equation_3_76
#print axioms Borgers.BayesianExamples.discountedTrade_uniform
#print axioms Borgers.BayesianExamples.thresholdTrade_buyer
#print axioms Borgers.BayesianExamples.thresholdTrade_seller
#print axioms Borgers.BayesianExamples.trade_integral_quadratic
#print axioms Borgers.BayesianExamples.thresholdTrade_integral_buyer
#print axioms Borgers.BayesianExamples.thresholdTrade_integral_seller
#print axioms Borgers.BayesianExamples.equation_3_77
#print axioms Borgers.BayesianExamples.equation_3_78
#print axioms Borgers.BayesianExamples.thresholdTrade_surplus
#print axioms Borgers.BayesianExamples.equation_3_80
#print axioms Borgers.BayesianExamples.claim_3_4_threshold_multiplier
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_15
#print axioms Borgers.BayesianExamples.TradeMechanism.proposition_3_16
#print axioms Borgers.BayesianExamples.efficientTrade_uniform
#print axioms Borgers.BayesianExamples.thresholdTrade_values
#print axioms Borgers.BayesianExamples.example_3_4_values
#print axioms Borgers.BayesianExamples.claim_3_4_extreme_types_printed_false
#print axioms Borgers.BayesianExamples.integral_posPart_right
#print axioms Borgers.BayesianExamples.integral_posPart_left
#print axioms Borgers.BayesianExamples.threshold_tight
#print axioms Borgers.BayesianExamples.interim_affine_buyer
#print axioms Borgers.BayesianExamples.interim_affine_seller
#print axioms Borgers.BayesianExamples.affine_isAdmissible
#print axioms Borgers.BayesianExamples.threshold_isIC
#print axioms Borgers.BayesianExamples.linearPriceTrade
#print axioms Borgers.BayesianExamples.problem_3_c_trade
#print axioms Borgers.BayesianExamples.equation_3_64_printed_false
#print axioms Borgers.BayesianExamples.problem_3_d_trade_double_auction
#print axioms Borgers.BayesianExamples.commissionTrade
#print axioms Borgers.BayesianExamples.commissionPayoff
#print axioms Borgers.BayesianExamples.commissionPayoff_eq
#print axioms Borgers.BayesianExamples.problem_3_d_trade_commission
