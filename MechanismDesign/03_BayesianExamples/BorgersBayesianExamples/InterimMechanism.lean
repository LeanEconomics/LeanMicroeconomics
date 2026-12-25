/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.SellerRevenue
import KrishnaMechanismDesign.DirectMechanisms
import MWGMechanismDesign.MyersonSatterthwaiteSteps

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
