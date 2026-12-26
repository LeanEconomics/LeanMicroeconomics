import KrishnaFoundations.Distributions
import KrishnaFoundations.ProductMeasures
import MWGMechanismDesign.LinearBIC
import KrishnaPrivateValues.FirstPrice
import KrishnaPrivateValues.SecondPrice
import KrishnaFoundations.DistributionExamples
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import KrishnaFoundations.HazardRates
import KrishnaFoundations.StochasticOrders
import KrishnaPrivateValues.OptimalReserve
import KrishnaPrivateValues.ResaleProblem
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Direct mechanisms with independent private values

Krishna, *Auction Theory*, §5.1.1-§5.1.3 (pp. 62-66) and the more general setup of §5.3 (p. 75).

* `Env`: the environment. Agent `i`'s value lies in an interval `X_i` with least element `α_i`
  (`lo i`), possibly negative and possibly unbounded above, and has the law `μ_i`. The values are
  independent. `Env.ofDists` is the environment of §5.1 and §5.2, with values in `[0, ω_i]`.
* `DirectMechanism`: a pair `(Q, M)`. No restriction is placed on `Q` in the definition; the
  feasible allocations are a separate condition `FeasibleOn`, because the results of this module do
  not depend on it. For the sale of one object the feasible set is `saleAlloc`.
* `q`, `m`, `interimPayoff`, `payoff`: the expected quantities (5.1), (5.2), the expected payoff
  from a report, and `U_i`. All are integrals of the mechanism over the others' values; `(5.3)` is
  proved (`equation_5_3`).
* `IsIC`, `IsIR`; `equation_5_5` to `equation_5_8`; `isIC_iff`: a mechanism is incentive compatible
  iff every `q_i` is nondecreasing **and** the payoff formula (5.7) holds.
* `proposition_5_2`: revenue equivalence.

The profile `Function.update y i z` is the book's `(z, y_{-i})`; the coordinate `y i` is ignored.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-! ### The environment -/

/-- Krishna, pp. 61, 75: the private values environment. Agent `i`'s value lies in the interval
`X i`, whose lowest element is `lo i` (the book's `α_i`), and has the law `μ i`; the values are
independent. The interval may contain negative numbers and need not be bounded above. -/
structure Env (ι : Type*) where
  lo : ι → ℝ
  X : ι → Set ℝ
  μ : ι → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (μ i)
  ordConnected : ∀ i, (X i).OrdConnected
  isLeast : ∀ i, IsLeast (X i) (lo i)
  carried : ∀ i, ∀ᵐ x ∂(μ i), x ∈ X i

variable {ι : Type*}

/-- The environment of Krishna, §5.1 and §5.2 (p. 61): buyer `i`'s value has the density `f_i` on
`[0, ω_i]`, where `ω_i = ∞` is allowed. -/
noncomputable def Env.ofDists (D : ι → ValueDist) : Env ι where
  lo _ := 0
  X i := closedSupport (D i).ω
  μ i := (D i).law
  prob i := (D i).isProbabilityMeasure_law
  ordConnected i := ordConnected_closedSupport _
  isLeast i := ⟨⟨le_rfl, by simpa using (D i).ω_pos.le⟩, fun _ hx => hx.1⟩
  carried i := (D i).ae_mem_openSupport.mono fun _ hx => openSupport_subset_closedSupport _ hx

/-- `x` is a possible profile of values. -/
def Env.IsProfile (E : Env ι) (x : ι → ℝ) : Prop := ∀ i, x i ∈ E.X i

theorem Env.lo_mem (E : Env ι) (i : ι) : E.lo i ∈ E.X i := (E.isLeast i).1

theorem Env.lo_le (E : Env ι) {i : ι} {x : ℝ} (hx : x ∈ E.X i) : E.lo i ≤ x := (E.isLeast i).2 hx

theorem Env.Icc_subset (E : Env ι) {i : ι} {a b : ℝ} (ha : a ∈ E.X i) (hb : b ∈ E.X i) :
    Set.Icc a b ⊆ E.X i := (E.ordConnected i).out ha hb

theorem Env.uIcc_subset (E : Env ι) {i : ι} {a b : ℝ} (ha : a ∈ E.X i) (hb : b ∈ E.X i) :
    Set.uIcc a b ⊆ E.X i := (E.ordConnected i).uIcc_subset ha hb

theorem Env.measurableSet_X (E : Env ι) (i : ι) : MeasurableSet (E.X i) :=
  (E.ordConnected i).measurableSet

theorem Env.isProfile_update [DecidableEq ι] {E : Env ι} {x : ι → ℝ} (hx : E.IsProfile x) {i : ι}
    {z : ℝ} (hz : z ∈ E.X i) : E.IsProfile (Function.update x i z) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hz
  · simpa [h] using hx j

variable [Fintype ι]

/-- The joint law of the values: the values are independent. -/
noncomputable def Env.prior (E : Env ι) : Measure (ι → ℝ) := Measure.pi E.μ

theorem Env.isProbabilityMeasure_prior (E : Env ι) : IsProbabilityMeasure E.prior := by
  have := E.prob
  unfold Env.prior
  infer_instance

/-- Almost surely the values form a possible profile. -/
theorem Env.ae_isProfile (E : Env ι) : ∀ᵐ x ∂E.prior, E.IsProfile x := by
  have := E.prob
  exact ae_all_iff.2 fun i => (measurePreserving_eval E.μ i).quasiMeasurePreserving.ae (E.carried i)

/-- An event of probability one for agent `i`'s value has probability one. -/
theorem Env.ae_prior (E : Env ι) {i : ι} {p : ℝ → Prop} (h : ∀ᵐ t ∂(E.μ i), p t) :
    ∀ᵐ x ∂E.prior, p (x i) := by
  have := E.prob
  exact (measurePreserving_eval E.μ i).quasiMeasurePreserving.ae h

/-- The mean of every agent's value exists. The book takes this for granted. -/
def Env.FiniteMeans (E : Env ι) : Prop := ∀ i, Integrable (fun x => x) (E.μ i)

theorem Env.integrable_eval {E : Env ι} (hE : E.FiniteMeans) (i : ι) :
    Integrable (fun x : ι → ℝ => x i) E.prior := by
  have := E.prob
  exact (measurePreserving_eval E.μ i).integrable_comp_of_integrable (hE i)

variable [DecidableEq ι]

/-- Drawing agent `i`'s value separately from a profile gives the joint law again. -/
theorem Env.measurePreserving_update (E : Env ι) (i : ι) :
    MeasurePreserving (fun p : ℝ × (ι → ℝ) => Function.update p.2 i p.1)
      ((E.μ i).prod E.prior) E.prior := by
  have := E.prob
  have := E.isProbabilityMeasure_prior
  have hmeas : Measurable fun p : ℝ × (ι → ℝ) => Function.update p.2 i p.1 :=
    measurable_update'.comp measurable_swap
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun p : ℝ × (ι → ℝ) => Function.update p.2 i p.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨by simpa using h i, fun j => ?_⟩, fun h j => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj; simpa using h.1
      · simpa [Function.update_of_ne hj] using h.2 j
  rw [this, Measure.prod_prod, Env.prior, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- An expectation over all values is the expectation over agent `i`'s value of the expectation
over the others' values. -/
theorem Env.integral_update (E : Env ι) (i : ι) {h : (ι → ℝ) → ℝ} (hh : Integrable h E.prior) :
    Integrable (fun z => ∫ y, h (Function.update y i z) ∂E.prior) (E.μ i) ∧
      ∫ x, h x ∂E.prior = ∫ z, ∫ y, h (Function.update y i z) ∂E.prior ∂(E.μ i) := by
  have := E.prob
  have := E.isProbabilityMeasure_prior
  have hp := E.measurePreserving_update i
  have h1 : Integrable (fun p : ℝ × (ι → ℝ) => h (Function.update p.2 i p.1))
      ((E.μ i).prod E.prior) := hp.integrable_comp_of_integrable hh
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← integral_prod _ h1]
  conv_lhs => rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hh.aestronglyMeasurable)

/-- Replacing agent `i`'s value by a possible one leads almost surely to a possible profile. -/
theorem Env.ae_isProfile_update (E : Env ι) {i : ι} {z : ℝ} (hz : z ∈ E.X i) :
    ∀ᵐ y ∂E.prior, E.IsProfile (Function.update y i z) :=
  E.ae_isProfile.mono fun _ hy => Env.isProfile_update hy hz

/-! ### Direct mechanisms -/

/-- Krishna, p. 62: a direct mechanism `(Q, M)`. At the reported values `x`, agent `i` gets the
object with probability `Q x i` and makes the expected payment `M x i`. -/
structure DirectMechanism (ι : Type*) where
  Q : (ι → ℝ) → ι → ℝ
  M : (ι → ℝ) → ι → ℝ

omit [DecidableEq ι] in
/-- The allocations of one object: probabilities `a i` of getting it that add up to at most one.
The rest is the probability that the seller keeps the object. The book's `Δ` (p. 61) is the set of
probability distributions over the buyers, but its optimal mechanism (p. 69) keeps the object at
some profiles, so that `Δ` has to be read in this way. -/
def saleAlloc (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1}

namespace DirectMechanism

variable (K : DirectMechanism ι) (E : Env ι)

/-- **(5.1)** (Krishna, p. 63): the probability `q_i(z)` that agent `i` gets the object when he
reports `z` and the others report their values truthfully. -/
noncomputable def q (i : ι) (z : ℝ) : ℝ := ∫ y, K.Q (Function.update y i z) i ∂E.prior

/-- **(5.2)** (Krishna, p. 63): the expected payment `m_i(z)` of agent `i` when he reports `z` and
the others report truthfully. -/
noncomputable def m (i : ι) (z : ℝ) : ℝ := ∫ y, K.M (Function.update y i z) i ∂E.prior

/-- Krishna, p. 63: the expected payoff of agent `i` with value `x` who reports `z` when the others
report truthfully. -/
noncomputable def interimPayoff (i : ι) (x z : ℝ) : ℝ :=
  ∫ y, (K.Q (Function.update y i z) i * x - K.M (Function.update y i z) i) ∂E.prior

/-- Krishna, p. 63: the equilibrium payoff function `U_i`. -/
noncomputable def payoff (i : ι) (x : ℝ) : ℝ := K.interimPayoff E i x x

/-- The expectations (5.1) and (5.2) exist for every possible report. -/
structure IsRegular : Prop where
  allocInt : ∀ i, ∀ z ∈ E.X i, Integrable (fun y => K.Q (Function.update y i z) i) E.prior
  payInt : ∀ i, ∀ z ∈ E.X i, Integrable (fun y => K.M (Function.update y i z) i) E.prior

/-- **(5.4)** (Krishna, p. 63): incentive compatibility. Truth-telling is an equilibrium: at every
value `x` no report `z` gives a higher expected payoff. -/
def IsIC : Prop := ∀ i, ∀ x ∈ E.X i, ∀ z ∈ E.X i, K.interimPayoff E i x z ≤ K.payoff E i x

/-- Krishna, §5.1.3, p. 66: individual rationality. The equilibrium payoff is nonnegative at every
value; staying out gives zero. -/
def IsIR : Prop := ∀ i, ∀ x ∈ E.X i, 0 ≤ K.payoff E i x

omit [Fintype ι] [DecidableEq ι] in
/-- The allocation rule takes values in the set `A` of feasible allocations at all possible
profiles. -/
def FeasibleOn (A : Set (ι → ℝ)) : Prop := ∀ x, E.IsProfile x → K.Q x ∈ A

variable {K E}

/-- **(5.1)** and **(5.2)** as printed (Krishna, p. 63), as integrals over the values of the other
agents only. -/
theorem equation_5_1 (i : ι) (z : ℝ) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∫ y, g (Function.update y i z) ∂E.prior =
      ∫ t, g (fun j => if h : j = i then z else t ⟨j, h⟩)
        ∂(Measure.pi fun j : {j // j ≠ i} => E.μ j) := by
  have := E.prob
  have hp := measurePreserving_own_others E.μ i
  have hm : Measurable fun t : {j // j ≠ i} → ℝ =>
      (fun j => if h : j = i then z else t ⟨j, h⟩ : ι → ℝ) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = i
    · simp [h]
    · simpa [h] using measurable_pi_apply (⟨j, h⟩ : {j // j ≠ i})
  have h1 := integral_map (μ := Measure.pi E.μ) hp.measurable.aemeasurable
    (f := fun p : ℝ × ({j // j ≠ i} → ℝ) => g (fun j => if h : j = i then z else p.2 ⟨j, h⟩))
    (hg.comp (hm.comp measurable_snd)).aestronglyMeasurable
  rw [hp.map_eq] at h1
  have h2 := integral_fun_snd (μ := E.μ i) (ν := Measure.pi fun j : {j // j ≠ i} => E.μ j)
    fun t : {j // j ≠ i} → ℝ => g (fun j => if h : j = i then z else t ⟨j, h⟩)
  rw [h2, probReal_univ, one_smul] at h1
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change g _ = g _
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **(5.3)** (Krishna, p. 63): the expected payoff from the report `z` at the value `x` is
`q_i(z) x - m_i(z)`. -/
theorem equation_5_3 (hK : K.IsRegular E) {i : ι} (x : ℝ) {z : ℝ} (hz : z ∈ E.X i) :
    K.interimPayoff E i x z = K.q E i z * x - K.m E i z := by
  rw [interimPayoff, integral_sub ((hK.allocInt i z hz).mul_const x) (hK.payInt i z hz),
    integral_mul_const]
  rfl

theorem payoff_eq (hK : K.IsRegular E) {i : ι} {x : ℝ} (hx : x ∈ E.X i) :
    K.payoff E i x = K.q E i x * x - K.m E i x := equation_5_3 hK x hx

/-- **(5.4)** (Krishna, p. 63), written with `q_i` and `m_i`. -/
theorem equation_5_4 (hK : K.IsRegular E) : K.IsIC E ↔ ∀ i, ∀ x ∈ E.X i, ∀ z ∈ E.X i,
    K.q E i z * x - K.m E i z ≤ K.q E i x * x - K.m E i x := by
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun z hz => ?_
  rw [equation_5_3 hK x hz, payoff_eq hK hx]

/-- **(5.5)** (Krishna, p. 64): incentive compatibility means that `q_i(x)` is the slope of a line
that supports `U_i` at `x`. -/
theorem equation_5_5 (hK : K.IsRegular E) : K.IsIC E ↔ ∀ i, ∀ x ∈ E.X i, ∀ z ∈ E.X i,
    K.payoff E i x + K.q E i x * (z - x) ≤ K.payoff E i z := by
  rw [equation_5_4 hK]
  refine forall_congr' fun i => ⟨fun h x hx z hz => ?_, fun h x hx z hz => ?_⟩
  · have := h z hz x hx
    rw [payoff_eq hK hx, payoff_eq hK hz]; linarith
  · have := h z hz x hx
    rw [payoff_eq hK hx, payoff_eq hK hz] at this; linarith

/-- Incentive compatibility on `X_i` is MWG's condition for linear utilities on every compact part
`[α_i, b]` of `X_i`. -/
theorem isIC_iff_linearIC (hK : K.IsRegular E) : K.IsIC E ↔ ∀ i, ∀ b ∈ E.X i,
    MWG.MechanismDesign.LinearIC (K.q E i) (fun z => -K.m E i z) (E.lo i) b := by
  rw [equation_5_4 hK]
  refine forall_congr' fun i => ⟨fun h b hb x hx z hz => ?_, fun h x hx z hz => ?_⟩
  · have := h x (E.Icc_subset (E.lo_mem i) hb hx) z (E.Icc_subset (E.lo_mem i) hb hz)
    linarith
  · rcases le_total x z with hxz | hxz
    · have := h z hz x ⟨E.lo_le hx, hxz⟩ z ⟨E.lo_le hz, le_rfl⟩
      linarith
    · have := h x hx x ⟨E.lo_le hx, le_rfl⟩ z ⟨E.lo_le hz, hxz⟩
      linarith

/-- **pp. 65, 68** (Krishna), corrected. A mechanism is incentive compatible iff every `q_i` is
nondecreasing *and* the payoff formula (5.7) holds. The text on p. 65 leaves out the second
condition; the statement of IC on p. 68 has it. -/
theorem isIC_iff (hK : K.IsRegular E) : K.IsIC E ↔ ∀ i, MonotoneOn (K.q E i) (E.X i) ∧
    ∀ x ∈ E.X i, K.payoff E i x = K.payoff E i (E.lo i) + ∫ t in (E.lo i)..x, K.q E i t := by
  rw [isIC_iff_linearIC hK]
  refine forall_congr' fun i =>
    ⟨fun h => ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩, fun h b hb => ?_⟩
  · exact (MWG.MechanismDesign.linearIC_iff.1 (h y hy)).1 ⟨E.lo_le hx, hxy⟩
      ⟨E.lo_le hy, le_rfl⟩ hxy
  · have := (MWG.MechanismDesign.linearIC_iff.1 (h x hx)).2 x ⟨E.lo_le hx, le_rfl⟩
    rw [payoff_eq hK hx, payoff_eq hK (E.lo_mem i)]
    linarith
  · refine MWG.MechanismDesign.linearIC_iff.2
      ⟨h.1.mono (E.Icc_subset (E.lo_mem i) hb), fun x hx => ?_⟩
    have hx' := E.Icc_subset (E.lo_mem i) hb hx
    have := h.2 x hx'
    rw [payoff_eq hK hx', payoff_eq hK (E.lo_mem i)] at this
    linarith

/-- **p. 65** (Krishna): in an incentive compatible mechanism `q_i` is nondecreasing. -/
theorem IsIC.monotoneOn_q (hIC : K.IsIC E) (hK : K.IsRegular E) (i : ι) :
    MonotoneOn (K.q E i) (E.X i) := ((isIC_iff hK).1 hIC i).1

/-- `q_i` is integrable on compact intervals of values. -/
theorem IsIC.intervalIntegrable_q (hIC : K.IsIC E) (hK : K.IsRegular E) {i : ι} {a b : ℝ}
    (ha : a ∈ E.X i) (hb : b ∈ E.X i) : IntervalIntegrable (K.q E i) volume a b :=
  ((hIC.monotoneOn_q hK i).mono (E.uIcc_subset ha hb)).intervalIntegrable

/-- **(5.7)** (Krishna, p. 65): `U_i(x) = U_i(α_i) + ∫ q_i(t) dt`, the integral being over
`[α_i, x]`; in §5.1 `α_i = 0`. No differentiability is assumed. -/
theorem equation_5_7 (hK : K.IsRegular E) (hIC : K.IsIC E) {i : ι} {x : ℝ} (hx : x ∈ E.X i) :
    K.payoff E i x = K.payoff E i (E.lo i) + ∫ t in (E.lo i)..x, K.q E i t :=
  ((isIC_iff hK).1 hIC i).2 x hx

/-- **p. 64** (Krishna): `U_i(x)` is the maximum over the reports `z` of the affine functions
`q_i(z) x - m_i(z)`. -/
theorem IsIC.isGreatest_payoff (hIC : K.IsIC E) (hK : K.IsRegular E) {i : ι} {x : ℝ}
    (hx : x ∈ E.X i) :
    IsGreatest ((fun z => K.q E i z * x - K.m E i z) '' E.X i) (K.payoff E i x) := by
  refine ⟨⟨x, hx, (payoff_eq hK hx).symm⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have := hIC i x hx z hz
  rwa [equation_5_3 hK x hz] at this

/-- **p. 64** (Krishna): the equilibrium payoff function is convex. -/
theorem IsIC.convexOn_payoff (hIC : K.IsIC E) (hK : K.IsRegular E) (i : ι) :
    ConvexOn ℝ (E.X i) (K.payoff E i) := by
  refine ⟨(E.ordConnected i).convex, fun x hx y hy a b ha hb hab => ?_⟩
  have hw := (E.ordConnected i).convex hx hy ha hb hab
  have h5 := (equation_5_5 hK).1 hIC i _ hw
  have h1 := mul_le_mul_of_nonneg_left (h5 x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (h5 y hy) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

/-- **(5.6)** (Krishna, p. 65): wherever `U_i` is differentiable in the interior of the interval of
values, `U_i' = q_i`. -/
theorem equation_5_6 (hK : K.IsRegular E) (hIC : K.IsIC E) {i : ι} {x d : ℝ}
    (hx : x ∈ interior (E.X i)) (hd : HasDerivAt (K.payoff E i) d x) : d = K.q E i x := by
  have hx' := interior_subset hx
  have hmin : IsLocalMin (fun z => K.payoff E i z - K.q E i x * (z - x)) x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with z hz
    have := (equation_5_5 hK).1 hIC i x hx' z hz
    simp only [sub_self, mul_zero, sub_zero]
    linarith
  have h1 := hmin.hasDerivAt_eq_zero
    (hd.sub (((hasDerivAt_id x).sub_const x).const_mul (K.q E i x)))
  linarith

/-- **p. 64** (Krishna): `U_i` is differentiable in the interior of the interval of values except at
countably many points, and in particular almost everywhere. -/
theorem IsIC.differentiableAt_payoff (hIC : K.IsIC E) (hK : K.IsRegular E) (i : ι) :
    {x ∈ interior (E.X i) | ¬ DifferentiableAt ℝ (K.payoff E i) x}.Countable := by
  refine ((hIC.monotoneOn_q hK i).countable_not_continuousWithinAt).mono fun x hx => ?_
  refine ⟨interior_subset hx.1, fun hc => hx.2 ?_⟩
  have hn := mem_interior_iff_mem_nhds.1 hx.1
  have hxX := interior_subset hx.1
  have hc' : ContinuousAt (K.q E i) x := hc.continuousAt hn
  have hm : StronglyMeasurableAtFilter (K.q E i) (nhds x) volume :=
    ⟨E.X i, hn, (aemeasurable_restrict_of_monotoneOn (E.measurableSet_X i)
      (hIC.monotoneOn_q hK i)).aestronglyMeasurable⟩
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hIC.intervalIntegrable_q hK (E.lo_mem i) hxX) hm hc'
  refine ((h1.const_add (K.payoff E i (E.lo i))).congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [hn] with z hz using equation_5_7 hK hIC hz

/-! ### Revenue equivalence -/

/-- **(5.8)** (Krishna, p. 66), for an interval `[α_i, ω_i]`; `equation_5_8` is the case `α_i = 0`
of the text. -/
theorem equation_5_8_general (hK : K.IsRegular E) (hIC : K.IsIC E) {i : ι} {x : ℝ}
    (hx : x ∈ E.X i) : K.m E i x = K.m E i (E.lo i) - K.q E i (E.lo i) * E.lo i +
      K.q E i x * x - ∫ t in (E.lo i)..x, K.q E i t := by
  have h := equation_5_7 hK hIC hx
  rw [payoff_eq hK hx, payoff_eq hK (E.lo_mem i)] at h
  linarith

/-- **(5.8)** (Krishna, p. 66): if values start at `0`, the expected payment in an incentive
compatible mechanism is `m_i(x) = m_i(0) + q_i(x) x - ∫₀ˣ q_i(t) dt`. -/
theorem equation_5_8 (hK : K.IsRegular E) (hIC : K.IsIC E) {i : ι} (h0 : E.lo i = 0) {x : ℝ}
    (hx : x ∈ E.X i) :
    K.m E i x = K.m E i 0 + K.q E i x * x - ∫ t in (0 : ℝ)..x, K.q E i t := by
  have h := equation_5_8_general hK hIC hx
  rw [h0] at h
  linarith

/-- If two mechanisms have the same allocation rule at the possible profiles, their `q_i` agree. -/
theorem q_congr {K' : DirectMechanism ι} (h : ∀ x, E.IsProfile x → K.Q x = K'.Q x) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : K.q E i z = K'.q E i z := by
  refine integral_congr_ae ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy
  rw [h _ hy]

/-- **p. 65** (Krishna), payoff equivalence, in the form that only the functions `q_i` matter: if
two incentive compatible mechanisms have the same `q_i`, the payoff functions `U_i` differ by a
constant, and so do the expected payment functions `m_i`. -/
theorem payoff_equivalence {K' : DirectMechanism ι} (hK : K.IsRegular E) (hK' : K'.IsRegular E)
    (hIC : K.IsIC E) (hIC' : K'.IsIC E) {i : ι} (hq : ∀ z ∈ E.X i, K.q E i z = K'.q E i z) :
    ∃ c : ℝ, ∀ x ∈ E.X i, K'.payoff E i x = K.payoff E i x + c ∧ K'.m E i x = K.m E i x - c := by
  refine ⟨K'.payoff E i (E.lo i) - K.payoff E i (E.lo i), fun x hx => ?_⟩
  have h1 := equation_5_7 hK hIC hx
  have h2 := equation_5_7 hK' hIC' hx
  have h3 : ∫ t in (E.lo i)..x, K'.q E i t = ∫ t in (E.lo i)..x, K.q E i t :=
    intervalIntegral.integral_congr fun t ht => (hq t (E.uIcc_subset (E.lo_mem i) hx ht)).symm
  have h4 : K'.payoff E i x =
      K.payoff E i x + (K'.payoff E i (E.lo i) - K.payoff E i (E.lo i)) := by
    rw [h1, h2, h3]; ring
  refine ⟨h4, ?_⟩
  rw [payoff_eq hK' hx, payoff_eq hK hx, hq x hx] at h4
  linarith

/-- **Proposition 5.2** (Krishna, p. 66), revenue equivalence. In an incentive compatible direct
mechanism the expected payment is `m_i(x) = m_i(0) + q_i(x) x - ∫₀ˣ q_i(t) dt`, and in any two
incentive compatible mechanisms with the same allocation rule the expected payments differ by a
constant for each buyer. The buyers may be asymmetric. -/
theorem proposition_5_2 (hK : K.IsRegular E) (hIC : K.IsIC E) (h0 : ∀ i, E.lo i = 0) :
    (∀ i, ∀ x ∈ E.X i,
      K.m E i x = K.m E i 0 + K.q E i x * x - ∫ t in (0 : ℝ)..x, K.q E i t) ∧
    ∀ K' : DirectMechanism ι, K'.IsRegular E → K'.IsIC E →
      (∀ x, E.IsProfile x → K.Q x = K'.Q x) →
        ∀ i, ∃ c : ℝ, ∀ x ∈ E.X i, K'.m E i x = K.m E i x - c := by
  refine ⟨fun i x hx => equation_5_8 hK hIC (h0 i) hx, fun K' hK' hIC' hQ i => ?_⟩
  obtain ⟨c, hc⟩ := payoff_equivalence hK hK' hIC hIC' (i := i) fun z hz => q_congr hQ hz
  exact ⟨c, fun x hx => (hc x hx).2⟩

/-! ### Individual rationality -/

/-- If agent `i` never gets a negative quantity, `q_i ≥ 0`. -/
theorem q_nonneg {i : ι} (hQ : ∀ x, E.IsProfile x → 0 ≤ K.Q x i) {z : ℝ} (hz : z ∈ E.X i) :
    0 ≤ K.q E i z :=
  integral_nonneg_of_ae ((E.ae_isProfile_update hz).mono fun _ hy => hQ _ hy)

/-- **§5.1.3** (Krishna, p. 66): an incentive compatible mechanism is individually rational iff
`U_i(α_i) ≥ 0`. This uses that the probabilities `q_i` are nonnegative. -/
theorem claim_5_ir_iff (hK : K.IsRegular E) (hIC : K.IsIC E)
    (hQ : ∀ x, E.IsProfile x → ∀ i, 0 ≤ K.Q x i) :
    K.IsIR E ↔ ∀ i, 0 ≤ K.payoff E i (E.lo i) := by
  refine ⟨fun h i => h i _ (E.lo_mem i), fun h i x hx => ?_⟩
  rw [equation_5_7 hK hIC hx]
  refine add_nonneg (h i) (intervalIntegral.integral_nonneg (E.lo_le hx) fun t ht => ?_)
  exact q_nonneg (fun x hx => hQ x hx i) (E.Icc_subset (E.lo_mem i) hx ht)

/-- **§5.1.3** (Krishna, p. 66): with values in `[0, ω_i]`, `U_i(0) = -m_i(0)` and an incentive
compatible mechanism is individually rational iff `m_i(0) ≤ 0` for all `i`. -/
theorem claim_5_ir_iff_m (hK : K.IsRegular E) (hIC : K.IsIC E) (h0 : ∀ i, E.lo i = 0)
    (hQ : ∀ x, E.IsProfile x → ∀ i, 0 ≤ K.Q x i) :
    (∀ i, K.payoff E i 0 = -K.m E i 0) ∧ (K.IsIR E ↔ ∀ i, K.m E i 0 ≤ 0) := by
  have h1 : ∀ i, K.payoff E i 0 = -K.m E i 0 := fun i => by
    rw [payoff_eq hK (h0 i ▸ E.lo_mem i)]; ring
  refine ⟨h1, ?_⟩
  rw [claim_5_ir_iff hK hIC hQ]
  refine forall_congr' fun i => ?_
  rw [h0 i, h1 i, Left.nonneg_neg_iff]

/-- With bounded quantities `|q_i| ≤ B`, the payoff function is Lipschitz with constant `B`, hence
absolutely continuous on every bounded interval of values, including at the end points. -/
theorem IsIC.payoff_lipschitz (hIC : K.IsIC E) (hK : K.IsRegular E) {i : ι} {B : ℝ}
    (hB : ∀ z ∈ E.X i, |K.q E i z| ≤ B) {x y : ℝ} (hx : x ∈ E.X i) (hy : y ∈ E.X i) :
    |K.payoff E i y - K.payoff E i x| ≤ B * |y - x| := by
  have h1 := (equation_5_5 hK).1 hIC i x hx y hy
  have h2 := (equation_5_5 hK).1 hIC i y hy x hx
  have h3 : |K.q E i x * (y - x)| ≤ B * |y - x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)
  have h4 : |K.q E i y * (x - y)| ≤ B * |y - x| := by
    rw [abs_mul, abs_sub_comm x y]; exact mul_le_mul_of_nonneg_right (hB y hy) (abs_nonneg _)
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h4.2, h3.2, h4.1]

end DirectMechanism

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Selling mechanisms and the revelation principle

Krishna, *Auction Theory*, §5.1 and §5.1.1 (pp. 61-63).

* `Mechanism B`: an allocation rule and a payment rule for arbitrary message sets `B_i`;
  `Mechanism.IsEquilibrium`: every value's message maximises the expected payoff, an integral over
  the others' values, against all messages.
* `Mechanism.direct`: the composition of a mechanism with a strategy profile (Figure 5.1).
  `proposition_5_1`: the revelation principle. No measurability is needed: the payoffs in the direct
  mechanism are the same integrals.
* `ofFormat`: the standard auctions of Chapter 2 as mechanisms, with their symmetric equilibria
  (`isEquilibrium_ofFormat_iff`), the display on p. 62 (`claim_5_formats`), and the direct
  mechanisms of the first- and second-price auctions.

MWG's Proposition 23.D.1 is the same principle for types that range over a whole type space; here
the equilibrium condition is imposed at the possible values only.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} {B : ι → Type*}

/-- **§5.1** (Krishna, p. 61): a selling mechanism `(B, π, μ)`. At the messages `b`, buyer `i` gets
the object with probability `alloc b i` and makes the expected payment `pay b i`. The message sets
`B i` are arbitrary. -/
structure Mechanism {ι : Type*} (B : ι → Type*) where
  alloc : (∀ i, B i) → ι → ℝ
  pay : (∀ i, B i) → ι → ℝ

namespace Mechanism

variable (Γ : Mechanism B)

/-- **Figure 5.1** (Krishna, pp. 62-63): the direct mechanism that computes the messages `β(x)` for
the buyers, `Q = π ∘ β` and `M = μ ∘ β`. -/
def direct (β : ∀ i, ℝ → B i) : DirectMechanism ι where
  Q x := Γ.alloc fun j => β j (x j)
  M x := Γ.pay fun j => β j (x j)

variable [Fintype ι] [DecidableEq ι]

/-- The expected payoff of buyer `i` with value `x` who sends the message `b` when the others follow
the strategies `β_j`. -/
noncomputable def interimPayoff (E : Env ι) (β : ∀ i, ℝ → B i) (i : ι) (x : ℝ) (b : B i) : ℝ :=
  ∫ y, (Γ.alloc (Function.update (fun j => β j (y j)) i b) i * x -
    Γ.pay (Function.update (fun j => β j (y j)) i b) i) ∂E.prior

/-- **p. 62** (Krishna): `β` is an equilibrium of the mechanism if for every buyer `i` and every
value `x` the message `β_i(x)` maximises `i`'s expected payoff given the others' strategies. -/
def IsEquilibrium (E : Env ι) (β : ∀ i, ℝ → B i) : Prop :=
  ∀ i, ∀ x ∈ E.X i, ∀ b, Γ.interimPayoff E β i x b ≤ Γ.interimPayoff E β i x (β i x)

omit [Fintype ι] in
/-- Reporting `z` to the direct mechanism is sending the message `β_i(z)`. -/
theorem play_update (β : ∀ i, ℝ → B i) (y : ι → ℝ) (i : ι) (z : ℝ) :
    (fun j => β j (Function.update y i z j)) = Function.update (fun j => β j (y j)) i (β i z) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The expected payoff from the report `z` in the direct mechanism is that from the message
`β_i(z)` in the original mechanism. -/
theorem direct_interimPayoff (E : Env ι) (β : ∀ i, ℝ → B i) (i : ι) (x z : ℝ) :
    (Γ.direct β).interimPayoff E i x z = Γ.interimPayoff E β i x (β i z) := by
  simp only [DirectMechanism.interimPayoff, direct, play_update, interimPayoff]

variable {Γ}

/-- **Proposition 5.1** (Krishna, p. 62), the revelation principle. For every equilibrium `β` of a
mechanism there is a direct mechanism in which (1) reporting the value truthfully is an equilibrium,
and (2) the outcome at every profile of values is that of the given equilibrium. Each buyer's
expected payoff at each value is also the same. -/
theorem proposition_5_1 {E : Env ι} {β : ∀ i, ℝ → B i} (h : Γ.IsEquilibrium E β) :
    ∃ K : DirectMechanism ι, K.IsIC E ∧
      (∀ x, K.Q x = Γ.alloc (fun j => β j (x j)) ∧ K.M x = Γ.pay fun j => β j (x j)) ∧
      ∀ i x, K.payoff E i x = Γ.interimPayoff E β i x (β i x) := by
  refine ⟨Γ.direct β, fun i x hx z _ => ?_, fun x => ⟨rfl, rfl⟩,
    fun i x => Γ.direct_interimPayoff E β i x x⟩
  rw [DirectMechanism.payoff, direct_interimPayoff, direct_interimPayoff]
  exact h i x hx (β i z)

/-- The direct mechanism of Proposition 5.1 is individually rational iff no buyer has a negative
expected payoff in the original equilibrium. -/
theorem direct_isIR_iff {E : Env ι} {β : ∀ i, ℝ → B i} :
    (Γ.direct β).IsIR E ↔ ∀ i, ∀ x ∈ E.X i, 0 ≤ Γ.interimPayoff E β i x (β i x) := by
  simp only [DirectMechanism.IsIR, DirectMechanism.payoff, direct_interimPayoff]

/-- Truth-telling is an equilibrium of a direct mechanism, seen as a mechanism whose messages are
real numbers, only if it is incentive compatible. (Reports outside `X_i` are also messages here, so
the converse needs a condition on them.) -/
theorem isIC_of_isEquilibrium {E : Env ι} {Γ : Mechanism fun _ : ι => ℝ}
    (h : Γ.IsEquilibrium E fun _ x => x) :
    (DirectMechanism.mk Γ.alloc Γ.pay).IsIC E := by
  intro i x hx z _
  exact h i x hx z

end Mechanism

/-! ### Standard auctions as mechanisms -/

variable [Fintype ι]

/-- **p. 62** (Krishna): a standard auction is a mechanism. The messages are the bids. -/
noncomputable def ofFormat (A : Format ι) : Mechanism fun _ : ι => ℝ where
  alloc b i := winProb A.reserve b i
  pay b i := A.payment b i

/-- **p. 62** (Krishna): the allocation and payment rules of the first- and second-price auctions
without a reserve price. If `b_i` is the highest bid, buyer `i` gets the object; he pays `b_i` in
the first-price and the highest competing bid in the second-price auction; everybody else gets and
pays nothing. In a tie, `winProb` gives each highest bidder the same chance. -/
theorem claim_5_formats [DecidableEq ι] [Nontrivial ι] {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) {i : ι}
    (hi : ∀ j, j ≠ i → b j < b i) :
    (ofFormat (firstPrice ι 0)).alloc b i = 1 ∧ (ofFormat (secondPrice ι 0)).alloc b i = 1 ∧
      (ofFormat (firstPrice ι 0)).pay b i = b i ∧
      (ofFormat (secondPrice ι 0)).pay b i = highestRival b i ∧
      ∀ j, j ≠ i → (ofFormat (firstPrice ι 0)).alloc b j = 0 ∧
        (ofFormat (secondPrice ι 0)).alloc b j = 0 ∧
        (ofFormat (firstPrice ι 0)).pay b j = 0 ∧ (ofFormat (secondPrice ι 0)).pay b j = 0 := by
  have h1 : winProb 0 b i = 1 := winProb_of_forall_lt (hb i) hi
  have h2 : max 0 (highestRival b i) = highestRival b i := by
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq b i
    exact max_eq_right (hj ▸ hb j)
  refine ⟨h1, h1, ?_, ?_, fun j hj => ?_⟩
  · simp only [ofFormat, firstPrice_payment, h1, one_mul]
  · simp only [ofFormat, secondPrice_payment, h1, one_mul, h2]
  · have h0 : winProb 0 b j = 0 := winProb_of_lt (hi j hj)
    refine ⟨h0, h0, ?_, ?_⟩
    · simp only [ofFormat, firstPrice_payment, h0, zero_mul]
    · simp only [ofFormat, secondPrice_payment, h0, zero_mul]

variable [DecidableEq ι]

/-- The expected payoffs in the mechanism are those of Chapter 2. -/
theorem ofFormat_interimPayoff (A : Format ι) (E : Env ι) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    (ofFormat A).interimPayoff E β i x b = A.interimPayoff E.μ β i x b := by
  simp only [Mechanism.interimPayoff, ofFormat, Format.interimPayoff, Format.payoff_eq]
  rfl

/-- A symmetric equilibrium of an auction in the sense of Chapter 2 is an equilibrium of the
mechanism in the sense of §5.1. -/
theorem isEquilibrium_ofFormat_iff {A : Format ι} (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) :
    (ofFormat A).IsEquilibrium (Env.ofDists fun _ => D) (fun _ => β) ↔ A.IsSymmetricEq D β := by
  rw [Format.isSymmetricEq_iff hA hβ]
  simp only [Mechanism.IsEquilibrium, ofFormat_interimPayoff]
  rfl

/-- The revelation principle applied to the first-price auction: the direct mechanism that bids
`β^I(x) = E[Y₁ | Y₁ < x]` for the buyers is incentive compatible. -/
theorem firstPrice_direct_isIC [Nontrivial ι] (D : ValueDist) :
    ((ofFormat (firstPrice ι 0)).direct fun _ => firstPriceBid D (Fintype.card ι)).IsIC
      (Env.ofDists fun _ => D) := by
  have hβ := (firstPriceBid_monotone D (Fintype.one_lt_card (α := ι))).measurable.aemeasurable
    (μ := D.law)
  have h := (isEquilibrium_ofFormat_iff (firstPrice_isMeasurable 0) hβ).2
    (proposition_2_2 (ι := ι) D)
  intro i x hx z _
  rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
  exact h i x hx _

/-- The direct mechanism of the second-price auction with reserve price `r`, in which the buyers bid
their values. -/
noncomputable def secondPriceDirect (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℝ) :
    DirectMechanism ι := (ofFormat (secondPrice ι r)).direct fun _ x => x

theorem secondPriceDirect_Q (r : ℝ) (x : ι → ℝ) (i : ι) :
    (secondPriceDirect ι r).Q x i = winProb r x i := rfl

theorem secondPriceDirect_M (r : ℝ) (x : ι → ℝ) (i : ι) :
    (secondPriceDirect ι r).M x i = winProb r x i * max r (highestRival x i) :=
  secondPrice_payment r x i

/-- In the second-price auction no bid does better than the value, whatever the others bid. This is
Proposition 2.1; for `r ≥ 0` it holds also with a single buyer, who faces the reserve price
only. -/
theorem secondPriceDirect_dominant {r : ℝ} (hr0 : 0 ≤ r) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    (secondPriceDirect ι r).Q (Function.update y i z) i * x -
        (secondPriceDirect ι r).M (Function.update y i z) i ≤
      (secondPriceDirect ι r).Q (Function.update y i x) i * x -
        (secondPriceDirect ι r).M (Function.update y i x) i := by
  rcases subsingleton_or_nontrivial ι with hs | hs
  · have hw : ∀ b : ι → ℝ, winProb r b i = if r ≤ b i then 1 else 0 := fun b => by
      split_ifs with h
      · exact winProb_of_forall_lt h fun j hj => absurd (Subsingleton.elim j i) hj
      · exact winProb_of_lt_reserve (not_le.1 h)
    have hr : ∀ b : ι → ℝ, highestRival b i = 0 := fun b => by
      have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      unfold highestRival orderStat
      simp
    simp only [secondPriceDirect_Q, secondPriceDirect_M, hw, hr, Function.update_self,
      max_eq_left hr0]
    split_ifs <;> linarith
  · have h := secondPrice_payoff_le_self r y i x z
    rw [Format.payoff_eq, Format.payoff_eq] at h
    exact h

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two imprecise statements of §5.1

Krishna, *Auction Theory*, pp. 64-65 and the note on absolute continuity on p. 83.

* `isIC_iff_monotone_printed_false`: "a mechanism is incentive compatible if and only if the
  associated `q_i` is nondecreasing" (p. 65) is false without the payoff formula (5.7). The correct
  statement is `DirectMechanism.isIC_iff`.
* `convex_absolutelyContinuous_printed_false`: "every convex function is absolutely continuous"
  (p. 83) is false on a closed interval, because a convex function can jump at an end point.
  `payoff_absolutelyContinuous`: the equilibrium payoff function of an incentive compatible
  mechanism is absolutely continuous, which is what the text needs.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-- **p. 65** (Krishna), as printed, is false: one buyer with a value uniform on `[0, 1]` always
gets the object and pays what he reports. Then `q = 1` is nondecreasing, but reporting `0` is better
than the truth, so the mechanism is not incentive compatible. -/
theorem isIC_iff_monotone_printed_false :
    ∃ (E : Env (Fin 1)) (K : DirectMechanism (Fin 1)), K.IsRegular E ∧
      K.FeasibleOn E (saleAlloc (Fin 1)) ∧ (∀ i, MonotoneOn (K.q E i) (E.X i)) ∧ ¬ K.IsIC E := by
  let E : Env (Fin 1) := Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos
  let K : DirectMechanism (Fin 1) := ⟨fun _ _ => 1, fun x i => x i⟩
  have := E.isProbabilityMeasure_prior
  have h01 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ∈ E.X 0 := fun z hz => by
    change z ∈ closedSupport ((1 : ℝ) : EReal)
    rwa [closedSupport_coe]
  have hint : ∀ x z, K.interimPayoff E 0 x z = x - z := fun x z => by
    simp [K, DirectMechanism.interimPayoff]
  refine ⟨E, K, ⟨fun i z _ => by simp [K], fun i z _ => by simp [K]⟩, fun x _ => ?_,
    fun i => ?_, fun h => ?_⟩
  · exact ⟨fun _ => zero_le_one, by simp [K]⟩
  · intro x _ y _ _
    simp [K, DirectMechanism.q]
  · have h1 := h 0 1 (h01 1 (by simp)) 0 (h01 0 (by simp))
    rw [DirectMechanism.payoff, hint, hint] at h1
    norm_num at h1

/-- **p. 83** (Krishna), as printed, is false: the function that is `0` on `[0, 1)` and `1` at `1`
is convex on `[0, 1]` but not absolutely continuous there. -/
theorem convex_absolutelyContinuous_printed_false :
    ∃ U : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 1) U ∧ ¬ AbsolutelyContinuousOnInterval U 0 1 := by
  refine ⟨fun x => if x < 1 then 0 else 1, ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩,
    fun h => ?_⟩
  · simp only [smul_eq_mul]
    rcases lt_or_ge (a * x + b * y) 1 with h | h
    · simp only [h, ↓reduceIte]
      split_ifs <;> simp [ha, hb, add_nonneg]
    · have h1 : a * x ≤ a := mul_le_of_le_one_right ha hx.2
      have h2 : b * y ≤ b := mul_le_of_le_one_right hb hy.2
      simp only [not_lt.2 h, ↓reduceIte]
      have h3 : a * (if x < 1 then (0 : ℝ) else 1) = a := by
        split_ifs with hx1
        · rcases ha.eq_or_lt with h0 | h0
          · simp [← h0]
          · have := mul_lt_mul_of_pos_left hx1 h0
            linarith
        · simp
      have h4 : b * (if y < 1 then (0 : ℝ) else 1) = b := by
        split_ifs with hy1
        · rcases hb.eq_or_lt with h0 | h0
          · simp [← h0]
          · have := mul_lt_mul_of_pos_left hy1 h0
            linarith
        · simp
      rw [h3, h4, hab]
  · have hc := h.continuousOn
    rw [Set.uIcc_of_le zero_le_one] at hc
    have h1 : Filter.Tendsto (fun x : ℝ => if x < 1 then (0 : ℝ) else 1) (nhdsWithin 1 (Set.Iio 1))
        (nhds 1) := by
      have h2 := hc 1 (by simp)
      simp only [ContinuousWithinAt, lt_irrefl, ↓reduceIte] at h2
      refine h2.mono_left ?_
      rw [← nhdsWithin_Ico_eq_nhdsLT (zero_lt_one' ℝ)]
      exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
    have h3 : Filter.Tendsto (fun x : ℝ => if x < 1 then (0 : ℝ) else 1)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [Set.mem_Iio.1 hx]
    exact one_ne_zero (tendsto_nhds_unique h1 h3)

/-- **pp. 64, 83** (Krishna), corrected: the equilibrium payoff function of an incentive compatible
mechanism with bounded `q_i` is absolutely continuous on every compact interval of values, end
points included. -/
theorem payoff_absolutelyContinuous {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Env ι}
    {K : DirectMechanism ι} (hK : K.IsRegular E) (hIC : K.IsIC E) {i : ι} {B : NNReal}
    (hB : ∀ z ∈ E.X i, |K.q E i z| ≤ B) {a b : ℝ} (ha : a ∈ E.X i) (hb : b ∈ E.X i) :
    AbsolutelyContinuousOnInterval (K.payoff E i) a b := by
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := B) ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact hIC.payoff_lipschitz hK hB (E.uIcc_subset ha hb hy) (E.uIcc_subset ha hb hx)

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Virtual valuations

Krishna, *Auction Theory*, §5.2.1-§5.2.3 (pp. 67-68, 71-72).

* `virtualValue D x = x - (1 - F(x)) / f(x)`, (5.10); `Regular`: `ψ` is strictly increasing on
  `(0, ω)`; `regular_of_hazardRate`: a nondecreasing hazard rate is sufficient.
* `integral_primitive_law`: the interchange of integrals on p. 67, for `ω ≤ ∞`.
* `equation_5_11`: `E[ψ(X)] = 0` when the mean of `X` is finite;
  `equation_5_11_printed_false`: without a finite mean it can fail.
* `exists_virtualValue_eq_zero`, `reservePrice`: `ψ` has a zero `r* = ψ⁻¹(0)` in `(0, ω)`, unique
  when the problem is regular.
* `claim_5_marginal_revenue`: `ψ(p)` is the marginal revenue at the price `p`;
  `virtualValue_le_of_hazardRate`: the disadvantaged buyer has the higher virtual valuation.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-! ### Definition and regularity -/

/-- **(5.10)** (Krishna, p. 68): the virtual valuation `ψ(x) = x - (1 - F(x)) / f(x)`. It is used on
`(0, ω]` only; at `0` the density of `ValueDist` is unrestricted. -/
noncomputable def virtualValue (D : ValueDist) (x : ℝ) : ℝ := x - (1 - D.F x) / D.f x

/-- **p. 68** (Krishna): the design problem is regular if the virtual valuation is increasing. As
on p. 71, increasing means strictly increasing. -/
def Regular (D : ValueDist) : Prop := StrictMonoOn (virtualValue D) (openSupport D.ω)

/-- The positive possible values, `(0, ω]`, or `(0, ∞)` if `ω = ∞`. -/
def posSupport (ω : EReal) : Set ℝ := {x : ℝ | 0 < x ∧ (x : EReal) ≤ ω}

theorem mem_posSupport_iff {ω : EReal} {x : ℝ} :
    x ∈ posSupport ω ↔ x ∈ closedSupport ω ∧ 0 < x :=
  ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem openSupport_subset_posSupport (ω : EReal) : openSupport ω ⊆ posSupport ω :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

/-- **p. 68** (Krishna): `ψ(x) = x - 1 / λ(x)`, where `λ` is the hazard rate. -/
theorem virtualValue_eq_hazardRate (D : ValueDist) (x : ℝ) :
    virtualValue D x = x - 1 / D.hazardRate x := by
  rw [virtualValue, ValueDist.hazardRate, one_div_div]

theorem virtualValue_lt (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    virtualValue D x < x :=
  sub_lt_self _ (div_pos (D.one_sub_F_pos hx.2) (D.f_pos_of_mem hx))

/-- At a finite highest value `ω`, `ψ(ω) = ω`. -/
theorem virtualValue_top (D : ValueDist) {x : ℝ} (hx : D.ω ≤ x) : virtualValue D x = x := by
  rw [virtualValue, D.F_eq_one hx]; simp

theorem virtualValue_continuousOn (D : ValueDist) :
    ContinuousOn (virtualValue D) (openSupport D.ω) :=
  continuousOn_id.sub ((continuous_const.sub D.F_continuous).continuousOn.div D.f_continuousOn
    fun _ hx => (D.f_pos_of_mem hx).ne')

/-- The virtual valuation is strictly increasing up to and including `ω`. -/
theorem Regular.strictMonoOn {D : ValueDist} (h : Regular D) :
    StrictMonoOn (virtualValue D) (posSupport D.ω) := by
  intro x hx y hy hxy
  have hxo : x ∈ openSupport D.ω := ⟨hx.1, (EReal.coe_lt_coe_iff.2 hxy).trans_le hy.2⟩
  rcases hy.2.lt_or_eq with h1 | h1
  · exact h hxo ⟨hy.1, h1⟩ hxy
  · rw [virtualValue_top D h1.symm.le]
    exact (virtualValue_lt D hxo).trans hxy

/-- **p. 68** (Krishna): if the hazard rate is increasing, the problem is regular. It is enough that
the hazard rate is nondecreasing. -/
theorem regular_of_hazardRate {D : ValueDist} (h : MonotoneOn D.hazardRate (openSupport D.ω)) :
    Regular D := by
  intro x hx y hy hxy
  rw [virtualValue_eq_hazardRate, virtualValue_eq_hazardRate]
  have := one_div_le_one_div_of_le (D.hazardRate_pos hx) (h hx hy hxy.le)
  linarith

theorem uniformDist_virtualValue {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioc 0 w) :
    virtualValue (ValueDist.uniformDist w hw) x = 2 * x - w := by
  rcases hx.2.eq_or_lt with h | h
  · rw [virtualValue_top _ (by rw [h]; rfl), h]; ring
  · rw [virtualValue, ValueDist.uniformDist_F hw ⟨hx.1.le, hx.2⟩,
      ValueDist.uniformDist_f hw ⟨hx.1, h⟩]
    field_simp
    ring

theorem uniformDist_regular {w : ℝ} (hw : 0 < w) : Regular (ValueDist.uniformDist w hw) := by
  intro x hx y hy hxy
  have h : ∀ z ∈ openSupport (ValueDist.uniformDist w hw).ω, z ∈ Set.Ioc 0 w := fun z hz =>
    ⟨hz.1, by have := hz.2; exact (EReal.coe_lt_coe_iff.1 this).le⟩
  rw [uniformDist_virtualValue hw (h x hx), uniformDist_virtualValue hw (h y hy)]
  linarith

/-! ### The interchange of integrals on p. 67 -/

/-- **p. 67** (Krishna): `E[∫₀^X w(t) dt] = ∫₀^ω (1 - F(t)) w(t) dt = E[w(X) (1 - F(X)) / f(X)]`
for a bounded function `w`, by interchanging the order of integration. The integrals exist when the
mean of `X` is finite; `ω = ∞` is allowed. -/
theorem integral_primitive_law (D : ValueDist) (hD : Integrable (fun x => x) D.law) {w : ℝ → ℝ}
    {B : ℝ} (hw : AEStronglyMeasurable w (volume.restrict (openSupport D.ω)))
    (hB : ∀ t ∈ openSupport D.ω, |w t| ≤ B) :
    Integrable (fun x => ∫ t in (0 : ℝ)..x, w t) D.law ∧
      Integrable (fun x => w x * ((1 - D.F x) / D.f x)) D.law ∧
      ∫ x, (∫ t in (0 : ℝ)..x, w t) ∂D.law = ∫ x, w x * ((1 - D.F x) / D.f x) ∂D.law := by
  have := D.isProbabilityMeasure_law
  set S := openSupport D.ω with hS
  have hSm : MeasurableSet S := measurableSet_openSupport _
  have hB0 : 0 ≤ B := by
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    exact (abs_nonneg _).trans (hB c hc)
  let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p => w p.2
  have hGm : AEStronglyMeasurable G (D.law.prod (volume.restrict S)) :=
    hw.comp_snd.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hsub : ∀ x ∈ S, Set.Ioo 0 x ⊆ S := fun x hx t ht =>
    ⟨ht.1, (EReal.coe_lt_coe_iff.2 ht.2).trans hx.2⟩
  have hsec : ∀ x : ℝ, (fun t => G (x, t)) = (Set.Iio x).indicator w := fun x => by
    funext t
    by_cases h : t < x <;> simp [G, h]
  have hset : ∀ x ∈ S, S ∩ Set.Iio x = Set.Ioo 0 x := fun x hx => by
    ext t
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨hsub x hx h, h.2⟩⟩
  have hwi : ∀ x ∈ S, IntegrableOn w (Set.Ioo 0 x) := fun x hx =>
    Integrable.of_bound (hw.mono_set (hsub x hx)) B
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hB t (hsub x hx ht))
  have hval : ∀ x ∈ S, ∫ t in S, G (x, t) = ∫ t in (0 : ℝ)..x, w t := fun x hx => by
    rw [hsec, setIntegral_indicator measurableSet_Iio, hset x hx,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  have hGi : Integrable G (D.law.prod (volume.restrict S)) := by
    refine (integrable_prod_iff hGm).2 ⟨?_, ?_⟩
    · filter_upwards [D.ae_mem_openSupport] with x hx
      rw [hsec, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hset x hx]
      exact hwi x hx
    · refine Integrable.mono' (g := fun x => B * x) (hD.const_mul B)
        hGm.norm.integral_prod_right' ?_
      filter_upwards [D.ae_mem_openSupport] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
      have h1 : ∀ t, ‖G (x, t)‖ = (Set.Iio x).indicator (fun t => |w t|) t := fun t => by
        by_cases h : t < x <;> simp [G, h]
      simp only [h1]
      rw [setIntegral_indicator measurableSet_Iio, hset x hx]
      calc ∫ t in Set.Ioo 0 x, |w t| ≤ ∫ _ in Set.Ioo 0 x, B :=
            setIntegral_mono_on (hwi x hx).abs (by simp) measurableSet_Ioo
              fun t ht => hB t (hsub x hx ht)
        _ = B * x := by simp [hx.1.le, mul_comm]
  have hae : (fun x => ∫ t in S, G (x, t)) =ᵐ[D.law] fun x => ∫ t in (0 : ℝ)..x, w t :=
    D.ae_mem_openSupport.mono hval
  have hin : ∀ t ∈ S, ∫ x, G (x, t) ∂D.law = (w t * ((1 - D.F t) / D.f t)) * D.f t :=
    fun t ht => by
      have h1 : (fun x => G (x, t)) = (Set.Ioi t).indicator fun _ => w t := by
        funext x
        by_cases h : t < x <;> simp [G, h]
      rw [h1, integral_indicator_const _ measurableSet_Ioi, D.law_real_Ioi, smul_eq_mul]
      have := (D.f_pos_of_mem ht).ne'
      field_simp
  have h3 : IntegrableOn (fun t => (w t * ((1 - D.F t) / D.f t)) * D.f t) S :=
    (hGi.integral_prod_right).congr ((ae_restrict_mem hSm).mono hin)
  refine ⟨hGi.integral_prod_left.congr hae, ?_, ?_⟩
  · rw [D.integrable_law_iff]
    refine ((integrable_indicator_iff hSm).2 h3).congr ?_
    filter_upwards [D.f_ae_eq_indicator] with x hx
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h] at hx ⊢
      rw [hx, mul_zero]
  · rw [← integral_congr_ae hae, integral_integral_swap (f := fun x t => G (x, t)) hGi,
      D.integral_law_openSupport]
    exact setIntegral_congr_fun hSm hin

/-! ### (5.11) and the zero of the virtual valuation -/

theorem integrable_virtualValue (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    Integrable (virtualValue D) D.law := by
  have h := (integral_primitive_law D hD (w := fun _ => 1) (B := 1) aestronglyMeasurable_const
    (by simp)).2.1
  simp only [one_mul] at h
  exact hD.sub h

/-- **(5.11)** (Krishna, p. 68): `E[ψ(X)] = 0`, if the mean of `X` is finite. -/
theorem equation_5_11 (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∫ x, virtualValue D x ∂D.law = 0 := by
  obtain ⟨-, h2, h3⟩ := integral_primitive_law D hD (w := fun _ => 1) (B := 1)
    aestronglyMeasurable_const (by simp)
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h2 h3
  simp only [virtualValue]
  rw [integral_sub hD h2, ← h3, sub_self]

/-- The distribution function `F(x) = 1 - 1 / (1 + x)` on `[0, ∞)`. Its mean is infinite. -/
noncomputable def heavyDist : ValueDist :=
  ValueDist.ofCDF ⊤ (by simp) (fun x => 1 - (1 + x)⁻¹) (fun x => ((1 + x) ^ 2)⁻¹)
    (fun x hx => by
      have h1 : (1 + x : ℝ) ≠ 0 := by have := hx.1; positivity
      exact ((((hasDerivAt_id x).const_add 1).inv h1).const_sub 1).congr_deriv (by
        simp only [id_eq]; field_simp))
    (fun x hx => by have := hx.1; positivity)
    (fun x hx => by
      have h1 : (1 + x : ℝ) ≠ 0 := by have := hx.1; positivity
      exact ((continuousAt_const.add continuousAt_id).pow 2 |>.inv₀
        (pow_ne_zero 2 h1)).continuousWithinAt)
    (by
      have h : ContinuousAt (fun x : ℝ => 1 - (1 + x)⁻¹) 0 :=
        continuousAt_const.sub ((continuousAt_const.add continuousAt_id).inv₀ (by simp))
      simpa [ContinuousAt] using h.tendsto.mono_left nhdsWithin_le_nhds)
    (by
      rw [upperEnd_top]
      have h : Filter.Tendsto (fun x : ℝ => (1 + x)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
      simpa using h.const_sub 1)

/-- **(5.11)** (Krishna, p. 68) fails without a finite mean: for `F(x) = 1 - 1 / (1 + x)` on
`[0, ∞)` the virtual valuation is the constant `-1`. -/
theorem equation_5_11_printed_false :
    ∃ D : ValueDist, Integrable (virtualValue D) D.law ∧ ∫ x, virtualValue D x ∂D.law = -1 := by
  have h : ∀ᵐ x ∂heavyDist.law, virtualValue heavyDist x = -1 := by
    filter_upwards [heavyDist.ae_mem_openSupport] with x hx
    have h1 : heavyDist.F x = 1 - (1 + x)⁻¹ := ValueDist.ofCDF_F _ _ _ _ _ hx
    have h2 : heavyDist.f x = ((1 + x) ^ 2)⁻¹ := ValueDist.ofCDF_f _ _ _ _ _ hx
    have h3 : (1 + x : ℝ) ≠ 0 := by have := hx.1; positivity
    rw [virtualValue, h1, h2]
    field_simp
    ring
  have := heavyDist.isProbabilityMeasure_law
  refine ⟨heavyDist, (integrable_const (-1 : ℝ)).congr (h.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae h]
  simp

/-- The virtual valuation takes the value `0` in the interior of the support. This follows from
(5.11) and continuity, for finite and infinite `ω`. -/
theorem exists_virtualValue_eq_zero (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∃ r ∈ openSupport D.ω, virtualValue D r = 0 := by
  have := D.isProbabilityMeasure_law
  by_contra hn
  push Not at hn
  have hi := integrable_virtualValue D hD
  have hpre := (openSupport_convex D.ω).isPreconnected
  have hsign : (∀ x ∈ openSupport D.ω, 0 < virtualValue D x) ∨
      ∀ x ∈ openSupport D.ω, virtualValue D x < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩ := hc
    obtain ⟨r, hr, hr0⟩ := hpre.intermediate_value ha hb (virtualValue_continuousOn D) ⟨ha0, hb0⟩
    exact hn r hr hr0
  have hne : ∀ {g : ℝ → ℝ}, Integrable g D.law → (∀ x ∈ openSupport D.ω, 0 < g x) →
      ∫ x, g x ∂D.law ≠ 0 := fun {g} hg hpos h0 => by
    have h1 := (integral_eq_zero_iff_of_nonneg_ae
      (D.ae_mem_openSupport.mono fun x hx => (hpos x hx).le) hg).1 h0
    obtain ⟨x, hx1, hx2⟩ := (h1.and D.ae_mem_openSupport).exists
    exact (hpos x hx2).ne' hx1
  rcases hsign with h | h
  · exact hne hi h (equation_5_11 D hD)
  · refine hne hi.neg (fun x hx => neg_pos.2 (h x hx)) ?_
    exact (integral_neg _).trans (by rw [equation_5_11 D hD, neg_zero])

/-- **pp. 70-71** (Krishna): the reserve price `r* = ψ⁻¹(0)`. -/
noncomputable def reservePrice (D : ValueDist) : ℝ :=
  Classical.epsilon fun r => r ∈ openSupport D.ω ∧ virtualValue D r = 0

theorem reservePrice_spec (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    reservePrice D ∈ openSupport D.ω ∧ virtualValue D (reservePrice D) = 0 :=
  Classical.epsilon_spec (p := fun r => r ∈ openSupport D.ω ∧ virtualValue D r = 0)
    (exists_virtualValue_eq_zero D hD)

/-- In the regular case `ψ⁻¹(0)` is well defined. -/
theorem reservePrice_unique {D : ValueDist} (hD : Integrable (fun x => x) D.law) (hR : Regular D)
    {r : ℝ} (hr : r ∈ openSupport D.ω) (h0 : virtualValue D r = 0) : r = reservePrice D :=
  hR.injOn hr (reservePrice_spec D hD).1 (h0.trans (reservePrice_spec D hD).2.symm)

/-- In the regular case `ψ(x) ≥ 0` iff `x ≥ r*`. -/
theorem virtualValue_nonneg_iff {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (hR : Regular D) {x : ℝ} (hx : x ∈ posSupport D.ω) :
    0 ≤ virtualValue D x ↔ reservePrice D ≤ x := by
  have hr := reservePrice_spec D hD
  rw [← hr.2]
  exact hR.strictMonoOn.le_iff_le (openSupport_subset_posSupport _ hr.1) hx

/-- **p. 71** (Krishna): `ψ⁻¹(0)` is the reserve price of (2.12) on p. 23, which is given by
`r* - 1 / λ(r*) = 0`. -/
theorem equation_2_12_iff (D : ValueDist) (r : ℝ) :
    virtualValue D r = 0 ↔ r - 1 / D.hazardRate r = 0 := by
  rw [virtualValue_eq_hazardRate]

/-! ### Virtual valuations as marginal revenues -/

/-- **p. 71** (Krishna): facing one buyer, a seller who sells the quantity (probability) `q` at the
price `F⁻¹(1 - q)` has the revenue `q F⁻¹(1 - q)`. At the quantity `q = 1 - F(p)` that corresponds
to the price `p`, its derivative is the virtual valuation `ψ(p)`. -/
theorem claim_5_marginal_revenue (D : ValueDist) {p : ℝ} (hp : p ∈ openSupport D.ω) :
    D.quantile (1 - (1 - D.F p)) = p ∧
      HasDerivAt (fun q => D.quantile (1 - q) * q) (virtualValue D p) (1 - D.F p) := by
  have h1 : 1 - (1 - D.F p) = D.F p := by ring
  have h2 : D.quantile (1 - (1 - D.F p)) = p := by rw [h1, D.quantile_F hp]
  refine ⟨h2, ?_⟩
  have h3 := D.hasDerivAt_quantile (D.F_mem_Ioo hp)
  rw [← h1] at h3
  have h4 := (h3.comp (1 - D.F p) ((hasDerivAt_id (1 - D.F p)).const_sub 1)).mul
    (hasDerivAt_id (1 - D.F p))
  refine h4.congr_deriv ?_
  simp only [Function.comp, id_eq, h2, virtualValue]
  ring

/-- **p. 72** (Krishna): if `λ₁ ≤ λ₂`, then `F₁` stochastically dominates `F₂`, so that buyer `2` is
disadvantaged, and for the same value buyer `2` has the higher virtual valuation. -/
theorem claim_5_disadvantaged {D₁ D₂ : ValueDist} (hω : D₁.ω = D₂.ω)
    (h : D₁.HazardRateDominates D₂) :
    D₁.FirstOrderDominates D₂ ∧
      ∀ x ∈ openSupport D₁.ω, virtualValue D₁ x ≤ virtualValue D₂ x := by
  refine ⟨h.firstOrderDominates hω, fun x hx => ?_⟩
  rw [virtualValue_eq_hazardRate, virtualValue_eq_hazardRate]
  have := one_div_le_one_div_of_le (D₁.hazardRate_pos hx) (h x hx)
  linarith

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The expected revenue of an incentive compatible mechanism

Krishna, *Auction Theory*, §5.2.1 and the first part of §5.2.2 (pp. 67-69).

* `DirectMechanism.revenue`: the expected revenue `∑ E[m_i(X_i)]`; `revenue_eq_integral_sum` is its
  form as the expectation of the sum of the payments.
* `claim_5_expectedPayment`: `E[m_i(X_i)] = m_i(0) + E[ψ_i(X_i) q_i(X_i)]`, for `ω_i ≤ ∞`.
* `equation_5_9`, `equation_5_12`: the expected revenue in terms of `m_i(0)` and `Q`.
* `Admissible`: the constraints of the design problem; `revenue_le`: no incentive compatible and
  individually rational mechanism has a higher expected revenue than (5.16).

The means of the values are assumed to be finite; otherwise the integrals need not exist. The
allocation rule is assumed to be jointly measurable, which is needed for the integral in (5.9).
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The environment of §5.2 has finite means. -/
theorem ofDists_finiteMeans {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    (Env.ofDists D).FiniteMeans := hD

/-- Almost surely all values are positive possible values. -/
theorem ae_posSupport (D : ι → ValueDist) :
    ∀ᵐ x ∂(Env.ofDists D).prior, ∀ i, x i ∈ posSupport (D i).ω :=
  ae_all_iff.2 fun i => (Env.ofDists D).ae_prior (i := i) (p := fun t => t ∈ posSupport (D i).ω)
    ((D i).ae_mem_openSupport.mono fun _ hx => openSupport_subset_posSupport _ hx)

omit [Fintype ι] in
theorem isProfile_of_posSupport {D : ι → ValueDist} {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) : (Env.ofDists D).IsProfile x :=
  fun i => (mem_posSupport_iff.1 (hx i)).1

variable [DecidableEq ι]

namespace DirectMechanism

/-- **p. 67** (Krishna): the expected revenue of the seller, `E[R] = ∑ E[m_i(X_i)]`. -/
noncomputable def revenue (K : DirectMechanism ι) (E : Env ι) : ℝ := ∑ i, ∫ z, K.m E i z ∂(E.μ i)

/-- The allocation rule is a measurable function of the profile of values. -/
def IsMeasurable (K : DirectMechanism ι) (E : Env ι) : Prop :=
  ∀ i, AEStronglyMeasurable (fun x => K.Q x i) E.prior

/-- If the payments are integrable, the expected revenue is the expectation of the sum of the
payments. -/
theorem revenue_eq_integral_sum {K : DirectMechanism ι} {E : Env ι}
    (hM : ∀ i, Integrable (fun x => K.M x i) E.prior) :
    K.revenue E = ∫ x, ∑ i, K.M x i ∂E.prior := by
  rw [integral_finsetSum _ fun i _ => hM i]
  exact Finset.sum_congr rfl fun i _ => (E.integral_update i (hM i)).2.symm

end DirectMechanism

/-- Two mechanisms that agree almost surely after every report of every agent have the same expected
quantities. -/
theorem DirectMechanism.congr_ae {E : Env ι} {K K' : DirectMechanism ι}
    (h : ∀ i, ∀ z ∈ E.X i, ∀ᵐ y ∂E.prior,
      K.Q (Function.update y i z) i = K'.Q (Function.update y i z) i ∧
        K.M (Function.update y i z) i = K'.M (Function.update y i z) i) :
    (K.IsRegular E → K'.IsRegular E) ∧
      (∀ i, ∀ z ∈ E.X i, K.q E i z = K'.q E i z ∧ K.m E i z = K'.m E i z ∧
        ∀ x, K.interimPayoff E i x z = K'.interimPayoff E i x z) ∧
      K.revenue E = K'.revenue E := by
  have h2 : ∀ i, ∀ z ∈ E.X i, K.m E i z = K'.m E i z := fun i z hz =>
    integral_congr_ae ((h i z hz).mono fun y hy => hy.2)
  refine ⟨fun hK => ⟨fun i z hz => (hK.allocInt i z hz).congr ((h i z hz).mono fun y hy => hy.1),
    fun i z hz => (hK.payInt i z hz).congr ((h i z hz).mono fun y hy => hy.2)⟩,
    fun i z hz => ⟨integral_congr_ae ((h i z hz).mono fun y hy => hy.1), h2 i z hz, fun x =>
      integral_congr_ae ((h i z hz).mono fun y hy => ?_)⟩, ?_⟩
  · simp only [hy.1, hy.2]
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae ((E.carried i).mono (h2 i))

omit [DecidableEq ι] in
/-- In a feasible sale every agent's probability lies in `[0, 1]`. -/
theorem saleAlloc_le_one {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (i : ι) : a i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)).trans ha.2

variable {K : DirectMechanism ι} {E : Env ι}

theorem q_mem_Icc (hK : K.IsRegular E) (hF : K.FeasibleOn E (saleAlloc ι)) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : K.q E i z ∈ Set.Icc 0 1 := by
  have := E.isProbabilityMeasure_prior
  refine ⟨DirectMechanism.q_nonneg (fun x hx => (hF x hx).1 i) hz, ?_⟩
  calc K.q E i z ≤ ∫ _, (1 : ℝ) ∂E.prior := by
        refine integral_mono_ae (hK.allocInt i z hz) (integrable_const _) ?_
        filter_upwards [E.ae_isProfile_update hz] with y hy using saleAlloc_le_one (hF _ hy) i
    _ = 1 := by simp

variable {D : ι → ValueDist}

omit [Fintype ι] [DecidableEq ι] in
theorem ofDists_zero_mem (i : ι) : (0 : ℝ) ∈ (Env.ofDists D).X i := (Env.ofDists D).lo_mem i

/-- **p. 67** (Krishna): the expected payment of a buyer in an incentive compatible mechanism is
`E[m_i(X_i)] = m_i(0) + ∫ (x_i - (1 - F_i(x_i)) / f_i(x_i)) q_i(x_i) f_i(x_i) dx_i`. The support may
be unbounded; the mean of `X_i` has to be finite. -/
theorem claim_5_expectedPayment (hK : K.IsRegular (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (hIC : K.IsIC (Env.ofDists D)) (i : ι)
    (hD : Integrable (fun x => x) (D i).law) :
    Integrable (K.m (Env.ofDists D) i) (D i).law ∧
      Integrable (fun x => virtualValue (D i) x * K.q (Env.ofDists D) i x) (D i).law ∧
      ∫ x, K.m (Env.ofDists D) i x ∂(D i).law = K.m (Env.ofDists D) i 0 +
        ∫ x, virtualValue (D i) x * K.q (Env.ofDists D) i x ∂(D i).law := by
  have := (D i).isProbabilityMeasure_law
  set E := Env.ofDists D with hE
  have hsub : openSupport (D i).ω ⊆ E.X i := openSupport_subset_closedSupport _
  have hmono : MonotoneOn (K.q E i) (openSupport (D i).ω) := (hIC.monotoneOn_q hK i).mono hsub
  have hbd : ∀ t ∈ openSupport (D i).ω, |K.q E i t| ≤ 1 := fun t ht => by
    have := q_mem_Icc hK hF (hsub ht)
    rw [abs_of_nonneg this.1]; exact this.2
  have hm : ∀ μ : Measure ℝ, AEMeasurable (K.q E i) (μ.restrict (openSupport (D i).ω)) := fun μ =>
    aemeasurable_restrict_of_monotoneOn (measurableSet_openSupport _) hmono
  have hql : AEStronglyMeasurable (K.q E i) (D i).law := by
    have := hm (D i).law
    rw [Measure.restrict_eq_self_of_ae_mem (D i).ae_mem_openSupport] at this
    exact this.aestronglyMeasurable
  have hqb : ∀ᵐ x ∂(D i).law, ‖K.q E i x‖ ≤ 1 := (D i).ae_mem_openSupport.mono hbd
  obtain ⟨h1, h2, h3⟩ := integral_primitive_law (D i) hD (hm volume).aestronglyMeasurable hbd
  have h4 : Integrable (fun x => K.q E i x * x) (D i).law := hD.bdd_mul hql hqb
  have hform : ∀ᵐ x ∂(D i).law, K.m E i x =
      K.m E i 0 + K.q E i x * x - ∫ t in (0 : ℝ)..x, K.q E i t :=
    (D i).ae_mem_openSupport.mono fun x hx =>
      DirectMechanism.equation_5_8 hK hIC (i := i) rfl (hsub hx)
  have h5 : Integrable (fun x => K.m E i 0 + K.q E i x * x) (D i).law :=
    (integrable_const _).add h4
  have h6 : (fun x => virtualValue (D i) x * K.q E i x) =
      fun x => K.q E i x * x - K.q E i x * ((1 - (D i).F x) / (D i).f x) := by
    funext x; rw [virtualValue]; ring
  refine ⟨(h5.sub h1).congr (hform.mono fun x hx => hx.symm), h6 ▸ h4.sub h2, ?_⟩
  rw [integral_congr_ae hform, integral_sub h5 h1, integral_add (integrable_const _) h4, h6,
    integral_sub h4 h2, h3]
  simp only [integral_const, probReal_univ, one_smul]
  ring

omit [DecidableEq ι] in
/-- `ψ_i(x_i) Q_i(x)` is integrable. -/
theorem integrable_virtualValue_mul (hmeas : K.IsMeasurable (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (i : ι)
    (hD : Integrable (fun x => x) (D i).law) :
    Integrable (fun x : ι → ℝ => virtualValue (D i) (x i) * K.Q x i) (Env.ofDists D).prior := by
  have := (Env.ofDists D).prob
  have h1 : Integrable (fun x : ι → ℝ => virtualValue (D i) (x i)) (Env.ofDists D).prior :=
    (measurePreserving_eval (Env.ofDists D).μ i).integrable_comp_of_integrable
      (integrable_virtualValue (D i) hD)
  refine h1.mul_bdd (c := 1) (hmeas i) ?_
  filter_upwards [(Env.ofDists D).ae_isProfile] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg ((hF x hx).1 i)]
  exact saleAlloc_le_one (hF x hx) i

/-- **(5.9)** (Krishna, pp. 67-68): the expected revenue of an incentive compatible mechanism is
`∑ m_i(0) + ∑ E[(X_i - (1 - F_i(X_i)) / f_i(X_i)) Q_i(X)]`. -/
theorem equation_5_9 (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hK : K.IsRegular (Env.ofDists D)) (hmeas : K.IsMeasurable (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (hIC : K.IsIC (Env.ofDists D)) :
    K.revenue (Env.ofDists D) = ∑ i, K.m (Env.ofDists D) i 0 +
      ∑ i, ∫ x, (x i - (1 - (D i).F (x i)) / (D i).f (x i)) * K.Q x i
        ∂(Env.ofDists D).prior := by
  rw [DirectMechanism.revenue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (claim_5_expectedPayment hK hF hIC i (hD i)).2.2.trans ?_
  congr 1
  refine Eq.trans ?_ ((Env.ofDists D).integral_update i
    (integrable_virtualValue_mul hmeas hF i (hD i))).2.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.update_self, integral_const_mul]
  rfl

/-- **(5.12)** (Krishna, p. 68): the expected revenue in terms of the virtual valuations,
`∑ m_i(0) + E[∑ ψ_i(X_i) Q_i(X)]`. -/
theorem equation_5_12 (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hK : K.IsRegular (Env.ofDists D)) (hmeas : K.IsMeasurable (Env.ofDists D))
    (hF : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)) (hIC : K.IsIC (Env.ofDists D)) :
    K.revenue (Env.ofDists D) = ∑ i, K.m (Env.ofDists D) i 0 +
      ∫ x, ∑ i, virtualValue (D i) (x i) * K.Q x i ∂(Env.ofDists D).prior := by
  rw [equation_5_9 hD hK hmeas hF hIC,
    integral_finsetSum _ fun i _ => integrable_virtualValue_mul hmeas hF i (hD i)]
  rfl

/-! ### The upper bound -/

omit [DecidableEq ι] in
/-- **(5.16)** (Krishna, p. 69): `max {ψ₁(x₁), …, ψ_N(x_N), 0}`. -/
noncomputable def maxVirtual (D : ι → ValueDist) (x : ι → ℝ) : ℝ :=
  max 0 (orderStat 1 fun i => virtualValue (D i) (x i))

omit [DecidableEq ι] in
theorem maxVirtual_nonneg (D : ι → ValueDist) (x : ι → ℝ) : 0 ≤ maxVirtual D x := le_max_left _ _

omit [DecidableEq ι] in
theorem le_maxVirtual (D : ι → ValueDist) (x : ι → ℝ) (i : ι) :
    virtualValue (D i) (x i) ≤ maxVirtual D x :=
  (le_orderStat_one (fun i => virtualValue (D i) (x i)) i).trans (le_max_right _ _)

omit [DecidableEq ι] in
/-- `maxVirtual` is the least upper bound of `0` and the virtual valuations. -/
theorem maxVirtual_le {D : ι → ValueDist} {x : ι → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ i, virtualValue (D i) (x i) ≤ c) : maxVirtual D x ≤ c := by
  refine max_le h0 ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [orderStat]; simp [h0]
  · exact (orderStat_one_le_iff _ _).2 h

omit [DecidableEq ι] in
theorem integrable_maxVirtual (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    Integrable (maxVirtual D) (Env.ofDists D).prior := by
  have := (Env.ofDists D).prob
  have h : ∀ i, Integrable (fun x : ι → ℝ => virtualValue (D i) (x i)) (Env.ofDists D).prior :=
    fun i => (measurePreserving_eval (Env.ofDists D).μ i).integrable_comp_of_integrable
      (integrable_virtualValue (D i) (hD i))
  have hm : AEMeasurable (fun x : ι → ℝ => fun i => virtualValue (D i) (x i))
      (Env.ofDists D).prior := .of_eval fun i => (h i).aemeasurable
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (h i).abs)
    (aemeasurable_const.max ((measurable_orderStat 1).comp_aemeasurable hm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (maxVirtual_nonneg D x)]
  exact maxVirtual_le (Finset.sum_nonneg fun i _ => abs_nonneg _) fun i =>
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |virtualValue (D i) (x i)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))

omit [DecidableEq ι] in
/-- **p. 68** (Krishna): the expression (5.13), `∑ ψ_i(x_i) Q_i(x)`, is at most
`max {ψ₁(x₁), …, ψ_N(x_N), 0}` for every feasible allocation. -/
theorem equation_5_13_le (D : ι → ValueDist) (x : ι → ℝ) {a : ι → ℝ} (ha : a ∈ saleAlloc ι) :
    ∑ i, virtualValue (D i) (x i) * a i ≤ maxVirtual D x :=
  calc ∑ i, virtualValue (D i) (x i) * a i ≤ ∑ i, maxVirtual D x * a i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_maxVirtual D x i) (ha.1 i)
    _ = maxVirtual D x * ∑ i, a i := by rw [Finset.mul_sum]
    _ ≤ maxVirtual D x := mul_le_of_le_one_right (maxVirtual_nonneg D x) ha.2

/-- **p. 68** (Krishna): the constraints of the design problem. The direct mechanism sells one
object, its expected payments exist, and it is incentive compatible and individually rational. -/
structure Admissible (D : ι → ValueDist) (K : DirectMechanism ι) : Prop where
  regular : K.IsRegular (Env.ofDists D)
  measurable : K.IsMeasurable (Env.ofDists D)
  feasible : K.FeasibleOn (Env.ofDists D) (saleAlloc ι)
  ic : K.IsIC (Env.ofDists D)
  ir : K.IsIR (Env.ofDists D)

/-- **p. 67** (Krishna): an optimal mechanism maximises the expected revenue among all incentive
compatible and individually rational mechanisms. -/
structure IsOptimal (D : ι → ValueDist) (K : DirectMechanism ι) : Prop where
  admissible : Admissible D K
  revenue_le : ∀ K', Admissible D K' → K'.revenue (Env.ofDists D) ≤ K.revenue (Env.ofDists D)

/-- Individual rationality says that `m_i(0) ≤ 0`. -/
theorem Admissible.m_zero_le (h : Admissible D K) (i : ι) : K.m (Env.ofDists D) i 0 ≤ 0 :=
  (DirectMechanism.claim_5_ir_iff_m h.regular h.ic (fun _ => rfl)
    fun x hx => (h.feasible x hx).1).2.1 h.ir i

/-- **p. 69** (Krishna): (5.16) is an upper bound for the expected revenue of every incentive
compatible and individually rational mechanism. Regularity of the design problem is not needed. -/
theorem revenue_le (hD : ∀ i, Integrable (fun x => x) (D i).law) (h : Admissible D K) :
    K.revenue (Env.ofDists D) ≤ ∫ x, maxVirtual D x ∂(Env.ofDists D).prior := by
  rw [equation_5_12 hD h.regular h.measurable h.feasible h.ic]
  have h1 : ∑ i, K.m (Env.ofDists D) i 0 ≤ 0 := Finset.sum_nonpos fun i _ => h.m_zero_le i
  have h2 : ∫ x, ∑ i, virtualValue (D i) (x i) * K.Q x i ∂(Env.ofDists D).prior ≤
      ∫ x, maxVirtual D x ∂(Env.ofDists D).prior := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ =>
      integrable_virtualValue_mul h.measurable h.feasible i (hD i)) (integrable_maxVirtual hD) ?_
    filter_upwards [(Env.ofDists D).ae_isProfile] with x hx
      using equation_5_13_le D x (h.feasible x hx)
  linarith

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payments that make a monotone allocation rule incentive compatible

Krishna, *Auction Theory*, (5.15) and the two claims below it (p. 69).

For an allocation rule `Q` with values in `[0, 1]` such that `Q_i(·, x_{-i})` is nondecreasing for
almost all `x_{-i}`, the payments (5.15), `M_i(x) = Q_i(x) x_i - ∫ Q_i(z, x_{-i}) dz` with the
integral over `[α_i, x_i]`, define an incentive compatible and individually rational mechanism, in
which the lowest type has the payoff `0`. This is proved in the general environment `Env`, so that
the values may be negative and unbounded above.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [DecidableEq ι]

/-- **(5.15)** (Krishna, p. 69): the allocation rule `Q` with the payments
`M_i(x) = Q_i(x) x_i - ∫ Q_i(z, x_{-i}) dz`, the integral being over `[α_i, x_i]`. -/
noncomputable def envelopeMechanism (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  Q := Q
  M x i := Q x i * x i - ∫ t in (E.lo i)..(x i), Q (Function.update x i t) i

/-- An allocation rule with values in `[0, 1]` that is nondecreasing in the own value of each agent,
for almost all values of the others. -/
structure IsMonotoneRule [Fintype ι] (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : Prop where
  meas : ∀ i, Measurable fun x => Q x i
  mem_Icc : ∀ x, E.IsProfile x → ∀ i, Q x i ∈ Set.Icc 0 1
  mono : ∀ i, ∀ᵐ y ∂E.prior, MonotoneOn (fun t => Q (Function.update y i t) i) (E.X i)

variable {E : Env ι} {Q : (ι → ℝ) → ι → ℝ}

theorem envelopeMechanism_M_update (i : ι) (y : ι → ℝ) (z : ℝ) :
    (envelopeMechanism E Q).M (Function.update y i z) i = Q (Function.update y i z) i * z -
      ∫ t in (E.lo i)..z, Q (Function.update y i t) i := by
  simp only [envelopeMechanism, Function.update_self, Function.update_idem]

variable [Fintype ι]

/-- The integral in (5.15) is a bounded measurable function of the others' values. -/
theorem IsMonotoneRule.integrable_primitive (h : IsMonotoneRule E Q) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) :
    Integrable (fun y => ∫ t in (E.lo i)..z, Q (Function.update y i t) i) E.prior := by
  have := E.isProbabilityMeasure_prior
  have hlo := E.lo_le hz
  have hm : Measurable fun p : (ι → ℝ) × ℝ => Q (Function.update p.1 i p.2) i :=
    (h.meas i).comp measurable_update'
  refine Integrable.of_bound (C := z - E.lo i) ?_ ?_
  · simp only [intervalIntegral.integral_of_le hlo]
    exact (hm.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Ioc (E.lo i) z))).aestronglyMeasurable
  · filter_upwards [E.ae_isProfile] with y hy
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht => ?_).trans
      (by rw [one_mul, abs_of_nonneg (sub_nonneg.2 hlo)])
    rw [Set.uIoc_of_le hlo] at ht
    have := h.mem_Icc _ (Env.isProfile_update hy
      (E.Icc_subset (E.lo_mem i) hz (Set.Ioc_subset_Icc_self ht))) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2

theorem IsMonotoneRule.integrable_section (h : IsMonotoneRule E Q) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : Integrable (fun y => Q (Function.update y i z) i) E.prior := by
  have := E.isProbabilityMeasure_prior
  refine Integrable.of_bound (C := 1)
    ((h.meas i).comp (measurable_update_left)).aestronglyMeasurable ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy
  have := h.mem_Icc _ hy i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

theorem envelopeMechanism_isRegular (h : IsMonotoneRule E Q) :
    (envelopeMechanism E Q).IsRegular E := by
  refine ⟨fun i z hz => h.integrable_section hz, fun i z hz => ?_⟩
  simp only [envelopeMechanism_M_update]
  exact ((h.integrable_section hz).mul_const z).sub (h.integrable_primitive hz)

omit [Fintype ι] in
/-- With the payments (5.15), the truth is optimal against almost all values of the others: the
mechanism is incentive compatible even if the agent knows the others' values. -/
theorem envelopeMechanism_exPost {i : ι} {y : ι → ℝ}
    (hy : MonotoneOn (fun t => Q (Function.update y i t) i) (E.X i)) {x z : ℝ} (hx : x ∈ E.X i)
    (hz : z ∈ E.X i) :
    Q (Function.update y i z) i * x - (envelopeMechanism E Q).M (Function.update y i z) i ≤
      Q (Function.update y i x) i * x - (envelopeMechanism E Q).M (Function.update y i x) i := by
  rw [envelopeMechanism_M_update, envelopeMechanism_M_update]
  have hint : ∀ {a b : ℝ}, a ∈ E.X i → b ∈ E.X i →
      IntervalIntegrable (fun t => Q (Function.update y i t) i) volume a b := fun ha hb =>
    (hy.mono (E.uIcc_subset ha hb)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint (E.lo_mem i) hz) (hint hz hx)
  have key : Q (Function.update y i z) i * (x - z) ≤
      ∫ t in z..x, Q (Function.update y i t) i := by
    rcases le_total z x with hzx | hxz
    · have := intervalIntegral.integral_mono_on hzx (intervalIntegrable_const (μ := volume)
        (c := Q (Function.update y i z) i)) (hint hz hx)
        fun t ht => hy hz (E.Icc_subset hz hx ht) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on hxz (hint hx hz)
        (intervalIntegrable_const (μ := volume) (c := Q (Function.update y i z) i))
        fun t ht => hy (E.Icc_subset hx hz ht) hz ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      linarith
  linarith

/-- **p. 69** (Krishna): the mechanism with the payments (5.15) is incentive compatible. -/
theorem envelopeMechanism_isIC (h : IsMonotoneRule E Q) : (envelopeMechanism E Q).IsIC E := by
  intro i x hx z hz
  have hreg := envelopeMechanism_isRegular h
  refine integral_mono_ae (((hreg.allocInt i z hz).mul_const x).sub (hreg.payInt i z hz))
    (((hreg.allocInt i x hx).mul_const x).sub (hreg.payInt i x hx)) ?_
  filter_upwards [h.mono i] with y hy using envelopeMechanism_exPost hy hx hz

/-- With the payments (5.15) the payoff is `E[∫ Q_i(t, X_{-i}) dt]`, the inner integral being over
`[α_i, x]`. -/
theorem envelopeMechanism_payoff (i : ι) (x : ℝ) :
    (envelopeMechanism E Q).payoff E i x =
      ∫ y, (∫ t in (E.lo i)..x, Q (Function.update y i t) i) ∂E.prior := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [envelopeMechanism_M_update]
  simp only [envelopeMechanism]
  ring

/-- With the payments (5.15) the lowest type has the payoff `0`. -/
theorem envelopeMechanism_payoff_lo (i : ι) : (envelopeMechanism E Q).payoff E i (E.lo i) = 0 := by
  rw [envelopeMechanism_payoff]
  simp

/-- **p. 69** (Krishna): `M_i(0, x_{-i}) = 0` and so `m_i(0) = 0`, if the values start at `0`. -/
theorem envelopeMechanism_m_zero {i : ι} (h0 : E.lo i = 0) :
    (∀ y, (envelopeMechanism E Q).M (Function.update y i 0) i = 0) ∧
      (envelopeMechanism E Q).m E i 0 = 0 := by
  have h : ∀ y, (envelopeMechanism E Q).M (Function.update y i 0) i = 0 := fun y => by
    rw [envelopeMechanism_M_update, h0]; simp
  exact ⟨h, by simp only [DirectMechanism.m, h, integral_zero]⟩

/-- **p. 69** (Krishna): the mechanism with the payments (5.15) is individually rational. -/
theorem envelopeMechanism_isIR (h : IsMonotoneRule E Q) : (envelopeMechanism E Q).IsIR E := by
  rw [DirectMechanism.claim_5_ir_iff (envelopeMechanism_isRegular h) (envelopeMechanism_isIC h)
    fun x hx i => (h.mem_Icc x hx i).1]
  exact fun i => (envelopeMechanism_payoff_lo i).ge

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The optimal mechanism

Krishna, *Auction Theory*, §5.2.2 (pp. 68-70).

* `IsOptimalAllocation`: the allocation rule (5.14). Ties between maximal virtual valuations may be
  broken in any measurable way.
* `threshold D x i`: the book's `y_i(x_{-i})`, the smallest value with which buyer `i` wins against
  `x_{-i}`; `equation_5_14_threshold`, `claim_5_integral`, `claim_5_payment`.
* `IsMyerson D K`: the mechanism of Proposition 5.3. `proposition_5_3`: it is optimal among all
  incentive compatible and individually rational direct mechanisms, and its expected revenue is
  (5.16). `proposition_5_3_mechanisms`: it is optimal among all equilibria of all mechanisms.
* `virtualAuction D`: a concrete optimal mechanism with uniform tie-breaking.
* `isOptimal_iff`: a characterisation of all optimal mechanisms.

At the value `0` the virtual valuation is not determined, because the density there is arbitrary.
The convention is that a buyer with the value `0` neither gets the object nor pays.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι]

/-- **(5.14)** (Krishna, p. 69): the allocation rule of the optimal mechanism. A buyer gets the
object with positive probability only if his virtual valuation is maximal and nonnegative, and the
object is sold if some virtual valuation is positive. (The second condition is implicit in the
text.) Nothing is required about the way in which ties are broken. -/
structure IsOptimalAllocation (D : ι → ValueDist) (Q : (ι → ℝ) → ι → ℝ) : Prop where
  meas : ∀ i, Measurable fun x => Q x i
  feasible : ∀ x, (Env.ofDists D).IsProfile x → Q x ∈ saleAlloc ι
  win : ∀ x, (∀ i, x i ∈ posSupport (D i).ω) → ∀ i, 0 < Q x i →
    0 ≤ virtualValue (D i) (x i) ∧
      ∀ j, virtualValue (D j) (x j) ≤ virtualValue (D i) (x i)
  sold : ∀ x, (∀ i, x i ∈ posSupport (D i).ω) → (∃ i, 0 < virtualValue (D i) (x i)) →
    ∑ i, Q x i = 1
  zero : ∀ x, (Env.ofDists D).IsProfile x → ∀ i, x i = 0 → Q x i = 0

variable {D : ι → ValueDist} {Q : (ι → ℝ) → ι → ℝ}

/-- **p. 69** (Krishna): the rule (5.14) maximises the expression (5.13) at every point. -/
theorem IsOptimalAllocation.sum_eq (hQ : IsOptimalAllocation D Q) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) :
    ∑ i, virtualValue (D i) (x i) * Q x i = maxVirtual D x := by
  have hf := hQ.feasible x (isProfile_of_posSupport hx)
  have h1 : ∀ i, virtualValue (D i) (x i) * Q x i = maxVirtual D x * Q x i := fun i => by
    rcases (hf.1 i).eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    · obtain ⟨h0, hj⟩ := hQ.win x hx i h
      rw [le_antisymm (maxVirtual_le h0 hj) (le_maxVirtual D x i)]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  by_cases h : ∃ i, 0 < virtualValue (D i) (x i)
  · rw [hQ.sold x hx h, mul_one]
  · push Not at h
    rw [le_antisymm (maxVirtual_le le_rfl h) (maxVirtual_nonneg D x), zero_mul]

/-! ### Another form of the revenue bound -/

variable [DecidableEq ι]

/-- An admissible mechanism with the allocation rule (5.14) and `m_i(0) = 0` has the expected
revenue (5.16). -/
theorem revenue_eq_of_allocation {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hK : Admissible D K)
    (hQ : IsOptimalAllocation D K.Q) (h0 : ∀ i, K.m (Env.ofDists D) i 0 = 0) :
    K.revenue (Env.ofDists D) = ∫ x, maxVirtual D x ∂(Env.ofDists D).prior := by
  rw [equation_5_12 hD hK.regular hK.measurable hK.feasible hK.ic,
    Finset.sum_eq_zero fun i _ => h0 i, zero_add]
  exact integral_congr_ae ((ae_posSupport D).mono fun x hx => hQ.sum_eq hx)

theorem isOptimal_of_allocation {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hK : Admissible D K)
    (hQ : IsOptimalAllocation D K.Q) (h0 : ∀ i, K.m (Env.ofDists D) i 0 = 0) : IsOptimal D K :=
  ⟨hK, fun K' hK' => by
    rw [revenue_eq_of_allocation hD hK hQ h0]
    exact revenue_le hD hK'⟩

/-! ### Monotonicity -/

omit [Fintype ι] in
theorem posSupport_update {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport (D i).ω) {i : ι} {z : ℝ}
    (hz : z ∈ posSupport (D i).ω) (j : ι) : Function.update x i z j ∈ posSupport (D j).ω := by
  by_cases h : j = i
  · subst h; simpa using hz
  · simpa [h] using hx j

omit [DecidableEq ι] in
/-- If buyer `i`'s virtual valuation is positive and larger than all the others, buyer `i` gets the
object. -/
theorem IsOptimalAllocation.eq_one (hQ : IsOptimalAllocation D Q) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) {i : ι} (h0 : 0 < virtualValue (D i) (x i))
    (h : ∀ j, j ≠ i → virtualValue (D j) (x j) < virtualValue (D i) (x i)) : Q x i = 1 := by
  have hf := hQ.feasible x (isProfile_of_posSupport hx)
  rw [← hQ.sold x hx ⟨i, h0⟩]
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).symm
  by_contra hne
  exact absurd ((hQ.win x hx j (lt_of_le_of_ne (hf.1 j) (Ne.symm hne))).2 i) (not_le.2 (h j hj))

/-- **p. 69** (Krishna): in the regular case `Q_i(z_i, x_{-i}) ≤ Q_i(x_i, x_{-i})` for
`z_i < x_i`. -/
theorem IsOptimalAllocation.isMonotoneRule (hQ : IsOptimalAllocation D Q)
    (hR : ∀ i, Regular (D i)) : IsMonotoneRule (Env.ofDists D) Q := by
  refine ⟨hQ.meas, fun x hx i => ⟨(hQ.feasible x hx).1 i, saleAlloc_le_one (hQ.feasible x hx) i⟩,
    fun i => ?_⟩
  filter_upwards [ae_posSupport D] with y hy
  intro z hz x hx hzx
  have hf : ∀ {t}, t ∈ (Env.ofDists D).X i → Q (Function.update y i t) ∈ saleAlloc ι :=
    fun ht => hQ.feasible _ (Env.isProfile_update (isProfile_of_posSupport hy) ht)
  change Q _ i ≤ Q _ i
  rcases hzx.eq_or_lt with h | hlt
  · rw [h]
  rcases ((hf hz).1 i).eq_or_lt with h | h
  · rw [← h]; exact (hf hx).1 i
  have hz0 : z ∈ posSupport (D i).ω := by
    refine mem_posSupport_iff.2 ⟨hz, lt_of_le_of_ne hz.1 fun h0 => h.ne' ?_⟩
    exact hQ.zero _ (Env.isProfile_update (isProfile_of_posSupport hy) hz) i (by simp [← h0])
  have hx0 : x ∈ posSupport (D i).ω := ⟨hz0.1.trans hlt, hx.2⟩
  have hw := hQ.win _ (posSupport_update hy hz0) i h
  have hψ := (hR i).strictMonoOn hz0 hx0 hlt
  simp only [Function.update_self] at hw
  rw [hQ.eq_one (posSupport_update hy hx0) (by simpa using hw.1.trans_lt hψ) fun j hj => ?_]
  · exact saleAlloc_le_one (hf hz) i
  · have := hw.2 j
    simp only [Function.update_of_ne hj, Function.update_self] at this ⊢
    exact this.trans_lt hψ

/-! ### The smallest winning value -/

omit [Fintype ι] [DecidableEq ι] in
/-- The values with which buyer `i` can win against the others' values `x_{-i}`. -/
def winSet (D : ι → ValueDist) (x : ι → ℝ) (i : ι) : Set ℝ :=
  {z | z ∈ posSupport (D i).ω ∧ 0 ≤ virtualValue (D i) z ∧
    ∀ j, j ≠ i → virtualValue (D j) (x j) ≤ virtualValue (D i) z}

omit [Fintype ι] [DecidableEq ι] in
/-- **p. 69** (Krishna): `y_i(x_{-i}) = inf {z_i : ψ_i(z_i) ≥ 0 and ψ_i(z_i) ≥ ψ_j(x_j) for all
j ≠ i}`. If no value wins, the set is empty and the number has no meaning; statements about
`threshold` assume that some value wins. -/
noncomputable def threshold (D : ι → ValueDist) (x : ι → ℝ) (i : ι) : ℝ := sInf (winSet D x i)

omit [Fintype ι] in
theorem winSet_update (x : ι → ℝ) (i : ι) (z : ℝ) :
    winSet D (Function.update x i z) i = winSet D x i := by
  ext t
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [Function.update_of_ne hj]

omit [Fintype ι] [DecidableEq ι] in
theorem winSet_bddBelow (x : ι → ℝ) (i : ι) : BddBelow (winSet D x i) := ⟨0, fun _ hz => hz.1.1.le⟩

omit [Fintype ι] [DecidableEq ι] in
theorem threshold_le {x : ι → ℝ} {i : ι} {z : ℝ} (hz : z ∈ winSet D x i) :
    threshold D x i ≤ z := csInf_le (winSet_bddBelow x i) hz

omit [Fintype ι] [DecidableEq ι] in
theorem threshold_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ threshold D x i :=
  Real.sInf_nonneg fun _ hz => hz.1.1.le

/-- **p. 69** (Krishna): in terms of `y_i`, the rule (5.14) is `Q_i(z_i, x_{-i}) = 1` if
`z_i > y_i(x_{-i})` and `Q_i(z_i, x_{-i}) = 0` if `z_i < y_i(x_{-i})`. If no value of buyer `i` wins
against `x_{-i}`, then `Q_i(z_i, x_{-i}) = 0` for all `z_i`. -/
theorem equation_5_14_threshold (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i))
    {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport (D i).ω) (i : ι) {z : ℝ}
    (hz : z ∈ posSupport (D i).ω) :
    ((winSet D x i).Nonempty → threshold D x i < z → Q (Function.update x i z) i = 1) ∧
      (z < threshold D x i → Q (Function.update x i z) i = 0) ∧
      (¬ (winSet D x i).Nonempty → Q (Function.update x i z) i = 0) := by
  have hlose : z ∉ winSet D x i → Q (Function.update x i z) i = 0 := fun h => by
    by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport (posSupport_update hx hz))).1 i
    have := hQ.win _ (posSupport_update hx hz) i (lt_of_le_of_ne h0 (Ne.symm hne))
    refine h ⟨hz, by simpa using this.1, fun j hj => ?_⟩
    simpa [Function.update_of_ne hj] using this.2 j
  refine ⟨fun hne hlt => ?_, fun hlt => hlose fun h => ?_, fun hne => hlose fun h => hne ⟨z, h⟩⟩
  · obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hne hlt
    have hψ := (hR i).strictMonoOn ht.1 hz htz
    refine hQ.eq_one (posSupport_update hx hz) (by simpa using ht.2.1.trans_lt hψ) fun j hj => ?_
    simpa [Function.update_of_ne hj] using (ht.2.2 j hj).trans_lt hψ
  · exact absurd (threshold_le h) (not_le.2 hlt)

/-- **p. 69** (Krishna): `∫ Q_i(z, x_{-i}) dz` over `[0, x_i]` is `x_i - y_i(x_{-i})` if `x_i` wins
or ties, and `0` otherwise. -/
theorem claim_5_integral (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i)) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) (i : ι) :
    (x i ∈ winSet D x i →
      ∫ t in (0 : ℝ)..(x i), Q (Function.update x i t) i = x i - threshold D x i) ∧
    (x i ∉ winSet D x i → ∫ t in (0 : ℝ)..(x i), Q (Function.update x i t) i = 0) := by
  have hpos : ∀ {t}, 0 < t → t ≤ x i → t ∈ posSupport (D i).ω := fun h0 h1 =>
    ⟨h0, (EReal.coe_le_coe_iff.2 h1).trans (hx i).2⟩
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h0 := threshold_nonneg (D := D) x i
    have h1 := threshold_le hw
    have ha : ∫ t in (0 : ℝ)..(threshold D x i), Q (Function.update x i t) i = 0 := by
      rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        (equation_5_14_threshold hQ hR hx i (hpos ht.1 (ht.2.le.trans h1))).2.1 ht.2
    have hb : ∫ t in (threshold D x i)..(x i), Q (Function.update x i t) i =
        x i - threshold D x i := by
      have : ∫ t in (threshold D x i)..(x i), Q (Function.update x i t) i =
          ∫ _ in (threshold D x i)..(x i), (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
        rw [Set.uIoc_of_le h1] at ht
        exact (equation_5_14_threshold hQ hR hx i (hpos (h0.trans_lt ht.1) ht.2)).1 ⟨_, hw⟩ ht.1
      rw [this]; simp
    have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ x i →
        IntervalIntegrable (fun t => Q (Function.update x i t) i) volume a b := fun h0 h1 h2 => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
      refine Integrable.of_bound (C := 1)
        ((hQ.meas i).comp (measurable_update x)).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      have := hQ.feasible _ (isProfile_of_posSupport
        (posSupport_update hx (hpos (h0.trans_lt ht.1) (ht.2.trans h2))))
      rw [Real.norm_eq_abs, abs_of_nonneg (this.1 i)]
      exact saleAlloc_le_one this i
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl h0 h1)
      (hint h0 h1 le_rfl), ha, hb, zero_add]
  · rw [intervalIntegral.integral_of_le (hx i).1.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have htp := hpos ht.1 ht.2
    have hnot : t ∉ winSet D x i := fun h => hw ⟨hx i, by
      rcases ht.2.eq_or_lt with h' | h'
      · rw [← h']; exact h.2
      · have hψ := (hR i).strictMonoOn htp (hx i) h'
        exact ⟨h.2.1.trans hψ.le, fun j hj => (h.2.2 j hj).trans hψ.le⟩⟩
    by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport (posSupport_update hx htp))).1 i
    have := hQ.win _ (posSupport_update hx htp) i (lt_of_le_of_ne h0 (Ne.symm hne))
    refine hnot ⟨htp, by simpa using this.1, fun j hj => ?_⟩
    simpa [Function.update_of_ne hj] using this.2 j

/-- **p. 70** (Krishna): the payment (5.15) is `y_i(x_{-i})` times the probability of getting the
object; only the winner pays, and he pays the smallest value that would win. -/
theorem claim_5_payment (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i)) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) (i : ι) :
    (envelopeMechanism (Env.ofDists D) Q).M x i = Q x i * threshold D x i := by
  have h := claim_5_integral hQ hR hx i
  have hthr := equation_5_14_threshold hQ hR hx i (hx i)
  rw [Function.update_eq_self] at hthr
  change Q x i * x i - ∫ t in (0 : ℝ)..(x i), Q (Function.update x i t) i = _
  by_cases hw : x i ∈ winSet D x i
  · rw [h.1 hw]
    rcases (threshold_le hw).eq_or_lt with h1 | h1
    · rw [h1]; ring
    · rw [hthr.1 ⟨_, hw⟩ h1]; ring
  · rw [h.2 hw]
    have : Q x i = 0 := by
      by_contra hne
      have h0 := (hQ.feasible _ (isProfile_of_posSupport hx)).1 i
      have := hQ.win _ hx i (lt_of_le_of_ne h0 (Ne.symm hne))
      exact hw ⟨hx i, this.1, fun j _ => this.2 j⟩
    rw [this]; ring

/-! ### Proposition 5.3 -/

/-- The mechanism of Proposition 5.3 (Krishna, p. 70): the allocation rule (5.14), and each buyer
pays `y_i(x_{-i})` when he gets the object. If a tie is broken at random, the expected payment is
`Q_i(x) y_i(x_{-i})`. A buyer with the value `0` pays nothing. -/
structure IsMyerson (D : ι → ValueDist) (K : DirectMechanism ι) : Prop where
  alloc : IsOptimalAllocation D K.Q
  pay : ∀ x, (∀ i, x i ∈ posSupport (D i).ω) → ∀ i, K.M x i = K.Q x i * threshold D x i
  pay_zero : ∀ x, (Env.ofDists D).IsProfile x → ∀ i, x i = 0 → K.M x i = 0

theorem envelopeMechanism_admissible (hQ : IsOptimalAllocation D Q) (hR : ∀ i, Regular (D i)) :
    Admissible D (envelopeMechanism (Env.ofDists D) Q) :=
  have h := hQ.isMonotoneRule hR
  ⟨envelopeMechanism_isRegular h, fun i => (hQ.meas i).aestronglyMeasurable, hQ.feasible,
    envelopeMechanism_isIC h, envelopeMechanism_isIR h⟩

/-- The mechanism of Proposition 5.3 has the payments (5.15), up to events of probability zero. -/
theorem IsMyerson.ae_eq_envelope {K : DirectMechanism ι} (hK : IsMyerson D K)
    (hR : ∀ i, Regular (D i)) (i : ι) {z : ℝ} (hz : z ∈ (Env.ofDists D).X i) :
    ∀ᵐ y ∂(Env.ofDists D).prior, K.M (Function.update y i z) i =
      (envelopeMechanism (Env.ofDists D) K.Q).M (Function.update y i z) i := by
  filter_upwards [ae_posSupport D] with y hy
  rcases hz.1.eq_or_lt with h | h
  · subst h
    rw [(envelopeMechanism_m_zero (E := Env.ofDists D) (i := i) rfl).1,
      hK.pay_zero _ (Env.isProfile_update (isProfile_of_posSupport hy) hz) i (by simp)]
  · have hz' : z ∈ posSupport (D i).ω := ⟨h, hz.2⟩
    rw [claim_5_payment hK.alloc hR (posSupport_update hy hz'),
      hK.pay _ (posSupport_update hy hz')]

/-- **Proposition 5.3** (Krishna, p. 70). In the regular case the mechanism that gives the object to
a buyer with the highest virtual valuation, provided it is nonnegative, and lets him pay the
smallest value with which he would win, is optimal: it is incentive compatible and individually
rational, and no such mechanism has a higher expected revenue. Its expected revenue is **(5.16)**,
and `m_i(0) = 0`. The means of the values are assumed to be finite; the supports may be
unbounded. -/
theorem proposition_5_3 {K : DirectMechanism ι} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K) :
    IsOptimal D K ∧ K.revenue (Env.ofDists D) = ∫ x, maxVirtual D x ∂(Env.ofDists D).prior ∧
      ∀ i, K.m (Env.ofDists D) i 0 = 0 := by
  set K₀ := envelopeMechanism (Env.ofDists D) K.Q with hK₀
  have hadm : Admissible D K₀ := envelopeMechanism_admissible hK.alloc hR
  have hc := DirectMechanism.congr_ae (E := Env.ofDists D) (K := K₀) (K' := K) fun i z hz =>
    (hK.ae_eq_envelope hR i hz).mono fun y hy => ⟨rfl, hy.symm⟩
  have hm : ∀ i, K.m (Env.ofDists D) i 0 = 0 := fun i => by
    rw [← (hc.2.1 i 0 (ofDists_zero_mem i)).2.1]
    exact (envelopeMechanism_m_zero (E := Env.ofDists D) (i := i) rfl).2
  have hKadm : Admissible D K := by
    refine ⟨hc.1 hadm.regular, hadm.measurable, hK.alloc.feasible, fun i x hx z hz => ?_,
      fun i x hx => ?_⟩
    · rw [DirectMechanism.payoff, ← (hc.2.1 i z hz).2.2 x, ← (hc.2.1 i x hx).2.2 x]
      exact hadm.ic i x hx z hz
    · rw [DirectMechanism.payoff, ← (hc.2.1 i x hx).2.2 x]
      exact hadm.ir i x hx
  exact ⟨isOptimal_of_allocation hD hKadm hK.alloc hm,
    revenue_eq_of_allocation hD hKadm hK.alloc hm, hm⟩

/-- **Proposition 5.3** and **Proposition 5.1** (Krishna, pp. 62, 67, 70): the optimal mechanism has
at least the expected revenue of every equilibrium of every mechanism, with any message sets, in
which the buyers do not lose by participating. The regularity conditions say that the equilibrium
outcome is measurable and has expected payments. -/
theorem proposition_5_3_mechanisms {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K)
    {B : ι → Type*} {Γ : Mechanism B} {β : ∀ i, ℝ → B i}
    (hβ : Γ.IsEquilibrium (Env.ofDists D) β)
    (hIR : ∀ i, ∀ x ∈ (Env.ofDists D).X i, 0 ≤ Γ.interimPayoff (Env.ofDists D) β i x (β i x))
    (hreg : (Γ.direct β).IsRegular (Env.ofDists D))
    (hmeas : (Γ.direct β).IsMeasurable (Env.ofDists D))
    (hfeas : ∀ b, Γ.alloc b ∈ saleAlloc ι) :
    (Γ.direct β).revenue (Env.ofDists D) ≤ K.revenue (Env.ofDists D) := by
  refine (proposition_5_3 hD hR hK).1.revenue_le _ ⟨hreg, hmeas, fun x _ => hfeas _, ?_,
    Mechanism.direct_isIR_iff.2 hIR⟩
  intro i x hx z _
  rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
  exact hβ i x hx _

/-! ### A concrete optimal mechanism -/

omit [Fintype ι] [DecidableEq ι] in
/-- The virtual valuation as a score: at the value `0`, where the virtual valuation is not
determined, the score is `-1`, so that this value never wins. -/
noncomputable def score (D : ValueDist) (x : ℝ) : ℝ := if 0 < x then virtualValue D x else -1

theorem measurable_score (D : ValueDist) : Measurable (score D) := by
  classical
  have h : score D = (openSupport D.ω).piecewise (virtualValue D)
      (fun x => if 0 < x then x else -1) := by
    funext x
    by_cases hx : x ∈ openSupport D.ω
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, score]
      simp only [hx.1, ↓reduceIte]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, score]
      split_ifs with h0
      · exact virtualValue_top D (not_lt.1 fun h => hx ⟨h0, h⟩)
      · rfl
  have hv : Measurable ((openSupport D.ω).piecewise (virtualValue D) fun _ => (0 : ℝ)) :=
    (virtualValue_continuousOn D).measurable_piecewise continuousOn_const
      (measurableSet_openSupport _)
  have h2 : score D = (openSupport D.ω).piecewise
      ((openSupport D.ω).piecewise (virtualValue D) fun _ => (0 : ℝ))
      (fun x => if 0 < x then x else -1) := by
    rw [h]
    funext x
    by_cases hx : x ∈ openSupport D.ω <;> simp [hx]
  rw [h2]
  exact hv.piecewise (measurableSet_openSupport _)
    (Measurable.ite measurableSet_Ioi measurable_id measurable_const)

/-- A concrete mechanism as in Proposition 5.3: the object goes to a buyer with the highest virtual
valuation if it is nonnegative, a tie is broken with equal chances, and the winner pays the smallest
winning value. -/
noncomputable def virtualAuction (D : ι → ValueDist) : DirectMechanism ι where
  Q x i := winProb 0 (fun j => score (D j) (x j)) i
  M x i := winProb 0 (fun j => score (D j) (x j)) i * threshold D x i

omit [DecidableEq ι] in
theorem virtualAuction_isMyerson (D : ι → ValueDist) : IsMyerson D (virtualAuction D) := by
  have hsc : ∀ {x : ι → ℝ}, (∀ i, x i ∈ posSupport (D i).ω) →
      ∀ i, score (D i) (x i) = virtualValue (D i) (x i) := fun hx i => by
    simp only [score, (hx i).1, ↓reduceIte]
  have hz : ∀ x : ι → ℝ, ∀ i, x i = 0 → (virtualAuction D).Q x i = 0 := fun x i h =>
    winProb_of_lt_reserve (by simp [score, h])
  refine ⟨⟨fun i => ?_, fun x _ => ⟨fun i => winProb_nonneg _ _ _, ?_⟩, fun x hx i h => ?_,
    fun x hx h => ?_, fun x _ i h => hz x i h⟩, fun x _ i => rfl, fun x _ i h => ?_⟩
  · exact (measurable_winProb 0 i).comp
      (measurable_pi_iff.2 fun j => (measurable_score (D j)).comp (measurable_pi_apply j))
  · by_cases h : ∃ i, 0 ≤ score (D i) (x i)
    · exact (sum_winProb h).le
    · push Not at h
      exact (Finset.sum_eq_zero fun i _ => winProb_eq_zero_of_forall_lt
        (b := fun j => score (D j) (x j)) h i).le.trans zero_le_one
  · have := mem_winners.1 (winProb_pos_iff.1 h)
    simp only [hsc hx] at this
    exact this
  · obtain ⟨i, hi⟩ := h
    exact sum_winProb ⟨i, by rw [hsc hx]; exact hi.le⟩
  · exact mul_eq_zero_of_left (hz x i h) _

/-- **Proposition 5.3** (Krishna, p. 70), with uniform tie-breaking: an optimal mechanism exists
whenever the design problem is regular and the means are finite. -/
theorem proposition_5_3_exists (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) : IsOptimal D (virtualAuction D) :=
  (proposition_5_3 hD hR (virtualAuction_isMyerson D)).1

/-- A characterisation of all optimal mechanisms in the regular case: `m_i(0) = 0` for every buyer,
and almost surely the allocation maximises the expression (5.13). -/
theorem isOptimal_iff {K : DirectMechanism ι} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hK : Admissible D K) :
    IsOptimal D K ↔ (∀ i, K.m (Env.ofDists D) i 0 = 0) ∧
      ∀ᵐ x ∂(Env.ofDists D).prior, ∑ i, virtualValue (D i) (x i) * K.Q x i = maxVirtual D x := by
  have hint : Integrable (fun x : ι → ℝ => ∑ i, virtualValue (D i) (x i) * K.Q x i)
      (Env.ofDists D).prior := integrable_finsetSum _ fun i _ =>
    integrable_virtualValue_mul hK.measurable hK.feasible i (hD i)
  have hrev := equation_5_12 hD hK.regular hK.measurable hK.feasible hK.ic
  have hle : ∀ᵐ x ∂(Env.ofDists D).prior,
      ∑ i, virtualValue (D i) (x i) * K.Q x i ≤ maxVirtual D x :=
    (Env.ofDists D).ae_isProfile.mono fun x hx => equation_5_13_le D x (hK.feasible x hx)
  have hI := integral_mono_ae hint (integrable_maxVirtual hD) hle
  have hm : ∑ i, K.m (Env.ofDists D) i 0 ≤ 0 := Finset.sum_nonpos fun i _ => hK.m_zero_le i
  have hopt := proposition_5_3 hD hR (virtualAuction_isMyerson D)
  constructor
  · intro h
    have h1 := h.revenue_le _ hopt.1.admissible
    rw [hopt.2.1, hrev] at h1
    have h2 : ∑ i, K.m (Env.ofDists D) i 0 = 0 := by linarith
    refine ⟨fun i => (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hK.m_zero_le i).1 h2 i
      (Finset.mem_univ i), ?_⟩
    exact (integral_eq_iff_of_ae_le hint (integrable_maxVirtual hD) hle).1 (by linarith)
  · rintro ⟨h1, h2⟩
    refine ⟨hK, fun K' hK' => (revenue_le hD hK').trans ?_⟩
    rw [hrev, Finset.sum_eq_zero fun i _ => h1 i, zero_add, integral_congr_ae h2]

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The symmetric case: a second-price auction with a reserve price

Krishna, *Auction Theory*, §5.2.2, "The symmetric case" (pp. 70-71).

* `claim_5_symmetric_threshold`: `y_i(x_{-i}) = max {ψ⁻¹(0), max_{j ≠ i} x_j}`.
* `secondPriceDirect_isMyerson`, `proposition_5_4`: in the regular symmetric case the second-price
  auction with the reserve price `r* = ψ⁻¹(0)` is an optimal mechanism.
* `proposition_5_4_auction`: the auction of Chapter 2 with this reserve price, where bidding the
  value is an equilibrium, has the highest expected revenue.
* `optimalReserve_iff_reservePrice`: `ψ⁻¹(0)` is the optimal reserve price of Chapter 2.

There may be a single buyer, who then faces the reserve price only.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The second-price auction as a direct mechanism -/

/-- The highest competing bid is at most `y ≥ 0` iff all competing bids are, also for a single
buyer. -/
theorem highestRival_le_iff_of_nonneg {b : ι → ℝ} {i : ι} {y : ℝ} (hy : 0 ≤ y) :
    highestRival b i ≤ y ↔ ∀ j, j ≠ i → b j ≤ y := by
  rcases subsingleton_or_nontrivial ι with h | h
  · have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
    have h0 : highestRival b i = 0 := by unfold highestRival orderStat; simp
    exact ⟨fun _ j hj => absurd (Subsingleton.elim j i) hj, fun _ => h0.trans_le hy⟩
  · exact highestRival_le_iff b i y

/-- The price in the second-price auction is at most the winner's bid. -/
theorem secondPriceDirect_M_mem {r : ℝ} (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    0 ≤ (secondPriceDirect ι r).M x i ∧
      (secondPriceDirect ι r).M x i ≤ winProb r x i * x i := by
  rw [secondPriceDirect_M]
  refine ⟨mul_nonneg (winProb_nonneg r x i) (hr.trans (le_max_left _ _)), ?_⟩
  by_cases h : i ∈ winners r x
  · obtain ⟨h1, h2⟩ := mem_winners.1 h
    exact mul_le_mul_of_nonneg_left (max_le h1 ((highestRival_le_iff_of_nonneg (hr.trans h1)).2
      fun j _ => h2 j)) (winProb_nonneg r x i)
  · rw [winProb_of_notMem h, zero_mul, zero_mul]

theorem measurable_secondPriceDirect_M (r : ℝ) (i : ι) :
    Measurable fun x => (secondPriceDirect ι r).M x i := by
  simp only [secondPriceDirect_M]
  exact (measurable_winProb r i).mul (measurable_const.max (measurable_highestRival i))

omit [DecidableEq ι] in
theorem winProb_mem_saleAlloc (r : ℝ) (x : ι → ℝ) : (fun i => winProb r x i) ∈ saleAlloc ι := by
  refine ⟨fun i => winProb_nonneg _ _ _, ?_⟩
  by_cases h : ∃ i, r ≤ x i
  · exact (sum_winProb h).le
  · push Not at h
    exact (Finset.sum_eq_zero fun i _ => winProb_eq_zero_of_forall_lt h i).le.trans zero_le_one

/-- The second-price auction with a reserve price is an admissible direct mechanism, for asymmetric
buyers and without regularity. -/
theorem secondPriceDirect_admissible (D : ι → ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    Admissible D (secondPriceDirect ι r) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hreg : (secondPriceDirect ι r).IsRegular (Env.ofDists D) := by
    refine ⟨fun i z _ => ?_, fun i z _ => ?_⟩
    · refine Integrable.of_bound (C := 1)
        ((measurable_winProb r i).comp measurable_update_left).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      change ‖winProb r _ i‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact winProb_le_one _ _ _
    · refine Integrable.of_bound (C := |z|)
        ((measurable_secondPriceDirect_M r i).comp measurable_update_left).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have h := secondPriceDirect_M_mem hr (Function.update y i z) i
      rw [Function.update_self] at h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      refine h.2.trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)
  refine ⟨hreg, fun i => (measurable_winProb r i).aestronglyMeasurable,
    fun x _ => winProb_mem_saleAlloc r x, fun i x hx z hz => ?_, fun i x hx => ?_⟩
  · exact integral_mono_ae (((hreg.allocInt i z hz).mul_const x).sub (hreg.payInt i z hz))
      (((hreg.allocInt i x hx).mul_const x).sub (hreg.payInt i x hx))
      (Filter.Eventually.of_forall fun y => secondPriceDirect_dominant hr y i x z)
  · refine integral_nonneg fun y => sub_nonneg.2 ?_
    have h := (secondPriceDirect_M_mem hr (Function.update y i x) i).2
    rwa [Function.update_self] at h

/-- The expected revenue of the direct mechanism is that of the auction of Chapter 2 when the
buyers bid their values. -/
theorem secondPriceDirect_revenue {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {r : ℝ} (hr : 0 ≤ r) :
    (secondPriceDirect ι r).revenue (Env.ofDists D) =
      (secondPrice ι r).expRevenue (fun i => (D i).law) fun _ x => x := by
  refine DirectMechanism.revenue_eq_integral_sum fun i => ?_
  refine Integrable.mono' (Env.integrable_eval (E := Env.ofDists D) hD i).abs
    (measurable_secondPriceDirect_M r i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h := secondPriceDirect_M_mem hr x i
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  refine h.2.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)

/-! ### Proposition 5.4 -/

variable {D : ValueDist}

/-- **p. 70** (Krishna): in the regular symmetric case the smallest winning value is
`y_i(x_{-i}) = max {ψ⁻¹(0), max_{j ≠ i} x_j}`. -/
theorem claim_5_symmetric_threshold (hD : Integrable (fun x => x) D.law) (hR : Regular D)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport D.ω) (i : ι) :
    threshold (fun _ => D) x i = max (reservePrice D) (highestRival x i) := by
  have hr := openSupport_subset_posSupport _ (reservePrice_spec D hD).1
  have hset : winSet (fun _ => D) x i =
      {z | z ∈ posSupport D.ω ∧ max (reservePrice D) (highestRival x i) ≤ z} := by
    ext z
    refine and_congr_right fun hz => ?_
    rw [virtualValue_nonneg_iff hD hR hz, max_le_iff, highestRival_le_iff_of_nonneg hz.1.le]
    exact and_congr_right fun _ => forall₂_congr fun j _ => hR.strictMonoOn.le_iff_le (hx j) hz
  have hmem : max (reservePrice D) (highestRival x i) ∈ posSupport D.ω := by
    refine ⟨hr.1.trans_le (le_max_left _ _), ?_⟩
    rcases max_choice (reservePrice D) (highestRival x i) with h | h
    · rw [h]; exact hr.2
    · rw [h]
      by_contra hlt
      push Not at hlt
      obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have ht0 : 0 ≤ t := EReal.coe_nonneg.1 (D.ω_pos.le.trans ht1.le)
      refine absurd ((highestRival_le_iff_of_nonneg ht0).2 fun j _ => ?_)
        (not_le.2 (EReal.coe_lt_coe_iff.1 ht2))
      exact EReal.coe_le_coe_iff.1 ((hx j).2.trans ht1.le)
  have hleast : IsLeast (winSet (fun _ => D) x i) (max (reservePrice D) (highestRival x i)) := by
    rw [hset]; exact ⟨⟨hmem, le_rfl⟩, fun z hz => hz.2⟩
  exact hleast.csInf_eq

/-- In the regular symmetric case the second-price auction with the reserve price `ψ⁻¹(0)` is the
mechanism of Proposition 5.3. -/
theorem secondPriceDirect_isMyerson (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    IsMyerson (fun _ : ι => D) (secondPriceDirect ι (reservePrice D)) := by
  have hr := (reservePrice_spec D hD).1
  have hz : ∀ x : ι → ℝ, ∀ i, x i = 0 → winProb (reservePrice D) x i = 0 := fun x i h =>
    winProb_of_lt_reserve (by rw [h]; exact hr.1)
  refine ⟨⟨fun i => measurable_winProb _ i, fun x _ => winProb_mem_saleAlloc _ x,
    fun x hx i h => ?_, fun x hx h => ?_, fun x _ i h => hz x i h⟩, fun x hx i => ?_,
    fun x _ i h => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_winners.1 (winProb_pos_iff.1 h)
    exact ⟨(virtualValue_nonneg_iff hD hR (hx i)).2 h1,
      fun j => (hR.strictMonoOn.le_iff_le (hx j) (hx i)).2 (h2 j)⟩
  · obtain ⟨i, hi⟩ := h
    exact sum_winProb ⟨i, (virtualValue_nonneg_iff hD hR (hx i)).1 hi.le⟩
  · rw [secondPriceDirect_M, secondPriceDirect_Q, claim_5_symmetric_threshold hD hR hx]
  · rw [secondPriceDirect_M, hz x i h, zero_mul]

/-- **Proposition 5.4** (Krishna, p. 71): in the regular symmetric case a second-price auction with
the reserve price `r* = ψ⁻¹(0)` is an optimal mechanism. Its expected revenue is
`E[max {ψ(X₁), …, ψ(X_N), 0}]`. -/
theorem proposition_5_4 (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    IsOptimal (fun _ : ι => D) (secondPriceDirect ι (reservePrice D)) ∧
      (secondPriceDirect ι (reservePrice D)).revenue (Env.ofDists fun _ => D) =
        ∫ x, maxVirtual (fun _ : ι => D) x ∂(Env.ofDists fun _ => D).prior :=
  have h := proposition_5_3 (fun _ => hD) (fun _ => hR) (secondPriceDirect_isMyerson hD hR)
  ⟨h.1, h.2.1⟩

/-- **Proposition 5.4** (Krishna, p. 71) for the auctions of Chapter 2. Bidding the value is a
symmetric equilibrium of the second-price auction with the reserve price `r* = ψ⁻¹(0)`, and no
equilibrium of any mechanism in which the buyers do not lose by participating has a higher expected
revenue. -/
theorem proposition_5_4_auction [Nontrivial ι] (hD : Integrable (fun x => x) D.law)
    (hR : Regular D) :
    (secondPrice ι (reservePrice D)).IsSymmetricEq D (fun x => x) ∧
      ∀ (B : ι → Type) (Γ : Mechanism B) (β : ∀ i, ℝ → B i),
        Γ.IsEquilibrium (Env.ofDists fun _ => D) β →
        (∀ i, ∀ x ∈ closedSupport D.ω,
          0 ≤ Γ.interimPayoff (Env.ofDists fun _ => D) β i x (β i x)) →
        (Γ.direct β).IsRegular (Env.ofDists fun _ => D) →
        (Γ.direct β).IsMeasurable (Env.ofDists fun _ => D) →
        (∀ b, Γ.alloc b ∈ saleAlloc ι) →
        (Γ.direct β).revenue (Env.ofDists fun _ => D) ≤
          (secondPrice ι (reservePrice D)).expRevenue (fun _ => D.law) fun _ x => x := by
  refine ⟨proposition_2_1_symmetricEq _ D, fun B Γ β h1 h2 h3 h4 h5 => ?_⟩
  rw [← secondPriceDirect_revenue (fun _ => hD) (reservePrice_spec D hD).1.1.le]
  exact proposition_5_3_mechanisms (fun _ => hD) (fun _ => hR) (secondPriceDirect_isMyerson hD hR)
    h1 h2 h3 h4 h5

/-- **p. 71** (Krishna): `ψ⁻¹(0)` is the optimal reserve price of Chapter 2, given by (2.12), when
the seller's own value is `0`. In the regular case it is the only one. -/
theorem optimalReserve_iff_reservePrice {N : ℕ} (hN : 2 ≤ N)
    (hD : Integrable (fun x => x) D.law) (hR : Regular D) {r : ℝ} :
    IsOptimalReserve D N 0 r ↔ r = reservePrice D := by
  have hω : ((0 : ℝ) : EReal) < D.ω := by simpa using D.ω_pos
  have key : ∀ {s}, IsOptimalReserve D N 0 s → s = reservePrice D := fun hs => by
    obtain ⟨h1, h2, -, h4⟩ := equation_2_12 hN (hasFiniteRevenue_of_mean hD hN) le_rfl hω hs
    exact reservePrice_unique hD hR ⟨h1, h2⟩ ((equation_2_12_iff D _).2 h4)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_optimal_reserve hD hN le_rfl hω
  rw [h, ← key hs]
  exact hs

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue equivalence for standard auctions

Krishna, *Auction Theory*, §5.1.2 (p. 66): Proposition 5.2 contains the revenue equivalence
principle of Chapter 3.

* `claim_5_same_allocation`: in every auction without a reserve price in which the highest bid wins,
  strictly increasing symmetric strategies give the object to the buyer with the highest value.
* `claim_5_revenue_equivalence`: so any two such auctions have the same expected payments `m_i(x)`
  if a buyer with the value `0` expects to pay `0`. The payments are
  `m_i(x) = q_i(x) x - ∫₀ˣ q_i(t) dt`, where `q_i` belongs to the allocation to the highest value.
* `claim_5_first_second`: the first- and second-price auctions satisfy all the conditions.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist} {β : ℝ → ℝ} {A : Format ι}

omit [DecidableEq ι] in
/-- **p. 66** (Krishna): if the bids are given by the same strictly increasing nonnegative strategy,
the highest value wins, whatever the payment rule of the auction is. Ties between values are broken
with equal chances. -/
theorem claim_5_same_allocation (hA : A.reserve = 0) (hβ : StrictMonoOn β (closedSupport D.ω))
    (hβ0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x) {x : ι → ℝ} (hx : ∀ i, x i ∈ closedSupport D.ω) :
    ((ofFormat A).direct fun _ => β).Q x = fun i => winProb 0 x i := by
  have hw : winners 0 (fun j => β (x j)) = winners 0 x := by
    ext i
    simp only [mem_winners, hβ0 _ (hx i), (hx i).1, true_and]
    exact forall_congr' fun j => hβ.le_iff_le (hx j) (hx i)
  funext i
  change winProb A.reserve (fun j => β (x j)) i = _
  rw [hA, winProb, winProb, hw]

/-- **p. 66** (Krishna): revenue equivalence as in Proposition 3.1, from Proposition 5.2. Take two
auctions without a reserve price in which the highest bid wins, and a strictly increasing symmetric
equilibrium of each. If a buyer with the value `0` has the expected payment `0`, the expected
payments of all values are the same. -/
theorem claim_5_revenue_equivalence {A' : Format ι} {β' : ℝ → ℝ} (hA : A.reserve = 0)
    (hA' : A'.reserve = 0) (hβ : StrictMonoOn β (closedSupport D.ω))
    (hβ' : StrictMonoOn β' (closedSupport D.ω)) (hβ0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (hβ0' : ∀ x ∈ closedSupport D.ω, 0 ≤ β' x)
    (heq : (ofFormat A).IsEquilibrium (Env.ofDists fun _ => D) fun _ => β)
    (heq' : (ofFormat A').IsEquilibrium (Env.ofDists fun _ => D) fun _ => β')
    (hreg : ((ofFormat A).direct fun _ => β).IsRegular (Env.ofDists fun _ => D))
    (hreg' : ((ofFormat A').direct fun _ => β').IsRegular (Env.ofDists fun _ => D))
    (i : ι) (h0 : ((ofFormat A).direct fun _ => β).m (Env.ofDists fun _ => D) i 0 = 0)
    (h0' : ((ofFormat A').direct fun _ => β').m (Env.ofDists fun _ => D) i 0 = 0) :
    ∀ x ∈ closedSupport D.ω,
      ((ofFormat A).direct fun _ => β).m (Env.ofDists fun _ => D) i x =
        ((ofFormat A').direct fun _ => β').m (Env.ofDists fun _ => D) i x := by
  have hIC : ((ofFormat A).direct fun _ => β).IsIC (Env.ofDists fun _ => D) :=
    fun i x hx z _ => by
      rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
      exact heq i x hx _
  have hIC' : ((ofFormat A').direct fun _ => β').IsIC (Env.ofDists fun _ => D) :=
    fun i x hx z _ => by
      rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
      exact heq' i x hx _
  obtain ⟨c, hc⟩ := (DirectMechanism.proposition_5_2 hreg hIC fun _ => rfl).2 _ hreg' hIC'
    (fun x hx => (claim_5_same_allocation hA hβ hβ0 hx).trans
      (claim_5_same_allocation hA' hβ' hβ0' hx).symm) i
  have hz : (0 : ℝ) ∈ closedSupport D.ω := (Env.ofDists fun _ : ι => D).lo_mem i
  have h1 := hc 0 hz
  rw [h0, h0'] at h1
  intro x hx
  rw [hc x hx]
  linarith

/-- **p. 66** (Krishna): the first- and second-price auctions with symmetric buyers have the same
expected payments at every value, as an instance of `claim_5_revenue_equivalence`. -/
theorem claim_5_first_second [Nontrivial ι] (i : ι) :
    ∀ x ∈ closedSupport D.ω,
      ((ofFormat (firstPrice ι 0)).direct fun _ => firstPriceBid D (Fintype.card ι)).m
          (Env.ofDists fun _ => D) i x =
        (secondPriceDirect ι 0).m (Env.ofDists fun _ => D) i x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hmeas := (firstPriceBid_monotone D hN).measurable
  have := (Env.ofDists fun _ : ι => D).isProbabilityMeasure_prior
  have hw : ∀ i z, Integrable (fun y : ι → ℝ => winProb 0
      (fun j => firstPriceBid D (Fintype.card ι) (Function.update y i z j)) i)
        (Env.ofDists fun _ => D).prior := fun i z => by
    have hm : Measurable fun y : ι → ℝ =>
        fun j => firstPriceBid D (Fintype.card ι) (Function.update y i z j) :=
      Measurable.of_eval fun j => hmeas.comp ((measurable_pi_apply j).comp measurable_update_left)
    refine Integrable.of_bound (C := 1) ((measurable_winProb 0 i).comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [winProb_nonneg 0 (fun j => firstPriceBid D (Fintype.card ι)
      (Function.update y i z j)) i], winProb_le_one _ _ _⟩
  have hM : ∀ (y : ι → ℝ) i z,
      ((ofFormat (firstPrice ι 0)).direct fun _ => firstPriceBid D (Fintype.card ι)).M
        (Function.update y i z) i = winProb 0
          (fun j => firstPriceBid D (Fintype.card ι) (Function.update y i z j)) i *
            firstPriceBid D (Fintype.card ι) z := fun y i z => by
    change winProb 0 _ i * firstPriceBid D (Fintype.card ι) (Function.update y i z i) +
      (1 - winProb 0 _ i) * 0 = _
    rw [Function.update_self]
    ring
  have hreg : ((ofFormat (firstPrice ι 0)).direct fun _ =>
      firstPriceBid D (Fintype.card ι)).IsRegular (Env.ofDists fun _ => D) := by
    refine ⟨fun i z _ => hw i z, fun i z _ => ?_⟩
    simp only [hM]
    exact (hw i z).mul_const _
  refine claim_5_revenue_equivalence (A' := secondPrice ι 0) (β' := fun x => x) rfl rfl
    (firstPriceBid_strictMonoOn D hN) strictMonoOn_id (fun x _ => firstPriceBid_nonneg D hN x)
    (fun x hx => hx.1)
    ((isEquilibrium_ofFormat_iff (firstPrice_isMeasurable 0) hmeas.aemeasurable).2
      (proposition_2_2 D))
    ((isEquilibrium_ofFormat_iff (secondPrice_isMeasurable 0) aemeasurable_id').2
      (proposition_2_1_symmetricEq 0 D))
    hreg (secondPriceDirect_admissible (fun _ : ι => D) le_rfl).regular i ?_ ?_
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hM, firstPriceBid_of_nonpos D hN le_rfl, mul_zero]
    rfl
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have h := secondPriceDirect_M_mem le_rfl (Function.update y i 0) i
    rw [Function.update_self, mul_zero] at h
    exact le_antisymm h.2 h.1

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Properties of the optimal mechanism

Krishna, *Auction Theory*, §5.2.3 (pp. 71-73).

* `claim_5_no_sale`, `claim_5_retention`: the seller keeps the object if every value is below the
  buyer's own reserve price `r_i* = ψ_i⁻¹(0)`; this has positive probability.
* `claim_5_misallocation`: with asymmetric buyers the object may go to the buyer with the lower
  value, with positive probability.
* `claim_5_discrimination`: the mechanism discriminates in favour of a disadvantaged buyer.
* `claim_5_surplus`: a buyer has a positive payoff iff his value exceeds `r_i*`; the statement that
  all buyers with positive values have some surplus is too strong
  (`positive_surplus_printed_false`). `claim_5_informational_rent`: the informational rent.
* `proposition_5_3_printed_false`: the display of the allocation rule in Proposition 5.3 leaves out
  that the object is kept when the virtual valuations are negative. The efficient rule satisfies the
  display as printed, but is not optimal.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Every interval of possible values has positive probability. -/
theorem law_Ioo_pos (D : ValueDist) {a b : ℝ} (hab : a < b) (ha : a ∈ closedSupport D.ω)
    (hb : b ∈ closedSupport D.ω) : 0 < D.law (Set.Ioo a b) := by
  have := D.isProbabilityMeasure_law
  set c := (a + b) / 2 with hc
  have hac : a < c := by linarith
  have hcb : c < b := by linarith
  have h1 : D.F a < D.F c := D.F_strictMonoOn ha
    ⟨ha.1.trans hac.le, (EReal.coe_le_coe_iff.2 hcb.le).trans hb.2⟩ hac
  have h2 : 0 < D.law (Set.Ioc a c) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [← measureReal_def, D.law_real_Ioc hac.le]
    linarith
  exact h2.trans_le (measure_mono fun t ht => ⟨ht.1, ht.2.trans_lt hcb⟩)

variable {ι : Type*} [Fintype ι]

/-- A box of possible values has positive probability. -/
theorem prior_box_pos (D : ι → ValueDist) {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (ha : ∀ i, a i ∈ closedSupport (D i).ω) (hb : ∀ i, b i ∈ closedSupport (D i).ω) :
    0 < (Env.ofDists D).prior (Set.univ.pi fun i => Set.Ioo (a i) (b i)) := by
  have := (Env.ofDists D).prob
  rw [Env.prior, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    (law_Ioo_pos (D i) (hab i) (ha i) (hb i)).ne')

variable {D : ι → ValueDist} {Q : (ι → ℝ) → ι → ℝ}

omit [Fintype ι] in
theorem posSupport_of_box (hD : ∀ i, Integrable (fun x => x) (D i).law) {x : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i => Set.Ioo 0 (reservePrice (D i))) (i : ι) :
    x i ∈ posSupport (D i).ω :=
  ⟨(hx i trivial).1, (EReal.coe_lt_coe_iff.2 (hx i trivial).2).le.trans
    (reservePrice_spec (D i) (hD i)).1.2.le⟩

/-! ### Two sources of inefficiency -/

/-- **p. 72** (Krishna): if every value is below the buyer's reserve price `r_i* = ψ_i⁻¹(0)`, the
seller keeps the object; if some value exceeds the reserve price, the object is sold. -/
theorem claim_5_no_sale (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i))
    (hQ : IsOptimalAllocation D Q) {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport (D i).ω) :
    ((∀ i, x i < reservePrice (D i)) → ∀ i, Q x i = 0) ∧
      ((∃ i, reservePrice (D i) < x i) → ∑ i, Q x i = 1) := by
  refine ⟨fun h i => ?_, fun ⟨i, hi⟩ => hQ.sold x hx ⟨i, ?_⟩⟩
  · by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport hx)).1 i
    have h1 := (hQ.win x hx i (lt_of_le_of_ne h0 (Ne.symm hne))).1
    exact absurd ((virtualValue_nonneg_iff (hD i) (hR i) (hx i)).1 h1) (not_le.2 (h i))
  · have hr := reservePrice_spec (D i) (hD i)
    rw [← hr.2]
    exact (hR i).strictMonoOn (openSupport_subset_posSupport _ hr.1) (hx i) hi

/-- **p. 71** (Krishna), the first source of inefficiency: with positive probability the seller
retains the object although all buyers have positive values and his own value is `0`. -/
theorem claim_5_retention (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hQ : IsOptimalAllocation D Q) :
    0 < (Env.ofDists D).prior {x | (∀ i, 0 < x i) ∧ ∀ i, Q x i = 0} := by
  have hr := fun i => (reservePrice_spec (D i) (hD i)).1
  refine (prior_box_pos D (a := fun _ => 0) (b := fun i => reservePrice (D i))
    (fun i => (hr i).1) (fun i => ofDists_zero_mem i)
    fun i => openSupport_subset_closedSupport _ (hr i)).trans_le (measure_mono fun x hx => ?_)
  exact ⟨fun i => (hx i trivial).1,
    (claim_5_no_sale hD hR hQ (posSupport_of_box hD hx)).1 fun i => (hx i trivial).2⟩

theorem uniformDist_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (fun x => x) (ValueDist.uniformDist w hw).law :=
  ValueDist.integrable_id_of_finite _ (by rw [ValueDist.uniformDist_ω]; exact EReal.coe_lt_top _)

theorem uniformDist_mem_posSupport {w : ℝ} (hw : 0 < w) {x : ℝ} :
    x ∈ posSupport (ValueDist.uniformDist w hw).ω ↔ x ∈ Set.Ioc 0 w := by
  rw [ValueDist.uniformDist_ω]
  exact and_congr_right fun _ => EReal.coe_le_coe_iff

theorem uniformDist_mem_closedSupport {w : ℝ} (hw : 0 < w) {x : ℝ} :
    x ∈ closedSupport (ValueDist.uniformDist w hw).ω ↔ x ∈ Set.Icc 0 w := by
  rw [ValueDist.uniformDist_ω, closedSupport_coe]

/-- **p. 71** (Krishna), the second source of inefficiency: with asymmetric buyers the object need
not go to the buyer with the highest value. If the values are uniform on `[0, 2]` and `[0, 1]`,
buyer 2 gets the object with positive probability although buyer 1 has a higher value. -/
theorem claim_5_misallocation :
    ∃ D : Fin 2 → ValueDist, (∀ i, Integrable (fun x => x) (D i).law) ∧ (∀ i, Regular (D i)) ∧
      ∀ Q, IsOptimalAllocation D Q →
        0 < (Env.ofDists D).prior {x | x 1 < x 0 ∧ Q x 1 = 1} := by
  let D : Fin 2 → ValueDist :=
    ![ValueDist.uniformDist 2 two_pos, ValueDist.uniformDist 1 one_pos]
  refine ⟨D, fun i => ?_, fun i => ?_, fun Q hQ => ?_⟩
  · fin_cases i
    · exact uniformDist_integrable two_pos
    · exact uniformDist_integrable one_pos
  · fin_cases i
    · exact uniformDist_regular two_pos
    · exact uniformDist_regular one_pos
  · have hbox := prior_box_pos D (a := ![4 / 5, 3 / 5]) (b := ![9 / 10, 7 / 10])
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by
        fin_cases i
        · exact (uniformDist_mem_closedSupport two_pos).2 (by norm_num)
        · exact (uniformDist_mem_closedSupport one_pos).2 (by norm_num))
      (fun i => by
        fin_cases i
        · exact (uniformDist_mem_closedSupport two_pos).2 (by norm_num)
        · exact (uniformDist_mem_closedSupport one_pos).2 (by norm_num))
    refine hbox.trans_le (measure_mono fun x hx => ?_)
    have h0 : 4 / 5 < x 0 ∧ x 0 < 9 / 10 := hx 0 trivial
    have h1 : 3 / 5 < x 1 ∧ x 1 < 7 / 10 := hx 1 trivial
    have m0 : x 0 ∈ Set.Ioc (0 : ℝ) 2 := ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have m1 : x 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have v0 : virtualValue (D 0) (x 0) = 2 * x 0 - 2 := uniformDist_virtualValue two_pos m0
    have v1 : virtualValue (D 1) (x 1) = 2 * x 1 - 1 := uniformDist_virtualValue one_pos m1
    refine ⟨by linarith [h0.1, h1.2], hQ.eq_one (fun i => ?_) ?_ fun j hj => ?_⟩
    · fin_cases i
      · exact (uniformDist_mem_posSupport two_pos).2 m0
      · exact (uniformDist_mem_posSupport one_pos).2 m1
    · rw [v1]; linarith [h1.1]
    · have : j = 0 := by omega
      subst this
      rw [v0, v1]; linarith [h0.2, h1.1]

/-! ### Discrimination -/

/-- **p. 72** (Krishna): suppose that buyers `i` and `j` have values in the same interval and
`λ_i ≤ λ_j`, so that buyer `j` is disadvantaged. Then buyer `i` never gets the object when buyer
`j` has the higher value: buyer `j` wins at least whenever a comparison of the two values says so.
At equal values below `ω` with `λ_i < λ_j`, buyer `i` does not get the object. -/
theorem claim_5_discrimination (hR : ∀ i, Regular (D i)) (hQ : IsOptimalAllocation D Q) {i j : ι}
    (hω : (D i).ω = (D j).ω) (h : (D i).HazardRateDominates (D j)) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) :
    (x i < x j → Q x i = 0) ∧
      (x i = x j → (x i : EReal) < (D i).ω →
        (D i).hazardRate (x i) < (D j).hazardRate (x i) → Q x i = 0) := by
  have key : virtualValue (D i) (x i) < virtualValue (D j) (x j) → Q x i = 0 := fun hlt => by
    by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport hx)).1 i
    exact absurd ((hQ.win x hx i (lt_of_le_of_ne h0 (Ne.symm hne))).2 j) (not_le.2 hlt)
  refine ⟨fun hlt => key ?_, fun heq hlt hhr => key ?_⟩
  · have hio : x i ∈ openSupport (D i).ω :=
      ⟨(hx i).1, (EReal.coe_lt_coe_iff.2 hlt).trans_le (hω ▸ (hx j).2)⟩
    exact ((claim_5_disadvantaged hω h).2 _ hio).trans_lt
      ((hR j).strictMonoOn (hω ▸ hx i) (hx j) hlt)
  · rw [← heq, virtualValue_eq_hazardRate, virtualValue_eq_hazardRate]
    have := one_div_lt_one_div_of_lt ((D i).hazardRate_pos ⟨(hx i).1, hlt⟩) hhr
    linarith

/-! ### The buyers' surplus -/

variable [DecidableEq ι]

/-- **p. 72** (Krishna), corrected: in the optimal mechanism a buyer with the value `x` has a
positive expected payoff if `x > r_i* = ψ_i⁻¹(0)`, and the payoff `0` if `x ≤ r_i*`. -/
theorem claim_5_surplus {K : DirectMechanism ι} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport (D i).ω) :
    (reservePrice (D i) < x → 0 < K.payoff (Env.ofDists D) i x) ∧
      (x ≤ reservePrice (D i) → K.payoff (Env.ofDists D) i x = 0) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  obtain ⟨⟨hadm, -⟩, -, hm⟩ := proposition_5_3 hD hR hK
  have hr := fun i => (reservePrice_spec (D i) (hD i)).1
  have hU0 : K.payoff (Env.ofDists D) i 0 = 0 := by
    rw [DirectMechanism.payoff_eq hadm.regular (ofDists_zero_mem i), hm i]; ring
  refine ⟨fun hlt => ?_, fun hle => ?_⟩
  · set c := (reservePrice (D i) + x) / 2 with hc
    have hrc : reservePrice (D i) < c := by linarith
    have hcx : c < x := by linarith
    have hc0 : 0 < c := (hr i).1.trans hrc
    have hcm : c ∈ posSupport (D i).ω := ⟨hc0, (EReal.coe_le_coe_iff.2 hcx.le).trans hx.2⟩
    have hcX : c ∈ (Env.ofDists D).X i := (mem_posSupport_iff.1 hcm).1
    have hvc : 0 < virtualValue (D i) c := by
      rw [← (reservePrice_spec (D i) (hD i)).2]
      exact (hR i).strictMonoOn (openSupport_subset_posSupport _ (hr i)) hcm hrc
    have hq : 0 < K.q (Env.ofDists D) i c := by
      set S : Set (ι → ℝ) := Set.univ.pi fun j => Set.Ioo 0 (reservePrice (D j)) with hS
      have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      have hSpos : 0 < (Env.ofDists D).prior S := prior_box_pos D (fun i => (hr i).1)
        (fun i => ofDists_zero_mem i) fun i => openSupport_subset_closedSupport _ (hr i)
      have h1 : (Env.ofDists D).prior.real S ≤ K.q (Env.ofDists D) i c := by
        rw [← integral_indicator_one hSm]
        refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hSm)
          (hadm.regular.allocInt i c hcX) ?_
        filter_upwards [(Env.ofDists D).ae_isProfile_update hcX] with y hy
        by_cases hyS : y ∈ S
        · have hpos := posSupport_of_box hD hyS
          have h2 := hK.alloc.eq_one (posSupport_update hpos hcm) (i := i) (by simpa using hvc)
            fun j hj => by
              rw [Function.update_of_ne hj, Function.update_self]
              refine lt_of_lt_of_le ?_ hvc.le
              by_contra hn
              exact absurd ((virtualValue_nonneg_iff (hD j) (hR j) (hpos j)).1 (not_lt.1 hn))
                (not_le.2 (hyS j trivial).2)
          simp [hyS, h2]
        · rw [Set.indicator_of_notMem hyS]
          exact (hadm.feasible _ hy).1 i
      exact (ENNReal.toReal_pos hSpos.ne' (measure_ne_top _ _)).trans_le h1
    have h5 := (DirectMechanism.equation_5_5 hadm.regular).1 hadm.ic i c hcX x hx
    have h6 := hadm.ir i c hcX
    have := mul_pos hq (sub_pos.2 hcx)
    linarith
  · refine (DirectMechanism.equation_5_7 hadm.regular hadm.ic hx).trans ?_
    change K.payoff (Env.ofDists D) i 0 + ∫ t in (0 : ℝ)..x, K.q (Env.ofDists D) i t = 0
    rw [hU0, zero_add, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have htp : t ∈ posSupport (D i).ω :=
      ⟨ht.1, (EReal.coe_le_coe_iff.2 ht.2.le).trans hx.2⟩
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_posSupport D] with y hy
    change K.Q _ i = 0
    by_contra hne
    have hpos := posSupport_update hy htp
    have h0 := (hK.alloc.feasible _ (isProfile_of_posSupport hpos)).1 i
    have h1 := (hK.alloc.win _ hpos i (lt_of_le_of_ne h0 (Ne.symm hne))).1
    rw [Function.update_self] at h1
    exact absurd ((virtualValue_nonneg_iff (hD i) (hR i) htp).1 h1)
      (not_le.2 (ht.2.trans_le hle))

/-- **p. 72** (Krishna), as printed, is false: it is not true that all buyers with positive values
have a positive surplus. In every regular problem the values below `r_i*` have the payoff `0`. -/
theorem positive_surplus_printed_false {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K)
    (i : ι) : ∃ x ∈ openSupport (D i).ω, K.payoff (Env.ofDists D) i x = 0 := by
  have hr := (reservePrice_spec (D i) (hD i)).1
  exact ⟨_, hr, (claim_5_surplus hD hR hK (openSupport_subset_closedSupport _ hr)).2 le_rfl⟩

/-- **pp. 72-73** (Krishna): the surplus of a buyer with a positive value is the expectation of
`x_i - y_i(X_{-i})` on the event that he gets the object, the informational rent. -/
theorem claim_5_informational_rent {K : DirectMechanism ι} (hK : IsMyerson D K) {i : ι} {x : ℝ}
    (hx : x ∈ posSupport (D i).ω) :
    K.payoff (Env.ofDists D) i x =
      ∫ y, K.Q (Function.update y i x) i * (x - threshold D y i) ∂(Env.ofDists D).prior := by
  refine integral_congr_ae ?_
  filter_upwards [ae_posSupport D] with y hy
  have h := hK.pay _ (posSupport_update hy hx) i
  rw [threshold, winSet_update] at h
  rw [h, threshold]
  ring

/-! ### The display in Proposition 5.3 -/

/-- A mechanism that always sells the object is not optimal. -/
theorem always_sell_not_optimal [Nonempty ι] {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i))
    (hK : ∀ x, (Env.ofDists D).IsProfile x → ∑ i, K.Q x i = 1) : ¬ IsOptimal D K := by
  intro h
  have h1 := ((isOptimal_iff hD hR h.admissible).1 h).2
  have hr := fun i => (reservePrice_spec (D i) (hD i)).1
  have hpos := prior_box_pos D (a := fun _ => 0) (b := fun i => reservePrice (D i))
    (fun i => (hr i).1) (fun i => ofDists_zero_mem i)
    fun i => openSupport_subset_closedSupport _ (hr i)
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 h1))
  have hxp := posSupport_of_box hD hx
  have hneg : ∀ i, virtualValue (D i) (x i) < 0 := fun i => by
    by_contra hn
    exact absurd ((virtualValue_nonneg_iff (hD i) (hR i) (hxp i)).1 (not_lt.1 hn))
      (not_le.2 (hx i trivial).2)
  have hf := h.admissible.feasible x (isProfile_of_posSupport hxp)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hK x (isProfile_of_posSupport hxp)).trans_ne one_ne_zero)
  have hlt : ∑ i, virtualValue (D i) (x i) * K.Q x i < 0 :=
    Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j).le (hf.1 j))
      ⟨i, Finset.mem_univ i, mul_neg_of_neg_of_pos (hneg i)
        (lt_of_le_of_ne (hf.1 i) (Ne.symm hi))⟩
  exact fun h2 => absurd (maxVirtual_nonneg D x) (not_le.2 (h2 ▸ hlt))

/-- **Proposition 5.3** (Krishna, p. 70): the display of the allocation rule, as printed, does not
determine an optimal mechanism. It does not say what happens when the highest virtual valuation is
negative. For two buyers with uniform values on `[0, 1]` the rule that always sells to the buyer
with the higher value satisfies both lines of the display, but no mechanism with this rule is
optimal. The text below (5.13) and (5.14) are correct: the seller keeps the object. -/
theorem proposition_5_3_printed_false :
    ∃ D : Fin 2 → ValueDist, (∀ i, Integrable (fun x => x) (D i).law) ∧ (∀ i, Regular (D i)) ∧
      ∃ Q : (Fin 2 → ℝ) → Fin 2 → ℝ, (∀ i, Measurable fun x => Q x i) ∧
        (∀ x, (Env.ofDists D).IsProfile x → Q x ∈ saleAlloc (Fin 2)) ∧
        (∀ x, (∀ i, x i ∈ posSupport (D i).ω) → ∀ i,
          ((∀ j, j ≠ i → virtualValue (D j) (x j) < virtualValue (D i) (x i)) →
            0 ≤ virtualValue (D i) (x i) → Q x i = 1) ∧
          ((∃ j, j ≠ i ∧ virtualValue (D i) (x i) < virtualValue (D j) (x j)) → Q x i = 0)) ∧
        ∀ K : DirectMechanism (Fin 2), K.Q = Q → ¬ IsOptimal D K := by
  have hR := uniformDist_regular one_pos
  refine ⟨fun _ => ValueDist.uniformDist 1 one_pos, fun _ => uniformDist_integrable _,
    fun _ => hR, fun x i => winProb 0 x i, fun i => measurable_winProb 0 i,
    fun x _ => winProb_mem_saleAlloc 0 x, fun x hx i => ⟨fun h _ => ?_, fun ⟨j, _, h⟩ => ?_⟩,
    fun K hK => always_sell_not_optimal (fun _ => uniformDist_integrable _) (fun _ => hR)
      fun x hx => ?_⟩
  · exact winProb_of_forall_lt (hx i).1.le fun j hj =>
      (hR.strictMonoOn.lt_iff_lt (hx j) (hx i)).1 (h j hj)
  · exact winProb_of_lt ((hR.strictMonoOn.lt_iff_lt (hx i) (hx j)).1 h)
  · rw [hK]
    exact sum_winProb ⟨0, (hx 0).1⟩

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions versus negotiations

Krishna, *Auction Theory*, §5.2.3 (pp. 73-74).

* `offerMechanism p`: a take-it-or-leave-it offer of `p` to a single buyer, who can accept or
  reject. `offerMechanism_dominant`: accepting iff the value is at least `p` is optimal.
* `equation_5_17`: the offer `r* = ψ⁻¹(0)` is an optimal way of selling to one buyer, and its
  expected revenue is `E[max {ψ(X₁), 0}] = r* (1 - F(r*))`.
* `equation_5_18`: the expected revenue of the second-price auction without a reserve price is
  `E[max {ψ(X₁), …, ψ(X_N)}]`; `equation_5_18_two` is the case of two buyers.
* `claim_5_auction_vs_negotiation`: (5.18) exceeds (5.17). The auction with one more buyer and no
  reserve price is better than every way of selling to one buyer.
  `claim_5_conditional_accept`, `claim_5_conditional_reject`: the two conditional comparisons.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### One buyer -/

/-- **p. 73** (Krishna): a take-it-or-leave-it offer at the price `p` to a single buyer. The
messages are `true` (accept) and `false` (reject). -/
def offerMechanism (p : ℝ) : Mechanism fun _ : Fin 1 => Bool where
  alloc b i := if b i then 1 else 0
  pay b i := if b i then p else 0

/-- Accept the offer iff the value is at least `p`. -/
noncomputable def acceptRule (p : ℝ) : ∀ _ : Fin 1, ℝ → Bool := fun _ x => decide (p ≤ x)

/-- **p. 73** (Krishna): accepting iff the value is at least `p` is optimal for the buyer; and the
buyer's payoff is `max {x - p, 0}`. -/
theorem offerMechanism_dominant (E : Env (Fin 1)) (p : ℝ) :
    (offerMechanism p).IsEquilibrium E (acceptRule p) ∧ ∀ i x,
      (offerMechanism p).interimPayoff E (acceptRule p) i x (acceptRule p i x) = max (x - p) 0 := by
  have := E.isProbabilityMeasure_prior
  have h : ∀ i x b, (offerMechanism p).interimPayoff E (acceptRule p) i x b =
      if b then x - p else 0 := fun i x b => by
    cases b <;> simp [Mechanism.interimPayoff, offerMechanism]
  have h2 : ∀ i x, (offerMechanism p).interimPayoff E (acceptRule p) i x (acceptRule p i x) =
      max (x - p) 0 := fun i x => by
    rw [h, acceptRule]
    by_cases hx : p ≤ x
    · simp [hx]
    · simp [hx, (not_le.1 hx).le]
  refine ⟨fun i x _ b => ?_, h2⟩
  rw [h2, h]
  cases b
  · simp
  · simp

/-- The offer at the price `p ≥ 0` has the outcome of a second-price auction with the reserve price
`p` and a single bidder. -/
theorem offerMechanism_direct {p : ℝ} (hp : 0 ≤ p) :
    (offerMechanism p).direct (acceptRule p) = secondPriceDirect (Fin 1) p := by
  have hw : ∀ x : Fin 1 → ℝ, ∀ i, winProb p x i = if p ≤ x i then 1 else 0 := fun x i => by
    split_ifs with h
    · exact winProb_of_forall_lt h fun j hj => absurd (Subsingleton.elim j i) hj
    · exact winProb_of_lt_reserve (not_le.1 h)
  have hm : ∀ x : Fin 1 → ℝ, ∀ i, max p (highestRival x i) = p := fun x i =>
    max_eq_left ((highestRival_le_iff_of_nonneg hp).2 fun j hj =>
      absurd (Subsingleton.elim j i) hj)
  have h1 : ∀ x i, ((offerMechanism p).direct (acceptRule p)).Q x i =
      (secondPriceDirect (Fin 1) p).Q x i := fun x i => by
    rw [secondPriceDirect_Q, hw]
    simp [Mechanism.direct, offerMechanism, acceptRule]
  have h2 : ∀ x i, ((offerMechanism p).direct (acceptRule p)).M x i =
      (secondPriceDirect (Fin 1) p).M x i := fun x i => by
    rw [secondPriceDirect_M, hw, hm]
    simp [Mechanism.direct, offerMechanism, acceptRule]
  have h3 := funext fun x => funext (h1 x)
  have h4 := funext fun x => funext (h2 x)
  calc (offerMechanism p).direct (acceptRule p)
      = ⟨((offerMechanism p).direct (acceptRule p)).Q,
          ((offerMechanism p).direct (acceptRule p)).M⟩ := rfl
    _ = secondPriceDirect (Fin 1) p := by rw [h3, h4]

/-- The expected revenue from the offer is `p (1 - F(p))`. -/
theorem offerMechanism_revenue (D : ValueDist) (p : ℝ) :
    ((offerMechanism p).direct (acceptRule p)).revenue (Env.ofDists fun _ => D) =
      p * (1 - D.F p) := by
  have := (Env.ofDists fun _ : Fin 1 => D).isProbabilityMeasure_prior
  have h : ∀ z, ((offerMechanism p).direct (acceptRule p)).m (Env.ofDists fun _ => D) 0 z =
      (Set.Ici p).indicator (fun _ => p) z := fun z => by
    by_cases hz : p ≤ z <;>
      simp [DirectMechanism.m, Mechanism.direct, offerMechanism, acceptRule, hz]
  rw [DirectMechanism.revenue, Fin.sum_univ_one]
  simp only [h]
  rw [integral_indicator_const _ measurableSet_Ici]
  change D.law.real (Set.Ici p) • p = _
  rw [D.law_real_Ici, smul_eq_mul, mul_comm]

variable {D : ValueDist}

theorem integrable_max_virtualValue (hD : Integrable (fun x => x) D.law) (c : ℝ) :
    Integrable (fun x => max c (virtualValue D x)) D.law := by
  have := D.isProbabilityMeasure_law
  exact (integrable_const c).sup (integrable_virtualValue D hD)

/-- **(5.17)** (Krishna, p. 73): with a single buyer the take-it-or-leave-it offer at
`r* = ψ⁻¹(0)` is an optimal mechanism. Its expected revenue is `E[max {ψ(X₁), 0}]`, which is an
upper bound for the expected revenue of every equilibrium of every mechanism in which the buyer does
not lose by participating. -/
theorem equation_5_17 (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    IsOptimal (fun _ : Fin 1 => D)
        ((offerMechanism (reservePrice D)).direct (acceptRule (reservePrice D))) ∧
      reservePrice D * (1 - D.F (reservePrice D)) = ∫ x, max (virtualValue D x) 0 ∂D.law ∧
      ∀ K, Admissible (fun _ : Fin 1 => D) K →
        K.revenue (Env.ofDists fun _ => D) ≤ ∫ x, max (virtualValue D x) 0 ∂D.law := by
  have := (Env.ofDists fun _ : Fin 1 => D).prob
  have hr := (reservePrice_spec D hD).1.1.le
  obtain ⟨h1, h2⟩ := proposition_5_4 (ι := Fin 1) hD hR
  have h3 : ∫ x, maxVirtual (fun _ : Fin 1 => D) x ∂(Env.ofDists fun _ => D).prior =
      ∫ x, max (virtualValue D x) 0 ∂D.law := by
    have h4 : ∀ x : Fin 1 → ℝ, maxVirtual (fun _ => D) x = max (virtualValue D (x 0)) 0 :=
      fun x => by
        refine le_antisymm (maxVirtual_le (le_max_right _ _) fun i => ?_)
          (max_le (le_maxVirtual (fun _ => D) x 0) (maxVirtual_nonneg _ x))
        rw [Subsingleton.elim i 0]
        exact le_max_left _ _
    simp only [h4]
    have := D.isProbabilityMeasure_law
    exact integral_comp_eval (μ := (Env.ofDists fun _ : Fin 1 => D).μ) (i := 0)
      ((integrable_virtualValue D hD).sup (integrable_const 0)).aestronglyMeasurable
  rw [offerMechanism_direct hr]
  refine ⟨h1, ?_, fun K hK => ?_⟩
  · rw [← h3, ← h2, ← offerMechanism_direct hr, offerMechanism_revenue]
  · rw [← h3, ← h2]
    exact h1.revenue_le K hK

/-! ### The second-price auction without a reserve price -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **(5.18)** (Krishna, p. 73), for any number of buyers: in the regular symmetric case the
expected revenue of the second-price auction without a reserve price is
`E[max {ψ(X₁), …, ψ(X_N)}]`. -/
theorem equation_5_18 [Nonempty ι] (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ x => x) =
      ∫ x, orderStat 1 (fun i => virtualValue D (x i)) ∂(Env.ofDists fun _ : ι => D).prior := by
  rw [← secondPriceDirect_revenue (D := fun _ => D) (fun _ => hD) le_rfl]
  have hadm := secondPriceDirect_admissible (fun _ : ι => D) le_rfl
  have h0 : ∀ i, (secondPriceDirect ι 0).m (Env.ofDists fun _ => D) i 0 = 0 := fun i => by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have h := secondPriceDirect_M_mem le_rfl (Function.update y i 0) i
    rw [Function.update_self, mul_zero] at h
    exact le_antisymm h.2 h.1
  rw [equation_5_12 (fun _ => hD) hadm.regular hadm.measurable hadm.feasible hadm.ic,
    Finset.sum_eq_zero fun i _ => h0 i, zero_add]
  refine integral_congr_ae ((ae_posSupport fun _ : ι => D).mono fun x hx => ?_)
  have h1 : ∀ i, virtualValue D (x i) * winProb 0 x i =
      orderStat 1 (fun i => virtualValue D (x i)) * winProb 0 x i := fun i => by
    by_cases h : i ∈ winners 0 x
    · rw [orderStat_one_eq_of_forall_le (x := fun i => virtualValue D (x i)) fun j =>
        (hR.strictMonoOn.le_iff_le (hx j) (hx i)).2 ((mem_winners.1 h).2 j)]
    · rw [winProb_of_notMem h, mul_zero, mul_zero]
  change ∑ i, virtualValue D (x i) * winProb 0 x i = _
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum,
    sum_winProb ⟨Classical.arbitrary ι, (hx _).1.le⟩, mul_one]

/-- For two buyers, an expectation of a function of the values as an iterated integral. -/
theorem integral_prior_two {h : ℝ → ℝ → ℝ}
    (hh : Integrable (fun x : Fin 2 → ℝ => h (x 0) (x 1)) (Env.ofDists fun _ => D).prior)
    (hm : ∀ z, AEStronglyMeasurable (h z) D.law) :
    Integrable (fun z => ∫ t, h z t ∂D.law) D.law ∧
      ∫ x, h (x 0) (x 1) ∂(Env.ofDists fun _ : Fin 2 => D).prior =
        ∫ z, ∫ t, h z t ∂D.law ∂D.law := by
  have := (Env.ofDists fun _ : Fin 2 => D).prob
  have h1 := (Env.ofDists fun _ : Fin 2 => D).integral_update 0 hh
  have h2 : ∀ z, ∫ y : Fin 2 → ℝ, h (Function.update y 0 z 0) (Function.update y 0 z 1)
      ∂(Env.ofDists fun _ => D).prior = ∫ t, h z t ∂D.law := fun z => by
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    exact integral_comp_eval (μ := (Env.ofDists fun _ : Fin 2 => D).μ) (i := 1) (hm z)
  simp only [h2] at h1
  exact h1

theorem integrable_max_two (hD : Integrable (fun x => x) D.law) :
    Integrable (fun x : Fin 2 → ℝ => max (virtualValue D (x 0)) (virtualValue D (x 1)))
      (Env.ofDists fun _ => D).prior := by
  have := (Env.ofDists fun _ : Fin 2 => D).prob
  have h : ∀ i, Integrable (fun x : Fin 2 → ℝ => virtualValue D (x i))
      (Env.ofDists fun _ => D).prior := fun i =>
    (measurePreserving_eval (Env.ofDists fun _ : Fin 2 => D).μ i).integrable_comp_of_integrable
      (integrable_virtualValue D hD)
  exact (h 0).sup (h 1)

/-- **(5.18)** (Krishna, p. 73): with two buyers the expected revenue of the second-price auction
without a reserve price is `E[max {ψ(X₁), ψ(X₂)}]`. -/
theorem equation_5_18_two (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    (secondPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ x => x) =
      ∫ x, max (virtualValue D (x 0)) (virtualValue D (x 1))
        ∂(Env.ofDists fun _ : Fin 2 => D).prior := by
  rw [equation_5_18 hD hR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine le_antisymm ((orderStat_one_le_iff _ _).2 fun i => ?_)
    (max_le (le_orderStat_one (fun i => virtualValue D (x i)) 0)
      (le_orderStat_one (fun i => virtualValue D (x i)) 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- For every value `z` of buyer 1 in the interior of the support, the second buyer raises the
expected virtual valuation of the winner strictly above that from the offer. -/
theorem max_lt_integral_max (hD : Integrable (fun x => x) D.law) (hR : Regular D) {z : ℝ}
    (hz : z ∈ openSupport D.ω) :
    max (virtualValue D z) 0 < ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law := by
  have := D.isProbabilityMeasure_law
  set c := virtualValue D z with hc
  have hi := integrable_max_virtualValue hD c
  have hψ := integrable_virtualValue D hD
  have hstrict : ∀ {g : ℝ → ℝ}, Integrable g D.law → (∀ t, g t ≤ max c (virtualValue D t)) →
      0 < D.law {t | g t < max c (virtualValue D t)} →
      ∫ t, g t ∂D.law < ∫ t, max c (virtualValue D t) ∂D.law := fun {g} hg hle hpos => by
    refine lt_of_le_of_ne (integral_mono hg hi hle) fun heq => ?_
    have h := (integral_eq_iff_of_ae_le hg hi (Filter.Eventually.of_forall hle)).1 heq
    refine hpos.ne' (measure_mono_null (fun t ht => ?_) (ae_iff.1 h))
    exact (ne_of_lt ht)
  refine max_lt ?_ ?_
  · have h1 := hstrict (integrable_const c) (fun t => le_max_left _ _) ?_
    · simpa using h1
    · refine lt_of_lt_of_le (?_ : 0 < D.law (Set.Ioi z)) (measure_mono_ae ?_)
      · refine (ENNReal.toReal_pos_iff.1 ?_).1
        rw [← measureReal_def, D.law_real_Ioi]
        exact D.one_sub_F_pos hz.2
      · filter_upwards [D.ae_mem_openSupport] with t ht hzt
        exact lt_max_of_lt_right (hR hz ht hzt)
  · have h1 := hstrict hψ (fun t => le_max_right _ _) ?_
    · rwa [equation_5_11 D hD] at h1
    · refine lt_of_lt_of_le (?_ : 0 < D.law (Set.Iio z)) (measure_mono_ae ?_)
      · refine (ENNReal.toReal_pos_iff.1 ?_).1
        rw [← measureReal_def, D.law_real_Iio]
        exact D.F_pos hz.1
      · filter_upwards [D.ae_mem_openSupport] with t ht hzt
        exact lt_max_of_lt_left (hR ht hz hzt)

/-- On every event about `X₁` with positive probability, the expectation of
`max {ψ(X₁), ψ(X₂)}` exceeds that of `max {ψ(X₁), 0}`. -/
theorem setIntegral_max_lt (hD : Integrable (fun x => x) D.law) (hR : Regular D) {S : Set ℝ}
    (hpos : 0 < D.law S) :
    ∫ z in S, max (virtualValue D z) 0 ∂D.law <
      ∫ z in S, ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law ∂D.law := by
  have := D.isProbabilityMeasure_law
  have h1 : Integrable (fun z => max (virtualValue D z) 0) D.law :=
    (integrable_virtualValue D hD).sup (integrable_const 0)
  have h2 := (integral_prior_two (D := D)
    (h := fun z t => max (virtualValue D z) (virtualValue D t)) (integrable_max_two hD)
    fun z => (integrable_max_virtualValue hD _).aestronglyMeasurable).1
  have hae : ∀ᵐ z ∂(D.law.restrict S), max (virtualValue D z) 0 <
      ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law :=
    ae_restrict_of_ae (D.ae_mem_openSupport.mono fun z hz => max_lt_integral_max hD hR hz)
  refine lt_of_le_of_ne (integral_mono_ae h1.integrableOn h2.integrableOn
    (hae.mono fun z hz => hz.le)) fun heq => ?_
  have h3 := (integral_eq_iff_of_ae_le h1.integrableOn h2.integrableOn
    (hae.mono fun z hz => hz.le)).1 heq
  have h4 : ∀ᵐ _ ∂(D.law.restrict S), False := (hae.and h3).mono fun z hz => hz.1.ne hz.2
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h4
  exact hpos.ne' h4

/-- **p. 74** (Krishna), the event that buyer 1 accepts the offer, `X₁ ≥ r*`, or equivalently
`ψ(X₁) ≥ 0`: the auction does better on it. Both sides are multiplied by the probability of the
event, which is positive. -/
theorem claim_5_conditional_accept (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    0 < D.law (Set.Ici (reservePrice D)) ∧
      (∀ x ∈ posSupport D.ω, x ∈ Set.Ici (reservePrice D) ↔ 0 ≤ virtualValue D x) ∧
      ∫ z in Set.Ici (reservePrice D), max (virtualValue D z) 0 ∂D.law =
        ∫ z in Set.Ici (reservePrice D), virtualValue D z ∂D.law ∧
      ∫ z in Set.Ici (reservePrice D), max (virtualValue D z) 0 ∂D.law <
        ∫ z in Set.Ici (reservePrice D),
          ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law ∂D.law := by
  have hr := (reservePrice_spec D hD).1
  have hpos : 0 < D.law (Set.Ici (reservePrice D)) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [← measureReal_def, D.law_real_Ici]
    exact D.one_sub_F_pos hr.2
  refine ⟨hpos, fun x hx => (virtualValue_nonneg_iff hD hR hx).symm, ?_,
    setIntegral_max_lt hD hR hpos⟩
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae D.ae_mem_openSupport, ae_restrict_mem measurableSet_Ici]
    with z hz hzr
  exact max_eq_left ((virtualValue_nonneg_iff hD hR (openSupport_subset_posSupport _ hz)).2 hzr)

/-- **p. 74** (Krishna), the event that buyer 1 rejects the offer, `X₁ < r*`: the offer earns
nothing on it, and the auction earns a positive amount in terms of virtual valuations. -/
theorem claim_5_conditional_reject (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    0 < D.law (Set.Iio (reservePrice D)) ∧
      ∫ z in Set.Iio (reservePrice D), max (virtualValue D z) 0 ∂D.law = 0 ∧
      0 < ∫ z in Set.Iio (reservePrice D),
          ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law ∂D.law := by
  have hr := (reservePrice_spec D hD).1
  have hpos : 0 < D.law (Set.Iio (reservePrice D)) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [← measureReal_def, D.law_real_Iio]
    exact D.F_pos hr.1
  have h0 : ∫ z in Set.Iio (reservePrice D), max (virtualValue D z) 0 ∂D.law = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae D.ae_mem_openSupport, ae_restrict_mem measurableSet_Iio]
      with z hz hzr
    refine max_eq_right (le_of_lt ?_)
    by_contra h
    exact absurd ((virtualValue_nonneg_iff hD hR (openSupport_subset_posSupport _ hz)).1
      (not_lt.1 h)) (not_le.2 hzr)
  exact ⟨hpos, h0, h0 ▸ setIntegral_max_lt hD hR hpos⟩

/-- **p. 74** (Krishna): (5.18) exceeds (5.17). The second-price auction with two buyers and no
reserve price has a higher expected revenue than every incentive compatible and individually
rational mechanism for a single buyer, in particular than the optimal take-it-or-leave-it offer. -/
theorem claim_5_auction_vs_negotiation (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    ∫ x, max (virtualValue D x) 0 ∂D.law <
        ∫ x, max (virtualValue D (x 0)) (virtualValue D (x 1))
          ∂(Env.ofDists fun _ : Fin 2 => D).prior ∧
      ∀ K, Admissible (fun _ : Fin 1 => D) K → K.revenue (Env.ofDists fun _ => D) <
        (secondPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ x => x) := by
  have := D.isProbabilityMeasure_law
  have h1 : ∫ x, max (virtualValue D x) 0 ∂D.law <
      ∫ x, max (virtualValue D (x 0)) (virtualValue D (x 1))
        ∂(Env.ofDists fun _ : Fin 2 => D).prior := by
    rw [(integral_prior_two (D := D)
      (h := fun z t => max (virtualValue D z) (virtualValue D t)) (integrable_max_two hD)
      fun z => (integrable_max_virtualValue hD _).aestronglyMeasurable).2]
    have := setIntegral_max_lt hD hR (S := Set.univ) (by simp)
    simpa only [Measure.restrict_univ] using this
  refine ⟨h1, fun K hK => ?_⟩
  rw [equation_5_18_two hD hR]
  exact ((equation_5_17 hD hR).2.2 K hK).trans_lt h1

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficient mechanisms: VCG

Krishna, *Auction Theory*, §5.3 and §5.3.1 (pp. 75-76).

The setup is slightly more general than in the text: the feasible allocations are an arbitrary set
`A` of vectors with entries in `[-1, 1]`, so that the results apply to the sale of an object
(`saleAlloc`), to bilateral trade (§5.3.3) and to the problems at the end of the chapter.

* `IsEfficientRule E A Q`: (5.19). `welfare`, `welfareOthers`: (5.20), (5.21). `expWelfare E Q i z`:
  `E[W(z, X_{-i})]`.
* `vcg E Q`: the VCG mechanism, (5.22). `vcgAt s Q` is the version in which the lowest type `α_i` is
  replaced by a type `s_i`.
* `vcgAt_dominant`: truth-telling is weakly dominant; `vcg_payoff`, `vcg_isIC`, `vcg_isIR`,
  `vcg_convex_monotone`: the properties of `U_i^V`.
* `efficient_payoff_eq`: in every efficient and incentive compatible mechanism
  `U_i(x) = U_i(s) + E[W(x, X_{-i})] - E[W(s, X_{-i})]`, however ties are broken.
* `proposition_5_5`: VCG maximises the expected payments.

The means of the values are assumed to be finite.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι]

/-! ### Efficient allocation rules -/

/-- The feasible quantities are bounded by `1` in absolute value. -/
def BoundedAlloc (A : Set (ι → ℝ)) : Prop := ∀ a ∈ A, ∀ i, |a i| ≤ 1

/-- The feasible quantities are nonnegative. -/
def NonnegAlloc (A : Set (ι → ℝ)) : Prop := ∀ a ∈ A, ∀ i, 0 ≤ a i

theorem saleAlloc_bounded : BoundedAlloc (saleAlloc ι) := fun a ha i => by
  rw [abs_of_nonneg (ha.1 i)]; exact saleAlloc_le_one ha i

theorem saleAlloc_nonneg : NonnegAlloc (saleAlloc ι) := fun _ ha => ha.1

/-- **(5.20)** (Krishna, p. 75): social welfare `W(x) = ∑ Q_j(x) x_j`. -/
def welfare (Q : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ j, Q x j * x j

/-- **(5.19)** (Krishna, p. 75): an allocation rule is efficient if at every profile of values it
maximises social welfare over the feasible allocations. -/
structure IsEfficientRule (E : Env ι) (A : Set (ι → ℝ)) (Q : (ι → ℝ) → ι → ℝ) : Prop where
  meas : ∀ i, Measurable fun x => Q x i
  mem : ∀ x, E.IsProfile x → Q x ∈ A
  opt : ∀ x, E.IsProfile x → ∀ a ∈ A, ∑ j, a j * x j ≤ welfare Q x

variable [DecidableEq ι]

/-- **(5.21)** (Krishna, p. 75): the welfare of the agents other than `i`,
`W_{-i}(x) = ∑_{j ≠ i} Q_j(x) x_j`. -/
def welfareOthers (Q : (ι → ℝ) → ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, Q x j * x j

theorem welfare_eq_add (Q : (ι → ℝ) → ι → ℝ) (i : ι) (x : ι → ℝ) :
    welfare Q x = Q x i * x i + welfareOthers Q i x :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

/-- The expected welfare `E[W(z, X_{-i})]` when agent `i` has the value `z`. -/
noncomputable def expWelfare (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  ∫ y, welfare Q (Function.update y i z) ∂E.prior

variable {E : Env ι} {A : Set (ι → ℝ)} {Q Q' : (ι → ℝ) → ι → ℝ}

omit [DecidableEq ι] in
/-- All efficient rules have the same welfare. -/
theorem welfare_congr (hQ : IsEfficientRule E A Q) (hQ' : IsEfficientRule E A Q') {x : ι → ℝ}
    (hx : E.IsProfile x) : welfare Q x = welfare Q' x :=
  le_antisymm (hQ'.opt x hx _ (hQ.mem x hx)) (hQ.opt x hx _ (hQ'.mem x hx))

theorem expWelfare_congr (hQ : IsEfficientRule E A Q) (hQ' : IsEfficientRule E A Q') {i : ι}
    {z : ℝ} (hz : z ∈ E.X i) : expWelfare E Q i z = expWelfare E Q' i z :=
  integral_congr_ae ((E.ae_isProfile_update hz).mono fun _ hy => welfare_congr hQ hQ' hy)

/-- The welfare that the allocation at the report `z` has at the value `x`. -/
theorem sum_update_eq (Q : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    ∑ j, Q (Function.update y i z) j * Function.update y i x j =
      Q (Function.update y i z) i * x + welfareOthers Q i (Function.update y i z) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, welfareOthers]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `Q_i(z, y_{-i})` is a slope of the welfare in agent `i`'s value at `z`. -/
theorem IsEfficientRule.slope (hQ : IsEfficientRule E A Q) {y : ι → ℝ} (hy : E.IsProfile y) {i : ι}
    {x z : ℝ} (hx : x ∈ E.X i) (hz : z ∈ E.X i) :
    welfare Q (Function.update y i z) + Q (Function.update y i z) i * (x - z) ≤
      welfare Q (Function.update y i x) := by
  have h := hQ.opt _ (Env.isProfile_update hy hx) _ (hQ.mem _ (Env.isProfile_update hy hz))
  rw [sum_update_eq] at h
  rw [welfare_eq_add Q i, Function.update_self]
  linarith

/-! ### Integrability -/

theorem integrable_update_eval (hE : E.FiniteMeans) (i : ι) (z : ℝ) (j : ι) :
    Integrable (fun y : ι → ℝ => Function.update y i z j) E.prior := by
  have := E.isProbabilityMeasure_prior
  by_cases h : j = i
  · subst h; simp
  · simpa only [Function.update_of_ne h] using Env.integrable_eval hE j

omit [Fintype ι] in
theorem measurable_update_const (i : ι) (z : ℝ) :
    Measurable fun y : ι → ℝ => Function.update y i z := measurable_update_left

/-- A bounded allocation times a value is integrable, also when agent `i`'s value is fixed. -/
theorem integrable_alloc_mul_update (hE : E.FiniteMeans) (hm : ∀ i, Measurable fun x => Q x i)
    (hb : ∀ x, E.IsProfile x → ∀ i, |Q x i| ≤ 1) {i : ι} {z : ℝ} (hz : z ∈ E.X i) (j : ι) (t : ℝ) :
    Integrable (fun y => Q (Function.update y i z) j * Function.update y i t j) E.prior := by
  refine (integrable_update_eval hE i t j).bdd_mul (c := 1)
    ((hm j).comp (measurable_update_const i z)).aestronglyMeasurable ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy using hb _ hy j

omit [DecidableEq ι] in
theorem integrable_alloc_mul (hE : E.FiniteMeans)
    (hm : ∀ i, AEStronglyMeasurable (fun x => Q x i) E.prior)
    (hb : ∀ x, E.IsProfile x → ∀ i, |Q x i| ≤ 1) (j : ι) :
    Integrable (fun x : ι → ℝ => Q x j * x j) E.prior := by
  refine (Env.integrable_eval hE j).bdd_mul (c := 1) (hm j) ?_
  filter_upwards [E.ae_isProfile] with y hy using hb _ hy j

omit [DecidableEq ι] in
theorem IsEfficientRule.bdd (hQ : IsEfficientRule E A Q) (hA : BoundedAlloc A) :
    ∀ x, E.IsProfile x → ∀ i, |Q x i| ≤ 1 := fun x hx i => hA _ (hQ.mem x hx) i

theorem integrable_welfare_update (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {i : ι} {z : ℝ} (hz : z ∈ E.X i) :
    Integrable (fun y => welfare Q (Function.update y i z)) E.prior :=
  integrable_finsetSum _ fun j _ => integrable_alloc_mul_update hE hQ.meas (hQ.bdd hA) hz j z

omit [DecidableEq ι] in
theorem integrable_welfare (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) : Integrable (welfare Q) E.prior :=
  integrable_finsetSum _ fun j _ => integrable_alloc_mul hE
    (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) j

theorem integrable_welfareOthers_update (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {i : ι} {z : ℝ} (hz : z ∈ E.X i) :
    Integrable (fun y => welfareOthers Q i (Function.update y i z)) E.prior :=
  integrable_finsetSum _ fun j _ => integrable_alloc_mul_update hE hQ.meas (hQ.bdd hA) hz j z

theorem integrable_alloc_update (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q) {i : ι} {z : ℝ}
    (hz : z ∈ E.X i) : Integrable (fun y => Q (Function.update y i z) i) E.prior := by
  have := E.isProbabilityMeasure_prior
  refine Integrable.of_bound (C := 1)
    ((hQ.meas i).comp (measurable_update_const i z)).aestronglyMeasurable ?_
  filter_upwards [E.ae_isProfile_update hz] with y hy using hQ.bdd hA _ hy i

/-- The expected welfare is an integrable function of agent `i`'s value, and its mean is the
expected welfare. -/
theorem integrable_expWelfare (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) :
    Integrable (expWelfare E Q i) (E.μ i) ∧
      ∫ x, welfare Q x ∂E.prior = ∫ z, expWelfare E Q i z ∂(E.μ i) :=
  E.integral_update i (integrable_welfare hE hA hQ)

/-- `E[W(z, X_{-i})]` splits into agent `i`'s part and that of the others. -/
theorem expWelfare_split (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {i : ι} {z : ℝ} (hz : z ∈ E.X i) : expWelfare E Q i z =
      (DirectMechanism.mk Q 0).q E i z * z +
        ∫ y, welfareOthers Q i (Function.update y i z) ∂E.prior := by
  have h : ∀ y, welfare Q (Function.update y i z) = Q (Function.update y i z) i * z +
      welfareOthers Q i (Function.update y i z) := fun y => by
    rw [welfare_eq_add Q i, Function.update_self]
  simp only [expWelfare, h]
  rw [integral_add ((integrable_alloc_update hA hQ hz).mul_const z)
    (integrable_welfareOthers_update hE hA hQ hz), integral_mul_const]
  rfl

/-! ### The VCG mechanism -/

/-- The VCG mechanism with base types `s_i`: agent `i` pays the difference between the welfare when
his value is `s_i` and the welfare of the others at the reports. -/
def vcgAt (s : ι → ℝ) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  Q := Q
  M x i := welfare Q (Function.update x i (s i)) - welfareOthers Q i x

/-- **(5.22)** (Krishna, p. 75): the VCG mechanism, `M_i^V(x) = W(α_i, x_{-i}) - W_{-i}(x)`. -/
def vcg (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι := vcgAt E.lo Q

theorem equation_5_22 (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι) :
    (vcg E Q).M x i = welfare Q (Function.update x i (E.lo i)) - welfareOthers Q i x := rfl

/-- **p. 76** (Krishna): the payoff from the report `z` at the value `x` in the VCG mechanism is
`∑ Q_j(z, x_{-i}) x_j - W(s_i, x_{-i})`. -/
theorem vcgAt_payoff_report (s : ι → ℝ) (Q : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) (i : ι) (x z : ℝ) :
    (vcgAt s Q).Q (Function.update y i z) i * x - (vcgAt s Q).M (Function.update y i z) i =
      ∑ j, Q (Function.update y i z) j * Function.update y i x j -
        welfare Q (Function.update y i (s i)) := by
  rw [sum_update_eq]
  simp only [vcgAt, Function.update_idem]
  ring

/-- **p. 76** (Krishna): truth-telling is a weakly dominant strategy in the VCG mechanism: whatever
the others report, no report gives a higher payoff than the truth. The payoff at the truth is
`W(x) - W(α_i, x_{-i})`. -/
theorem vcgAt_dominant (hQ : IsEfficientRule E A Q) (s : ι → ℝ) {y : ι → ℝ} (hy : E.IsProfile y)
    {i : ι} {x z : ℝ} (hx : x ∈ E.X i) (hz : z ∈ E.X i) :
    (vcgAt s Q).Q (Function.update y i z) i * x - (vcgAt s Q).M (Function.update y i z) i ≤
        (vcgAt s Q).Q (Function.update y i x) i * x - (vcgAt s Q).M (Function.update y i x) i ∧
      (vcgAt s Q).Q (Function.update y i x) i * x - (vcgAt s Q).M (Function.update y i x) i =
        welfare Q (Function.update y i x) - welfare Q (Function.update y i (s i)) := by
  rw [vcgAt_payoff_report, vcgAt_payoff_report]
  exact ⟨sub_le_sub_right (hQ.opt _ (Env.isProfile_update hy hx) _
    (hQ.mem _ (Env.isProfile_update hy hz))) _, rfl⟩

theorem vcgAt_isRegular (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) : (vcgAt s Q).IsRegular E := by
  refine ⟨fun i z hz => integrable_alloc_update hA hQ hz, fun i z hz => ?_⟩
  simp only [vcgAt, Function.update_idem]
  exact (integrable_welfare_update hE hA hQ (hs i)).sub
    (integrable_welfareOthers_update hE hA hQ hz)

/-- **p. 76** (Krishna): the VCG mechanism is incentive compatible. -/
theorem vcgAt_isIC (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) : (vcgAt s Q).IsIC E := by
  intro i x hx z hz
  have hreg := vcgAt_isRegular hE hA hQ hs
  refine integral_mono_ae (((hreg.allocInt i z hz).mul_const x).sub (hreg.payInt i z hz))
    (((hreg.allocInt i x hx).mul_const x).sub (hreg.payInt i x hx)) ?_
  filter_upwards [E.ae_isProfile] with y hy using (vcgAt_dominant hQ s hy hx hz).1

/-- **p. 76** (Krishna): `U_i^V(x_i) = E[W(x_i, X_{-i}) - W(α_i, X_{-i})]`. -/
theorem vcgAt_payoff (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) {i : ι} {x : ℝ} (hx : x ∈ E.X i) :
    (vcgAt s Q).payoff E i x = expWelfare E Q i x - expWelfare E Q i (s i) := by
  rw [expWelfare, expWelfare, ← integral_sub (integrable_welfare_update hE hA hQ hx)
    (integrable_welfare_update hE hA hQ (hs i))]
  refine integral_congr_ae (E.ae_isProfile.mono fun y hy => ?_)
  exact (vcgAt_dominant hQ s hy hx hx).2

/-- If agent `i` never gets a negative quantity, `E[W(z, X_{-i})]` is nondecreasing in `z`. -/
theorem expWelfare_monotoneOn (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hN : NonnegAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) : MonotoneOn (expWelfare E Q i) (E.X i) := by
  intro z hz x hx hzx
  refine integral_mono_ae (integrable_welfare_update hE hA hQ hz)
    (integrable_welfare_update hE hA hQ hx) ?_
  filter_upwards [E.ae_isProfile] with y hy
  have h1 := hQ.slope hy hx hz
  have h2 := mul_nonneg (hN _ (hQ.mem _ (Env.isProfile_update hy hz)) i) (sub_nonneg.2 hzx)
  linarith

/-- **p. 76** (Krishna): `U_i^V` is convex and nondecreasing, and `U_i^V(α_i) = 0`. That it is
nondecreasing uses that the quantities are nonnegative; the values may be negative. -/
theorem vcg_convex_monotone (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hN : NonnegAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) :
    ConvexOn ℝ (E.X i) ((vcg E Q).payoff E i) ∧ MonotoneOn ((vcg E Q).payoff E i) (E.X i) ∧
      (vcg E Q).payoff E i (E.lo i) = 0 := by
  have hs : E.IsProfile E.lo := E.lo_mem
  refine ⟨(vcgAt_isIC hE hA hQ hs).convexOn_payoff (vcgAt_isRegular hE hA hQ hs) i,
    fun z hz x hx hzx => ?_, ?_⟩
  · rw [vcg, vcgAt_payoff hE hA hQ hs hz, vcgAt_payoff hE hA hQ hs hx]
    exact sub_le_sub_right (expWelfare_monotoneOn hE hA hN hQ i hz hx hzx) _
  · rw [vcg, vcgAt_payoff hE hA hQ hs (E.lo_mem i), sub_self]

/-- **p. 76** (Krishna): the VCG mechanism is incentive compatible and individually rational. -/
theorem claim_5_vcg (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hN : NonnegAlloc A)
    (hQ : IsEfficientRule E A Q) :
    (vcg E Q).IsRegular E ∧ (vcg E Q).IsIC E ∧ (vcg E Q).IsIR E := by
  have hs : E.IsProfile E.lo := E.lo_mem
  refine ⟨vcgAt_isRegular hE hA hQ hs, vcgAt_isIC hE hA hQ hs, fun i x hx => ?_⟩
  obtain ⟨-, h1, h2⟩ := vcg_convex_monotone hE hA hN hQ i
  rw [← h2]
  exact h1 (E.lo_mem i) hx (E.lo_le hx)

/-! ### All efficient mechanisms -/

/-- In every efficient and incentive compatible mechanism the payoff functions are
`U_i(x) = U_i(s) + E[W(x, X_{-i})] - E[W(s, X_{-i})]`. Two such mechanisms may break ties
differently. -/
theorem efficient_payoff_eq (hE : E.FiniteMeans) (hA : BoundedAlloc A) {K : DirectMechanism ι}
    (hK : K.IsRegular E) (hIC : K.IsIC E) (hQ : IsEfficientRule E A K.Q) {i : ι} {s x : ℝ}
    (hs : s ∈ E.X i) (hx : x ∈ E.X i) :
    K.payoff E i x = K.payoff E i s + expWelfare E K.Q i x - expWelfare E K.Q i s := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  obtain ⟨c, hc⟩ := DirectMechanism.payoff_equivalence hK (vcgAt_isRegular hE hA hQ hlo) hIC
    (vcgAt_isIC hE hA hQ hlo) (i := i) fun z _ => rfl
  have h1 := (hc x hx).1
  have h2 := (hc s hs).1
  rw [vcgAt_payoff hE hA hQ hlo hx] at h1
  rw [vcgAt_payoff hE hA hQ hlo hs] at h2
  linarith

/-- If two functions on an interval are both slopes of the same function, they differ at countably
many points only. -/
theorem slopes_countable {X : Set ℝ} (hX : X.OrdConnected) {q q' : ℝ → ℝ} (hq : MonotoneOn q X)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, x < y → q' x ≤ q y) (h2 : ∀ x ∈ X, ∀ y ∈ X, x < y → q x ≤ q' y) :
    {x ∈ X | q x ≠ q' x}.Countable := by
  have hmax : {x ∈ X | ∀ y ∈ X, y ≤ x}.Subsingleton := fun x hx y hy =>
    le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hmin : {x ∈ X | ∀ y ∈ X, x ≤ y}.Subsingleton := fun x hx y hy =>
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  refine ((hq.countable_not_continuousWithinAt.union hmax.countable).union
    hmin.countable).mono fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not, not_forall, not_le,
    exists_prop] at hn
  obtain ⟨⟨hc, hM⟩, hm⟩ := hn
  have hc := hc hx.1
  obtain ⟨b, hb, hxb⟩ := hM hx.1
  obtain ⟨a, ha, hax⟩ := hm hx.1
  refine hx.2 (le_antisymm ?_ ?_)
  · have h3 : Filter.Tendsto q (nhdsWithin x (Set.Ioo a x)) (nhds (q x)) :=
      hc.mono_left (nhdsWithin_mono _ fun t ht => hX.out ha hx.1 ⟨ht.1.le, ht.2.le⟩)
    rw [nhdsWithin_Ioo_eq_nhdsLT hax] at h3
    refine le_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsLT hax] with t ht
      using h2 t (hX.out ha hx.1 ⟨ht.1.le, ht.2.le⟩) x hx.1 ht.2
  · have h3 : Filter.Tendsto q (nhdsWithin x (Set.Ioo x b)) (nhds (q x)) :=
      hc.mono_left (nhdsWithin_mono _ fun t ht => hX.out hx.1 hb ⟨ht.1.le, ht.2.le⟩)
    rw [nhdsWithin_Ioo_eq_nhdsGT hxb] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsGT hxb] with t ht
      using h1 x hx.1 t (hX.out hx.1 hb ⟨ht.1.le, ht.2.le⟩) ht.1

/-- The probabilities `q_i` of any two efficient rules agree except at countably many values. -/
theorem efficient_q_countable (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (hQ' : IsEfficientRule E A Q') (i : ι) :
    {x ∈ E.X i | (vcg E Q).q E i x ≠ (vcg E Q').q E i x}.Countable := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  have hr := vcgAt_isRegular hE hA hQ hlo
  have hr' := vcgAt_isRegular hE hA hQ' hlo
  have hic := vcgAt_isIC hE hA hQ hlo
  have hic' := vcgAt_isIC hE hA hQ' hlo
  have hU : ∀ x ∈ E.X i, (vcgAt E.lo Q).payoff E i x = (vcgAt E.lo Q').payoff E i x :=
    fun x hx => by
      rw [vcgAt_payoff hE hA hQ hlo hx, vcgAt_payoff hE hA hQ' hlo hx,
        expWelfare_congr hQ hQ' hx, expWelfare_congr hQ hQ' (E.lo_mem i)]
  refine slopes_countable (E.ordConnected i) (hic.monotoneOn_q hr i) (fun x hx y hy hxy => ?_)
    fun x hx y hy hxy => ?_
  · have h1 := (DirectMechanism.equation_5_5 hr').1 hic' i x hx y hy
    have h2 := (DirectMechanism.equation_5_5 hr).1 hic i y hy x hx
    rw [hU x hx, hU y hy] at h2
    change (vcgAt E.lo Q').q E i x ≤ (vcgAt E.lo Q).q E i y
    nlinarith
  · have h1 := (DirectMechanism.equation_5_5 hr).1 hic i x hx y hy
    have h2 := (DirectMechanism.equation_5_5 hr').1 hic' i y hy x hx
    rw [hU x hx, hU y hy] at h1
    change (vcgAt E.lo Q).q E i x ≤ (vcgAt E.lo Q').q E i y
    nlinarith

/-- **Proposition 5.5** (Krishna, p. 76). Let `K` be an efficient, incentive compatible and
individually rational mechanism. Its payoffs are at least those of the VCG mechanism at every value.
With the same allocation rule its expected payments are at most those of the VCG mechanism at every
value; if `K` breaks ties in another way, this holds at all but countably many values. -/
theorem proposition_5_5 (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {K : DirectMechanism ι} (hK : K.IsRegular E) (hKe : IsEfficientRule E A K.Q)
    (hIC : K.IsIC E) (hIR : K.IsIR E) (i : ι) :
    (∀ x ∈ E.X i, (vcg E Q).payoff E i x ≤ K.payoff E i x) ∧
      (∀ x ∈ E.X i, K.m E i x ≤ (vcg E K.Q).m E i x) ∧
      {x ∈ E.X i | (vcg E Q).m E i x < K.m E i x}.Countable := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  have h1 : ∀ {Q₀}, IsEfficientRule E A Q₀ → ∀ x ∈ E.X i,
      (vcg E Q₀).payoff E i x ≤ K.payoff E i x := fun hQ₀ x hx => by
    rw [vcg, vcgAt_payoff hE hA hQ₀ hlo hx, efficient_payoff_eq hE hA hK hIC hKe (E.lo_mem i) hx,
      expWelfare_congr hQ₀ hKe hx, expWelfare_congr hQ₀ hKe (E.lo_mem i)]
    linarith [hIR i _ (E.lo_mem i)]
  have h2 : ∀ {Q₀}, IsEfficientRule E A Q₀ → ∀ x ∈ E.X i,
      (vcg E Q₀).q E i x = K.q E i x → K.m E i x ≤ (vcg E Q₀).m E i x := fun {Q₀} hQ₀ x hx heq => by
    have h3 : (vcgAt E.lo Q₀).payoff E i x ≤ K.payoff E i x := h1 hQ₀ x hx
    rw [DirectMechanism.payoff_eq (vcgAt_isRegular hE hA hQ₀ hlo) hx,
      DirectMechanism.payoff_eq hK hx] at h3
    change (vcg E Q₀).q E i x * x - (vcg E Q₀).m E i x ≤ _ at h3
    rw [heq] at h3
    linarith
  refine ⟨h1 hQ, fun x hx => h2 hKe x hx rfl, ?_⟩
  refine (efficient_q_countable hE hA hQ hKe i).mono fun x hx => ?_
  refine ⟨hx.1, fun h => ?_⟩
  exact absurd (h2 hQ x hx.1 h) (not_le.2 hx.2)

/-- For every incentive compatible mechanism with bounded quantities, the expected revenue is the
expected welfare of its allocation rule minus the agents' expected payoffs. -/
theorem revenue_eq_welfare (hE : E.FiniteMeans) {K : DirectMechanism ι} (hK : K.IsRegular E)
    (hm : K.IsMeasurable E) (hb : ∀ x, E.IsProfile x → ∀ i, |K.Q x i| ≤ 1) (hIC : K.IsIC E) :
    (∀ i, Integrable (K.payoff E i) (E.μ i)) ∧
      K.revenue E = ∫ x, welfare K.Q x ∂E.prior - ∑ i, ∫ z, K.payoff E i z ∂(E.μ i) := by
  have := E.prob
  have := E.isProbabilityMeasure_prior
  have hq : ∀ i, ∀ z ∈ E.X i, |K.q E i z| ≤ 1 := fun i z hz => by
    have h := norm_integral_le_of_norm_le_const (μ := E.prior) (C := 1)
      (f := fun y => K.Q (Function.update y i z) i)
      ((E.ae_isProfile_update hz).mono fun y hy => hb _ hy i)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hU : ∀ i, Integrable (K.payoff E i) (E.μ i) := fun i => by
    have hlip : ∀ x ∈ E.X i, ∀ y ∈ E.X i, |K.payoff E i y - K.payoff E i x| ≤ 1 * |y - x| :=
      fun x hx y hy => hIC.payoff_lipschitz hK (hq i) hx hy
    have hcont : ContinuousOn (K.payoff E i) (E.X i) :=
      (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq]; simpa using hlip y hy x hx).continuousOn
    have hmeas : AEStronglyMeasurable (K.payoff E i) (E.μ i) := by
      have h := hcont.aestronglyMeasurable (μ := E.μ i) (E.measurableSet_X i)
      rwa [Measure.restrict_eq_self_of_ae_mem (E.carried i)] at h
    refine Integrable.mono' (((hE i).sub (integrable_const (E.lo i))).abs.add
      (integrable_const |K.payoff E i (E.lo i)|)) hmeas ((E.carried i).mono fun x hx => ?_)
    have h := hlip _ (E.lo_mem i) x hx
    rw [one_mul] at h
    calc ‖K.payoff E i x‖ = |(K.payoff E i x - K.payoff E i (E.lo i)) +
          K.payoff E i (E.lo i)| := by rw [Real.norm_eq_abs]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left h _)
  refine ⟨hU, ?_⟩
  have hQx := fun i => integrable_alloc_mul hE hm hb i
  have h1 : ∀ i, ∫ z, K.m E i z ∂(E.μ i) =
      ∫ x, K.Q x i * x i ∂E.prior - ∫ z, K.payoff E i z ∂(E.μ i) := fun i => by
    obtain ⟨h2, h3⟩ := E.integral_update i (hQx i)
    rw [h3, ← integral_sub h2 (hU i)]
    refine integral_congr_ae ((E.carried i).mono fun z hz => ?_)
    simp only [Function.update_self, integral_mul_const]
    rw [DirectMechanism.payoff_eq hK hz]
    change _ = K.q E i z * z - _
    ring
  rw [DirectMechanism.revenue, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
  congr 1
  exact (integral_finsetSum _ fun i _ => hQx i).symm

/-- **Proposition 5.5** (Krishna, p. 76) for the ex ante expected payments: the VCG mechanism
maximises `E[m_i(X_i)]` for each agent, for any tie-breaking, if the values have no atoms (in the
text they have densities). The total expected payment is maximal without that condition. -/
theorem proposition_5_5_exAnte (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {K : DirectMechanism ι} (hK : K.IsRegular E)
    (hKe : IsEfficientRule E A K.Q) (hIC : K.IsIC E) (hIR : K.IsIR E) :
    (∀ i, (∀ x, E.μ i {x} = 0) → Integrable (K.m E i) (E.μ i) →
        ∫ x, K.m E i x ∂(E.μ i) ≤ ∫ x, (vcg E Q).m E i x ∂(E.μ i)) ∧
      K.revenue E ≤ (vcg E Q).revenue E := by
  have hlo : E.IsProfile E.lo := E.lo_mem
  have hVr := vcgAt_isRegular hE hA hQ hlo
  have hVic := vcgAt_isIC hE hA hQ hlo
  have hV := revenue_eq_welfare (K := vcgAt E.lo Q) hE hVr
    (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) hVic
  have hKr := revenue_eq_welfare hE hK (fun i => (hKe.meas i).aestronglyMeasurable)
    (hKe.bdd hA) hIC
  have h55 := fun i => proposition_5_5 hE hA hQ hK hKe hIC hIR i
  refine ⟨fun i hna hmi => ?_, ?_⟩
  · have hVm : Integrable ((vcg E Q).m E i) (E.μ i) := by
      have hint := (E.integral_update i (integrable_alloc_mul hE
        (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) i)).1
      refine (hint.sub (hV.1 i)).congr ((E.carried i).mono fun z hz => ?_)
      simp only [Pi.sub_apply, Function.update_self, integral_mul_const]
      rw [DirectMechanism.payoff_eq hVr hz]
      change (vcgAt E.lo Q).q E i z * z - _ = _
      rw [vcg]
      ring
    refine integral_mono_ae hmi hVm ?_
    have h0 : E.μ i {x ∈ E.X i | (vcg E Q).m E i x < K.m E i x} = 0 := by
      rw [← Set.biUnion_of_singleton {x ∈ E.X i | (vcg E Q).m E i x < K.m E i x}]
      exact (measure_biUnion_null_iff (h55 i).2.2).2 fun x _ => hna x
    filter_upwards [E.carried i, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hn
    by_contra hlt
    exact hn ⟨hx, not_le.1 hlt⟩
  · rw [hKr.2, vcg, hV.2]
    have h1 : ∫ x, welfare K.Q x ∂E.prior = ∫ x, welfare (vcgAt E.lo Q).Q x ∂E.prior :=
      integral_congr_ae (E.ae_isProfile.mono fun x hx => welfare_congr hKe hQ hx)
    rw [h1]
    refine sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _
    exact integral_mono_ae (hV.1 i) (hKr.1 i) ((E.carried i).mono fun x hx => (h55 i).1 x hx)

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Budget balance: the AGV mechanism

Krishna, *Auction Theory*, §5.3.2 (pp. 77-79).

* `agv E Q`: the Arrow-d'Aspremont-Gérard-Varet mechanism, (5.23). `agv_balanced`: the payments add
  up to zero at every profile. `agv_isIC`: it is incentive compatible.
* `proposition_5_6`: an efficient, incentive compatible and individually rational mechanism that
  balances the budget exists iff the VCG mechanism has a nonnegative expected surplus.
  `proposition_5_6_general` is the version for feasible sets with negative quantities, where the
  VCG mechanism is based on the types with the lowest payoff instead of the lowest types.

"Results in an expected surplus" means that the expected surplus is nonnegative, as in the proof in
the text. The payments of the mechanisms are assumed to have finite expectations. The equation
`agv_balanced` also holds for a single agent, for whom `1 / (N - 1)` is read as `0`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expected welfare of the others, `E[W_{-i}(z, X_{-i})]`, when agent `i` reports `z`. -/
noncomputable def expOthers (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  ∫ y, welfareOthers Q i (Function.update y i z) ∂E.prior

/-- **(5.23)** (Krishna, p. 77): the AGV or "expected externality" mechanism. The payments are
`M_i^A(x) = (N - 1)⁻¹ ∑_{j ≠ i} E[W_{-j}(x_j, X_{-j})] - E[W_{-i}(x_i, X_{-i})]`. -/
noncomputable def agv (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) : DirectMechanism ι where
  Q := Q
  M x i := ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, expOthers E Q j (x j) -
    expOthers E Q i (x i)

variable {E : Env ι} {A : Set (ι → ℝ)} {Q : (ι → ℝ) → ι → ℝ}

/-- **p. 77** (Krishna): the AGV mechanism balances the budget at every profile. -/
theorem agv_balanced (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    ∑ i, (agv E Q).M x i = 0 := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, expOthers E Q j (x j) =
      ∑ j, expOthers E Q j (x j) - expOthers E Q i (x i) := fun i =>
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
  simp only [agv, h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  by_cases hN : (Fintype.card ι : ℝ) - 1 = 0
  · have hc : Fintype.card ι = 1 := by
      have : (Fintype.card ι : ℝ) = 1 := by linarith
      exact_mod_cast this
    have hs : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hc.le
    have h0 : ∀ i z, expOthers E Q i z = 0 := fun i z => by
      have : (Finset.univ.erase i : Finset ι) = ∅ := by
        ext j; simp [Subsingleton.elim j i]
      simp [expOthers, welfareOthers, this]
    simp [h0]
  · field_simp
    ring

theorem expOthers_integrable (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (i : ι) : Integrable (expOthers E Q i) (E.μ i) :=
  (E.integral_update i (h := welfareOthers Q i) (integrable_finsetSum _ fun j _ =>
    integrable_alloc_mul hE (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) j)).1

theorem expOthers_integrable_prior (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) (j : ι) :
    Integrable (fun x : ι → ℝ => expOthers E Q j (x j)) E.prior := by
  have := E.prob
  exact (measurePreserving_eval E.μ j).integrable_comp_of_integrable
    (expOthers_integrable hE hA hQ j)

/-- The constant `c_i^A` of p. 78, `(N - 1)⁻¹ ∑_{j ≠ i} E[W_{-j}(X)]`. -/
noncomputable def agvConst (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (i : ι) : ℝ :=
  ∫ y, ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j) ∂E.prior

theorem agv_M_update (E : Env ι) (Q : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) (i : ι) (z : ℝ) :
    (agv E Q).M (Function.update y i z) i =
      ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j) -
        expOthers E Q i z := by
  simp only [agv, Function.update_self]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The payments of the AGV mechanism have finite expectations. -/
theorem agv_M_integrable (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    (i : ι) : Integrable (fun x => (agv E Q).M x i) E.prior :=
  ((integrable_finsetSum _ fun j _ => expOthers_integrable_prior hE hA hQ j).const_mul _).sub
    (expOthers_integrable_prior hE hA hQ i)

theorem agv_isRegular (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q) :
    (agv E Q).IsRegular E := by
  have := E.isProbabilityMeasure_prior
  refine ⟨fun i z hz => integrable_alloc_update hA hQ hz, fun i z _ => ?_⟩
  simp only [agv_M_update]
  exact ((integrable_finsetSum _ fun j _ => expOthers_integrable_prior hE hA hQ j).const_mul
    _).sub (integrable_const _)

/-- **p. 77** (Krishna): the expected payoff from the report `z` at the value `x` in the AGV
mechanism is `E[Q_i(z, X_{-i}) x + W_{-i}(z, X_{-i})]` minus a constant. -/
theorem agv_interimPayoff (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {i : ι} (x : ℝ) {z : ℝ} (hz : z ∈ E.X i) :
    (agv E Q).interimPayoff E i x z =
      ∫ y, (Q (Function.update y i z) i * x + welfareOthers Q i (Function.update y i z)) ∂E.prior -
        agvConst E Q i := by
  have := E.isProbabilityMeasure_prior
  have h1 := (integrable_alloc_update hA hQ hz).mul_const x
  have h2 : Integrable (fun y : ι → ℝ => ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j)) E.prior :=
    (integrable_finsetSum _ fun j _ => expOthers_integrable_prior hE hA hQ j).const_mul _
  rw [DirectMechanism.interimPayoff]
  simp only [agv_M_update]
  have h3 : (agv E Q).Q = Q := rfl
  have h4 : Integrable (fun y : ι → ℝ => ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, expOthers E Q j (y j) - expOthers E Q i z) E.prior :=
    h2.sub (integrable_const _)
  rw [h3, integral_sub h1 h4, integral_sub h2 (integrable_const _),
    integral_add h1 (integrable_welfareOthers_update hE hA hQ hz)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [agvConst, expOthers]
  ring

/-- **p. 77** (Krishna): the AGV mechanism is incentive compatible, and
`U_i^A(x) = E[W(x, X_{-i})] - c_i^A` (p. 78). -/
theorem agv_isIC (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q) :
    (agv E Q).IsIC E ∧
      ∀ i, ∀ x ∈ E.X i, (agv E Q).payoff E i x = expWelfare E Q i x - agvConst E Q i := by
  have hU : ∀ i, ∀ x ∈ E.X i, (agv E Q).payoff E i x = expWelfare E Q i x - agvConst E Q i :=
    fun i x hx => by
      rw [DirectMechanism.payoff, agv_interimPayoff hE hA hQ x hx, expWelfare]
      congr 2
      funext y
      rw [welfare_eq_add Q i, Function.update_self]
  refine ⟨fun i x hx z hz => ?_, hU⟩
  rw [hU i x hx, agv_interimPayoff hE hA hQ x hz]
  refine sub_le_sub_right (integral_mono_ae (((integrable_alloc_update hA hQ hz).mul_const x).add
    (integrable_welfareOthers_update hE hA hQ hz)) (integrable_welfare_update hE hA hQ hx) ?_) _
  filter_upwards [E.ae_isProfile] with y hy
  have h := hQ.opt _ (Env.isProfile_update hy hx) _ (hQ.mem _ (Env.isProfile_update hy hz))
  rwa [sum_update_eq] at h

/-- The expected surplus of the VCG mechanism is the expectation of the sum of its payments. -/
theorem vcgAt_revenue (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {s : ι → ℝ} (hs : E.IsProfile s) :
    (∀ i, Integrable (fun x => (vcgAt s Q).M x i) E.prior) ∧
      (vcgAt s Q).revenue E = ∫ x, ∑ i, (vcgAt s Q).M x i ∂E.prior := by
  have h : ∀ i, Integrable (fun x => (vcgAt s Q).M x i) E.prior := fun i =>
    (integrable_welfare_update hE hA hQ (hs i)).sub (integrable_finsetSum _ fun j _ =>
      integrable_alloc_mul hE (fun i => (hQ.meas i).aestronglyMeasurable) (hQ.bdd hA) j)
  exact ⟨h, DirectMechanism.revenue_eq_integral_sum h⟩

/-- **p. 78** (Krishna): an efficient and incentive compatible mechanism has the payoffs
`U_i(x) = E[W(x, X_{-i})] - c_i`, and its expected surplus is `∑ c_i` plus a number that does not
depend on the mechanism. -/
theorem efficient_revenue (hE : E.FiniteMeans) (hA : BoundedAlloc A) (hQ : IsEfficientRule E A Q)
    {K : DirectMechanism ι} (hK : K.IsRegular E) (hKe : IsEfficientRule E A K.Q)
    (hIC : K.IsIC E) {c : ι → ℝ}
    (hc : ∀ i, ∀ x ∈ E.X i, K.payoff E i x = expWelfare E Q i x - c i) :
    K.revenue E = ∫ x, welfare Q x ∂E.prior - ∑ i, ∫ z, expWelfare E Q i z ∂(E.μ i) + ∑ i, c i := by
  have := E.prob
  rw [(revenue_eq_welfare hE hK (fun i => (hKe.meas i).aestronglyMeasurable)
    (hKe.bdd hA) hIC).2]
  have h1 : ∫ x, welfare K.Q x ∂E.prior = ∫ x, welfare Q x ∂E.prior :=
    integral_congr_ae (E.ae_isProfile.mono fun x hx => welfare_congr hKe hQ hx)
  have h2 : ∀ i, ∫ z, K.payoff E i z ∂(E.μ i) = ∫ z, expWelfare E Q i z ∂(E.μ i) - c i :=
    fun i => by
      rw [integral_congr_ae ((E.carried i).mono fun x hx => hc i x hx),
        integral_sub (integrable_expWelfare hE hA hQ i).1 (integrable_const _)]
      simp
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib]
  ring

/-- The properties asked for in Proposition 5.6 (Krishna, p. 77): the mechanism is efficient,
incentive compatible and individually rational, and it balances the budget at every profile of
values. The payments have finite expectations. -/
structure IsBalancedMechanism (E : Env ι) (A : Set (ι → ℝ)) (K : DirectMechanism ι) : Prop where
  regular : K.IsRegular E
  payInt : ∀ i, Integrable (fun x => K.M x i) E.prior
  efficient : IsEfficientRule E A K.Q
  ic : K.IsIC E
  ir : K.IsIR E
  balanced : ∀ x, E.IsProfile x → ∑ i, K.M x i = 0

/-- **Proposition 5.6** (Krishna, p. 77) for arbitrary bounded feasible sets. The VCG mechanism is
based on types `s_i` at which `E[W(s_i, X_{-i})]` is lowest. -/
theorem proposition_5_6_general [Nonempty ι] (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hQ : IsEfficientRule E A Q) {s : ι → ℝ} (hs : E.IsProfile s)
    (hmin : ∀ i, ∀ x ∈ E.X i, expWelfare E Q i (s i) ≤ expWelfare E Q i x) :
    (∃ K, IsBalancedMechanism E A K) ↔ 0 ≤ (vcgAt s Q).revenue E := by
  have hV := efficient_revenue (K := vcgAt s Q) hE hA hQ (vcgAt_isRegular hE hA hQ hs) hQ
    (vcgAt_isIC hE hA hQ hs) (c := fun i => expWelfare E Q i (s i))
    fun i x hx => vcgAt_payoff hE hA hQ hs hx
  constructor
  · rintro ⟨K, hK⟩
    have h1 := fun i x (hx : x ∈ E.X i) =>
      efficient_payoff_eq hE hA hK.regular hK.ic hK.efficient (hs i) hx
    have h2 := efficient_revenue hE hA hQ hK.regular hK.efficient hK.ic
      (c := fun i => expWelfare E Q i (s i) - K.payoff E i (s i)) fun i x hx => by
        rw [h1 i x hx, expWelfare_congr hK.efficient hQ hx,
          expWelfare_congr hK.efficient hQ (hs i)]
        ring
    have h3 : K.revenue E = 0 := by
      rw [DirectMechanism.revenue_eq_integral_sum hK.payInt]
      exact integral_eq_zero_of_ae (E.ae_isProfile.mono fun x hx => hK.balanced x hx)
    have h4 : ∑ i, (expWelfare E Q i (s i) - K.payoff E i (s i)) ≤
        ∑ i, expWelfare E Q i (s i) :=
      Finset.sum_le_sum fun i _ => sub_le_self _ (hK.ir i _ (hs i))
    linarith
  · intro h0
    obtain ⟨hAic, hAU⟩ := agv_isIC hE hA hQ
    have hAreg := agv_isRegular hE hA hQ
    have hArev := efficient_revenue (K := agv E Q) hE hA hQ hAreg hQ hAic hAU
    have hA0 : (agv E Q).revenue E = 0 := by
      rw [DirectMechanism.revenue_eq_integral_sum (agv_M_integrable hE hA hQ)]
      simp only [agv_balanced, integral_zero]
    have h524 : ∑ i, agvConst E Q i ≤ ∑ i, expWelfare E Q i (s i) := by linarith
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    set d₀ : ι → ℝ := fun i => agvConst E Q i - expWelfare E Q i (s i) with hd₀
    set d : ι → ℝ := fun i => if i = i₀ then -∑ j ∈ Finset.univ.erase i₀, d₀ j else d₀ i with hd
    have hdsum : ∑ i, d i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h1 : ∑ i ∈ Finset.univ.erase i₀, d i = ∑ i ∈ Finset.univ.erase i₀, d₀ i :=
        Finset.sum_congr rfl fun i hi => by
          simp only [hd, Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [h1]
      simp [hd]
    have hdge : ∀ i, d₀ i ≤ d i := fun i => by
      by_cases hi : i = i₀
      · subst hi
        have h1 : ∑ j, d₀ j ≤ 0 := by
          rw [hd₀, Finset.sum_sub_distrib]; linarith
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
        simp only [hd, ↓reduceIte]
        linarith
      · simp only [hd, hi, ↓reduceIte, le_refl]
    let K : DirectMechanism ι := ⟨Q, fun x i => (agv E Q).M x i - d i⟩
    have := E.isProbabilityMeasure_prior
    have hKreg : K.IsRegular E := ⟨hAreg.allocInt, fun i z hz =>
      (hAreg.payInt i z hz).sub (integrable_const _)⟩
    have hKp : ∀ i x, ∀ z ∈ E.X i, K.interimPayoff E i x z =
        (agv E Q).interimPayoff E i x z + d i := fun i x z hz => by
      rw [DirectMechanism.equation_5_3 hKreg x hz, DirectMechanism.equation_5_3 hAreg x hz]
      have h1 : K.m E i z = (agv E Q).m E i z - d i := by
        change ∫ y, ((agv E Q).M (Function.update y i z) i - d i) ∂E.prior = _
        rw [integral_sub (hAreg.payInt i z hz) (integrable_const _)]
        simp [DirectMechanism.m]
      rw [h1]
      change (agv E Q).q E i z * x - _ = _
      ring
    refine ⟨K, hKreg, fun i => (agv_M_integrable hE hA hQ i).sub (integrable_const _), hQ,
      fun i x hx z hz => ?_, fun i x hx => ?_, fun x _ => ?_⟩
    · rw [DirectMechanism.payoff, hKp i x z hz, hKp i x x hx]
      exact add_le_add_left (hAic i x hx z hz) _
    · rw [DirectMechanism.payoff, hKp i x x hx]
      have h1 := hAU i x hx
      rw [DirectMechanism.payoff] at h1
      have h2 := hdge i
      have h3 := hmin i x hx
      simp only [hd₀] at h2
      linarith
    · change ∑ i, ((agv E Q).M x i - d i) = 0
      rw [Finset.sum_sub_distrib, agv_balanced, hdsum, sub_zero]

/-- **Proposition 5.6** (Krishna, p. 77): there is an efficient, incentive compatible and
individually rational mechanism that balances the budget iff the VCG mechanism has a nonnegative
expected surplus, `E[∑ M_i^V(X)] ≥ 0`. This holds for the sale of an object and for every other
feasible set with quantities in `[0, 1]`; the values may be negative. -/
theorem proposition_5_6 [Nonempty ι] (hE : E.FiniteMeans) (hA : BoundedAlloc A)
    (hN : NonnegAlloc A) (hQ : IsEfficientRule E A Q) :
    (∃ K, IsBalancedMechanism E A K) ↔ 0 ≤ ∫ x, ∑ i, (vcg E Q).M x i ∂E.prior := by
  have hs : E.IsProfile E.lo := E.lo_mem
  rw [proposition_5_6_general hE hA hQ hs fun i x hx =>
    expWelfare_monotoneOn hE hA hN hQ i (E.lo_mem i) hx (E.lo_le hx),
    (vcgAt_revenue hE hA hQ hs).2]
  rfl

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The VCG mechanism for the sale of one object

Krishna, *Auction Theory*, §5.3.1 (pp. 75-76).

* `winProb_isEfficientRule`: giving the object to a highest bidder with a nonnegative value is an
  efficient rule, so that efficient rules exist in every environment.
  `claim_5_efficient_unique`: without ties an efficient rule gives the object to the agent who
  values it the most.
* `welfare_eq_max`: `W(x) = max {x₁, …, x_N, 0}`.
* `claim_5_vcg_secondPrice`: with nonnegative values the VCG payment is
  `Q_i(x) max_{j ≠ i} x_j`, so that the VCG mechanism is the second-price auction.
  `vcg_positive_printed_false`: it is not positive whenever `x_i ≥ max_{j ≠ i} x_j`.
* `claim_5_auction_balanced`: an object can be allocated efficiently with a balanced budget.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι]

/-- The object goes to a highest bidder with a nonnegative value, with equal chances in a tie. This
is an efficient rule in every environment. -/
theorem winProb_isEfficientRule (E : Env ι) :
    IsEfficientRule E (saleAlloc ι) fun x i => winProb 0 x i := by
  refine ⟨fun i => measurable_winProb 0 i, fun x _ => winProb_mem_saleAlloc 0 x,
    fun x _ a ha => ?_⟩
  by_cases h : ∃ i, 0 ≤ x i
  · have h1 : ∀ i, winProb 0 x i * x i = winProb 0 x i * orderStat 1 x := fun i => by
      by_cases hi : i ∈ winners 0 x
      · rw [orderStat_one_eq_of_forall_le (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
    have h2 : welfare (fun x i => winProb 0 x i) x = orderStat 1 x := by
      simp only [welfare, h1]
      rw [← Finset.sum_mul, sum_winProb h, one_mul]
    obtain ⟨i, hi⟩ := h
    have h3 : 0 ≤ orderStat 1 x := hi.trans (le_orderStat_one x i)
    rw [h2]
    calc ∑ j, a j * x j ≤ ∑ j, a j * orderStat 1 x := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_orderStat_one x j) (ha.1 j)
      _ = (∑ j, a j) * orderStat 1 x := by rw [Finset.sum_mul]
      _ ≤ orderStat 1 x := mul_le_of_le_one_left h3 ha.2
  · push Not at h
    have h2 : welfare (fun x i => winProb 0 x i) x = 0 :=
      Finset.sum_eq_zero fun i _ =>
        mul_eq_zero_of_left (winProb_eq_zero_of_forall_lt h i) _
    rw [h2]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha.1 j) (h j).le

variable {E : Env ι} {Q : (ι → ℝ) → ι → ℝ}

/-- The maximal welfare from one object is `max {x₁, …, x_N, 0}`. -/
theorem welfare_eq_max (hQ : IsEfficientRule E (saleAlloc ι) Q) {x : ι → ℝ}
    (hx : E.IsProfile x) :
    0 ≤ welfare Q x ∧ (∀ i, x i ≤ welfare Q x) ∧
      ∀ c, 0 ≤ c → (∀ i, x i ≤ c) → welfare Q x ≤ c := by
  classical
  refine ⟨?_, fun i => ?_, fun c hc h => ?_⟩
  · have := hQ.opt x hx 0 ⟨fun _ => le_rfl, by simp⟩
    simpa using this
  · have := hQ.opt x hx (Pi.single i 1)
      ⟨fun j => by
        by_cases h : j = i
        · subst h; simp
        · simp [h], by simp⟩
    simpa [Pi.single_apply] using this
  · have ha := hQ.mem x hx
    calc welfare Q x ≤ ∑ j, Q x j * c := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h j) (ha.1 j)
      _ = (∑ j, Q x j) * c := by rw [Finset.sum_mul]
      _ ≤ c := mul_le_of_le_one_left hc ha.2

/-- **p. 75** (Krishna): when there are no ties, an efficient rule allocates the object to the
person who values it the most (if this value is positive). -/
theorem claim_5_efficient_unique (hQ : IsEfficientRule E (saleAlloc ι) Q) {x : ι → ℝ}
    (hx : E.IsProfile x) {i : ι} (h0 : 0 < x i) (hi : ∀ j, j ≠ i → x j < x i) :
    Q x i = 1 ∧ ∀ j, j ≠ i → Q x j = 0 := by
  classical
  have ha := hQ.mem x hx
  have h1 := (welfare_eq_max hQ hx).2.1 i
  have key : ∀ j, j ≠ i → Q x j = 0 := fun j hj => by
    by_contra hne
    have hpos := lt_of_le_of_ne (ha.1 j) (Ne.symm hne)
    have h2 : welfare Q x < ∑ k, Q x k * x i := by
      refine Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ (ha.1 k))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hi j hj) hpos⟩
      by_cases hk : k = i
      · rw [hk]
      · exact (hi k hk).le
    rw [← Finset.sum_mul] at h2
    have h3 := mul_le_of_le_one_left h0.le ha.2
    linarith
  refine ⟨?_, key⟩
  have h2 : welfare Q x = Q x i * x i :=
    Finset.sum_eq_single i (fun j _ hj => by rw [key j hj, zero_mul]) (by simp)
  rw [h2] at h1
  exact le_antisymm (saleAlloc_le_one ha i) (by
    by_contra hlt
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left h0 (not_le.1 hlt))))

variable [DecidableEq ι]

/-- **p. 76** (Krishna): in the auction context, `α_i = 0`, the VCG payment is
`M_i^V(x) = W_{-i}(0, x_{-i}) - W_{-i}(x)`. -/
theorem claim_5_vcg_others (h0 : ∀ i, E.lo i = 0) (x : ι → ℝ) (i : ι) :
    (vcg E Q).M x i = welfareOthers Q i (Function.update x i 0) - welfareOthers Q i x := by
  rw [equation_5_22, h0 i, welfare_eq_add Q i, Function.update_self, mul_zero, zero_add]

/-- **p. 76** (Krishna): in the auction context the VCG mechanism is the second-price auction: the
payment is the highest competing value `max_{j ≠ i} x_j` if agent `i` gets the object, and `0` if
he does not. With random tie-breaking it is `Q_i(x) max_{j ≠ i} x_j`. This holds for every
efficient rule. For a single agent the highest competing value is `0`. -/
theorem claim_5_vcg_secondPrice (hQ : IsEfficientRule E (saleAlloc ι) Q)
    (h0 : ∀ i, E.lo i = 0) {x : ι → ℝ} (hx : E.IsProfile x) (i : ι) :
    (vcg E Q).M x i = Q x i * highestRival x i := by
  have hpos : ∀ j, 0 ≤ x j := fun j => h0 j ▸ E.lo_le (hx j)
  set H := highestRival x i with hH
  have hrival : ∀ j, j ≠ i → x j ≤ H := fun j hj => le_highestRival x hj
  have hH0 : 0 ≤ H := by
    rcases subsingleton_or_nontrivial ι with h | h
    · have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      rw [hH]; unfold highestRival orderStat; simp
    · obtain ⟨j, -, hj⟩ := exists_highestRival_eq x i
      rw [hH, hj]; exact hpos j
  have hup : E.IsProfile (Function.update x i 0) :=
    Env.isProfile_update hx (h0 i ▸ E.lo_mem i)
  -- the welfare without agent `i`
  have hW0 : welfare Q (Function.update x i 0) = H := by
    obtain ⟨h1, h2, h3⟩ := welfare_eq_max hQ hup
    refine le_antisymm (h3 H hH0 fun j => ?_) ((highestRival_le_iff_of_nonneg h1).2 fun j hj => ?_)
    · by_cases hj : j = i
      · subst hj; simpa using hH0
      · rw [Function.update_of_ne hj]; exact hrival j hj
    · have := h2 j
      rwa [Function.update_of_ne hj] at this
  obtain ⟨h1, h2, -⟩ := welfare_eq_max hQ hx
  have ha := hQ.mem x hx
  have hge : H ≤ welfare Q x := (highestRival_le_iff_of_nonneg h1).2 fun j _ => h2 j
  -- the welfare with agent `i` is the average of `x_i` and `H`
  have hothers : welfareOthers Q i x ≤ (1 - Q x i) * H := by
    calc welfareOthers Q i x ≤ ∑ j ∈ Finset.univ.erase i, Q x j * H :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hrival j (Finset.ne_of_mem_erase hj)) (ha.1 j)
      _ = (∑ j ∈ Finset.univ.erase i, Q x j) * H := by rw [Finset.sum_mul]
      _ ≤ (1 - Q x i) * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH0
          have := Finset.add_sum_erase _ (Q x) (Finset.mem_univ i)
          linarith [ha.2]
  have hsplit := welfare_eq_add Q i x
  have h4 := mul_le_mul_of_nonneg_left (h2 i) (ha.1 i)
  have h5 := mul_le_mul_of_nonneg_left hge (sub_nonneg.2 (saleAlloc_le_one ha i))
  rw [equation_5_22, h0 i, hW0]
  linarith

/-- With uniform tie-breaking the VCG mechanism and the second-price auction without a reserve
price, in which the buyers bid their values, have the same outcome at every profile. -/
theorem claim_5_vcg_secondPriceDirect (h0 : ∀ i, E.lo i = 0) {x : ι → ℝ} (hx : E.IsProfile x)
    (i : ι) : (vcg E fun x i => winProb 0 x i).Q x i = (secondPriceDirect ι 0).Q x i ∧
      (vcg E fun x i => winProb 0 x i).M x i = (secondPriceDirect ι 0).M x i := by
  refine ⟨rfl, ?_⟩
  rw [claim_5_vcg_secondPrice (winProb_isEfficientRule E) h0 hx, secondPriceDirect_M]
  have hH : 0 ≤ highestRival x i := by
    rcases subsingleton_or_nontrivial ι with h | h
    · have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      unfold highestRival orderStat; simp
    · obtain ⟨j, -, hj⟩ := exists_highestRival_eq x i
      rw [hj]; exact h0 j ▸ E.lo_le (hx j)
  rw [max_eq_right hH]

/-- **p. 76** (Krishna), as printed, is false: `M_i^V(x)` need not be positive when
`x_i ≥ max_{j ≠ i} x_j`. If the other buyer's value is `0`, the winner pays nothing. (The payment
is positive iff agent `i` gets the object with positive probability and the highest competing value
is positive.) -/
theorem vcg_positive_printed_false :
    ∃ (E : Env (Fin 2)) (Q : (Fin 2 → ℝ) → Fin 2 → ℝ), IsEfficientRule E (saleAlloc (Fin 2)) Q ∧
      (∀ i, E.lo i = 0) ∧ ∃ x, E.IsProfile x ∧ highestRival x 0 < x 0 ∧ (vcg E Q).M x 0 = 0 := by
  let E : Env (Fin 2) := Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos
  have hX : ∀ i, ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → t ∈ E.X i := fun i t ht => by
    change t ∈ closedSupport (ValueDist.uniformDist 1 one_pos).ω
    rw [ValueDist.uniformDist_ω, closedSupport_coe]; exact ht
  have hx : E.IsProfile ![1, 0] := fun i => by
    fin_cases i
    · exact hX 0 1 (by simp)
    · exact hX 1 0 (by simp)
  have hr : highestRival ![(1 : ℝ), 0] 0 = 0 := by
    refine le_antisymm ((highestRival_le_iff_of_nonneg le_rfl).2 fun j hj => ?_)
      (le_highestRival ![(1 : ℝ), 0] (j := 1) (by simp))
    have : j = 1 := by fin_cases j <;> simp_all
    subst this
    simp
  refine ⟨E, _, winProb_isEfficientRule E, fun _ => rfl, ![1, 0], hx, ?_, ?_⟩
  · rw [hr]; simp
  · rw [claim_5_vcg_secondPrice (winProb_isEfficientRule E) (fun _ => rfl) hx, hr, mul_zero]

/-- For the sale of an object to agents with nonnegative values the VCG mechanism never runs a
deficit. By Proposition 5.6 there is an efficient, incentive compatible and individually rational
mechanism that balances the budget. -/
theorem claim_5_auction_balanced [Nonempty ι] (hE : E.FiniteMeans) (h0 : ∀ i, E.lo i = 0) :
    ∃ K, IsBalancedMechanism E (saleAlloc ι) K := by
  have hQ := winProb_isEfficientRule E
  refine (proposition_5_6 hE saleAlloc_bounded saleAlloc_nonneg hQ).2 (integral_nonneg_of_ae ?_)
  filter_upwards [E.ae_isProfile] with x hx
  refine Finset.sum_nonneg fun i _ => ?_
  rw [(claim_5_vcg_secondPriceDirect h0 hx i).2]
  exact (secondPriceDirect_M_mem le_rfl x i).1

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bilateral trade

Krishna, *Auction Theory*, §5.3.3 (pp. 79-80).

* `TradeEnv`: a buyer with a value in `[v̲, v̄]` and an independent seller with a cost in
  `[c̲, c̄]`; the laws have full support.
* `TradeMechanism`: the probability of trade `p`, the amount `P` that the buyer pays and the amount
  `R` that the seller receives.
* `trade_deficit`: every mechanism that is incentive compatible, individually rational and trades
  whenever `V > C` runs a deficit in expectation, if `v̲ < c̄` and `v̄ > c̲`.
* `proposition_5_7`: the impossibility theorem of Myerson and Satterthwaite. The text assumes
  `v̄ ≥ c̲`; at `v̄ = c̲` the statement is false (`proposition_5_7_printed_false`).
* `claim_5_agv_not_ir`: the AGV mechanism is not individually rational here.

The trade problem is the case of the general setup of §5.3 with two agents, the values `x₀ = V` and
`x₁ = -C`, and the feasible set `tradeAlloc`. The VCG mechanism of this problem is studied in
`TradeVCG`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-! ### The model -/

/-- **§5.3.3** (Krishna, p. 79): the buyer's value `V` lies in `[vlo, vhi]` and the seller's cost
`C` in `[clo, chi]`. They are independent, and their laws `μV` and `μC` have full support: every
interval of possible values has positive probability. -/
structure TradeEnv where
  vlo : ℝ
  vhi : ℝ
  clo : ℝ
  chi : ℝ
  μV : Measure ℝ
  μC : Measure ℝ
  v_lt : vlo < vhi
  c_lt : clo < chi
  probV : IsProbabilityMeasure μV
  probC : IsProbabilityMeasure μC
  carriedV : ∀ᵐ v ∂μV, v ∈ Set.Icc vlo vhi
  carriedC : ∀ᵐ c ∂μC, c ∈ Set.Icc clo chi
  fullV : ∀ a b, vlo ≤ a → a < b → b ≤ vhi → 0 < μV (Set.Ioo a b)
  fullC : ∀ a b, clo ≤ a → a < b → b ≤ chi → 0 < μC (Set.Ioo a b)

/-- **p. 79** (Krishna): a direct mechanism for the trade problem. At the reports `v` and `c` trade
takes place with probability `p v c`, the buyer pays `P v c` and the seller receives `R v c`. -/
structure TradeMechanism where
  p : ℝ → ℝ → ℝ
  P : ℝ → ℝ → ℝ
  R : ℝ → ℝ → ℝ

namespace TradeMechanism

variable (M : TradeMechanism) (T : TradeEnv)

/-- The buyer's expected net gain at the value `v` when he reports `z`. -/
noncomputable def buyerPayoff (v z : ℝ) : ℝ := ∫ c, (M.p z c * v - M.P z c) ∂T.μC

/-- The seller's expected net gain at the cost `c` when she reports `z`. -/
noncomputable def sellerPayoff (c z : ℝ) : ℝ := ∫ v, (M.R v z - M.p v z * c) ∂T.μV

/-- The probabilities of trade are measurable numbers in `[0, 1]`, and the payments have finite
expectations, before and after each agent learns his own type. -/
structure IsRegular : Prop where
  meas : Measurable fun x : ℝ × ℝ => M.p x.1 x.2
  prob : ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ c ∈ Set.Icc T.clo T.chi, M.p v c ∈ Set.Icc 0 1
  buyerInt : ∀ v ∈ Set.Icc T.vlo T.vhi, Integrable (fun c => M.P v c) T.μC
  sellerInt : ∀ c ∈ Set.Icc T.clo T.chi, Integrable (fun v => M.R v c) T.μV
  payInt : Integrable (fun x : ℝ × ℝ => M.P x.1 x.2) (T.μV.prod T.μC)
  recInt : Integrable (fun x : ℝ × ℝ => M.R x.1 x.2) (T.μV.prod T.μC)

/-- Truth-telling is an equilibrium. -/
structure IsIC : Prop where
  buyer : ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ z ∈ Set.Icc T.vlo T.vhi,
    M.buyerPayoff T v z ≤ M.buyerPayoff T v v
  seller : ∀ c ∈ Set.Icc T.clo T.chi, ∀ z ∈ Set.Icc T.clo T.chi,
    M.sellerPayoff T c z ≤ M.sellerPayoff T c c

/-- No type of either agent loses by participating. -/
structure IsIR : Prop where
  buyer : ∀ v ∈ Set.Icc T.vlo T.vhi, 0 ≤ M.buyerPayoff T v v
  seller : ∀ c ∈ Set.Icc T.clo T.chi, 0 ≤ M.sellerPayoff T c c

/-- **p. 79** (Krishna): the mechanism is efficient if the good is traded whenever `V > C`. As in
the text, nothing is required when `V ≤ C`. -/
def IsEfficient : Prop :=
  ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ c ∈ Set.Icc T.clo T.chi, c < v → M.p v c = 1

/-- The budget balances ex post: what the buyer pays is what the seller receives. -/
def IsBalanced : Prop :=
  ∀ v ∈ Set.Icc T.vlo T.vhi, ∀ c ∈ Set.Icc T.clo T.chi, M.P v c = M.R v c

end TradeMechanism

/-! ### Trade as a special case of the general setup -/

/-- The feasible quantities: the buyer gets the good with the probability with which the seller
gives it away. -/
def tradeAlloc : Set (Fin 2 → ℝ) := {a | a 0 = a 1 ∧ a 0 ∈ Set.Icc 0 1}

theorem tradeAlloc_nonneg : NonnegAlloc tradeAlloc := fun a ha i => by
  fin_cases i
  · exact ha.2.1
  · exact ha.1 ▸ ha.2.1

theorem tradeAlloc_bounded : BoundedAlloc tradeAlloc := fun a ha i => by
  rw [abs_of_nonneg (tradeAlloc_nonneg a ha i)]
  fin_cases i
  · exact ha.2.2
  · exact ha.1 ▸ ha.2.2

/-- Trade iff the sum of the value and the negative cost is positive. -/
noncomputable def tradeRule (x : Fin 2 → ℝ) (_ : Fin 2) : ℝ := if 0 < x 0 + x 1 then 1 else 0

theorem tradeRule_mem (x : Fin 2 → ℝ) : tradeRule x ∈ tradeAlloc := by
  refine ⟨rfl, ?_⟩
  unfold tradeRule
  split_ifs <;> simp

theorem welfare_trade {Q : (Fin 2 → ℝ) → Fin 2 → ℝ} {x : Fin 2 → ℝ} (h : Q x ∈ tradeAlloc) :
    welfare Q x = Q x 0 * (x 0 + x 1) := by
  rw [welfare, Fin.sum_univ_two, ← h.1]; ring

theorem welfare_tradeRule (x : Fin 2 → ℝ) : welfare tradeRule x = max (x 0 + x 1) 0 := by
  rw [welfare_trade (tradeRule_mem x), tradeRule]
  split_ifs with h
  · rw [one_mul, max_eq_left h.le]
  · rw [zero_mul, max_eq_right (not_lt.1 h)]

theorem tradeRule_efficient (E : Env (Fin 2)) : IsEfficientRule E tradeAlloc tradeRule := by
  refine ⟨fun i => Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply 0).add (measurable_pi_apply 1))) measurable_const measurable_const,
    fun x _ => tradeRule_mem x, fun x _ a ha => ?_⟩
  rw [welfare_tradeRule, Fin.sum_univ_two, ← ha.1, ← mul_add]
  rcases le_total 0 (x 0 + x 1) with h | h
  · exact (mul_le_of_le_one_left h ha.2.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.2.1 h).trans (le_max_right _ _)

/-- The payments of the VCG mechanism for trade add up to a nonpositive number; the sum is negative
if there is trade, neither agent has the lowest type, and the two lowest types do not trade. -/
theorem vcg_trade_sum (E : Env (Fin 2)) {x : Fin 2 → ℝ} (h0 : E.lo 0 ≤ x 0) (h1 : E.lo 1 ≤ x 1)
    (hlo : E.lo 0 + E.lo 1 < 0) :
    ∑ i, (vcg E tradeRule).M x i ≤ 0 ∧
      (0 < x 0 + x 1 → E.lo 0 < x 0 → E.lo 1 < x 1 → ∑ i, (vcg E tradeRule).M x i < 0) := by
  have hM : ∑ i, (vcg E tradeRule).M x i =
      max (E.lo 0 + x 1) 0 + max (x 0 + E.lo 1) 0 - max (x 0 + x 1) 0 := by
    rw [Fin.sum_univ_two, equation_5_22, equation_5_22, welfare_tradeRule, welfare_tradeRule]
    have hw := welfare_tradeRule x
    have e0 := welfare_eq_add tradeRule 0 x
    have e1 := welfare_eq_add tradeRule 1 x
    have hs : welfare tradeRule x = tradeRule x 0 * x 0 + tradeRule x 1 * x 1 := by
      rw [welfare, Fin.sum_univ_two]
    simp only [Function.update_self, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    linarith
  rw [hM]
  constructor
  · rcases max_cases (E.lo 0 + x 1) 0 with h | h <;>
      rcases max_cases (x 0 + E.lo 1) 0 with h' | h' <;>
      rcases max_cases (x 0 + x 1) 0 with h'' | h'' <;>
      linarith [h.1, h'.1, h''.1, h.2, h'.2, h''.2]
  · intro hx h0' h1'
    rw [max_eq_left hx.le]
    rcases max_cases (E.lo 0 + x 1) 0 with h | h <;>
      rcases max_cases (x 0 + E.lo 1) 0 with h' | h' <;>
      linarith [h.1, h'.1, h.2, h'.2]

/-- The deficit in the general setup: every incentive compatible and individually rational mechanism
that trades whenever `x₀ + x₁ > 0` runs an expected deficit. -/
theorem trade_deficit_env {E : Env (Fin 2)} (hE : E.FiniteMeans) (hlo : E.lo 0 + E.lo 1 < 0)
    (hpos : 0 < E.prior {x | 0 < x 0 + x 1 ∧ E.lo 0 < x 0 ∧ E.lo 1 < x 1})
    {K : DirectMechanism (Fin 2)} (hK : K.IsRegular E) (hm : K.IsMeasurable E)
    (hF : K.FeasibleOn E tradeAlloc) (hIC : K.IsIC E) (hIR : K.IsIR E)
    (heff : ∀ x, E.IsProfile x → 0 < x 0 + x 1 → K.Q x 0 = 1) :
    K.revenue E ≤ (vcg E tradeRule).revenue E ∧ (vcg E tradeRule).revenue E < 0 := by
  have hQ := tradeRule_efficient E
  have hA := tradeAlloc_bounded
  obtain ⟨hVr, hVic, -⟩ := claim_5_vcg hE hA tradeAlloc_nonneg hQ
  have hlo' : E.IsProfile E.lo := E.lo_mem
  constructor
  · have hV := revenue_eq_welfare hE hVr (fun i => (hQ.meas i).aestronglyMeasurable)
      (hQ.bdd hA) hVic
    have hKr := revenue_eq_welfare hE hK hm (fun x hx i => hA _ (hF x hx) i) hIC
    have hQge : ∀ x, E.IsProfile x → ∀ i, tradeRule x i ≤ K.Q x i := fun x hx i => by
      have hf := hF x hx
      have h2 : K.Q x i = K.Q x 0 := by fin_cases i <;> [rfl; exact hf.1.symm]
      rw [h2, tradeRule]
      split_ifs with h
      · exact (heff x hx h).ge
      · exact hf.2.1
    have hU : ∀ i, ∀ x ∈ E.X i, (vcg E tradeRule).payoff E i x ≤ K.payoff E i x := fun i x hx => by
      rw [DirectMechanism.equation_5_7 hVr hVic hx, DirectMechanism.equation_5_7 hK hIC hx,
        (vcg_convex_monotone hE hA tradeAlloc_nonneg hQ i).2.2]
      refine add_le_add (hIR i _ (E.lo_mem i)) (intervalIntegral.integral_mono_on (E.lo_le hx)
        (hVic.intervalIntegrable_q hVr (E.lo_mem i) hx)
        (hIC.intervalIntegrable_q hK (E.lo_mem i) hx) fun t ht => ?_)
      have ht' := E.Icc_subset (E.lo_mem i) hx ht
      exact integral_mono_ae (hVr.allocInt i t ht') (hK.allocInt i t ht')
        ((E.ae_isProfile_update ht').mono fun y hy => hQge _ hy i)
    rw [hV.2, hKr.2]
    refine sub_le_sub ?_ (Finset.sum_le_sum fun i _ =>
      integral_mono_ae (hV.1 i) (hKr.1 i) ((E.carried i).mono fun x hx => hU i x hx))
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => integrable_alloc_mul hE hm
      (fun x hx i => hA _ (hF x hx) i) j) (integrable_welfare hE hA hQ) ?_
    filter_upwards [E.ae_isProfile] with x hx using hQ.opt x hx _ (hF x hx)
  · obtain ⟨hint, hrev⟩ := vcgAt_revenue hE hA hQ hlo'
    have hle : ∀ᵐ x ∂E.prior, ∑ i, (vcg E tradeRule).M x i ≤ 0 :=
      E.ae_isProfile.mono fun x hx => (vcg_trade_sum E (E.lo_le (hx 0)) (E.lo_le (hx 1)) hlo).1
    have hint' : Integrable (fun x => ∑ i, (vcg E tradeRule).M x i) E.prior :=
      integrable_finsetSum _ fun i _ => hint i
    refine lt_of_le_of_ne (hrev.trans_le (integral_nonpos_of_ae hle)) fun h => ?_
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => -∑ i, (vcg E tradeRule).M x i)
      (hle.mono fun x hx => neg_nonneg.2 hx) hint'.neg).1 (by
        rw [integral_neg]
        exact neg_eq_zero.2 (hrev.symm.trans h))
    refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 (h0.and E.ae_isProfile)))
    rintro ⟨h2, h3⟩
    have h4 := (vcg_trade_sum E (E.lo_le (h3 0)) (E.lo_le (h3 1)) hlo).2 hx.1 hx.2.1 hx.2.2
    exact h4.ne (neg_eq_zero.1 h2)

/-! ### The environment of the trade problem -/

/-- The trade problem as an environment of §5.3: agent `0` is the buyer with the value `V`, agent
`1` is the seller with the value `-C`. -/
noncomputable def TradeEnv.toEnv (T : TradeEnv) : Env (Fin 2) where
  lo := ![T.vlo, -T.chi]
  X := ![Set.Icc T.vlo T.vhi, Set.Icc (-T.chi) (-T.clo)]
  μ := ![T.μV, T.μC.map fun c => -c]
  prob i := by
    have := T.probV
    have := T.probC
    fin_cases i
    · exact T.probV
    · exact (inferInstance : IsProbabilityMeasure (T.μC.map fun c => -c))
  ordConnected i := by fin_cases i <;> exact Set.ordConnected_Icc
  isLeast i := by
    fin_cases i
    · exact isLeast_Icc T.v_lt.le
    · exact isLeast_Icc (neg_le_neg T.c_lt.le)
  carried i := by
    fin_cases i
    · exact T.carriedV
    · refine (ae_map_iff measurable_neg.aemeasurable measurableSet_Icc).2 ?_
      exact T.carriedC.mono fun c hc => ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩

variable (T : TradeEnv)

theorem TradeEnv.finiteMeans : T.toEnv.FiniteMeans := fun i => by
  have := T.toEnv.prob i
  obtain ⟨a, b, hab⟩ : ∃ a b, T.toEnv.X i = Set.Icc a b := by
    fin_cases i
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  refine Integrable.of_bound (C := max |a| |b|) measurable_id.aestronglyMeasurable
    ((T.toEnv.carried i).mono fun x hx => ?_)
  rw [hab] at hx
  exact abs_le_max_abs_abs hx.1 hx.2

/-- The pair `(V, C)` in terms of the profile. -/
theorem TradeEnv.mp_pair : MeasurePreserving (fun x : Fin 2 → ℝ => (x 0, -x 1)) T.toEnv.prior
    (T.μV.prod T.μC) := by
  have := T.probV
  have := T.probC
  have h2 : MeasurePreserving (fun c : ℝ => -c) (T.μC.map fun c => -c) T.μC := by
    refine ⟨measurable_neg, ?_⟩
    rw [Measure.map_map measurable_neg measurable_neg]
    simp
  exact ((MeasurePreserving.id T.μV).prod h2).comp
    (measurePreserving_finTwoArrow_vec T.μV (T.μC.map fun c => -c))

theorem TradeEnv.mp_V : MeasurePreserving (fun x : Fin 2 → ℝ => x 0) T.toEnv.prior T.μV := by
  have := T.probC
  exact measurePreserving_fst.comp T.mp_pair

theorem TradeEnv.mp_C : MeasurePreserving (fun x : Fin 2 → ℝ => -x 1) T.toEnv.prior T.μC := by
  have := T.probV
  have := T.probC
  exact measurePreserving_snd.comp T.mp_pair

/-- An expectation is unchanged by a measure preserving map. -/
theorem integral_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν) {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) : ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

/-- A trade mechanism as a direct mechanism with two agents: the seller's payment is `-R`. -/
def TradeMechanism.toDirect (M : TradeMechanism) : DirectMechanism (Fin 2) where
  Q x _ := M.p (x 0) (-x 1)
  M x := ![M.P (x 0) (-x 1), -M.R (x 0) (-x 1)]

variable {T} {M : TradeMechanism}

theorem TradeEnv.mem_X_one {x : ℝ} : x ∈ T.toEnv.X 1 ↔ -x ∈ Set.Icc T.clo T.chi :=
  ⟨fun h => ⟨le_neg.2 h.2, neg_le.2 h.1⟩, fun h => ⟨neg_le.2 h.2, le_neg.2 h.1⟩⟩

theorem TradeMechanism.p_bound (hM : M.IsRegular T) {v c : ℝ} (hv : v ∈ Set.Icc T.vlo T.vhi)
    (hc : c ∈ Set.Icc T.clo T.chi) : ‖M.p v c‖ ≤ 1 := by
  have := hM.prob v hv c hc
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

theorem TradeMechanism.integrable_p_buyer (hM : M.IsRegular T) {v : ℝ}
    (hv : v ∈ Set.Icc T.vlo T.vhi) : Integrable (fun c => M.p v c) T.μC := by
  have := T.probC
  exact Integrable.of_bound (hM.meas.comp measurable_prodMk_left).aestronglyMeasurable 1
    (T.carriedC.mono fun c hc => TradeMechanism.p_bound hM hv hc)

theorem TradeMechanism.integrable_p_seller (hM : M.IsRegular T) {c : ℝ}
    (hc : c ∈ Set.Icc T.clo T.chi) : Integrable (fun v => M.p v c) T.μV := by
  have := T.probV
  exact Integrable.of_bound (hM.meas.comp measurable_prodMk_right).aestronglyMeasurable 1
    (T.carriedV.mono fun v hv => TradeMechanism.p_bound hM hv hc)

theorem TradeMechanism.toDirect_regular (hM : M.IsRegular T) :
    M.toDirect.IsRegular T.toEnv := by
  refine ⟨fun i z hz => ?_, fun i z hz => ?_⟩
  · fin_cases i
    · exact T.mp_C.integrable_comp_of_integrable (TradeMechanism.integrable_p_buyer hM hz)
    · exact T.mp_V.integrable_comp_of_integrable
        (TradeMechanism.integrable_p_seller hM (TradeEnv.mem_X_one.1 hz))
  · fin_cases i
    · exact T.mp_C.integrable_comp_of_integrable (hM.buyerInt z hz)
    · exact T.mp_V.integrable_comp_of_integrable
        (hM.sellerInt _ (TradeEnv.mem_X_one.1 hz)).neg

/-- The expected payoffs of the two agents agree with those of the general setup. -/
theorem TradeMechanism.toDirect_payoff (hM : M.IsRegular T) :
    (∀ v, ∀ z ∈ T.toEnv.X 0, M.toDirect.interimPayoff T.toEnv 0 v z = M.buyerPayoff T v z) ∧
      ∀ x, ∀ z ∈ T.toEnv.X 1,
        M.toDirect.interimPayoff T.toEnv 1 x z = M.sellerPayoff T (-x) (-z) := by
  refine ⟨fun v z hz => ?_, fun x z hz => ?_⟩
  · exact integral_measurePreserving T.mp_C (f := fun c => M.p z c * v - M.P z c)
      (((TradeMechanism.integrable_p_buyer hM hz).mul_const v).sub
        (hM.buyerInt z hz)).aestronglyMeasurable
  · have hz' := TradeEnv.mem_X_one.1 hz
    have h := integral_measurePreserving T.mp_V
      (f := fun v => M.R v (-z) - M.p v (-z) * -x)
      ((hM.sellerInt _ hz').sub
        ((TradeMechanism.integrable_p_seller hM hz').mul_const _)).aestronglyMeasurable
    rw [TradeMechanism.sellerPayoff, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change M.p (y 0) (-z) * x - -M.R (y 0) (-z) = M.R (y 0) (-z) - M.p (y 0) (-z) * -x
    ring

theorem TradeMechanism.toDirect_revenue (hM : M.IsRegular T) :
    M.toDirect.revenue T.toEnv =
      ∫ x, M.P x.1 x.2 ∂(T.μV.prod T.μC) - ∫ x, M.R x.1 x.2 ∂(T.μV.prod T.μC) := by
  have hint : ∀ i, Integrable (fun x => M.toDirect.M x i) T.toEnv.prior := fun i => by
    fin_cases i
    · exact T.mp_pair.integrable_comp_of_integrable hM.payInt
    · exact T.mp_pair.integrable_comp_of_integrable hM.recInt.neg
  rw [DirectMechanism.revenue_eq_integral_sum hint, integral_finsetSum _ fun i _ => hint i,
    Fin.sum_univ_two]
  have h0 := integral_measurePreserving T.mp_pair (f := fun x => M.P x.1 x.2)
    hM.payInt.aestronglyMeasurable
  have h1 := integral_measurePreserving T.mp_pair (f := fun x => -M.R x.1 x.2)
    hM.recInt.neg.aestronglyMeasurable
  rw [sub_eq_add_neg, ← integral_neg, ← h0, ← h1]
  rfl

/-- If `v̲ < c̄` and `v̄ > c̲`, then with positive probability there are gains from trade and
neither agent has the least favourable type. -/
theorem TradeEnv.overlap_pos (h2 : T.clo < T.vhi) :
    0 < T.toEnv.prior {x | 0 < x 0 + x 1 ∧ T.toEnv.lo 0 < x 0 ∧ T.toEnv.lo 1 < x 1} := by
  have := T.probV
  have := T.probC
  set t := (T.clo + T.vhi) / 2 with ht
  have ht1 : T.clo < t := by linarith
  have ht2 : t < T.vhi := by linarith
  have hV := T.fullV (max t T.vlo) T.vhi (le_max_right _ _) (max_lt ht2 T.v_lt) le_rfl
  have hC := T.fullC T.clo (min t T.chi) le_rfl (lt_min ht1 T.c_lt) (min_le_right _ _)
  have hbox : 0 < (T.μV.prod T.μC)
      (Set.Ioo (max t T.vlo) T.vhi ×ˢ Set.Ioo T.clo (min t T.chi)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hV.ne' hC.ne'
  rw [← T.mp_pair.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
    at hbox
  refine hbox.trans_le (measure_mono fun x hx => ?_)
  have h3 : max t T.vlo < x 0 := hx.1.1
  have h4 : -x 1 < min t T.chi := hx.2.2
  refine ⟨?_, (le_max_right _ _).trans_lt h3, ?_⟩
  · have := (le_max_left t T.vlo).trans_lt h3
    have := h4.trans_le (min_le_left _ _)
    linarith
  · change -T.chi < x 1
    have := h4.trans_le (min_le_right _ _)
    linarith

/-! ### Proposition 5.7 -/

/-- Every incentive compatible and individually rational mechanism that trades whenever `V > C` has
at most the expected surplus of the VCG mechanism, and that is negative. -/
theorem trade_revenue_le (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) (hM : M.IsRegular T)
    (heff : M.IsEfficient T) (hIC : M.IsIC T) (hIR : M.IsIR T) :
    M.toDirect.revenue T.toEnv ≤ (vcg T.toEnv tradeRule).revenue T.toEnv ∧
      (vcg T.toEnv tradeRule).revenue T.toEnv < 0 := by
  obtain ⟨hp0, hp1⟩ := TradeMechanism.toDirect_payoff hM
  have hneg : ∀ {x : ℝ}, x ∈ T.toEnv.X 1 → -x ∈ Set.Icc T.clo T.chi := TradeEnv.mem_X_one.1
  refine trade_deficit_env (E := T.toEnv) (K := M.toDirect) T.finiteMeans
    (by change T.vlo + -T.chi < 0; linarith) (T.overlap_pos h2)
    (TradeMechanism.toDirect_regular hM)
    (fun i => ((hM.meas.comp T.mp_pair.measurable).aestronglyMeasurable))
    (fun x hx => ⟨rfl, hM.prob _ (hx 0) _ (hneg (hx 1))⟩) (fun i x hx z hz => ?_)
    (fun i x hx => ?_) fun x hx hlt => heff _ (hx 0) _ (hneg (hx 1)) (by linarith)
  · rw [DirectMechanism.payoff]
    fin_cases i
    · exact (hp0 x z hz).trans_le ((hIC.buyer x hx z hz).trans_eq (hp0 x x hx).symm)
    · exact (hp1 x z hz).trans_le
        ((hIC.seller _ (hneg hx) _ (hneg hz)).trans_eq (hp1 x x hx).symm)
  · rw [DirectMechanism.payoff]
    fin_cases i
    · exact (hIR.buyer x hx).trans_eq (hp0 x x hx).symm
    · exact (hIR.seller _ (hneg hx)).trans_eq (hp1 x x hx).symm

/-- **p. 80** (Krishna): if `v̲ < c̄` and `v̄ > c̲`, every incentive compatible and individually
rational mechanism in which the good is traded whenever `V > C` runs a deficit in expectation: the
buyer's expected payment is less than the seller's expected receipt. -/
theorem trade_deficit (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) (hM : M.IsRegular T)
    (heff : M.IsEfficient T) (hIC : M.IsIC T) (hIR : M.IsIR T) :
    ∫ x, M.P x.1 x.2 ∂(T.μV.prod T.μC) < ∫ x, M.R x.1 x.2 ∂(T.μV.prod T.μC) := by
  have h := trade_revenue_le h1 h2 hM heff hIC hIR
  rw [TradeMechanism.toDirect_revenue hM] at h
  linarith [h.1, h.2]

/-- **Proposition 5.7** (Krishna, p. 79), Myerson and Satterthwaite. If `v̲ < c̄` and `v̄ > c̲`,
there is no mechanism for the bilateral trade problem that is efficient, incentive compatible and
individually rational and balances the budget. The text allows `v̄ = c̲`, where the statement is
false; see `proposition_5_7_printed_false`. -/
theorem proposition_5_7 (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) :
    ¬ ∃ M : TradeMechanism, M.IsRegular T ∧ M.IsEfficient T ∧ M.IsIC T ∧ M.IsIR T ∧
      M.IsBalanced T := by
  rintro ⟨M, hM, heff, hIC, hIR, hbal⟩
  have := T.probV
  have := T.probC
  refine (trade_deficit h1 h2 hM heff hIC hIR).ne (integral_congr_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae T.carriedV,
    Measure.quasiMeasurePreserving_snd.ae T.carriedC] with x hv hc using hbal _ hv _ hc

/-- A trade environment with uniform laws on `[a, a + 1]` and `[b, b + 1]`. -/
noncomputable def uniformTrade (a b : ℝ) : TradeEnv where
  vlo := a
  vhi := a + 1
  clo := b
  chi := b + 1
  μV := volume.restrict (Set.Icc a (a + 1))
  μC := volume.restrict (Set.Icc b (b + 1))
  v_lt := by linarith
  c_lt := by linarith
  probV := ⟨by simp⟩
  probC := ⟨by simp⟩
  carriedV := ae_restrict_mem measurableSet_Icc
  carriedC := ae_restrict_mem measurableSet_Icc
  fullV s t hs hst ht := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hs ht))]
    simpa using hst
  fullC s t hs hst ht := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hs ht))]
    simpa using hst

/-- **Proposition 5.7** (Krishna, p. 79), as printed, is false at the boundary `v̄ = c̲`, which the
text allows. If `V` is uniform on `[0, 1]` and `C` is uniform on `[1, 2]`, never trading and never
paying is efficient, incentive compatible, individually rational and balances the budget. -/
theorem proposition_5_7_printed_false : ∃ T : TradeEnv, T.vlo < T.chi ∧ T.clo ≤ T.vhi ∧
    ∃ M : TradeMechanism, M.IsRegular T ∧ M.IsEfficient T ∧ M.IsIC T ∧ M.IsIR T ∧
      M.IsBalanced T := by
  refine ⟨uniformTrade 0 1, by norm_num [uniformTrade], by norm_num [uniformTrade],
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩, ?_, fun v hv c hc hlt => ?_, ?_, ?_,
    fun _ _ _ _ => rfl⟩
  · exact ⟨measurable_const, fun _ _ _ _ => by simp, fun _ _ => integrable_zero _ _ _,
      fun _ _ => integrable_zero _ _ _, integrable_zero _ _ _, integrable_zero _ _ _⟩
  · have h1 : v ≤ 0 + 1 := hv.2
    have h2 : 1 ≤ c := hc.1
    linarith
  · constructor <;> intros <;>
      simp [TradeMechanism.buyerPayoff, TradeMechanism.sellerPayoff]
  · constructor <;> intros <;>
      simp [TradeMechanism.buyerPayoff, TradeMechanism.sellerPayoff]

/-- **p. 77** (Krishna): the AGV mechanism may violate individual rationality. In every trade
problem with `v̲ < c̄` and `v̄ > c̲` it does, because it is efficient, incentive compatible and
balances the budget. -/
theorem claim_5_agv_not_ir (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi) :
    ¬ (agv T.toEnv tradeRule).IsIR T.toEnv := by
  intro hIR
  have hE := T.finiteMeans
  have hQ := tradeRule_efficient T.toEnv
  have hA := tradeAlloc_bounded
  have hbal : IsBalancedMechanism T.toEnv tradeAlloc (agv T.toEnv tradeRule) :=
    ⟨agv_isRegular hE hA hQ, agv_M_integrable hE hA hQ, hQ, (agv_isIC hE hA hQ).1, hIR,
      fun x _ => agv_balanced _ _ x⟩
  obtain ⟨hVr, hVic, hVir⟩ := claim_5_vcg hE hA tradeAlloc_nonneg hQ
  have h3 := (proposition_5_6 hE hA tradeAlloc_nonneg hQ).1 ⟨_, hbal⟩
  have hlo : T.toEnv.IsProfile T.toEnv.lo := T.toEnv.lo_mem
  have h4 := (trade_deficit_env (K := vcg T.toEnv tradeRule) hE
    (by change T.vlo + -T.chi < 0; linarith) (T.overlap_pos h2) hVr
    (fun i => (hQ.meas i).aestronglyMeasurable) (fun x _ => tradeRule_mem x) hVic hVir
    fun x _ hx => by simp only [vcg, vcgAt, tradeRule, hx, ↓reduceIte]).2
  have h5 := (vcgAt_revenue hE hA hQ hlo).2
  change (vcgAt T.toEnv.lo tradeRule).revenue T.toEnv < 0 at h4
  rw [h5] at h4
  exact absurd h3 (not_le.2 h4)

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The VCG mechanism for bilateral trade

Krishna, *Auction Theory*, the proof of Proposition 5.7 (pp. 79-80).

* `tradeVCG T`: trade iff `V > C`; then the buyer pays `max {C, v̲}` and the seller receives
  `min {V, c̄}`. `tradeVCG_eq_vcg`: these are the payments (5.22).
* `tradeVCG_dominant`: truth-telling is a weakly dominant strategy for both agents.
  `tradeVCG_isRegular`, `tradeVCG_properties`: the mechanism is efficient, incentive compatible and
  individually rational.
* `claim_5_trade_payoffs`: the types with a positive expected payoff. A buyer with a value
  `v > v̲` need not have one (`buyer_payoff_printed_false`).
* `claim_5_trade_deficit`: the deficit is `min {V, c̄} - max {C, v̲}`. It equals `V - C` only if
  `V ≤ c̄` and `C ≥ v̲` (`trade_deficit_printed_false`).
* `claim_5_trade_other`: every other efficient, incentive compatible and individually rational
  mechanism has at least the expected deficit of the VCG mechanism.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-- **p. 79** (Krishna): the VCG mechanism for bilateral trade. If `V ≤ C` there is no trade and no
payment. If `V > C` the good is traded, the buyer pays `max {C, v̲}` and the seller receives
`min {V, c̄}`. -/
noncomputable def tradeVCG (T : TradeEnv) : TradeMechanism where
  p v c := if c < v then 1 else 0
  P v c := if c < v then max c T.vlo else 0
  R v c := if c < v then min v T.chi else 0

variable {T : TradeEnv}

/-- The mechanism on p. 79 is the VCG mechanism (5.22) for the trade problem. -/
theorem tradeVCG_eq_vcg {x : Fin 2 → ℝ} (hx : T.toEnv.IsProfile x) :
    (tradeVCG T).toDirect.Q x = (vcg T.toEnv tradeRule).Q x ∧
      (tradeVCG T).toDirect.M x = (vcg T.toEnv tradeRule).M x := by
  have h0 : x 0 ∈ Set.Icc T.vlo T.vhi := hx 0
  have h1 := TradeEnv.mem_X_one.1 (hx 1)
  have hiff : -x 1 < x 0 ↔ 0 < x 0 + x 1 := by constructor <;> intro h <;> linarith
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp only [TradeMechanism.toDirect, tradeVCG, vcg, vcgAt, tradeRule, hiff]
  · have hw := welfare_tradeRule x
    have e0 := welfare_eq_add tradeRule 0 x
    have e1 := welfare_eq_add tradeRule 1 x
    have hr : ∀ i, tradeRule x i = if 0 < x 0 + x 1 then 1 else 0 := fun _ => rfl
    rw [hw, hr] at e0 e1
    fin_cases i
    · change (if -x 1 < x 0 then max (-x 1) T.vlo else 0) = _
      rw [equation_5_22]
      change _ = welfare tradeRule (Function.update x 0 T.vlo) - welfareOthers tradeRule 0 x
      rw [welfare_tradeRule]
      simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
      by_cases h : 0 < x 0 + x 1
      · simp only [hiff, h, ↓reduceIte] at e0 ⊢
        rw [max_eq_left h.le] at e0
        rcases max_cases (-x 1) T.vlo with h2 | h2 <;>
          rcases max_cases (T.vlo + x 1) 0 with h3 | h3 <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · simp only [hiff, h, ↓reduceIte] at e0 ⊢
        rw [max_eq_right (not_lt.1 h)] at e0
        rw [max_eq_right (by linarith [h0.1, not_lt.1 h])]
        linarith
    · change -(if -x 1 < x 0 then min (x 0) T.chi else 0) = _
      rw [equation_5_22]
      change _ = welfare tradeRule (Function.update x 1 (-T.chi)) - welfareOthers tradeRule 1 x
      rw [welfare_tradeRule]
      simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      by_cases h : 0 < x 0 + x 1
      · simp only [hiff, h, ↓reduceIte] at e1 ⊢
        rw [max_eq_left h.le] at e1
        rcases min_cases (x 0) T.chi with h2 | h2 <;>
          rcases max_cases (x 0 + -T.chi) 0 with h3 | h3 <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · simp only [hiff, h, ↓reduceIte] at e1 ⊢
        rw [max_eq_right (not_lt.1 h)] at e1
        rw [max_eq_right (by linarith [h1.2, not_lt.1 h])]
        linarith

/-- The gain of a buyer who reports his value `v ≥ v̲`, and of a seller who reports her cost
`c ≤ c̄`. -/
theorem tradeVCG_gain {v c : ℝ} :
    (tradeVCG T).p v c * v - (tradeVCG T).P v c = (if c < v then v - max c T.vlo else 0) ∧
      (tradeVCG T).R v c - (tradeVCG T).p v c * c =
        if c < v then min v T.chi - c else 0 := by
  simp only [tradeVCG]
  split_ifs <;> simp

/-- **p. 80** (Krishna): it is a weakly dominant strategy for the buyer to announce his value and
for the seller to announce her cost: this is optimal against every report of the other agent. -/
theorem tradeVCG_dominant {v c : ℝ} (hv : T.vlo ≤ v) (hc : c ≤ T.chi) (z t : ℝ) :
    (tradeVCG T).p z t * v - (tradeVCG T).P z t ≤ (tradeVCG T).p v t * v - (tradeVCG T).P v t ∧
      (tradeVCG T).R t z - (tradeVCG T).p t z * c ≤
        (tradeVCG T).R t c - (tradeVCG T).p t c * c := by
  constructor
  · rw [tradeVCG_gain.1]
    simp only [tradeVCG]
    split_ifs with h1 h2 h2
    · linarith
    · linarith [le_max_left t T.vlo]
    · rw [zero_mul, sub_zero]
      exact sub_nonneg.2 (max_le h2.le hv)
    · simp
  · rw [tradeVCG_gain.2]
    simp only [tradeVCG]
    split_ifs with h1 h2 h2
    · linarith
    · linarith [min_le_left t T.chi]
    · rw [zero_mul, sub_zero]
      exact sub_nonneg.2 (le_min h2.le hc)
    · simp

theorem measurable_tradeVCG (T : TradeEnv) :
    (Measurable fun x : ℝ × ℝ => (tradeVCG T).p x.1 x.2) ∧
      (Measurable fun x : ℝ × ℝ => (tradeVCG T).P x.1 x.2) ∧
      Measurable fun x : ℝ × ℝ => (tradeVCG T).R x.1 x.2 := by
  have hs : MeasurableSet {x : ℝ × ℝ | x.2 < x.1} := measurableSet_lt measurable_snd measurable_fst
  exact ⟨Measurable.ite hs measurable_const measurable_const,
    Measurable.ite hs (measurable_snd.max measurable_const) measurable_const,
    Measurable.ite hs (measurable_fst.min measurable_const) measurable_const⟩

/-- The payments of the VCG mechanism are bounded. -/
theorem tradeVCG_bound {v c : ℝ} (hv : v ∈ Set.Icc T.vlo T.vhi) (hc : c ∈ Set.Icc T.clo T.chi) :
    ‖(tradeVCG T).P v c‖ ≤ |T.vlo| + |T.vhi| + |T.clo| + |T.chi| ∧
      ‖(tradeVCG T).R v c‖ ≤ |T.vlo| + |T.vhi| + |T.clo| + |T.chi| := by
  have h1 := abs_nonneg T.vlo
  have h2 := abs_nonneg T.vhi
  have h3 := abs_nonneg T.clo
  have h4 := abs_nonneg T.chi
  have h5 : |v| ≤ |T.vlo| + |T.vhi| := (abs_le_max_abs_abs hv.1 hv.2).trans
    (max_le (by linarith) (by linarith))
  have h6 : |c| ≤ |T.clo| + |T.chi| := (abs_le_max_abs_abs hc.1 hc.2).trans
    (max_le (by linarith) (by linarith))
  simp only [tradeVCG, Real.norm_eq_abs]
  constructor
  · split_ifs
    · exact abs_max_le_max_abs_abs.trans (max_le (by linarith) (by linarith))
    · rw [abs_zero]; linarith
  · split_ifs
    · exact abs_min_le_max_abs_abs.trans (max_le (by linarith) (by linarith))
    · rw [abs_zero]; linarith

theorem tradeVCG_isRegular (T : TradeEnv) : (tradeVCG T).IsRegular T := by
  have := T.probV
  have := T.probC
  obtain ⟨m1, m2, m3⟩ := measurable_tradeVCG T
  have hae : ∀ᵐ x ∂(T.μV.prod T.μC), x.1 ∈ Set.Icc T.vlo T.vhi ∧ x.2 ∈ Set.Icc T.clo T.chi :=
    (Measure.quasiMeasurePreserving_fst.ae T.carriedV).and
      (Measure.quasiMeasurePreserving_snd.ae T.carriedC)
  refine ⟨m1, fun v _ c _ => ?_, fun v hv => ?_, fun c hc => ?_, ?_, ?_⟩
  · simp only [tradeVCG]; split_ifs <;> simp
  · exact Integrable.of_bound (m2.comp measurable_prodMk_left).aestronglyMeasurable _
      (T.carriedC.mono fun c hc => (tradeVCG_bound hv hc).1)
  · exact Integrable.of_bound (m3.comp measurable_prodMk_right).aestronglyMeasurable _
      (T.carriedV.mono fun v hv => (tradeVCG_bound hv hc).2)
  · exact Integrable.of_bound m2.aestronglyMeasurable _
      (hae.mono fun x hx => (tradeVCG_bound hx.1 hx.2).1)
  · exact Integrable.of_bound m3.aestronglyMeasurable _
      (hae.mono fun x hx => (tradeVCG_bound hx.1 hx.2).2)

/-- The integrals that define the expected payoffs exist. -/
theorem trade_payoff_integrable {M : TradeMechanism} (hM : M.IsRegular T) :
    (∀ v, ∀ z ∈ Set.Icc T.vlo T.vhi, Integrable (fun c => M.p z c * v - M.P z c) T.μC) ∧
      ∀ c, ∀ z ∈ Set.Icc T.clo T.chi, Integrable (fun v => M.R v z - M.p v z * c) T.μV :=
  ⟨fun v z hz => ((TradeMechanism.integrable_p_buyer hM hz).mul_const v).sub (hM.buyerInt z hz),
    fun c z hz => (hM.sellerInt z hz).sub
      ((TradeMechanism.integrable_p_seller hM hz).mul_const c)⟩

/-- **p. 80** (Krishna): the VCG mechanism for bilateral trade is efficient, incentive compatible
and individually rational. -/
theorem tradeVCG_properties (T : TradeEnv) :
    (tradeVCG T).IsEfficient T ∧ (tradeVCG T).IsIC T ∧ (tradeVCG T).IsIR T := by
  obtain ⟨i1, i2⟩ := trade_payoff_integrable (tradeVCG_isRegular T)
  refine ⟨fun v _ c _ h => by simp only [tradeVCG, h, ↓reduceIte], ⟨fun v hv z hz => ?_,
    fun c hc z hz => ?_⟩, ⟨fun v hv => ?_, fun c hc => ?_⟩⟩
  · exact integral_mono (i1 v z hz) (i1 v v hv) fun t =>
      (tradeVCG_dominant hv.1 (le_refl T.chi) z t).1
  · exact integral_mono (i2 c z hz) (i2 c c hc) fun t =>
      (tradeVCG_dominant (le_refl T.vlo) hc.2 z t).2
  · refine integral_nonneg fun c => ?_
    change 0 ≤ (tradeVCG T).p v c * v - (tradeVCG T).P v c
    rw [tradeVCG_gain.1]
    split_ifs with h
    · exact sub_nonneg.2 (max_le h.le hv.1)
    · exact le_rfl
  · refine integral_nonneg fun v => ?_
    change 0 ≤ (tradeVCG T).R v c - (tradeVCG T).p v c * c
    rw [tradeVCG_gain.2]
    split_ifs with h
    · exact sub_nonneg.2 (le_min h.le hc.2)
    · exact le_rfl

/-- **p. 80** (Krishna), corrected: in the VCG mechanism a buyer with value `v` has a positive
expected payoff iff `v > v̲` and `v > c̲`, and otherwise the payoff `0`; a seller with cost `c` has
a positive expected payoff iff `c < c̄` and `c < v̄`, and otherwise the payoff `0`. -/
theorem claim_5_trade_payoffs :
    (∀ v ∈ Set.Icc T.vlo T.vhi,
      (T.vlo < v ∧ T.clo < v → 0 < (tradeVCG T).buyerPayoff T v v) ∧
        (¬ (T.vlo < v ∧ T.clo < v) → (tradeVCG T).buyerPayoff T v v = 0)) ∧
      ∀ c ∈ Set.Icc T.clo T.chi,
        (c < T.chi ∧ c < T.vhi → 0 < (tradeVCG T).sellerPayoff T c c) ∧
          (¬ (c < T.chi ∧ c < T.vhi) → (tradeVCG T).sellerPayoff T c c = 0) := by
  obtain ⟨i1, i2⟩ := trade_payoff_integrable (tradeVCG_isRegular T)
  refine ⟨fun v hv => ⟨fun h => ?_, fun h => ?_⟩, fun c hc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hnn : ∀ c, 0 ≤ (tradeVCG T).p v c * v - (tradeVCG T).P v c := fun c => by
      rw [tradeVCG_gain.1]
      split_ifs with h'
      · exact sub_nonneg.2 (max_le h'.le hv.1)
      · exact le_rfl
    refine (integral_pos_iff_support_of_nonneg hnn (i1 v v hv)).2 ?_
    refine (T.fullC T.clo (min v T.chi) le_rfl (lt_min h.2 T.c_lt) (min_le_right _ _)).trans_le
      (measure_mono fun c hc => ?_)
    have hcv : c < v := hc.2.trans_le (min_le_left _ _)
    rw [Function.mem_support, tradeVCG_gain.1]
    simp only [hcv, ↓reduceIte]
    exact (sub_pos.2 (max_lt hcv h.1)).ne'
  · refine integral_eq_zero_of_ae (T.carriedC.mono fun c hc => ?_)
    change (tradeVCG T).p v c * v - (tradeVCG T).P v c = 0
    rw [tradeVCG_gain.1]
    split_ifs with h'
    · have hv' : v = T.vlo := by
        by_contra hne
        exact h ⟨lt_of_le_of_ne hv.1 (Ne.symm hne), hc.1.trans_lt h'⟩
      rw [max_eq_right (hv' ▸ h'.le), hv', sub_self]
    · rfl
  · have hnn : ∀ v, 0 ≤ (tradeVCG T).R v c - (tradeVCG T).p v c * c := fun v => by
      rw [tradeVCG_gain.2]
      split_ifs with h'
      · exact sub_nonneg.2 (le_min h'.le hc.2)
      · exact le_rfl
    refine (integral_pos_iff_support_of_nonneg hnn (i2 c c hc)).2 ?_
    refine (T.fullV (max c T.vlo) T.vhi (le_max_right _ _) (max_lt h.2 T.v_lt) le_rfl).trans_le
      (measure_mono fun v hv => ?_)
    have hcv : c < v := (le_max_left _ _).trans_lt hv.1
    rw [Function.mem_support, tradeVCG_gain.2]
    simp only [hcv, ↓reduceIte]
    exact (sub_pos.2 (lt_min hcv h.1)).ne'
  · refine integral_eq_zero_of_ae (T.carriedV.mono fun v hv => ?_)
    change (tradeVCG T).R v c - (tradeVCG T).p v c * c = 0
    rw [tradeVCG_gain.2]
    split_ifs with h'
    · have hc' : c = T.chi := by
        by_contra hne
        exact h ⟨lt_of_le_of_ne hc.2 hne, h'.trans_le hv.2⟩
      rw [min_eq_right (hc' ▸ h'.le), hc', sub_self]
    · rfl

/-- **p. 80** (Krishna), as printed, is false: a buyer with a value `v > v̲` need not have a
positive expected payoff. If `V` is uniform on `[0, 1]` and `C` on `[1/2, 3/2]`, the value `1/4`
never trades. (Similarly for the seller.) -/
theorem buyer_payoff_printed_false : ∃ T : TradeEnv, T.vlo < T.chi ∧ T.clo < T.vhi ∧
    ∃ v ∈ Set.Icc T.vlo T.vhi, T.vlo < v ∧ (tradeVCG T).buyerPayoff T v v = 0 := by
  have hv : (1 / 4 : ℝ) ∈ Set.Icc (uniformTrade 0 (1 / 2)).vlo (uniformTrade 0 (1 / 2)).vhi := by
    constructor <;> norm_num [uniformTrade]
  refine ⟨uniformTrade 0 (1 / 2), by norm_num [uniformTrade], by norm_num [uniformTrade], 1 / 4,
    hv, by norm_num [uniformTrade], (claim_5_trade_payoffs.1 _ hv).2 fun h => ?_⟩
  have h2 : (1 / 2 : ℝ) < 1 / 4 := h.2
  norm_num at h2

/-- **p. 80** (Krishna), corrected: when there is trade the VCG mechanism has the deficit
`R - P = min {V, c̄} - max {C, v̲}`. If `v̲ < c̄` it is never negative, and it is positive unless
`V = v̲` or `C = c̄`. It is at most the gain from trade `V - C`, with equality iff `V ≤ c̄` and
`C ≥ v̲`. Without trade there are no payments. -/
theorem claim_5_trade_deficit (h1 : T.vlo < T.chi) {v c : ℝ} (hv : v ∈ Set.Icc T.vlo T.vhi)
    (hc : c ∈ Set.Icc T.clo T.chi) :
    (v ≤ c → (tradeVCG T).P v c = 0 ∧ (tradeVCG T).R v c = 0) ∧
      (c < v → (tradeVCG T).R v c - (tradeVCG T).P v c = min v T.chi - max c T.vlo ∧
        0 ≤ (tradeVCG T).R v c - (tradeVCG T).P v c ∧
        (T.vlo < v → c < T.chi → 0 < (tradeVCG T).R v c - (tradeVCG T).P v c) ∧
        (tradeVCG T).R v c - (tradeVCG T).P v c ≤ v - c ∧
        ((tradeVCG T).R v c - (tradeVCG T).P v c = v - c ↔ v ≤ T.chi ∧ T.vlo ≤ c)) := by
  refine ⟨fun h => by simp only [tradeVCG, not_lt.2 h, ↓reduceIte, and_self], fun h => ?_⟩
  have h0 : (tradeVCG T).R v c - (tradeVCG T).P v c = min v T.chi - max c T.vlo := by
    simp only [tradeVCG, h, ↓reduceIte]
  rw [h0]
  have h2 := min_le_left v T.chi
  have h3 := le_max_left c T.vlo
  refine ⟨rfl, sub_nonneg.2 (max_le (le_min h.le hc.2) (le_min hv.1 h1.le)),
    fun h4 h5 => sub_pos.2 (max_lt (lt_min h h5) (lt_min h4 h1)), by linarith,
    fun h4 => ⟨?_, ?_⟩, fun h4 => by rw [min_eq_left h4.1, max_eq_left h4.2]⟩
  · have : min v T.chi = v := by linarith
    exact min_eq_left_iff.1 this
  · have : max c T.vlo = c := by linarith
    exact max_eq_left_iff.1 this

/-- **p. 80** (Krishna), as printed, is false: when `V > C` the deficit need not be `V - C`. If `V`
is uniform on `[1/2, 3/2]` and `C` on `[0, 1]`, then at `V = 3/2` and `C = 0` the buyer pays `1/2`
and the seller receives `1`, a deficit of `1/2`, while `V - C = 3/2`. At `V = 1/2` and `C = 0` there
is trade and no deficit. -/
theorem trade_deficit_printed_false : ∃ T : TradeEnv, T.vlo < T.chi ∧ T.clo < T.vhi ∧
    (∃ v ∈ Set.Icc T.vlo T.vhi, ∃ c ∈ Set.Icc T.clo T.chi, c < v ∧
      (tradeVCG T).R v c - (tradeVCG T).P v c = 1 / 2 ∧ v - c = 3 / 2) ∧
    ∃ v ∈ Set.Icc T.vlo T.vhi, ∃ c ∈ Set.Icc T.clo T.chi, c < v ∧
      (tradeVCG T).R v c = (tradeVCG T).P v c := by
  refine ⟨uniformTrade (1 / 2) 0, by norm_num [uniformTrade], by norm_num [uniformTrade],
    ⟨3 / 2, by constructor <;> norm_num [uniformTrade], 0,
      by constructor <;> norm_num [uniformTrade], by norm_num, ?_, by norm_num⟩,
    1 / 2, by constructor <;> norm_num [uniformTrade], 0,
      by constructor <;> norm_num [uniformTrade], by norm_num, ?_⟩
  · norm_num [tradeVCG, uniformTrade]
  · norm_num [tradeVCG, uniformTrade]

/-- **p. 80** (Krishna): every efficient, incentive compatible and individually rational mechanism
has at least the expected deficit of the VCG mechanism, which is positive. -/
theorem claim_5_trade_other {M : TradeMechanism} (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi)
    (hM : M.IsRegular T) (heff : M.IsEfficient T) (hIC : M.IsIC T) (hIR : M.IsIR T) :
    0 < ∫ x, (tradeVCG T).R x.1 x.2 ∂(T.μV.prod T.μC) -
          ∫ x, (tradeVCG T).P x.1 x.2 ∂(T.μV.prod T.μC) ∧
      ∫ x, (tradeVCG T).R x.1 x.2 ∂(T.μV.prod T.μC) -
          ∫ x, (tradeVCG T).P x.1 x.2 ∂(T.μV.prod T.μC) ≤
        ∫ x, M.R x.1 x.2 ∂(T.μV.prod T.μC) - ∫ x, M.P x.1 x.2 ∂(T.μV.prod T.μC) := by
  have h := trade_revenue_le h1 h2 hM heff hIC hIR
  have hV : (tradeVCG T).toDirect.revenue T.toEnv = (vcg T.toEnv tradeRule).revenue T.toEnv :=
    (DirectMechanism.congr_ae fun i z hz => (T.toEnv.ae_isProfile_update hz).mono fun y hy =>
      ⟨congrFun (tradeVCG_eq_vcg hy).1 i, congrFun (tradeVCG_eq_vcg hy).2 i⟩).2.2
  rw [← hV, TradeMechanism.toDirect_revenue hM,
    TradeMechanism.toDirect_revenue (tradeVCG_isRegular T)] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two buyers with uniform values: tools for the problems

Computations for the Problems 5.2-5.5 of Krishna, *Auction Theory* (pp. 80-82).

* `integral_uniform`: expectations with respect to the uniform distribution on `[0, w]`.
* `secondPriceDirect_q`: the probability `q_i(z) = ∏_{j ≠ i} F_j(z)` of winning a second-price
  auction with a reserve price `r ≤ z`; `secondPriceDirect_expectedPayment`: the expected payment as
  `E[ψ_i(X_i) q_i(X_i)]`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- An expectation with respect to the uniform distribution on `[0, w]`. -/
theorem integral_uniform {w : ℝ} (hw : 0 < w) (g : ℝ → ℝ) :
    ∫ x, g x ∂(ValueDist.uniformDist w hw).law = (∫ x in (0 : ℝ)..w, g x) / w := by
  rw [ValueDist.integral_law_openSupport, ValueDist.uniformDist_ω, openSupport_coe,
    intervalIntegral.integral_of_le hw.le, integral_Ioc_eq_integral_Ioo, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  change g x * (ValueDist.uniformDist w hw).f x = g x / w
  rw [ValueDist.uniformDist_f hw hx]
  ring

/-- The integral of a quadratic polynomial. -/
theorem integral_quadratic (a b c s t : ℝ) : ∫ z in s..t, (a * z ^ 2 + b * z + c) =
    a * (t ^ 3 - s ^ 3) / 3 + b * (t ^ 2 - s ^ 2) / 2 + c * (t - s) := by
  have h : ∀ z ∈ Set.uIcc s t, HasDerivAt (fun z => a * z ^ 3 / 3 + b * z ^ 2 / 2 + c * z)
      (a * z ^ 2 + b * z + c) z := fun z _ => by
    have h1 := (((hasDerivAt_pow 3 z).const_mul a).div_const 3).add
      (((hasDerivAt_pow 2 z).const_mul b).div_const 2)
    refine (h1.add ((hasDerivAt_id z).const_mul c)).congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Cutting off the values below a reserve price `r`. -/
theorem integral_cutoff {r w : ℝ} (hr : 0 ≤ r) (hrw : r ≤ w) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ z in (0 : ℝ)..w, (if r ≤ z then h z else 0) = ∫ z in r..w, h z := by
  have h1 : ∫ z in (0 : ℝ)..r, (if r ≤ z then h z else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      simp only [not_le.2 hz.2, ↓reduceIte]
  have h2 : Set.EqOn (fun z => if r ≤ z then h z else 0) h (Set.uIcc r w) := fun z hz => by
    rw [Set.uIcc_of_le hrw] at hz
    simp only [hz.1, ↓reduceIte]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun z => if r ≤ z then h z else 0) volume a b :=
    fun a b => by
      have h3 : (fun z => if r ≤ z then h z else 0) = (Set.Ici r).indicator h := by
        funext z; by_cases hz : r ≤ z <;> simp [hz]
      rw [h3, intervalIntegrable_iff]
      exact ((hh.intervalIntegrable a b).def').indicator measurableSet_Ici
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r w), h1, zero_add,
    intervalIntegral.integral_congr h2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the second-price auction with reserve price `r` a buyer with the value `z` gets the object
with probability `∏_{j ≠ i} F_j(z)` if `z ≥ r`, and with probability `0` if `z < r`. -/
theorem secondPriceDirect_q (D : ι → ValueDist) (r : ℝ) (i : ι) (z : ℝ) :
    (secondPriceDirect ι r).q (Env.ofDists D) i z =
      if r ≤ z then ∏ j ∈ Finset.univ.erase i, (D j).F z else 0 := by
  have := (Env.ofDists D).prob
  change winChance r (Env.ofDists D).μ (fun _ x => x) i z = _
  split_ifs with h
  · rw [winChance_eq_prod (β := fun _ x => x) (fun _ => aemeasurable_id') h fun j _ => ?_]
    · exact Finset.prod_congr rfl fun j _ => (D j).law_real_Iio z
    · have := (D j).noAtoms_law
      exact (measure_singleton z : (D j).law {z} = 0)
  · exact winChance_of_lt_reserve _ _ _ (not_le.1 h)

/-- In the second-price auction with a reserve price a buyer with the value `0` pays nothing. -/
theorem secondPriceDirect_m_zero (E : Env ι) {r : ℝ} (hr : 0 ≤ r) (i : ι) :
    (secondPriceDirect ι r).m E i 0 = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have h := secondPriceDirect_M_mem hr (Function.update y i 0) i
  rw [Function.update_self, mul_zero] at h
  exact le_antisymm h.2 h.1

/-- The expected revenue of the second-price auction with a reserve price, in terms of the virtual
valuations. -/
theorem secondPriceDirect_expectedPayment {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {r : ℝ} (hr : 0 ≤ r) :
    (secondPriceDirect ι r).revenue (Env.ofDists D) = ∑ i, ∫ z, virtualValue (D i) z *
      (if r ≤ z then ∏ j ∈ Finset.univ.erase i, (D j).F z else 0) ∂(D i).law := by
  have hadm := secondPriceDirect_admissible D hr
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (claim_5_expectedPayment hadm.regular hadm.feasible hadm.ic i (hD i)).2.2.trans ?_
  rw [secondPriceDirect_m_zero _ hr, zero_add]
  simp only [secondPriceDirect_q]

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 5.1: surplus extraction

Krishna, *Auction Theory*, Problem 5.1 (p. 80): with independent values no incentive compatible and
individually rational mechanism extracts the whole surplus from the buyers.

The whole surplus is `E[max {X₁, …, X_N}]`, the largest expected surplus that the sale can create.
`problem_5_1` shows that the expected revenue of every such mechanism is smaller. As the problem
asks, only the results of §5.1 are used: the payoff formula (5.5) and the identity "revenue equals
welfare of the allocation minus payoffs of the buyers", which follows from (5.3). The virtual
valuations of §5.2 do not appear. The buyers may be asymmetric, and no regularity is assumed.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ValueDist} {K : DirectMechanism ι}

/-- If a buyer's expected payoff is zero almost surely, he almost never gets the object. -/
theorem q_eq_zero_of_payoff (hK : Admissible D K) {i : ι}
    (h0 : ∀ᵐ x ∂(D i).law, K.payoff (Env.ofDists D) i x = 0) {x : ℝ}
    (hx : x ∈ openSupport (D i).ω) : K.q (Env.ofDists D) i x = 0 := by
  obtain ⟨y, hxy, hy⟩ := exists_real_between hx.2
  have hxX : x ∈ (Env.ofDists D).X i := openSupport_subset_closedSupport _ hx
  have hyX : y ∈ (Env.ofDists D).X i := ⟨hx.1.le.trans hxy.le, hy.le⟩
  have hpos := law_Ioo_pos (D i) hxy hxX hyX
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Ioo x y, K.payoff (Env.ofDists D) i t = 0 := by
    by_contra hn
    push Not at hn
    exact hpos.ne' (measure_mono_null (fun t ht => hn t ht) (ae_iff.1 h0))
  have htX := (Env.ofDists D).Icc_subset hxX hyX ⟨ht.1.le, ht.2.le⟩
  have h1 := (DirectMechanism.equation_5_5 hK.regular).1 hK.ic i x hxX t htX
  have h2 := hK.ir i x hxX
  have h3 := (q_mem_Icc hK.regular hK.feasible hxX).1
  rw [ht0] at h1
  refine le_antisymm ?_ h3
  by_contra hlt
  have := mul_pos (not_le.1 hlt) (sub_pos.2 ht.1)
  linarith

/-- **Problem 5.1** (Krishna, p. 80): if the values are independent, the expected revenue of every
incentive compatible and individually rational mechanism is less than the whole surplus
`E[max {X₁, …, X_N}]`. -/
theorem problem_5_1 [Nonempty ι] (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hK : Admissible D K) :
    K.revenue (Env.ofDists D) < ∫ x, orderStat 1 x ∂(Env.ofDists D).prior := by
  set E := Env.ofDists D with hE
  have := E.prob
  have hEf : E.FiniteMeans := hD
  have hb : ∀ x, E.IsProfile x → ∀ i, |K.Q x i| ≤ 1 := fun x hx i =>
    saleAlloc_bounded _ (hK.feasible x hx) i
  obtain ⟨hUi, hrev⟩ := revenue_eq_welfare hEf hK.regular hK.measurable hb hK.ic
  have hQx := fun i => integrable_alloc_mul hEf hK.measurable hb i
  have hWi : Integrable (welfare K.Q) E.prior := integrable_finsetSum _ fun i _ => hQx i
  -- the surplus of the allocation is at most the whole surplus
  have hmax0 : ∀ x, E.IsProfile x → ∀ i, 0 ≤ x i := fun x hx i => (hx i).1
  have hmaxi : Integrable (fun x : ι → ℝ => orderStat 1 x) E.prior := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ =>
      (Env.integrable_eval hEf i).abs) (measurable_orderStat 1).aestronglyMeasurable ?_
    filter_upwards [E.ae_isProfile] with x hx
    have h0 := (hmax0 x hx (Classical.arbitrary ι)).trans (le_orderStat_one x _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (orderStat_one_le_iff _ _).2 fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |x i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hWle : ∫ x, welfare K.Q x ∂E.prior ≤ ∫ x, orderStat 1 x ∂E.prior := by
    refine integral_mono_ae hWi hmaxi ?_
    filter_upwards [E.ae_isProfile] with x hx
    have hf := hK.feasible x hx
    have h0 := (hmax0 x hx (Classical.arbitrary ι)).trans (le_orderStat_one x _)
    calc welfare K.Q x ≤ ∑ i, K.Q x i * orderStat 1 x := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (le_orderStat_one x i) (hf.1 i)
      _ = (∑ i, K.Q x i) * orderStat 1 x := by rw [Finset.sum_mul]
      _ ≤ orderStat 1 x := mul_le_of_le_one_left h0 hf.2
  have hUnn : ∀ i, 0 ≤ᵐ[E.μ i] K.payoff E i := fun i => (E.carried i).mono fun x hx => hK.ir i x hx
  have hU0 : ∀ i, 0 ≤ ∫ z, K.payoff E i z ∂(E.μ i) := fun i => integral_nonneg_of_ae (hUnn i)
  by_contra hge
  push Not at hge
  -- otherwise all payoffs vanish
  have hsum : ∑ i, ∫ z, K.payoff E i z ∂(E.μ i) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hU0 i)
  have hzero : ∀ i, ∀ᵐ z ∂(D i).law, K.payoff E i z = 0 := fun i =>
    (integral_eq_zero_iff_of_nonneg_ae (hUnn i) (hUi i)).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hU0 i).1 hsum i (Finset.mem_univ i))
  -- so that the object is almost never sold
  have hW0 : ∫ x, welfare K.Q x ∂E.prior = 0 := by
    change ∫ x, ∑ i, K.Q x i * x i ∂E.prior = 0
    rw [integral_finsetSum _ fun i _ => hQx i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(E.integral_update i (hQx i)).2]
    refine integral_eq_zero_of_ae ((D i).ae_mem_openSupport.mono fun z hz => ?_)
    simp only [Function.update_self, integral_mul_const]
    have := q_eq_zero_of_payoff hK (hzero i) hz
    rw [DirectMechanism.q] at this
    rw [this, zero_mul]
    rfl
  -- but the whole surplus is positive
  have hpos : 0 < ∫ x, orderStat 1 x ∂E.prior := by
    have hnn : 0 ≤ᵐ[E.prior] fun x => orderStat 1 x := E.ae_isProfile.mono fun x hx =>
      (hmax0 x hx (Classical.arbitrary ι)).trans (le_orderStat_one x _)
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg_ae hnn hmaxi).1 h.symm
    have := E.isProbabilityMeasure_prior
    obtain ⟨x, hx1, hx2⟩ := (h1.and (ae_posSupport D)).exists
    have := (hx2 (Classical.arbitrary ι)).1.trans_le (le_orderStat_one x _)
    exact this.ne' hx1
  linarith

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 5.2: an optimal auction with asymmetric buyers

Krishna, *Auction Theory*, Problem 5.2 (pp. 80-81). Buyer 1's value is uniform on `[0, 1 + k]` and
buyer 2's value is uniform on `[0, 1 - k]`, where `0 ≤ k < 1`.

* `problem_5_2_revenue`: the expected revenue of the second-price auction with a reserve price `r`.
* `problem_5_2_a`: the optimal reserve price. There is a number `k*` between `0.41` and `0.42`, the
  root of `11k³ - 9k² - 3k + 2` in `[0, 1/2]`. For `k < k*` the reserve price `1/2` is optimal; for
  `k > k*` the reserve price `(1 + k)/2` is optimal, which excludes buyer 2. At `k*` both are.
* `problem_5_2_b`: the optimal auction. Buyer 1 gets the object if `x₁ ≥ (1 + k)/2` and
  `x₁ - x₂ ≥ k`, and pays `max {(1 + k)/2, x₂ + k}`; buyer 2 gets it if `x₂ ≥ (1 - k)/2` and
  `x₁ - x₂ < k`, and pays `max {(1 - k)/2, x₁ - k}`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {k : ℝ}

/-- **Problem 5.2** (Krishna, p. 80): the distributions of the two values. -/
noncomputable def dist52 (h0 : 0 ≤ k) (h1 : k < 1) : Fin 2 → ValueDist :=
  ![ValueDist.uniformDist (1 + k) (by linarith), ValueDist.uniformDist (1 - k) (by linarith)]

theorem dist52_integrable (h0 : 0 ≤ k) (h1 : k < 1) (i : Fin 2) :
    Integrable (fun x => x) (dist52 h0 h1 i).law := by
  fin_cases i
  · exact uniformDist_integrable (by linarith : 0 < 1 + k)
  · exact uniformDist_integrable (by linarith : 0 < 1 - k)

theorem dist52_regular (h0 : 0 ≤ k) (h1 : k < 1) (i : Fin 2) : Regular (dist52 h0 h1 i) := by
  fin_cases i
  · exact uniformDist_regular (by linarith : 0 < 1 + k)
  · exact uniformDist_regular (by linarith : 0 < 1 - k)

/-- The expected revenue as a function of the reserve price. -/
noncomputable def revenue52 (k r : ℝ) : ℝ :=
  if r ≤ 1 - k then
    (4 * (1 - k) ^ 3 / 3 - (1 - k) ^ 2 - 4 * r ^ 3 / 3 + r ^ 2) / ((1 + k) * (1 - k)) +
      2 * k * (1 - k) / (1 + k)
  else if r ≤ 1 + k then r * (1 - r / (1 + k)) else 0

/-- **Problem 5.2.a** (Krishna, p. 81): the expected revenue of the second-price auction with the
reserve price `r`, in the equilibrium in which the buyers bid their values. For `r > 1 - k` it is
`r (1 - r / (1 + k))`, the revenue from an offer of `r` to buyer 1. -/
theorem problem_5_2_revenue (h0 : 0 ≤ k) (h1 : k < 1) {r : ℝ} (hr : 0 ≤ r) :
    (secondPrice (Fin 2) r).expRevenue (fun i => (dist52 h0 h1 i).law) (fun _ x => x) =
      revenue52 k r := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  set D₁ := ValueDist.uniformDist (1 + k) ha with hD₁
  set D₂ := ValueDist.uniformDist (1 - k) hb with hD₂
  rw [← secondPriceDirect_revenue (dist52_integrable h0 h1) hr,
    secondPriceDirect_expectedPayment (dist52_integrable h0 h1) hr, Fin.sum_univ_two]
  have e0 : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase 1 : Finset (Fin 2)) = {0} := by decide
  rw [e0, e1]
  simp only [Finset.prod_singleton]
  change ∫ z, virtualValue D₁ z * (if r ≤ z then D₂.F z else 0) ∂D₁.law +
    ∫ z, virtualValue D₂ z * (if r ≤ z then D₁.F z else 0) ∂D₂.law = _
  have hF₂ : ∀ z ∈ Set.Icc 0 (1 - k), D₂.F z = z / (1 - k) := fun z hz =>
    ValueDist.uniformDist_F hb hz
  have hF₁ : ∀ z ∈ Set.Icc 0 (1 + k), D₁.F z = z / (1 + k) := fun z hz =>
    ValueDist.uniformDist_F ha hz
  have hF₂' : ∀ z, 1 - k ≤ z → D₂.F z = 1 := fun z hz =>
    D₂.F_eq_one (EReal.coe_le_coe_iff.2 hz)
  -- the two expected payments as integrals over `[r, ω_i]`
  have hint : ∀ {w : ℝ} (hw : 0 < w) (F : ℝ → ℝ), ∫ z, virtualValue (ValueDist.uniformDist w hw) z *
      (if r ≤ z then F z else 0) ∂(ValueDist.uniformDist w hw).law =
        (∫ z in (0 : ℝ)..w, if r ≤ z then (2 * z - w) * F z else 0) / w := fun {w} hw F => by
    rw [integral_uniform]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Set.uIoc_of_le hw.le] at hz
    rw [uniformDist_virtualValue hw hz]
    split_ifs <;> simp
  rw [hint ha, hint hb]
  have hzero : ∀ {w : ℝ} (F : ℝ → ℝ), 0 < w → w ≤ r →
      ∫ z in (0 : ℝ)..w, (if r ≤ z then (2 * z - w) * F z else 0) = 0 := fun {w} F hw hwr => by
    rw [intervalIntegral.integral_of_le hw.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      simp only [not_le.2 (hz.2.trans_le hwr), ↓reduceIte]
  have hc₁ : Continuous fun z => (2 * z - (1 + k)) * D₂.F z :=
    ((continuous_const.mul continuous_id).sub continuous_const).mul D₂.F_continuous
  have hc₂ : Continuous fun z => (2 * z - (1 - k)) * D₁.F z :=
    ((continuous_const.mul continuous_id).sub continuous_const).mul D₁.F_continuous
  -- above `1 - k` buyer 1 faces the reserve price only
  have htop : ∀ {s}, 1 - k ≤ s → s ≤ 1 + k →
      ∫ z in s..(1 + k), (2 * z - (1 + k)) * D₂.F z = s * (1 + k) - s ^ 2 := fun {s} hs hs' => by
    have h : ∫ z in s..(1 + k), (2 * z - (1 + k)) * D₂.F z =
        ∫ z in s..(1 + k), (0 * z ^ 2 + 2 * z + -(1 + k)) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hs'] at hz
        rw [hF₂' z (hs.trans hz.1)]; ring
    rw [h, integral_quadratic]; ring
  rw [revenue52]
  split_ifs with hrb hra
  · have h2 : ∫ z in r..(1 - k), (2 * z - (1 + k)) * D₂.F z =
        ∫ z in r..(1 - k), (2 / (1 - k) * z ^ 2 + -((1 + k) / (1 - k)) * z + 0) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hrb] at hz
        rw [hF₂ z ⟨hr.trans hz.1, hz.2⟩]; field_simp; ring
    have h3 : ∫ z in r..(1 - k), (2 * z - (1 - k)) * D₁.F z =
        ∫ z in r..(1 - k), (2 / (1 + k) * z ^ 2 + -((1 - k) / (1 + k)) * z + 0) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hrb] at hz
        rw [hF₁ z ⟨hr.trans hz.1, hz.2.trans (by linarith)⟩]; field_simp; ring
    rw [integral_cutoff hr (by linarith) hc₁, integral_cutoff hr hrb hc₂,
      ← intervalIntegral.integral_add_adjacent_intervals (hc₁.intervalIntegrable r (1 - k))
        (hc₁.intervalIntegrable (1 - k) (1 + k)), htop le_rfl (by linarith), h2, h3,
      integral_quadratic, integral_quadratic]
    field_simp
    ring
  · push Not at hrb
    rw [hzero _ hb hrb.le, integral_cutoff hr hra hc₁, htop hrb.le hra]
    field_simp
    ring
  · push Not at hrb hra
    rw [hzero _ ha hra.le, hzero _ hb hrb.le]
    simp

/-! ### Part a: the optimal reserve price -/

/-- `12 (1 + k)(1 - k)` times the difference between the revenues at the reserve prices `1/2` and
`(1 + k)/2`. -/
def poly52 (k : ℝ) : ℝ := 11 * k ^ 3 - 9 * k ^ 2 - 3 * k + 2

/-- The value of the first formula at `r = 1/2`. -/
noncomputable def value52 (k : ℝ) : ℝ :=
  ((1 - k) * (1 + 2 * k) / 3 + 1 / (12 * (1 - k))) / (1 + k)

theorem value52_sub (h0 : 0 ≤ k) (h1 : k < 1) :
    value52 k - (1 + k) / 4 = poly52 k / (12 * ((1 + k) * (1 - k))) := by
  have ha : (1 + k : ℝ) ≠ 0 := by linarith
  have hb : (1 - k : ℝ) ≠ 0 := by linarith
  rw [value52, poly52]
  field_simp
  ring

theorem value52_sub_revenue (h0 : 0 ≤ k) (h1 : k < 1) {r : ℝ} (hr : r ≤ 1 - k) :
    value52 k - revenue52 k r = (2 * r - 1) ^ 2 * (4 * r + 1) / (12 * ((1 + k) * (1 - k))) := by
  have ha : (1 + k : ℝ) ≠ 0 := by linarith
  have hb : (1 - k : ℝ) ≠ 0 := by linarith
  simp only [value52, revenue52, hr, ↓reduceIte]
  field_simp
  ring

theorem corner_sub_revenue {r : ℝ} (hr : 1 - k < r) (hr' : r ≤ 1 + k) :
    (1 + k) / 4 - revenue52 k r = (2 * r - (1 + k)) ^ 2 / (4 * (1 + k)) := by
  have ha : (1 + k : ℝ) ≠ 0 := by linarith
  simp only [revenue52, not_le.2 hr, hr', ↓reduceIte]
  field_simp
  ring

/-- With a reserve price above `1 - k` the revenue is at most `(1 + k)/4`, with equality only at
`(1 + k)/2`. -/
theorem revenue52_le_corner (h0 : 0 ≤ k) {r : ℝ} (hr : 1 - k < r) :
    revenue52 k r ≤ (1 + k) / 4 ∧ (r ≠ (1 + k) / 2 → revenue52 k r < (1 + k) / 4) := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  by_cases hr' : r ≤ 1 + k
  · have h := corner_sub_revenue hr hr'
    refine ⟨?_, fun hne => ?_⟩
    · have : 0 ≤ (2 * r - (1 + k)) ^ 2 / (4 * (1 + k)) := by positivity
      linarith
    · have h2 : 2 * r - (1 + k) ≠ 0 := fun h3 => hne (by linarith)
      have : 0 < (2 * r - (1 + k)) ^ 2 / (4 * (1 + k)) := by positivity
      linarith
  · have h : revenue52 k r = 0 := by simp only [revenue52, not_le.2 hr, hr', ↓reduceIte]
    rw [h]
    exact ⟨by positivity, fun _ => by positivity⟩

/-- With a reserve price of at most `1 - k` the revenue is at most `value52 k`, with equality only
at `1/2`. -/
theorem revenue52_le_value (h0 : 0 ≤ k) (h1 : k < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 - k) :
    revenue52 k r ≤ value52 k ∧ (r ≠ 1 / 2 → revenue52 k r < value52 k) := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  have h := value52_sub_revenue h0 h1 hr
  refine ⟨?_, fun hne => ?_⟩
  · have : 0 ≤ (2 * r - 1) ^ 2 * (4 * r + 1) / (12 * ((1 + k) * (1 - k))) := by positivity
    linarith
  · have h2 : 2 * r - 1 ≠ 0 := fun h3 => hne (by linarith)
    have : 0 < (2 * r - 1) ^ 2 * (4 * r + 1) / (12 * ((1 + k) * (1 - k))) := by positivity
    linarith

/-- If `k ≥ 1/2`, a reserve price of at most `1 - k` yields less than `(1 + k)/4`. -/
theorem revenue52_lt_corner (h0 : 1 / 2 ≤ k) (h1 : k < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 - k) :
    revenue52 k r < (1 + k) / 4 := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  have h2 : (1 + k) / 4 - revenue52 k r = (1 - 3 * k) ^ 2 / (4 * (1 + k)) +
      ((1 - k) - r) * (((1 - k) + r) - 4 / 3 * ((1 - k) ^ 2 + (1 - k) * r + r ^ 2)) /
        ((1 + k) * (1 - k)) := by
    simp only [revenue52, hr, ↓reduceIte]
    field_simp
    ring
  have h3 : 0 ≤ ((1 - k) + r) - 4 / 3 * ((1 - k) ^ 2 + (1 - k) * r + r ^ 2) := by
    nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ 1 / 2 - (1 - k)),
      mul_nonneg hr0 (by linarith : 0 ≤ 1 / 2 - r),
      mul_nonneg hb.le (by linarith : 0 ≤ 1 / 2 - r),
      mul_nonneg hr0 (by linarith : 0 ≤ 1 / 2 - (1 - k))]
  have h4 : 0 < (1 - 3 * k) ^ 2 / (4 * (1 + k)) := by
    have : 1 - 3 * k ≠ 0 := by linarith
    positivity
  have h5 : 0 ≤ ((1 - k) - r) * (((1 - k) + r) - 4 / 3 * ((1 - k) ^ 2 + (1 - k) * r + r ^ 2)) /
      ((1 + k) * (1 - k)) :=
    div_nonneg (mul_nonneg (by linarith) h3) (mul_pos ha hb).le
  linarith

/-- `r` is the only optimal reserve price, and the revenue is `v`. -/
def UniqueOptimal52 (k r v : ℝ) : Prop :=
  0 ≤ r ∧ revenue52 k r = v ∧ ∀ s, 0 ≤ s → s ≠ r → revenue52 k s < v

theorem optimal52_half (h0 : 0 ≤ k) (h1 : k ≤ 1 / 2) (hP : 0 < poly52 k) :
    UniqueOptimal52 k (1 / 2) (value52 k) := by
  have h1' : k < 1 := by linarith
  have hd : 0 < value52 k - (1 + k) / 4 := by
    rw [value52_sub h0 h1']
    have ha : (0 : ℝ) < 1 + k := by linarith
    have hb : (0 : ℝ) < 1 - k := by linarith
    positivity
  refine ⟨by norm_num, ?_, fun s hs hne => ?_⟩
  · have h := value52_sub_revenue h0 h1' (r := 1 / 2) (by linarith)
    norm_num at h
    norm_num
    linarith
  · rcases le_or_gt s (1 - k) with h | h
    · exact (revenue52_le_value h0 h1' hs h).2 hne
    · linarith [(revenue52_le_corner h0 h).1]

theorem revenue52_corner (h0 : 1 / 3 < k) : revenue52 k ((1 + k) / 2) = (1 + k) / 4 := by
  have h := corner_sub_revenue (k := k) (r := (1 + k) / 2) (by linarith) (by linarith)
  have h2 : 2 * ((1 + k) / 2) - (1 + k) = 0 := by ring
  rw [h2] at h
  norm_num at h
  linarith

theorem optimal52_corner (h0 : 1 / 3 < k) (h1 : k < 1) (hP : poly52 k < 0 ∨ 1 / 2 ≤ k) :
    UniqueOptimal52 k ((1 + k) / 2) ((1 + k) / 4) := by
  have h0' : 0 ≤ k := by linarith
  refine ⟨by linarith, revenue52_corner h0, fun s hs hne => ?_⟩
  rcases le_or_gt s (1 - k) with h | h
  · rcases hP with hP | hP
    · have hd : value52 k - (1 + k) / 4 < 0 := by
        rw [value52_sub h0' h1]
        exact div_neg_of_neg_of_pos hP
          (mul_pos (by norm_num) (mul_pos (by linarith) (by linarith)))
      linarith [(revenue52_le_value h0' h1 hs h).1]
    · exact revenue52_lt_corner hP h1 hs h
  · exact (revenue52_le_corner h0' h).2 hne

theorem poly52_strictAnti : StrictAntiOn poly52 (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h : poly52 x - poly52 y =
      (y - x) * (3 + 9 * (x + y) - 11 * (x ^ 2 + x * y + y ^ 2)) := by
    rw [poly52, poly52]; ring
  have h2 : 0 < 3 + 9 * (x + y) - 11 * (x ^ 2 + x * y + y ^ 2) := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.2 hx.2), mul_nonneg hy.1 (sub_nonneg.2 hy.2),
      mul_nonneg hx.1 (sub_nonneg.2 hy.2), mul_nonneg hy.1 (sub_nonneg.2 hx.2), hx.1, hy.1]
  have := mul_pos (sub_pos.2 hxy) h2
  linarith

/-- **Problem 5.2.a** (Krishna, p. 81). There is a number `k*` between `0.41` and `0.42`, the only
root of `11k³ - 9k² - 3k + 2` in `[0, 1/2]`, such that among all reserve prices `r ≥ 0`

* for `k < k*` the reserve price `1/2` is the only optimal one, and the expected revenue is
  `[(1 - k)(1 + 2k)/3 + 1/(12(1 - k))]/(1 + k)`;
* for `k > k*` the reserve price `(1 + k)/2` is the only optimal one, and the expected revenue is
  `(1 + k)/4`; buyer 2 then never wins if `k > 1/3`;
* for `k = k*` both are optimal. -/
theorem problem_5_2_a : ∃ k₀ ∈ Set.Ioo (0.41 : ℝ) 0.42, poly52 k₀ = 0 ∧
    (∀ k, 0 ≤ k → k < k₀ → UniqueOptimal52 k (1 / 2) (value52 k)) ∧
    (∀ k, k₀ < k → k < 1 → UniqueOptimal52 k ((1 + k) / 2) ((1 + k) / 4)) ∧
    revenue52 k₀ (1 / 2) = (1 + k₀) / 4 ∧ revenue52 k₀ ((1 + k₀) / 2) = (1 + k₀) / 4 ∧
    ∀ s, 0 ≤ s → revenue52 k₀ s ≤ (1 + k₀) / 4 := by
  have hcont : Continuous poly52 := by unfold poly52; fun_prop
  have hlo : 0 < poly52 0.41 := by norm_num [poly52]
  have hhi : poly52 0.42 < 0 := by norm_num [poly52]
  obtain ⟨k₀, hk₀, hz⟩ := intermediate_value_Icc' (by norm_num : (0.41 : ℝ) ≤ 0.42)
    hcont.continuousOn (Set.mem_Icc.2 ⟨hhi.le, hlo.le⟩)
  have h1 : (0.41 : ℝ) < k₀ := lt_of_le_of_ne hk₀.1 fun h => by rw [← h] at hz; exact hlo.ne' hz
  have h2 : k₀ < 0.42 := lt_of_le_of_ne hk₀.2 fun h => by rw [h] at hz; exact hhi.ne hz
  norm_num at h1 h2
  have hk0 : 0 ≤ k₀ := by linarith
  have hk1 : k₀ < 1 := by linarith
  have hv : value52 k₀ = (1 + k₀) / 4 := by
    have h := value52_sub hk0 hk1
    rw [hz, zero_div] at h
    linarith
  have hmem : k₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hk0, by linarith⟩
  refine ⟨k₀, ⟨by norm_num; exact h1, by norm_num; exact h2⟩, hz, fun k h0 hlt => ?_,
    fun k hlt h => ?_, ?_, revenue52_corner (by linarith), fun s hs => ?_⟩
  · refine optimal52_half h0 (by linarith) ?_
    rw [← hz]
    exact poly52_strictAnti ⟨h0, by linarith⟩ hmem hlt
  · refine optimal52_corner (by linarith) h ?_
    rcases le_or_gt (1 / 2) k with h3 | h3
    · exact Or.inr h3
    · left
      rw [← hz]
      exact poly52_strictAnti hmem ⟨by linarith, h3.le⟩ hlt
  · have h := value52_sub_revenue hk0 hk1 (r := 1 / 2) (by linarith)
    norm_num at h
    norm_num
    linarith
  · rcases le_or_gt s (1 - k₀) with h | h
    · exact hv ▸ (revenue52_le_value hk0 hk1 hs h).1
    · exact (revenue52_le_corner hk0 h).1

/-! ### Part b: the optimal auction -/

/-- **Problem 5.2.b** (Krishna, p. 81): the optimal auction. Buyer 1 (index `0`) gets the object if
`x₁ ≥ (1 + k)/2` and `x₁ - x₂ ≥ k`, and pays `max {(1 + k)/2, x₂ + k}`. Buyer 2 (index `1`) gets it
if `x₂ ≥ (1 - k)/2` and `x₁ - x₂ < k`, and pays `max {(1 - k)/2, x₁ - k}`. Otherwise the seller
keeps it. -/
noncomputable def optimalAuction52 (k : ℝ) : DirectMechanism (Fin 2) where
  Q x := ![if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then 1 else 0,
    if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then 1 else 0]
  M x := ![if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then max ((1 + k) / 2) (x 1 + k) else 0,
    if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then max ((1 - k) / 2) (x 0 - k) else 0]

theorem optimalAuction52_isMyerson (h0 : 0 ≤ k) (h1 : k < 1) :
    IsMyerson (dist52 h0 h1) (optimalAuction52 k) := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  have hm0 : ∀ t, t ∈ posSupport (dist52 h0 h1 0).ω ↔ t ∈ Set.Ioc 0 (1 + k) := fun t =>
    uniformDist_mem_posSupport ha
  have hm1 : ∀ t, t ∈ posSupport (dist52 h0 h1 1).ω ↔ t ∈ Set.Ioc 0 (1 - k) := fun t =>
    uniformDist_mem_posSupport hb
  have hv0 : ∀ t ∈ Set.Ioc 0 (1 + k), virtualValue (dist52 h0 h1 0) t = 2 * t - (1 + k) :=
    fun t ht => uniformDist_virtualValue ha ht
  have hv1 : ∀ t ∈ Set.Ioc 0 (1 - k), virtualValue (dist52 h0 h1 1) t = 2 * t - (1 - k) :=
    fun t ht => uniformDist_virtualValue hb ht
  have hQ0 : ∀ x, (optimalAuction52 k).Q x 0 =
      if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then 1 else 0 := fun _ => rfl
  have hQ1 : ∀ x, (optimalAuction52 k).Q x 1 =
      if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then 1 else 0 := fun _ => rfl
  have hM0 : ∀ x, (optimalAuction52 k).M x 0 =
      if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then max ((1 + k) / 2) (x 1 + k) else 0 := fun _ => rfl
  have hM1 : ∀ x, (optimalAuction52 k).M x 1 =
      if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then max ((1 - k) / 2) (x 0 - k) else 0 := fun _ => rfl
  have m0 : Measurable fun x : Fin 2 → ℝ => x 0 := measurable_pi_apply 0
  have m1 : Measurable fun x : Fin 2 → ℝ => x 1 := measurable_pi_apply 1
  refine ⟨⟨fun i => ?_, fun x _ => ?_, fun x hx i h => ?_, fun x hx h => ?_, fun x hx i h => ?_⟩,
    fun x hx i => ?_, fun x hx i h => ?_⟩
  · fin_cases i
    · exact Measurable.ite ((measurableSet_le measurable_const m0).inter
        (measurableSet_le (m1.add_const k) m0)) measurable_const measurable_const
    · exact Measurable.ite ((measurableSet_le measurable_const m1).inter
        (measurableSet_lt m0 (m1.add_const k))) measurable_const measurable_const
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ (optimalAuction52 k).Q x 0
        rw [hQ0]; split_ifs <;> norm_num
      · change 0 ≤ (optimalAuction52 k).Q x 1
        rw [hQ1]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_two, hQ0, hQ1]
      split_ifs with h2 h3
      · exact absurd h2.2 (not_le.2 h3.2)
      · norm_num
      · norm_num
      · norm_num
  · have p0 := (hm0 _).1 (hx 0)
    have p1 := (hm1 _).1 (hx 1)
    have v0 := hv0 _ p0
    have v1 := hv1 _ p1
    fin_cases i
    · change 0 < (optimalAuction52 k).Q x 0 at h
      rw [hQ0] at h
      split_ifs at h with h2
      · refine ⟨v0.symm ▸ by linarith [h2.1], Fin.forall_fin_two.2 ⟨le_rfl, ?_⟩⟩
        exact v1.trans_le (v0.symm ▸ by linarith [h2.2])
      · exact absurd h (lt_irrefl _)
    · change 0 < (optimalAuction52 k).Q x 1 at h
      rw [hQ1] at h
      split_ifs at h with h2
      · refine ⟨v1.symm ▸ by linarith [h2.1], Fin.forall_fin_two.2 ⟨?_, le_rfl⟩⟩
        exact v0.trans_le (v1.symm ▸ by linarith [h2.2])
      · exact absurd h (lt_irrefl _)
  · have v0 := hv0 _ ((hm0 _).1 (hx 0))
    have v1 := hv1 _ ((hm1 _).1 (hx 1))
    rw [Fin.exists_fin_two, v0, v1] at h
    rw [Fin.sum_univ_two, hQ0, hQ1]
    by_cases h2 : x 1 + k ≤ x 0
    · have h3 : (1 + k) / 2 ≤ x 0 := by rcases h with h | h <;> linarith
      simp only [h2, h3, not_lt.2 h2, and_true, and_false, ↓reduceIte, add_zero]
    · have h2' := not_le.1 h2
      have h3 : (1 - k) / 2 ≤ x 1 := by rcases h with h | h <;> linarith
      simp only [h2, h3, h2', and_true, and_false, ↓reduceIte, zero_add]
  · fin_cases i
    · change x 0 = 0 at h
      change (optimalAuction52 k).Q x 0 = 0
      rw [hQ0, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))
    · change x 1 = 0 at h
      change (optimalAuction52 k).Q x 1 = 0
      rw [hQ1, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))
  · have p0 := (hm0 _).1 (hx 0)
    have p1 := (hm1 _).1 (hx 1)
    have v0 := hv0 _ p0
    have v1 := hv1 _ p1
    fin_cases i
    · change (optimalAuction52 k).M x 0 = (optimalAuction52 k).Q x 0 * threshold _ x 0
      rw [hM0, hQ0]
      split_ifs with h2
      · have hl : IsLeast (winSet (dist52 h0 h1) x 0) (max ((1 + k) / 2) (x 1 + k)) := by
          have hmem : max ((1 + k) / 2) (x 1 + k) ∈ Set.Ioc 0 (1 + k) :=
            ⟨lt_max_of_lt_left (by linarith), (max_le h2.1 h2.2).trans p0.2⟩
          refine ⟨⟨(hm0 _).2 hmem, ?_, fun j hj => ?_⟩, fun z hz => ?_⟩
          · rw [hv0 _ hmem]; linarith [le_max_left ((1 + k) / 2) (x 1 + k)]
          · obtain rfl : j = 1 := by omega
            rw [hv0 _ hmem, v1]; linarith [le_max_right ((1 + k) / 2) (x 1 + k)]
          · have hz1 := hz.2.1
            have hz2 := hz.2.2 1 (by decide)
            rw [hv0 z ((hm0 z).1 hz.1)] at hz1 hz2
            rw [v1] at hz2
            exact max_le (by linarith) (by linarith)
        rw [one_mul]
        exact hl.csInf_eq.symm
      · rw [zero_mul]
    · change (optimalAuction52 k).M x 1 = (optimalAuction52 k).Q x 1 * threshold _ x 1
      rw [hM1, hQ1]
      split_ifs with h2
      · have hl : IsLeast (winSet (dist52 h0 h1) x 1) (max ((1 - k) / 2) (x 0 - k)) := by
          have hmem : max ((1 - k) / 2) (x 0 - k) ∈ Set.Ioc 0 (1 - k) :=
            ⟨lt_max_of_lt_left (by linarith),
              (max_le h2.1 (by linarith [h2.2])).trans p1.2⟩
          refine ⟨⟨(hm1 _).2 hmem, ?_, fun j hj => ?_⟩, fun z hz => ?_⟩
          · rw [hv1 _ hmem]; linarith [le_max_left ((1 - k) / 2) (x 0 - k)]
          · obtain rfl : j = 0 := by omega
            rw [hv1 _ hmem, v0]; linarith [le_max_right ((1 - k) / 2) (x 0 - k)]
          · have hz1 := hz.2.1
            have hz2 := hz.2.2 0 (by decide)
            rw [hv1 z ((hm1 z).1 hz.1)] at hz1 hz2
            rw [v0] at hz2
            exact max_le (by linarith) (by linarith)
        rw [one_mul]
        exact hl.csInf_eq.symm
      · rw [zero_mul]
  · fin_cases i
    · change x 0 = 0 at h
      change (optimalAuction52 k).M x 0 = 0
      rw [hM0, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))
    · change x 1 = 0 at h
      change (optimalAuction52 k).M x 1 = 0
      rw [hM1, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))

/-- **Problem 5.2.b** (Krishna, p. 81): `optimalAuction52 k` is an optimal mechanism. For `k > 0` it
favours the disadvantaged buyer 2, who wins against higher values of buyer 1: if
`x₂ ≥ (1 - k)/2` and `x₂ < x₁ < x₂ + k`, buyer 2 gets the object. -/
theorem problem_5_2_b (h0 : 0 ≤ k) (h1 : k < 1) :
    IsOptimal (dist52 h0 h1) (optimalAuction52 k) ∧
      ∀ x : Fin 2 → ℝ, (1 - k) / 2 ≤ x 1 → x 1 < x 0 → x 0 < x 1 + k →
        (optimalAuction52 k).Q x 1 = 1 := by
  refine ⟨(proposition_5_3 (dist52_integrable h0 h1) (dist52_regular h0 h1)
    (optimalAuction52_isMyerson h0 h1)).1, fun x h2 _ h4 => ?_⟩
  change (if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then (1 : ℝ) else 0) = 1
  simp only [h2, h4, and_self, ↓reduceIte]

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 5.5: a nonstandard selling method

Krishna, *Auction Theory*, Problem 5.5 (p. 82). The seller approaches one of two buyers, chosen at
random, with a take-it-or-leave-it offer at the price `p₁`; if it is declined, she offers the object
to the other buyer at the price `p₂`.

* `sequentialOffers p₁ p₂`: the mechanism. A message says whether the buyer accepts if he is
  approached first and if he is approached second.
* `sequentialOffers_dominant`: it is a dominant strategy to accept iff the value is at least the
  price offered.
* `problem_5_5_revenue`: the expected revenue `p₁ (1 - F(p₁)) + F(p₁) p₂ (1 - F(p₂))`.
* `problem_5_5_ab`: for uniform values the optimal prices are `p₁ = 5/8` and `p₂ = 1/2`, and the
  expected revenue is `25/64`.
* `problem_5_5_c`: this is more than in a standard auction without a reserve price, `1/3`, and less
  than in one with the optimal reserve price, `5/12`. The revenue equivalence principle does not
  apply, because the allocation rule differs from that of every second-price auction.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **Problem 5.5** (Krishna, p. 82): the selling method as a mechanism. Buyer `i`'s message is a
pair: whether he accepts `p₁` when he is approached first, and whether he accepts `p₂` when he is
approached second. Each buyer is approached first with probability `1/2`. -/
noncomputable def sequentialOffers (p₁ p₂ : ℝ) : Mechanism fun _ : Fin 2 => Bool × Bool where
  alloc b i := 1 / 2 * (if (b i).1 then 1 else 0) +
    1 / 2 * (if (b i.rev).1 then 0 else if (b i).2 then 1 else 0)
  pay b i := 1 / 2 * (if (b i).1 then p₁ else 0) +
    1 / 2 * (if (b i.rev).1 then 0 else if (b i).2 then p₂ else 0)

/-- Accept every price that does not exceed the value. -/
noncomputable def acceptBoth (p₁ p₂ : ℝ) : Fin 2 → ℝ → Bool × Bool := fun _ x =>
  (decide (p₁ ≤ x), decide (p₂ ≤ x))

variable {p₁ p₂ : ℝ}

/-- The two buyers never get more than one object. -/
theorem sequentialOffers_feasible (p₁ p₂ : ℝ) (b : Fin 2 → Bool × Bool) :
    (sequentialOffers p₁ p₂).alloc b ∈ saleAlloc (Fin 2) := by
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  refine ⟨fun i => ?_, ?_⟩
  · simp only [sequentialOffers]
    split_ifs <;> norm_num
  · simp only [Fin.sum_univ_two, sequentialOffers, h0, h1]
    split_ifs <;> norm_num

theorem sequentialOffers_payoff (b : Fin 2 → Bool × Bool) (i : Fin 2) (x : ℝ) :
    (sequentialOffers p₁ p₂).alloc b i * x - (sequentialOffers p₁ p₂).pay b i =
      1 / 2 * (if (b i).1 then x - p₁ else 0) +
        1 / 2 * (if (b i.rev).1 then 0 else if (b i).2 then x - p₂ else 0) := by
  simp only [sequentialOffers]
  split_ifs <;> ring

theorem fin_two_rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

/-- Accepting a price iff it does not exceed the value is optimal whatever the other buyer does. -/
theorem sequentialOffers_dominant (b : Fin 2 → Bool × Bool) (i : Fin 2) (x : ℝ) :
    (sequentialOffers p₁ p₂).alloc b i * x - (sequentialOffers p₁ p₂).pay b i ≤
      (sequentialOffers p₁ p₂).alloc (Function.update b i (acceptBoth p₁ p₂ i x)) i * x -
        (sequentialOffers p₁ p₂).pay (Function.update b i (acceptBoth p₁ p₂ i x)) i := by
  rw [sequentialOffers_payoff, sequentialOffers_payoff, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  have h1 : ∀ (c : Bool) (p : ℝ), (if c then x - p else 0) ≤
      if decide (p ≤ x) then x - p else 0 := fun c p => by
    by_cases h : p ≤ x
    · cases c <;> simp [h]
    · cases c
      · simp [h]
      · simp [h, (not_le.1 h).le]
  refine add_le_add (mul_le_mul_of_nonneg_left (h1 _ _) (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  by_cases h : (b i.rev).1 = true
  · simp only [h, ↓reduceIte, le_refl]
  · simp only [h]
    exact h1 _ _

/-- A buyer's expected quantity and payment in terms of what he accepts. -/
theorem integral_sequential (D : ValueDist) (i : Fin 2) (a c p : ℝ) :
    Integrable (fun y : Fin 2 → ℝ => a + c * (if p ≤ y i then 0 else 1))
        (Env.ofDists fun _ => D).prior ∧
      ∫ y, (a + c * (if p ≤ y i then 0 else 1)) ∂(Env.ofDists fun _ : Fin 2 => D).prior =
        a + c * D.F p := by
  have := (Env.ofDists fun _ : Fin 2 => D).prob
  have := (Env.ofDists fun _ : Fin 2 => D).isProbabilityMeasure_prior
  have := D.isProbabilityMeasure_law
  have hm : Measurable fun t : ℝ => if p ≤ t then (0 : ℝ) else 1 :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have h1 : Integrable (fun y : Fin 2 → ℝ => if p ≤ y i then (0 : ℝ) else 1)
      (Env.ofDists fun _ => D).prior :=
    Integrable.of_bound (C := 1) (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by split_ifs <;> simp)
  refine ⟨(integrable_const a).add (h1.const_mul c), ?_⟩
  rw [integral_add (integrable_const a) (h1.const_mul c), integral_const_mul]
  have h2 : ∫ y : Fin 2 → ℝ, (if p ≤ y i then (0 : ℝ) else 1) ∂(Env.ofDists fun _ => D).prior =
      ∫ t, (if p ≤ t then (0 : ℝ) else 1) ∂D.law :=
    integral_comp_eval (μ := (Env.ofDists fun _ : Fin 2 => D).μ) (i := i)
      hm.aestronglyMeasurable
  have h3 : (fun t : ℝ => if p ≤ t then (0 : ℝ) else 1) = (Set.Iio p).indicator fun _ => 1 := by
    funext t
    by_cases h : p ≤ t
    · simp [h]
    · simp [h, not_le.1 h]
  rw [h2, h3, integral_indicator_const _ measurableSet_Iio, D.law_real_Iio]
  simp

/-- Accepting a price iff it does not exceed the value is an equilibrium. -/
theorem sequentialOffers_isEquilibrium (D : ValueDist) (p₁ p₂ : ℝ) :
    (sequentialOffers p₁ p₂).IsEquilibrium (Env.ofDists fun _ => D) (acceptBoth p₁ p₂) := by
  have hint : ∀ i x b, Integrable (fun y : Fin 2 → ℝ => (sequentialOffers p₁ p₂).alloc
      (Function.update (fun j => acceptBoth p₁ p₂ j (y j)) i b) i * x - (sequentialOffers p₁ p₂).pay
      (Function.update (fun j => acceptBoth p₁ p₂ j (y j)) i b) i)
        (Env.ofDists fun _ => D).prior := fun i x b => by
    refine (integral_sequential D i.rev (1 / 2 * (if b.1 then x - p₁ else 0))
      (1 / 2 * (if b.2 then x - p₂ else 0)) p₁).1.congr
        (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [sequentialOffers_payoff, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
    by_cases h : p₁ ≤ y i.rev <;> simp [acceptBoth, h]
  intro i x _ b
  refine integral_mono (hint i x b) (hint i x _) fun y => ?_
  have h := sequentialOffers_dominant (p₁ := p₁) (p₂ := p₂)
    (Function.update (fun j => acceptBoth p₁ p₂ j (y j)) i b) i x
  rwa [Function.update_idem] at h

/-- The probability of getting the object and the expected payment, as functions of the value. -/
theorem sequentialOffers_interim (D : ValueDist) (p₁ p₂ : ℝ) (i : Fin 2) (z : ℝ) :
    ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).q (Env.ofDists fun _ => D) i z =
        1 / 2 * (if p₁ ≤ z then 1 else 0) + 1 / 2 * (if p₂ ≤ z then 1 else 0) * D.F p₁ ∧
      ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).m (Env.ofDists fun _ => D) i z =
        1 / 2 * (if p₁ ≤ z then p₁ else 0) + 1 / 2 * (if p₂ ≤ z then p₂ else 0) * D.F p₁ := by
  constructor
  · rw [← (integral_sequential D i.rev _ _ p₁).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Mechanism.direct, sequentialOffers, acceptBoth, Function.update_self,
      Function.update_of_ne (fin_two_rev_ne i), decide_eq_true_eq]
    split_ifs <;> ring
  · rw [← (integral_sequential D i.rev _ _ p₁).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Mechanism.direct, sequentialOffers, acceptBoth, Function.update_self,
      Function.update_of_ne (fin_two_rev_ne i), decide_eq_true_eq]
    split_ifs <;> ring

/-- **Problem 5.5** (Krishna, p. 82): the expected revenue from the prices `p₁` and `p₂` is
`p₁ (1 - F(p₁)) + F(p₁) p₂ (1 - F(p₂))`, for any distribution of the values. -/
theorem problem_5_5_revenue (D : ValueDist) (p₁ p₂ : ℝ) :
    ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).revenue (Env.ofDists fun _ => D) =
      p₁ * (1 - D.F p₁) + D.F p₁ * (p₂ * (1 - D.F p₂)) := by
  have := D.isProbabilityMeasure_law
  have hp : ∀ p : ℝ, Integrable (fun z => if p ≤ z then p else 0) D.law ∧
      ∫ z, (if p ≤ z then p else 0) ∂D.law = p * (1 - D.F p) := fun p => by
    have h : (fun z : ℝ => if p ≤ z then p else 0) = (Set.Ici p).indicator fun _ => p := by
      funext z; by_cases hz : p ≤ z <;> simp [hz]
    rw [h]
    refine ⟨(integrable_const p).indicator measurableSet_Ici, ?_⟩
    rw [integral_indicator_const _ measurableSet_Ici, D.law_real_Ici, smul_eq_mul, mul_comm]
  have h : ∀ i : Fin 2, ∫ z, ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).m
      (Env.ofDists fun _ => D) i z ∂D.law =
        1 / 2 * (p₁ * (1 - D.F p₁)) + 1 / 2 * (p₂ * (1 - D.F p₂)) * D.F p₁ := fun i => by
    simp only [sequentialOffers_interim]
    rw [integral_add ((hp p₁).1.const_mul _) (((hp p₂).1.const_mul _).mul_const _),
      integral_const_mul, integral_mul_const, integral_const_mul, (hp p₁).2, (hp p₂).2]
  rw [DirectMechanism.revenue, Fin.sum_univ_two]
  refine (congrArg₂ (· + ·) (h 0) (h 1)).trans ?_
  ring

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev unif : ValueDist := ValueDist.uniformDist 1 one_pos

theorem unif_F {p : ℝ} : (p ≤ 0 → unif.F p = 0) ∧ (p ∈ Set.Icc 0 1 → unif.F p = p) ∧
    (1 ≤ p → unif.F p = 1) := by
  refine ⟨fun h => unif.F_eq_zero h, fun h => ?_, fun h => unif.F_eq_one ?_⟩
  · rw [ValueDist.uniformDist_F one_pos h, div_one]
  · exact EReal.coe_le_coe_iff.2 h

/-- One offer to a buyer with a uniform value yields at most `1/4`, and only `p = 1/2` yields it. -/
theorem unif_offer (p : ℝ) :
    p * (1 - unif.F p) ≤ 1 / 4 ∧ (p * (1 - unif.F p) = 1 / 4 → p = 1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := unif_F (p := p)
  rcases le_total p 0 with h | h
  · rw [h0 h]
    exact ⟨by linarith, fun h' => by linarith⟩
  · rcases le_total p 1 with h' | h'
    · rw [h1 ⟨h, h'⟩]
      refine ⟨by nlinarith [sq_nonneg (p - 1 / 2)], fun h3 => ?_⟩
      have : (p - 1 / 2) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    · rw [h2 h']
      norm_num

/-- **Problem 5.5.a, b** (Krishna, p. 82): for values uniform on `[0, 1]` the only optimal prices
are `p₁ = 5/8` and `p₂ = 1/2`, among all real numbers, and the expected revenue is then `25/64`. -/
theorem problem_5_5_ab :
    ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).revenue
        (Env.ofDists fun _ => unif) = 25 / 64 ∧
      ∀ p₁ p₂ : ℝ, (p₁, p₂) ≠ (5 / 8, 1 / 2) →
        ((sequentialOffers p₁ p₂).direct (acceptBoth p₁ p₂)).revenue
          (Env.ofDists fun _ => unif) < 25 / 64 := by
  constructor
  · rw [problem_5_5_revenue, unif_F.2.1 (by constructor <;> norm_num),
      unif_F.2.1 (by constructor <;> norm_num)]
    norm_num
  · intro p₁ p₂ hne
    rw [problem_5_5_revenue]
    obtain ⟨h0, h1, h2⟩ := unif_F (p := p₁)
    obtain ⟨g1, g2⟩ := unif_offer p₂
    rcases le_or_gt p₁ 0 with h | h
    · rw [h0 h]; linarith
    · rcases le_total p₁ 1 with h' | h'
      · rw [h1 ⟨h.le, h'⟩]
        have h3 := mul_le_mul_of_nonneg_left g1 h.le
        have h4 := sq_nonneg (p₁ - 5 / 8)
        refine lt_of_le_of_ne (by nlinarith) fun heq => hne ?_
        have h5 : (p₁ - 5 / 8) ^ 2 = 0 := by nlinarith
        have h6 : p₁ = 5 / 8 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]
        have h7 : p₂ * (1 - unif.F p₂) = 1 / 4 := by
          rw [h6] at heq
          linarith
        rw [h6, g2 h7]
      · rw [h2 h']; linarith

theorem dist52_zero : dist52 le_rfl zero_lt_one = fun _ => unif := by
  funext i
  fin_cases i <;> simp [dist52, unif]

/-- For two buyers with values uniform on `[0, 1]`, the expected revenue of a standard auction is
`1/3` without a reserve price and `5/12` with the optimal reserve price `1/2`. -/
theorem standard_auction_uniform :
    (secondPrice (Fin 2) 0).expRevenue (fun _ => unif.law) (fun _ x => x) = 1 / 3 ∧
      (secondPrice (Fin 2) (1 / 2)).expRevenue (fun _ => unif.law) (fun _ x => x) = 5 / 12 ∧
      ∀ r : ℝ, 0 ≤ r →
        (secondPrice (Fin 2) r).expRevenue (fun _ => unif.law) (fun _ x => x) ≤ 5 / 12 := by
  have h : ∀ r : ℝ, 0 ≤ r → (secondPrice (Fin 2) r).expRevenue (fun _ => unif.law)
      (fun _ x => x) = revenue52 0 r := fun r hr => by
    have h1 := problem_5_2_revenue le_rfl zero_lt_one hr
    rwa [dist52_zero] at h1
  have hopt := optimal52_half le_rfl (by norm_num) (by norm_num [poly52])
  have hv : value52 0 = 5 / 12 := by norm_num [value52]
  rw [hv] at hopt
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [h 0 le_rfl]; norm_num [revenue52]
  · rw [h _ (by norm_num)]; exact hopt.2.1
  · rw [h r hr]
    by_cases hr2 : r = 1 / 2
    · rw [hr2, hopt.2.1]
    · exact (hopt.2.2 r hr hr2).le

/-- **Problem 5.5.c** (Krishna, p. 82): with the optimal prices the expected revenue `25/64` is
higher than in a standard auction without a reserve price (`1/3`) and lower than in a standard
auction with the optimal reserve price (`5/12`). The revenue equivalence principle does not apply,
because the allocation rule is different: a buyer with a value `z ≥ 5/8` gets the object with the
probability `13/16`, whatever `z` is, while in a second-price auction with a reserve price `r ≤ z`
he gets it with probability `z`. The object can go to the buyer with the lower value. -/
theorem problem_5_5_c :
    (secondPrice (Fin 2) 0).expRevenue (fun _ => unif.law) (fun _ x => x) <
        ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).revenue
          (Env.ofDists fun _ => unif) ∧
      ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).revenue
          (Env.ofDists fun _ => unif) <
        (secondPrice (Fin 2) (1 / 2)).expRevenue (fun _ => unif.law) (fun _ x => x) ∧
      (∀ i, ∀ z ∈ Set.Icc (5 / 8 : ℝ) 1,
        ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).q
          (Env.ofDists fun _ => unif) i z = 13 / 16 ∧
        ∀ r, (secondPriceDirect (Fin 2) r).q (Env.ofDists fun _ => unif) i z =
          if r ≤ z then z else 0) ∧
      ((sequentialOffers (5 / 8) (1 / 2)).direct (acceptBoth (5 / 8) (1 / 2))).Q ![3 / 4, 1] 0 =
        1 / 2 := by
  rw [problem_5_5_ab.1, standard_auction_uniform.1, standard_auction_uniform.2.1]
  refine ⟨by norm_num, by norm_num, fun i z hz => ⟨?_, fun r => ?_⟩, ?_⟩
  · have h1 : (1 / 2 : ℝ) ≤ z := by linarith [hz.1]
    rw [(sequentialOffers_interim unif _ _ i z).1, unif_F.2.1 (by constructor <;> norm_num)]
    simp only [hz.1, h1, ↓reduceIte]
    norm_num
  · rw [secondPriceDirect_q, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      unif_F.2.1 ⟨by linarith [hz.1], hz.2⟩]
    simp
  · norm_num [Mechanism.direct, sequentialOffers, acceptBoth, Fin.rev]

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two agents with values uniform on the unit interval

Tools for the Problems 5.3 and 5.4 of Krishna, *Auction Theory* (p. 81).

* `pick b i`: the probability that agent `i` is chosen if the higher of two numbers is chosen and a
  tie is broken with equal chances. In contrast to `winProb` somebody is chosen at all real bids.
* `uniformPair`: the environment. `integral_pick`: expected payoffs as functions of the report, for
  payoffs that are linear in the other agent's value.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The higher of two bids is chosen; a tie is broken with equal chances. -/
noncomputable def pick (b : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if b i.rev < b i then 1 else if b i < b i.rev then 0 else 1 / 2

theorem pick_mem (b : Fin 2 → ℝ) (i : Fin 2) : pick b i ∈ Set.Icc 0 1 := by
  unfold pick
  split_ifs <;> constructor <;> norm_num

theorem pick_rev (b : Fin 2 → ℝ) (i : Fin 2) : pick b i.rev = 1 - pick b i := by
  unfold pick
  rw [Fin.rev_rev]
  split_ifs with h1 h2 h2 <;> first | exact absurd h1 (not_lt.2 h2.le) | norm_num

/-- Choosing the higher number maximises the sum. -/
theorem pick_mul_sub (b : Fin 2 → ℝ) (i : Fin 2) :
    pick b i * (b i - b i.rev) = max (b i - b i.rev) 0 := by
  unfold pick
  split_ifs with h1 h2
  · rw [one_mul, max_eq_left (by linarith)]
  · rw [zero_mul, max_eq_right (by linarith)]
  · rw [le_antisymm (not_lt.1 h1) (not_lt.1 h2)]; simp

theorem pick_mul_max (b : Fin 2 → ℝ) (i : Fin 2) :
    pick b i * b i + (1 - pick b i) * b i.rev = max (b i) (b i.rev) := by
  have h := pick_mul_sub b i
  rcases max_cases (b i) (b i.rev) with h1 | h1 <;>
    rcases max_cases (b i - b i.rev) 0 with h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Strategies that are a positive multiple of the value do not change who is chosen. -/
theorem pick_scale {κ : ℝ} (hκ : 0 < κ) (b : Fin 2 → ℝ) (i : Fin 2) :
    pick (fun j => κ * b j) i = pick b i := by
  simp only [pick, mul_lt_mul_iff_right₀ hκ]

theorem measurable_pick (i : Fin 2) : Measurable fun b : Fin 2 → ℝ => pick b i :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
    measurable_const (Measurable.ite
      (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
      measurable_const measurable_const)

theorem sum_two (i : Fin 2) (g : Fin 2 → ℝ) : ∑ j, g j = g i + g i.rev := by
  fin_cases i
  · exact Fin.sum_univ_two g
  · exact (Fin.sum_univ_two g).trans (add_comm _ _)

theorem erase_two (i : Fin 2) : (Finset.univ.erase i : Finset (Fin 2)) = {i.rev} := by
  revert i; decide

/-- Two agents whose values are independent and uniform on `[0, 1]`. -/
noncomputable def uniformPair : Env (Fin 2) := Env.ofDists fun _ => unif

theorem uniformPair_mem {i : Fin 2} {x : ℝ} : x ∈ uniformPair.X i ↔ x ∈ Set.Icc 0 1 :=
  uniformDist_mem_closedSupport one_pos

theorem uniformPair_lo (i : Fin 2) : uniformPair.lo i = 0 := rfl

theorem uniformPair_finiteMeans : uniformPair.FiniteMeans := fun _ => uniformDist_integrable one_pos

/-- An expectation of a function of one agent's value. -/
theorem integral_uniformPair (i : Fin 2) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g unif.law) :
    ∫ y : Fin 2 → ℝ, g (y i) ∂uniformPair.prior = ∫ t in (0 : ℝ)..1, g t := by
  have := uniformPair.prob
  have h : ∫ y : Fin 2 → ℝ, g (y i) ∂uniformPair.prior = ∫ t, g t ∂unif.law :=
    integral_comp_eval (μ := uniformPair.μ) (i := i) hg
  rw [h, integral_uniform, div_one]

/-- The integral of a function that is linear on both sides of `w`. -/
theorem integral_two_pieces {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (a b c d : ℝ) :
    ∫ t in (0 : ℝ)..1, (if t < w then a + b * t else c + d * t) =
      a * w + b * w ^ 2 / 2 + c * (1 - w) + d * (1 - w ^ 2) / 2 := by
  have hlin : ∀ s t a b : ℝ, ∫ z in s..t, (a + b * z) = a * (t - s) + b * (t ^ 2 - s ^ 2) / 2 :=
    fun s t a b => by
      have h := integral_quadratic 0 b a s t
      have h2 : (fun z : ℝ => 0 * z ^ 2 + b * z + a) = fun z => a + b * z := by funext z; ring
      rw [h2] at h
      rw [h]; ring
  have h1 : ∫ t in (0 : ℝ)..w, (if t < w then a + b * t else c + d * t) =
      ∫ t in (0 : ℝ)..w, (a + b * t) := by
    rw [intervalIntegral.integral_of_le hw.1, intervalIntegral.integral_of_le hw.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      simp only [ht.2, ↓reduceIte]
  have h2 : ∫ t in w..1, (if t < w then a + b * t else c + d * t) = ∫ t in w..1, (c + d * t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hw.2] at ht
      simp only [not_lt.2 ht.1, ↓reduceIte]
  have hi : ∀ s t : ℝ, IntervalIntegrable (fun t => if t < w then a + b * t else c + d * t)
      volume s t := fun s t => by
    have h3 : (fun t => if t < w then a + b * t else c + d * t) =
        fun t => (Set.Iio w).indicator (fun t => (a + b * t) - (c + d * t)) t + (c + d * t) := by
      funext t; by_cases ht : t < w <;> simp [ht]
    have hc1 : Continuous fun t : ℝ => (a + b * t) - (c + d * t) := by fun_prop
    have hc2 : Continuous fun t : ℝ => c + d * t := by fun_prop
    rw [h3]
    refine IntervalIntegrable.add ?_ (hc2.intervalIntegrable s t)
    rw [intervalIntegrable_iff]
    exact ((hc1.intervalIntegrable s t).def').indicator measurableSet_Iio
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 w) (hi w 1), h1, h2, hlin, hlin]
  ring

/-- The expected payoff from the report `z`, if it is `a + b X_j` when agent `i` is chosen and
`c + d X_j` when he is not. The number `w` is `z` moved to the interval `[0, 1]`; a report outside
the interval has the same chances as an end point. -/
theorem integral_pick (i : Fin 2) {z w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < z ↔ t < w) (a b c d : ℝ) :
    Integrable (fun y : Fin 2 → ℝ => pick (Function.update y i z) i * (a + b * y i.rev) +
        (1 - pick (Function.update y i z) i) * (c + d * y i.rev)) uniformPair.prior ∧
      ∫ y, (pick (Function.update y i z) i * (a + b * y i.rev) +
          (1 - pick (Function.update y i z) i) * (c + d * y i.rev)) ∂uniformPair.prior =
        a * w + b * w ^ 2 / 2 + c * (1 - w) + d * (1 - w ^ 2) / 2 := by
  have := uniformPair.prob
  have := uniformPair.isProbabilityMeasure_prior
  have hna := unif.noAtoms_law
  have hae : ∀ᵐ y ∂uniformPair.prior, y i.rev ∈ Set.Ioo (0 : ℝ) 1 ∧ y i.rev ≠ z := by
    refine uniformPair.ae_prior (i := i.rev) (p := fun t => t ∈ Set.Ioo (0 : ℝ) 1 ∧ t ≠ z) ?_
    have h1 : ∀ᵐ t ∂unif.law, t ∈ Set.Ioo (0 : ℝ) 1 := by
      have h := unif.ae_mem_openSupport
      rwa [ValueDist.uniformDist_ω, openSupport_coe] at h
    exact h1.and (measure_eq_zero_iff_ae_notMem.1 (measure_singleton z : unif.law {z} = 0))
  have hpick : ∀ y : Fin 2 → ℝ, pick (Function.update y i z) i =
      if y i.rev < z then 1 else if z < y i.rev then 0 else 1 / 2 := fun y => by
    simp only [pick, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
  have heq : (fun y : Fin 2 → ℝ => pick (Function.update y i z) i * (a + b * y i.rev) +
      (1 - pick (Function.update y i z) i) * (c + d * y i.rev)) =ᵐ[uniformPair.prior]
        fun y => if y i.rev < w then a + b * y i.rev else c + d * y i.rev := by
    filter_upwards [hae] with y hy
    rw [hpick]
    by_cases h : y i.rev < z
    · simp only [h, (hzw _ hy.1).1 h, ↓reduceIte]; ring
    · have h2 : ¬ y i.rev < w := fun h' => h ((hzw _ hy.1).2 h')
      simp only [h, h2, lt_of_le_of_ne (not_lt.1 h) (Ne.symm hy.2), ↓reduceIte]; ring
  have hgm : Measurable fun t : ℝ => if t < w then a + b * t else c + d * t :=
    Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  refine ⟨?_, ?_⟩
  · refine (Integrable.of_bound (C := (|a| + |b|) + (|c| + |d|))
      (hgm.comp (measurable_pi_apply i.rev)).aestronglyMeasurable ?_).congr heq.symm
    filter_upwards [hae] with y hy
    have h1 : |y i.rev| ≤ 1 := abs_le.2 ⟨by linarith [hy.1.1], hy.1.2.le⟩
    have h2 : ∀ p q : ℝ, |p + q * y i.rev| ≤ |p| + |q| := fun p q => by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg q) h1
    change |if y i.rev < w then a + b * y i.rev else c + d * y i.rev| ≤ _
    split_ifs
    · linarith [h2 a b, abs_nonneg c, abs_nonneg d]
    · linarith [h2 c d, abs_nonneg a, abs_nonneg b]
  · rw [integral_congr_ae heq, integral_uniformPair i.rev hgm.aestronglyMeasurable,
      integral_two_pieces hw]

/-- Every report can be moved to the unit interval without changing the chances. -/
theorem exists_clamp (z : ℝ) : ∃ w ∈ Set.Icc (0 : ℝ) 1,
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t < z ↔ t < w) ∧ (0 ≤ z → w ≤ z) ∧ (z < 0 → w = 0) := by
  rcases lt_or_ge z 0 with h | h
  · refine ⟨0, by simp, fun t ht => ⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_, fun _ => rfl⟩
    · linarith [ht.1]
    · linarith [ht.1]
    · linarith
  · rcases le_total z 1 with h' | h'
    · exact ⟨z, ⟨h, h'⟩, fun t _ => Iff.rfl, fun _ => le_rfl, fun h2 => by linarith⟩
    · refine ⟨1, by simp, fun t ht => ⟨fun _ => ht.2, fun _ => ht.2.trans_le h'⟩, fun _ => h',
        fun h2 => by linarith⟩

/-- The version of `integral_pick` in terms of the bids, when the other agent bids `κ X_j`. -/
theorem pick_bid {κ : ℝ} (hκ : 0 < κ) (y : Fin 2 → ℝ) (i : Fin 2) (b : ℝ) :
    pick (Function.update (fun j => κ * y j) i b) i = pick (Function.update y i (b / κ)) i := by
  rw [← pick_scale hκ (Function.update y i (b / κ)) i]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    field_simp
  · simp only [Function.update_of_ne h]

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 5.3: dissolving a partnership

Krishna, *Auction Theory*, Problem 5.3 (p. 81). Two agents own a firm in equal shares. The values of
the whole firm to them are independent and uniform on `[0, 1]`. Both bid; the higher bidder gets the
whole firm and pays his bid to the other.

* `problem_5_3_a`: bidding a third of the value is a symmetric equilibrium.
* `problem_5_3_b_efficient`: the procedure is efficient. `problem_5_3_b_ir`: it is individually
  rational: every type's expected payoff exceeds the value `x/2` of his share.
  `problem_5_3_b_exPost`: after the bids are known an agent can regret having taken part.
* `problem_5_3_c`: in the VCG mechanism (5.22) the agent who gets the firm pays the other's value,
  and the expected payment is `x²/2`. `problem_5_3_c_not_ir`: relative to the shares this mechanism
  is not individually rational. `problem_5_3_c_shares`: the VCG mechanism that takes the initial
  shares into account, with the type `1/2` as the base type.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **Problem 5.3** (Krishna, p. 81): the higher bidder gets the firm and pays his bid to the other
agent. In a tie each agent gets the firm with probability `1/2`. -/
noncomputable def partnershipAuction : Mechanism fun _ : Fin 2 => ℝ where
  alloc b i := pick b i
  pay b i := pick b i * b i - (1 - pick b i) * b i.rev

/-- The budget is balanced: the payments are transfers between the agents. -/
theorem partnershipAuction_balanced (b : Fin 2 → ℝ) : ∑ i, partnershipAuction.pay b i = 0 := by
  rw [sum_two 0]
  simp only [partnershipAuction, pick_rev, Fin.rev_rev]
  ring

/-- The strategy to bid a third of the value. -/
noncomputable def thirdBid : Fin 2 → ℝ → ℝ := fun _ x => 1 / 3 * x

/-- The expected payoff from the bid `b` at the value `x`; `w` is `3 b` moved to `[0, 1]`. -/
theorem partnership_interim (i : Fin 2) (x b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < b / (1 / 3) ↔ t < w) :
    partnershipAuction.interimPayoff uniformPair thirdBid i x b =
      (x - b) * w + (1 - w ^ 2) / 6 := by
  have h := (integral_pick i hw hzw (x - b) 0 0 (1 / 3)).2
  rw [Mechanism.interimPayoff]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  have h2 := pick_bid (by norm_num : (0 : ℝ) < 1 / 3) y i b
  simp only [partnershipAuction, thirdBid, h2, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 5.3.a** (Krishna, p. 81): bidding `β(x) = x/3` is a symmetric equilibrium. The
equilibrium payoff of an agent with the value `x` is `x²/2 + 1/6`. All real bids are allowed. -/
theorem problem_5_3_a : partnershipAuction.IsEquilibrium uniformPair thirdBid ∧
    ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) =
        x ^ 2 / 2 + 1 / 6 := by
  have heq : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) =
        x ^ 2 / 2 + 1 / 6 := fun i x hx => by
    rw [partnership_interim i x _ hx fun t _ => by rw [thirdBid]; field_simp, thirdBid]
    ring
  refine ⟨fun i x hx b => ?_, heq⟩
  have hx := uniformPair_mem.1 hx
  obtain ⟨w, hw, hzw, h1, h2⟩ := exists_clamp (b / (1 / 3))
  rw [heq i x hx, partnership_interim i x b hw hzw]
  have h3 : w / 3 * w ≤ b * w := by
    rcases lt_or_ge (b / (1 / 3)) 0 with h | h
    · rw [h2 h]; simp
    · refine mul_le_mul_of_nonneg_right ?_ hw.1
      have := h1 h
      linarith
  nlinarith [sq_nonneg (x - w)]

theorem pick_eq_winProb {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 2) :
    pick x i = winProb 0 x i := by
  have key : ∀ i : Fin 2, x i.rev < x i → pick x i = winProb 0 x i := fun i h => by
    rw [((winProb_two x i).1 (hx i) h).1]
    simp only [pick, h, ↓reduceIte]
  rcases lt_trichotomy (x i.rev) (x i) with h | h | h
  · exact key i h
  · have hw := sum_winProb (r := 0) (b := x) ⟨i, hx i⟩
    have hs : winProb 0 x i.rev = winProb 0 x i := by
      have h1 : i ∈ winners 0 x := mem_winners.2 ⟨hx i, fun j => by
        by_cases hj : j = i
        · rw [hj]
        · rw [(fin_two_rev i).2 j hj, h]⟩
      have h2 : i.rev ∈ winners 0 x := mem_winners.2 ⟨hx _, fun j => by
        rw [h]; exact (mem_winners.1 h1).2 j⟩
      rw [winProb_of_mem h1, winProb_of_mem h2]
    rw [sum_two i, hs] at hw
    have h3 : pick x i = 1 / 2 := by simp only [pick, h, lt_irrefl, ↓reduceIte]
    rw [h3]; linarith
  · rw [((winProb_two x i).2 (hx _) h).1]
    simp only [pick, h, not_lt.2 h.le, ↓reduceIte]

theorem pick_isEfficientRule :
    IsEfficientRule uniformPair (saleAlloc (Fin 2)) fun x i => pick x i := by
  have h := winProb_isEfficientRule uniformPair
  have hx : ∀ x, uniformPair.IsProfile x → (fun i => pick x i) = fun i => winProb 0 x i :=
    fun x hx => funext fun i => pick_eq_winProb (fun j => (uniformPair_mem.1 (hx j)).1) i
  refine ⟨measurable_pick, fun x hp => ?_, fun x hp a ha => ?_⟩
  · rw [hx x hp]; exact h.mem x hp
  · refine (h.opt x hp a ha).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (· * x i) (congrFun (hx x hp) i).symm

/-- **Problem 5.3.b** (Krishna, p. 81): the procedure is efficient. In the equilibrium the firm goes
to the agent who values it the most. -/
theorem problem_5_3_b_efficient :
    IsEfficientRule uniformPair (saleAlloc (Fin 2)) (partnershipAuction.direct thirdBid).Q ∧
      ∀ x : Fin 2 → ℝ, ∀ i, x i.rev < x i → (partnershipAuction.direct thirdBid).Q x i = 1 := by
  have h : (partnershipAuction.direct thirdBid).Q = fun x i => pick x i := by
    funext x i
    exact pick_scale (by norm_num) x i
  rw [h]
  exact ⟨pick_isEfficientRule, fun x i hx => by simp only [pick, hx, ↓reduceIte]⟩

/-- **Problem 5.3.b** (Krishna, p. 81): the procedure is individually rational. Every type's
expected payoff is higher than `x/2`, the value of his share. The gain is at least `1/24`, and it is
smallest for the value `1/2`. -/
theorem problem_5_3_b_ir : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    x / 2 + 1 / 24 ≤ partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) ∧
      (x / 2 + 1 / 24 = partnershipAuction.interimPayoff uniformPair thirdBid i x (thirdBid i x) →
        x = 1 / 2) := by
  intro i x hx
  rw [problem_5_3_a.2 i x hx]
  refine ⟨by nlinarith [sq_nonneg (x - 1 / 2)], fun h => ?_⟩
  have : (x - 1 / 2) ^ 2 = 0 := by nlinarith
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

/-- Individual rationality holds for the expected payoffs only. At the values `9/10` and `1` the
first agent sells his share for `1/3`, although it is worth `9/20` to him. -/
theorem problem_5_3_b_exPost :
    (partnershipAuction.direct thirdBid).Q ![9 / 10, 1] 0 * (9 / 10) -
        (partnershipAuction.direct thirdBid).M ![9 / 10, 1] 0 = 1 / 3 ∧
      (1 / 3 : ℝ) < 1 / 2 * (9 / 10) := by
  constructor
  · norm_num [Mechanism.direct, partnershipAuction, thirdBid, pick, Fin.rev]
  · norm_num

theorem highestRival_two (x : Fin 2 → ℝ) (i : Fin 2) : highestRival x i = x i.rev :=
  le_antisymm ((highestRival_le_iff x i _).2 fun j hj => by rw [(fin_two_rev i).2 j hj])
    (le_highestRival x (fin_two_rev i).1)

/-- The interim probability `q_i(z) = z` for the efficient rule. -/
theorem pick_q {i : Fin 2} {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, pick (Function.update y i z) i ∂uniformPair.prior = z := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) 1 0 0 0).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  ring

/-- **Problem 5.3.c** (Krishna, p. 81): in the VCG mechanism the agent who gets the firm pays the
other agent's value and the other agent pays nothing, for every efficient rule; in a tie the payment
is `Q_i(x) x_j`. The expected payment of an agent with the value `x` is `x²/2`. -/
theorem problem_5_3_c :
    (∀ Q, IsEfficientRule uniformPair (saleAlloc (Fin 2)) Q → ∀ x, uniformPair.IsProfile x →
      ∀ i, (vcg uniformPair Q).M x i = Q x i * x i.rev ∧
        (x i.rev < x i → (vcg uniformPair Q).M x i = x i.rev) ∧
        (x i < x i.rev → (vcg uniformPair Q).M x i = 0)) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (vcg uniformPair fun x i => pick x i).m uniformPair i x = x ^ 2 / 2 := by
  constructor
  · intro Q hQ x hx i
    have h := claim_5_vcg_secondPrice hQ uniformPair_lo hx i
    rw [highestRival_two] at h
    have h0 : ∀ j, 0 ≤ x j := fun j => (uniformPair_mem.1 (hx j)).1
    refine ⟨h, fun hlt => ?_, fun hlt => ?_⟩
    · rw [h, (claim_5_efficient_unique hQ hx ((h0 _).trans_lt hlt) fun j hj => by
        rwa [(fin_two_rev i).2 j hj]).1, one_mul]
    · have hz := (claim_5_efficient_unique hQ hx (i := i.rev) ((h0 _).trans_lt hlt) fun j hj => by
        have := (fin_two_rev i.rev).2 j hj
        rw [Fin.rev_rev] at this
        rwa [this]).2 i (fin_two_rev i).1.symm
      rw [h, hz, zero_mul]
  · intro i x hx
    have h := (integral_pick i hx (fun _ _ => Iff.rfl) 0 1 0 0).2
    refine Eq.trans (integral_congr_ae ?_) (h.trans (by ring))
    filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
    have h1 := claim_5_vcg_secondPrice pick_isEfficientRule uniformPair_lo hy i
    rw [highestRival_two, Function.update_of_ne (fin_two_rev_ne i)] at h1
    rw [h1]; ring

/-- The VCG mechanism of part c compares with an outside option of `0`. Its expected payoff `x²/2`
is less than `x/2`, the value of the share, for all `0 < x < 1`. -/
theorem problem_5_3_c_not_ir : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    (vcg uniformPair fun x i => pick x i).payoff uniformPair i x = x ^ 2 / 2 ∧
      (0 < x → x < 1 → (vcg uniformPair fun x i => pick x i).payoff uniformPair i x < x / 2) := by
  intro i x hx
  have hreg := (claim_5_vcg uniformPair_finiteMeans saleAlloc_bounded saleAlloc_nonneg
    pick_isEfficientRule).1
  have h : (vcg uniformPair fun x i => pick x i).payoff uniformPair i x = x ^ 2 / 2 := by
    rw [DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx), problem_5_3_c.2 i x hx]
    change (∫ y, pick (Function.update y i x) i ∂uniformPair.prior) * x - _ = _
    rw [pick_q hx]; ring
  exact ⟨h, fun h0 h1 => by rw [h]; nlinarith⟩

/-! ### The VCG mechanism with shares -/

/-- The feasible changes of the shares: agent `i` starts with `1/2` and ends with `a i + 1/2`. -/
def shareAlloc : Set (Fin 2 → ℝ) := {a | a 1 = -a 0 ∧ |a 0| ≤ 1 / 2}

theorem shareAlloc_bounded : BoundedAlloc shareAlloc := fun a ha i => by
  have h : |a i| = |a 0| := by
    fin_cases i
    · rfl
    · change |a 1| = _
      rw [ha.1, abs_neg]
  rw [h]
  linarith [ha.2]

/-- The change of the shares when the agent with the higher value gets the firm. -/
noncomputable def shareRule (x : Fin 2 → ℝ) (i : Fin 2) : ℝ := pick x i - 1 / 2

theorem shareRule_rev (x : Fin 2 → ℝ) (i : Fin 2) : shareRule x i.rev = -shareRule x i := by
  rw [shareRule, shareRule, pick_rev]; ring

theorem welfare_shareRule (x : Fin 2 → ℝ) (i : Fin 2) :
    welfare shareRule x = |x i - x i.rev| / 2 := by
  rw [welfare, sum_two i, shareRule_rev, shareRule]
  have h := pick_mul_sub x i
  rcases le_total 0 (x i - x i.rev) with h1 | h1
  · rw [abs_of_nonneg h1]; rw [max_eq_left h1] at h; linarith
  · rw [abs_of_nonpos h1]; rw [max_eq_right h1] at h; linarith

theorem shareRule_efficient : IsEfficientRule uniformPair shareAlloc shareRule := by
  refine ⟨fun i => (measurable_pick i).sub_const _, fun x _ => ⟨shareRule_rev x 0, ?_⟩,
    fun x _ a ha => ?_⟩
  · have h := pick_mem x 0
    rw [shareRule, abs_le]
    constructor <;> linarith [h.1, h.2]
  · rw [welfare_shareRule x 0, sum_two 0]
    have h1 : a (Fin.rev 0) = -a 0 := ha.1
    have h2 : a 0 * x 0 + a (Fin.rev 0) * x (Fin.rev 0) = a 0 * (x 0 - x (Fin.rev 0)) := by
      rw [h1]; ring
    rw [h2]
    calc a 0 * (x 0 - x (Fin.rev 0)) ≤ |a 0| * |x 0 - x (Fin.rev 0)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 / 2 * |x 0 - x (Fin.rev 0)| := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg _)
      _ = _ := by ring

/-- `E[|z - X| / 2] = z²/2 - z/2 + 1/4`, which is lowest at `z = 1/2`. -/
theorem expWelfare_shareRule (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    expWelfare uniformPair shareRule i z = z ^ 2 / 2 - z / 2 + 1 / 4 := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) (z / 2) (-1 / 2) (-z / 2) (1 / 2)).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  change welfare shareRule (Function.update y i z) = _
  rw [welfare, sum_two i, shareRule_rev, shareRule, Function.update_self,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 5.3.c** (Krishna, p. 81), with the initial shares as the outside option. The type with
the lowest gain is `1/2`, not the lowest type `0`. The VCG mechanism based on it is efficient,
incentive compatible and individually rational relative to the shares. The agent who gets the firm
pays `max {x_j, 1/2} - 1/4`; the other agent pays `1/4 - min {x_j, 1/2}`, which may be negative. -/
theorem problem_5_3_c_shares :
    (vcgAt (fun _ => 1 / 2) shareRule).IsIC uniformPair ∧
      (vcgAt (fun _ => 1 / 2) shareRule).IsIR uniformPair ∧
      ∀ x : Fin 2 → ℝ, ∀ i,
        (x i.rev < x i → (vcgAt (fun _ => 1 / 2) shareRule).M x i = max (x i.rev) (1 / 2) - 1 / 4) ∧
        (x i < x i.rev →
          (vcgAt (fun _ => 1 / 2) shareRule).M x i = 1 / 4 - min (x i.rev) (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hs : uniformPair.IsProfile fun _ => 1 / 2 := fun i => uniformPair_mem.2 hhalf
  refine ⟨vcgAt_isIC uniformPair_finiteMeans shareAlloc_bounded shareRule_efficient hs,
    fun i x hx => ?_, fun x i => ?_⟩
  · rw [vcgAt_payoff uniformPair_finiteMeans shareAlloc_bounded shareRule_efficient hs hx,
      expWelfare_shareRule i (uniformPair_mem.1 hx), expWelfare_shareRule i hhalf]
    nlinarith [sq_nonneg (x - 1 / 2)]
  · have hM : (vcgAt (fun _ => 1 / 2) shareRule).M x i =
        |1 / 2 - x i.rev| / 2 - (1 / 2 - pick x i) * x i.rev := by
      change welfare shareRule (Function.update x i (1 / 2)) - welfareOthers shareRule i x = _
      rw [welfare_shareRule _ i, Function.update_self, Function.update_of_ne (fin_two_rev_ne i),
        welfareOthers, erase_two, Finset.sum_singleton, shareRule_rev, shareRule]
      ring
    rw [hM]
    constructor <;> intro h
    · have hp : pick x i = 1 := by simp only [pick, h, ↓reduceIte]
      rw [hp]
      rcases le_total (x i.rev) (1 / 2) with h1 | h1
      · rw [abs_of_nonneg (by linarith), max_eq_right h1]; ring
      · rw [abs_of_nonpos (by linarith), max_eq_left h1]; ring
    · have hp : pick x i = 0 := by simp only [pick, h, not_lt.2 h.le, ↓reduceIte]
      rw [hp]
      rcases le_total (x i.rev) (1 / 2) with h1 | h1
      · rw [abs_of_nonneg (by linarith), min_eq_left h1]; ring
      · rw [abs_of_nonpos (by linarith), min_eq_right h1]; ring

end Krishna.MechanismDesign

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 5.4: a license with a negative externality

Krishna, *Auction Theory*, Problem 5.4 (p. 81). One of two firms obtains a license. The profit of
the winner `i` rises by `x_i`; the profit of the other firm `j` falls by `α x_j`, where `0 < α < 1`.
The values are independent and uniform on `[0, 1]`.

The problem fits the model of §5.3: an outcome is a vector `a` for which `a_i x_i` is the change of
firm `i`'s profit, so that the winner has `a_i = 1` and the loser `a_j = -α` (`licenseAlloc`).

* `problem_5_4_a`: in the first-price auction bidding `(1 + α) x / 2` is an equilibrium and the
  expected revenue is `(1 + α)/3`. `problem_5_4_a_unique`: no other strictly increasing strategy is
  a symmetric equilibrium.
* `problem_5_4_b`: in the VCG mechanism the winner pays `(1 + α) x_j` and the loser nothing. The
  expected payments are the same as in the first-price auction. `problem_5_4_b_payoff`: a firm with
  a low value is worse off than without any license being sold, but not worse off than if its rival
  gets the license for sure.
* `problem_5_4_c`: in the AGV mechanism firm `i` pays `(1 + α)(x_i² - x_j²)/2`. It is individually
  rational for every `α`, even if the outside option is that no license is sold. So an efficient,
  incentive compatible, individually rational mechanism with a balanced budget exists.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {α : ℝ}

/-- The first-price auction of the license; a negative bid cannot win. The quantity of firm `i` is
`1` if it wins and `-α` if its rival wins, and the winner pays his bid. -/
noncomputable def licenseAuction (α : ℝ) : Mechanism fun _ : Fin 2 => ℝ where
  alloc b i := winProb 0 b i - α * winProb 0 b i.rev
  pay b i := (firstPrice (Fin 2) 0).payment b i

/-- The changes of the profits, per unit of value, that a lottery over the license can produce. -/
def licenseAlloc (α : ℝ) : Set (Fin 2 → ℝ) :=
  {a | ∃ w ∈ saleAlloc (Fin 2), ∀ i, a i = w i - α * w i.rev}

/-- The firm with the higher value gets the license. -/
noncomputable def licenseRule (α : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  pick x i - α * pick x i.rev

/-- The equilibrium strategy `(1 + α) x / 2`. -/
noncomputable def licenseBid (α : ℝ) : ℝ → ℝ := fun x => (1 + α) / 2 * x

theorem winProb_eq_pick {b : Fin 2 → ℝ} {i : Fin 2} (h : 0 ≤ b i.rev) :
    winProb 0 b i = pick b i ∧ winProb 0 b i.rev = 1 - pick b i := by
  by_cases hi : 0 ≤ b i
  · have h0 : ∀ j, 0 ≤ b j := fun j => by
      by_cases hj : j = i
      · rwa [hj]
      · rwa [(fin_two_rev i).2 j hj]
    exact ⟨(pick_eq_winProb h0 i).symm, by rw [← pick_eq_winProb h0, pick_rev]⟩
  · have hlt := (not_le.1 hi).trans_le h
    have h1 := (winProb_two b i).2 h hlt
    have h2 : pick b i = 0 := by simp only [pick, hlt, not_lt.2 hlt.le, ↓reduceIte]
    rw [h2, h1.1, h1.2]
    exact ⟨rfl, by ring⟩

theorem licenseAuction_eq {b : Fin 2 → ℝ} {i : Fin 2} (h : 0 ≤ b i.rev) :
    (licenseAuction α).alloc b i = pick b i - α * (1 - pick b i) ∧
      (licenseAuction α).pay b i = pick b i * b i := by
  obtain ⟨h1, h2⟩ := winProb_eq_pick h
  refine ⟨?_, ?_⟩
  · change winProb 0 b i - α * winProb 0 b i.rev = _
    rw [h1, h2]
  · change winProb 0 b i * b i + (1 - winProb 0 b i) * 0 = _
    rw [h1]; ring

/-- The expected payoff from the bid `b` at the value `x`; `w` is `2 b / (1 + α)` moved to the
interval `[0, 1]`. -/
theorem license_interim (h0 : 0 < α) (i : Fin 2) (x b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hzw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t < b / ((1 + α) / 2) ↔ t < w) :
    (licenseAuction α).interimPayoff uniformPair (fun _ => licenseBid α) i x b =
      (x - b) * w - α * x * (1 - w) := by
  have hκ : 0 < (1 + α) / 2 := by linarith
  have h := (integral_pick i hw hzw (x - b) 0 (-(α * x)) 0).2
  rw [Mechanism.interimPayoff]
  refine Eq.trans (integral_congr_ae ?_) (h.trans (by ring))
  filter_upwards [uniformPair.ae_isProfile] with y hy
  have h1 : 0 ≤ Function.update (fun j => licenseBid α (y j)) i b i.rev := by
    rw [Function.update_of_ne (fin_two_rev_ne i)]
    exact mul_nonneg hκ.le (uniformPair_mem.1 (hy _)).1
  have h2 := pick_bid hκ y i b
  obtain ⟨h3, h4⟩ := licenseAuction_eq (α := α) h1
  rw [h3, h4, Function.update_self]
  simp only [licenseBid] at h2 ⊢
  rw [h2]
  ring

/-- For strictly increasing nonnegative strategies the license goes to the firm with the higher
value, and the expected payment is `x β(x)`. -/
theorem license_direct {β : ℝ → ℝ} (hβ : StrictMonoOn β (Set.Icc 0 1))
    (hβ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) :
    ((licenseAuction α).direct fun _ => β).IsRegular uniformPair ∧
      (∀ x, uniformPair.IsProfile x →
        ((licenseAuction α).direct fun _ => β).Q x = licenseRule α x) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ((licenseAuction α).direct fun _ => β).q uniformPair i x = x - α * (1 - x) ∧
        ((licenseAuction α).direct fun _ => β).m uniformPair i x = x * β x := by
  have hp : ∀ x, uniformPair.IsProfile x → ∀ i, pick (fun j => β (x j)) i = pick x i :=
    fun x hx i => by
      have h1 := uniformPair_mem.1 (hx i)
      have h2 := uniformPair_mem.1 (hx i.rev)
      simp only [pick, hβ.lt_iff_lt h1 h2, hβ.lt_iff_lt h2 h1]
  have key : ∀ x, uniformPair.IsProfile x → ∀ i,
      ((licenseAuction α).direct fun _ => β).Q x i = pick x i - α * (1 - pick x i) ∧
        ((licenseAuction α).direct fun _ => β).M x i = pick x i * β (x i) := fun x hx i => by
    have h := licenseAuction_eq (α := α) (b := fun j => β (x j)) (i := i)
      (hβ0 _ (uniformPair_mem.1 (hx _)))
    rw [hp x hx] at h
    exact h
  have hq := fun i x (hx : x ∈ Set.Icc (0 : ℝ) 1) =>
    integral_pick i hx (fun _ _ => Iff.rfl) 1 0 (-α) 0
  have hm := fun i x (hx : x ∈ Set.Icc (0 : ℝ) 1) =>
    integral_pick i hx (fun _ _ => Iff.rfl) (β x) 0 0 0
  have eq : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, (fun y => pick (Function.update y i x) i *
      (1 + 0 * y i.rev) + (1 - pick (Function.update y i x) i) * (-α + 0 * y i.rev))
        =ᵐ[uniformPair.prior] fun y =>
          ((licenseAuction α).direct fun _ => β).Q (Function.update y i x) i := fun i x hx => by
    filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
    rw [(key _ hy i).1]; ring
  have em : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, (fun y => pick (Function.update y i x) i *
      (β x + 0 * y i.rev) + (1 - pick (Function.update y i x) i) * (0 + 0 * y i.rev))
        =ᵐ[uniformPair.prior] fun y =>
          ((licenseAuction α).direct fun _ => β).M (Function.update y i x) i := fun i x hx => by
    filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
    rw [(key _ hy i).2, Function.update_self]; ring
  refine ⟨⟨fun i x hx => ?_, fun i x hx => ?_⟩, fun x hx => funext fun i => ?_, fun i x hx =>
    ⟨?_, ?_⟩⟩
  · exact (hq i x (uniformPair_mem.1 hx)).1.congr (eq i x (uniformPair_mem.1 hx))
  · exact (hm i x (uniformPair_mem.1 hx)).1.congr (em i x (uniformPair_mem.1 hx))
  · rw [(key x hx i).1, licenseRule, pick_rev]
  · exact (integral_congr_ae (eq i x hx)).symm.trans ((hq i x hx).2.trans (by ring))
  · exact (integral_congr_ae (em i x hx)).symm.trans ((hm i x hx).2.trans (by ring))

theorem licenseBid_strictMono (h0 : 0 < α) : StrictMonoOn (licenseBid α) (Set.Icc 0 1) :=
  fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by linarith)

theorem licenseBid_nonneg (h0 : 0 < α) : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ licenseBid α x :=
  fun _ hx => mul_nonneg (by linarith) hx.1

/-- **Problem 5.4.a** (Krishna, p. 81): in the first-price auction, bidding `β(x) = (1 + α) x / 2`
is a symmetric equilibrium. The expected payment of a firm with the value `x` is `(1 + α) x²/2`, and
the expected revenue of the seller is `(1 + α)/3`. -/
theorem problem_5_4_a (h0 : 0 < α) :
    (licenseAuction α).IsEquilibrium uniformPair (fun _ => licenseBid α) ∧
      (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i x =
          (1 + α) * x ^ 2 / 2) ∧
      ((licenseAuction α).direct fun _ => licenseBid α).revenue uniformPair = (1 + α) / 3 := by
  have hκ : 0 < (1 + α) / 2 := by linarith
  have hm : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i x =
        (1 + α) * x ^ 2 / 2 := fun i x hx => by
    rw [((license_direct (α := α) (licenseBid_strictMono h0) (licenseBid_nonneg h0)).2.2 i x hx).2]
    change x * ((1 + α) / 2 * x) = _
    ring
  refine ⟨fun i x hx b => ?_, hm, ?_⟩
  · have hx := uniformPair_mem.1 hx
    obtain ⟨w, hw, hzw, h1, h2⟩ := exists_clamp (b / ((1 + α) / 2))
    rw [license_interim h0 i x b hw hzw, license_interim h0 i x (licenseBid α x) hx
      fun t _ => by rw [licenseBid, mul_div_cancel_left₀ _ hκ.ne'], licenseBid]
    have h3 : (1 + α) / 2 * w * w ≤ b * w := by
      rcases lt_or_ge (b / ((1 + α) / 2)) 0 with h | h
      · rw [h2 h]; simp
      · refine mul_le_mul_of_nonneg_right ?_ hw.1
        have := (le_div_iff₀ hκ).1 (h1 h)
        linarith
    nlinarith [mul_nonneg hκ.le (sq_nonneg (x - w))]
  · have h : ∀ i, ∫ z, ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i z
        ∂(uniformPair.μ i) = (1 + α) / 6 := fun i => by
      have h1 : ∫ z, ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i z
          ∂(uniformPair.μ i) = ∫ z, ((1 + α) / 2 * z ^ 2 + 0 * z + 0) ∂unif.law := by
        refine integral_congr_ae ((uniformPair.carried i).mono fun z hz => ?_)
        beta_reduce
        rw [hm i z (uniformPair_mem.1 hz)]; ring
      rw [h1, integral_uniform, integral_quadratic]
      ring
    rw [DirectMechanism.revenue, Fin.sum_univ_two, h, h]
    ring

/-- **Problem 5.4.a** (Krishna, p. 81), uniqueness: a strictly increasing nonnegative strategy that
is a symmetric equilibrium of the first-price auction is `(1 + α) x / 2` for all `0 < x ≤ 1`. The
strategy need not be differentiable or continuous. (A firm with the value `0` never wins, whatever
it bids below the others.) -/
theorem problem_5_4_a_unique {β : ℝ → ℝ} (hβ : StrictMonoOn β (Set.Icc 0 1))
    (hβ0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x)
    (heq : (licenseAuction α).IsEquilibrium uniformPair fun _ => β) :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, β x = licenseBid α x := by
  intro x hx
  obtain ⟨hreg, -, hqm⟩ := license_direct (α := α) hβ hβ0
  have hIC : ((licenseAuction α).direct fun _ => β).IsIC uniformPair := fun i x hx z _ => by
    rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
    exact heq i x hx _
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h1 := DirectMechanism.equation_5_7 hreg hIC (i := 0) (uniformPair_mem.2 hx')
  have h2 : ∫ t in (0 : ℝ)..x, ((licenseAuction α).direct fun _ => β).q uniformPair 0 t =
      ∫ t in (0 : ℝ)..x, (0 * t ^ 2 + (1 + α) * t + -α) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx.1.le] at ht
      rw [(hqm 0 t ⟨ht.1, ht.2.trans hx.2⟩).1]; ring
  rw [uniformPair_lo, h2, integral_quadratic,
    DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx'),
    DirectMechanism.payoff_eq hreg (uniformPair_mem.2 h00), (hqm 0 x hx').1, (hqm 0 x hx').2,
    (hqm 0 0 h00).1, (hqm 0 0 h00).2] at h1
  have h3 : x * (β x - (1 + α) / 2 * x) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h hx.1.ne'
  · rw [licenseBid]; linarith

/-! ### Efficiency -/

theorem licenseAlloc_bounded (h0 : 0 < α) (h1 : α < 1) : BoundedAlloc (licenseAlloc α) := by
  rintro a ⟨w, hw, ha⟩ i
  have h2 := hw.1 i
  have h3 := hw.1 i.rev
  have h4 := saleAlloc_le_one hw i
  have h5 := saleAlloc_le_one hw i.rev
  rw [ha, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The total change of the profits. -/
theorem license_welfare {a w x : Fin 2 → ℝ} (ha : ∀ i, a i = w i - α * w i.rev) (i : Fin 2) :
    ∑ j, a j * x j = w i * (x i - α * x i.rev) + w i.rev * (x i.rev - α * x i) := by
  rw [sum_two i, ha, ha, Fin.rev_rev]
  ring

theorem welfare_licenseRule (x : Fin 2 → ℝ) (i : Fin 2) : ∑ j, licenseRule α x j * x j =
    pick x i * (x i - α * x i.rev) + (1 - pick x i) * (x i.rev - α * x i) := by
  rw [license_welfare (a := licenseRule α x) (w := fun i => pick x i) (fun _ => rfl) i, pick_rev]

/-- Selling to the firm with the higher value is efficient, in spite of the externality. The
license is sold in every case, because the gain of the winner exceeds the loss of the other firm. -/
theorem licenseRule_efficient (h0 : 0 < α) (h1 : α < 1) :
    IsEfficientRule uniformPair (licenseAlloc α) (licenseRule α) := by
  refine ⟨fun i => (measurable_pick i).sub ((measurable_pick i.rev).const_mul α),
    fun x _ => ⟨fun i => pick x i, ⟨fun i => (pick_mem x i).1, ?_⟩, fun i => rfl⟩, ?_⟩
  · rw [sum_two 0, pick_rev]; linarith
  · rintro x hx a ⟨w, hw, ha⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i => (uniformPair_mem.1 (hx i)).1
    have key : ∀ i : Fin 2, x i.rev ≤ x i → ∑ j, a j * x j ≤ x i - α * x i.rev := fun i hle => by
      rw [license_welfare ha i]
      have hs := hw.2
      rw [sum_two i] at hs
      have hA : 0 ≤ x i - α * x i.rev := by nlinarith [hx0 i.rev]
      have hB : x i.rev - α * x i ≤ x i - α * x i.rev := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hB (hw.1 i.rev), hw.1 i, hw.1 i.rev]
    have hr : ∀ i : Fin 2, ∑ j, licenseRule α x j * x j =
        pick x i * ((1 + α) * (x i - x i.rev)) + (x i.rev - α * x i) := fun i => by
      rw [welfare_licenseRule x i]; ring
    have hv : ∀ i : Fin 2, x i.rev ≤ x i → ∑ j, licenseRule α x j * x j = x i - α * x i.rev :=
      fun i hle => by
        have h := pick_mul_sub x i
        rw [max_eq_left (by linarith)] at h
        rw [hr i]
        linear_combination (1 + α) * h
    rcases le_total (x (Fin.rev 0)) (x 0) with h | h
    · rw [welfare, hv 0 h]; exact key 0 h
    · have h' : x (Fin.rev (Fin.rev 0)) ≤ x (Fin.rev 0) := by rwa [Fin.rev_rev]
      rw [welfare, hv _ h']; exact key _ h'

/-- If the values differ, every efficient rule sells to the firm with the higher value. -/
theorem license_efficient_unique (h0 : 0 < α) (h1 : α < 1) {Q : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hQ : IsEfficientRule uniformPair (licenseAlloc α) Q) {x : Fin 2 → ℝ}
    (hx : uniformPair.IsProfile x) {i : Fin 2} (hlt : x i.rev < x i) :
    Q x i = 1 ∧ Q x i.rev = -α := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (uniformPair_mem.1 (hx i)).1
  obtain ⟨w, hw, ha⟩ := hQ.mem x hx
  have h2 : ∑ j, licenseRule α x j * x j ≤ ∑ j, Q x j * x j :=
    hQ.opt x hx _ ((licenseRule_efficient h0 h1).mem x hx)
  have hp : pick x i = 1 := by simp only [pick, hlt, ↓reduceIte]
  rw [license_welfare ha i, welfare_licenseRule x i, hp] at h2
  have hs := hw.2
  rw [sum_two i] at hs
  have hA : 0 < x i - α * x i.rev := by nlinarith [hx0 i.rev]
  have hB : 0 < (x i - α * x i.rev) - (x i.rev - α * x i) := by nlinarith
  have h3 : (w i + w i.rev) * (x i - α * x i.rev) ≤ x i - α * x i.rev :=
    mul_le_of_le_one_left hA.le hs
  have h4 : w i.rev = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (hw.1 _)
    have := mul_pos h hB
    linarith
  have h5 : w i = 1 := by
    refine le_antisymm (by linarith) (le_of_not_gt fun h => ?_)
    have := mul_pos (sub_pos.2 h) hA
    rw [h4] at h2
    linarith
  rw [ha, ha, Fin.rev_rev, h4, h5]
  constructor <;> ring

/-! ### Part b: the VCG mechanism -/

/-- `q_i(z) = z - α (1 - z)`. -/
theorem licenseRule_q (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, licenseRule α (Function.update y i z) i ∂uniformPair.prior = z - α * (1 - z) := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) 1 0 (-α) 0).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  beta_reduce
  rw [licenseRule, pick_rev]
  ring

/-- **Problem 5.4.b** (Krishna, p. 81): in the VCG mechanism of every efficient rule the winner `i`
pays `(1 + α) x_j` and the loser pays nothing. The expected payment of a firm with the value `x` is
`(1 + α) x²/2`, the same as in the first-price auction. -/
theorem problem_5_4_b (h0 : 0 < α) (h1 : α < 1) :
    (∀ Q, IsEfficientRule uniformPair (licenseAlloc α) Q → ∀ x, uniformPair.IsProfile x → ∀ i,
      (x i.rev < x i → (vcg uniformPair Q).M x i = (1 + α) * x i.rev) ∧
        (x i < x i.rev → (vcg uniformPair Q).M x i = 0)) ∧
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (vcg uniformPair (licenseRule α)).m uniformPair i x = (1 + α) * x ^ 2 / 2 ∧
          (vcg uniformPair (licenseRule α)).m uniformPair i x =
            ((licenseAuction α).direct fun _ => licenseBid α).m uniformPair i x := by
  have hE := licenseRule_efficient h0 h1
  have hbase : ∀ x, uniformPair.IsProfile x → ∀ i,
      welfare (licenseRule α) (Function.update x i 0) = x i.rev := fun x hx i => by
    have h := pick_mul_max (Function.update x i 0) i
    rw [welfare, welfare_licenseRule _ i]
    rw [Function.update_self, Function.update_of_ne (fin_two_rev_ne i)] at h ⊢
    rw [max_eq_right (uniformPair_mem.1 (hx _)).1] at h
    linear_combination (1 + α) * h
  have hM : ∀ Q, IsEfficientRule uniformPair (licenseAlloc α) Q → ∀ x, uniformPair.IsProfile x →
      ∀ i, (vcg uniformPair Q).M x i = x i.rev - Q x i.rev * x i.rev := fun Q hQ x hx i => by
    have hx' : uniformPair.IsProfile (Function.update x i 0) :=
      uniformPair.isProfile_update hx (uniformPair_mem.2 (by simp))
    rw [equation_5_22, uniformPair_lo, welfare_congr hQ hE hx', hbase x hx, welfareOthers,
      erase_two, Finset.sum_singleton]
  refine ⟨fun Q hQ x hx i => ⟨fun hlt => ?_, fun hlt => ?_⟩, fun i x hx => ?_⟩
  · rw [hM Q hQ x hx, (license_efficient_unique h0 h1 hQ hx hlt).2]; ring
  · have h := (license_efficient_unique h0 h1 hQ hx (i := i.rev) (by rwa [Fin.rev_rev])).1
    rw [hM Q hQ x hx, h]; ring
  · have hm : (vcg uniformPair (licenseRule α)).m uniformPair i x = (1 + α) * x ^ 2 / 2 := by
      have h := (integral_pick i hx (fun _ _ => Iff.rfl) 0 (1 + α) 0 0).2
      refine Eq.trans (integral_congr_ae ?_) (h.trans (by ring))
      filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
      rw [hM _ hE _ hy, licenseRule, Fin.rev_rev, pick_rev,
        Function.update_of_ne (fin_two_rev_ne i)]
      ring
    exact ⟨hm, by rw [hm, (problem_5_4_a h0).2.1 i x hx]⟩

/-- The expected payoff in the VCG mechanism, relative to the situation without a license, is
`(1 + α) x²/2 - α x`. It is negative for `0 < x < 2α/(1 + α)`; the first-price auction yields the
same payoff. It is never lower than `-α x`, the payoff if the rival gets the license for sure. -/
theorem problem_5_4_b_payoff (h0 : 0 < α) (h1 : α < 1) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (vcg uniformPair (licenseRule α)).payoff uniformPair i x = (1 + α) * x ^ 2 / 2 - α * x ∧
      ((licenseAuction α).direct fun _ => licenseBid α).payoff uniformPair i x =
        (1 + α) * x ^ 2 / 2 - α * x ∧
      ((vcg uniformPair (licenseRule α)).payoff uniformPair i x < 0 ↔
        0 < x ∧ x < 2 * α / (1 + α)) ∧
      -α * x ≤ (vcg uniformPair (licenseRule α)).payoff uniformPair i x := by
  have hreg := vcgAt_isRegular uniformPair_finiteMeans (licenseAlloc_bounded h0 h1)
    (licenseRule_efficient h0 h1) uniformPair.lo_mem
  have ha : 0 < 1 + α := by linarith
  have h : (vcg uniformPair (licenseRule α)).payoff uniformPair i x =
      (1 + α) * x ^ 2 / 2 - α * x := by
    refine (DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx)).trans ?_
    change (∫ y, licenseRule α (Function.update y i x) i ∂uniformPair.prior) * x -
      (vcg uniformPair (licenseRule α)).m uniformPair i x = _
    rw [licenseRule_q i hx, ((problem_5_4_b h0 h1).2 i x hx).1]
    ring
  obtain ⟨hr2, -, hq2⟩ := license_direct (α := α) (licenseBid_strictMono h0) (licenseBid_nonneg h0)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [DirectMechanism.payoff_eq hr2 (uniformPair_mem.2 hx), (hq2 i x hx).1,
      (problem_5_4_a h0).2.1 i x hx]
    ring
  · rw [h, lt_div_iff₀ ha]
    constructor
    · intro hn
      have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h' => by rw [← h'] at hn; norm_num at hn
      refine ⟨hx0, ?_⟩
      by_contra hc
      have := mul_nonneg hx0.le (sub_nonneg.2 (not_lt.1 hc))
      nlinarith
    · rintro ⟨hx0, hlt⟩
      have := mul_pos hx0 (sub_pos.2 hlt)
      nlinarith
  · rw [h]
    have : 0 ≤ (1 + α) * x ^ 2 / 2 := by positivity
    linarith

/-! ### Part c: the AGV mechanism -/

/-- `E[W_{-i}(z, X_j)] = 1/2 - (1 + α) z²/2`. -/
theorem license_expOthers (i : Fin 2) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    expOthers uniformPair (licenseRule α) i z = 1 / 2 - (1 + α) * z ^ 2 / 2 := by
  have h := (integral_pick i hz (fun _ _ => Iff.rfl) 0 (-α) 0 1).2
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h.trans (by ring))
  beta_reduce
  rw [welfareOthers, erase_two, Finset.sum_singleton, licenseRule, Fin.rev_rev, pick_rev,
    Function.update_of_ne (fin_two_rev_ne i)]
  ring

/-- **Problem 5.4.c** (Krishna, p. 81): in the "expected externality" mechanism firm `i` pays
`(1 + α)(x_i² - x_j²)/2`. The expected payoff of a firm with the value `x` is
`(1 + α) x²/2 - α x + (1 + α)/6`, which is positive for every `0 < α < 1`. So the mechanism is
individually rational, also relative to the situation without a license, and with it an efficient,
incentive compatible and individually rational mechanism that balances the budget exists. -/
theorem problem_5_4_c (h0 : 0 < α) (h1 : α < 1) :
    (∀ x, uniformPair.IsProfile x → ∀ i,
      (agv uniformPair (licenseRule α)).M x i = (1 + α) * (x i ^ 2 - x i.rev ^ 2) / 2) ∧
    (∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (agv uniformPair (licenseRule α)).payoff uniformPair i x =
          (1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6 ∧
        0 < (agv uniformPair (licenseRule α)).payoff uniformPair i x) ∧
    IsBalancedMechanism uniformPair (licenseAlloc α) (agv uniformPair (licenseRule α)) := by
  have hE := licenseRule_efficient h0 h1
  have hA := licenseAlloc_bounded h0 h1
  have hreg := agv_isRegular uniformPair_finiteMeans hA hE
  have hM : ∀ x, uniformPair.IsProfile x → ∀ i,
      (agv uniformPair (licenseRule α)).M x i = (1 + α) * (x i ^ 2 - x i.rev ^ 2) / 2 :=
    fun x hx i => by
      change ((Fintype.card (Fin 2) : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        expOthers uniformPair (licenseRule α) j (x j) -
          expOthers uniformPair (licenseRule α) i (x i) = _
      rw [erase_two, Finset.sum_singleton, license_expOthers _ (uniformPair_mem.1 (hx _)),
        license_expOthers _ (uniformPair_mem.1 (hx _)), Fintype.card_fin]
      norm_num
      ring
  have hU : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (agv uniformPair (licenseRule α)).payoff uniformPair i x =
          (1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6 ∧
        0 < (agv uniformPair (licenseRule α)).payoff uniformPair i x := fun i x hx => by
    have hm : (agv uniformPair (licenseRule α)).m uniformPair i x =
        (1 + α) * x ^ 2 / 2 - (1 + α) / 6 := by
      have h2 := integral_uniformPair i.rev
        (g := fun t => -((1 + α) / 2) * t ^ 2 + 0 * t + (1 + α) * x ^ 2 / 2)
        (by fun_prop : Continuous _).aestronglyMeasurable
      rw [integral_quadratic] at h2
      refine Eq.trans (integral_congr_ae ?_) (h2.trans (by ring))
      filter_upwards [uniformPair.ae_isProfile_update (uniformPair_mem.2 hx)] with y hy
      rw [hM _ hy, Function.update_self, Function.update_of_ne (fin_two_rev_ne i)]
      ring
    have h : (agv uniformPair (licenseRule α)).payoff uniformPair i x =
        (1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6 := by
      rw [DirectMechanism.payoff_eq hreg (uniformPair_mem.2 hx), hm]
      change (∫ y, licenseRule α (Function.update y i x) i ∂uniformPair.prior) * x - _ = _
      rw [licenseRule_q i hx]
      ring
    refine ⟨h, ?_⟩
    rw [h]
    have ha : 0 < 1 + α := by linarith
    have h3 : (1 + α) * ((1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6) =
        ((1 + α) * x - α) ^ 2 / 2 + ((1 + α) ^ 2 - 3 * α ^ 2) / 6 := by ring
    have h4 : 0 < (1 + α) ^ 2 - 3 * α ^ 2 := by nlinarith
    have h5 : 0 < (1 + α) * ((1 + α) * x ^ 2 / 2 - α * x + (1 + α) / 6) := by
      rw [h3]; positivity
    exact pos_of_mul_pos_right h5 ha.le
  exact ⟨hM, hU, hreg, agv_M_integrable uniformPair_finiteMeans hA hE, hE,
    (agv_isIC uniformPair_finiteMeans hA hE).1,
    fun i x hx => (hU i x (uniformPair_mem.1 hx)).2.le,
    fun x _ => agv_balanced uniformPair (licenseRule α) x⟩

end Krishna.MechanismDesign

set_option linter.style.longLine false
#print axioms Krishna.MechanismDesign.Env
#print axioms Krishna.MechanismDesign.Env.mk
#print axioms Krishna.MechanismDesign.Env.lo
#print axioms Krishna.MechanismDesign.Env.X
#print axioms Krishna.MechanismDesign.Env.μ
#print axioms Krishna.MechanismDesign.Env.prob
#print axioms Krishna.MechanismDesign.Env.ordConnected
#print axioms Krishna.MechanismDesign.Env.isLeast
#print axioms Krishna.MechanismDesign.Env.carried
#print axioms Krishna.MechanismDesign.Env.ofDists
#print axioms Krishna.MechanismDesign.Env.IsProfile
#print axioms Krishna.MechanismDesign.Env.lo_mem
#print axioms Krishna.MechanismDesign.Env.lo_le
#print axioms Krishna.MechanismDesign.Env.Icc_subset
#print axioms Krishna.MechanismDesign.Env.uIcc_subset
#print axioms Krishna.MechanismDesign.Env.measurableSet_X
#print axioms Krishna.MechanismDesign.Env.isProfile_update
#print axioms Krishna.MechanismDesign.Env.prior
#print axioms Krishna.MechanismDesign.Env.isProbabilityMeasure_prior
#print axioms Krishna.MechanismDesign.Env.ae_isProfile
#print axioms Krishna.MechanismDesign.Env.ae_prior
#print axioms Krishna.MechanismDesign.Env.FiniteMeans
#print axioms Krishna.MechanismDesign.Env.integrable_eval
#print axioms Krishna.MechanismDesign.Env.measurePreserving_update
#print axioms Krishna.MechanismDesign.Env.integral_update
#print axioms Krishna.MechanismDesign.Env.ae_isProfile_update
#print axioms Krishna.MechanismDesign.DirectMechanism
#print axioms Krishna.MechanismDesign.DirectMechanism.mk
#print axioms Krishna.MechanismDesign.DirectMechanism.Q
#print axioms Krishna.MechanismDesign.DirectMechanism.M
#print axioms Krishna.MechanismDesign.saleAlloc
#print axioms Krishna.MechanismDesign.DirectMechanism.q
#print axioms Krishna.MechanismDesign.DirectMechanism.m
#print axioms Krishna.MechanismDesign.DirectMechanism.interimPayoff
#print axioms Krishna.MechanismDesign.DirectMechanism.payoff
#print axioms Krishna.MechanismDesign.DirectMechanism.IsRegular
#print axioms Krishna.MechanismDesign.DirectMechanism.IsRegular.mk
#print axioms Krishna.MechanismDesign.DirectMechanism.IsRegular.allocInt
#print axioms Krishna.MechanismDesign.DirectMechanism.IsRegular.payInt
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIR
#print axioms Krishna.MechanismDesign.DirectMechanism.FeasibleOn
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_1
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_3
#print axioms Krishna.MechanismDesign.DirectMechanism.payoff_eq
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_4
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_5
#print axioms Krishna.MechanismDesign.DirectMechanism.isIC_iff_linearIC
#print axioms Krishna.MechanismDesign.DirectMechanism.isIC_iff
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC.monotoneOn_q
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC.intervalIntegrable_q
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_7
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC.isGreatest_payoff
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC.convexOn_payoff
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_6
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC.differentiableAt_payoff
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_8_general
#print axioms Krishna.MechanismDesign.DirectMechanism.equation_5_8
#print axioms Krishna.MechanismDesign.DirectMechanism.q_congr
#print axioms Krishna.MechanismDesign.DirectMechanism.payoff_equivalence
#print axioms Krishna.MechanismDesign.DirectMechanism.proposition_5_2
#print axioms Krishna.MechanismDesign.DirectMechanism.q_nonneg
#print axioms Krishna.MechanismDesign.DirectMechanism.claim_5_ir_iff
#print axioms Krishna.MechanismDesign.DirectMechanism.claim_5_ir_iff_m
#print axioms Krishna.MechanismDesign.DirectMechanism.IsIC.payoff_lipschitz
#print axioms Krishna.MechanismDesign.Mechanism
#print axioms Krishna.MechanismDesign.Mechanism.mk
#print axioms Krishna.MechanismDesign.Mechanism.alloc
#print axioms Krishna.MechanismDesign.Mechanism.pay
#print axioms Krishna.MechanismDesign.Mechanism.direct
#print axioms Krishna.MechanismDesign.Mechanism.interimPayoff
#print axioms Krishna.MechanismDesign.Mechanism.IsEquilibrium
#print axioms Krishna.MechanismDesign.Mechanism.play_update
#print axioms Krishna.MechanismDesign.Mechanism.direct_interimPayoff
#print axioms Krishna.MechanismDesign.Mechanism.proposition_5_1
#print axioms Krishna.MechanismDesign.Mechanism.direct_isIR_iff
#print axioms Krishna.MechanismDesign.Mechanism.isIC_of_isEquilibrium
#print axioms Krishna.MechanismDesign.ofFormat
#print axioms Krishna.MechanismDesign.claim_5_formats
#print axioms Krishna.MechanismDesign.ofFormat_interimPayoff
#print axioms Krishna.MechanismDesign.isEquilibrium_ofFormat_iff
#print axioms Krishna.MechanismDesign.firstPrice_direct_isIC
#print axioms Krishna.MechanismDesign.secondPriceDirect
#print axioms Krishna.MechanismDesign.secondPriceDirect_Q
#print axioms Krishna.MechanismDesign.secondPriceDirect_M
#print axioms Krishna.MechanismDesign.secondPriceDirect_dominant
#print axioms Krishna.MechanismDesign.isIC_iff_monotone_printed_false
#print axioms Krishna.MechanismDesign.convex_absolutelyContinuous_printed_false
#print axioms Krishna.MechanismDesign.payoff_absolutelyContinuous
#print axioms Krishna.MechanismDesign.virtualValue
#print axioms Krishna.MechanismDesign.Regular
#print axioms Krishna.MechanismDesign.posSupport
#print axioms Krishna.MechanismDesign.mem_posSupport_iff
#print axioms Krishna.MechanismDesign.openSupport_subset_posSupport
#print axioms Krishna.MechanismDesign.virtualValue_eq_hazardRate
#print axioms Krishna.MechanismDesign.virtualValue_lt
#print axioms Krishna.MechanismDesign.virtualValue_top
#print axioms Krishna.MechanismDesign.virtualValue_continuousOn
#print axioms Krishna.MechanismDesign.Regular.strictMonoOn
#print axioms Krishna.MechanismDesign.regular_of_hazardRate
#print axioms Krishna.MechanismDesign.uniformDist_virtualValue
#print axioms Krishna.MechanismDesign.uniformDist_regular
#print axioms Krishna.MechanismDesign.integral_primitive_law
#print axioms Krishna.MechanismDesign.integrable_virtualValue
#print axioms Krishna.MechanismDesign.equation_5_11
#print axioms Krishna.MechanismDesign.heavyDist
#print axioms Krishna.MechanismDesign.equation_5_11_printed_false
#print axioms Krishna.MechanismDesign.exists_virtualValue_eq_zero
#print axioms Krishna.MechanismDesign.reservePrice
#print axioms Krishna.MechanismDesign.reservePrice_spec
#print axioms Krishna.MechanismDesign.reservePrice_unique
#print axioms Krishna.MechanismDesign.virtualValue_nonneg_iff
#print axioms Krishna.MechanismDesign.equation_2_12_iff
#print axioms Krishna.MechanismDesign.claim_5_marginal_revenue
#print axioms Krishna.MechanismDesign.claim_5_disadvantaged
#print axioms Krishna.MechanismDesign.ofDists_finiteMeans
#print axioms Krishna.MechanismDesign.ae_posSupport
#print axioms Krishna.MechanismDesign.isProfile_of_posSupport
#print axioms Krishna.MechanismDesign.DirectMechanism.revenue
#print axioms Krishna.MechanismDesign.DirectMechanism.IsMeasurable
#print axioms Krishna.MechanismDesign.DirectMechanism.revenue_eq_integral_sum
#print axioms Krishna.MechanismDesign.DirectMechanism.congr_ae
#print axioms Krishna.MechanismDesign.saleAlloc_le_one
#print axioms Krishna.MechanismDesign.q_mem_Icc
#print axioms Krishna.MechanismDesign.ofDists_zero_mem
#print axioms Krishna.MechanismDesign.claim_5_expectedPayment
#print axioms Krishna.MechanismDesign.integrable_virtualValue_mul
#print axioms Krishna.MechanismDesign.equation_5_9
#print axioms Krishna.MechanismDesign.equation_5_12
#print axioms Krishna.MechanismDesign.maxVirtual
#print axioms Krishna.MechanismDesign.maxVirtual_nonneg
#print axioms Krishna.MechanismDesign.le_maxVirtual
#print axioms Krishna.MechanismDesign.maxVirtual_le
#print axioms Krishna.MechanismDesign.integrable_maxVirtual
#print axioms Krishna.MechanismDesign.equation_5_13_le
#print axioms Krishna.MechanismDesign.Admissible
#print axioms Krishna.MechanismDesign.Admissible.mk
#print axioms Krishna.MechanismDesign.Admissible.regular
#print axioms Krishna.MechanismDesign.Admissible.measurable
#print axioms Krishna.MechanismDesign.Admissible.feasible
#print axioms Krishna.MechanismDesign.Admissible.ic
#print axioms Krishna.MechanismDesign.Admissible.ir
#print axioms Krishna.MechanismDesign.IsOptimal
#print axioms Krishna.MechanismDesign.IsOptimal.mk
#print axioms Krishna.MechanismDesign.IsOptimal.admissible
#print axioms Krishna.MechanismDesign.IsOptimal.revenue_le
#print axioms Krishna.MechanismDesign.Admissible.m_zero_le
#print axioms Krishna.MechanismDesign.revenue_le
#print axioms Krishna.MechanismDesign.envelopeMechanism
#print axioms Krishna.MechanismDesign.IsMonotoneRule
#print axioms Krishna.MechanismDesign.IsMonotoneRule.mk
#print axioms Krishna.MechanismDesign.IsMonotoneRule.meas
#print axioms Krishna.MechanismDesign.IsMonotoneRule.mem_Icc
#print axioms Krishna.MechanismDesign.IsMonotoneRule.mono
#print axioms Krishna.MechanismDesign.envelopeMechanism_M_update
#print axioms Krishna.MechanismDesign.IsMonotoneRule.integrable_primitive
#print axioms Krishna.MechanismDesign.IsMonotoneRule.integrable_section
#print axioms Krishna.MechanismDesign.envelopeMechanism_isRegular
#print axioms Krishna.MechanismDesign.envelopeMechanism_exPost
#print axioms Krishna.MechanismDesign.envelopeMechanism_isIC
#print axioms Krishna.MechanismDesign.envelopeMechanism_payoff
#print axioms Krishna.MechanismDesign.envelopeMechanism_payoff_lo
#print axioms Krishna.MechanismDesign.envelopeMechanism_m_zero
#print axioms Krishna.MechanismDesign.envelopeMechanism_isIR
#print axioms Krishna.MechanismDesign.IsOptimalAllocation
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.mk
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.meas
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.feasible
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.win
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.sold
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.zero
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.sum_eq
#print axioms Krishna.MechanismDesign.revenue_eq_of_allocation
#print axioms Krishna.MechanismDesign.isOptimal_of_allocation
#print axioms Krishna.MechanismDesign.posSupport_update
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.eq_one
#print axioms Krishna.MechanismDesign.IsOptimalAllocation.isMonotoneRule
#print axioms Krishna.MechanismDesign.winSet
#print axioms Krishna.MechanismDesign.threshold
#print axioms Krishna.MechanismDesign.winSet_update
#print axioms Krishna.MechanismDesign.winSet_bddBelow
#print axioms Krishna.MechanismDesign.threshold_le
#print axioms Krishna.MechanismDesign.threshold_nonneg
#print axioms Krishna.MechanismDesign.equation_5_14_threshold
#print axioms Krishna.MechanismDesign.claim_5_integral
#print axioms Krishna.MechanismDesign.claim_5_payment
#print axioms Krishna.MechanismDesign.IsMyerson
#print axioms Krishna.MechanismDesign.IsMyerson.mk
#print axioms Krishna.MechanismDesign.IsMyerson.alloc
#print axioms Krishna.MechanismDesign.IsMyerson.pay
#print axioms Krishna.MechanismDesign.IsMyerson.pay_zero
#print axioms Krishna.MechanismDesign.envelopeMechanism_admissible
#print axioms Krishna.MechanismDesign.IsMyerson.ae_eq_envelope
#print axioms Krishna.MechanismDesign.proposition_5_3
#print axioms Krishna.MechanismDesign.proposition_5_3_mechanisms
#print axioms Krishna.MechanismDesign.score
#print axioms Krishna.MechanismDesign.measurable_score
#print axioms Krishna.MechanismDesign.virtualAuction
#print axioms Krishna.MechanismDesign.virtualAuction_isMyerson
#print axioms Krishna.MechanismDesign.proposition_5_3_exists
#print axioms Krishna.MechanismDesign.isOptimal_iff
#print axioms Krishna.MechanismDesign.highestRival_le_iff_of_nonneg
#print axioms Krishna.MechanismDesign.secondPriceDirect_M_mem
#print axioms Krishna.MechanismDesign.measurable_secondPriceDirect_M
#print axioms Krishna.MechanismDesign.winProb_mem_saleAlloc
#print axioms Krishna.MechanismDesign.secondPriceDirect_admissible
#print axioms Krishna.MechanismDesign.secondPriceDirect_revenue
#print axioms Krishna.MechanismDesign.claim_5_symmetric_threshold
#print axioms Krishna.MechanismDesign.secondPriceDirect_isMyerson
#print axioms Krishna.MechanismDesign.proposition_5_4
#print axioms Krishna.MechanismDesign.proposition_5_4_auction
#print axioms Krishna.MechanismDesign.optimalReserve_iff_reservePrice
#print axioms Krishna.MechanismDesign.claim_5_same_allocation
#print axioms Krishna.MechanismDesign.claim_5_revenue_equivalence
#print axioms Krishna.MechanismDesign.claim_5_first_second
#print axioms Krishna.MechanismDesign.law_Ioo_pos
#print axioms Krishna.MechanismDesign.prior_box_pos
#print axioms Krishna.MechanismDesign.posSupport_of_box
#print axioms Krishna.MechanismDesign.claim_5_no_sale
#print axioms Krishna.MechanismDesign.claim_5_retention
#print axioms Krishna.MechanismDesign.uniformDist_integrable
#print axioms Krishna.MechanismDesign.uniformDist_mem_posSupport
#print axioms Krishna.MechanismDesign.uniformDist_mem_closedSupport
#print axioms Krishna.MechanismDesign.claim_5_misallocation
#print axioms Krishna.MechanismDesign.claim_5_discrimination
#print axioms Krishna.MechanismDesign.claim_5_surplus
#print axioms Krishna.MechanismDesign.positive_surplus_printed_false
#print axioms Krishna.MechanismDesign.claim_5_informational_rent
#print axioms Krishna.MechanismDesign.always_sell_not_optimal
#print axioms Krishna.MechanismDesign.proposition_5_3_printed_false
#print axioms Krishna.MechanismDesign.offerMechanism
#print axioms Krishna.MechanismDesign.acceptRule
#print axioms Krishna.MechanismDesign.offerMechanism_dominant
#print axioms Krishna.MechanismDesign.offerMechanism_direct
#print axioms Krishna.MechanismDesign.offerMechanism_revenue
#print axioms Krishna.MechanismDesign.integrable_max_virtualValue
#print axioms Krishna.MechanismDesign.equation_5_17
#print axioms Krishna.MechanismDesign.equation_5_18
#print axioms Krishna.MechanismDesign.integral_prior_two
#print axioms Krishna.MechanismDesign.integrable_max_two
#print axioms Krishna.MechanismDesign.equation_5_18_two
#print axioms Krishna.MechanismDesign.max_lt_integral_max
#print axioms Krishna.MechanismDesign.setIntegral_max_lt
#print axioms Krishna.MechanismDesign.claim_5_conditional_accept
#print axioms Krishna.MechanismDesign.claim_5_conditional_reject
#print axioms Krishna.MechanismDesign.claim_5_auction_vs_negotiation
#print axioms Krishna.MechanismDesign.BoundedAlloc
#print axioms Krishna.MechanismDesign.NonnegAlloc
#print axioms Krishna.MechanismDesign.saleAlloc_bounded
#print axioms Krishna.MechanismDesign.saleAlloc_nonneg
#print axioms Krishna.MechanismDesign.welfare
#print axioms Krishna.MechanismDesign.IsEfficientRule
#print axioms Krishna.MechanismDesign.IsEfficientRule.mk
#print axioms Krishna.MechanismDesign.IsEfficientRule.meas
#print axioms Krishna.MechanismDesign.IsEfficientRule.mem
#print axioms Krishna.MechanismDesign.IsEfficientRule.opt
#print axioms Krishna.MechanismDesign.welfareOthers
#print axioms Krishna.MechanismDesign.welfare_eq_add
#print axioms Krishna.MechanismDesign.expWelfare
#print axioms Krishna.MechanismDesign.welfare_congr
#print axioms Krishna.MechanismDesign.expWelfare_congr
#print axioms Krishna.MechanismDesign.sum_update_eq
#print axioms Krishna.MechanismDesign.IsEfficientRule.slope
#print axioms Krishna.MechanismDesign.integrable_update_eval
#print axioms Krishna.MechanismDesign.measurable_update_const
#print axioms Krishna.MechanismDesign.integrable_alloc_mul_update
#print axioms Krishna.MechanismDesign.integrable_alloc_mul
#print axioms Krishna.MechanismDesign.IsEfficientRule.bdd
#print axioms Krishna.MechanismDesign.integrable_welfare_update
#print axioms Krishna.MechanismDesign.integrable_welfare
#print axioms Krishna.MechanismDesign.integrable_welfareOthers_update
#print axioms Krishna.MechanismDesign.integrable_alloc_update
#print axioms Krishna.MechanismDesign.integrable_expWelfare
#print axioms Krishna.MechanismDesign.expWelfare_split
#print axioms Krishna.MechanismDesign.vcgAt
#print axioms Krishna.MechanismDesign.vcg
#print axioms Krishna.MechanismDesign.equation_5_22
#print axioms Krishna.MechanismDesign.vcgAt_payoff_report
#print axioms Krishna.MechanismDesign.vcgAt_dominant
#print axioms Krishna.MechanismDesign.vcgAt_isRegular
#print axioms Krishna.MechanismDesign.vcgAt_isIC
#print axioms Krishna.MechanismDesign.vcgAt_payoff
#print axioms Krishna.MechanismDesign.expWelfare_monotoneOn
#print axioms Krishna.MechanismDesign.vcg_convex_monotone
#print axioms Krishna.MechanismDesign.claim_5_vcg
#print axioms Krishna.MechanismDesign.efficient_payoff_eq
#print axioms Krishna.MechanismDesign.slopes_countable
#print axioms Krishna.MechanismDesign.efficient_q_countable
#print axioms Krishna.MechanismDesign.proposition_5_5
#print axioms Krishna.MechanismDesign.revenue_eq_welfare
#print axioms Krishna.MechanismDesign.proposition_5_5_exAnte
#print axioms Krishna.MechanismDesign.expOthers
#print axioms Krishna.MechanismDesign.agv
#print axioms Krishna.MechanismDesign.agv_balanced
#print axioms Krishna.MechanismDesign.expOthers_integrable
#print axioms Krishna.MechanismDesign.expOthers_integrable_prior
#print axioms Krishna.MechanismDesign.agvConst
#print axioms Krishna.MechanismDesign.agv_M_update
#print axioms Krishna.MechanismDesign.agv_M_integrable
#print axioms Krishna.MechanismDesign.agv_isRegular
#print axioms Krishna.MechanismDesign.agv_interimPayoff
#print axioms Krishna.MechanismDesign.agv_isIC
#print axioms Krishna.MechanismDesign.vcgAt_revenue
#print axioms Krishna.MechanismDesign.efficient_revenue
#print axioms Krishna.MechanismDesign.IsBalancedMechanism
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.mk
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.regular
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.payInt
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.efficient
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.ic
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.ir
#print axioms Krishna.MechanismDesign.IsBalancedMechanism.balanced
#print axioms Krishna.MechanismDesign.proposition_5_6_general
#print axioms Krishna.MechanismDesign.proposition_5_6
#print axioms Krishna.MechanismDesign.winProb_isEfficientRule
#print axioms Krishna.MechanismDesign.welfare_eq_max
#print axioms Krishna.MechanismDesign.claim_5_efficient_unique
#print axioms Krishna.MechanismDesign.claim_5_vcg_others
#print axioms Krishna.MechanismDesign.claim_5_vcg_secondPrice
#print axioms Krishna.MechanismDesign.claim_5_vcg_secondPriceDirect
#print axioms Krishna.MechanismDesign.vcg_positive_printed_false
#print axioms Krishna.MechanismDesign.claim_5_auction_balanced
#print axioms Krishna.MechanismDesign.TradeEnv
#print axioms Krishna.MechanismDesign.TradeEnv.mk
#print axioms Krishna.MechanismDesign.TradeEnv.vlo
#print axioms Krishna.MechanismDesign.TradeEnv.vhi
#print axioms Krishna.MechanismDesign.TradeEnv.clo
#print axioms Krishna.MechanismDesign.TradeEnv.chi
#print axioms Krishna.MechanismDesign.TradeEnv.μV
#print axioms Krishna.MechanismDesign.TradeEnv.μC
#print axioms Krishna.MechanismDesign.TradeEnv.v_lt
#print axioms Krishna.MechanismDesign.TradeEnv.c_lt
#print axioms Krishna.MechanismDesign.TradeEnv.probV
#print axioms Krishna.MechanismDesign.TradeEnv.probC
#print axioms Krishna.MechanismDesign.TradeEnv.carriedV
#print axioms Krishna.MechanismDesign.TradeEnv.carriedC
#print axioms Krishna.MechanismDesign.TradeEnv.fullV
#print axioms Krishna.MechanismDesign.TradeEnv.fullC
#print axioms Krishna.MechanismDesign.TradeMechanism
#print axioms Krishna.MechanismDesign.TradeMechanism.mk
#print axioms Krishna.MechanismDesign.TradeMechanism.p
#print axioms Krishna.MechanismDesign.TradeMechanism.P
#print axioms Krishna.MechanismDesign.TradeMechanism.R
#print axioms Krishna.MechanismDesign.TradeMechanism.buyerPayoff
#print axioms Krishna.MechanismDesign.TradeMechanism.sellerPayoff
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.mk
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.meas
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.prob
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.buyerInt
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.sellerInt
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.payInt
#print axioms Krishna.MechanismDesign.TradeMechanism.IsRegular.recInt
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIC
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIC.mk
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIC.buyer
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIC.seller
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIR
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIR.mk
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIR.buyer
#print axioms Krishna.MechanismDesign.TradeMechanism.IsIR.seller
#print axioms Krishna.MechanismDesign.TradeMechanism.IsEfficient
#print axioms Krishna.MechanismDesign.TradeMechanism.IsBalanced
#print axioms Krishna.MechanismDesign.tradeAlloc
#print axioms Krishna.MechanismDesign.tradeAlloc_nonneg
#print axioms Krishna.MechanismDesign.tradeAlloc_bounded
#print axioms Krishna.MechanismDesign.tradeRule
#print axioms Krishna.MechanismDesign.tradeRule_mem
#print axioms Krishna.MechanismDesign.welfare_trade
#print axioms Krishna.MechanismDesign.welfare_tradeRule
#print axioms Krishna.MechanismDesign.tradeRule_efficient
#print axioms Krishna.MechanismDesign.vcg_trade_sum
#print axioms Krishna.MechanismDesign.trade_deficit_env
#print axioms Krishna.MechanismDesign.TradeEnv.toEnv
#print axioms Krishna.MechanismDesign.TradeEnv.finiteMeans
#print axioms Krishna.MechanismDesign.TradeEnv.mp_pair
#print axioms Krishna.MechanismDesign.TradeEnv.mp_V
#print axioms Krishna.MechanismDesign.TradeEnv.mp_C
#print axioms Krishna.MechanismDesign.integral_measurePreserving
#print axioms Krishna.MechanismDesign.TradeMechanism.toDirect
#print axioms Krishna.MechanismDesign.TradeEnv.mem_X_one
#print axioms Krishna.MechanismDesign.TradeMechanism.p_bound
#print axioms Krishna.MechanismDesign.TradeMechanism.integrable_p_buyer
#print axioms Krishna.MechanismDesign.TradeMechanism.integrable_p_seller
#print axioms Krishna.MechanismDesign.TradeMechanism.toDirect_regular
#print axioms Krishna.MechanismDesign.TradeMechanism.toDirect_payoff
#print axioms Krishna.MechanismDesign.TradeMechanism.toDirect_revenue
#print axioms Krishna.MechanismDesign.TradeEnv.overlap_pos
#print axioms Krishna.MechanismDesign.trade_revenue_le
#print axioms Krishna.MechanismDesign.trade_deficit
#print axioms Krishna.MechanismDesign.proposition_5_7
#print axioms Krishna.MechanismDesign.uniformTrade
#print axioms Krishna.MechanismDesign.proposition_5_7_printed_false
#print axioms Krishna.MechanismDesign.claim_5_agv_not_ir
#print axioms Krishna.MechanismDesign.tradeVCG
#print axioms Krishna.MechanismDesign.tradeVCG_eq_vcg
#print axioms Krishna.MechanismDesign.tradeVCG_gain
#print axioms Krishna.MechanismDesign.tradeVCG_dominant
#print axioms Krishna.MechanismDesign.measurable_tradeVCG
#print axioms Krishna.MechanismDesign.tradeVCG_bound
#print axioms Krishna.MechanismDesign.tradeVCG_isRegular
#print axioms Krishna.MechanismDesign.trade_payoff_integrable
#print axioms Krishna.MechanismDesign.tradeVCG_properties
#print axioms Krishna.MechanismDesign.claim_5_trade_payoffs
#print axioms Krishna.MechanismDesign.buyer_payoff_printed_false
#print axioms Krishna.MechanismDesign.claim_5_trade_deficit
#print axioms Krishna.MechanismDesign.trade_deficit_printed_false
#print axioms Krishna.MechanismDesign.claim_5_trade_other
#print axioms Krishna.MechanismDesign.integral_uniform
#print axioms Krishna.MechanismDesign.integral_quadratic
#print axioms Krishna.MechanismDesign.integral_cutoff
#print axioms Krishna.MechanismDesign.secondPriceDirect_q
#print axioms Krishna.MechanismDesign.secondPriceDirect_m_zero
#print axioms Krishna.MechanismDesign.secondPriceDirect_expectedPayment
#print axioms Krishna.MechanismDesign.q_eq_zero_of_payoff
#print axioms Krishna.MechanismDesign.problem_5_1
#print axioms Krishna.MechanismDesign.dist52
#print axioms Krishna.MechanismDesign.dist52_integrable
#print axioms Krishna.MechanismDesign.dist52_regular
#print axioms Krishna.MechanismDesign.revenue52
#print axioms Krishna.MechanismDesign.problem_5_2_revenue
#print axioms Krishna.MechanismDesign.poly52
#print axioms Krishna.MechanismDesign.value52
#print axioms Krishna.MechanismDesign.value52_sub
#print axioms Krishna.MechanismDesign.value52_sub_revenue
#print axioms Krishna.MechanismDesign.corner_sub_revenue
#print axioms Krishna.MechanismDesign.revenue52_le_corner
#print axioms Krishna.MechanismDesign.revenue52_le_value
#print axioms Krishna.MechanismDesign.revenue52_lt_corner
#print axioms Krishna.MechanismDesign.UniqueOptimal52
#print axioms Krishna.MechanismDesign.optimal52_half
#print axioms Krishna.MechanismDesign.revenue52_corner
#print axioms Krishna.MechanismDesign.optimal52_corner
#print axioms Krishna.MechanismDesign.poly52_strictAnti
#print axioms Krishna.MechanismDesign.problem_5_2_a
#print axioms Krishna.MechanismDesign.optimalAuction52
#print axioms Krishna.MechanismDesign.optimalAuction52_isMyerson
#print axioms Krishna.MechanismDesign.problem_5_2_b
#print axioms Krishna.MechanismDesign.sequentialOffers
#print axioms Krishna.MechanismDesign.acceptBoth
#print axioms Krishna.MechanismDesign.sequentialOffers_feasible
#print axioms Krishna.MechanismDesign.sequentialOffers_payoff
#print axioms Krishna.MechanismDesign.fin_two_rev_ne
#print axioms Krishna.MechanismDesign.sequentialOffers_dominant
#print axioms Krishna.MechanismDesign.integral_sequential
#print axioms Krishna.MechanismDesign.sequentialOffers_isEquilibrium
#print axioms Krishna.MechanismDesign.sequentialOffers_interim
#print axioms Krishna.MechanismDesign.problem_5_5_revenue
#print axioms Krishna.MechanismDesign.unif
#print axioms Krishna.MechanismDesign.unif_F
#print axioms Krishna.MechanismDesign.unif_offer
#print axioms Krishna.MechanismDesign.problem_5_5_ab
#print axioms Krishna.MechanismDesign.dist52_zero
#print axioms Krishna.MechanismDesign.standard_auction_uniform
#print axioms Krishna.MechanismDesign.problem_5_5_c
#print axioms Krishna.MechanismDesign.pick
#print axioms Krishna.MechanismDesign.pick_mem
#print axioms Krishna.MechanismDesign.pick_rev
#print axioms Krishna.MechanismDesign.pick_mul_sub
#print axioms Krishna.MechanismDesign.pick_mul_max
#print axioms Krishna.MechanismDesign.pick_scale
#print axioms Krishna.MechanismDesign.measurable_pick
#print axioms Krishna.MechanismDesign.sum_two
#print axioms Krishna.MechanismDesign.erase_two
#print axioms Krishna.MechanismDesign.uniformPair
#print axioms Krishna.MechanismDesign.uniformPair_mem
#print axioms Krishna.MechanismDesign.uniformPair_lo
#print axioms Krishna.MechanismDesign.uniformPair_finiteMeans
#print axioms Krishna.MechanismDesign.integral_uniformPair
#print axioms Krishna.MechanismDesign.integral_two_pieces
#print axioms Krishna.MechanismDesign.integral_pick
#print axioms Krishna.MechanismDesign.exists_clamp
#print axioms Krishna.MechanismDesign.pick_bid
#print axioms Krishna.MechanismDesign.partnershipAuction
#print axioms Krishna.MechanismDesign.partnershipAuction_balanced
#print axioms Krishna.MechanismDesign.thirdBid
#print axioms Krishna.MechanismDesign.partnership_interim
#print axioms Krishna.MechanismDesign.problem_5_3_a
#print axioms Krishna.MechanismDesign.pick_eq_winProb
#print axioms Krishna.MechanismDesign.pick_isEfficientRule
#print axioms Krishna.MechanismDesign.problem_5_3_b_efficient
#print axioms Krishna.MechanismDesign.problem_5_3_b_ir
#print axioms Krishna.MechanismDesign.problem_5_3_b_exPost
#print axioms Krishna.MechanismDesign.highestRival_two
#print axioms Krishna.MechanismDesign.pick_q
#print axioms Krishna.MechanismDesign.problem_5_3_c
#print axioms Krishna.MechanismDesign.problem_5_3_c_not_ir
#print axioms Krishna.MechanismDesign.shareAlloc
#print axioms Krishna.MechanismDesign.shareAlloc_bounded
#print axioms Krishna.MechanismDesign.shareRule
#print axioms Krishna.MechanismDesign.shareRule_rev
#print axioms Krishna.MechanismDesign.welfare_shareRule
#print axioms Krishna.MechanismDesign.shareRule_efficient
#print axioms Krishna.MechanismDesign.expWelfare_shareRule
#print axioms Krishna.MechanismDesign.problem_5_3_c_shares
#print axioms Krishna.MechanismDesign.licenseAuction
#print axioms Krishna.MechanismDesign.licenseAlloc
#print axioms Krishna.MechanismDesign.licenseRule
#print axioms Krishna.MechanismDesign.licenseBid
#print axioms Krishna.MechanismDesign.winProb_eq_pick
#print axioms Krishna.MechanismDesign.licenseAuction_eq
#print axioms Krishna.MechanismDesign.license_interim
#print axioms Krishna.MechanismDesign.license_direct
#print axioms Krishna.MechanismDesign.licenseBid_strictMono
#print axioms Krishna.MechanismDesign.licenseBid_nonneg
#print axioms Krishna.MechanismDesign.problem_5_4_a
#print axioms Krishna.MechanismDesign.problem_5_4_a_unique
#print axioms Krishna.MechanismDesign.licenseAlloc_bounded
#print axioms Krishna.MechanismDesign.license_welfare
#print axioms Krishna.MechanismDesign.welfare_licenseRule
#print axioms Krishna.MechanismDesign.licenseRule_efficient
#print axioms Krishna.MechanismDesign.license_efficient_unique
#print axioms Krishna.MechanismDesign.licenseRule_q
#print axioms Krishna.MechanismDesign.problem_5_4_b
#print axioms Krishna.MechanismDesign.problem_5_4_b_payoff
#print axioms Krishna.MechanismDesign.license_expOthers
#print axioms Krishna.MechanismDesign.problem_5_4_c
