/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions
import KrishnaFoundations.ProductMeasures
import MWGMechanismDesign.LinearBIC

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
