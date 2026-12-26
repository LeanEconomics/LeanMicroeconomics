import KrishnaFoundations.AffiliationBridge
import KrishnaPrivateValues.SymmetricModel
import KrishnaPrivateValues.EnglishAuction
import KrishnaFoundations.Distributions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import KrishnaFoundations.OrderStatisticsJoint
import KrishnaPrivateValues.RevenueComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import KrishnaFoundations.AffiliationExamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The symmetric model with interdependent values

Krishna, *Auction Theory*, §6.1 (pp. 88-89).

* `ownFirst i x`: the signal profile `x` as bidder `i` sees it, his own signal first and then the
  others' signals.
* `SymmetricModel k`: `N = k + 2` bidders with signals in `[0, ω]`, where `ω = ⊤` is allowed. The
  signals have a joint density `f` that is symmetric and affiliated, and the value of bidder `i` is
  `v_i(x) = u(x_i, x_{-i})` (`SymmetricModel.val`), where `u` is nondecreasing, symmetric in the
  last `N - 1` arguments, and `u(0) = 0`. Expected values are finite. Neither a positive density
  nor continuity is part of the model.
* `SymmetricModel.types`: the signals with positive marginal density. For other signals, which have
  probability zero, conditional distributions have no meaning.
* `SymmetricModel.belief t`: the law of the others' signals given the own signal `t`. It is the same
  for all bidders (`SymmetricModel.integral_post`).
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Profiles seen from one bidder -/

/-- The profile `x` as seen by bidder `i`: his own signal first, then the others' signals. -/
def ownFirst {k : ℕ} (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons (x i) (i.removeNth x)

/-- The permutation of the bidders that puts bidder `i` first. -/
noncomputable def ownFirstPerm {k : ℕ} (i : Fin (k + 2)) : Equiv.Perm (Fin (k + 2)) :=
  Equiv.ofBijective (Fin.cons i i.succAbove : Fin (k + 2) → Fin (k + 2)) <| by
    refine (Finite.injective_iff_bijective).1 ?_
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨j, hj⟩ => Fin.succAbove_ne i j hj, Fin.succAbove_right_injective⟩

theorem ownFirst_eq_comp {k : ℕ} (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) :
    ownFirst i x = fun j => x (ownFirstPerm i j) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [ownFirst, ownFirstPerm, Fin.removeNth]

@[simp] theorem ownFirst_zero {k : ℕ} (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) :
    ownFirst i x 0 = x i := rfl

theorem ownFirst_first {k : ℕ} (x : Fin (k + 2) → ℝ) : ownFirst 0 x = x := by
  rw [ownFirst_eq_comp]
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [ownFirstPerm]

theorem measurable_ownFirst {k : ℕ} (i : Fin (k + 2)) :
    Measurable (ownFirst i : (Fin (k + 2) → ℝ) → _) := by
  rw [show (ownFirst i : (Fin (k + 2) → ℝ) → _) = fun x j => x (ownFirstPerm i j) from
    funext (ownFirst_eq_comp i)]
  exact measurable_pi_iff.2 fun j => measurable_pi_apply _

/-- The profiles of signals in `[0, ω]`. -/
def cube (n : ℕ) (ω : EReal) : Set (Fin n → ℝ) := Set.univ.pi fun _ => closedSupport ω

theorem mem_cube {n : ℕ} {ω : EReal} {x : Fin n → ℝ} :
    x ∈ cube n ω ↔ ∀ i, x i ∈ closedSupport ω := by simp [cube]

theorem measurableSet_closedSupport (ω : EReal) : MeasurableSet (closedSupport ω) :=
  (ordConnected_closedSupport ω).measurableSet

theorem measurableSet_cube (n : ℕ) (ω : EReal) : MeasurableSet (cube n ω) :=
  MeasurableSet.univ_pi fun _ => measurableSet_closedSupport ω

theorem isSublattice_cube (n : ℕ) (ω : EReal) : IsSublattice (cube n ω) :=
  isSublattice_pi_linearOrder _ _

theorem ownFirst_mem_cube {k : ℕ} {ω : EReal} (i : Fin (k + 2)) {x : Fin (k + 2) → ℝ} :
    ownFirst i x ∈ cube (k + 2) ω ↔ x ∈ cube (k + 2) ω := by
  rw [mem_cube, mem_cube, ownFirst_eq_comp]
  exact ⟨fun h j => by simpa using h ((ownFirstPerm i).symm j), fun h j => h _⟩

theorem cons_mem_cube {n : ℕ} {ω : EReal} {t : ℝ} {w : Fin n → ℝ} :
    (Fin.cons t w : Fin (n + 1) → ℝ) ∈ cube (n + 1) ω ↔ t ∈ closedSupport ω ∧ w ∈ cube n ω := by
  rw [mem_cube, mem_cube, Fin.forall_fin_succ]
  simp

/-! ### The model -/

/-- **The symmetric model** (Krishna, §6.1, pp. 88-89) with `N = k + 2` bidders. The signals lie in
`[0, ω]` and have the joint density `f`, which is a symmetric function and affiliated. Bidder `i`'s
value is `u(x_i, x_{-i})`, where `u` is nondecreasing on `[0, ω]^N`, symmetric in the last `N - 1`
arguments, and zero at zero. Values have finite expectations, before the signals are drawn and given
any own signal. -/
structure SymmetricModel (k : ℕ) where
  ω : EReal
  f : (Fin (k + 2) → ℝ) → ℝ
  u : (Fin (k + 2) → ℝ) → ℝ
  ω_pos : 0 < ω
  f_meas : Measurable f
  f_nonneg : ∀ x, 0 ≤ f x
  f_one : ∫ x, f x = 1
  f_symm : SymmetricDensity f
  f_aff : Affiliated f
  f_zero : ∀ x, x ∉ cube (k + 2) ω → f x = 0
  u_meas : Measurable u
  u_symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y)
  u_mono : MonotoneOn u (cube (k + 2) ω)
  u_zero : u (fun _ => 0) = 0
  u_int : Integrable fun x => u x * f x
  u_int_slice : ∀ t, 0 < (∫ w : Fin (k + 1) → ℝ, f (Fin.cons t w)) →
    Integrable fun w : Fin (k + 1) → ℝ => u (Fin.cons t w) * f (Fin.cons t w)

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- **Bidder `i`'s value** (Krishna, p. 88): `v_i(x) = u(x_i, x_{-i})`. -/
def val (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) : ℝ := M.u (ownFirst i x)

/-- The marginal density of a bidder's signal. -/
noncomputable def marg (t : ℝ) : ℝ := ∫ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w)

/-- The signals with positive marginal density. -/
def types : Set ℝ := {t | 0 < M.marg t}

/-- The information of the bidders: the joint law of the signals, and the conditional laws given
one's own signal. -/
noncomputable def signals : SignalStructure fun _ : Fin (k + 2) => ℝ :=
  densitySignals M.f M.f_meas M.f_nonneg M.f_one

/-- The joint law of the signals. -/
noncomputable def law : Measure (Fin (k + 2) → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (M.f x)

/-- **The law of the others' signals given the own signal `t`**, with the conditional density
`f(t, w) / f_1(t)`. -/
noncomputable def belief (t : ℝ) : Measure (Fin (k + 1) → ℝ) :=
  volume.withDensity fun w => ENNReal.ofReal (M.f (Fin.cons t w) / M.marg t)

theorem prior_eq : M.signals.prior = M.law := rfl

theorem isProbabilityMeasure_law : IsProbabilityMeasure M.law := M.signals.prior_prob

theorem mem_types {t : ℝ} : t ∈ M.types ↔ 0 < M.marg t := Iff.rfl

theorem measurable_cons_f (t : ℝ) : Measurable fun w : Fin (k + 1) → ℝ => M.f (Fin.cons t w) :=
  M.f_meas.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)

theorem measurable_cons_u (t : ℝ) : Measurable fun w : Fin (k + 1) → ℝ => M.u (Fin.cons t w) :=
  M.u_meas.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)

theorem f_ownFirst (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) : M.f (ownFirst i x) = M.f x := by
  rw [ownFirst_eq_comp]; exact M.f_symm _ _

/-- Signals outside `[0, ω]` do not occur. -/
theorem types_subset : M.types ⊆ closedSupport M.ω := by
  intro t ht
  by_contra h
  refine absurd ht ?_
  have : ∀ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) = 0 := fun w =>
    M.f_zero _ fun hw => h (cons_mem_cube.1 hw).1
  simp [types, marg, this]

theorem integrable_cons_f {t : ℝ} (ht : t ∈ M.types) :
    Integrable fun w : Fin (k + 1) → ℝ => M.f (Fin.cons t w) :=
  not_imp_comm.1 integral_undef (ne_of_gt ht)

/-- Numbering the others `{j // j ≠ i}` in their natural order. -/
def numberOthers (i : Fin (k + 2)) : ({j // j ≠ i} → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) where
  toFun y l := y (finSuccAboveEquiv i l)
  invFun w j := w ((finSuccAboveEquiv i).symm j)
  left_inv y := by funext j; simp
  right_inv w := by funext j; simp
  measurable_toFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurePreserving_numberOthers (i : Fin (k + 2)) :
    MeasurePreserving (numberOthers (k := k) i) volume volume :=
  measurePreserving_renumber (finSuccAboveEquiv i)

theorem ownOthersDensity_eq (i : Fin (k + 2)) (t : ℝ) (y : {j // j ≠ i} → ℝ) :
    ownOthersDensity M.f i (t, y) = M.f (Fin.cons t (numberOthers i y)) :=
  (M.f_symm.reindexDensity_cons (Equiv.refl _) i (finSuccAboveEquiv i) t y).symm

/-- The marginal density in the form used in Appendix D is `marg`, for every bidder. -/
theorem condMass_ownOthers (i : Fin (k + 2)) (t : ℝ) :
    condMass (ownOthersDensity M.f i) t = M.marg t := by
  rw [condMass, marg]
  simp only [ownOthersDensity_eq]
  exact (measurePreserving_numberOthers i).integral_comp' (g := fun w => M.f (Fin.cons t w))

theorem positiveSignals_eq (i : Fin (k + 2)) : positiveSignals M.f i = M.types := by
  ext t; rw [positiveSignals, Set.mem_ofPred_eq, condMass_ownOthers]; rfl

theorem measurableSet_types : MeasurableSet M.types := by
  rw [← M.positiveSignals_eq 0]; exact measurableSet_positiveSignals M.f_meas 0

theorem ownFirst_joinSignal (i : Fin (k + 2)) (t : ℝ) (y : {j // j ≠ i} → ℝ) :
    ownFirst i (joinSignal i (t, y)) = Fin.cons t (numberOthers i y) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [ownFirst]
  · simp only [ownFirst, Fin.cons_succ, Fin.removeNth]
    exact joinSignal_others i (t, y) ⟨i.succAbove l, Fin.succAbove_ne i l⟩

theorem belief_density_nonneg {t : ℝ} (ht : t ∈ M.types) (w : Fin (k + 1) → ℝ) :
    0 ≤ M.f (Fin.cons t w) / M.marg t := div_nonneg (M.f_nonneg _) (le_of_lt ht)

/-- Expectations given the own signal `t`, as integrals against the conditional density. -/
theorem integral_belief {t : ℝ} (ht : t ∈ M.types) (h : (Fin (k + 1) → ℝ) → ℝ) :
    ∫ w, h w ∂(M.belief t) = ∫ w, h w * (M.f (Fin.cons t w) / M.marg t) :=
  integral_withDensity_ofReal_eq ((M.measurable_cons_f t).div_const _)
    (M.belief_density_nonneg ht) h

theorem integrable_belief_iff {t : ℝ} (ht : t ∈ M.types) (h : (Fin (k + 1) → ℝ) → ℝ) :
    Integrable h (M.belief t) ↔ Integrable fun w => h w * M.f (Fin.cons t w) := by
  rw [belief, integrable_withDensity_ofReal_iff ((M.measurable_cons_f t).div_const _)
    (M.belief_density_nonneg ht)]
  have : (fun w => h w * (M.f (Fin.cons t w) / M.marg t)) =
      fun w => h w * M.f (Fin.cons t w) * (M.marg t)⁻¹ := by funext w; ring
  rw [this]
  exact integrable_mul_const_iff (IsUnit.mk0 _ (inv_ne_zero (ne_of_gt ht))) _

/-- The beliefs are probability measures. -/
theorem isProbabilityMeasure_belief {t : ℝ} (ht : t ∈ M.types) :
    IsProbabilityMeasure (M.belief t) := by
  refine ⟨?_⟩
  rw [belief, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((M.integrable_cons_f ht).div_const _)
      (.of_forall (M.belief_density_nonneg ht)), integral_div]
  simp [marg, div_self (ne_of_gt (show 0 < ∫ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) from ht))]

/-- **All bidders face the same problem**: the conditional expectation of a function of the profile
as bidder `i` sees it, given his signal `t`, is the integral over the others' signals against
`belief t`, whoever `i` is. -/
theorem integral_post {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2))
    (h : (Fin (k + 2) → ℝ) → ℝ) :
    ∫ x, h (ownFirst i x) ∂(M.signals.post i t) = ∫ w, h (Fin.cons t w) ∂(M.belief t) := by
  have ht' : t ∈ positiveSignals M.f i := by rwa [positiveSignals_eq]
  rw [signals, integral_densitySignals_post ht', M.integral_belief ht]
  simp only [ownFirst_joinSignal, condDensity, condMass_ownOthers, ownOthersDensity_eq]
  exact (measurePreserving_numberOthers i).integral_comp'
    (g := fun w => h (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t))

theorem integrable_post_iff {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2))
    (h : (Fin (k + 2) → ℝ) → ℝ) :
    Integrable (fun x => h (ownFirst i x)) (M.signals.post i t) ↔
      Integrable (fun w => h (Fin.cons t w)) (M.belief t) := by
  have ht' : t ∈ positiveSignals M.f i := by rwa [positiveSignals_eq]
  rw [signals, integrable_densitySignals_post_iff ht', M.integrable_belief_iff ht]
  simp only [ownFirst_joinSignal, ownOthersDensity_eq]
  exact (measurePreserving_numberOthers i).integrable_comp_emb
    (numberOthers i).measurableEmbedding (g := fun w => h (Fin.cons t w) * M.f (Fin.cons t w))

/-- Every function of the profile is a function of the profile as bidder `i` sees it. -/
theorem integral_post' {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2))
    (h : (Fin (k + 2) → ℝ) → ℝ) :
    ∫ x, h x ∂(M.signals.post i t) =
      ∫ w, h (fun j => (Fin.cons t w : Fin (k + 2) → ℝ) ((ownFirstPerm i).symm j))
        ∂(M.belief t) := by
  rw [← M.integral_post ht i fun z => h fun j => z ((ownFirstPerm i).symm j)]
  simp only [ownFirst_eq_comp, Equiv.apply_symm_apply]

/-- Given a type, the others' signals lie in `[0, ω]` with probability one. -/
theorem ae_belief_mem_cube (t : ℝ) : ∀ᵐ w ∂(M.belief t), w ∈ cube (k + 1) M.ω := by
  rw [belief, ae_withDensity_iff ((M.measurable_cons_f t).div_const _).ennreal_ofReal]
  refine .of_forall fun w hw => ?_
  by_contra h
  refine hw ?_
  rw [M.f_zero _ fun h' => h (cons_mem_cube.1 h').2]
  simp

/-- The law of the profile, as bidder `i` sees it, given his signal `t`. -/
theorem map_ownFirst_post {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2)) :
    (M.signals.post i t).map (ownFirst i) =
      (M.belief t).map fun w => (Fin.cons t w : Fin (k + 2) → ℝ) := by
  have := (M.signals.post_spec i).markov
  have := M.isProbabilityMeasure_belief ht
  have hc : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
  have := Measure.isFiniteMeasure_map (M.signals.post i t) (ownFirst i)
  have := Measure.isFiniteMeasure_map (M.belief t) fun w => (Fin.cons t w : Fin (k + 2) → ℝ)
  refine Measure.ext fun s hs => ?_
  rw [← measureReal_eq_measureReal_iff]
  have h := M.integral_post ht i (s.indicator fun _ => 1)
  have e1 : (fun x => s.indicator (fun _ => (1 : ℝ)) (ownFirst i x)) =
      (ownFirst i ⁻¹' s).indicator fun _ => 1 := rfl
  have e2 : (fun w : Fin (k + 1) → ℝ => s.indicator (fun _ => (1 : ℝ)) (Fin.cons t w)) =
      ((fun w => (Fin.cons t w : Fin (k + 2) → ℝ)) ⁻¹' s).indicator fun _ => 1 := rfl
  rw [e1, e2, integral_indicator_const _ (measurable_ownFirst i hs),
    integral_indicator_const _ (hc hs), smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  rw [map_measureReal_apply (measurable_ownFirst i) hs, map_measureReal_apply hc hs, h]

/-- Almost sure properties of the profile given a type. -/
theorem ae_post {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2)) {P : (Fin (k + 2) → ℝ) → Prop}
    (hP : MeasurableSet {x | P x}) (h : ∀ᵐ w ∂(M.belief t), P (Fin.cons t w)) :
    ∀ᵐ x ∂(M.signals.post i t), P (ownFirst i x) := by
  have hc : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
  refine ae_of_ae_map (measurable_ownFirst i).aemeasurable ?_
  rw [M.map_ownFirst_post ht i]
  exact (ae_map_iff hc.aemeasurable hP).2 h

theorem ae_post_mem_cube {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2)) :
    ∀ᵐ x ∂(M.signals.post i t), x ∈ cube (k + 2) M.ω := by
  have := M.ae_post ht i (P := fun x => x ∈ cube (k + 2) M.ω) (measurableSet_cube _ _)
    ((M.ae_belief_mem_cube t).mono fun w hw => cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
  exact this.mono fun x hx => (ownFirst_mem_cube i).1 hx

theorem ae_law_mem_cube : ∀ᵐ x ∂M.law, x ∈ cube (k + 2) M.ω := by
  rw [law, ae_withDensity_iff M.f_meas.ennreal_ofReal]
  refine .of_forall fun x hx => ?_
  by_contra h
  exact hx (by rw [M.f_zero _ h]; simp)

theorem belief_absolutelyContinuous (t : ℝ) : M.belief t ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem law_absolutelyContinuous : M.law ≪ volume := withDensity_absolutelyContinuous _ _

/-- The distribution of the signals does not change when the bidders are renamed. -/
theorem measurePreserving_ownFirst (i : Fin (k + 2)) :
    MeasurePreserving (ownFirst i) M.law M.law := by
  have hv : MeasurePreserving (ownFirst i : (Fin (k + 2) → ℝ) → _) volume volume := by
    rw [show (ownFirst i : (Fin (k + 2) → ℝ) → _) = fun x => x ∘ ownFirstPerm i from
      funext (ownFirst_eq_comp i)]
    exact measurePreserving_comp_perm _
  refine ⟨measurable_ownFirst i, ?_⟩
  have := map_withDensity_of_measurePreserving hv M.f_meas.ennreal_ofReal
  simp only [f_ownFirst] at this
  exact this

/-- The marginal density is measurable. -/
theorem measurable_marg : Measurable M.marg :=
  measurable_condMass (f := fun p : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons p.1 p.2))
    (M.f_meas.comp (measurable_fin_cons (k + 1)))

/-- Almost every signal is a type. -/
theorem ae_mem_types (i : Fin (k + 2)) : ∀ᵐ t ∂(M.law.map fun x => x i), t ∈ M.types := by
  have h0 : M.law.map (fun x => x i) = M.law.map fun x => x 0 := by
    have h := (M.measurePreserving_ownFirst i).map_eq
    conv_rhs => rw [← h, Measure.map_map (measurable_pi_apply 0) (measurable_ownFirst i)]
    rfl
  have mp : MeasurePreserving (fun y : Fin (k + 2) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hq : Measurable fun q : ℝ × (Fin (k + 1) → ℝ) =>
      ENNReal.ofReal (M.f (Fin.cons q.1 q.2)) :=
    (M.f_meas.comp (measurable_fin_cons (k + 1))).ennreal_ofReal
  have hmap : M.law.map (fun x => x 0) =
      volume.withDensity fun t => ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (M.f (Fin.cons t w)) := by
    have h1 := map_withDensity_of_measurePreserving mp hq
    simp only [Fin.cons_self_tail] at h1
    rw [← map_fst_withDensity_prod hq, ← Measure.volume_eq_prod, ← h1,
      Measure.map_map measurable_fst mp.measurable]
    rfl
  have hfi : Integrable M.f :=
    not_imp_comm.1 integral_undef (by rw [M.f_one]; exact one_ne_zero)
  have hgi : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons q.1 q.2))
      (volume.prod volume) := by
    refine (mp.integrable_comp
      (M.f_meas.comp (measurable_fin_cons (k + 1))).aestronglyMeasurable).1 ?_
    simpa only [Function.comp_def, Fin.cons_self_tail] using hfi
  rw [h0, hmap, ae_withDensity_iff hq.lintegral_prod_right']
  filter_upwards [hgi.prod_right_ae] with t ht h
  rw [← ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun _ => M.f_nonneg _)] at h
  simpa [types, marg] using h

/-- **Iterated expectations**: averaging over the own signal. -/
theorem integral_law_eq (i : Fin (k + 2)) {h : (Fin (k + 2) → ℝ) → ℝ}
    (hh : Integrable (fun x => h (ownFirst i x)) M.law) :
    Integrable (fun t => ∫ w, h (Fin.cons t w) ∂(M.belief t)) (M.law.map fun x => x i) ∧
      ∫ x, h (ownFirst i x) ∂M.law =
        ∫ t, ∫ w, h (Fin.cons t w) ∂(M.belief t) ∂(M.law.map fun x => x i) := by
  have h1 := (M.signals.post_spec i).integral_eq hh
  have h2 : (fun t => ∫ x, h (ownFirst i x) ∂(M.signals.post i t)) =ᵐ[M.law.map fun x => x i]
      fun t => ∫ w, h (Fin.cons t w) ∂(M.belief t) := by
    filter_upwards [M.ae_mem_types i] with t ht using M.integral_post ht i h
  exact ⟨h1.1.congr h2, h1.2.trans (integral_congr_ae h2)⟩

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The highest signal of the others and the function v(x, y)

Krishna, *Auction Theory*, §6.1 (pp. 88-89). `Y₁` is the highest signal of the others.

* `SymmetricModel.highestLaw t`: the law `G(· | t)` of `Y₁` given the own signal `t`, and
  `highestLaw_eq`: its density `g(· | t)` in terms of the joint density of the signals.
* `SymmetricModel.condVal H t s`: the expectation of a function `H` of the profile given `X₁ = t`
  and `Y₁ = s`, through the joint density. For `H = u` it is the function `v(t, s)` of (6.3).
* `SymmetricModel.integral_mul_highest`: `condVal` is a conditional expectation.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Splitting off the highest of several variables -/

/-- **Folding**: the integral of a symmetric function of `k + 1` variables is `k + 1` times its
integral over the vectors whose first coordinate is the highest. -/
theorem lintegral_fold_first {k : ℕ} {K : (Fin (k + 1) → ℝ) → ENNReal} (hK : Measurable K)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) w, K (w ∘ σ) = K w) :
    ∫⁻ w, K w = (k + 1) * ∫⁻ s, ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
  set A : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun j => {w | ∀ l, w l ≤ w j}
  have hAm : ∀ j, MeasurableSet (A j) := fun j => by
    have : A j = ⋂ l, {w : Fin (k + 1) → ℝ | w l ≤ w j} := by ext w; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le (measurable_pi_apply l) (measurable_pi_apply j)
  have hU : (⋃ j, A j) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨j, hj⟩ := Finite.exists_max w
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hd : Pairwise (Function.onFun (AEDisjoint volume) A) := by
    intro i j hij
    refine measure_mono_null (t := {w | ¬ Function.Injective w}) ?_ (ae_injective_pi (k + 1))
    rintro w ⟨h1, h2⟩ hinj
    exact hij (hinj (le_antisymm (h2 i) (h1 j)))
  have hj : ∀ j, ∫⁻ w in A j, K w = ∫⁻ w in A 0, K w := by
    intro j
    have mp := measurePreserving_comp_perm (m := k + 1) (Equiv.swap 0 j)
    rw [← mp.setLIntegral_comp_preimage (hAm j) hK]
    simp only [hs]
    congr 2
    ext w
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Equiv.swap_apply_right]
    exact ⟨fun h l => by simpa using h (Equiv.swap 0 j l), fun h l => h _⟩
  have h1 : ∫⁻ w, K w = ∑ j, ∫⁻ w in A j, K w := by
    rw [← setLIntegral_univ, ← hU, lintegral_iUnion₀ (fun j => (hAm j).nullMeasurableSet) hd,
      tsum_fintype]
  have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hKc : Measurable fun q : ℝ × (Fin k → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons k)
  have hB : MeasurableSet {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
    have : {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  have h2 : ∫⁻ w in A 0, K w = ∫⁻ s, ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
    have e := mp.lintegral_comp (hKc.indicator hB)
    rw [Measure.volume_eq_prod, lintegral_prod _ (hKc.indicator hB).aemeasurable] at e
    rw [← lintegral_indicator (hAm 0)]
    refine Eq.trans (lintegral_congr fun w => ?_) (e.trans (lintegral_congr fun s => ?_))
    · have : w ∈ A 0 ↔ (w 0, Fin.tail w) ∈ {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
        simp [A, Fin.forall_fin_succ, Fin.tail]
      by_cases h : w ∈ A 0
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h), Fin.cons_self_tail]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (this.2 h')]
    · rw [← lintegral_indicator measurableSet_Iic]
      rfl
  rw [h1, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h2]
  push_cast
  rfl

/-- The highest of `k + 1` numbers when the first is the highest. -/
theorem orderStat_one_cons {k : ℕ} {s : ℝ} {z : Fin k → ℝ} (h : z ∈ Set.Iic fun _ => s) :
    orderStat 1 (Fin.cons s z : Fin (k + 1) → ℝ) = s := by
  refine (orderStat_one_eq_of_forall_le (i := 0) fun j => ?_).trans (Fin.cons_zero ..)
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simpa using h l

/-- The law of the highest of `k + 1` variables under a symmetric density `K`. -/
theorem map_orderStat_one_withDensity {k : ℕ} {K : (Fin (k + 1) → ℝ) → ENNReal} (hK : Measurable K)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) w, K (w ∘ σ) = K w) :
    (volume.withDensity K).map (orderStat 1) = volume.withDensity fun s =>
      (k + 1) * ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
  have hKc : Measurable fun q : ℝ × (Fin k → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons k)
  have hB : MeasurableSet {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
    have : {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  have hI : Measurable fun s => ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
    simp only [← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
    exact (hKc.indicator hB).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφ' : Measurable fun w : Fin (k + 1) → ℝ => φ (orderStat 1 w) :=
    hφ.comp (measurable_orderStat 1)
  rw [lintegral_map hφ (measurable_orderStat 1), lintegral_withDensity_eq_lintegral_mul _ hK hφ',
    lintegral_withDensity_eq_lintegral_mul _ (hI.const_mul _) hφ]
  rw [lintegral_fold_first (hK.mul hφ') fun σ w => by
    simp only [Pi.mul_apply, hs]
    rw [show (w ∘ σ) = fun j => w (σ j) from rfl, orderStat_comp_equiv σ 1 w]]
  rw [← lintegral_const_mul _ ?_]
  · refine lintegral_congr fun s => ?_
    have hKs : Measurable fun z : Fin k → ℝ => K (Fin.cons s z) := hKc.comp measurable_prodMk_left
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← lintegral_mul_const _ hKs]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Iic fun z hz => ?_
    simp only [orderStat_one_cons hz]
  · simp only [← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
    exact ((hKc.mul (hφ'.comp (measurable_fin_cons k))).indicator
      hB).lintegral_prod_right'

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-! ### Conditioning on the highest signal of the others -/

/-- Up to the factor `N - 1`, the joint density of `X₁` and `Y₁ = max (X₂, ..., X_N)` at `(t, s)`:
the density of `X₁ = t`, `X₂ = s`, and all other signals below `s`. -/
noncomputable def pairMass (t s : ℝ) : ℝ :=
  ∫ z in Set.Iic (fun _ : Fin k => s), M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))

/-- The pairs `(t, s)` at which the joint density of `(X₁, Y₁)` is positive (and finite). -/
def pairs : Set (ℝ × ℝ) := {p | 0 < M.pairMass p.1 p.2}

/-- **Conditional expectations given `X₁ = t` and `Y₁ = s`** of a function `H` of the profile,
through the joint density. -/
noncomputable def condVal (H : (Fin (k + 2) → ℝ) → ℝ) (t s : ℝ) : ℝ :=
  (∫ z in Set.Iic (fun _ : Fin k => s), H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
    M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) / M.pairMass t s

/-- **`G(· | t)`** (Krishna, p. 88): the law of the highest signal `Y₁` of the others given the own
signal `t`. -/
noncomputable def highestLaw (t : ℝ) : Measure ℝ := (M.belief t).map (orderStat 1)

theorem isProbabilityMeasure_highestLaw {t : ℝ} (ht : t ∈ M.types) :
    IsProbabilityMeasure (M.highestLaw t) := by
  have := M.isProbabilityMeasure_belief ht
  exact (Measure.isProbabilityMeasure_map_iff (measurable_orderStat 1).aemeasurable).2 this

theorem measurable_cons_cons (t s : ℝ) :
    Measurable fun z : Fin k → ℝ => (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) :
      Fin (k + 2) → ℝ) :=
  ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left).comp
    ((measurable_fin_cons k).comp measurable_prodMk_left)

/-- The densities for `Y₁` weighted by a function `H` of the profile. -/
theorem highest_density_ae {t : ℝ} (ht : t ∈ M.types) {H : (Fin (k + 2) → ℝ) → ℝ}
    (hH : Measurable H) (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (hHs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y))
    (hi : Integrable (fun w => H (Fin.cons t w)) (M.belief t)) :
    ∀ᵐ s, (k + 1 : ENNReal) * ∫⁻ z in Set.Iic (fun _ : Fin k => s),
        ENNReal.ofReal (H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t)) =
      ENNReal.ofReal (M.condVal H t s) *
        ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t) := by
  have hm : 0 < M.marg t := ht
  have hnn : ∀ x, 0 ≤ H x * (M.f x / M.marg t) := fun x => by
    by_cases hx : x ∈ cube (k + 2) M.ω
    · exact mul_nonneg (hH0 x hx) (div_nonneg (M.f_nonneg _) hm.le)
    · simp [M.f_zero x hx]
  have hmeas : ∀ s, Measurable fun z : Fin k → ℝ =>
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t) := fun s =>
    (hH.comp (measurable_cons_cons t s)).mul
      ((M.f_meas.comp (measurable_cons_cons t s)).div_const _)
  have hF : Measurable fun w : Fin (k + 1) → ℝ => ENNReal.ofReal (H (Fin.cons t w) *
      (M.f (Fin.cons t w) / M.marg t)) :=
    ((hH.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)).mul
      ((M.measurable_cons_f t).div_const _)).ennreal_ofReal
  have hF1 : Measurable fun w : Fin (k + 1) → ℝ => ENNReal.ofReal (M.f (Fin.cons t w)) :=
    (M.measurable_cons_f t).ennreal_ofReal
  have hfin : ∀ {K : (Fin (k + 1) → ℝ) → ENNReal}, Measurable K →
      (∀ (σ : Equiv.Perm (Fin (k + 1))) w, K (w ∘ σ) = K w) → ∫⁻ w, K w < ⊤ →
      ∀ᵐ s, ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) < ⊤ := by
    intro K hK hs hlt
    have hKc : Measurable fun q : ℝ × (Fin k → ℝ) => K (Fin.cons q.1 q.2) :=
      hK.comp (measurable_fin_cons k)
    have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have e := mp.lintegral_comp hKc
    simp only [Fin.cons_self_tail] at e
    rw [e, Measure.volume_eq_prod, lintegral_prod _ hKc.aemeasurable] at hlt
    filter_upwards [ae_lt_top hKc.lintegral_prod_right' hlt.ne] with s hs
    exact (setLIntegral_le_lintegral _ _).trans_lt hs
  have h1 := hfin hF (fun σ w => by rw [hHs, M.f_symm.fin_cons]) (by
    have := (M.integrable_belief_iff ht _).1 hi
    have h2 : Integrable fun w : Fin (k + 1) → ℝ =>
        H (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t) := by
      refine (this.div_const (M.marg t)).congr (.of_forall fun w => ?_)
      simp only; ring
    exact h2.lintegral_lt_top)
  have h2 := hfin hF1 (fun σ w => by rw [M.f_symm.fin_cons])
    (M.integrable_cons_f ht).lintegral_lt_top
  filter_upwards [h1, h2] with s hs1 hs2
  have i1 : IntegrableOn (fun z : Fin k → ℝ =>
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t))
      (Set.Iic fun _ => s) :=
    ⟨(hmeas s).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => hnn _)]⟩
  have i2 : IntegrableOn (fun z : Fin k → ℝ =>
      M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) (Set.Iic fun _ => s) :=
    ⟨(M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => M.f_nonneg _)]⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hp0 : 0 ≤ M.pairMass t s := integral_nonneg fun _ => M.f_nonneg _
  have e1 : ∫ z in Set.Iic (fun _ : Fin k => s),
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t) =
      M.condVal H t s * M.pairMass t s / M.marg t := by
    have e0 : ∀ z : Fin k → ℝ, H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t) =
        H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t := fun z => by ring
    simp only [e0]
    rw [integral_div]
    congr 1
    rcases hp0.eq_or_lt with h | h
    · rw [← h, mul_zero]
      have hz : ∀ᵐ z ∂(volume.restrict (Set.Iic fun _ : Fin k => s)),
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => M.f_nonneg _) i2).1 h.symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with z hz
      simp [hz]
    · rw [condVal, div_mul_cancel₀ _ h.ne']
  have hc0 : 0 ≤ M.condVal H t s := by
    refine div_nonneg (integral_nonneg fun z => ?_) hp0
    by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
        cube (k + 2) M.ω
    · exact mul_nonneg (hH0 _ hx) (M.f_nonneg _)
    · simp [M.f_zero _ hx]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ => hnn _), e1,
    ← ENNReal.ofReal_mul hc0, show (k + 1 : ENNReal) = ENNReal.ofReal (k + 1) by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul hk.le]
  congr 1
  ring

theorem measurable_iIc_block {K : (Fin (k + 2) → ℝ) → ENNReal} (hK : Measurable K) (t : ℝ) :
    Measurable fun s => ∫⁻ z in Set.Iic (fun _ : Fin k => s),
      K (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) := by
  have hKc : Measurable fun q : ℝ × (Fin k → ℝ) =>
      K (Fin.cons t (Fin.cons q.1 q.2 : Fin (k + 1) → ℝ)) :=
    hK.comp (((measurable_fin_cons (k + 1)).comp measurable_prodMk_left).comp
      (measurable_fin_cons k))
  have hB : MeasurableSet {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
    have : {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  simp only [← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
  exact (hKc.indicator hB).lintegral_prod_right'

theorem measurable_pairMass (t : ℝ) : Measurable (M.pairMass t) := by
  have h : M.pairMass t = fun s => (∫⁻ z in Set.Iic (fun _ : Fin k => s),
      ENNReal.ofReal (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)))).toReal := by
    funext s
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => M.f_nonneg _)
      (M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable
  rw [h]
  exact (measurable_iIc_block M.f_meas.ennreal_ofReal t).ennreal_toReal

theorem pairMass_nonneg (t s : ℝ) : 0 ≤ M.pairMass t s := integral_nonneg fun _ => M.f_nonneg _

theorem measurable_condVal {H : (Fin (k + 2) → ℝ) → ℝ} (hH : Measurable H)
    (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x) (t : ℝ) : Measurable (M.condVal H t) := by
  have hnn : ∀ x, 0 ≤ H x * M.f x := fun x => by
    by_cases hx : x ∈ cube (k + 2) M.ω
    · exact mul_nonneg (hH0 x hx) (M.f_nonneg _)
    · simp [M.f_zero x hx]
  have h : (fun s => ∫ z in Set.Iic (fun _ : Fin k => s),
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) =
      fun s => (∫⁻ z in Set.Iic (fun _ : Fin k => s), ENNReal.ofReal
        (H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)))).toReal := by
    funext s
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => hnn _)
      ((hH.mul M.f_meas).comp (measurable_cons_cons t s)).aestronglyMeasurable
  have h2 := (measurable_iIc_block (hH.mul M.f_meas).ennreal_ofReal t).ennreal_toReal
  simp only [Pi.mul_apply] at h2
  rw [← h] at h2
  exact h2.div (M.measurable_pairMass t)

theorem condVal_nonneg {H : (Fin (k + 2) → ℝ) → ℝ} (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (t s : ℝ) : 0 ≤ M.condVal H t s := by
  refine div_nonneg (integral_nonneg fun z => ?_) (M.pairMass_nonneg t s)
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · exact mul_nonneg (hH0 _ hx) (M.f_nonneg _)
  · simp [M.f_zero _ hx]

/-- **The density `g(s | t)` of `Y₁` given `X₁ = t`** (Krishna, p. 88). -/
theorem highestLaw_eq {t : ℝ} (ht : t ∈ M.types) : M.highestLaw t =
    volume.withDensity fun s => ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t) := by
  have := M.isProbabilityMeasure_belief ht
  rw [highestLaw, belief, map_orderStat_one_withDensity
    ((M.measurable_cons_f t).div_const _).ennreal_ofReal fun σ w => by rw [M.f_symm.fin_cons]]
  refine withDensity_congr_ae ?_
  filter_upwards [M.highest_density_ae ht (H := fun _ => 1) measurable_const
    (fun _ _ => zero_le_one) (fun _ _ _ => rfl) (integrable_const 1)] with s hs
  simp only [one_mul] at hs
  rw [hs]
  rcases (M.pairMass_nonneg t s).eq_or_lt with h | h
  · simp [← h]
  · have : M.condVal (fun _ => 1) t s = 1 := by
      simp only [condVal, one_mul]; exact div_self h.ne'
    rw [this, ENNReal.ofReal_one, one_mul]

theorem highestLaw_absolutelyContinuous (t : ℝ) : M.highestLaw t ≪ volume := by
  rw [highestLaw, belief, map_orderStat_one_withDensity
    ((M.measurable_cons_f t).div_const _).ennreal_ofReal fun σ w => by rw [M.f_symm.fin_cons]]
  exact withDensity_absolutelyContinuous _ _

/-- Given a type `t`, the highest signal `s` of the others is in `[0, ω]`, and the joint density is
positive at `(t, s)`, with probability one. -/
theorem ae_highestLaw {t : ℝ} (ht : t ∈ M.types) :
    ∀ᵐ s ∂(M.highestLaw t), s ∈ closedSupport M.ω ∧ (t, s) ∈ M.pairs := by
  refine Filter.Eventually.and ?_ ?_
  · refine (ae_map_iff (measurable_orderStat 1).aemeasurable
      (measurableSet_closedSupport _)).2 ?_
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    obtain ⟨i, hi⟩ := exists_orderStat_eq le_rfl (by simp) w
    rw [hi]; exact mem_cube.1 hw i
  · rw [M.highestLaw_eq ht, ae_withDensity_iff
      (((M.measurable_pairMass t).const_mul _).div_const _).ennreal_ofReal]
    refine .of_forall fun s hs => ?_
    by_contra h
    refine hs ?_
    have : M.pairMass t s = 0 := le_antisymm (not_lt.1 h) (M.pairMass_nonneg t s)
    simp [this]

/-- The law of `Y₁` weighted by `H`: the density with respect to `G(· | t)` is
`E[H(X) | X₁ = t, Y₁ = s]`. -/
theorem map_weighted {t : ℝ} (ht : t ∈ M.types) {H : (Fin (k + 2) → ℝ) → ℝ}
    (hH : Measurable H) (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (hHs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y))
    (hi : Integrable (fun w => H (Fin.cons t w)) (M.belief t)) :
    ((M.belief t).withDensity fun w => ENNReal.ofReal (H (Fin.cons t w))).map (orderStat 1) =
      (M.highestLaw t).withDensity fun s => ENNReal.ofReal (M.condVal H t s) := by
  have hHt : Measurable fun w : Fin (k + 1) → ℝ => H (Fin.cons t w) :=
    hH.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  have hm : 0 < M.marg t := ht
  have hf := (M.measurable_cons_f t).div_const (M.marg t)
  have hc := M.measurable_condVal hH hH0 t
  have hd : Measurable fun s => ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t) :=
    (((M.measurable_pairMass t).const_mul _).div_const _).ennreal_ofReal
  have e : ((M.belief t).withDensity fun w => ENNReal.ofReal (H (Fin.cons t w))) =
      volume.withDensity fun w => ENNReal.ofReal
        (H (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t)) := by
    rw [belief, ← withDensity_mul _ hf.ennreal_ofReal hHt.ennreal_ofReal]
    congr 1
    funext w
    rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul' (M.belief_density_nonneg ht w)]
  have hK : Measurable fun w : Fin (k + 1) → ℝ => ENNReal.ofReal
      (H (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t)) := (hHt.mul hf).ennreal_ofReal
  rw [e, map_orderStat_one_withDensity hK
    (fun σ w => by rw [hHs, M.f_symm.fin_cons]), M.highestLaw_eq ht,
    ← withDensity_mul _ hd hc.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [M.highest_density_ae ht hH hH0 hHs hi] with s hs
  rw [Pi.mul_apply, mul_comm (ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t)), ← hs]

/-- **Conditioning on `Y₁`**: for every function `φ` of the highest signal of the others,
`E[φ(Y₁) H(X) | X₁ = t] = ∫ φ(s) E[H(X) | X₁ = t, Y₁ = s] dG(s | t)`. This is the sense in which
`condVal` is a conditional expectation. -/
theorem integral_mul_highest {t : ℝ} (ht : t ∈ M.types) {H : (Fin (k + 2) → ℝ) → ℝ}
    (hH : Measurable H) (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (hHs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y))
    (hi : Integrable (fun w => H (Fin.cons t w)) (M.belief t)) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (M.highestLaw t)) :
    ∫ w, φ (orderStat 1 w) * H (Fin.cons t w) ∂(M.belief t) =
        ∫ s, φ s * M.condVal H t s ∂(M.highestLaw t) ∧
      (Integrable (fun w => φ (orderStat 1 w) * H (Fin.cons t w)) (M.belief t) ↔
        Integrable (fun s => φ s * M.condVal H t s) (M.highestLaw t)) := by
  have hHt : Measurable fun w : Fin (k + 1) → ℝ => H (Fin.cons t w) :=
    hH.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  have hc := M.measurable_condVal hH hH0 t
  have hmap := M.map_weighted ht hH hH0 hHs hi
  have hφ' : AEStronglyMeasurable φ
      (((M.belief t).withDensity fun w =>
        ENNReal.ofReal (H (Fin.cons t w))).map (orderStat 1)) := by
    rw [hmap]; exact hφ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hnn : ∀ᵐ w ∂(M.belief t), 0 ≤ H (Fin.cons t w) := by
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    exact hH0 _ (cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
  have e1 : ∀ h : (Fin (k + 1) → ℝ) → ℝ, (fun w => (ENNReal.ofReal (H (Fin.cons t w))).toReal •
      h w) =ᵐ[M.belief t] fun w => h w * H (Fin.cons t w) := fun h => by
    filter_upwards [hnn] with w hw
    rw [ENNReal.toReal_ofReal hw, smul_eq_mul, mul_comm]
  have e2 : (fun s => (ENNReal.ofReal (M.condVal H t s)).toReal • φ s) =
      fun s => φ s * M.condVal H t s := by
    funext s
    rw [ENNReal.toReal_ofReal (M.condVal_nonneg hH0 t s), smul_eq_mul, mul_comm]
  constructor
  · rw [← e2, ← integral_withDensity_eq_integral_toReal_smul hc.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← hmap,
      integral_map (measurable_orderStat 1).aemeasurable hφ',
      integral_withDensity_eq_integral_toReal_smul hHt.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integral_congr_ae (e1 fun w => φ (orderStat 1 w))).symm
  · rw [← e2, ← integrable_withDensity_iff_integrable_smul' hc.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← hmap,
      integrable_map_measure hφ' (measurable_orderStat 1).aemeasurable,
      integrable_withDensity_iff_integrable_smul' hHt.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integrable_congr (e1 fun w => φ (orderStat 1 w))).symm

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The function v(x, y) and the implications of affiliation

Krishna, *Auction Theory*, pp. 85-89, equation (6.3).

* `IsReducedValue M v`: `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` where the joint density of `(X₁, Y₁)` is
  positive, extended to `[0, ω]²` so that `v` stays nondecreasing. The densities determine `v` only
  up to this freedom, which is harmless: the results hold for every such `v`.
* `isReducedValue_reducedValue`: such a `v` exists for every symmetric model.
* `claim_6_v_strict`: `v` is strictly increasing in `x` if `u` is strictly increasing in the own
  signal. The book assumes this.
* `HasPosDiag`: the joint density of `(X₁, Y₁)` is positive and finite at `(y, y)`, `0 < y < ω`.
* `StrictTogether`: the monotonicity of `u` that makes `v(x, x)` strictly increasing
  (`IsReducedValue.strictMonoOn_diag`).
* Two bidders: `v(x, y) = u(x, y)`. Private values: `v(x, y) = x`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- A payoff-relevant function of the profile that has the properties of `u`: nonnegative and
nondecreasing on `[0, ω]^N`, and symmetric in the others' signals. -/
structure IsValueLike (H : (Fin (k + 2) → ℝ) → ℝ) : Prop where
  meas : Measurable H
  symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y)
  mono : MonotoneOn H (cube (k + 2) M.ω)
  nonneg : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x

theorem zero_mem_closedSupport : (0 : ℝ) ∈ closedSupport M.ω :=
  ⟨le_rfl, by exact_mod_cast M.ω_pos.le⟩

theorem u_nonneg {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) M.ω) : 0 ≤ M.u x := by
  rw [← M.u_zero]
  exact M.u_mono (mem_cube.2 fun _ => M.zero_mem_closedSupport) hx fun i => (mem_cube.1 hx i).1

theorem isValueLike_u : M.IsValueLike M.u :=
  ⟨M.u_meas, M.u_symm, M.u_mono, fun _ hx => M.u_nonneg hx⟩

/-- Expected values given a type exist. -/
theorem integrable_u_belief {t : ℝ} (ht : t ∈ M.types) :
    Integrable (fun w => M.u (Fin.cons t w)) (M.belief t) :=
  (M.integrable_belief_iff ht _).2 (M.u_int_slice t ht)

/-- The joint density of `(X₁, Y₁)` is finite at `(t, s)`. -/
def FiniteAt (t s : ℝ) : Prop :=
  IntegrableOn (fun z : Fin k → ℝ => M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)))
    (Set.Iic fun _ => s)

variable {M}

theorem finiteAt_of_mem_pairs {t s : ℝ} (h : (t, s) ∈ M.pairs) : M.FiniteAt t s :=
  not_imp_comm.1 integral_undef (ne_of_gt h)

theorem mem_closedSupport_of_mem_pairs {t s : ℝ} (h : (t, s) ∈ M.pairs) :
    t ∈ closedSupport M.ω ∧ s ∈ closedSupport M.ω := by
  by_contra hn
  refine absurd h ?_
  have : ∀ z : Fin k → ℝ, M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) = 0 := fun z =>
    M.f_zero _ fun hw => hn ⟨(cons_mem_cube.1 hw).1, (cons_mem_cube.1 (cons_mem_cube.1 hw).2).1⟩
  simp [pairs, pairMass, this]

theorem cons_cons_mem_cube {t s : ℝ} {z : Fin k → ℝ} (ht : t ∈ closedSupport M.ω)
    (hs : s ∈ closedSupport M.ω) (hz : z ∈ cube k M.ω) :
    (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
  cons_mem_cube.2 ⟨ht, cons_mem_cube.2 ⟨hs, hz⟩⟩

theorem cons_cons_mono {t t' s s' : ℝ} {z z' : Fin k → ℝ} (ht : t ≤ t') (hs : s ≤ s')
    (hz : z ≤ z') : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ≤
      Fin.cons t' (Fin.cons s' z' : Fin (k + 1) → ℝ) :=
  Fin.cons_le_cons.2 ⟨ht, Fin.cons_le_cons.2 ⟨hs, hz⟩⟩

theorem IsValueLike.integrableOn {H : (Fin (k + 2) → ℝ) → ℝ} (hH : M.IsValueLike H) {t s : ℝ}
    (h : (t, s) ∈ M.pairs) :
    IntegrableOn (fun z : Fin k → ℝ => H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
      M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) (Set.Iic fun _ => s) := by
  obtain ⟨ht, hs⟩ := mem_closedSupport_of_mem_pairs h
  refine ((finiteAt_of_mem_pairs h).const_mul
    (H (Fin.cons t (Fin.cons s fun _ => s : Fin (k + 1) → ℝ)))).mono'
    ((hH.meas.mul M.f_meas).comp (measurable_cons_cons t s)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun z hz => ?_)
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hH.nonneg _ hx) (M.f_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hH.mono hx
      (cons_cons_mem_cube ht hs (mem_cube.2 fun _ => hs))
      (cons_cons_mono le_rfl le_rfl hz)) (M.f_nonneg _)
  · simp [M.f_zero _ hx]

/-- **`E[H(X) | X₁ = t, Y₁ = s]` is nondecreasing in `(t, s)`** for affiliated signals and a
nondecreasing function `H` of the profile. -/
theorem IsValueLike.condVal_mono {H : (Fin (k + 2) → ℝ) → ℝ} (hH : M.IsValueLike H)
    {t t' s s' : ℝ} (h : (t, s) ∈ M.pairs) (h' : (t', s') ∈ M.pairs) (ht : t ≤ t') (hs : s ≤ s') :
    M.condVal H t s ≤ M.condVal H t' s' := by
  set c : (ℝ × ℝ) × (Fin k → ℝ) → (Fin (k + 2) → ℝ) :=
    fun q => Fin.cons q.1.1 (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)
  have hc : Measurable c :=
    (measurable_fin_cons (k + 1)).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [c]
  have hD : IsSublattice (c ⁻¹' cube (k + 2) M.ω) :=
    ⟨fun p hp q hq => by
      rw [Set.mem_preimage, hsup]; exact (isSublattice_cube _ _).supClosed hp hq,
    fun p hp q hq => by
      rw [Set.mem_preimage, hinf]; exact (isSublattice_cube _ _).infClosed hp hq⟩
  exact condMeanOn_mono (f := fun q => M.f (c q)) (γ := fun q => H (c q))
    (affiliatedLaw_volume_pi (Fin k)) (M.f_aff.comp hsup hinf) (M.f_meas.comp hc)
    (fun _ => M.f_nonneg _) hD (hc (measurableSet_cube _ _)) (fun p hp => M.f_zero _ hp)
    (fun p hp q hq hpq => hH.mono hp hq (cons_cons_mono hpq.1.1 hpq.1.2 hpq.2)) (hH.meas.comp hc)
    (show ((t, s) : ℝ × ℝ) ≤ (t', s') from ⟨ht, hs⟩) measurableSet_Iic measurableSet_Iic
    (strongSetLE_Iic fun _ => hs) (hH.integrableOn h) (hH.integrableOn h') h h'

/-- Conditional expectations depend only on the values for profiles with `X₁ = t`, `Y₁ = s`. -/
theorem condVal_congr {H H' : (Fin (k + 2) → ℝ) → ℝ} {t s : ℝ}
    (h : ∀ z ∈ Set.Iic fun _ : Fin k => s,
      (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω →
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) =
        H' (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) :
    M.condVal H t s = M.condVal H' t s := by
  unfold condVal
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · simp only [h z hz hx]
  · simp only [M.f_zero _ hx, mul_zero]

/-- A strict comparison of two functions of the profile. -/
theorem IsValueLike.condVal_lt {H H' : (Fin (k + 2) → ℝ) → ℝ} (hH : M.IsValueLike H)
    (hH' : M.IsValueLike H') {t s : ℝ} (hp : (t, s) ∈ M.pairs)
    (h : ∀ z ∈ Set.Iic fun _ : Fin k => s,
      (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω →
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) <
        H' (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) :
    M.condVal H t s < M.condVal H' t s := by
  unfold condVal
  refine div_lt_div_of_pos_right ?_ hp
  have i1 := hH.integrableOn hp
  have i2 := hH'.integrableOn hp
  rw [← sub_pos, ← integral_sub i2 i1]
  have hle : ∀ z ∈ Set.Iic fun _ : Fin k => s,
      0 ≤ H' (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) -
        H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) := fun z hz => by
    by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
        cube (k + 2) M.ω
    · rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.2 (h z hz hx).le) (M.f_nonneg _)
    · simp [M.f_zero _ hx]
  have hle' := (ae_restrict_iff' (μ := (volume : Measure (Fin k → ℝ))) measurableSet_Iic).2
    (Filter.Eventually.of_forall hle)
  rw [integral_pos_iff_support_of_nonneg_ae hle' (i2.sub i1)]
  have hpos : 0 < ∫ z in Set.Iic (fun _ : Fin k => s),
      M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) := hp
  rw [integral_pos_iff_support_of_nonneg (fun _ => M.f_nonneg _) (finiteAt_of_mem_pairs hp),
    Measure.restrict_apply' measurableSet_Iic] at hpos
  rw [Measure.restrict_apply' measurableSet_Iic]
  refine hpos.trans_le (measure_mono fun z hz => ⟨?_, hz.2⟩)
  have hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω := by
    by_contra hx; exact hz.1 (M.f_zero _ hx)
  rw [Function.mem_support, ← sub_mul]
  exact mul_ne_zero (sub_pos.2 (h z hz.2 hx)).ne' hz.1

/-! ### The function v -/

/-- **`v` is the function (6.3)** (Krishna, p. 88): `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` wherever the
joint density of `(X₁, Y₁)` is positive. At the remaining pairs in `[0, ω]²`, where the conditional
expectation has no meaning, the values of `v` are only required to keep `v` nondecreasing in both
arguments; and `v(0, 0) = 0`. -/
structure IsReducedValue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : Prop where
  eq_condVal : ∀ t s, (t, s) ∈ M.pairs → v t s = M.condVal M.u t s
  mono : ∀ t ∈ closedSupport M.ω, ∀ t' ∈ closedSupport M.ω, ∀ s ∈ closedSupport M.ω,
    ∀ s' ∈ closedSupport M.ω, t ≤ t' → s ≤ s' → v t s ≤ v t' s'
  zero : v 0 0 = 0

/-- `v(t, s) ≤ u(t, s, ..., s)`. -/
theorem condVal_le {t s : ℝ} (h : (t, s) ∈ M.pairs) :
    M.condVal M.u t s ≤ M.u (Fin.cons t fun _ => s) := by
  obtain ⟨ht, hs⟩ := mem_closedSupport_of_mem_pairs h
  have hp : 0 < M.pairMass t s := h
  rw [condVal, div_le_iff₀ hp, pairMass, ← integral_const_mul]
  refine setIntegral_mono_on (M.isValueLike_u.integrableOn h)
    ((finiteAt_of_mem_pairs h).const_mul _) measurableSet_Iic fun z hz => ?_
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · refine mul_le_mul_of_nonneg_right (M.u_mono hx
      (cons_mem_cube.2 ⟨ht, mem_cube.2 fun _ => hs⟩) (Fin.cons_le_cons.2 ⟨le_rfl, ?_⟩))
      (M.f_nonneg _)
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · simpa using hz l
  · simp [M.f_zero _ hx]

/-- The least nondecreasing version of `v(x, y) = E[V₁ | X₁ = x, Y₁ = y]` on `[0, ω]²`. -/
noncomputable def reducedValue (M : SymmetricModel k) (t s : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => M.condVal M.u p.1 p.2) '' {p | p ∈ M.pairs ∧ p.1 ≤ t ∧ p.2 ≤ s})

/-- **(6.3) defines a function `v` that is nondecreasing in both arguments** (Krishna, pp. 88-89),
for every symmetric model. -/
theorem isReducedValue_reducedValue : M.IsReducedValue M.reducedValue := by
  have hbdd : ∀ t ∈ closedSupport M.ω, ∀ s ∈ closedSupport M.ω, BddAbove
      ((fun p : ℝ × ℝ => M.condVal M.u p.1 p.2) '' {p | p ∈ M.pairs ∧ p.1 ≤ t ∧ p.2 ≤ s}) := by
    rintro t ht s hs
    refine ⟨M.u (Fin.cons t fun _ => s), ?_⟩
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    obtain ⟨h3, h4⟩ := mem_closedSupport_of_mem_pairs hp
    exact (condVal_le hp).trans (M.u_mono (cons_mem_cube.2 ⟨h3, mem_cube.2 fun _ => h4⟩)
      (cons_mem_cube.2 ⟨ht, mem_cube.2 fun _ => hs⟩) (Fin.cons_le_cons.2 ⟨h1, fun _ => h2⟩))
  have hnn : ∀ t s, 0 ≤ M.reducedValue t s := fun t s => by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨p, -, rfl⟩
    exact M.condVal_nonneg (fun _ hx => M.u_nonneg hx) _ _
  have h0 := M.zero_mem_closedSupport
  refine ⟨fun t s h => ?_, fun t ht t' ht' s hs s' hs' h1 h2 => ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨(t, s), ⟨h, le_rfl, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    exact M.isValueLike_u.condVal_mono hp h h1 h2
  · rcases Set.eq_empty_or_nonempty {p | p ∈ M.pairs ∧ p.1 ≤ t ∧ p.2 ≤ s} with he | hne
    · have : M.reducedValue t s = 0 := by simp [reducedValue, he]
      rw [this]; exact hnn _ _
    · refine csSup_le_csSup (hbdd t' ht' s' hs') (hne.image _) (Set.image_mono ?_)
      exact fun p hp => ⟨hp.1, hp.2.1.trans h1, hp.2.2.trans h2⟩
  · refine le_antisymm (Real.sSup_le ?_ le_rfl) (hnn _ _)
    rintro _ ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    obtain ⟨h3, h4⟩ := mem_closedSupport_of_mem_pairs hp
    refine (condVal_le hp).trans (le_of_eq ?_)
    have e1 : p.1 = 0 := le_antisymm h1 h3.1
    have e2 : p.2 = 0 := le_antisymm h2 h4.1
    rw [e1, e2]
    refine Eq.trans (congrArg M.u (funext fun i => ?_)) M.u_zero
    refine Fin.cases ?_ (fun l => ?_) i <;> simp

namespace IsReducedValue

variable {v : ℝ → ℝ → ℝ}

theorem nonneg (hv : M.IsReducedValue v) {t s : ℝ} (ht : t ∈ closedSupport M.ω)
    (hs : s ∈ closedSupport M.ω) : 0 ≤ v t s := by
  rw [← hv.zero]
  exact hv.mono _ M.zero_mem_closedSupport _ ht _ M.zero_mem_closedSupport _ hs ht.1 hs.1

/-- The bid function `x ↦ v(x, x)` is nondecreasing on `[0, ω]`. -/
theorem monotoneOn_diag (hv : M.IsReducedValue v) :
    MonotoneOn (fun x => v x x) (closedSupport M.ω) :=
  fun x hx y hy h => hv.mono x hx y hy x hx y hy h h

/-- `v` is determined where the joint density of `(X₁, Y₁)` is positive. -/
theorem eq_of_mem_pairs (hv : M.IsReducedValue v) {v' : ℝ → ℝ → ℝ} (hv' : M.IsReducedValue v')
    {t s : ℝ} (h : (t, s) ∈ M.pairs) : v t s = v' t s :=
  (hv.eq_condVal t s h).trans (hv'.eq_condVal t s h).symm

end IsReducedValue

/-- `u` with the own signal cut off at `a`. -/
def cutOwn (M : SymmetricModel k) (a : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  M.u (Fin.cons (min a (x 0)) (Fin.tail x))

theorem isValueLike_cutOwn {a : ℝ} (ha : a ∈ closedSupport M.ω) :
    M.IsValueLike (M.cutOwn a) := by
  have hmem : ∀ x ∈ cube (k + 2) M.ω, (Fin.cons (min a (x 0)) (Fin.tail x) :
      Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := fun x hx =>
    cons_mem_cube.2 ⟨by
      rcases min_choice a (x 0) with h | h <;> rw [h]
      exacts [ha, mem_cube.1 hx 0], mem_cube.2 fun i => mem_cube.1 hx _⟩
  refine ⟨?_, fun σ x y => ?_, fun x hx y hy hxy => ?_, fun x hx => M.u_nonneg (hmem x hx)⟩
  · have h1 : Measurable fun x : Fin (k + 2) → ℝ => (min a (x 0), Fin.tail x) :=
      (measurable_const.min (measurable_pi_apply 0)).prodMk
        (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    exact M.u_meas.comp ((measurable_fin_cons (k + 1)).comp h1)
  · simp only [cutOwn, Fin.cons_zero, Fin.tail_cons]
    exact M.u_symm σ _ _
  · exact M.u_mono (hmem x hx) (hmem y hy)
      (Fin.cons_le_cons.2 ⟨min_le_min le_rfl (hxy 0), fun i => hxy _⟩)

/-- `u` is strictly increasing in the own signal (Krishna, p. 85). -/
def StrictOwn (M : SymmetricModel k) : Prop :=
  ∀ t t' w, t < t' → (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω →
    (Fin.cons t' w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω → M.u (Fin.cons t w) < M.u (Fin.cons t' w)

/-- **`v` is strictly increasing in `x`** (Krishna, p. 89, there an assumption) follows from `u`
being strictly increasing in the own signal, where `v` is defined by the densities. More generally
`v(t, s) < v(t', s')` if `t < t'` and `s ≤ s'`; in particular `v(x, x)` is strictly increasing. -/
theorem claim_6_v_strict (hu : M.StrictOwn) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {t t' s s' : ℝ} (h : (t, s) ∈ M.pairs) (h' : (t', s') ∈ M.pairs) (ht : t < t') (hs : s ≤ s') :
    v t s < v t' s' := by
  obtain ⟨h1, -⟩ := mem_closedSupport_of_mem_pairs h
  obtain ⟨h2, -⟩ := mem_closedSupport_of_mem_pairs h'
  rw [hv.eq_condVal _ _ h, hv.eq_condVal _ _ h']
  have hc := isValueLike_cutOwn h1
  calc M.condVal M.u t s = M.condVal (M.cutOwn t) t s :=
        condVal_congr fun z _ _ => by simp [cutOwn]
    _ ≤ M.condVal (M.cutOwn t) t' s' := hc.condVal_mono h h' ht.le hs
    _ < M.condVal M.u t' s' := hc.condVal_lt M.isValueLike_u h' fun z _ hx => by
        have := hu t t' (Fin.cons s' z) ht (cons_mem_cube.2 ⟨h1, (cons_mem_cube.1 hx).2⟩) hx
        simpa [cutOwn, min_eq_left ht.le] using this

/-- The joint density of `(X₁, Y₁)` is positive and finite on the interior of the diagonal. This
regularity condition ties the values `v(y, y)`, which concern an event of probability zero, to the
joint distribution. -/
def HasPosDiag (M : SymmetricModel k) : Prop := ∀ y ∈ openSupport M.ω, (y, y) ∈ M.pairs

/-- **The value rises if the own signal and the highest other signals rise together**: for every
profile `w` of the others, `θ ↦ u(θ, min(w, θ))` is strictly increasing on `[0, ω]`. This is what
the three auctions need. It holds if `u` is strictly increasing in the own signal, but also, for
example, if `u` depends only on the highest signal, as in Example 6.1. -/
def StrictTogether (M : SymmetricModel k) : Prop :=
  ∀ w ∈ cube (k + 1) M.ω, StrictMonoOn
    (fun θ => M.u (Fin.cons θ fun l => min (w l) θ)) (closedSupport M.ω)

theorem min_mem_closedSupport {a b : ℝ} (ha : a ∈ closedSupport M.ω)
    (hb : b ∈ closedSupport M.ω) : min a b ∈ closedSupport M.ω := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem StrictOwn.strictTogether (hu : M.StrictOwn) : M.StrictTogether := by
  intro w hw θ hθ θ' hθ' h
  have hm : ∀ θ ∈ closedSupport M.ω, (fun l => min (w l) θ) ∈ cube (k + 1) M.ω := fun θ hθ =>
    mem_cube.2 fun l => min_mem_closedSupport (mem_cube.1 hw l) hθ
  have h1 : (Fin.cons θ fun l => min (w l) θ : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
    cons_mem_cube.2 ⟨hθ, hm θ hθ⟩
  have h2 : (Fin.cons θ' fun l => min (w l) θ : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
    cons_mem_cube.2 ⟨hθ', hm θ hθ⟩
  exact (hu θ θ' _ h h1 h2).trans_le (M.u_mono h2 (cons_mem_cube.2 ⟨hθ', hm θ' hθ'⟩)
    (Fin.cons_le_cons.2 ⟨le_rfl, fun l => min_le_min le_rfl h.le⟩))

/-- `u` with all signals cut off at `a`. -/
def cutAll (M : SymmetricModel k) (a : ℝ) (x : Fin (k + 2) → ℝ) : ℝ := M.u fun j => min (x j) a

theorem isValueLike_cutAll {a : ℝ} (ha : a ∈ closedSupport M.ω) :
    M.IsValueLike (M.cutAll a) := by
  have hmem : ∀ x ∈ cube (k + 2) M.ω, (fun j => min (x j) a) ∈ cube (k + 2) M.ω := fun x hx =>
    mem_cube.2 fun j => min_mem_closedSupport (mem_cube.1 hx j) ha
  have hc : ∀ (t : ℝ) (y : Fin (k + 1) → ℝ),
      (fun j => min ((Fin.cons t y : Fin (k + 2) → ℝ) j) a) =
        Fin.cons (min t a) fun l => min (y l) a := fun t y => by
    funext j; refine Fin.cases rfl (fun l => rfl) j
  refine ⟨?_, fun σ x y => ?_, fun x hx y hy hxy => ?_, fun x hx => M.u_nonneg (hmem x hx)⟩
  · exact M.u_meas.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i).min measurable_const)
  · simp only [cutAll, hc]
    exact M.u_symm σ _ fun l => min (y l) a
  · exact M.u_mono (hmem x hx) (hmem y hy) fun i => min_le_min (hxy i) le_rfl

/-- **`v(x, x)` is strictly increasing on `[0, ω]`** if values rise when signals rise together. -/
theorem IsReducedValue.strictMonoOn_diag (hu : M.StrictTogether) (hd : M.HasPosDiag)
    {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) :
    StrictMonoOn (fun x => v x x) (closedSupport M.ω) := by
  have key : ∀ t t', (t, t) ∈ M.pairs → (t', t') ∈ M.pairs → t < t' → v t t < v t' t' := by
    intro t t' h h' ht
    obtain ⟨h1, -⟩ := mem_closedSupport_of_mem_pairs h
    obtain ⟨h2, -⟩ := mem_closedSupport_of_mem_pairs h'
    rw [hv.eq_condVal _ _ h, hv.eq_condVal _ _ h']
    have hc := isValueLike_cutAll h1
    calc M.condVal M.u t t = M.condVal (M.cutAll t) t t :=
          condVal_congr fun z hz _ => by
            refine congrArg M.u (funext fun j => ?_)
            refine Fin.cases (min_self t).symm (fun j => Fin.cases (min_self t).symm
              (fun j => ?_) j) j
            exact (min_eq_left (hz j)).symm
      _ ≤ M.condVal (M.cutAll t) t' t' := hc.condVal_mono h h' ht.le ht.le
      _ < M.condVal M.u t' t' := hc.condVal_lt M.isValueLike_u h' fun z hz hx => by
          have hw := (cons_mem_cube.1 hx).2
          have := hu _ hw h1 h2 ht
          have e1 : M.cutAll t (Fin.cons t' (Fin.cons t' z : Fin (k + 1) → ℝ)) =
              M.u (Fin.cons t fun l => min ((Fin.cons t' z : Fin (k + 1) → ℝ) l) t) := by
            refine congrArg M.u (funext fun j => ?_)
            exact Fin.cases (min_eq_right ht.le) (fun l => rfl) j
          have e2 : (fun l => min ((Fin.cons t' z : Fin (k + 1) → ℝ) l) t') = Fin.cons t' z := by
            funext l
            exact Fin.cases (min_self t') (fun l => min_eq_left (hz l)) l
          rw [e1]
          simp only [e2] at this
          exact this
  intro x hx y hy hxy
  obtain ⟨a, ha1, ha2⟩ := exists_between hxy
  obtain ⟨b, hb1, hb2⟩ := exists_between ha2
  have ha : a ∈ openSupport M.ω := ⟨hx.1.trans_lt ha1,
    lt_of_lt_of_le (by exact_mod_cast ha2) hy.2⟩
  have hb : b ∈ openSupport M.ω := ⟨ha.1.trans hb1,
    lt_of_lt_of_le (by exact_mod_cast hb2) hy.2⟩
  have hca := openSupport_subset_closedSupport _ ha
  have hcb := openSupport_subset_closedSupport _ hb
  calc v x x ≤ v a a := hv.monotoneOn_diag hx hca ha1.le
    _ < v b b := key a b (hd a ha) (hd b hb) hb1
    _ ≤ v y y := hv.monotoneOn_diag hcb hy hb2.le

/-- **`v(y, y) < v(x, y)` for `y < x`**, at pairs with positive density. The highest signal of the
others is `y`, so raising the own signal from `y` to `x` raises the value. -/
theorem IsReducedValue.diag_lt (hu : M.StrictTogether) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {x y : ℝ} (h : (y, y) ∈ M.pairs) (h' : (x, y) ∈ M.pairs) (hyx : y < x) : v y y < v x y := by
  obtain ⟨h1, -⟩ := mem_closedSupport_of_mem_pairs h
  obtain ⟨h2, -⟩ := mem_closedSupport_of_mem_pairs h'
  rw [hv.eq_condVal _ _ h, hv.eq_condVal _ _ h']
  have hc := isValueLike_cutAll h1
  calc M.condVal M.u y y = M.condVal (M.cutAll y) y y :=
        condVal_congr fun z hz _ => by
          refine congrArg M.u (funext fun j => ?_)
          refine Fin.cases (min_self y).symm (fun j => Fin.cases (min_self y).symm
            (fun j => ?_) j) j
          exact (min_eq_left (hz j)).symm
    _ ≤ M.condVal (M.cutAll y) x y := hc.condVal_mono h h' hyx.le le_rfl
    _ < M.condVal M.u x y := hc.condVal_lt M.isValueLike_u h' fun z hz hx => by
        have hw := (cons_mem_cube.1 hx).2
        have := hu _ hw h1 h2 hyx
        have e1 : M.cutAll y (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) =
            M.u (Fin.cons y fun l => min ((Fin.cons y z : Fin (k + 1) → ℝ) l) y) := by
          refine congrArg M.u (funext fun j => ?_)
          exact Fin.cases (min_eq_right hyx.le) (fun l => rfl) j
        have e2 : (fun l => min ((Fin.cons y z : Fin (k + 1) → ℝ) l) x) = Fin.cons y z := by
          funext l
          exact Fin.cases (min_eq_left hyx.le) (fun l => min_eq_left ((hz l).trans hyx.le)) l
        rw [e1]
        simp only [e2] at this
        exact this

/-! ### Special cases -/

/-- **Two bidders**: `v(x, y) = u(x, y)`. -/
theorem isReducedValue_two (M : SymmetricModel 0) :
    M.IsReducedValue fun x y => M.u (Fin.cons x fun _ => y) := by
  have hz : ∀ (y : ℝ) (z : Fin 0 → ℝ), (Fin.cons y z : Fin 1 → ℝ) = fun _ => y := fun y z => by
    funext i; refine Fin.cases rfl (fun l => l.elim0) i
  refine ⟨fun t s h => ?_, fun t ht t' ht' s hs s' hs' h1 h2 => ?_, ?_⟩
  · have hp : 0 < M.pairMass t s := h
    simp only [condVal, hz]
    rw [integral_const_mul, eq_div_iff hp.ne', pairMass]
    simp only [hz]
  · exact M.u_mono (cons_mem_cube.2 ⟨ht, mem_cube.2 fun _ => hs⟩)
      (cons_mem_cube.2 ⟨ht', mem_cube.2 fun _ => hs'⟩) (Fin.cons_le_cons.2 ⟨h1, fun _ => h2⟩)
  · refine Eq.trans (congrArg M.u (funext fun i => ?_)) M.u_zero
    refine Fin.cases ?_ (fun l => ?_) i <;> simp

/-- **Private values** (Krishna, p. 89): if `v_i(x) = x_i`, then `v(x, y) = x`. -/
theorem isReducedValue_private (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) :
    M.IsReducedValue fun x _ => x := by
  refine ⟨fun t s h => ?_, fun _ _ _ _ _ _ _ _ h _ => h, rfl⟩
  have hp : 0 < M.pairMass t s := h
  have : M.condVal M.u t s = M.condVal (fun _ => t) t s :=
    condVal_congr fun z _ hx => by rw [hu _ hx, Fin.cons_zero]
  rw [this, condVal, integral_const_mul]
  exact (mul_div_cancel_right₀ _ hp.ne').symm

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The English auction with interdependent values: strategies and play

Krishna, *Auction Theory*, §6.3 (pp. 91-93).

The English auction is the clock game of Chapter 2: a strategy maps every history of exits to a
planned exit price. Bidders observe who has dropped out and at what price.

* `inferredSignal M s l`: the signal that is inferred from the exit of bidder `l` in the history
  `s`, by the recursion in (6.5). It is defined for all histories, also after prices at which nobody
  should have dropped out, as the highest signal whose planned exit does not exceed the observed
  one.
* `englishBid M i x`: the strategy (6.4)-(6.5) of bidder `i` with signal `x`.
* `equation_6_4`, `equation_6_5`: the two formulas, and `inferredSignal_eq`, the condition
  `β_{k+1}(x_{k+1}, p_{k+2}, ..., p_N) = p_{k+1}`.
* `OnPath`, `onPath_step`: the histories that arise when all bidders, or all but one, follow the
  strategies. Bidders with equal signals drop out simultaneously.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-! ### Symmetry -/

theorem u_comp_perm (ρ : Equiv.Perm (Fin (k + 2))) (h0 : ρ 0 = 0) (z : Fin (k + 2) → ℝ) :
    M.u (z ∘ ρ) = M.u z := by
  obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective ρ
  have hp : p = 0 := by simpa using h0
  subst hp
  have h1 : z ∘ Equiv.Perm.decomposeFin.symm (0, e) = Fin.cons (z 0) (Fin.tail z ∘ e) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp [Fin.tail]
  rw [h1, M.u_symm, Fin.cons_self_tail]

/-- Two bidders with the same signal have the same value. -/
theorem val_eq_of_eq {w : Fin (k + 2) → ℝ} {l m : Fin (k + 2)} (h : w l = w m) :
    M.val l w = M.val m w := by
  have hs : w ∘ Equiv.swap l m = w := by
    funext j
    by_cases h1 : j = l
    · subst h1; simp [h]
    by_cases h2 : j = m
    · subst h2; simp [h]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h0 : ∀ i : Fin (k + 2), ownFirstPerm i 0 = i := fun i => by
    have := congrFun (ownFirst_eq_comp i (fun j => ((j : ℕ) : ℝ))) 0
    simp only [ownFirst_zero] at this
    exact (Fin.ext (by exact_mod_cast this)).symm
  set ρ : Equiv.Perm (Fin (k + 2)) :=
    (ownFirstPerm m).trans ((Equiv.swap l m).trans (ownFirstPerm l).symm)
  have hρ : ρ 0 = 0 := by
    simp only [ρ, Equiv.trans_apply, h0, Equiv.swap_apply_right]
    rw [Equiv.symm_apply_eq, h0]
  have h2 : ownFirst m w = ownFirst l w ∘ ρ := by
    funext j
    have := congrFun hs (ownFirstPerm m j)
    simp only [Function.comp_apply] at this
    simp [ownFirst_eq_comp, ρ, this]
  rw [val, val, h2, M.u_comp_perm ρ hρ]

/-- The value of bidder `l` at a profile in which he has the highest signal. -/
theorem StrictTogether.val_lt {M : SymmetricModel k} (hu : M.StrictTogether)
    {w : Fin (k + 2) → ℝ} (hw : w ∈ cube (k + 2) M.ω) (l : Fin (k + 2)) {θ θ' : ℝ}
    (hθ : θ ∈ closedSupport M.ω) (hθ' : θ' ∈ closedSupport M.ω) (h : θ < θ') (h1 : θ' ≤ w l) :
    M.val l (fun m => min (w m) θ) < M.val l fun m => min (w m) θ' := by
  have hr : (l.removeNth w) ∈ cube (k + 1) M.ω := mem_cube.2 fun j => mem_cube.1 hw _
  have e : ∀ θ, θ ≤ w l → M.val l (fun m => min (w m) θ) =
      M.u (Fin.cons θ fun j => min (l.removeNth w j) θ) := fun θ hl => by
    refine congrArg M.u (funext fun j => ?_)
    exact Fin.cases (min_eq_right hl) (fun j => rfl) j
  rw [e θ (h.le.trans h1), e θ' h1]
  exact hu _ hr hθ hθ' h

/-! ### The strategies (6.4) and (6.5) -/

/-- Bidder `m` dropped out at a lower price than bidder `l`. -/
def Earlier (s : ClockState (Fin (k + 2))) (m l : Fin (k + 2)) : Prop :=
  ∃ q p, s.exit m = some q ∧ s.exit l = some p ∧ q < p

theorem earlier_trans {s : ClockState (Fin (k + 2))} {a b c : Fin (k + 2)} (h : Earlier s a b)
    (h' : Earlier s b c) : Earlier s a c := by
  obtain ⟨q, p, h1, h2, h3⟩ := h
  obtain ⟨q', p', h1', h2', h3'⟩ := h'
  rw [h2] at h1'
  obtain rfl := Option.some.inj h1'
  exact ⟨q, p', h1, h2', h3.trans h3'⟩

theorem not_earlier_self (s : ClockState (Fin (k + 2))) (a : Fin (k + 2)) : ¬ Earlier s a a := by
  rintro ⟨q, p, h1, h2, h3⟩
  rw [h1] at h2
  exact h3.ne (Option.some.inj h2)

open Classical in
/-- The number of bidders who dropped out before `l`. -/
noncomputable def exitRank (s : ClockState (Fin (k + 2))) (l : Fin (k + 2)) : ℕ :=
  (Finset.univ.filter fun m => Earlier s m l).card

theorem exitRank_lt {s : ClockState (Fin (k + 2))} {m l : Fin (k + 2)} (h : Earlier s m l) :
    exitRank s m < exitRank s l := by
  classical
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact earlier_trans ha h
  · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ m, h⟩)
    exact not_earlier_self s m (Finset.mem_filter.1 this).2

open Classical in
/-- **The signal inferred from an exit** (Krishna, p. 92): `x_{k+1}` is determined by the price
`p_{k+1}` at which the bidder dropped out and the signals inferred from the earlier exits, through
`β_{k+1}(x_{k+1}, p_{k+2}, ..., p_N) = p_{k+1}`. It is defined here as the supremum of the signals
`y` with `β_{k+1}(y, p_{k+2}, ..., p_N) ≤ p_{k+1}`, which makes sense for every price. -/
noncomputable def inferredSignal (s : ClockState (Fin (k + 2))) (l : Fin (k + 2)) : ℝ :=
  sSup {y | y ∈ closedSupport M.ω ∧ ∀ p, s.exit l = some p →
    M.val l (fun m => if _h : Earlier s m l then inferredSignal s m else y) ≤ p}
termination_by exitRank s l
decreasing_by exact exitRank_lt _h

open Classical in
/-- **The strategy (6.4)-(6.5)** (Krishna, p. 92) of bidder `i` with signal `x`: after the history
`s` stay in until the price `u(x, ..., x, x_{k+1}, ..., x_N)`, where `x` stands for all active
bidders and the other arguments are the signals inferred from the exits. -/
noncomputable def englishBid (i : Fin (k + 2)) (x : ℝ) : EnglishStrategy (Fin (k + 2)) :=
  fun s => M.val i fun m => if s.exit m = none then x else M.inferredSignal s m

/-- **Equation (6.4)** (Krishna, p. 92): while all bidders are active, stay in until
`β_N(x) = u(x, x, ..., x)`. -/
theorem equation_6_4 (i : Fin (k + 2)) (x : ℝ) (s : ClockState (Fin (k + 2)))
    (h : ∀ m, s.exit m = none) : M.englishBid i x s = M.u fun _ => x := by
  simp only [englishBid, h, ↓reduceIte]
  exact congrArg M.u (funext fun j => Fin.cases rfl (fun _ => rfl) j)

open Classical in
/-- **Equation (6.5)** (Krishna, p. 92): after some bidders have dropped out, an active bidder with
signal `x` stays in until `u(x, ..., x, x_{k+1}, ..., x_N)`; here the first argument is his own
signal, and among the others, in any order, the active ones are assigned `x`. -/
theorem equation_6_5 (i : Fin (k + 2)) (x : ℝ) (s : ClockState (Fin (k + 2)))
    (h : s.exit i = none) : M.englishBid i x s = M.u (Fin.cons x fun j =>
      if s.exit (i.succAbove j) = none then x else M.inferredSignal s (i.succAbove j)) := by
  refine congrArg M.u (funext fun j => ?_)
  refine Fin.cases ?_ (fun j => rfl) j
  simp [ownFirst, h]

open Classical in
/-- **The inferred signal solves `β_{k+1}(x_{k+1}, p_{k+2}, ..., p_N) = p_{k+1}`** (Krishna, p. 92):
if `y` is a signal at which bidder `l` would have planned to leave at the observed price, given the
signals inferred from earlier exits, and `u` is strictly increasing in the own signal, then `y` is
the inferred signal. In particular such a signal is unique. -/
theorem inferredSignal_eq (hu : M.StrictOwn) (s : ClockState (Fin (k + 2))) (l : Fin (k + 2))
    {p y : ℝ} (hp : s.exit l = some p) (hy : y ∈ closedSupport M.ω)
    (hE : ∀ m, Earlier s m l → M.inferredSignal s m ∈ closedSupport M.ω)
    (h : M.val l (fun m => if Earlier s m l then M.inferredSignal s m else y) = p) :
    M.inferredSignal s l = y := by
  have hmem : ∀ z ∈ closedSupport M.ω, (fun m => if Earlier s m l then M.inferredSignal s m else z)
      ∈ cube (k + 2) M.ω := fun z hz => mem_cube.2 fun m => by
    by_cases hm : Earlier s m l
    · simpa only [hm, ↓reduceIte] using hE m hm
    · simpa only [hm, ↓reduceIte] using hz
  rw [inferredSignal]
  simp only [dite_eq_ite]
  refine IsGreatest.csSup_eq ⟨⟨hy, fun p' hp' => ?_⟩, fun z ⟨hz, hzp⟩ => ?_⟩
  · rw [hp] at hp'
    rw [h, Option.some.inj hp']
  · by_contra hlt
    have hlt := not_le.1 hlt
    have h1 := hzp p hp
    rw [← h] at h1
    refine absurd h1 (not_le.2 ?_)
    have m1 := (ownFirst_mem_cube l).2 (hmem y hy)
    have m2 := (ownFirst_mem_cube l).2 (hmem z hz)
    have hself : ¬ Earlier s l l := not_earlier_self s l
    have e : ∀ z, ownFirst l (fun m => if Earlier s m l then M.inferredSignal s m else z) =
        Fin.cons z (l.removeNth fun m => if Earlier s m l then M.inferredSignal s m else z) :=
      fun z => by unfold ownFirst; simp only [hself, ↓reduceIte]
    unfold val
    rw [e] at m1 m2 ⊢
    rw [e]
    have m3 := cons_mem_cube.2 ⟨hz, (cons_mem_cube.1 m1).2⟩
    refine (hu y z _ hlt m1 m3).trans_le (M.u_mono m3 m2 (Fin.cons_le_cons.2 ⟨le_rfl, fun j => ?_⟩))
    simp only [Fin.removeNth]
    split_ifs
    exacts [le_rfl, hlt.le]

/-! ### Histories on the equilibrium path -/

open Classical in
/-- The profile in which the bidders in `D` have the signal `θ` and the signals of the others are
cut off at `θ`. -/
noncomputable def cutProfile (D : Finset (Fin (k + 2))) (x : Fin (k + 2) → ℝ) (θ : ℝ) :
    Fin (k + 2) → ℝ := fun m => if m ∈ D then θ else min (x m) θ

variable (D : Finset (Fin (k + 2))) in
/-- **Histories that arise if all bidders outside `D` follow (6.4)-(6.5)** at the signals `x` and
nobody in `D` has dropped out: those who have left did so in the order of their signals, at the
prices `u(x_l, ..., x_l, x_m, ...)`. -/
structure OnPath (x : Fin (k + 2) → ℝ) (s : ClockState (Fin (k + 2))) : Prop where
  free : ∀ m ∈ D, s.exit m = none
  exited : ∀ m p, s.exit m = some p → p = M.val m (cutProfile D x (x m))
  order : ∀ m l, s.exit m ≠ none → s.exit l = none → l ∉ D → x m < x l
  price : ∀ l, s.exit l = none → l ∉ D → s.price ≤ M.val l (cutProfile D x (x l))
  last : ∀ m, s.exit m ≠ none →
    ∃ l, s.exit l = some s.price ∧ ∀ j, s.exit j ≠ none → x j ≤ x l

variable {M} {D : Finset (Fin (k + 2))} {x : Fin (k + 2) → ℝ} {s : ClockState (Fin (k + 2))}

theorem cutProfile_mem (hx : x ∈ cube (k + 2) M.ω) {θ : ℝ} (hθ : θ ∈ closedSupport M.ω) :
    cutProfile D x θ ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
  unfold cutProfile
  split_ifs
  exacts [hθ, min_mem_closedSupport (mem_cube.1 hx m) hθ]

theorem cutProfile_self (l : Fin (k + 2)) {θ : ℝ} (h : θ ≤ x l) : cutProfile D x θ l = θ := by
  unfold cutProfile
  split_ifs
  exacts [rfl, min_eq_right h]

/-- The exit prices increase with the signals. -/
theorem val_cutProfile_lt (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {m l : Fin (k + 2)} (h : x m < x l) :
    M.val m (cutProfile D x (x m)) < M.val l (cutProfile D x (x l)) := by
  classical
  rw [M.val_eq_of_eq (l := m) (m := l)
    (by rw [cutProfile_self m le_rfl, cutProfile_self l h.le])]
  have hxl := mem_cube.1 hx l
  set w : Fin (k + 2) → ℝ := fun j => if j ∈ D then x l else x j
  have hw : w ∈ cube (k + 2) M.ω := mem_cube.2 fun j => by
    simp only [w]; split_ifs
    exacts [hxl, mem_cube.1 hx j]
  have e : ∀ θ ≤ x l, cutProfile D x θ = fun j => min (w j) θ := fun θ hθ => by
    funext j
    simp only [cutProfile, w]
    split_ifs
    exacts [(min_eq_right hθ).symm, rfl]
  rw [e _ h.le, e _ le_rfl]
  exact hu.val_lt hw l (mem_cube.1 hx m) hxl h (by simp only [w]; split_ifs <;> exact le_rfl)

theorem val_cutProfile_eq {m l : Fin (k + 2)} (h : x m = x l) :
    M.val m (cutProfile D x (x m)) = M.val l (cutProfile D x (x l)) := by
  rw [← h]
  exact M.val_eq_of_eq (by rw [cutProfile_self m le_rfl, cutProfile_self l h.le])

/-- Later exits belong to higher signals. -/
theorem OnPath.earlier_iff (hs : M.OnPath D x s) (hu : M.StrictTogether)
    (hx : x ∈ cube (k + 2) M.ω) {m l : Fin (k + 2)} (hl : s.exit l ≠ none) :
    Earlier s m l ↔ s.exit m ≠ none ∧ x m < x l := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hl
  constructor
  · rintro ⟨q, p', h1, h2, h3⟩
    refine ⟨by rw [h1]; exact Option.some_ne_none q, ?_⟩
    rw [hs.exited m q h1, hs.exited l p' h2] at h3
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h | h
    · exact h3.ne' (val_cutProfile_eq h)
    · exact lt_asymm h3 (val_cutProfile_lt hu hx h)
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
    refine ⟨q, p, hq, hp, ?_⟩
    rw [hs.exited m q hq, hs.exited l p hp]
    exact val_cutProfile_lt hu hx h2

/-- **The strategies are revealing** (Krishna, p. 92): on the path the inferred signals are the true
ones. -/
theorem OnPath.inferredSignal_eq (hs : M.OnPath D x s) (hu : M.StrictTogether)
    (hx : x ∈ cube (k + 2) M.ω) (l : Fin (k + 2)) (hl : s.exit l ≠ none) :
    M.inferredSignal s l = x l := by
  classical
  induction h : exitRank s l using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    have hxl := mem_cube.1 hx l
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hl
    have hfun : ∀ y, (fun m => if _h : Earlier s m l then M.inferredSignal s m else y) =
        fun m => if s.exit m ≠ none ∧ x m < x l then x m else y := by
      intro y
      funext m
      by_cases hm : Earlier s m l
      · have hm' := (hs.earlier_iff hu hx hl).1 hm
        simp only [hm, hm', ↓reduceDIte, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact ih _ (h ▸ exitRank_lt hm) m hm'.1 rfl
      · have hm' : ¬ (s.exit m ≠ none ∧ x m < x l) := fun h' => hm ((hs.earlier_iff hu hx hl).2 h')
        simp only [hm, hm', ↓reduceDIte, ↓reduceIte]
    -- those who have not left before `l` have at least his signal
    have hge : ∀ m, m ∉ D → ¬ (s.exit m ≠ none ∧ x m < x l) → x l ≤ x m := fun m hmD hm => by
      by_contra hlt
      by_cases hm0 : s.exit m = none
      · exact hlt (hs.order l m hl hm0 hmD).le
      · exact hm ⟨hm0, not_le.1 hlt⟩
    have hD : ∀ m, s.exit m ≠ none → m ∉ D := fun m hm hmD => hm (hs.free m hmD)
    have hcut : (fun m => if s.exit m ≠ none ∧ x m < x l then x m else x l) =
        cutProfile D x (x l) := by
      funext m
      unfold cutProfile
      by_cases hm : s.exit m ≠ none ∧ x m < x l
      · simp only [hm, hD m hm.1, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        exact (min_eq_left hm.2.le).symm
      · by_cases hmD : m ∈ D
        · simp only [hm, hmD, ↓reduceIte]
        · simp only [hm, hmD, ↓reduceIte]
          exact (min_eq_right (hge m hmD hm)).symm
    have hval : M.val l (fun m => if s.exit m ≠ none ∧ x m < x l then x m else x l) = p := by
      rw [hcut, ← hs.exited l p hp]
    rw [inferredSignal]
    simp only [hfun]
    refine IsGreatest.csSup_eq ⟨⟨hxl, fun p' hp' => ?_⟩, fun z ⟨hz, hzp⟩ => ?_⟩
    · rw [hp] at hp'
      rw [hval, Option.some.inj hp']
    · by_contra hlt
      have hlt := not_le.1 hlt
      refine absurd (hzp p hp) (not_le.2 ?_)
      rw [← hval]
      set w : Fin (k + 2) → ℝ := fun m => if s.exit m ≠ none ∧ x m < x l then x m else z
      have hw : w ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
        simp only [w]; split_ifs
        exacts [mem_cube.1 hx m, hz]
      have hwl : w l = z := by simp [w]
      have := hu.val_lt hw l hxl hz hlt hwl.ge
      have e1 : (fun m => min (w m) (x l)) =
          fun m => if s.exit m ≠ none ∧ x m < x l then x m else x l := by
        funext m
        simp only [w]
        split_ifs with hm
        exacts [min_eq_left hm.2.le, min_eq_right hlt.le]
      have e2 : (fun m => min (w m) z) = w := by
        funext m
        simp only [w]
        split_ifs with hm
        exacts [min_eq_left (hm.2.le.trans hlt.le), min_self z]
      rwa [e1, e2] at this

/-- The plan of an active bidder `l` with signal `y` on the path, compared with the exit price at
the lowest signal `θ` among the active bidders. -/
theorem OnPath.bid (hs : M.OnPath D x s) (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {θ y : ℝ} (hθc : θ ∈ closedSupport M.ω) (hy : y ∈ closedSupport M.ω)
    (hθ1 : ∀ m, s.exit m ≠ none → x m < θ) (hθ2 : ∀ m, s.exit m = none → m ∉ D → θ ≤ x m)
    {l : Fin (k + 2)} (hl : s.exit l = none) :
    (y = θ → M.englishBid l y s = M.val l (cutProfile D x θ)) ∧
      (θ < y → M.val l (cutProfile D x θ) < M.englishBid l y s) := by
  classical
  have hb : M.englishBid l y s = M.val l fun m => if s.exit m = none then y else x m := by
    refine congrArg (M.val l) (funext fun m => ?_)
    by_cases hm : s.exit m = none
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]
      exact hs.inferredSignal_eq hu hx m hm
  have hD : ∀ m, s.exit m ≠ none → m ∉ D := fun m hm hmD => hm (hs.free m hmD)
  have hcut : (fun m => if s.exit m = none then θ else x m) = cutProfile D x θ := by
    funext m
    unfold cutProfile
    by_cases hm : s.exit m = none
    · by_cases hmD : m ∈ D
      · simp only [hm, hmD, ↓reduceIte]
      · simp only [hm, hmD, ↓reduceIte]
        exact (min_eq_right (hθ2 m hm hmD)).symm
    · simp only [hm, hD m hm, ↓reduceIte]
      exact (min_eq_left (hθ1 m hm).le).symm
  rw [hb, ← hcut]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  set w : Fin (k + 2) → ℝ := fun m => if s.exit m = none then y else x m
  have hw : w ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
    simp only [w]; split_ifs
    exacts [hy, mem_cube.1 hx m]
  have := hu.val_lt hw l hθc hy h (by simp only [w, hl, ↓reduceIte, le_refl])
  have e1 : (fun m => min (w m) θ) = fun m => if s.exit m = none then θ else x m := by
    funext m
    simp only [w]
    split_ifs with hm
    exacts [min_eq_right h.le, min_eq_left (hθ1 m hm).le]
  have e2 : (fun m => min (w m) y) = w := by
    funext m
    simp only [w]
    split_ifs with hm
    exacts [min_self y, min_eq_left ((hθ1 m hm).trans h).le]
  rwa [e1, e2] at this

/-- **One round on the path**: if `θ` is the lowest signal among the active bidders outside `D`,
then the lowest price at which one of them plans to leave is `q = u(θ, ..., θ, x_{k+1}, ..., x_N)`,
those with the signal `θ` plan to leave at `q` and the others later. If nobody in `D` leaves, the
history stays on the path. -/
theorem OnPath.step (hs : M.OnPath D x s) (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))}
    (hσ : ∀ m, m ∉ D → σ m = M.englishBid m (x m)) {T : Finset (Fin (k + 2))}
    (hT : ∀ m, m ∈ T ↔ s.exit m = none ∧ m ∉ D) (hne : T.Nonempty) :
    ∃ l₀ ∈ T, (∀ l ∈ T, x l₀ ≤ x l) ∧ (∀ m, s.exit m ≠ none → x m < x l₀) ∧
      lowestExit σ s T = M.val l₀ (cutProfile D x (x l₀)) ∧
      (∀ l ∈ T, planned σ s l = lowestExit σ s T ↔ x l = x l₀) ∧
      M.OnPath D x (exitAt σ s T (lowestExit σ s T)) := by
  classical
  obtain ⟨l₀, hl₀, hmin⟩ := T.exists_min_image x hne
  have h0 := (hT l₀).1 hl₀
  have hθ1 : ∀ m, s.exit m ≠ none → x m < x l₀ := fun m hm => hs.order m l₀ hm h0.1 h0.2
  have hθ2 : ∀ m, s.exit m = none → m ∉ D → x l₀ ≤ x m := fun m hm hmD =>
    hmin m ((hT m).2 ⟨hm, hmD⟩)
  have hxc := mem_cube.1 hx
  have hbid : ∀ l ∈ T, (x l = x l₀ → planned σ s l = M.val l₀ (cutProfile D x (x l₀))) ∧
      (x l₀ < x l → M.val l₀ (cutProfile D x (x l₀)) < planned σ s l) := by
    intro l hl
    have hl' := (hT l).1 hl
    obtain ⟨b1, b2⟩ := hs.bid hu hx (hxc l₀) (hxc l) hθ1 hθ2 hl'.1
    have hsym : M.val l (cutProfile D x (x l₀)) = M.val l₀ (cutProfile D x (x l₀)) :=
      M.val_eq_of_eq (by rw [cutProfile_self l (hmin l hl), cutProfile_self l₀ le_rfl])
    rw [hsym] at b1 b2
    unfold planned
    rw [hσ l hl'.2]
    refine ⟨fun h => ?_, fun h => (b2 h).trans_le (le_max_right _ _)⟩
    rw [b1 h]
    exact max_eq_right (hs.price l₀ h0.1 h0.2)
  have hlow : lowestExit σ s T = M.val l₀ (cutProfile D x (x l₀)) := by
    refine lowestExit_eq hl₀ ((hbid l₀ hl₀).1 rfl) fun j hj => ?_
    rcases (hmin j hj).eq_or_lt with h | h
    · exact ((hbid j hj).1 h.symm).ge
    · exact ((hbid j hj).2 h).le
  have hiff : ∀ l ∈ T, planned σ s l = lowestExit σ s T ↔ x l = x l₀ := fun l hl => by
    rw [hlow]
    refine ⟨fun h => ?_, (hbid l hl).1⟩
    by_contra hne'
    exact ((hbid l hl).2 (lt_of_le_of_ne (hmin l hl) (Ne.symm hne'))).ne' h
  refine ⟨l₀, hl₀, hmin, hθ1, hlow, hiff, ?_⟩
  set q := lowestExit σ s T
  have hex : ∀ m, (exitAt σ s T q).exit m = if m ∈ T ∧ planned σ s m = q then some q
      else s.exit m := fun m => by
    by_cases h : m ∈ T ∧ planned σ s m = q
    · simp only [exitAt, h, and_self, ↓reduceIte]
    · simp only [exitAt, h, ↓reduceIte]
  have hnone : ∀ m, (exitAt σ s T q).exit m = none ↔
      s.exit m = none ∧ ¬ (m ∈ T ∧ planned σ s m = q) := fun m => by
    rw [hex]; split_ifs with h
    · simp [h]
    · simp [h]
  have hsome : ∀ m, (exitAt σ s T q).exit m ≠ none → x m ≤ x l₀ := fun m hm => by
    by_cases h : s.exit m = none
    · by_cases h' : m ∈ T ∧ planned σ s m = q
      · exact ((hiff m h'.1).1 h'.2).le
      · exact absurd ((hnone m).2 ⟨h, h'⟩) hm
    · exact (hθ1 m h).le
  have hstay : ∀ l, (exitAt σ s T q).exit l = none → l ∉ D → x l₀ < x l := fun l hl hlD => by
    obtain ⟨h1, h2⟩ := (hnone l).1 hl
    have hlT := (hT l).2 ⟨h1, hlD⟩
    exact lt_of_le_of_ne (hmin l hlT) fun h => h2 ⟨hlT, (hiff l hlT).2 h.symm⟩
  refine ⟨fun m hm => ?_, fun m p hp => ?_, fun m l hm hl hlD => ?_, fun l hl hlD => ?_,
    fun m hm => ⟨l₀, ?_, hsome⟩⟩
  · exact (hnone m).2 ⟨hs.free m hm, fun h => ((hT m).1 h.1).2 hm⟩
  · rw [hex] at hp
    split_ifs at hp with h
    · rw [← Option.some.inj hp, hlow]
      exact (val_cutProfile_eq ((hiff m h.1).1 h.2)).symm
    · exact hs.exited m p hp
  · exact (hsome m hm).trans_lt (hstay l hl hlD)
  · change q ≤ _
    rw [hlow]
    exact (val_cutProfile_lt hu hx (hstay l hl hlD)).le
  · rw [hex]
    have : l₀ ∈ T ∧ planned σ s l₀ = q := ⟨hl₀, (hiff l₀ hl₀).2 rfl⟩
    simp only [this, and_self, ↓reduceIte]
    rfl

/-- The auction starts on the path. -/
theorem onPath_start (D : Finset (Fin (k + 2))) (hx : x ∈ cube (k + 2) M.ω) :
    M.OnPath D x (englishStart (Fin (k + 2))) :=
  ⟨fun _ _ => rfl, fun m p h => absurd h (by simp [englishStart]),
    fun m l h => absurd rfl h, fun l _ _ => M.u_nonneg
      ((ownFirst_mem_cube l).2 (cutProfile_mem hx (mem_cube.1 hx l))),
    fun m h => absurd rfl h⟩

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sealed-bid auctions with interdependent values

Krishna, *Auction Theory*, §6.1-§6.2 (pp. 85-89).

* `sealedBidGame A S v`: the auction `A` as a game of incomplete information in which bidder `i`'s
  value is `v_i(x)`. The private values game of Chapter 2 is the case `v_i(x) = x_i`.
* `SymmetricModel.IsSymmetricEq M A β`: all bidders following `β` is a Bayesian-Nash equilibrium.
  At every signal with positive marginal density the bid `β(x)` is optimal against *all* real bids,
  where a bid below the reserve price means staying out.
* `interim_eq_setIntegral`: the expected profit from a bid `b` against rivals who follow an
  increasing strategy `β` is `∫_{β(y) < b} (v(x, y) - p) dG(y | x)`, where `p` is the price at the
  bids `b` and `β(y)`. This is the formula `Π(b, x)` on pp. 89 and 94.
* `SymmetricModel.expRevenue`: the expected revenue.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **A sealed-bid auction with interdependent values** (Krishna, pp. 85-86) as a game of incomplete
information: bidder `i` knows the signal `x_i`, and the object is worth `v_i(x)` to him. -/
noncomputable def sealedBidGame {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Format ι)
    (S : SignalStructure fun _ : ι => ℝ) (v : ι → (ι → ℝ) → ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ) where
  signals := S
  payoff i b x := A.payoff b i (v i x)

/-- **Private values** (Krishna, p. 86) are the special case `v_i(x) = x_i`. -/
theorem sealedBidGame_private {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Format ι)
    (S : SignalStructure fun _ : ι => ℝ) : sealedBidGame A S (fun i x => x i) = A.game S := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] in
/-- A format in which losers pay nothing and the winner pays an amount that depends on his bid and
the highest competing bid. -/
structure PaysByHighest (A : Format ι) (p : ℝ → ℝ → ℝ) : Prop where
  lose : ∀ b i, A.payLose b i = 0
  win : ∀ b i, A.payWin b i = p (b i) (highestRival b i)

theorem firstPrice_paysByHighest {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    PaysByHighest (firstPrice ι r) fun b _ => b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem secondPrice_paysByHighest {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) :
    PaysByHighest (secondPrice ι r) fun _ y => max r y := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The highest of the others' signals. -/
theorem highestRival_eq_orderStat {k : ℕ} (x : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    highestRival x i = orderStat 1 (i.removeNth x) :=
  (orderStat_comp_equiv (finSuccAboveEquiv i) 1 fun j : {j // j ≠ i} => x j).symm

/-- The highest bid of the others is the bid of the other with the highest signal. -/
theorem highestRival_comp {k : ℕ} {ω : EReal} {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport ω))
    {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω) (i : Fin (k + 2)) :
    highestRival (fun j => β (x j)) i = β (highestRival x i) := by
  obtain ⟨j, hj, he⟩ := exists_highestRival_eq x i
  refine le_antisymm ((highestRival_le_iff _ i _).2 fun l hl => ?_) ?_
  · rw [he]
    exact hβ (mem_cube.1 hx l) (mem_cube.1 hx j) (he ▸ le_highestRival x hl)
  · rw [he]; exact le_highestRival (fun j => β (x j)) hj

theorem highestRival_mem {k : ℕ} {ω : EReal} {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω)
    (i : Fin (k + 2)) : highestRival x i ∈ closedSupport ω := by
  obtain ⟨j, -, he⟩ := exists_highestRival_eq x i
  rw [he]; exact mem_cube.1 hx j

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- The auction `A` in the symmetric model. -/
noncomputable def auction (A : Format (Fin (k + 2))) :
    IncompleteGame (fun _ : Fin (k + 2) => ℝ) (fun _ : Fin (k + 2) => ℝ) :=
  sealedBidGame A M.signals M.val

/-- **Symmetric equilibrium** (Krishna, pp. 88-89): all bidders following `β` is a Bayesian-Nash
equilibrium of the auction `A`. The bid `β(x)` is optimal against all other bids at every signal `x`
with positive marginal density. -/
def IsSymmetricEq (A : Format (Fin (k + 2))) (β : ℝ → ℝ) : Prop :=
  (M.auction A).IsBNEOn (fun _ => M.types) fun _ => β

/-- The expected revenue of the auction `A` when all bidders follow `β`. -/
noncomputable def expRevenue (A : Format (Fin (k + 2))) (β : ℝ → ℝ) : ℝ :=
  ∫ x, A.revenueAt (fun j => β (x j)) ∂M.law

/-- The signals at which the strategy `β` bids less than `b`. -/
def below (β : ℝ → ℝ) (b : ℝ) : Set ℝ := {s | s ∈ closedSupport M.ω ∧ β s < b}

variable {M}

theorem measurableSet_below {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω)) (b : ℝ) :
    MeasurableSet (M.below β b) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
  have h := (ordConnected_closedSupport M.ω).out hx.1 hy.1 hz
  exact ⟨h, (hβ h hy.1 hz.2).trans_lt hy.2⟩

theorem below_eq {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) {z : ℝ}
    (hz : z ∈ closedSupport M.ω) : M.below β (β z) = {s | s ∈ closedSupport M.ω ∧ s < z} := by
  ext s
  exact and_congr_right fun h => hβ.lt_iff_lt h hz

/-- A nondecreasing strategy is measurable with respect to the law of the highest signal. -/
theorem aestronglyMeasurable_highestLaw {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω))
    {t : ℝ} (ht : t ∈ M.types) : AEStronglyMeasurable β (M.highestLaw t) := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := M.highestLaw t)
    (measurableSet_closedSupport M.ω) hβ
  rw [Measure.restrict_eq_self_of_ae_mem ((M.ae_highestLaw ht).mono fun _ h => h.1)] at h
  exact h.aestronglyMeasurable

/-- The payoff of a bid that ties with no other bid. -/
theorem payoff_of_no_tie {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω)) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ cube (k + 2) M.ω) (i : Fin (k + 2)) {b : ℝ} (hb : A.reserve ≤ b)
    (hne : ∀ j, j ≠ i → β (x j) ≠ b) (V : ℝ) :
    A.payoff (Function.update (fun j => β (x j)) i b) i V =
      (M.below β b).indicator (fun s => V - p b (β s)) (highestRival x i) := by
  unfold Format.payoff
  rw [hA.lose, hA.win, highestRival_update, highestRival_comp hβ hx, Function.update_self]
  by_cases h : β (highestRival x i) < b
  · rw [Set.indicator_of_mem (show highestRival x i ∈ M.below β b from
      ⟨highestRival_mem hx i, h⟩), winProb_of_forall_lt (by rwa [Function.update_self])]
    · ring
    · intro j hj
      rw [Function.update_self, Function.update_of_ne hj]
      rw [← highestRival_comp hβ hx] at h
      exact (highestRival_lt_iff _ i b).1 h j hj
  · rw [Set.indicator_of_notMem fun h' => h h'.2]
    obtain ⟨j, hj, he⟩ := exists_highestRival_eq x i
    rw [he] at h
    rw [winProb_of_lt (j := j)]
    · ring
    · rw [Function.update_self, Function.update_of_ne hj]
      exact lt_of_le_of_ne (not_lt.1 h) (hne j hj).symm

/-- A bid below the reserve price yields nothing. -/
theorem payoff_of_lt_reserve {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    (a : Fin (k + 2) → ℝ) (i : Fin (k + 2)) (h : a i < A.reserve) (V : ℝ) :
    A.payoff a i V = 0 := by
  unfold Format.payoff
  rw [hA.lose, winProb_of_lt_reserve h]
  ring

theorem interim_of_lt_reserve {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    (β : Fin (k + 2) → ℝ → ℝ) (i : Fin (k + 2)) (t : ℝ) {b : ℝ} (hb : b < A.reserve) :
    (M.auction A).interim β i t b = 0 := by
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  exact payoff_of_lt_reserve hA _ i (by rwa [Function.update_self]) _

/-- Given a type, no rival makes the bid `b`, if the strategy is strictly increasing. -/
theorem ae_no_tie {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) {t : ℝ} (ht : t ∈ M.types)
    (i : Fin (k + 2)) (b : ℝ) : ∀ᵐ x ∂(M.signals.post i t),
      x ∈ cube (k + 2) M.ω ∧ ∀ j, j ≠ i → β (x j) ≠ b := by
  set N : Set ℝ := {s | s ∈ closedSupport M.ω ∧ β s = b}
  have hN : N.Subsingleton := fun a ha c hc => hβ.injOn ha.1 hc.1 (ha.2.trans hc.2.symm)
  have hP : MeasurableSet {x : Fin (k + 2) → ℝ | ∀ l : Fin (k + 1), x l.succ ∉ N} := by
    have : {x : Fin (k + 2) → ℝ | ∀ l : Fin (k + 1), x l.succ ∉ N} =
        ⋂ l : Fin (k + 1), (fun x : Fin (k + 2) → ℝ => x l.succ) ⁻¹' Nᶜ := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun l => measurable_pi_apply _ hN.measurableSet.compl
  have h1 : ∀ᵐ w ∂(M.belief t), ∀ l : Fin (k + 1),
      (Fin.cons t w : Fin (k + 2) → ℝ) l.succ ∉ N := by
    refine (M.belief_absolutelyContinuous t).ae_le (ae_all_iff.2 fun l => ?_)
    simp only [Fin.cons_succ]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (k + 1) => (volume : Measure ℝ))
      l).ae (measure_eq_zero_iff_ae_notMem.1 (hN.measure_zero volume))
  filter_upwards [M.ae_post ht i hP h1, M.ae_post_mem_cube ht i] with x h hx
  refine ⟨hx, fun j hj he => ?_⟩
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  exact h l ⟨mem_cube.1 hx _, he⟩

/-- **Expected profit** (Krishna, pp. 89 and 94): against rivals who follow the increasing strategy
`β`, a bidder with signal `t` who bids `b` gets
`Π(b, t) = ∫_{β(s) < b} (v(t, s) - p(b, β(s))) dG(s | t)`,
where `p` is the price as a function of his bid and the highest competing bid. The left side is the
interim payoff in the game, an expectation of the ex post payoffs over the others' signals. -/
theorem interim_eq_setIntegral {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) {t : ℝ} (ht : t ∈ M.types) (i : Fin (k + 2)) {b : ℝ}
    (hb : A.reserve ≤ b)
    (hp : IntegrableOn (fun s => p b (β s)) (M.below β b) (M.highestLaw t)) :
    IntegrableOn (fun s => v t s) (M.below β b) (M.highestLaw t) ∧
    (M.auction A).interim (fun _ => β) i t b =
      ∫ s in M.below β b, (v t s - p b (β s)) ∂(M.highestLaw t) := by
  have hS := measurableSet_below hβ.monotoneOn b
  set φ : ℝ → ℝ := (M.below β b).indicator fun _ => 1
  have hφ : AEStronglyMeasurable φ (M.highestLaw t) :=
    (measurable_const.indicator hS).aestronglyMeasurable
  have hint := M.integrable_u_belief ht
  have hvc : ∀ᵐ s ∂(M.highestLaw t), v t s = M.condVal M.u t s :=
    (M.ae_highestLaw ht).mono fun s hs => hv.eq_condVal t s hs.2
  obtain ⟨e1, e2⟩ := M.integral_mul_highest ht M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    hint hφ
  have i1 : Integrable (fun w => φ (orderStat 1 w) * M.u (Fin.cons t w)) (M.belief t) := by
    refine hint.bdd_mul (c := 1)
      ((measurable_const.indicator hS).comp (measurable_orderStat 1)).aestronglyMeasurable
      (.of_forall fun w => ?_)
    simp only [φ, Set.indicator]
    split_ifs <;> simp
  have i1' := e2.1 i1
  have iv : IntegrableOn (fun s => v t s) (M.below β b) (M.highestLaw t) := by
    rw [← integrable_indicator_iff hS]
    refine i1'.congr ?_
    filter_upwards [hvc] with s hs
    by_cases h : s ∈ M.below β b <;> simp [φ, h, hs]
  refine ⟨iv, ?_⟩
  set ψ : ℝ → ℝ := (M.below β b).indicator fun s => p b (β s)
  have iψ : Integrable ψ (M.highestLaw t) := (integrable_indicator_iff hS).2 hp
  have i2 : Integrable (fun w => ψ (orderStat 1 w)) (M.belief t) :=
    (integrable_map_measure iψ.aestronglyMeasurable (measurable_orderStat 1).aemeasurable).1 iψ
  have e3 : ∫ w, ψ (orderStat 1 w) ∂(M.belief t) = ∫ s, ψ s ∂(M.highestLaw t) :=
    (integral_map (measurable_orderStat 1).aemeasurable iψ.aestronglyMeasurable).symm
  have e4 : (M.auction A).interim (fun _ => β) i t b =
      ∫ x, (φ (orderStat 1 (Fin.tail (ownFirst i x))) * M.u (ownFirst i x) -
        ψ (orderStat 1 (Fin.tail (ownFirst i x)))) ∂(M.signals.post i t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_no_tie hβ ht i b] with x hx
    refine (payoff_of_no_tie hA hβ.monotoneOn hx.1 i hb hx.2 (M.val i x)).trans ?_
    rw [highestRival_eq_orderStat, ownFirst, Fin.tail_cons]
    by_cases h : orderStat 1 (i.removeNth x) ∈ M.below β b
    · simp only [φ, ψ, Set.indicator_of_mem h, one_mul]; rfl
    · simp only [φ, ψ, Set.indicator_of_notMem h, zero_mul, sub_zero]
  rw [e4, M.integral_post ht i fun y => φ (orderStat 1 (Fin.tail y)) * M.u y -
    ψ (orderStat 1 (Fin.tail y))]
  simp only [Fin.tail_cons]
  rw [integral_sub i1 i2, e1, e3, ← integral_sub i1' iψ, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [hvc] with s hs
  by_cases h : s ∈ M.below β b
  · simp only [φ, ψ, Set.indicator_of_mem h, one_mul, hs]
  · simp only [φ, ψ, Set.indicator_of_notMem h, zero_mul, sub_zero]

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The English auction with interdependent values: equilibrium

Krishna, *Auction Theory*, §6.3 (pp. 91-94), Proposition 6.2.

* `rivalExit_englishBid`: if the others follow (6.4)-(6.5), a bidder who stays in throughout gets
  the object at the price `u(y₁, y₁, y₂, ..., y_{N-1})`.
* `englishOutcome_englishBid`: if all bidders follow (6.4)-(6.5), the bidder with the highest signal
  wins and pays this price.
* `proposition_6_2_noRegret`: at every profile of signals, no strategy of a bidder, whatever its use
  of the observed exits, does better than (6.4)-(6.5), even if all signals were known.
* `proposition_6_2`: so the strategies form an ex post equilibrium for *every* joint distribution of
  the signals on `[0, ω]^N`. Affiliation and symmetry of the distribution are not needed.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Whatever a bidder does, his profit in the English auction is at most `max(v - p, 0)`, where `p`
is the price at which his last rival drops out if he stays in. -/
theorem englishPayoff_le {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → EnglishStrategy ι)
    (i : ι) (v : ℝ) : englishPayoff σ i v ≤ max (v - rivalExit σ i) 0 := by
  have hi : i ∈ active (englishStart ι) := by rw [active_englishStart]; exact Finset.mem_univ i
  have h := english_price σ (Fintype.card ι) hi (by rw [active_englishStart, Finset.card_univ])
  have hw := englishRun_mem_Icc σ (Fintype.card ι) (englishStart ι) i
  unfold englishPayoff englishOutcome
  rcases h with h | h
  · rw [h, zero_mul]; exact le_max_right _ _
  · rw [h]
    change _ * (v - rivalExit σ i) ≤ _
    rcases le_total (v - rivalExit σ i) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hw.1 h0).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h0 hw.2).trans (le_max_left _ _)

theorem rivalExit_update {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → EnglishStrategy ι)
    (i : ι) (τ : EnglishStrategy ι) : rivalExit (Function.update σ i τ) i = rivalExit σ i :=
  rivalExitRun_update σ i τ _ _

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {x : Fin (k + 2) → ℝ}

theorem mem_active_erase {s : ClockState (Fin (k + 2))} {i m : Fin (k + 2)} :
    m ∈ (active s).erase i ↔ s.exit m = none ∧ m ∉ ({i} : Finset (Fin (k + 2))) := by
  rw [Finset.mem_erase, mem_active, Finset.mem_singleton, and_comm]

theorem cutProfile_highestRival (i : Fin (k + 2)) :
    cutProfile {i} x (highestRival x i) = Function.update x i (highestRival x i) := by
  funext m
  by_cases h : m = i
  · subst h; simp [cutProfile]
  · rw [Function.update_of_ne h]
    simp only [cutProfile, Finset.mem_singleton, h, ↓reduceIte]
    exact min_eq_left (le_highestRival x h)

theorem rivalExitRun_onPath (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))} {i : Fin (k + 2)}
    (hσ : ∀ m, m ≠ i → σ m = M.englishBid m (x m)) (n : ℕ) {s : ClockState (Fin (k + 2))}
    (hs : M.OnPath {i} x s) (hn : ((active s).erase i).card ≤ n) :
    rivalExitRun σ i n s = M.val i (Function.update x i (highestRival x i)) := by
  have hσ' : ∀ m, m ∉ ({i} : Finset (Fin (k + 2))) → σ m = M.englishBid m (x m) := fun m hm =>
    hσ m fun h => hm (Finset.mem_singleton.2 h)
  -- the price after all rivals have left
  have hend : (active s).erase i = ∅ →
      s.price = M.val i (Function.update x i (highestRival x i)) := by
    intro he
    have hall : ∀ m, m ≠ i → s.exit m ≠ none := fun m hm h => by
      have : m ∈ (active s).erase i :=
        mem_active_erase.2 ⟨h, fun h' => hm (Finset.mem_singleton.1 h')⟩
      rw [he] at this
      exact Finset.notMem_empty m this
    obtain ⟨m, hm⟩ := exists_ne i
    obtain ⟨l, hl, hmax⟩ := hs.last m (hall m hm)
    have hli : l ≠ i := fun h => by
      rw [h, hs.free i (Finset.mem_singleton_self i)] at hl
      exact absurd hl.symm (Option.some_ne_none _)
    have hy : highestRival x i = x l := le_antisymm
      ((highestRival_le_iff x i _).2 fun j hj => hmax j (hall j hj)) (le_highestRival x hli)
    rw [hs.exited l _ hl, ← cutProfile_highestRival, hy]
    exact M.val_eq_of_eq (by
      rw [cutProfile_self l le_rfl]
      simp [cutProfile])
  induction n generalizing s with
  | zero =>
    exact hend (Finset.card_eq_zero.1 (by omega))
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · rw [rivalExitRun_of_empty σ i _ hr]; exact hend hr
    · have hne := Finset.nonempty_iff_ne_empty.2 hr
      rw [rivalExitRun]
      simp only [hr, ↓reduceIte]
      obtain ⟨l₀, hl₀, -, -, -, hiff, hs'⟩ := hs.step hu hx hσ' (fun m => mem_active_erase) hne
      have hcard : ((active (exitAt σ s ((active s).erase i)
          (lowestExit σ s ((active s).erase i)))).erase i).card < ((active s).erase i).card := by
        refine Finset.card_lt_card ⟨Finset.erase_subset_erase i fun j hj =>
          (mem_active_exitAt.1 hj).1, fun h => ?_⟩
        exact (mem_active_exitAt.1 (Finset.mem_of_mem_erase (h hl₀))).2
          ⟨hl₀, (hiff l₀ hl₀).2 rfl⟩
      refine ih hs' (by omega) fun he => ?_
      have hall : ∀ m, m ≠ i → (exitAt σ s ((active s).erase i)
          (lowestExit σ s ((active s).erase i))).exit m ≠ none := fun m hm h => by
        have := (mem_active_erase (i := i)).2 ⟨h, fun h' => hm (Finset.mem_singleton.1 h')⟩
        rw [he] at this
        exact Finset.notMem_empty m this
      obtain ⟨m, hm⟩ := exists_ne i
      obtain ⟨l, hl, hmax⟩ := hs'.last m (hall m hm)
      have hli : l ≠ i := fun h => by
        rw [h, hs'.free i (Finset.mem_singleton_self i)] at hl
        exact absurd hl.symm (Option.some_ne_none _)
      have hy : highestRival x i = x l := le_antisymm
        ((highestRival_le_iff x i _).2 fun j hj => hmax j (hall j hj)) (le_highestRival x hli)
      rw [hs'.exited l _ hl, ← cutProfile_highestRival, hy]
      exact M.val_eq_of_eq (by
        rw [cutProfile_self l le_rfl]
        simp [cutProfile])

/-- **The price in the English auction** (Krishna, p. 93): if the others follow (6.4)-(6.5), a
bidder who stays in throughout gets the object at the price `u(y₁, y₁, y₂, ..., y_{N-1})`, that is,
at his value if his own signal were `y₁`, the highest signal of the others. He cannot affect this
price. -/
theorem rivalExit_englishBid (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))} {i : Fin (k + 2)}
    (hσ : ∀ m, m ≠ i → σ m = M.englishBid m (x m)) :
    rivalExit σ i = M.val i (Function.update x i (highestRival x i)) :=
  rivalExitRun_onPath hu hx hσ _ (onPath_start _ hx) ((Finset.card_erase_le).trans
    (by rw [active_englishStart, Finset.card_univ]))

theorem englishRun_wins (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))}
    (hσ : ∀ m, σ m = M.englishBid m (x m)) {i : Fin (k + 2)} (hi : ∀ m, m ≠ i → x m < x i) (n : ℕ)
    {s : ClockState (Fin (k + 2))} (hs : M.OnPath {i} x s) (hn : (active s).card ≤ n) :
    (englishRun σ n s).1 i = 1 := by
  have hia : ∀ {s : ClockState (Fin (k + 2))}, M.OnPath {i} x s → i ∈ active s := fun hs =>
    mem_active.2 (hs.free i (Finset.mem_singleton_self i))
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 ⟨i, hia hs⟩) (by omega)
  | succ n ih =>
    by_cases hr : (active s).erase i = ∅
    · have hcard : (active s).card ≤ 1 := by
        have := Finset.card_erase_of_mem (hia hs)
        rw [hr, Finset.card_empty] at this
        omega
      exact (englishRun_of_card_le_one σ n hcard).1 i (hia hs)
    · have hne := Finset.nonempty_iff_ne_empty.2 hr
      obtain ⟨l₀, hl₀, hmin, hθ1, hlow, hiff, hs'⟩ :=
        hs.step hu hx (fun m _ => hσ m) (fun m => mem_active_erase) hne
      have hl₀i := hi l₀ (Finset.ne_of_mem_erase hl₀)
      have hxc := mem_cube.1 hx
      have hb := (hs.bid hu hx (hxc l₀) (hxc i) hθ1 (fun m hm hmD =>
        hmin m (mem_active_erase.2 ⟨hm, hmD⟩)) (hs.free i (Finset.mem_singleton_self i))).2 hl₀i
      have hlt : lowestExit σ s ((active s).erase i) < planned σ s i := by
        rw [hlow, M.val_eq_of_eq (l := l₀) (m := i)
          (by rw [cutProfile_self l₀ le_rfl, cutProfile_self i hl₀i.le])]
        unfold planned
        rw [hσ i]
        exact hb.trans_le (le_max_right _ _)
      rcases english_round σ n (hia hs) hr with ⟨-, heq⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [heq]
        refine ih hs' ?_
        have := card_active_exitAt_lt (σ := σ) (Finset.erase_subset i (active s)) hne
        omega
      · exact absurd h hlt.ne'
      · exact absurd h (not_le.2 hlt)

theorem englishRun_loses (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    {σ : Fin (k + 2) → EnglishStrategy (Fin (k + 2))}
    (hσ : ∀ m, σ m = M.englishBid m (x m)) {i j : Fin (k + 2)} (hij : x i < x j) (n : ℕ)
    {s : ClockState (Fin (k + 2))} (hs : M.OnPath ∅ x s) : (englishRun σ n s).1 i = 0 := by
  induction n generalizing s with
  | zero => simp [englishRun]
  | succ n ih =>
    by_cases hi : i ∈ active s
    · have hj : j ∈ active s := by
        by_contra hj
        have := hs.order j i (fun h => hj (mem_active.2 h)) (mem_active.1 hi) (Finset.notMem_empty
            i)
        exact lt_asymm this hij
      have hne : i ≠ j := fun h => absurd hij (by rw [h]; exact lt_irrefl _)
      have hcard : 1 < (active s).card := Finset.one_lt_card.2 ⟨i, hi, j, hj, hne⟩
      obtain ⟨l₀, -, -, -, -, hiff, hs'⟩ := hs.step hu hx (fun m _ => hσ m)
        (T := active s) (fun m => by simp [mem_active]) ⟨i, hi⟩
      rw [englishRun_of_some_stay n hcard fun h => hij.ne
        (((hiff i hi).1 (h i hi)).trans ((hiff j hj).1 (h j hj)).symm)]
      exact ih hs'
    · exact englishRun_of_not_active σ _ s hi

/-- The strategies (6.4)-(6.5) of all bidders at the signals `x`. -/
noncomputable def englishProfile (M : SymmetricModel k) (x : Fin (k + 2) → ℝ) :
    Fin (k + 2) → EnglishStrategy (Fin (k + 2)) := fun m => M.englishBid m (x m)

/-- **The outcome of the English auction** (Krishna, p. 93): a bidder whose signal is higher than
the others' gets the object for sure and pays `u(y₁, y₁, y₂, ..., y_{N-1})`; a bidder with a signal
below the highest one does not get it. Whoever has a positive chance to win pays this price. -/
theorem englishOutcome_englishBid (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    (i : Fin (k + 2)) :
    (highestRival x i < x i → (englishOutcome (M.englishProfile x)).1 i = 1) ∧
      (x i < highestRival x i → (englishOutcome (M.englishProfile x)).1 i = 0) ∧
      ((englishOutcome (M.englishProfile x)).1 i ≠ 0 → (englishOutcome (M.englishProfile x)).2 =
        M.val i (Function.update x i (highestRival x i))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact englishRun_wins hu hx (fun _ => rfl) ((highestRival_lt_iff x i _).1 h) _
      (onPath_start _ hx) (by rw [active_englishStart, Finset.card_univ])
  · obtain ⟨j, -, hj⟩ := exists_highestRival_eq x i
    exact englishRun_loses hu hx (fun _ => rfl) (hj ▸ h) _ (onPath_start _ hx)
  · have hi : i ∈ active (englishStart (Fin (k + 2))) := by
      rw [active_englishStart]; exact Finset.mem_univ i
    have := (english_price (M.englishProfile x) (Fintype.card (Fin (k + 2))) hi
      (by rw [active_englishStart, Finset.card_univ])).resolve_left h
    exact this.trans (rivalExit_englishBid hu hx fun _ _ => rfl)

/-- The equilibrium payoff in the English auction is `max(v_i(x) - p, 0)`, where `p` is the price at
which the last rival drops out. -/
theorem englishPayoff_englishBid (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    (i : Fin (k + 2)) : englishPayoff (M.englishProfile x) i (M.val i x) =
      max (M.val i x - M.val i (Function.update x i (highestRival x i))) 0 := by
  obtain ⟨h1, h2, h3⟩ := englishOutcome_englishBid hu hx i
  have hy := highestRival_mem hx i
  have hxi := mem_cube.1 hx i
  have e : ∀ t, ownFirst i (Function.update x i t) = Fin.cons t (i.removeNth x) := fun t => by
    unfold ownFirst
    rw [Function.update_self, Fin.removeNth_update]
  have hself : ownFirst i x = Fin.cons (x i) (i.removeNth x) := rfl
  have hmem : ∀ t ∈ closedSupport M.ω,
      (Fin.cons t (i.removeNth x) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := fun t ht =>
    cons_mem_cube.2 ⟨ht, mem_cube.2 fun j => mem_cube.1 hx _⟩
  unfold englishPayoff
  rcases lt_trichotomy (highestRival x i) (x i) with h | h | h
  · rw [h1 h, h3 (by rw [h1 h]; exact one_ne_zero), one_mul]
    refine (max_eq_left (sub_nonneg.2 ?_)).symm
    unfold val
    rw [e, hself]
    exact M.u_mono (hmem _ hy) (hmem _ hxi) (Fin.cons_le_cons.2 ⟨h.le, le_rfl⟩)
  · rw [h, Function.update_eq_self, sub_self, max_self]
    by_cases h0 : (englishOutcome (M.englishProfile x)).1 i = 0
    · rw [h0, zero_mul]
    · rw [h3 h0, h, Function.update_eq_self, sub_self, mul_zero]
  · rw [h2 h, zero_mul]
    refine (max_eq_right (sub_nonpos.2 ?_)).symm
    unfold val
    rw [e, hself]
    exact M.u_mono (hmem _ hxi) (hmem _ hy) (Fin.cons_le_cons.2 ⟨h.le, le_rfl⟩)

/-- **Proposition 6.2, the no-regret property** (Krishna, p. 93): at every profile of signals in
`[0, ω]^N`, when the others follow (6.4)-(6.5), no strategy `τ` gives bidder `i` a higher payoff
than (6.4)-(6.5). This holds even if he knows all signals. -/
theorem proposition_6_2_noRegret (hu : M.StrictTogether) (hx : x ∈ cube (k + 2) M.ω)
    (i : Fin (k + 2)) (τ : EnglishStrategy (Fin (k + 2))) :
    englishPayoff (Function.update (M.englishProfile x) i τ) i (M.val i x) ≤
      englishPayoff (M.englishProfile x) i (M.val i x) := by
  refine (englishPayoff_le _ i _).trans (le_of_eq ?_)
  rw [englishPayoff_englishBid hu hx i, rivalExit_update,
    rivalExit_englishBid hu hx (σ := M.englishProfile x) fun _ _ => rfl]

/-- **The English auction with interdependent values** as a game of incomplete information. The
signals lie in `[0, ω]` and have the joint distribution and conditional distributions `S`, which can
be arbitrary; strategies map signals to history-dependent exit plans. -/
noncomputable def englishAuction (M : SymmetricModel k)
    (S : SignalStructure fun _ : Fin (k + 2) => closedSupport M.ω) :
    IncompleteGame (fun _ : Fin (k + 2) => EnglishStrategy (Fin (k + 2)))
      (fun _ : Fin (k + 2) => closedSupport M.ω) where
  signals := S
  payoff i σ x := englishPayoff σ i (M.val i fun j => (x j : ℝ))

/-- The equilibrium strategies (6.4)-(6.5) as strategies of the game. -/
noncomputable def englishStrategies (M : SymmetricModel k) :
    Fin (k + 2) → closedSupport M.ω → EnglishStrategy (Fin (k + 2)) := fun i x => M.englishBid i x

theorem coe_mem_cube {ω : EReal} {n : ℕ} (x : Fin n → closedSupport ω) :
    (fun j => (x j : ℝ)) ∈ cube n ω := mem_cube.2 fun j => (x j).2

/-- **Proposition 6.2** (Krishna, p. 93), in the strong form stated after its proof: the strategies
(6.4)-(6.5) form an ex post equilibrium of the English auction, whatever the joint distribution of
the signals. So they are a Bayesian-Nash equilibrium against all history-dependent strategies, and
nobody regrets his play when the signals become known. The values are only required to have finite
conditional expectations given each signal. -/
theorem proposition_6_2 (hu : M.StrictTogether)
    (S : SignalStructure fun _ : Fin (k + 2) => closedSupport M.ω)
    (hS : ∀ i t, Integrable (fun x : Fin (k + 2) → closedSupport M.ω => M.val i fun j => (x j : ℝ))
      (S.post i t)) :
    (M.englishAuction S).IsExPost M.englishStrategies := by
  have hreg : (M.englishAuction S).NoRegret M.englishStrategies := fun i x τ =>
    proposition_6_2_noRegret hu (coe_mem_cube x) i τ
  refine ⟨fun i t τ => ?_, hreg⟩
  have hc : Measurable fun x : Fin (k + 2) → closedSupport M.ω => fun j => (x j : ℝ) :=
    measurable_pi_iff.2 fun j => measurable_subtype_coe.comp (measurable_pi_apply j)
  have hval : Measurable (M.val i) := M.u_meas.comp (measurable_ownFirst i)
  have hr : Measurable fun x : Fin (k + 2) → ℝ =>
      M.val i (Function.update x i (highestRival x i)) := by
    refine hval.comp (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      simp only [highestRival_eq_orderStat]
      exact (measurable_orderStat 1).comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)
    · simp only [Function.update_of_ne hj]
      exact measurable_pi_apply j
  have hpay : ∀ x : Fin (k + 2) → closedSupport M.ω, (M.englishAuction S).payoff i
      (playAt M.englishStrategies x) x = max (M.val i (fun j => (x j : ℝ)) -
        M.val i (Function.update (fun j => (x j : ℝ)) i (highestRival (fun j => (x j : ℝ)) i))) 0 :=
    fun x => englishPayoff_englishBid hu (coe_mem_cube x) i
  have hself := (M.englishAuction S).interim_self M.englishStrategies i t
  rw [hself]
  by_cases hint : Integrable ((M.englishAuction S).devPayoff M.englishStrategies i τ)
      ((M.englishAuction S).post i t)
  · refine integral_mono_ae hint ?_ (.of_forall fun x => hreg i x τ)
    refine (hS i t).mono ?_ (.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have : (fun x => (M.englishAuction S).payoff i (playAt M.englishStrategies x) x) =
          fun x => max (M.val i (fun j => (x j : ℝ)) - M.val i
            (Function.update (fun j => (x j : ℝ)) i (highestRival (fun j => (x j : ℝ)) i))) 0 :=
        funext hpay
      rw [this]
      exact ((hval.comp hc).sub (hr.comp hc)).max measurable_const
    · rw [hpay]
      have h1 : 0 ≤ M.val i fun j => (x j : ℝ) :=
        M.u_nonneg ((ownFirst_mem_cube i).2 (coe_mem_cube x))
      have h2 : 0 ≤ M.val i (Function.update (fun j => (x j : ℝ)) i
          (highestRival (fun j => (x j : ℝ)) i)) := by
        refine M.u_nonneg ((ownFirst_mem_cube i).2 (mem_cube.2 fun j => ?_))
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact highestRival_mem (coe_mem_cube x) j
        · rw [Function.update_of_ne hj]; exact (x j).2
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg h1]
      exact max_le (sub_le_self _ h2) h1
  · rw [IncompleteGame.interim, integral_undef hint]
    refine integral_nonneg fun x => ?_
    simp only [hpay]
    exact le_max_right _ _

/-- The English auction with the signals of the symmetric model. -/
noncomputable def englishModel (M : SymmetricModel k) :
    IncompleteGame (fun _ : Fin (k + 2) => EnglishStrategy (Fin (k + 2)))
      (fun _ : Fin (k + 2) => ℝ) where
  signals := M.signals
  payoff i σ x := englishPayoff σ i (M.val i x)

/-- **Proposition 6.2 for the signals of the symmetric model** (Krishna, p. 93): (6.4)-(6.5) is a
Bayesian-Nash equilibrium of the English auction. For every type the strategy is optimal against all
history-dependent strategies. No regularity of the densities is needed. -/
theorem proposition_6_2_model (hu : M.StrictTogether) :
    M.englishModel.IsBNEOn (fun _ => M.types) M.englishBid := by
  intro i t ht τ
  have hval : Measurable (M.val i) := M.u_meas.comp (measurable_ownFirst i)
  have hr : Measurable fun x : Fin (k + 2) → ℝ =>
      M.val i (Function.update x i (highestRival x i)) := by
    refine hval.comp (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      simp only [highestRival_eq_orderStat]
      exact (measurable_orderStat 1).comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)
    · simp only [Function.update_of_ne hj]
      exact measurable_pi_apply j
  have hcube := M.ae_post_mem_cube ht i
  have hpay : ∀ᵐ x ∂(M.signals.post i t), M.englishModel.payoff i (playAt M.englishBid x) x =
      max (M.val i x - M.val i (Function.update x i (highestRival x i))) 0 :=
    hcube.mono fun x hx => englishPayoff_englishBid hu hx i
  have hVi : Integrable (M.val i) (M.signals.post i t) :=
    (M.integrable_post_iff ht i M.u).2 (M.integrable_u_belief ht)
  have hself := M.englishModel.interim_self M.englishBid i t
  have hnn : 0 ≤ ∫ x, M.englishModel.payoff i (playAt M.englishBid x) x ∂(M.signals.post i t) :=
    integral_nonneg_of_ae (hpay.mono fun x hx => by
      simp only [hx]; exact le_max_right _ _)
  refine le_of_le_of_eq ?_ hself.symm
  by_cases hint : Integrable (M.englishModel.devPayoff M.englishBid i τ) (M.signals.post i t)
  · refine integral_mono_ae hint ?_ (hcube.mono fun x hx => proposition_6_2_noRegret hu hx i τ)
    refine Integrable.congr ?_ (hpay.mono fun x hx => hx.symm)
    refine hVi.mono ((hval.sub hr).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [hcube] with x hx
    have h1 : 0 ≤ M.val i x := M.u_nonneg ((ownFirst_mem_cube i).2 hx)
    have h2 : 0 ≤ M.val i (Function.update x i (highestRival x i)) := by
      refine M.u_nonneg ((ownFirst_mem_cube i).2 (mem_cube.2 fun j => ?_))
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact highestRival_mem hx j
      · rw [Function.update_of_ne hj]; exact mem_cube.1 hx j
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg h1]
    exact max_le (sub_le_self _ h2) h1
  · exact (integral_undef hint).trans_le hnn

/-! ### Relation to the second-price auction -/

/-- **Two bidders** (Krishna, pp. 91-93): the English auction is over when the first bidder drops
out, so strategies matter only through the planned exits at the start, and the payoffs are those of
the second-price auction with these plans as bids, whatever the object is worth. The equilibrium
plan is `u(x, x) = v(x, x)`, the equilibrium bid in the second-price auction. -/
theorem english_two_bidders (M : SymmetricModel 0) :
    (∀ (σ : Fin 2 → EnglishStrategy (Fin 2)) (i : Fin 2) (V : ℝ), englishPayoff σ i V =
      (secondPrice (Fin 2) 0).payoff (fun j => max 0 (σ j (englishStart (Fin 2)))) i V) ∧
    ∀ i x, M.englishBid i x (englishStart (Fin 2)) = M.u (Fin.cons x fun _ => x) := by
  refine ⟨fun σ i V => ?_, fun i x => ?_⟩
  · have h1 : englishOutcome σ = englishOutcome fun j _ => max 0 (σ j (englishStart (Fin 2))) :=
      englishOutcome_two (by simp) fun j => by simp [planned, englishStart]
    rw [← (claim_1_d (b := fun j => max 0 (σ j (englishStart (Fin 2))))
      (fun j => le_max_left _ _) i).2.2 V, englishPayoff, h1, englishPayoff]
  · rw [equation_6_4 M i x _ fun _ => rfl]
    exact congrArg M.u (funext fun j => Fin.cases rfl (fun _ => rfl) j)

/-- **Private values** (Krishna, pp. 91 and 98): if `v_i(x) = x_i`, the strategy (6.4)-(6.5) is to
stay in until the price reaches one's value, after every history. -/
theorem englishBid_private (hu : ∀ x : Fin (k + 2) → ℝ, M.u x = x 0) (i : Fin (k + 2)) (x : ℝ)
    (s : ClockState (Fin (k + 2))) (h : s.exit i = none) : M.englishBid i x s = x := by
  rw [equation_6_5 M i x s h, hu, Fin.cons_zero]

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Reverse hazard rates of the highest signal of the others

Krishna, *Auction Theory*, equation (6.1) and §6.4 (pp. 87 and 94-95).

`g(· | t)` and `G(· | t)` are the density and the distribution function of `Y₁` given `X₁ = t`.

* `equation_6_1_le`, `equation_6_1_ge`: the reverse hazard rate `g(y | t) / G(y | t)` is
  nondecreasing in `t`, in the form in which it is used, at `y = u` against `t = u`.
* `FirstPriceRegular`: the regularity conditions for the first-price auction.
* `hazard_not_integrable`: the integral of `g(t | t) / G(t | t)` over `(0, x]` diverges. This is
  what makes `L(· | x)` a distribution function. The proof does not use `g(· | 0)`, which may not
  exist. With `R(t)` the probability that all signals are at most `t`, affiliation and symmetry give
  `R(t) ≤ N ∫₀ᵗ R(u) g(u | u) / G(u | u) du`, so the integral over `(0, t]` is at least `1 / N` for
  every `t > 0`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Integrals over vectors with coordinates below `b`, first coordinate first. -/
theorem lintegral_Iic_cons {n : ℕ} {K : (Fin (n + 1) → ℝ) → ENNReal} (hK : Measurable K) (b : ℝ) :
    ∫⁻ w in Set.Iic (fun _ => b), K w =
      ∫⁻ s in Set.Iic b, ∫⁻ z in Set.Iic (fun _ : Fin n => b), K (Fin.cons s z) := by
  have mp : MeasurePreserving (fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hKc : Measurable fun q : ℝ × (Fin n → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons n)
  have hB : MeasurableSet (Set.Iic b ×ˢ Set.Iic fun _ : Fin n => b) :=
    measurableSet_Iic.prod measurableSet_Iic
  have e := mp.setLIntegral_comp_preimage hB hKc
  simp only [Fin.cons_self_tail] at e
  have hs : (fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y)) ⁻¹'
      (Set.Iic b ×ˢ Set.Iic fun _ : Fin n => b) = Set.Iic fun _ => b := by
    ext y
    simp [Pi.le_def, Fin.forall_fin_succ, Fin.tail]
  rw [hs] at e
  rw [e, Measure.volume_eq_prod, setLIntegral_prod _ hKc.aemeasurable]

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- The density `f` with values in `[0, ∞]`. -/
noncomputable def fE (x : Fin (k + 2) → ℝ) : ENNReal := ENNReal.ofReal (M.f x)

theorem measurable_fE : Measurable M.fE := M.f_meas.ennreal_ofReal

/-- `pairMass` with values in `[0, ∞]`. -/
noncomputable def pairE (t s : ℝ) : ENNReal :=
  ∫⁻ z in Set.Iic (fun _ : Fin k => s), M.fE (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))

theorem measurable_pairE (t : ℝ) : Measurable (M.pairE t) := measurable_iIc_block M.measurable_fE t

theorem pairMass_eq_toReal (t s : ℝ) : M.pairMass t s = (M.pairE t s).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => M.f_nonneg _)
    (M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable

theorem finiteAt_iff {t s : ℝ} : M.FiniteAt t s ↔ M.pairE t s ≠ ⊤ := by
  exact (lintegral_ofReal_ne_top_iff_integrable
    (M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable
    (.of_forall fun _ => M.f_nonneg _)).symm

theorem measurable_cons_fE (t : ℝ) :
    Measurable fun w : Fin (k + 1) → ℝ => M.fE (Fin.cons t w) :=
  (M.measurable_cons_f t).ennreal_ofReal

/-- `(X₁, Y₁)` is affiliated. -/
theorem pairE_mul_le (a b c d : ℝ) :
    M.pairE a b * M.pairE c d ≤ M.pairE (a ⊔ c) (b ⊔ d) * M.pairE (a ⊓ c) (b ⊓ d) := by
  have hm : ∀ t s : ℝ, Measurable ((Set.Iic fun _ : Fin k => s).indicator fun z : Fin k → ℝ =>
      M.fE (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) := fun t s =>
    (M.measurable_fE.comp (measurable_cons_cons t s)).indicator measurableSet_Iic
  simp only [pairE, ← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
  refine affiliatedLaw_volume_pi (Fin k) _ _ _ _ (hm a b) (hm c d) (hm _ _) (hm _ _) fun z z' => ?_
  by_cases hz : z ∈ Set.Iic fun _ : Fin k => b
  · by_cases hz' : z' ∈ Set.Iic fun _ : Fin k => d
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', Set.indicator_of_mem,
        Set.indicator_of_mem]
      · unfold fE
        rw [← ENNReal.ofReal_mul (M.f_nonneg _), ← ENNReal.ofReal_mul (M.f_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((M.f_aff _ _).trans (le_of_eq ?_))
        congr 2 <;> funext i <;> refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
          simp
      · exact fun i => inf_le_inf (hz i) (hz' i)
      · exact fun i => sup_le_sup (hz i) (hz' i)
    · simp [Set.indicator_of_notMem hz']
  · simp [Set.indicator_of_notMem hz]

/-- The mass of `{Y₁ ≤ z}` at `X₁ = t`, up to the factor `N - 1`. -/
noncomputable def cumE (t z : ℝ) : ENNReal := ∫⁻ s in Set.Iic z, M.pairE t s

theorem lintegral_pairE (t : ℝ) :
    (k + 1) * ∫⁻ s, M.pairE t s = ∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w) :=
  (lintegral_fold_first (M.measurable_cons_fE t) fun σ w => by
    unfold fE; rw [M.f_symm.fin_cons]).symm

variable {M}

theorem lintegral_pairE_ne_top {t : ℝ} (ht : t ∈ M.types) : ∫⁻ s, M.pairE t s ≠ ⊤ := by
  have h := M.lintegral_pairE t
  have h2 : ∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w) ≠ ⊤ :=
    (M.integrable_cons_f ht).lintegral_lt_top.ne
  intro hn
  rw [hn, ENNReal.mul_top (by positivity)] at h
  exact h2 h.symm

theorem ae_pairE_ne_top {t : ℝ} (ht : t ∈ M.types) : ∀ᵐ s, M.pairE t s ≠ ⊤ :=
  (ae_lt_top (M.measurable_pairE t) (lintegral_pairE_ne_top ht)).mono fun _ h => h.ne

theorem cumE_ne_top {t : ℝ} (ht : t ∈ M.types) (z : ℝ) : M.cumE t z ≠ ⊤ :=
  ne_top_of_le_ne_top (lintegral_pairE_ne_top ht) (setLIntegral_le_lintegral _ _)

/-- For a type, `pairMass` has a finite integral. -/
theorem integrable_pairMass {t : ℝ} (ht : t ∈ M.types) : Integrable (M.pairMass t) := by
  have : M.pairMass t = fun s => (M.pairE t s).toReal := funext fun s => M.pairMass_eq_toReal t s
  rw [this]
  exact integrable_toReal_of_lintegral_ne_top (M.measurable_pairE t).aemeasurable
    (lintegral_pairE_ne_top ht)

theorem setIntegral_pairMass {t : ℝ} (ht : t ∈ M.types) (z : ℝ) :
    ∫ s in Set.Iic z, M.pairMass t s = (M.cumE t z).toReal := by
  simp only [pairMass_eq_toReal]
  exact integral_toReal (M.measurable_pairE t).aemeasurable
    (ae_restrict_of_ae ((ae_pairE_ne_top ht).mono fun _ h => lt_top_iff_ne_top.2 h))

/-! ### The density and the distribution function of `Y₁` -/

/-- **`g(y | t)`**: the conditional density of `Y₁` given `X₁ = t` (Krishna, p. 88). -/
noncomputable def highestDensity (M : SymmetricModel k) (t y : ℝ) : ℝ :=
  (k + 1) * M.pairMass t y / M.marg t

/-- **`G(y | t)`**: the conditional distribution function of `Y₁` given `X₁ = t`. -/
noncomputable def highestCdf (M : SymmetricModel k) (t y : ℝ) : ℝ :=
  (M.highestLaw t).real (Set.Iic y)

theorem measurable_highestDensity (M : SymmetricModel k) (t : ℝ) :
    Measurable (M.highestDensity t) := ((M.measurable_pairMass t).const_mul _).div_const _

theorem highestDensity_nonneg {t : ℝ} (ht : t ∈ M.types) (y : ℝ) : 0 ≤ M.highestDensity t y :=
  div_nonneg (mul_nonneg (by positivity) (M.pairMass_nonneg t y)) (le_of_lt ht)

theorem integrable_highestDensity {t : ℝ} (ht : t ∈ M.types) : Integrable (M.highestDensity t) :=
  ((integrable_pairMass ht).const_mul _).div_const _

/-- `G(· | t)` has the density `g(· | t)`. -/
theorem highestLaw_eq_density {t : ℝ} (ht : t ∈ M.types) : M.highestLaw t =
    volume.withDensity fun s => ENNReal.ofReal (M.highestDensity t s) := M.highestLaw_eq ht

/-- Integrals against `G(· | t)` as integrals with the density. -/
theorem setIntegral_highestLaw {t : ℝ} (ht : t ∈ M.types) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ℝ → ℝ) : ∫ s in S, h s ∂(M.highestLaw t) = ∫ s in S, h s * M.highestDensity t s := by
  rw [highestLaw_eq_density ht, restrict_withDensity hS]
  exact integral_withDensity_ofReal_eq (M.measurable_highestDensity t)
    (highestDensity_nonneg ht) _

theorem integrableOn_highestLaw_iff {t : ℝ} (ht : t ∈ M.types) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ℝ → ℝ) : IntegrableOn h S (M.highestLaw t) ↔
      IntegrableOn (fun s => h s * M.highestDensity t s) S := by
  rw [IntegrableOn, highestLaw_eq_density ht, restrict_withDensity hS,
    integrable_withDensity_iff_integrable_smul₀'
      (integrable_highestDensity ht).1.aemeasurable.ennreal_ofReal.restrict
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun s => ?_)
  simp only [ENNReal.toReal_ofReal (highestDensity_nonneg ht s), smul_eq_mul]
  ring

theorem highestCdf_eq_integral {t : ℝ} (ht : t ∈ M.types) (y : ℝ) :
    M.highestCdf t y = ∫ s in Set.Iic y, M.highestDensity t s := by
  have h := setIntegral_highestLaw ht (measurableSet_Iic (a := y)) fun _ => 1
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

theorem highestCdf_eq {t : ℝ} (ht : t ∈ M.types) (y : ℝ) :
    M.highestCdf t y = (k + 1) * (M.cumE t y).toReal / M.marg t := by
  rw [highestCdf_eq_integral ht, ← setIntegral_pairMass ht]
  simp only [highestDensity]
  rw [integral_div, integral_const_mul]

theorem highestCdf_nonneg (t y : ℝ) : 0 ≤ M.highestCdf t y := measureReal_nonneg

theorem highestCdf_mono {t : ℝ} (ht : t ∈ M.types) : Monotone (M.highestCdf t) := fun _ _ h => by
  have := M.isProbabilityMeasure_highestLaw ht
  exact measureReal_mono (Set.Iic_subset_Iic.2 h)

/-- No mass below zero. -/
theorem highestCdf_of_nonpos {t : ℝ} (ht : t ∈ M.types) {y : ℝ} (hy : y ≤ 0) :
    M.highestCdf t y = 0 := by
  have : M.highestLaw t (Set.Iic y) = 0 := by
    refine measure_mono_null (t := {s | ¬ s ∈ closedSupport M.ω} ∪ {0}) (fun s hs => ?_)
      (measure_union_null ?_ (M.highestLaw_absolutelyContinuous t (measure_singleton 0)))
    · by_cases h : s ∈ closedSupport M.ω
      · exact Or.inr (le_antisymm (le_trans hs hy) h.1)
      · exact Or.inl h
    · exact ae_iff.1 ((M.ae_highestLaw ht).mono fun _ h => h.1)
  rw [highestCdf, measureReal_def, this, ENNReal.toReal_zero]

/-! ### Affiliation: equation (6.1) -/

theorem pairE_mul_cumE_le {x u : ℝ} (h : x ≤ u) :
    M.pairE x u * M.cumE u u ≤ M.pairE u u * M.cumE x u := by
  unfold cumE
  rw [← lintegral_const_mul _ (M.measurable_pairE u), ← lintegral_const_mul _ (M.measurable_pairE
      x)]
  refine setLIntegral_mono ((M.measurable_pairE x).const_mul _) fun s hs => ?_
  have := M.pairE_mul_le x u u s
  rwa [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 hs, inf_eq_right.2 hs] at this

theorem cumE_mul_pairE_le {x u : ℝ} (h : u ≤ x) :
    M.pairE u u * M.cumE x u ≤ M.pairE x u * M.cumE u u := by
  unfold cumE
  rw [← lintegral_const_mul _ (M.measurable_pairE u), ← lintegral_const_mul _ (M.measurable_pairE
      x)]
  refine setLIntegral_mono ((M.measurable_pairE u).const_mul _) fun s hs => ?_
  have := M.pairE_mul_le u u x s
  rwa [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 hs, inf_eq_right.2 hs] at this

/-- **Equation (6.1)** (Krishna, p. 87): for `x ≤ u` the reverse hazard rate of `G(· | x)` at `u` is
at most that of `G(· | u)`: `g(u | x) G(u | u) ≤ g(u | u) G(u | x)`. -/
theorem equation_6_1_le {x u : ℝ} (hx : x ∈ M.types) (hu : u ∈ M.types) (hf : M.FiniteAt u u)
    (h : x ≤ u) : M.highestDensity x u * M.highestCdf u u ≤
      M.highestDensity u u * M.highestCdf x u := by
  rw [highestCdf_eq hx, highestCdf_eq hu, highestDensity, highestDensity, pairMass_eq_toReal,
    pairMass_eq_toReal]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (M.finiteAt_iff.1 hf) (cumE_ne_top hx u)) (pairE_mul_cumE_le h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h1
  have hm : 0 < M.marg x := hx
  have hm' : 0 < M.marg u := hu
  calc _ = (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE x u).toReal * (M.cumE u u).toReal) := by field_simp
    _ ≤ (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE u u).toReal * (M.cumE x u).toReal) := by gcongr
    _ = _ := by field_simp

/-- **Equation (6.1)** (Krishna, p. 87) for `u ≤ x`: `g(u | u) G(u | x) ≤ g(u | x) G(u | u)`. The
joint density of `(X₁, Y₁)` at `(x, u)` has to be finite, which holds for almost every `u`. -/
theorem equation_6_1_ge {x u : ℝ} (hx : x ∈ M.types) (hu : u ∈ M.types) (hf : M.FiniteAt x u)
    (h : u ≤ x) : M.highestDensity u u * M.highestCdf x u ≤
      M.highestDensity x u * M.highestCdf u u := by
  rw [highestCdf_eq hx, highestCdf_eq hu, highestDensity, highestDensity, pairMass_eq_toReal,
    pairMass_eq_toReal]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (M.finiteAt_iff.1 hf) (cumE_ne_top hu u)) (cumE_mul_pairE_le h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h1
  have hm : 0 < M.marg x := hx
  have hm' : 0 < M.marg u := hu
  calc _ = (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE u u).toReal * (M.cumE x u).toReal) := by field_simp
    _ ≤ (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE x u).toReal * (M.cumE u u).toReal) := by gcongr
    _ = _ := by field_simp

/-! ### The hazard rate on the diagonal -/

/-- **`g(t | t) / G(t | t)`**, the rate in the differential equation (6.6). -/
noncomputable def hazard (M : SymmetricModel k) (t : ℝ) : ℝ :=
  M.highestDensity t t / M.highestCdf t t

/-- **Regularity for the first-price auction.** On the interior `(0, ω)` the marginal density and
`G(t | t)` are positive, the joint density of `(X₁, Y₁)` is finite on the diagonal, and
`g(t | t) / G(t | t)` is integrable on every interval `[a, b]` with `0 < a ≤ b` whose right endpoint
`b` is a type, that is, has a positive marginal density. The book takes these for granted by writing
`L(y | x) = exp (-∫ g(t | t) / G(t | t) dt)`. At `b = ω` nothing is required if the marginal density
vanishes there, as in Problem 6.1, where the integral up to `ω` is infinite. -/
structure FirstPriceRegular (M : SymmetricModel k) : Prop where
  types : ∀ t ∈ openSupport M.ω, t ∈ M.types
  cdf_pos : ∀ t ∈ openSupport M.ω, 0 < M.highestCdf t t
  finite : ∀ t ∈ openSupport M.ω, M.FiniteAt t t
  hazard_int : ∀ a b, 0 < a → a ≤ b → b ∈ M.types → IntervalIntegrable M.hazard volume a b

theorem hazard_nonneg_of_types {t : ℝ} (ht : t ∈ M.types) : 0 ≤ M.hazard t :=
  div_nonneg (highestDensity_nonneg ht t) (highestCdf_nonneg t t)

theorem ofReal_hazard {t : ℝ} (ht : t ∈ M.types) (hf : M.FiniteAt t t)
    (hG : 0 < M.highestCdf t t) :
    M.cumE t t ≠ 0 ∧ ENNReal.ofReal (M.hazard t) = M.pairE t t / M.cumE t t := by
  have hm : 0 < M.marg t := ht
  have h0 : 0 < (M.cumE t t).toReal := by
    refine (ENNReal.toReal_nonneg).lt_of_ne fun h => hG.ne' ?_
    rw [highestCdf_eq ht, ← h]; simp
  refine ⟨fun h => by simp [h] at h0, ?_⟩
  have : M.hazard t = (M.pairE t t).toReal / (M.cumE t t).toReal := by
    rw [hazard, highestCdf_eq ht, highestDensity, pairMass_eq_toReal]
    have : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_toReal (M.finiteAt_iff.1 hf),
    ENNReal.ofReal_toReal (cumE_ne_top ht t)]

/-- The probability that all signals are at most `t`. -/
noncomputable def allBelow (M : SymmetricModel k) (t : ℝ) : ENNReal :=
  ∫⁻ x in Set.Iic (fun _ : Fin (k + 2) => t), M.fE x

/-- The density of `X₁ = u` with all other signals below `u`. -/
noncomputable def firstHighest (M : SymmetricModel k) (u : ℝ) : ENNReal :=
  ∫⁻ w in Set.Iic (fun _ : Fin (k + 1) => u), M.fE (Fin.cons u w)

theorem allBelow_eq (t : ℝ) :
    M.allBelow t = (k + 2) * ∫⁻ u in Set.Iic t, M.firstHighest u := by
  have hS : MeasurableSet (Set.Iic fun _ : Fin (k + 2) => t) := measurableSet_Iic
  rw [allBelow, ← lintegral_indicator hS, lintegral_fold_first (M.measurable_fE.indicator hS),
    ← lintegral_indicator measurableSet_Iic]
  · congr 1
    · push_cast; ring
    · refine lintegral_congr fun s => ?_
      by_cases hs : s ≤ t
      · rw [Set.indicator_of_mem (show s ∈ Set.Iic t from hs)]
        refine setLIntegral_congr_fun measurableSet_Iic fun z hz => ?_
        exact Set.indicator_of_mem (s := Set.Iic fun _ : Fin (k + 2) => t)
          (fun i => Fin.cases (by simpa using hs) (fun l => by simpa using (hz l).trans hs) i) _
      · rw [Set.indicator_of_notMem (show s ∉ Set.Iic t from hs)]
        refine (setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iic fun z _ => ?_).trans
          (by simp)
        exact Set.indicator_of_notMem (s := Set.Iic fun _ : Fin (k + 2) => t)
          (fun h => hs (by simpa using h 0)) _
  · intro σ w
    have : (w ∘ σ ∈ Set.Iic fun _ : Fin (k + 2) => t) ↔ w ∈ Set.Iic fun _ : Fin (k + 2) => t :=
      ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
    have hf : M.fE (w ∘ σ) = M.fE w := congrArg ENNReal.ofReal (M.f_symm σ w)
    by_cases h : w ∈ Set.Iic fun _ : Fin (k + 2) => t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h), hf]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (this.1 h')]

theorem firstHighest_eq (u : ℝ) : M.firstHighest u = ∫⁻ y in Set.Iic u, M.pairE y u := by
  rw [firstHighest, lintegral_Iic_cons (M.measurable_cons_fE _)]
  refine lintegral_congr fun y => lintegral_congr fun z => ?_
  refine congrArg ENNReal.ofReal ?_
  rw [← M.f_symm (Equiv.swap 0 1)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [Equiv.swap_apply_left]; rfl
  · change (Fin.cons u (Fin.cons y z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) (Equiv.swap 0 1 1) = _
    rw [Equiv.swap_apply_right]; rfl
  · have h : i.succ.succ ≠ (1 : Fin (k + 2)) :=
      fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
    rfl

theorem cumE_le (t u : ℝ) :
    M.cumE t u ≤ ∫⁻ w in Set.Iic (fun _ : Fin (k + 1) => u), M.fE (Fin.cons t w) := by
  rw [lintegral_Iic_cons (M.measurable_cons_fE _)]
  refine setLIntegral_mono' measurableSet_Iic fun s hs => ?_
  exact lintegral_mono_set (Set.Iic_subset_Iic.2 fun _ => hs)

theorem firstHighest_le {u : ℝ} (hu : u ∈ M.types) (hf : M.FiniteAt u u)
    (hG : 0 < M.highestCdf u u) :
    M.firstHighest u ≤ ENNReal.ofReal (M.hazard u) * M.allBelow u := by
  obtain ⟨h0, h1⟩ := ofReal_hazard hu hf hG
  have hm : Measurable fun y => ∫⁻ w in Set.Iic (fun _ : Fin (k + 1) => u), M.fE (Fin.cons y w) :=
    (M.measurable_fE.comp (measurable_fin_cons (k + 1))).lintegral_prod_right'
  have key : M.firstHighest u * M.cumE u u ≤ M.pairE u u * M.allBelow u := by
    rw [firstHighest_eq, allBelow, lintegral_Iic_cons M.measurable_fE, ← lintegral_const_mul _ hm]
    refine (lintegral_mul_const_le _ _).trans ?_
    refine setLIntegral_mono' measurableSet_Iic fun y hy => ?_
    exact (pairE_mul_cumE_le hy).trans (mul_le_mul' le_rfl (cumE_le y u))
  rw [h1, ENNReal.mul_comm_div, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (cumE_ne_top hu u))]
  exact key

/-- `g(t | t) / G(t | t)` is positive on `(0, ω)`. -/
theorem FirstPriceRegular.hazard_pos (hR : M.FirstPriceRegular) {t : ℝ}
    (ht : t ∈ openSupport M.ω) : 0 < M.hazard t := by
  have h1 := firstHighest_le (hR.types t ht) (hR.finite t ht) (hR.cdf_pos t ht)
  have h2 := (ofReal_hazard (hR.types t ht) (hR.finite t ht) (hR.cdf_pos t ht)).1
  refine (hazard_nonneg_of_types (hR.types t ht)).lt_of_ne fun h => h2 ?_
  rw [← h, ENNReal.ofReal_zero, zero_mul] at h1
  exact le_antisymm ((cumE_le t t).trans h1) bot_le

/-- The regularity conditions imply that the joint density of `(X₁, Y₁)` is positive on the
diagonal. -/
theorem FirstPriceRegular.hasPosDiag (hR : M.FirstPriceRegular) : M.HasPosDiag := by
  intro t ht
  refine (M.pairMass_nonneg t t).lt_of_ne fun h => (hR.hazard_pos ht).ne' ?_
  rw [hazard, highestDensity, ← h]; simp

theorem allBelow_pos (hR : M.FirstPriceRegular) {t : ℝ} (ht : t ∈ openSupport M.ω) :
    0 < M.allBelow t := by
  rw [allBelow_eq]
  refine ENNReal.mul_pos (by positivity) ?_
  have hm : Measurable M.firstHighest := by
    have hc : Measurable fun q : ℝ × (Fin (k + 1) → ℝ) => M.fE (Fin.cons q.1 q.2) :=
      M.measurable_fE.comp (measurable_fin_cons (k + 1))
    have hB : MeasurableSet {q : ℝ × (Fin (k + 1) → ℝ) | ∀ l, q.2 l ≤ q.1} := by
      have : {q : ℝ × (Fin (k + 1) → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by
        ext q; simp
      rw [this]
      exact MeasurableSet.iInter fun l =>
        measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
    have : M.firstHighest = fun s => ∫⁻ z, {q : ℝ × (Fin (k + 1) → ℝ) | ∀ l, q.2 l ≤ q.1}.indicator
        (fun q => M.fE (Fin.cons q.1 q.2)) (s, z) := by
      funext s
      rw [firstHighest, ← lintegral_indicator measurableSet_Iic]
      rfl
    rw [this]
    exact (hc.indicator hB).lintegral_prod_right'
  refine ((setLIntegral_pos_iff hm).2 ?_).ne'
  refine lt_of_lt_of_le (?_ : (0 : ENNReal) < volume (Set.Ioo 0 t)) (measure_mono fun u hu => ?_)
  · rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.2 ht.1
  · have hu' : u ∈ openSupport M.ω := ⟨hu.1, lt_trans (by exact_mod_cast hu.2) ht.2⟩
    refine ⟨fun h => ?_, hu.2.le⟩
    refine (ofReal_hazard (hR.types u hu') (hR.finite u hu') (hR.cdf_pos u hu')).1 ?_
    exact le_antisymm ((cumE_le u u).trans h.le) bot_le

/-- **Lower bound for the integrated hazard rate**: `∫₀ᵗ g(u | u) / G(u | u) du ≥ 1 / N` for every
`0 < t < ω`. -/
theorem one_le_lintegral_hazard (hR : M.FirstPriceRegular) {t : ℝ} (ht : t ∈ openSupport M.ω) :
    1 ≤ (k + 2) * ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (M.hazard u) := by
  have hR0 := allBelow_pos hR ht
  have hRt : M.allBelow t ≠ ⊤ := ne_top_of_le_ne_top
    (integrable_of_integral_eq_one M.f_one).lintegral_lt_top.ne (setLIntegral_le_lintegral _ _)
  have h0 : ∀ u < 0, M.firstHighest u = 0 := fun u hu => by
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    refine ENNReal.ofReal_eq_zero.2 (le_of_eq (M.f_zero _ fun h => ?_))
    exact absurd (cons_mem_cube.1 h).1.1 (not_le.2 hu)
  have h1 : ∫⁻ u in Set.Iic t, M.firstHighest u = ∫⁻ u in Set.Ioc 0 t, M.firstHighest u := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ))]
      with u hu
    by_cases h : u ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ Set.Iic t from h.2)]
    · rw [Set.indicator_of_notMem h]
      by_cases h' : u ≤ t
      · rw [Set.indicator_of_mem (show u ∈ Set.Iic t from h')]
        exact h0 u (lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨h2, h'⟩) hu)
      · rw [Set.indicator_of_notMem (show u ∉ Set.Iic t from h')]
  have h2 : M.allBelow t ≤
      (k + 2) * ((∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (M.hazard u)) * M.allBelow t) := by
    conv_lhs => rw [allBelow_eq, h1]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_mul_const' _ _ hRt]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    have hu' : u ∈ openSupport M.ω :=
      ⟨hu.1, lt_of_le_of_lt (by exact_mod_cast hu.2) ht.2⟩
    exact (firstHighest_le (hR.types u hu') (hR.finite u hu') (hR.cdf_pos u hu')).trans
      (mul_le_mul' le_rfl (lintegral_mono_set (Set.Iic_subset_Iic.2 fun _ => hu.2)))
  rw [← mul_assoc] at h2
  by_contra hlt
  have := ENNReal.mul_lt_mul_left hR0.ne' hRt (not_le.1 hlt)
  rw [one_mul] at this
  exact absurd h2 (not_le.2 this)

theorem mem_openSupport_of_lt {t x : ℝ} (ht : 0 < t) (h : t < x) (hx : x ∈ closedSupport M.ω) :
    t ∈ openSupport M.ω := ⟨ht, lt_of_lt_of_le (by exact_mod_cast h) hx.2⟩

/-- **`∫₀ˣ g(t | t) / G(t | t) dt = ∞`** (Krishna, p. 95), for every `0 < x ≤ ω`. -/
theorem hazard_not_integrable (hR : M.FirstPriceRegular) {x : ℝ} (hx0 : 0 < x)
    (hx : x ∈ closedSupport M.ω) : ¬ IntegrableOn M.hazard (Set.Ioc 0 x) := by
  intro hi
  have hfin : ∫⁻ u in Set.Ioc 0 x, ENNReal.ofReal (M.hazard u) ≠ ⊤ := hi.lintegral_lt_top.ne
  set μ : Measure ℝ := (volume.restrict (Set.Ioc 0 x)).withDensity fun u =>
    ENNReal.ofReal (M.hazard u)
  have hμ : ∀ t, t ≤ x → μ (Set.Ioc 0 t) = ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (M.hazard u) :=
    fun t ht => by
      rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right ht)]
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Set.Ioc 0 (x / (n + 2)))
    (fun n => measurableSet_Ioc.nullMeasurableSet)
    (fun m n hmn => Set.Ioc_subset_Ioc_right (by gcongr))
    ⟨0, by
      rw [hμ _ (div_le_self hx0.le (by norm_num))]
      exact ne_top_of_le_ne_top hfin (lintegral_mono_set
        (Set.Ioc_subset_Ioc_right (div_le_self hx0.le (by norm_num))))⟩
  have hempty : (⋂ n : ℕ, Set.Ioc 0 (x / (n + 2))) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    have h0 := (Set.mem_iInter.1 hu 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt (x / u)
    have h1 := (Set.mem_iInter.1 hu n).2
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ h0] at hn
    nlinarith
  rw [hempty, measure_empty] at hlim
  have hge : ∀ n : ℕ, ((k : ENNReal) + 2)⁻¹ ≤ μ (Set.Ioc 0 (x / (n + 2))) := fun n => by
    have hlt : x / (n + 2) < x := div_lt_self hx0 (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    rw [hμ _ hlt.le]
    have := one_le_lintegral_hazard hR (mem_openSupport_of_lt (by positivity) hlt hx)
    rw [← one_div]
    exact ENNReal.div_le_of_le_mul' this
  have := ge_of_tendsto' hlim hge
  simp at this

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The distribution `L(y | x) = exp (-∫ r)` and its means

The calculus behind Krishna, *Auction Theory*, Proposition 6.3 (pp. 94-95), for a general rate `r`
on an interval `[0, ω]` or `[0, ω)` whose integral diverges at `0`. In the application `r(t) = g(t
| t) / G(t | t)`.

* `rateLaw r x` has the density `r(y) L(y | x)` on `(0, x]`; `rateLaw_cdf`: its distribution
  function is `L(· | x)`.
* `rateBid r W x` is the mean of `W` under this law, `∫₀ˣ W(y) dL(y | x)`.
* `rateBid_ae_hasDerivAt`: it satisfies `β' = r (W - β)` almost everywhere and is absolutely
  continuous. No continuity of `r` or `W` is used. With continuity the equation holds everywhere
  (`rateBid_hasDerivAt`).
* `rateBid` is (strictly) increasing and (strictly) below `W`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations

/-- The fundamental theorem of calculus for absolutely continuous functions, with a named
derivative. -/
theorem ac_integral_eq_sub {F F' : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (h : ∀ᵐ y, y ∈ Set.uIcc a b → HasDerivAt F (F' y) y) :
    IntervalIntegrable F' volume a b ∧ ∫ y in a..b, F' y = F b - F a := by
  have h' : ∀ᵐ y, y ∈ Set.uIoc a b → deriv F y = F' y :=
    h.mono fun y hy hyI => (hy (Set.uIoc_subset_uIcc hyI)).deriv
  refine ⟨hF.intervalIntegrable_deriv.congr_ae ?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_uIoc).2 h'
  · rw [← hF.integral_deriv_eq_sub]
    exact (intervalIntegral.integral_congr_ae h').symm

theorem ac_exp {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun y => Real.exp (F y)) a b := by
  obtain ⟨C, hC⟩ := hF.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn (n := 1) (s := Set.Icc (-C)
      C)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun y hy => abs_le.1 (hC y hy)) hF

/-- The points `t > 0` that lie strictly below some point of `C`. For `C = [0, ω]` this is
`(0, ω)`. -/
def innerPart (C : Set ℝ) : Set ℝ := {t | 0 < t ∧ ∃ x ∈ C, t < x}

theorem mem_innerPart {C : Set ℝ} {t x : ℝ} (ht : 0 < t) (h : t < x) (hx : x ∈ C) :
    t ∈ innerPart C := ⟨ht, x, hx, h⟩

theorem isOpen_innerPart (C : Set ℝ) : IsOpen (innerPart C) := by
  have : innerPart C = Set.Ioi 0 ∩ ⋃ x ∈ C, Set.Iio x := by
    ext t; simp [innerPart]
  rw [this]
  exact isOpen_Ioi.inter (isOpen_biUnion fun _ _ => isOpen_Iio)

/-- A rate `r` on an interval `C` with left endpoint `0`, such as `[0, ω]` or `[0, ω)`: it is
nonnegative, integrable away from `0`, and has an infinite integral at `0`. -/
structure IsRate (C : Set ℝ) (r : ℝ → ℝ) : Prop where
  mem_of_le : ∀ {t x : ℝ}, 0 ≤ t → t ≤ x → x ∈ C → t ∈ C
  mem_nonneg : ∀ x ∈ C, 0 ≤ x
  nonneg : ∀ t ∈ innerPart C, 0 ≤ r t
  int : ∀ a b, 0 < a → a ≤ b → b ∈ C → IntervalIntegrable r volume a b
  div : ∀ x ∈ C, 0 < x → ¬ IntegrableOn r (Set.Ioc 0 x)

/-- `exp (-∫_y^x r)`, equation (6.7) for `0 < y ≤ x`. -/
noncomputable def rateKernel (r : ℝ → ℝ) (y x : ℝ) : ℝ := Real.exp (-∫ t in y..x, r t)

/-- **`L(y | x)`** (Krishna, equation (6.7), p. 95) as a function of all real `y`: zero for `y ≤ 0`,
one for `y ≥ x`, and `exp (-∫_y^x r)` in between. -/
noncomputable def rateCdf (r : ℝ → ℝ) (y x : ℝ) : ℝ :=
  if y ≤ 0 then 0 else if x ≤ y then 1 else rateKernel r y x

/-- The law on `(0, x]` with density `r(y) L(y | x)`. -/
noncomputable def rateLaw (r : ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 x)).withDensity fun y => ENNReal.ofReal (r y * rateKernel r y x)

/-- **`∫₀ˣ W(y) dL(y | x)`** (Krishna, Proposition 6.3, p. 94). -/
noncomputable def rateBid (r W : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, W y ∂(rateLaw r x)

theorem rateKernel_pos (r : ℝ → ℝ) (y x : ℝ) : 0 < rateKernel r y x := Real.exp_pos _

theorem rateKernel_self (r : ℝ → ℝ) (x : ℝ) : rateKernel r x x = 1 := by simp [rateKernel]

theorem mem_open_of_lt {ω : EReal} {t x : ℝ} (ht : 0 < t) (h : t < x) (hx : x ∈ closedSupport ω) :
    t ∈ openSupport ω := ⟨ht, lt_of_lt_of_le (by exact_mod_cast h) hx.2⟩

theorem mem_closed_of_le {ω : EReal} {t x : ℝ} (ht : 0 ≤ t) (h : t ≤ x) (hx : x ∈ closedSupport ω) :
    t ∈ closedSupport ω := ⟨ht, le_trans (by exact_mod_cast h) hx.2⟩

namespace IsRate

variable {C : Set ℝ} {r : ℝ → ℝ}

theorem innerPart_subset (hr : IsRate C r) : innerPart C ⊆ C := fun _ ht =>
  let ⟨h0, _, hx, h⟩ := ht
  hr.mem_of_le h0.le h.le hx

theorem int' (hr : IsRate C r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ∈ C)
    (hbc : b ∈ C) : IntervalIntegrable r volume a b := by
  rcases le_total a b with h | h
  · exact hr.int a b ha h hbc
  · exact (hr.int b a hb h hac).symm

theorem kernel_mul (hr : IsRate C r) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hac : a ∈ C) (hbc : b ∈ C) (hcc : c ∈ C) :
    rateKernel r a b * rateKernel r b c = rateKernel r a c := by
  rw [rateKernel, rateKernel, rateKernel, ← Real.exp_add, ← neg_add,
    intervalIntegral.integral_add_adjacent_intervals (hr.int' ha hb hac hbc)
      (hr.int' hb hc hbc hcc)]

theorem integral_nonneg (hr : IsRate C r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ∈ C) : 0 ≤ ∫ t in a..b, r t := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
    hr.nonneg t (mem_innerPart (ha.trans ht.1) ht.2 hb)

theorem kernel_le_one (hr : IsRate C r) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ∈ C) : rateKernel r a b ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (hr.integral_nonneg ha hab hb))

theorem kernel_mono (hr : IsRate C r) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
    (hx : x ∈ C) : rateKernel r a x ≤ rateKernel r b x := by
  have hb := ha.trans_le hab
  have hbc := hr.mem_of_le hb.le hbx hx
  rw [← hr.kernel_mul ha hb (hb.trans_le hbx) (hr.mem_of_le ha.le hab hbc) hbc hx]
  exact mul_le_of_le_one_left (rateKernel_pos _ _ _).le (hr.kernel_le_one ha hab hbc)

/-- `y ↦ L(y | x)` is absolutely continuous, with derivative `r(y) L(y | x)`. -/
theorem kernel_ac (hr : IsRate C r) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
    (hx : x ∈ C) :
    AbsolutelyContinuousOnInterval (fun y => rateKernel r y x) a b ∧
      ∀ᵐ y, y ∈ Set.uIcc a b → HasDerivAt (fun y => rateKernel r y x) (r y * rateKernel r y x) y
          := by
  have h := hr.int a x ha (hab.trans hbx) hx
  have hxI : x ∈ Set.uIcc a x := Set.right_mem_uIcc
  have hsub : Set.uIcc a b ⊆ Set.uIcc a x := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hbx)]; exact Set.Icc_subset_Icc_right hbx
  have e : (fun y => rateKernel r y x) = fun y => Real.exp (∫ t in x..y, r t) := by
    funext y; rw [rateKernel, intervalIntegral.integral_symm, neg_neg]
  rw [e]
  refine ⟨ac_exp ((h.absolutelyContinuousOnInterval_intervalIntegral hxI).mono hsub), ?_⟩
  filter_upwards [h.ae_hasDerivAt_integral] with y hy hyI
  rw [show r y * rateKernel r y x = Real.exp (∫ t in x..y, r t) * r y by
    rw [mul_comm]; exact congrArg (· * r y) (congrFun e y)]
  exact (hy (hsub hyI) x hxI).exp

/-- The mass of `(a, b]` under `L(· | x)`. -/
theorem integral_kernel (hr : IsRate C r) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x)
    (hx : x ∈ C) :
    IntervalIntegrable (fun y => r y * rateKernel r y x) volume a b ∧
      ∫ y in a..b, r y * rateKernel r y x = rateKernel r b x - rateKernel r a x :=
  ac_integral_eq_sub (hr.kernel_ac ha hab hbx hx).1 (hr.kernel_ac ha hab hbx hx).2

theorem density_nonneg (hr : IsRate C r) {x : ℝ} (hx : x ∈ C) :
    ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 x)), 0 ≤ r y * rateKernel r y x := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) x)] with y hy hyI
  exact mul_nonneg (hr.nonneg y (mem_innerPart hyI.1 (lt_of_le_of_ne hyI.2 hy) hx))
    (rateKernel_pos _ _ _).le

/-- **`L(0 | x) = 0`** (Krishna, p. 95), as a limit. -/
theorem tendsto_kernel (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    Tendsto (fun a => rateKernel r a x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨a₀, ha₀, hC⟩ : ∃ a₀ ∈ Set.Ioc 0 x, C ≤ ∫ t in a₀..x, r t := by
    by_contra hcon
    push Not at hcon
    refine hr.div x hx hx0 ?_
    have hs : ∀ n : ℕ, x / (n + 1) ∈ Set.Ioc 0 x := fun n =>
      ⟨by positivity, div_le_self hx0.le (by simp)⟩
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) (l := atTop)
      (a := fun n : ℕ => x / (n + 1)) (fun n => ?_) ?_ (.of_forall fun n => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs n).2).1
        (hr.int _ x (hs n).1 (hs n).2 hx)
    · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
    · refine le_of_eq_of_le ?_ (hcon _ (hs n)).le
      rw [intervalIntegral.integral_of_le (hs n).2, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      exact Real.norm_of_nonneg (hr.nonneg t (mem_innerPart ((hs n).1.trans ht.1) ht.2 hx))
  filter_upwards [Ioo_mem_nhdsGT ha₀.1] with a ha
  have h1 := hr.integral_nonneg ha.1 ha.2.le (hr.mem_of_le ha₀.1.le ha₀.2 hx)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hr.int a a₀ ha.1 ha.2.le (hr.mem_of_le ha₀.1.le ha₀.2 hx)) (hr.int a₀ x ha₀.1 ha₀.2 hx)
  linarith

theorem tendsto_div_nat {x : ℝ} (hx0 : 0 < x) :
    Tendsto (fun n : ℕ => x / (n + 1)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
  · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
  · exact Set.mem_Ioi.2 (by positivity)

/-- The density of `L(· | x)` is integrable. -/
theorem integrableOn_density (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    IntegrableOn (fun y => r y * rateKernel r y x) (Set.Ioc 0 x) := by
  have hs : ∀ n : ℕ, x / (n + 1) ∈ Set.Ioc 0 x := fun n =>
    ⟨by positivity, div_le_self hx0.le (by simp)⟩
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := 1) (l := atTop)
    (a := fun n : ℕ => x / (n + 1)) (fun n => ?_)
    (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_div_nat hx0)) (.of_forall fun n => ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs n).2).1
      (hr.integral_kernel (hs n).1 (hs n).2 le_rfl hx).1
  · have h := (hr.integral_kernel (hs n).1 (hs n).2 le_rfl hx).2
    rw [rateKernel_self, intervalIntegral.integral_of_le (hs n).2] at h
    refine le_of_eq_of_le ?_ (h.le.trans (sub_le_self _ (rateKernel_pos _ _ _).le))
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (hs n).1.le) le_rfl)
      (hr.density_nonneg hx)] with y hy using Real.norm_of_nonneg hy

/-- The mass of `(0, b]` under `L(· | x)` is `L(b | x)`. -/
theorem integral_density (hr : IsRate C r) {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x)
    (hx : x ∈ C) :
    ∫ y in Set.Ioc 0 b, r y * rateKernel r y x = rateKernel r b x := by
  have hx0 := hb.trans_le hbx
  have hi : IntervalIntegrable (fun y => r y * rateKernel r y x) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2
      ((hr.integrableOn_density hx0 hx).mono_set (Set.Ioc_subset_Ioc_right hbx))
  have h1 : Tendsto (fun a => ∫ y in a..b, r y * rateKernel r y x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in (0 : ℝ)..b, r y * rateKernel r y x)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := b)
      (f := fun y => r y * rateKernel r y x) (μ := volume) (by
        rw [Set.uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1 hi)
    have h0 := hc 0 Set.left_mem_uIcc
    rw [Set.uIcc_of_le hb.le] at h0
    exact h0.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hb)
      Set.Ioo_subset_Icc_self))
  have h2 : Tendsto (fun a => ∫ y in a..b, r y * rateKernel r y x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (rateKernel r b x - 0)) := by
    refine ((tendsto_const_nhds (x := rateKernel r b x)).sub (hr.tendsto_kernel hx0 hx)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    exact (hr.integral_kernel ha.1 ha.2.le hbx hx).2.symm
  rw [← intervalIntegral.integral_of_le hb.le, tendsto_nhds_unique h1 h2, sub_zero]

/-- Integrals under the law `L(· | x)` as integrals with its density. -/
theorem integral_rateLaw (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C)
    (W : ℝ → ℝ) :
    ∫ y, W y ∂(rateLaw r x) = ∫ y in Set.Ioc 0 x, W y * (r y * rateKernel r y x) := by
  rw [rateLaw, integral_withDensity_eq_integral_toReal_smul₀
    (hr.integrableOn_density hx0 hx).1.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((hr.density_nonneg hx).mono fun y hy => ?_)
  simp only [ENNReal.toReal_ofReal hy, smul_eq_mul, mul_comm]

/-- **`L(· | x)` is a distribution function on `[0, x]`** (Krishna, p. 95): the law with density
`r(y) L(y | x)` on `(0, x]` is a probability measure whose distribution function is `L(· | x)`. -/
theorem rateLaw_cdf (hr : IsRate C r) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    IsProbabilityMeasure (rateLaw r x) ∧ (∀ᵐ y ∂(rateLaw r x), y ∈ Set.Ioc 0 x) ∧
      ∀ y, (rateLaw r x).real (Set.Iic y) = rateCdf r y x := by
  have hm : ∀ S : Set ℝ, MeasurableSet S → rateLaw r x S =
      ENNReal.ofReal (∫ y in S ∩ Set.Ioc 0 x, r y * rateKernel r y x) := fun S hS => by
    rw [rateLaw, withDensity_apply _ hS, Measure.restrict_restrict hS,
      ofReal_integral_eq_lintegral_ofReal ((hr.integrableOn_density hx0 hx).mono_set
        Set.inter_subset_right) (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl)
          (hr.density_nonneg hx))]
  have hsupp : ∀ᵐ y ∂(rateLaw r x), y ∈ Set.Ioc 0 x :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  refine ⟨⟨?_⟩, hsupp, fun y => ?_⟩
  · rw [hm _ MeasurableSet.univ, Set.univ_inter, hr.integral_density hx0 le_rfl hx, rateKernel_self,
      ENNReal.ofReal_one]
  · rw [measureReal_def, hm _ measurableSet_Iic, rateCdf]
    rcases le_or_gt y 0 with hy | hy
    · have : Set.Iic y ∩ Set.Ioc 0 x = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => absurd (hs.2.1.trans_le hs.1) (not_lt.2 hy)
      simp only [this, hy, ↓reduceIte, Measure.restrict_empty, integral_zero_measure,
        ENNReal.ofReal_zero, ENNReal.toReal_zero]
    · simp only [not_le.2 hy, ↓reduceIte]
      rcases le_or_gt x y with hxy | hxy
      · have : Set.Iic y ∩ Set.Ioc 0 x = Set.Ioc 0 x :=
          Set.inter_eq_right.2 fun s hs => hs.2.trans hxy
        simp only [this, hxy, ↓reduceIte, hr.integral_density hx0 le_rfl hx, rateKernel_self,
          ENNReal.ofReal_one, ENNReal.toReal_one]
      · have : Set.Iic y ∩ Set.Ioc 0 x = Set.Ioc 0 y := by
          ext s; exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hxy.le⟩⟩
        simp only [this, not_le.2 hxy, ↓reduceIte, hr.integral_density hy hxy.le hx,
          ENNReal.toReal_ofReal (rateKernel_pos _ _ _).le]

/-- **`L(· | x')` dominates `L(· | x)`** for `x ≤ x'` (Krishna, p. 95). -/
theorem rateCdf_antitone (hr : IsRate C r) {x x' : ℝ} (hx0 : 0 < x) (h : x ≤ x')
    (hx : x' ∈ C) (y : ℝ) : rateCdf r y x' ≤ rateCdf r y x := by
  unfold rateCdf
  have hxc := hr.mem_of_le hx0.le h hx
  split_ifs with h1 h2 h3 h3
  · exact le_rfl
  · exact le_rfl
  · exact absurd (h.trans h2) h3
  · exact hr.kernel_le_one (not_le.1 h1) (not_le.1 h2).le hx
  · have hy := not_le.1 h1
    have hyx := (not_le.1 h3).le
    rw [← hr.kernel_mul hy hx0 (hx0.trans_le h) (hr.mem_of_le hy.le hyx hxc) hxc hx]
    exact mul_le_of_le_one_right (rateKernel_pos _ _ _).le (hr.kernel_le_one hx0 h hx)

/-! ### The mean of `W` -/

variable {W : ℝ → ℝ}

theorem rateBid_zero (r W : ℝ → ℝ) : rateBid r W 0 = 0 := by
  simp [rateBid, rateLaw]

theorem integrableOn_bid (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    IntegrableOn (fun y => W y * (r y * rateKernel r y x)) (Set.Ioc 0 x) := by
  have hsub : Set.Ioc 0 x ⊆ C := fun y hy => hr.mem_of_le hy.1.le hy.2 hx
  refine (hr.integrableOn_density hx0 hx).bdd_mul (c := W x)
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (hW.mono hsub)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy => ?_)
  rw [Real.norm_of_nonneg (hW0 y (hsub hy))]
  exact hW (hsub hy) hx hy.2

theorem rateBid_nonneg (hr : IsRate C r) (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ}
    (hx : x ∈ C) : 0 ≤ rateBid r W x := by
  rcases (hr.mem_nonneg _ hx).eq_or_lt with h | hx0
  · rw [← h, rateBid_zero]
  · refine integral_nonneg_of_ae ?_
    exact (hr.rateLaw_cdf hx0 hx).2.1.mono fun y hy => hW0 y (hr.mem_of_le hy.1.le hy.2 hx)

/-- The mean is a mixture of values below `W(y)` and values below `W(x)`. -/
theorem rateBid_le_mix (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hx : x ∈ C) :
    rateBid r W x ≤ W y * rateKernel r y x + W x * (1 - rateKernel r y x) := by
  have hx0 := hy.trans_le hyx
  have hi := hr.integrableOn_bid hW hW0 hx0 hx
  have hd := hr.integrableOn_density hx0 hx
  have hyc := hr.mem_of_le hy.le hyx hx
  have hsplit : Set.Ioc 0 x = Set.Ioc 0 y ∪ Set.Ioc y x := (Set.Ioc_union_Ioc_eq_Ioc hy.le hyx).symm
  have hdisj : Disjoint (Set.Ioc 0 y) (Set.Ioc y x) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have s1 : Set.Ioc 0 y ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_right hyx
  have s2 : Set.Ioc y x ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_left hy.le
  rw [rateBid, hr.integral_rateLaw hx0 hx]
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj measurableSet_Ioc (hi.mono_set s1) (hi.mono_set s2)]
  have hnn := hr.density_nonneg hx
  refine add_le_add ?_ ?_
  · rw [← hr.integral_density hy hyx hx, ← integral_const_mul]
    refine integral_mono_ae (hi.mono_set s1) ((hd.mono_set s1).const_mul _) ?_
    filter_upwards [ae_mono (Measure.restrict_mono s1 le_rfl) hnn,
      ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact mul_le_mul_of_nonneg_right (hW (hr.mem_of_le hsI.1.le hsI.2 hyc) hyc hsI.2) hs
  · rw [← rateKernel_self r x, ← (hr.integral_kernel hy hyx le_rfl hx).2,
      intervalIntegral.integral_of_le hyx, ← integral_const_mul]
    refine integral_mono_ae (hi.mono_set s2) ((hd.mono_set s2).const_mul _) ?_
    filter_upwards [ae_mono (Measure.restrict_mono s2 le_rfl) hnn,
      ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact mul_le_mul_of_nonneg_right
      (hW (hr.mem_of_le (hy.trans hsI.1).le hsI.2 hx) hx hsI.2) hs

/-- `∫₀ˣ W dL(· | x) ≤ W(x)` (Krishna, p. 94: `v(x, x) - β(x) ≥ 0`). -/
theorem rateBid_le (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ} (hx : x ∈ C) :
    rateBid r W x ≤ W x := by
  rcases (hr.mem_nonneg _ hx).eq_or_lt with h | hx0
  · rw [← h, rateBid_zero]; exact hW0 0 (h ▸ hx)
  · have := hr.rateBid_le_mix hW hW0 hx0 le_rfl hx
    rwa [rateKernel_self, sub_self, mul_zero, add_zero, mul_one] at this

/-- Strict bid shading if `W` is strictly increasing. -/
theorem rateBid_lt (hr : IsRate C r) (hW : StrictMonoOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {x : ℝ} (hx0 : 0 < x) (hx : x ∈ C) :
    rateBid r W x < W x := by
  have h2 : x / 2 < x := by linarith
  have h := hr.rateBid_le_mix hW.monotoneOn hW0 (half_pos hx0) h2.le hx
  have h3 := hW (hr.mem_of_le (half_pos hx0).le h2.le hx) hx h2
  nlinarith [rateKernel_pos r (x / 2) x]

/-- How the mean changes with `x`. -/
theorem rateBid_eq (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hx : x ∈ C) :
    rateBid r W x = rateKernel r a x *
      (rateBid r W a + ∫ s in a..x, W s * r s * Real.exp (∫ t in a..s, r t)) := by
  have hx0 := ha.trans_le hax
  have hac := hr.mem_of_le ha.le hax hx
  have hi := hr.integrableOn_bid hW hW0 hx0 hx
  have s1 : Set.Ioc 0 a ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_right hax
  have s2 : Set.Ioc a x ⊆ Set.Ioc 0 x := Set.Ioc_subset_Ioc_left ha.le
  rw [rateBid, rateBid, hr.integral_rateLaw hx0 hx, hr.integral_rateLaw ha hac]
  conv_lhs => rw [(Set.Ioc_union_Ioc_eq_Ioc ha.le hax).symm]
  rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi.mono_set s1)
    (hi.mono_set s2), mul_add, intervalIntegral.integral_of_le hax, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [← hr.kernel_mul hs.1 ha hx0 (hr.mem_of_le hs.1.le hs.2 hac) hac hx]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 := ha.trans hs.1
    have hsc := hr.mem_of_le hs0.le hs.2 hx
    rw [← hr.kernel_mul hs0 ha hx0 hsc hac hx, rateKernel, intervalIntegral.integral_symm, neg_neg]
    ring

/-- **The differential equation `β' = r (W - β)`** (Krishna, equation (6.6), p. 94): the mean
`β(x) = ∫₀ˣ W dL(· | x)` is absolutely continuous on every interval `[a, b]` with `0 < a`, and
satisfies the equation at almost every point. -/
theorem rateBid_ae_hasDerivAt (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ∈ C) :
    AbsolutelyContinuousOnInterval (rateBid r W) a b ∧
      ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt (rateBid r W) (r x * (W x - rateBid r W x)) x := by
  have hac := hr.mem_of_le ha.le hab.le hb
  have hrI := hr.int a b ha hab.le hb
  have hP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := a) Set.left_mem_uIcc
  have hE := ac_exp hP
  have hsub : Set.uIoc a b ⊆ C := by
    rw [Set.uIoc_of_le hab.le]
    exact fun y hy => hr.mem_of_le (ha.trans hy.1).le hy.2 hb
  have hI : IntervalIntegrable (fun s => W s * r s * Real.exp (∫ t in a..s, r t)) volume a b := by
    refine IntervalIntegrable.mul_continuousOn ?_ hE.continuousOn
    rw [intervalIntegrable_iff] at hrI ⊢
    refine hrI.bdd_mul (c := W b)
      (aemeasurable_restrict_of_monotoneOn measurableSet_uIoc (hW.mono hsub)).aestronglyMeasurable
        ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun y hy => ?_)
    rw [Real.norm_of_nonneg (hW0 y (hsub hy))]
    rw [Set.uIoc_of_le hab.le] at hy hsub
    exact hW (hsub hy) hb hy.2
  have hN := hI.absolutelyContinuousOnInterval_intervalIntegral (c := a) Set.left_mem_uIcc
  set F : ℝ → ℝ := fun x => Real.exp (-∫ t in a..x, r t) *
    (rateBid r W a + ∫ s in a..x, W s * r s * Real.exp (∫ t in a..s, r t))
  have hEq : Set.EqOn (rateBid r W) F (Set.uIcc a b) := fun x hx => by
    rw [Set.uIcc_of_le hab.le] at hx
    exact hr.rateBid_eq hW hW0 ha hx.1 (hr.mem_of_le (ha.le.trans hx.1) hx.2 hb)
  have hFac : AbsolutelyContinuousOnInterval F a b :=
    (ac_exp hP.neg).mul (((LipschitzWith.const (rateBid r W a)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval).add hN)
  refine ⟨hFac.congr hEq.symm, ?_⟩
  filter_upwards [hrI.ae_hasDerivAt_integral, hI.ae_hasDerivAt_integral,
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) a),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) b)] with x h1 h2 h3 h4 hx
  have d1 := h1 hx a Set.left_mem_uIcc
  have d2 := h2 hx a Set.left_mem_uIcc
  have hd : HasDerivAt F (r x * (W x - F x)) x := by
    have := (d1.neg.exp).mul (d2.const_add (rateBid r W a))
    refine this.congr_deriv ?_
    have he : Real.exp (-∫ t in a..x, r t) * Real.exp (∫ t in a..x, r t) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [F, Pi.neg_apply]
    linear_combination (W x * r x) * he
  rw [hEq hx]
  refine hd.congr_of_eventuallyEq ?_
  rw [Set.uIcc_of_le hab.le] at hx hEq
  have hnh : Set.Icc a b ∈ nhds x := Icc_mem_nhds (lt_of_le_of_ne hx.1 fun h => h3 h.symm)
    (lt_of_le_of_ne hx.2 h4)
  filter_upwards [hnh] with y hy using hEq hy

/-- The differential equation in integrated form. -/
theorem rateBid_sub (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ∈ C) :
    IntervalIntegrable (fun x => r x * (W x - rateBid r W x)) volume a b ∧
      ∫ x in a..b, r x * (W x - rateBid r W x) = rateBid r W b - rateBid r W a :=
  ac_integral_eq_sub (hr.rateBid_ae_hasDerivAt hW hW0 ha hab hb).1
    (hr.rateBid_ae_hasDerivAt hW hW0 ha hab hb).2

/-- **`β` is nondecreasing.** -/
theorem rateBid_monotoneOn (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) : MonotoneOn (rateBid r W) (C) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  rcases (hr.mem_nonneg _ ha).eq_or_lt with h | ha0
  · rw [← h, rateBid_zero]; exact hr.rateBid_nonneg hW0 hb
  · rw [← sub_nonneg, ← (hr.rateBid_sub hW hW0 ha0 hab hb).2, intervalIntegral.integral_of_le
      hab.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx => ?_
    have hxo := mem_innerPart (ha0.trans hx.1) hx.2 hb
    exact mul_nonneg (hr.nonneg x hxo) (sub_nonneg.2
      (hr.rateBid_le hW hW0 (hr.innerPart_subset hxo)))

/-- **`β` is strictly increasing** if the rate is positive and `W` is strictly increasing. -/
theorem rateBid_strictMonoOn (hr : IsRate C r) (hpos : ∀ t ∈ innerPart C, 0 < r t)
    (hW : StrictMonoOn W (C)) (hW0 : ∀ y ∈ C, 0 ≤ W y) :
    StrictMonoOn (rateBid r W) (C) := by
  have key : ∀ a, 0 < a → ∀ b ∈ C, a < b → rateBid r W a < rateBid r W b := by
    intro a ha0 b hb hab
    obtain ⟨hi, he⟩ := hr.rateBid_sub hW.monotoneOn hW0 ha0 hab hb
    rw [← sub_pos, ← he]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun x hx => ?_) hab
    have hxo := mem_innerPart (ha0.trans hx.1) hx.2 hb
    exact mul_pos (hpos x hxo) (sub_pos.2
      (hr.rateBid_lt hW hW0 hxo.1 (hr.innerPart_subset hxo)))
  intro a ha b hb hab
  rcases (hr.mem_nonneg _ ha).eq_or_lt with h | ha0
  · subst h
    have h2 := half_pos hab
    exact (hr.rateBid_monotoneOn hW.monotoneOn hW0 ha
      (hr.mem_of_le h2.le (half_le_self hab.le) hb) h2.le).trans_lt
      (key (b / 2) h2 b hb (half_lt_self hab))
  · exact key a ha0 b hb hab

/-- **Equation (6.6) at every point** at which `r` and `W` are continuous. -/
theorem rateBid_hasDerivAt (hr : IsRate C r) (hW : MonotoneOn W (C))
    (hW0 : ∀ y ∈ C, 0 ≤ W y) (hrc : ContinuousOn r (innerPart C))
    (hWc : ContinuousOn W (innerPart C)) {x : ℝ} (hx : x ∈ innerPart C) :
    HasDerivAt (rateBid r W) (r x * (W x - rateBid r W x)) x := by
  have hopen := (isOpen_innerPart C).mem_nhds hx
  obtain ⟨a, b, hxab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hopen
  obtain ⟨a', ha1, ha2⟩ := exists_between hxab.1
  obtain ⟨b', hb1, hb2⟩ := exists_between hxab.2
  have ho : ∀ y ∈ Set.Icc a' b', y ∈ innerPart C := fun y hy =>
    hsub ⟨ha1.trans_le hy.1, hy.2.trans_lt hb2⟩
  have hab : a' < b' := ha2.trans hb1
  have ha0 : 0 < a' := (ho a' ⟨le_rfl, hab.le⟩).1
  have hbc := hr.innerPart_subset (ho b' ⟨hab.le, le_rfl⟩)
  have hAC := (hr.rateBid_ae_hasDerivAt hW hW0 ha0 hab hbc).1
  have hxI : Set.Icc a' b' ∈ nhds x := Icc_mem_nhds ha2 hb1
  have hcD : ContinuousOn (fun y => r y * (W y - rateBid r W y)) (Set.Icc a' b') := by
    have hc := hAC.continuousOn
    rw [Set.uIcc_of_le hab.le] at hc
    exact (hrc.mono ho).mul ((hWc.mono ho).sub hc)
  have hint : IntervalIntegrable (fun y => r y * (W y - rateBid r W y)) volume a' x :=
    ContinuousOn.intervalIntegrable (hcD.mono (by
      rw [Set.uIcc_of_le ha2.le]; exact Set.Icc_subset_Icc_right hb1.le))
  have hd : HasDerivAt (fun y => ∫ s in a'..y, r s * (W s - rateBid r W s))
      (r x * (W x - rateBid r W x)) x :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcD.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono (by
        rw [nhdsWithin_eq_nhds.2 hxI])) (hcD.continuousAt hxI)
  refine (hd.const_add (rateBid r W a')).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha2 hb1] with y hy
  rw [(hr.rateBid_sub hW hW0 ha0 hy.1 (hr.mem_of_le (ha0.trans hy.1).le hy.2.le hbc)).2]
  ring

end IsRate

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-price auction with interdependent values

Krishna, *Auction Theory*, §6.4 (pp. 94-96).

* `SymmetricModel.firstPriceBid`: `β^I(x) = ∫₀ˣ v(y, y) dL(y | x)`.
* `lossCdf_isDistribution`: `L(· | x)` is a distribution function on `[0, x]`.
* `equation_6_6`: the differential equation, almost everywhere in general and at every interior
  point with continuity.
* `proposition_6_3`: `β^I` is a symmetric equilibrium, against all bids, inside or outside the range
  of `β^I`, and for every type, including `0` and `ω`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- The signals `x` in `[0, ω]` for which `g(t | t) / G(t | t)` is integrable up to `x`, so that
`L(· | x)` in (6.7) is a distribution function on `(0, x]`. Under `FirstPriceRegular` it contains
all `x` in `[0, ω)` and all types (`mem_bidDomain_of_types`); the only point that can be missing is
`ω`. -/
def bidDomain (M : SymmetricModel k) : Set ℝ :=
  {x | x ∈ closedSupport M.ω ∧ (0 < x → IntervalIntegrable M.hazard volume (x / 2) x)}

theorem bidDomain_subset : M.bidDomain ⊆ closedSupport M.ω := fun _ hx => hx.1

theorem mem_bidDomain_of_types (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ M.types) :
    x ∈ M.bidDomain :=
  ⟨M.types_subset hx, fun h => hR.hazard_int _ _ (half_pos h) (half_le_self h.le) hx⟩

theorem mem_bidDomain_of_le (hR : M.FirstPriceRegular) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ∈ M.bidDomain) : y ∈ M.bidDomain := by
  rcases hyx.eq_or_lt with rfl | hyx
  · exact hx
  rcases hy.eq_or_lt with rfl | hy
  · exact ⟨M.zero_mem_closedSupport, fun h => absurd h (lt_irrefl _)⟩
  · exact mem_bidDomain_of_types hR (hR.types y (mem_open_of_lt hy hyx hx.1))

/-- If a point of `[0, ω]` is not in the domain, it is `ω`; everything below it is in the domain. -/
theorem mem_bidDomain_of_lt (hR : M.FirstPriceRegular) {y x : ℝ} (hy : 0 ≤ y) (hyx : y < x)
    (hx : x ∈ closedSupport M.ω) : y ∈ M.bidDomain := by
  rcases hy.eq_or_lt with rfl | hy
  · exact ⟨M.zero_mem_closedSupport, fun h => absurd h (lt_irrefl _)⟩
  · exact mem_bidDomain_of_types hR (hR.types y (mem_open_of_lt hy hyx hx))

theorem FirstPriceRegular.isRate (hR : M.FirstPriceRegular) : IsRate M.bidDomain M.hazard where
  mem_of_le hy hyx hx := mem_bidDomain_of_le hR hy hyx hx
  mem_nonneg _ hx := hx.1.1
  nonneg _ ht := let ⟨h0, _, hx, h⟩ := ht
    hazard_nonneg_of_types (hR.types _ (mem_open_of_lt h0 h hx.1))
  int a b ha hab hb := by
    have hb0 := ha.trans_le hab
    have h1 := hb.2 hb0
    rcases le_or_gt (b / 2) a with h | h
    · refine h1.mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (half_le_self hb0.le)]
      exact Set.Icc_subset_Icc_left h
    · exact (hR.hazard_int a (b / 2) ha h.le (hR.types _
        (mem_open_of_lt (half_pos hb0) (half_lt_self hb0) hb.1))).trans h1
  div _ hx hx0 := hazard_not_integrable hR hx0 hx.1

/-- **`L(y | x)`** (Krishna, equation (6.7), p. 95):
`L(y | x) = exp (-∫_y^x g(t | t) / G(t | t) dt)` for `0 < y ≤ x`. -/
noncomputable def lossCdf (M : SymmetricModel k) (y x : ℝ) : ℝ := rateCdf M.hazard y x

/-- **Equation (6.7)** (Krishna, p. 95). -/
theorem equation_6_7 {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    M.lossCdf y x = Real.exp (-∫ t in y..x, M.highestDensity t t / M.highestCdf t t) := by
  rcases hyx.eq_or_lt with rfl | h
  · simp [lossCdf, rateCdf, not_le.2 hy]
  · simp only [lossCdf, rateCdf, not_le.2 hy, not_le.2 h, ↓reduceIte, rateKernel, hazard]

/-- The law on `[0, x]` with distribution function `L(· | x)`. -/
noncomputable def lossLaw (M : SymmetricModel k) (x : ℝ) : Measure ℝ := rateLaw M.hazard x

/-- **`L(· | x)` is a distribution function with support `[0, x]`** (Krishna, p. 95), for every
type `x > 0`, and every `x` in `bidDomain`; and `L(· | x')` stochastically dominates `L(· | x)` if
`x < x'`. -/
theorem lossCdf_isDistribution (hR : M.FirstPriceRegular) {x : ℝ} (hx0 : 0 < x)
    (hx : x ∈ M.bidDomain) :
    IsProbabilityMeasure (M.lossLaw x) ∧ (∀ᵐ y ∂(M.lossLaw x), y ∈ Set.Ioc 0 x) ∧
      (∀ y, (M.lossLaw x).real (Set.Iic y) = M.lossCdf y x) ∧
      Tendsto (fun y => M.lossCdf y x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ x' ∈ M.bidDomain, x ≤ x' → ∀ y, M.lossCdf y x' ≤ M.lossCdf y x := by
  obtain ⟨h1, h2, h3⟩ := hR.isRate.rateLaw_cdf hx0 hx
  refine ⟨h1, h2, h3, ?_, fun x' hx' h y => hR.isRate.rateCdf_antitone hx0 h hx' y⟩
  refine (hR.isRate.tendsto_kernel hx0 hx).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx0] with y hy
  simp only [lossCdf, rateCdf, not_le.2 hy.1, not_le.2 hy.2, ↓reduceIte]

open Classical in
/-- **The equilibrium strategy of the first-price auction** (Krishna, Proposition 6.3, p. 94):
`β^I(x) = ∫₀ˣ v(y, y) dL(y | x)`, the mean of `v(y, y)` under the law `L(· | x)`. If
`∫_y^ω g(t | t) / G(t | t) dt = ∞`, then `L(· | ω)` is the unit mass at `ω`, so that
`β^I(ω) = v(ω, ω)`; this signal has probability zero. -/
noncomputable def firstPriceBid (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ M.bidDomain then ∫ y, v y y ∂(M.lossLaw x) else v x x

/-- The formula of Proposition 6.3, in particular for all types. -/
theorem firstPriceBid_eq {x : ℝ} (hx : x ∈ M.bidDomain) :
    M.firstPriceBid v x = ∫ y, v y y ∂(M.lossLaw x) := by
  simp only [firstPriceBid, hx, ↓reduceIte]

theorem firstPriceBid_eq_rateBid {x : ℝ} (hx : x ∈ M.bidDomain) :
    M.firstPriceBid v x = rateBid M.hazard (fun y => v y y) x := firstPriceBid_eq hx

theorem firstPriceBid_of_notMem {x : ℝ} (hx : x ∉ M.bidDomain) : M.firstPriceBid v x = v x x := by
  simp only [firstPriceBid, hx, ↓reduceIte]

theorem IsReducedValue.diag_nonneg (hv : M.IsReducedValue v) :
    ∀ y ∈ closedSupport M.ω, 0 ≤ v y y := fun _ hy => hv.nonneg hy hy

/-- **Properties of `β^I`** (Krishna, pp. 94-95): `β(0) = 0`, `0 ≤ β(x) ≤ v(x, x)`, and `β` is
nondecreasing; it is strictly increasing and `β(x) < v(x, x)` for types `x > 0` if `v(x, x)` is
strictly increasing. -/
theorem firstPriceBid_properties (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    M.firstPriceBid v 0 = 0 ∧
    (∀ x ∈ closedSupport M.ω, 0 ≤ M.firstPriceBid v x ∧ M.firstPriceBid v x ≤ v x x) ∧
    MonotoneOn (M.firstPriceBid v) (closedSupport M.ω) ∧
    (StrictMonoOn (fun x => v x x) (closedSupport M.ω) →
      StrictMonoOn (M.firstPriceBid v) (closedSupport M.ω) ∧
      ∀ x ∈ M.bidDomain, 0 < x → M.firstPriceBid v x < v x x) := by
  have hr := hR.isRate
  have hW := hv.monotoneOn_diag
  have hW0 := hv.diag_nonneg
  have hW' := hW.mono (bidDomain_subset (M := M))
  have hW0' : ∀ y ∈ M.bidDomain, 0 ≤ v y y := fun y hy => hW0 y hy.1
  have h0 : (0 : ℝ) ∈ M.bidDomain :=
    ⟨M.zero_mem_closedSupport, fun h => absurd h (lt_irrefl _)⟩
  have hbd : ∀ x ∈ closedSupport M.ω, 0 ≤ M.firstPriceBid v x ∧ M.firstPriceBid v x ≤ v x x :=
    fun x hx => by
      by_cases h : x ∈ M.bidDomain
      · rw [firstPriceBid_eq_rateBid h]
        exact ⟨hr.rateBid_nonneg hW0' h, hr.rateBid_le hW' hW0' h⟩
      · rw [firstPriceBid_of_notMem h]; exact ⟨hW0 x hx, le_rfl⟩
  refine ⟨by rw [firstPriceBid_eq_rateBid h0]; exact IsRate.rateBid_zero _ _, hbd,
    fun x hx y hy hxy => ?_, fun hd => ⟨fun x hx y hy hxy => ?_, fun x hx hx0 => ?_⟩⟩
  · by_cases h : y ∈ M.bidDomain
    · have h' := mem_bidDomain_of_le hR hx.1 hxy h
      rw [firstPriceBid_eq_rateBid h, firstPriceBid_eq_rateBid h']
      exact hr.rateBid_monotoneOn hW' hW0' h' h hxy
    · rw [firstPriceBid_of_notMem h]
      exact (hbd x hx).2.trans (hW hx hy hxy)
  · by_cases h : y ∈ M.bidDomain
    · have h' := mem_bidDomain_of_le hR hx.1 hxy.le h
      rw [firstPriceBid_eq_rateBid h, firstPriceBid_eq_rateBid h']
      exact hr.rateBid_strictMonoOn (fun t ht => let ⟨p0, _, hx, hl⟩ := ht
        hR.hazard_pos (mem_open_of_lt p0 hl hx.1)) (hd.mono bidDomain_subset) hW0' h' h hxy
    · rw [firstPriceBid_of_notMem h]
      exact (hbd x hx).2.trans_lt (hd hx hy hxy)
  · rw [firstPriceBid_eq_rateBid hx]
    exact hr.rateBid_lt (hd.mono bidDomain_subset) hW0' hx0 hx

/-- **Equation (6.6)** (Krishna, p. 94): `β'(x) = (v(x, x) - β(x)) g(x | x) / G(x | x)`. Without
continuity assumptions it holds at almost every `x`, and `β` is absolutely continuous on compact
intervals of `(0, ω)`, or `(0, ω]` if `ω` is a type. It holds at every `0 < x < ω` if
`g(x | x) / G(x | x)` and `v(x, x)` are continuous. -/
theorem equation_6_6 (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    (∀ a b, 0 < a → a < b → b ∈ M.bidDomain →
      AbsolutelyContinuousOnInterval (M.firstPriceBid v) a b ∧
      ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt (M.firstPriceBid v)
        ((v x x - M.firstPriceBid v x) * (M.highestDensity x x / M.highestCdf x x)) x) ∧
    (ContinuousOn M.hazard (openSupport M.ω) → ContinuousOn (fun x => v x x) (openSupport M.ω) →
      ∀ x ∈ openSupport M.ω, HasDerivAt (M.firstPriceBid v)
        ((v x x - M.firstPriceBid v x) * (M.highestDensity x x / M.highestCdf x x)) x) := by
  have hW' := hv.monotoneOn_diag.mono (bidDomain_subset (M := M))
  have hW0' : ∀ y ∈ M.bidDomain, 0 ≤ v y y := fun y hy => hv.diag_nonneg y hy.1
  have hloc : ∀ x ∈ openSupport M.ω,
      M.firstPriceBid v =ᶠ[nhds x] rateBid M.hazard fun y => v y y := fun x hx => by
    filter_upwards [(isOpen_openSupport M.ω).mem_nhds hx] with y hy
    exact firstPriceBid_eq_rateBid (mem_bidDomain_of_types hR (hR.types y hy))
  have hop : ∀ x ∈ openSupport M.ω, x ∈ M.bidDomain := fun x hx =>
    mem_bidDomain_of_types hR (hR.types x hx)
  refine ⟨fun a b ha hab hb => ?_, fun h1 h2 x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hR.isRate.rateBid_ae_hasDerivAt hW' hW0' ha hab hb
    refine ⟨h1.congr fun x hx => ?_, ?_⟩
    · rw [Set.uIcc_of_le hab.le] at hx
      exact (firstPriceBid_eq_rateBid (mem_bidDomain_of_le hR (ha.le.trans hx.1) hx.2 hb)).symm
    · filter_upwards [h2, measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) b)]
        with x hx hne hxI
      have hxI' := hxI
      rw [Set.uIcc_of_le hab.le] at hxI'
      have hxo := mem_open_of_lt (ha.trans_le hxI'.1) (lt_of_le_of_ne hxI'.2 hne) hb.1
      refine ((hx hxI).congr_of_eventuallyEq (hloc x hxo)).congr_deriv ?_
      rw [firstPriceBid_eq_rateBid (hop x hxo)]
      exact mul_comm _ _
  · have hsub : innerPart M.bidDomain ⊆ openSupport M.ω := fun t ht =>
      let ⟨p0, _, hx, hl⟩ := ht
      mem_open_of_lt p0 hl hx.1
    have hxi : x ∈ innerPart M.bidDomain := by
      obtain ⟨y, hy1, hy2⟩ := exists_real_between hx.2
      exact mem_innerPart hx.1 hy1 (hop y ⟨hx.1.trans hy1, hy2⟩)
    refine ((hR.isRate.rateBid_hasDerivAt hW' hW0' (h1.mono hsub) (h2.mono hsub)
      hxi).congr_of_eventuallyEq (hloc x hx)).congr_deriv ?_
    rw [firstPriceBid_eq_rateBid (hop x hx)]
    exact mul_comm _ _

/-! ### Integrals over the highest signal of the others -/

/-- `v(t, Y₁)` is integrable given `X₁ = t`, with mean `E[V₁ | X₁ = t]`. -/
theorem integrable_v (hv : M.IsReducedValue v) {t : ℝ} (ht : t ∈ M.types) :
    Integrable (v t) (M.highestLaw t) ∧
      ∫ s, v t s ∂(M.highestLaw t) = ∫ w, M.u (Fin.cons t w) ∂(M.belief t) := by
  obtain ⟨h1, h2⟩ := M.integral_mul_highest ht M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    (M.integrable_u_belief ht) (aestronglyMeasurable_const (b := (1 : ℝ)))
  simp only [one_mul] at h1 h2
  have he : M.condVal M.u t =ᵐ[M.highestLaw t] v t :=
    (M.ae_highestLaw ht).mono fun s hs => (hv.eq_condVal t s hs.2).symm
  exact ⟨(h2.1 (M.integrable_u_belief ht)).congr he, by rw [h1]; exact (integral_congr_ae he).symm⟩

theorem closed_ae_eq_Ioc {z : ℝ} (hz : z ∈ closedSupport M.ω) (t : ℝ) :
    ({s | s ∈ closedSupport M.ω ∧ s < z} : Set ℝ) =ᵐ[M.highestLaw t] Set.Ioc 0 z := by
  have h0 := M.highestLaw_absolutelyContinuous t (measure_singleton 0)
  have h1 := M.highestLaw_absolutelyContinuous t (measure_singleton z)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, measure_eq_zero_iff_ae_notMem.1 h1] with s
      h2 h3
  refine propext ⟨fun h => ⟨lt_of_le_of_ne h.1.1 fun h' => h2 h'.symm, h.2.le⟩, fun h => ?_⟩
  exact ⟨mem_closed_of_le h.1.le h.2 hz, lt_of_le_of_ne h.2 h3⟩

/-- `Π(z, x)` (Krishna, p. 95): the expected profit of a bidder with signal `x` who bids like a
bidder with signal `z`. -/
noncomputable def mimicProfit (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 z, (v x s - M.firstPriceBid v z) ∂(M.highestLaw x)

theorem highestCdf_eq_interval {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : 0 ≤ z) :
    M.highestCdf x z = ∫ s in (0 : ℝ)..z, M.highestDensity x s := by
  have h0 := highestCdf_of_nonpos hx le_rfl
  rw [highestCdf_eq_integral hx] at h0 ⊢
  rw [intervalIntegral.integral_of_le hz, ← Set.Iic_union_Ioc_eq_Iic hz,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_highestDensity hx).integrableOn (integrable_highestDensity hx).integrableOn, h0,
    zero_add]

theorem mimicProfit_eq (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : 0 ≤ z) :
    M.mimicProfit v x z = (∫ s in (0 : ℝ)..z, v x s * M.highestDensity x s) -
      M.firstPriceBid v z * M.highestCdf x z := by
  have hi := (integrableOn_highestLaw_iff hx MeasurableSet.univ _).1 (integrable_v hv
      hx).1.integrableOn
  rw [integrableOn_univ] at hi
  rw [mimicProfit, setIntegral_highestLaw hx measurableSet_Ioc, highestCdf_eq_interval hx hz,
    intervalIntegral.integral_of_le hz, intervalIntegral.integral_of_le hz, ← integral_const_mul,
    ← integral_sub hi.integrableOn ((integrable_highestDensity hx).const_mul _).integrableOn]
  exact integral_congr_ae (.of_forall fun s => by simp only [sub_mul])

/-- **The derivative of `Π(z, x)`** (Krishna, p. 95) for almost every `z`. -/
theorem mimicProfit_ae_hasDerivAt (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ∈ M.bidDomain) :
    AbsolutelyContinuousOnInterval (M.mimicProfit v x) a b ∧
      ∀ᵐ z, z ∈ Set.uIcc a b → HasDerivAt (M.mimicProfit v x)
        ((v x z - M.firstPriceBid v z) * M.highestDensity x z -
          M.hazard z * (v z z - M.firstPriceBid v z) * M.highestCdf x z) z := by
  have hi := (integrableOn_highestLaw_iff hx MeasurableSet.univ _).1 (integrable_v hv
      hx).1.integrableOn
  rw [integrableOn_univ] at hi
  have hb0 := ha.trans hab
  have iN : IntervalIntegrable (fun s => v x s * M.highestDensity x s) volume 0 b :=
    hi.intervalIntegrable
  have iG : IntervalIntegrable (M.highestDensity x) volume 0 b :=
    (integrable_highestDensity hx).intervalIntegrable
  have hsub : Set.uIcc a b ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hb0.le]; exact Set.Icc_subset_Icc_left ha.le
  have aN := (iN.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
      hsub
  have aG := (iG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
      hsub
  obtain ⟨aB, dB⟩ := (equation_6_6 hv hR).1 a b ha hab hb
  set F : ℝ → ℝ := fun z => (∫ s in (0 : ℝ)..z, v x s * M.highestDensity x s) -
    M.firstPriceBid v z * ∫ s in (0 : ℝ)..z, M.highestDensity x s
  have hF : ∀ z, 0 ≤ z → M.mimicProfit v x z = F z := fun z hz => by
    rw [mimicProfit_eq hv hx hz, highestCdf_eq_interval hx hz]
  have hFac : AbsolutelyContinuousOnInterval F a b := aN.sub (aB.mul aG)
  rw [Set.uIcc_of_le hab.le] at hsub ⊢
  refine ⟨hFac.congr fun z hz => (hF z ?_).symm, ?_⟩
  · rw [Set.uIcc_of_le hab.le] at hz; exact ha.le.trans hz.1
  filter_upwards [iN.ae_hasDerivAt_integral, iG.ae_hasDerivAt_integral, dB] with z h1 h2 h3 hz
  have hz' : z ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab.le]
  have hz0 := ha.trans_le hz.1
  have d := (h1 (hsub hz) 0 Set.left_mem_uIcc).sub ((h3 hz').mul (h2 (hsub hz) 0 Set.left_mem_uIcc))
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [highestCdf_eq_interval hx hz0.le, hazard]
    ring
  · filter_upwards [lt_mem_nhds hz0] with y hy using hF y hy.le

/-- The sign of the derivative: `Π(·, x)` is nondecreasing on `(0, x]` and nonincreasing on
`[x, ω]`. This is where affiliation is used. -/
theorem mimicProfit_mono (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ∈ M.bidDomain) :
    (b ≤ x → M.mimicProfit v x a ≤ M.mimicProfit v x b) ∧
      (x ≤ a → M.mimicProfit v x b ≤ M.mimicProfit v x a) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hxc := M.types_subset hx
  obtain ⟨h1, h2⟩ := mimicProfit_ae_hasDerivAt hv hR hx ha hab hb
  obtain ⟨h3, h4⟩ := ac_integral_eq_sub h1 h2
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h4
  have hprop := firstPriceBid_properties hv hR
  have hfin : ∀ᵐ z, M.FiniteAt x z := (ae_pairE_ne_top hx).mono fun z hz => M.finiteAt_iff.2 hz
  constructor
  · intro hbx
    rw [← sub_nonneg, ← h4]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfin] with z hz hzf
    have hzo := mem_open_of_lt (ha.trans hz.1) hz.2 hb.1
    have hzc := openSupport_subset_closedSupport _ hzo
    have hzx := hz.2.le.trans hbx
    have e1 := equation_6_1_ge hx (hR.types z hzo) hzf hzx
    have hG := hR.cdf_pos z hzo
    have e2 : M.hazard z * M.highestCdf x z ≤ M.highestDensity x z := by
      rw [hazard, div_mul_eq_mul_div, div_le_iff₀ hG]; exact e1
    have e3 := hv.mono z hzc x hxc z hzc z hzc hzx le_rfl
    have e4 := (hprop.2.1 z hzc).2
    have e5 := highestDensity_nonneg hx z
    change 0 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 e4),
      mul_le_mul_of_nonneg_right e3 e5]
  · intro hxa
    rw [← sub_nonpos, ← h4]
    refine setIntegral_nonpos_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hzo := mem_open_of_lt (ha.trans hz.1) hz.2 hb.1
    have hzc := openSupport_subset_closedSupport _ hzo
    have hzx := hxa.trans hz.1.le
    have e1 := equation_6_1_le hx (hR.types z hzo) (hR.finite z hzo) hzx
    have hG := hR.cdf_pos z hzo
    have e2 : M.highestDensity x z ≤ M.hazard z * M.highestCdf x z := by
      rw [hazard, div_mul_eq_mul_div, le_div_iff₀ hG]; exact e1
    have e3 := hv.mono x hxc z hzc z hzc z hzc hzx le_rfl
    have e4 := (hprop.2.1 z hzc).2
    have e5 := highestDensity_nonneg hx z
    change _ ≤ 0
    nlinarith [mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 e4),
      mul_le_mul_of_nonneg_right e3 e5]

theorem tendsto_highestCdf_zero {x : ℝ} (hx : x ∈ M.types) :
    Tendsto (fun n : ℕ => M.highestCdf x (1 / (n + 1))) atTop (nhds 0) := by
  have hc : Continuous fun z => ∫ s in (0 : ℝ)..z, M.highestDensity x s :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (integrable_highestDensity hx).intervalIntegrable) 0
  have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [intervalIntegral.integral_same] at h
  refine h.congr fun n => ?_
  exact (highestCdf_eq_interval hx (by positivity)).symm

/-- **`Π(z, x)` is maximised by `z = x`** (Krishna, p. 96), for every type `x` and all `z` in
`[0, ω]`. -/
theorem mimicProfit_le (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) {z : ℝ} (hz : z ∈ closedSupport M.ω) :
    M.mimicProfit v x z ≤ M.mimicProfit v x x := by
  have hxc := M.types_subset hx
  have := M.isProbabilityMeasure_highestLaw hx
  have hprop := firstPriceBid_properties hv hR
  have hzero : ∀ x, M.mimicProfit v x 0 = 0 := fun x => by simp [mimicProfit]
  have hxd := mem_bidDomain_of_types hR hx
  -- a bidder who bids like a bidder with the signal `ω` that is not in the domain
  by_cases hzd : z ∈ M.bidDomain
  swap
  · have hxz : x < z := by
      by_contra hc
      exact hzd (mem_bidDomain_of_le hR hz.1 (not_lt.1 hc) hxd)
    have hz0 := hxc.1.trans_lt hxz
    have hP := M.isProbabilityMeasure_highestLaw hx
    have hvi := (integrable_v hv hx).1
    have hbz := hv.monotoneOn_diag hxc hz hxz.le
    have hbx := (hprop.2.1 x hxc).2.trans hbz
    have hi : ∀ c : ℝ, Integrable (fun s => v x s - c) (M.highestLaw x) := fun c =>
      hvi.sub (integrable_const c)
    rw [mimicProfit, mimicProfit, firstPriceBid_of_notMem hzd,
      ← Set.Ioc_union_Ioc_eq_Ioc hxc.1 hxz.le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi _).integrableOn (hi _).integrableOn]
    have e1 : ∫ s in Set.Ioc x z, (v x s - v z z) ∂(M.highestLaw x) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioc fun s hs => sub_nonpos.2
        (hv.mono x hxc z hz s (mem_closed_of_le (hxc.1.trans hs.1.le) hs.2 hz) z hz hxz.le hs.2)
    have e2 : ∫ s in Set.Ioc 0 x, (v x s - v z z) ∂(M.highestLaw x) ≤
        ∫ s in Set.Ioc 0 x, (v x s - M.firstPriceBid v x) ∂(M.highestLaw x) :=
      integral_mono (hi _).integrableOn (hi _).integrableOn fun s => sub_le_sub_left hbx _
    linarith
  rcases le_total z x with h | h
  · rcases hz.1.eq_or_lt with h0 | hz0
    · subst h0
      rcases h.eq_or_lt with h0 | hx0
      · rw [← h0]
      rw [hzero]
      have hlim : Tendsto (fun n : ℕ => -(v x x * M.highestCdf x (1 / (n + 1)))) atTop (nhds 0) :=
          by
        simpa using ((tendsto_highestCdf_zero hx).const_mul (v x x)).neg
      refine le_of_tendsto hlim ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hx0]
        with n hn
      have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
      have hnc := mem_closed_of_le hn0.le hn.le hxc
      refine le_trans ?_ ((mimicProfit_mono hv hR hx hn0 hn.le hxd).1 le_rfl)
      rw [mimicProfit_eq hv hx hn0.le, neg_le_sub_iff_le_add]
      have e1 : M.firstPriceBid v (1 / (n + 1)) ≤ v x x :=
        (hprop.2.1 _ hnc).2.trans (hv.monotoneOn_diag hnc hxc hn.le)
      have e2 : 0 ≤ ∫ s in (0 : ℝ)..(1 / (n + 1)), v x s * M.highestDensity x s := by
        rw [intervalIntegral.integral_of_le hn0.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs => mul_nonneg
          (hv.nonneg hxc (mem_closed_of_le hs.1.le hs.2 hnc)) (highestDensity_nonneg hx s)
      have e3 := mul_le_mul_of_nonneg_right e1 (M.highestCdf_nonneg x (1 / (n + 1)))
      linarith
    · exact (mimicProfit_mono hv hR hx hz0 h hxd).1 le_rfl
  · rcases hxc.1.eq_or_lt with h0 | hx0
    · subst h0
      rcases h.eq_or_lt with h0 | hz0
      · rw [← h0]
      rw [hzero]
      have hlim : Tendsto (fun n : ℕ => v 0 z * M.highestCdf 0 (1 / (n + 1))) atTop (nhds 0) := by
        simpa using (tendsto_highestCdf_zero hx).const_mul (v 0 z)
      refine ge_of_tendsto hlim ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hz0]
        with n hn
      have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
      have hnc := mem_closed_of_le hn0.le hn.le hz
      refine le_trans ((mimicProfit_mono hv hR hx hn0 hn.le hzd).2 hn0.le) ?_
      have hi := (integrableOn_highestLaw_iff hx MeasurableSet.univ _).1
        (integrable_v hv hx).1.integrableOn
      rw [integrableOn_univ] at hi
      rw [mimicProfit_eq hv hx hn0.le]
      have e2 : ∫ s in (0 : ℝ)..(1 / (n + 1)), v 0 s * M.highestDensity 0 s ≤
          v 0 z * M.highestCdf 0 (1 / (n + 1)) := by
        rw [highestCdf_eq_interval hx hn0.le, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hn0.le, intervalIntegral.integral_of_le hn0.le]
        refine setIntegral_mono_on hi.integrableOn
          ((integrable_highestDensity hx).const_mul _).integrableOn measurableSet_Ioc fun s hs => ?_
        exact mul_le_mul_of_nonneg_right (hv.mono 0 hxc 0 hxc s
          (mem_closed_of_le hs.1.le hs.2 hnc) z hz le_rfl (hs.2.trans hn.le))
          (highestDensity_nonneg hx s)
      have e3 := mul_nonneg (hprop.2.1 _ hnc).1 (M.highestCdf_nonneg 0 (1 / (n + 1)))
      linarith
    · exact (mimicProfit_mono hv hR hx hx0 h hzd).2 le_rfl

/-- The expected profit in the first-price auction when the others follow `β^I`. -/
theorem firstPrice_interim (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) {x : ℝ} (hx : x ∈ M.types)
    (i : Fin (k + 2)) {b : ℝ} (hb : 0 ≤ b) :
    (M.auction (firstPrice _ 0)).interim (fun _ => M.firstPriceBid v) i x b =
      ∫ s in M.below (M.firstPriceBid v) b, (v x s - b) ∂(M.highestLaw x) := by
  have := M.isProbabilityMeasure_highestLaw hx
  exact (interim_eq_setIntegral (firstPrice_paysByHighest 0) hv
    ((firstPriceBid_properties hv hR).2.2.2 hd).1 hx i hb (integrable_const b).integrableOn).2

/-- The interim payoff of the bid `β(z)` is `Π(z, x)`. -/
theorem firstPrice_interim_bid (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) {x : ℝ} (hx : x ∈ M.types)
    (i : Fin (k + 2)) {z : ℝ} (hz : z ∈ closedSupport M.ω) :
    (M.auction (firstPrice _ 0)).interim (fun _ => M.firstPriceBid v) i x (M.firstPriceBid v z) =
      M.mimicProfit v x z := by
  have hprop := firstPriceBid_properties hv hR
  rw [firstPrice_interim hv hR hd hx i (hprop.2.1 z hz).1, below_eq (hprop.2.2.2 hd).1 hz]
  exact setIntegral_congr_set (closed_ae_eq_Ioc hz x)

/-- A nonempty set of reals contains an increasing sequence that passes every point of the set but
possibly the greatest. -/
theorem exists_seq_cofinal {S : Set ℝ} (hS : S.Nonempty) :
    ∃ (z : ℕ → ℝ) (m : ℝ), (∀ n, z n ∈ S) ∧ ∀ s ∈ S, s ≠ m → ∀ᶠ n in atTop, s ≤ z n := by
  by_cases hb : BddAbove S
  · obtain ⟨z, -, hz, hzS⟩ := exists_seq_tendsto_sSup hS hb
    refine ⟨z, sSup S, hzS, fun s hs hne => ?_⟩
    have : s < sSup S := lt_of_le_of_ne (le_csSup hb hs) hne
    exact (hz.eventually_const_lt this).mono fun n hn => hn.le
  · have h : ∀ n : ℕ, ∃ z ∈ S, (n : ℝ) < z := fun n => by
      by_contra hc
      push Not at hc
      exact hb ⟨n, fun z hz => hc z hz⟩
    choose z hzS hz using h
    refine ⟨z, 0, hzS, fun s _ _ => ?_⟩
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    exact (Nat.le_ceil s).trans ((Nat.cast_le.2 hn).trans (hz n).le)

/-- **Proposition 6.3** (Krishna, pp. 94-96). In the first-price auction
`β^I(x) = ∫₀ˣ v(y, y) dL(y | x)`, with `L` from (6.7), is a symmetric equilibrium: when the others
follow `β^I`, the bid `β^I(x)` is optimal for a bidder with signal `x` against all alternative bids,
whether or not they are in the range of `β^I`. It is assumed that `v(x, x)` is strictly increasing
and that the regularity conditions `FirstPriceRegular` hold. Neither the densities nor `v` have to
be continuous. -/
theorem proposition_6_3 (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.IsSymmetricEq (firstPrice _ 0) (M.firstPriceBid v) := by
  intro i x hx b
  have hxc := M.types_subset hx
  have hprop := firstPriceBid_properties hv hR
  obtain ⟨hβ, -⟩ := hprop.2.2.2 hd
  have hP := M.isProbabilityMeasure_highestLaw hx
  set β := M.firstPriceBid v
  have h0c := M.zero_mem_closedSupport
  have h00 : 0 ≤ M.mimicProfit v x x := by
    have := mimicProfit_le hv hR hx h0c
    rwa [mimicProfit, Set.Ioc_self, setIntegral_empty] at this
  change (M.auction (firstPrice _ 0)).interim (fun _ => β) i x b ≤
    (M.auction (firstPrice _ 0)).interim (fun _ => β) i x (β x)
  rw [firstPrice_interim_bid hv hR hd hx i hxc]
  rcases lt_or_ge b 0 with hb | hb
  · rw [interim_of_lt_reserve (firstPrice_paysByHighest 0) _ i x hb]; exact h00
  rw [firstPrice_interim hv hR hd hx i hb]
  set S := M.below β b
  have hSm : MeasurableSet S := measurableSet_below hβ.monotoneOn b
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, setIntegral_empty]; exact h00
  obtain ⟨z, m, hzS, hz⟩ := exists_seq_cofinal hne
  have hvi := (integrable_v hv hx).1
  -- the loss from `b` instead of `β(z n)` is at most the integral over the signals above `z n`
  have hle : ∀ n, ∫ s in S, (v x s - b) ∂(M.highestLaw x) ≤
      M.mimicProfit v x x + ∫ s, (S ∩ Set.Ioi (z n)).indicator (v x) s ∂(M.highestLaw x) := by
    intro n
    have hzc := (hzS n).1
    have hz0 := (hprop.2.1 _ hzc).1
    have hsplit : S = {s | s ∈ closedSupport M.ω ∧ s < z n} ∪ (S ∩ Set.Ici (z n)) := by
      ext s
      constructor
      · intro hs
        rcases lt_or_ge s (z n) with h | h
        exacts [Or.inl ⟨hs.1, h⟩, Or.inr ⟨hs, h⟩]
      · rintro (hs | hs)
        exacts [⟨hs.1, (hβ hs.1 hzc hs.2).trans (hzS n).2⟩, hs.1]
    have hA : MeasurableSet {s | s ∈ closedSupport M.ω ∧ s < z n} :=
      (measurableSet_closedSupport _).inter measurableSet_Iio
    have hdisj : Disjoint {s | s ∈ closedSupport M.ω ∧ s < z n} (S ∩ Set.Ici (z n)) :=
      Set.disjoint_left.2 fun s h1 h2 => absurd h1.2 (not_lt.2 h2.2)
    have hi1 : Integrable (fun s => v x s - β (z n)) (M.highestLaw x) :=
      hvi.sub (integrable_const _)
    have hi2 : Integrable (fun s => v x s - b) (M.highestLaw x) := hvi.sub (integrable_const _)
    have hae : (S ∩ Set.Ici (z n) : Set ℝ) =ᵐ[M.highestLaw x] (S ∩ Set.Ioi (z n) : Set ℝ) :=
      by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1
          (M.highestLaw_absolutelyContinuous x (measure_singleton (z n)))] with s hs
        exact propext ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun h' => hs h'.symm⟩,
          fun h => ⟨h.1, Set.mem_Ici.2 (le_of_lt (Set.mem_Ioi.1 h.2))⟩⟩
    calc ∫ s in S, (v x s - b) ∂(M.highestLaw x)
        ≤ ∫ s in S, (v x s - β (z n)) ∂(M.highestLaw x) :=
          integral_mono hi2.integrableOn hi1.integrableOn fun s => by
            have := (hzS n).2; simp only; linarith
      _ = (∫ s in {s | s ∈ closedSupport M.ω ∧ s < z n}, (v x s - β (z n)) ∂(M.highestLaw x)) +
          ∫ s in S ∩ Set.Ici (z n), (v x s - β (z n)) ∂(M.highestLaw x) := by
        conv_lhs => rw [hsplit]
        exact setIntegral_union hdisj (hSm.inter measurableSet_Ici) hi1.integrableOn
          hi1.integrableOn
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [setIntegral_congr_set (closed_ae_eq_Ioc hzc x)]
          exact mimicProfit_le hv hR hx hzc
        · rw [setIntegral_congr_set hae, integral_indicator (hSm.inter measurableSet_Ioi)]
          exact integral_mono hi1.integrableOn hvi.integrableOn fun s => sub_le_self _ hz0
  have hlim : Tendsto (fun n => ∫ s, (S ∩ Set.Ioi (z n)).indicator (v x) s ∂(M.highestLaw x)) atTop
      (nhds (∫ _, (0 : ℝ) ∂(M.highestLaw x))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖v x s‖)
      (fun n => hvi.1.indicator (hSm.inter measurableSet_Ioi)) hvi.norm
      (fun n => .of_forall fun s => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (M.highestLaw_absolutelyContinuous x (measure_singleton m))] with s hs
    refine tendsto_const_nhds.congr' ?_
    by_cases hsS : s ∈ S
    · filter_upwards [hz s hsS hs] with n hn
      exact (Set.indicator_of_notMem (fun h => absurd h.2 (not_lt.2 hn)) _).symm
    · exact .of_forall fun n => (Set.indicator_of_notMem (fun h => hsS h.1) _).symm
  rw [integral_zero] at hlim
  simpa using ge_of_tendsto' (hlim.const_add (M.mimicProfit v x x)) hle

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-price auction with interdependent values

Krishna, *Auction Theory*, §6.2 (pp. 89-90) and p. 93.

* `proposition_6_1`: `β^II(x) = v(x, x)` is a symmetric equilibrium, against all real bids. The only
  hypothesis is that `x ↦ v(x, x)` is strictly increasing, which follows if `u` is strictly
  increasing in the own signal (`proposition_6_1_strictOwn`).
* `proposition_6_1_unique`: it is the only symmetric equilibrium in increasing strategies, at
  interior signals, if `x ↦ v(x, x)` is continuous there and the highest signal of the others falls
  into every neighbourhood of `x`, on both sides, with positive probability given `x`.
* `secondPrice_not_dominant`: `β^II` is not a dominant strategy as soon as some bidder's value can
  be below his bid.
* `secondPrice_noRegret_two`, `secondPrice_regret`: with two bidders there is no regret ex post.
  With more bidders there is, whenever a winner's value can be below the price.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The integral over a set on which a function is nonnegative, and outside which it is nonpositive,
is the largest among all sets. -/
theorem setIntegral_le_of_sign {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (iA : IntegrableOn g A μ)
    (iB : IntegrableOn g B μ) (h1 : ∀ s ∈ B, s ∉ A → 0 ≤ g s) (h2 : ∀ s ∈ A, s ∉ B → g s ≤ 0) :
    ∫ s in A, g s ∂μ ≤ ∫ s in B, g s ∂μ := by
  rw [← integral_indicator hA, ← integral_indicator hB]
  refine integral_mono ((integrable_indicator_iff hA).2 iA) ((integrable_indicator_iff hB).2 iB)
    fun s => ?_
  by_cases ha : s ∈ A <;> by_cases hb : s ∈ B
  · simp [ha, hb]
  · simpa [ha, hb] using h2 s ha hb
  · simpa [ha, hb] using h1 s hb ha
  · simp [ha, hb]

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- The price in the second-price auction is integrable where a bid wins. -/
theorem integrableOn_secondPrice {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport M.ω)) {t : ℝ}
    (ht : t ∈ M.types) (b : ℝ) :
    IntegrableOn (fun s => max 0 (β s)) (M.below β b) (M.highestLaw t) := by
  have := M.isProbabilityMeasure_highestLaw ht
  have hS := measurableSet_below hβ b
  refine Integrable.of_bound (C := max 0 b)
    ((aestronglyMeasurable_const (b := (0 : ℝ))).sup (aestronglyMeasurable_highestLaw hβ
      ht)).restrict
    ((ae_restrict_iff' hS).2 (.of_forall fun s hs => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le_max le_rfl hs.2.le

/-- The expected profit in the second-price auction (Krishna, p. 89):
`Π(b, t) = ∫_{β(s) < b} (v(t, s) - β(s)) dG(s | t)`. -/
theorem secondPrice_interim (hv : M.IsReducedValue v) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) {t : ℝ}
    (ht : t ∈ M.types) (i : Fin (k + 2)) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun s => v t s - β s) (M.below β b) (M.highestLaw t) ∧
    (M.auction (secondPrice _ 0)).interim (fun _ => β) i t b =
      ∫ s in M.below β b, (v t s - β s) ∂(M.highestLaw t) := by
  have hS := measurableSet_below hβ.monotoneOn b
  have h := interim_eq_setIntegral (secondPrice_paysByHighest 0) hv hβ ht i (b := b) hb
    (integrableOn_secondPrice hβ.monotoneOn ht b)
  have e : Set.EqOn (fun s => v t s - max 0 (β s)) (fun s => v t s - β s) (M.below β b) :=
    fun s hs => by simp only [max_eq_right (hβ0 s hs.1)]
  exact ⟨(h.1.sub (integrableOn_secondPrice hβ.monotoneOn ht b)).congr_fun e hS,
    h.2.trans (setIntegral_congr_fun hS e)⟩

/-- **Proposition 6.1** (Krishna, p. 89). In the second-price auction `β^II(x) = v(x, x)` is a
symmetric equilibrium: when the others follow `β^II`, the bid `v(x, x)` is optimal against all
alternative bids, for every type `x`. It is only assumed that `x ↦ v(x, x)` is strictly increasing
on `[0, ω]`. Here `v` is any function that satisfies (6.3), see `IsReducedValue`. -/
theorem proposition_6_1 (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.IsSymmetricEq (secondPrice _ 0) fun x => v x x := by
  intro i t ht b
  have htc := M.types_subset ht
  have h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ v s s := fun s hs => hv.nonneg hs hs
  obtain ⟨i1, e1⟩ := secondPrice_interim hv hd h0 ht i (h0 t htc)
  have hB := measurableSet_below (M := M) hd.monotoneOn (v t t)
  have hpos : ∀ s ∈ M.below (fun x => v x x) (v t t), 0 ≤ v t s - v s s := fun s hs =>
    sub_nonneg.2 (hv.mono s hs.1 t htc s hs.1 s hs.1 ((hd.lt_iff_lt hs.1 htc).1 hs.2).le le_rfl)
  rw [e1]
  rcases lt_or_ge b 0 with hb | hb
  · rw [interim_of_lt_reserve (secondPrice_paysByHighest 0) _ i t hb]
    exact setIntegral_nonneg hB hpos
  · obtain ⟨i2, e2⟩ := secondPrice_interim hv hd h0 ht i hb
    rw [e2]
    refine setIntegral_le_of_sign (measurableSet_below hd.monotoneOn b) hB i2 i1
      (fun s hs _ => hpos s hs) fun s hs hn => ?_
    have hle : t ≤ s := by
      by_contra h
      exact hn ⟨hs.1, hd hs.1 htc (not_le.1 h)⟩
    exact sub_nonpos.2 (hv.mono t htc s hs.1 s hs.1 s hs.1 hle le_rfl)

/-- **Proposition 6.1** under the book's assumption that a bidder's value is strictly increasing in
his own signal (Krishna, p. 85). -/
theorem proposition_6_1_strictOwn (hu : M.StrictOwn) (hd : M.HasPosDiag) :
    M.IsSymmetricEq (secondPrice _ 0) fun x => M.reducedValue x x :=
  proposition_6_1 isReducedValue_reducedValue
    (isReducedValue_reducedValue.strictMonoOn_diag hu.strictTogether hd)

/-- **Uniqueness** (Krishna, p. 90): if `β ≥ 0` is a strictly increasing symmetric equilibrium of
the second-price auction, then `β(x) = v(x, x)` for all `0 < x < ω`. It is assumed that `v(x, x)` is
continuous in `x`, and that given `X₁ = x` the highest signal `Y₁` of the others lies in every
interval `(a, x)` and `(x, c)` with positive probability. The strategy need not be continuous or
differentiable. -/
theorem proposition_6_1_unique (hv : M.IsReducedValue v)
    (hc : ContinuousOn (fun x => v x x) (openSupport M.ω))
    (hreg : ∀ x ∈ openSupport M.ω, x ∈ M.types ∧
      (∀ a < x, 0 < M.highestLaw x (Set.Ioo a x)) ∧ ∀ c > x, 0 < M.highestLaw x (Set.Ioo x c))
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s)
    (hE : M.IsSymmetricEq (secondPrice _ 0) β) : ∀ x ∈ openSupport M.ω, β x = v x x := by
  have hoc := openSupport_subset_closedSupport M.ω
  -- a strict loss on an interval of positive probability
  have key : ∀ x ∈ openSupport M.ω, ∀ g : ℝ → ℝ, ∀ a c : ℝ, 0 < M.highestLaw x (Set.Ioo a c) →
      IntegrableOn g (Set.Ioo a c) (M.highestLaw x) →
      (∀ s ∈ Set.Ioo a c, s ∈ closedSupport M.ω → g s < 0) →
      ∫ s in Set.Ioo a c, g s ∂(M.highestLaw x) < 0 := by
    intro x hx g a c hpos hi hg
    have hae : ∀ᵐ s ∂((M.highestLaw x).restrict (Set.Ioo a c)), g s < 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [M.ae_highestLaw (hreg x hx).1] with s hs hsI using hg s hsI hs.1
    have := (integral_pos_iff_support_of_nonneg_ae (μ := (M.highestLaw x).restrict (Set.Ioo a c))
      (f := fun s => -g s) (hae.mono fun s hs => by simpa using hs.le) hi.neg).2 (by
        refine lt_of_lt_of_le (by rwa [Measure.restrict_apply_univ] :
          0 < (M.highestLaw x).restrict (Set.Ioo a c) Set.univ) (measure_mono_ae ?_)
        filter_upwards [hae] with s hs _ using (neg_pos.2 hs).ne')
    rw [integral_neg] at this
    linarith
  -- comparison of the bids `β(a)` and `β(c)`
  have cmp : ∀ x ∈ openSupport M.ω, ∀ a ∈ closedSupport M.ω, ∀ c ∈ closedSupport M.ω, a < c →
      IntegrableOn (fun s => v x s - β s) (Set.Ioo a c) (M.highestLaw x) ∧
      (M.auction (secondPrice _ 0)).interim (fun _ => β) 0 x (β c) -
        (M.auction (secondPrice _ 0)).interim (fun _ => β) 0 x (β a) =
        ∫ s in Set.Ioo a c, (v x s - β s) ∂(M.highestLaw x) := by
    intro x hx a ha c hc' hac
    obtain ⟨i1, e1⟩ := secondPrice_interim hv hβ hβ0 (hreg x hx).1 0 (hβ0 c hc')
    obtain ⟨-, e2⟩ := secondPrice_interim hv hβ hβ0 (hreg x hx).1 0 (hβ0 a ha)
    have hBa := measurableSet_below (M := M) hβ.monotoneOn (β a)
    have hsub : M.below β (β a) ⊆ M.below β (β c) := fun s hs => ⟨hs.1, hs.2.trans (hβ ha hc' hac)⟩
    have hdiff : (M.below β (β c) \ M.below β (β a) : Set ℝ) =ᵐ[M.highestLaw x] Set.Ioo a c := by
      have h0 : M.highestLaw x {a} = 0 :=
        M.highestLaw_absolutelyContinuous x (measure_singleton a)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with s hs
      refine propext ?_
      rw [below_eq hβ hc', below_eq hβ ha]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨lt_of_le_of_ne (not_lt.1 fun h => h3 ⟨h1, h⟩) fun h => hs h.symm, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨(ordConnected_closedSupport _).out ha hc' ⟨h1.le, h2.le⟩, h2⟩,
          fun h => absurd h.2 (not_lt.2 h1.le)⟩
    refine ⟨(integrableOn_congr_set_ae hdiff).1 (i1.mono_set Set.sdiff_subset), ?_⟩
    rw [e1, e2, ← setIntegral_congr_set hdiff, setIntegral_sdiff hBa i1 hsub]
  have hA : ∀ x ∈ openSupport M.ω, ∀ z ∈ closedSupport M.ω, z < x → β z ≤ v x x := by
    intro x hx z hz hzx
    by_contra hcon
    obtain ⟨i1, e1⟩ := cmp x hx z hz x (hoc hx) hzx
    have := key x hx _ z x ((hreg x hx).2.1 z hzx) i1 fun s hs hsc => by
      have h1 := hβ hz hsc hs.1
      have h2 := hv.mono x (hoc hx) x (hoc hx) s hsc x (hoc hx) le_rfl hs.2.le
      linarith [not_le.1 hcon]
    have h3 := hE 0 x (hreg x hx).1 (β z)
    unfold auction at e1
    unfold auction at h3
    linarith
  have hB : ∀ x ∈ openSupport M.ω, ∀ z ∈ closedSupport M.ω, x < z → v x x ≤ β z := by
    intro x hx z hz hxz
    by_contra hcon
    obtain ⟨i1, e1⟩ := cmp x hx x (hoc hx) z hz hxz
    have := key x hx (fun s => β s - v x s) x z ((hreg x hx).2.2 z hxz)
      (i1.neg.congr (.of_forall fun s => by simp)) fun s hs hsc => by
      have h1 := hβ hsc hz hs.2
      have h2 := hv.mono x (hoc hx) x (hoc hx) x (hoc hx) s hsc le_rfl hs.1.le
      linarith [not_le.1 hcon]
    have h3 := hE 0 x (hreg x hx).1 (β z)
    have h4 : ∫ s in Set.Ioo x z, (β s - v x s) ∂(M.highestLaw x) =
        -∫ s in Set.Ioo x z, (v x s - β s) ∂(M.highestLaw x) := by
      rw [← integral_neg]; simp
    unfold auction at e1
    unfold auction at h3
    linarith
  intro x hx
  have hcx : ContinuousAt (fun x => v x x) x :=
    hc.continuousAt ((isOpen_openSupport _).mem_nhds hx)
  have hopen := (isOpen_openSupport M.ω).mem_nhds hx
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hcx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy hyo
    exact hA y hyo x (hoc hx) hy
  · refine le_of_tendsto (hcx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy hyo
    exact hB y hyo x (hoc hx) hy

/-! ### Dominance and regret -/

/-- **Not a dominant strategy** (Krishna, pp. 89-90): suppose that at some profile of signals bidder
`i`'s value is below his equilibrium bid `v(x_i, x_i)`. Then `β^II` is not always optimal, and in
particular not dominant: if the others bid an amount between the two, bidder `i` wins at a loss. -/
theorem secondPrice_not_dominant {i : Fin (k + 2)}
    {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) M.ω) (h : M.val i x < v (x i) (x i)) :
    ¬ (M.auction (secondPrice _ 0)).IsAlwaysOptimal i (fun x => v x x) ∧
      ¬ (M.auction (secondPrice _ 0)).IsDominant i fun x => v x x := by
  have hval : 0 ≤ M.val i x := M.u_nonneg ((ownFirst_mem_cube i).2 hx)
  obtain ⟨a, ha1, ha2⟩ := exists_between h
  have key : ¬ (M.auction (secondPrice _ 0)).IsAlwaysOptimal i fun x => v x x := by
    intro hopt
    have h1 := hopt x (fun _ => a) (-1)
    have hr : ∀ b : ℝ, highestRival (Function.update (fun _ : Fin (k + 2) => a) i b) i = a :=
      fun b => by
        rw [highestRival_update]
        obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun _ : Fin (k + 2) => a) i
        exact hj
    have e1 : (M.auction (secondPrice _ 0)).payoff i
        (Function.update (fun _ => a) i (-1)) x = 0 :=
      payoff_of_lt_reserve (secondPrice_paysByHighest 0) _ i
        (by rw [Function.update_self]; exact neg_one_lt_zero) _
    have e2 : (M.auction (secondPrice _ 0)).payoff i
        (Function.update (fun _ => a) i (v (x i) (x i))) x = M.val i x - a := by
      refine (secondPrice_payoff 0 _ i _).trans ?_
      rw [hr, max_eq_right (hval.trans ha1.le), winProb_of_forall_lt, one_mul]
      · rw [Function.update_self]; exact hval.trans (ha1.trans ha2).le
      · intro j hj
        rw [Function.update_self, Function.update_of_ne hj]; exact ha2
    rw [e1, e2] at h1
    linarith
  exact ⟨key, fun hdom => key hdom.isAlwaysOptimal⟩

/-- The payoffs when the others follow a strictly increasing strategy and nobody has the same
signal. -/
theorem payoff_equilibrium {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω)) (hr : ∀ s ∈ closedSupport M.ω,
      A.reserve ≤ β s) {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) M.ω) (i : Fin (k + 2))
    (h : highestRival x i < x i) (V : ℝ) :
    A.payoff (fun j => β (x j)) i V = V - p (β (x i)) (β (highestRival x i)) := by
  have hlt : ∀ j, j ≠ i → x j < x i := (highestRival_lt_iff x i _).1 h
  have h1 := payoff_of_no_tie hA hβ.monotoneOn hx i (hr _ (mem_cube.1 hx i))
    (fun j hj he => (hlt j hj).ne (hβ.injOn (mem_cube.1 hx j) (mem_cube.1 hx i) he)) V
  rw [Function.update_eq_self i (fun j => β (x j))] at h1
  rw [h1, Set.indicator_of_mem]
  exact ⟨highestRival_mem hx i, hβ (highestRival_mem hx i) (mem_cube.1 hx i) h⟩

/-- **Regret in the second-price auction** (Krishna, p. 93): if bidder `i` has the highest signal
and his value is below the price `v(y₁, y₁)`, where `y₁` is the highest signal of the others, then
`β^II` is not optimal for him once the signals are known. Such profiles exist in general when there
are three or more bidders, for instance in `uniformAverage_regret`; with two bidders there are
none. -/
theorem secondPrice_regret (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ cube (k + 2) M.ω) {i : Fin (k + 2)} (h1 : highestRival x i < x i)
    (h2 : M.val i x < v (highestRival x i) (highestRival x i)) :
    (M.auction (secondPrice _ 0)).payoff i (playAt (fun _ x => v x x) x) x <
        (M.auction (secondPrice _ 0)).payoff i
          (Function.update (playAt (fun _ x => v x x) x) i (-1)) x ∧
      ¬ (M.auction (secondPrice _ 0)).NoRegret (fun _ x => v x x) ∧
      ¬ (M.auction (secondPrice _ 0)).IsExPost fun _ x => v x x := by
  have e1 : (M.auction (secondPrice _ 0)).payoff i
      (Function.update (playAt (fun _ x => v x x) x) i (-1)) x = 0 :=
    payoff_of_lt_reserve (secondPrice_paysByHighest 0) _ i
      (by rw [Function.update_self]; exact neg_one_lt_zero) _
  have e2 : (M.auction (secondPrice _ 0)).payoff i (playAt (fun _ x => v x x) x) x < 0 := by
    have h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ v s s := fun s hs => hv.nonneg hs hs
    refine lt_of_eq_of_lt (payoff_equilibrium (secondPrice_paysByHighest 0) hd h0 hx i h1 _) ?_
    rw [max_eq_right (h0 _ (highestRival_mem hx i))]
    linarith
  rw [e1]
  have key : ¬ (M.auction (secondPrice _ 0)).NoRegret fun _ x => v x x := fun hn =>
    absurd (hn i x (-1)) (by rw [e1]; exact not_le.2 e2)
  exact ⟨e2, key, fun h => key h.2⟩

/-- **Two bidders**: there is no regret in the second-price auction. For all signals in `[0, ω]`,
the bid `β^II(x) = v(x, x) = u(x, x)` is optimal even if the signals are known, and even if `β^II`
is only nondecreasing. So the claim on p. 93 that the equilibrium is not an ex post equilibrium
needs three bidders, as the book says. -/
theorem secondPrice_noRegret_two (M : SymmetricModel 0) {x : Fin 2 → ℝ} (hx : x ∈ cube 2 M.ω)
    (i : Fin 2) (b : ℝ) :
    (M.auction (secondPrice _ 0)).payoff i
        (Function.update (playAt (fun _ t => M.u (Fin.cons t fun _ => t)) x) i b) x ≤
      (M.auction (secondPrice _ 0)).payoff i
        (playAt (fun _ t => M.u (Fin.cons t fun _ => t)) x) x := by
  set β : ℝ → ℝ := fun t => M.u (Fin.cons t fun _ => t)
  have hβ : MonotoneOn β (closedSupport M.ω) :=
    (isReducedValue_two M).monotoneOn_diag
  have hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s := fun s hs => (isReducedValue_two M).nonneg hs hs
  have hy := highestRival_mem hx i
  set y := highestRival x i with hydef
  have hval : M.val i x = M.u (Fin.cons (x i) fun _ => y) := by
    refine congrArg M.u (funext fun l => ?_)
    refine Fin.cases rfl (fun l => ?_) l
    change i.removeNth x l = y
    rw [hydef, highestRival_eq_orderStat]
    exact le_antisymm (le_orderStat_one _ l) ((orderStat_one_le_iff _ _).2 fun j => by
      rw [show j = l from Fin.ext (by omega)])
  have hP : highestRival (playAt (fun _ => β) x) i = β y := highestRival_comp hβ hx i
  -- the payoff from any bid is a fraction of `V - price`
  have e : ∀ a : Fin 2 → ℝ, highestRival a i = β y → (M.auction (secondPrice _ 0)).payoff i a x =
      winProb 0 a i * (M.val i x - β y) := fun a ha => by
    refine (secondPrice_payoff 0 a i _).trans ?_
    rw [ha, max_eq_right (hβ0 y hy)]
  rw [e _ (by rw [highestRival_update]; exact hP), e _ hP]
  have hxi := mem_cube.1 hx i
  have hself : playAt (fun _ => β) x i = β (x i) := rfl
  rcases lt_trichotomy (β (x i)) (β y) with h | h | h
  · have hlt : x i ≤ y := by
      by_contra hn; exact absurd h (not_lt.2 (hβ hy hxi (not_le.1 hn).le))
    have hle : M.val i x ≤ β y := by
      rw [hval]
      exact (isReducedValue_two M).mono _ hxi _ hy _ hy _ hy hlt le_rfl
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq (playAt (fun _ => β) x) i
    rw [winProb_of_lt (i := i) (j := j) (b := playAt (fun _ => β) x)
      (by rw [hself, ← hj, hP]; exact h), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) (sub_nonpos.2 hle)
  · have hz : M.val i x = β y := by
      rw [hval]
      rcases le_total (x i) y with h' | h'
      · refine le_antisymm ((isReducedValue_two M).mono _ hxi _ hy _ hy _ hy h' le_rfl) ?_
        rw [← h]
        exact (isReducedValue_two M).mono _ hxi _ hxi _ hxi _ hy le_rfl h'
      · refine le_antisymm ?_ ((isReducedValue_two M).mono _ hy _ hxi _ hy _ hy h' le_rfl)
        rw [← h]
        exact (isReducedValue_two M).mono _ hxi _ hxi _ hy _ hxi le_rfl h'
    rw [hz]; simp
  · have hlt : y ≤ x i := by
      by_contra hn; exact absurd h (not_lt.2 (hβ hxi hy (not_le.1 hn).le))
    have hle : β y ≤ M.val i x := by
      rw [hval]
      exact (isReducedValue_two M).mono _ hy _ hxi _ hy _ hy hlt le_rfl
    rw [winProb_of_forall_lt (i := i) (b := playAt (fun _ => β) x) (hβ0 _ hxi)
      ((highestRival_lt_iff _ i _).1 (by rw [hP]; exact h)), one_mul]
    exact mul_le_of_le_one_left (sub_nonneg.2 hle) (winProb_le_one _ _ _)

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expected revenues as averages over a bidder's payments

Krishna, *Auction Theory*, §6.5 (pp. 97-99).

* `payIf q`: the payment of the first bidder if he has the highest signal, as a function of the
  profile; `englishPay M`: the same for the English auction, `u(Y₁, Y₁, Y₂, ..., Y_{N-1})`.
* `expRevenue_eq`, `englishRevenue_eq`: the expected revenue in the equilibrium of the game is `N`
  times the expected payment of a bidder.
* `integral_payIf`: given the own signal `t` this payment has the mean `∫_{s < t} q(t, s) dG(s |
  t)`.
* `integral_mono_of_interim`: comparing the payments type by type.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- A nondecreasing function on `[0, ω]`, extended by zero, is Borel measurable. -/
theorem measurable_indicator_of_monotoneOn {ω : EReal} {β : ℝ → ℝ}
    (hβ : MonotoneOn β (closedSupport ω)) : Measurable ((closedSupport ω).indicator β) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {s | s ∈ closedSupport ω ∧ β s ≤ c} :=
    Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => by
      have h := (ordConnected_closedSupport ω).out hx.1 hy.1 hz
      exact ⟨h, (hβ h hy.1 hz.2).trans hy.2⟩⟩
  have h2 : (closedSupport ω).indicator β ⁻¹' Set.Iic c =
      {s | s ∈ closedSupport ω ∧ β s ≤ c} ∪ ((closedSupport ω)ᶜ ∩ {_s | 0 ≤ c}) := by
    ext s
    by_cases hs : s ∈ closedSupport ω
    · rw [Set.mem_preimage, Set.indicator_of_mem hs]
      exact ⟨fun h => Or.inl ⟨hs, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hs h.1⟩
    · rw [Set.mem_preimage, Set.indicator_of_notMem hs]
      exact ⟨fun h => Or.inr ⟨hs, h⟩, fun h => h.elim (fun h => absurd h.1 hs) fun h => h.2⟩
  rw [h2]
  exact h1.union ((measurableSet_closedSupport ω).compl.inter (MeasurableSet.const _))

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k}

/-- The highest of the others' signals in a profile with the own signal first. -/
noncomputable def topOther (y : Fin (k + 2) → ℝ) : ℝ := orderStat 1 (Fin.tail y)

theorem measurable_topOther : Measurable (topOther : (Fin (k + 2) → ℝ) → ℝ) :=
  (measurable_orderStat 1).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem topOther_cons (t : ℝ) (w : Fin (k + 1) → ℝ) :
    topOther (Fin.cons t w : Fin (k + 2) → ℝ) = orderStat 1 w := by
  rw [topOther, Fin.tail_cons]

theorem topOther_ownFirst (i : Fin (k + 2)) (x : Fin (k + 2) → ℝ) :
    topOther (ownFirst i x) = highestRival x i := by
  rw [highestRival_eq_orderStat, ownFirst, topOther_cons]

/-- The payment `q(x₁, Y₁)` of bidder `1` if he has the highest signal, and `0` otherwise. -/
noncomputable def payIf (q : ℝ → ℝ → ℝ) (y : Fin (k + 2) → ℝ) : ℝ :=
  if topOther y < y 0 then q (y 0) (topOther y) else 0

/-- The payment of bidder `1` in the English auction: `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` if he has the
highest signal, and `0` otherwise. -/
noncomputable def englishPay (M : SymmetricModel k) (y : Fin (k + 2) → ℝ) : ℝ :=
  if topOther y < y 0 then M.u (Fin.cons (topOther y) (Fin.tail y)) else 0

theorem measurable_payIf {q : ℝ → ℝ → ℝ} (hq : Measurable fun p : ℝ × ℝ => q p.1 p.2) :
    Measurable (payIf q : (Fin (k + 2) → ℝ) → ℝ) :=
  Measurable.ite (measurableSet_lt measurable_topOther (measurable_pi_apply 0))
    (hq.comp ((measurable_pi_apply 0).prodMk measurable_topOther)) measurable_const

theorem measurable_consTop : Measurable fun y : Fin (k + 2) → ℝ =>
    (Fin.cons (topOther y) (Fin.tail y) : Fin (k + 2) → ℝ) := by
  have h : Measurable fun y : Fin (k + 2) → ℝ => (topOther y, Fin.tail y) :=
    measurable_topOther.prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  exact (measurable_fin_cons (k + 1)).comp h

theorem measurable_englishPay : Measurable (M.englishPay) :=
  Measurable.ite (measurableSet_lt measurable_topOther (measurable_pi_apply 0))
    (M.u_meas.comp measurable_consTop) measurable_const

/-- Almost surely the signals lie in `[0, ω]` and are pairwise different. -/
theorem ae_law_injective : ∀ᵐ x ∂M.law, x ∈ cube (k + 2) M.ω ∧ Function.Injective x :=
  M.ae_law_mem_cube.and (M.law_absolutelyContinuous.ae_le (ae_injective_pi (k + 2)))

theorem highestRival_ne {x : Fin (k + 2) → ℝ} (hx : Function.Injective x) (i : Fin (k + 2)) :
    highestRival x i ≠ x i := by
  obtain ⟨j, hj, he⟩ := exists_highestRival_eq x i
  rw [he]; exact hx.ne hj

theorem topOther_mem {y : Fin (k + 2) → ℝ} (hy : y ∈ cube (k + 2) M.ω) :
    topOther y ∈ closedSupport M.ω := by
  have := highestRival_mem hy 0
  rwa [← topOther_ownFirst, ownFirst_first] at this

/-- The expected revenue as a sum over the bidders' payments, each of which has the same
expectation. -/
theorem integral_sum_ownFirst {g : (Fin (k + 2) → ℝ) → ℝ} (hg : Measurable g)
    (hi : Integrable g M.law) :
    ∫ x, ∑ i, g (ownFirst i x) ∂M.law = (k + 2) * ∫ x, g x ∂M.law := by
  have h1 : ∀ i : Fin (k + 2), Integrable (fun x => g (ownFirst i x)) M.law := fun i =>
    (M.measurePreserving_ownFirst i).integrable_comp_of_integrable hi
  have h2 : ∀ i : Fin (k + 2), ∫ x, g (ownFirst i x) ∂M.law = ∫ x, g x ∂M.law := fun i => by
    conv_rhs => rw [← (M.measurePreserving_ownFirst i).map_eq]
    exact (integral_map (measurable_ownFirst i).aemeasurable hg.aestronglyMeasurable).symm
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem measurable_payRule {ω : EReal} {p : ℝ → ℝ → ℝ} (hp : Measurable fun a : ℝ × ℝ => p a.1 a.2)
    {β : ℝ → ℝ} (hβ : MonotoneOn β (closedSupport ω)) :
    Measurable fun a : ℝ × ℝ => p ((closedSupport ω).indicator β a.1)
      ((closedSupport ω).indicator β a.2) := by
  have hm := measurable_indicator_of_monotoneOn hβ
  have h : Measurable fun a : ℝ × ℝ => ((closedSupport ω).indicator β a.1,
      (closedSupport ω).indicator β a.2) := (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  exact hp.comp h

/-- **Expected revenue of a sealed-bid auction** in a symmetric equilibrium `β` that is strictly
increasing: `N` times the expected payment of a bidder. -/
theorem expRevenue_eq {A : Format (Fin (k + 2))} {p : ℝ → ℝ → ℝ} (hA : PaysByHighest A p)
    (hp : Measurable fun a : ℝ × ℝ => p a.1 a.2) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s)
    (hi : Integrable (payIf fun t s => p ((closedSupport M.ω).indicator β t)
      ((closedSupport M.ω).indicator β s)) M.law) :
    M.expRevenue A β = (k + 2) * ∫ y, payIf (fun t s => p ((closedSupport M.ω).indicator β t)
      ((closedSupport M.ω).indicator β s)) y ∂M.law := by
  rw [← integral_sum_ownFirst (measurable_payIf (measurable_payRule hp hβ.monotoneOn)) hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_law_injective] with x ⟨hx, hinj⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi := mem_cube.1 hx i
  have hy := highestRival_mem hx i
  unfold payIf Format.payment
  rw [topOther_ownFirst, ownFirst_zero, hA.lose, hA.win, mul_zero, add_zero,
    highestRival_comp hβ.monotoneOn hx]
  simp only [Set.indicator_of_mem hxi, Set.indicator_of_mem hy]
  rcases lt_or_gt_of_ne (highestRival_ne hinj i) with h | h
  · simp only [h, ↓reduceIte]
    rw [winProb_of_forall_lt (b := fun j => β (x j)) (hr _ hxi) fun j hj =>
      hβ (mem_cube.1 hx j) hxi ((highestRival_lt_iff x i _).1 h j hj), one_mul]
  · simp only [not_lt.2 h.le, ↓reduceIte]
    obtain ⟨j, -, he⟩ := exists_highestRival_eq x i
    rw [he] at h
    rw [winProb_of_lt (b := fun j => β (x j)) (j := j) (hβ hxi (mem_cube.1 hx j) h), zero_mul]

/-- The expected revenue of the English auction when all bidders follow (6.4)-(6.5). -/
noncomputable def englishRevenue (M : SymmetricModel k) : ℝ :=
  ∫ x, ∑ i, (englishOutcome (M.englishProfile x)).1 i * (englishOutcome (M.englishProfile x)).2
    ∂M.law

theorem englishPay_le {y : Fin (k + 2) → ℝ} (hy : y ∈ cube (k + 2) M.ω) :
    0 ≤ M.englishPay y ∧ M.englishPay y ≤ M.u y := by
  unfold englishPay
  split_ifs with h
  · have hm : (Fin.cons (topOther y) (Fin.tail y) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
      cons_mem_cube.2 ⟨topOther_mem hy, mem_cube.2 fun j => mem_cube.1 hy _⟩
    refine ⟨M.u_nonneg hm, M.u_mono hm hy ?_⟩
    conv_rhs => rw [← Fin.cons_self_tail y]
    exact Fin.cons_le_cons.2 ⟨h.le, le_rfl⟩
  · exact ⟨le_rfl, M.u_nonneg hy⟩

/-- Integrability of `u(X)` under the law of the signals. -/
theorem integrable_u_law : Integrable M.u M.law := by
  rw [law, integrable_withDensity_iff_integrable_smul' M.f_meas.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine M.u_int.congr (.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (M.f_nonneg x), smul_eq_mul, mul_comm]

theorem integrable_englishPay : Integrable M.englishPay M.law := by
  refine integrable_u_law.mono measurable_englishPay.aestronglyMeasurable ?_
  filter_upwards [M.ae_law_mem_cube] with y hy
  obtain ⟨h1, h2⟩ := englishPay_le hy
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
  exact h2

/-- **Expected revenue of the English auction**: `N` times the expected payment of a bidder, who
pays `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` if he has the highest signal (Krishna, p. 98). -/
theorem englishRevenue_eq (hu : M.StrictTogether) :
    M.englishRevenue = (k + 2) * ∫ y, M.englishPay y ∂M.law := by
  rw [← integral_sum_ownFirst measurable_englishPay integrable_englishPay]
  refine integral_congr_ae ?_
  filter_upwards [ae_law_injective] with x ⟨hx, hinj⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := englishOutcome_englishBid hu hx i
  unfold englishPay
  rw [topOther_ownFirst, ownFirst_zero]
  rcases lt_or_gt_of_ne (highestRival_ne hinj i) with h | h
  · simp only [h, ↓reduceIte]
    rw [h1 h, one_mul, h3 (by rw [h1 h]; exact one_ne_zero), val]
    congr 1
    unfold ownFirst
    rw [Function.update_self, Fin.removeNth_update, Fin.tail_cons]
  · simp only [not_lt.2 h.le, ↓reduceIte]
    rw [h2 h, zero_mul]

/-! ### Averages given the own signal -/

/-- The expected payment given the own signal `t`: `∫_{s < t} q(t, s) dG(s | t)`. -/
theorem integral_payIf {q : ℝ → ℝ → ℝ} (hq : Measurable fun p : ℝ × ℝ => q p.1 p.2) (t : ℝ) :
    ∫ w, payIf q (Fin.cons t w : Fin (k + 2) → ℝ) ∂(M.belief t) =
      ∫ s in Set.Iio t, q t s ∂(M.highestLaw t) := by
  have hm : Measurable ((Set.Iio t).indicator (q t)) :=
    (hq.comp measurable_prodMk_left).indicator measurableSet_Iio
  rw [← integral_indicator measurableSet_Iio, highestLaw,
    integral_map (measurable_orderStat 1).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [payIf, topOther_cons, Fin.cons_zero, Set.indicator, Set.mem_Iio]

/-- **Comparison type by type** (the argument on p. 98): if for every type `t` the conditional
expectation of `g ≥ 0` is at most that of `g'`, then `E[g(X)] ≤ E[g'(X)]`. -/
theorem integral_mono_of_interim {g g' : (Fin (k + 2) → ℝ) → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hi' : Integrable g' M.law)
    (hs : ∀ t ∈ M.types, Integrable (fun w => g (Fin.cons t w)) (M.belief t))
    (h : ∀ t ∈ M.types, ∫ w, g (Fin.cons t w) ∂(M.belief t) ≤
      ∫ w, g' (Fin.cons t w) ∂(M.belief t)) :
    Integrable g M.law ∧ ∫ x, g x ∂M.law ≤ ∫ x, g' x ∂M.law := by
  have hty := M.ae_mem_types 0
  have hof : ∀ g : (Fin (k + 2) → ℝ) → ℝ, (fun x => g (ownFirst 0 x)) = g := fun g => by
    funext x; rw [ownFirst_first]
  obtain ⟨j1, j2⟩ := M.integral_law_eq 0 (h := g') (by rw [hof]; exact hi')
  rw [hof] at j2
  have hlin : ∫⁻ x, ENNReal.ofReal (g x) ∂M.law =
      ∫⁻ t, ENNReal.ofReal (∫ w, g (Fin.cons t w) ∂(M.belief t)) ∂(M.law.map fun x => x 0) := by
    have hspec := M.signals.post_spec 0
    have := hspec.markov
    have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂M.law =
        ∫⁻ t, ∫⁻ x, ENNReal.ofReal (g x) ∂(M.signals.post 0 t) ∂(M.law.map fun x => x 0) := by
      conv_lhs => rw [← show (M.law.map fun x => x 0).bind (M.signals.post 0) = M.law from
        hspec.average]
      exact Measure.lintegral_bind (M.signals.post 0).measurable.aemeasurable
        hg.ennreal_ofReal.aemeasurable
    rw [h1]
    refine lintegral_congr_ae (hty.mono fun t ht => ?_)
    have h2 := M.integral_post ht 0 g
    have h3 := (M.integrable_post_iff ht 0 g).2 (hs t ht)
    rw [hof] at h2 h3
    simp only
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h3 (.of_forall hg0)]
  have hi : Integrable g M.law := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hg0), hlin]
    exact (lintegral_mono_ae (hty.mono fun t ht => ENNReal.ofReal_le_ofReal (h t ht))).trans_lt
      j1.lintegral_lt_top
  refine ⟨hi, ?_⟩
  obtain ⟨j3, j4⟩ := M.integral_law_eq 0 (h := g) (by rw [hof]; exact hi)
  rw [hof] at j4
  rw [j2, j4]
  exact integral_mono_ae j3 j1 (hty.mono fun t ht => h t ht)

/-- A bounded payment rule has an expectation given the own signal. -/
theorem integrable_payIf {q : ℝ → ℝ → ℝ} (hq : Measurable fun p : ℝ × ℝ => q p.1 p.2) {t C : ℝ}
    (ht : t ∈ M.types) (h : ∀ s < t, |q t s| ≤ C) (hC : 0 ≤ C) :
    Integrable (fun w => payIf q (Fin.cons t w : Fin (k + 2) → ℝ)) (M.belief t) := by
  have := M.isProbabilityMeasure_belief ht
  refine Integrable.of_bound (C := C) ((measurable_payIf hq).comp ((measurable_fin_cons (k +
      1)).comp
    measurable_prodMk_left)).aestronglyMeasurable (.of_forall fun w => ?_)
  simp only [payIf, topOther_cons, Fin.cons_zero]
  split_ifs with hlt
  · exact h _ hlt
  · simpa using hC

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue comparisons

Krishna, *Auction Theory*, §6.5 (pp. 97-101).

* `equation_6_8`: `v(y, y) ≤ E[u(Y₁, Y₁, Y₂, ..., Y_{N-1}) | X₁ = x, Y₁ = y]` for `y ≤ x`.
* `proposition_6_4`: the English auction yields at least the revenue of the second-price auction.
* `lowerCdf` is `K(· | x)` of (6.9); `lowerCdf_le_lossCdf`: `K(· | x)` dominates `L(· | x)`.
* `proposition_6_5`: the second-price auction yields at least the revenue of the first-price
  auction, and a bidder with any signal `x` pays more on average on winning.
* `proposition_6_6`: the ranking of the three auctions.
* `claim_6_equality_*`: the English and the second-price auction yield the same with private values,
  with independent signals, and with two bidders.
* `claim_6_winners_curse_firstPrice`, `claim_6_winners_curse_secondPrice`: on winning, the bid and
  the expected price are below the expected value conditional on winning (pp. 100-101).
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

/-- Higher distribution functions give lower means of a nondecreasing bounded function; for laws
without atoms on the line. -/
theorem integral_le_of_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ ≪ volume) (hν : ν ≪ volume) (h : ∀ y, ν.real (Set.Iic y) ≤ μ.real (Set.Iic y))
    {W : ℝ → ℝ} (hW : Monotone W) (hW0 : ∀ y, 0 ≤ W y) (hi : Integrable W ν) :
    Integrable W μ ∧ ∫ y, W y ∂μ ≤ ∫ y, W y ∂ν := by
  have hup : ∀ U : Set ℝ, IsUpperSet U → μ U ≤ ν U := by
    intro U hU
    rcases U.eq_empty_or_nonempty with he | hne
    · simp [he]
    by_cases hb : BddBelow U
    · have hae : ∀ ρ : Measure ℝ, ρ ≪ volume → U =ᵐ[ρ] Set.Ioi (sInf U) := fun ρ hρ => by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hρ (measure_singleton (sInf U)))] with y hy
        refine propext ⟨fun h => lt_of_le_of_ne (csInf_le hb h) fun h' => hy h'.symm, fun h => ?_⟩
        obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne h
        exact hU hzy.le hz
      rw [measure_congr (hae μ hμ), measure_congr (hae ν hν), ← Set.compl_Iic,
        prob_compl_eq_one_sub measurableSet_Iic, prob_compl_eq_one_sub measurableSet_Iic]
      refine tsub_le_tsub_left ?_ 1
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h _)
    · have : U = Set.univ := Set.eq_univ_of_forall fun y => by
        by_contra hy
        exact hb ⟨y, fun z hz => le_of_not_ge fun hzy => hy (hU hzy hz)⟩
      simp [this]
  have hlin : ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (W y) ∂ν := by
    rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hW0) hW.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν (.of_forall hW0) hW.measurable.aemeasurable]
    exact lintegral_mono fun t => hup _ fun a b hab ha => lt_of_lt_of_le ha (hW hab)
  have hiμ : Integrable W μ := ⟨hW.measurable.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hW0)]
    exact hlin.trans_lt hi.lintegral_lt_top⟩
  refine ⟨hiμ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiμ (.of_forall hW0),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hW0)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hW0)).1 hlin

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-! ### The English and the second-price auction -/

/-- The function `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` of the profile. -/
noncomputable def lastExit (M : SymmetricModel k) (y : Fin (k + 2) → ℝ) : ℝ :=
  M.u (Fin.cons (topOther y) (Fin.tail y))

theorem isValueLike_lastExit : M.IsValueLike M.lastExit := by
  have hmem : ∀ y ∈ cube (k + 2) M.ω,
      (Fin.cons (topOther y) (Fin.tail y) : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := fun y hy =>
    cons_mem_cube.2 ⟨topOther_mem hy, mem_cube.2 fun j => mem_cube.1 hy _⟩
  refine ⟨M.u_meas.comp measurable_consTop, fun σ x y => ?_, fun x hx y hy hxy => ?_,
    fun x hx => M.u_nonneg (hmem x hx)⟩
  · unfold lastExit
    rw [topOther_cons, topOther_cons, Fin.tail_cons, Fin.tail_cons, M.u_symm,
      show (y ∘ σ) = fun j => y (σ j) from rfl, orderStat_comp_equiv σ 1 y]
  · refine M.u_mono (hmem x hx) (hmem y hy) (Fin.cons_le_cons.2 ⟨?_, fun j => hxy _⟩)
    exact (orderStat_one_le_iff _ _).2 fun j => (hxy _).trans (le_orderStat_one (Fin.tail y) j)

/-- On `Y₁ = s ≥ X₂, ..., X_N` the value of `lastExit` is `u(s, s, ...)`. -/
theorem lastExit_cons (t : ℝ) {s : ℝ} {z : Fin k → ℝ} (hz : z ∈ Set.Iic fun _ => s) :
    M.lastExit (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) =
      M.u (Fin.cons s (Fin.cons s z : Fin (k + 1) → ℝ)) := by
  unfold lastExit
  rw [topOther_cons, Fin.tail_cons, orderStat_one_cons hz]

/-- **Equation (6.8)** (Krishna, p. 97): for `y ≤ x`,
`v(y, y) = E[u(Y₁, Y₁, ..., Y_{N-1}) | X₁ = y, Y₁ = y] ≤ E[u(Y₁, Y₁, ..., Y_{N-1}) | X₁ = x, Y₁ =
y]`, at pairs with positive joint density. -/
theorem equation_6_8 (hv : M.IsReducedValue v) {x y : ℝ} (h : (y, y) ∈ M.pairs)
    (h' : (x, y) ∈ M.pairs) (hyx : y ≤ x) :
    v y y = M.condVal M.lastExit y y ∧
      M.condVal M.lastExit y y ≤ M.condVal M.lastExit x y := by
  refine ⟨?_, isValueLike_lastExit.condVal_mono h h' hyx le_rfl⟩
  rw [hv.eq_condVal _ _ h]
  exact condVal_congr fun z hz _ => (lastExit_cons y hz).symm

/-- The payment rule of the second-price auction in equilibrium. -/
noncomputable def secondPay (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (_t s : ℝ) : ℝ :=
  max 0 ((closedSupport M.ω).indicator (fun x => v x x) s)

theorem measurable_max_snd : Measurable fun a : ℝ × ℝ => max (0 : ℝ) a.2 :=
  measurable_const.max measurable_snd

theorem measurable_secondPay (hv : M.IsReducedValue v) :
    Measurable fun a : ℝ × ℝ => M.secondPay v a.1 a.2 :=
  measurable_payRule (p := fun _ y => max 0 y) measurable_max_snd hv.monotoneOn_diag

theorem secondPay_nonneg (t s : ℝ) : 0 ≤ M.secondPay v t s := le_max_left _ _

theorem secondPay_eq (hv : M.IsReducedValue v) (t : ℝ) {s : ℝ} (hs : s ∈ closedSupport M.ω) :
    M.secondPay v t s = v s s := by
  rw [secondPay, Set.indicator_of_mem hs, max_eq_right (hv.nonneg hs hs)]

theorem payIf_nonneg {q : ℝ → ℝ → ℝ} (hq : ∀ t s, 0 ≤ q t s) (y : Fin (k + 2) → ℝ) :
    0 ≤ payIf q y := by
  unfold payIf; split_ifs
  exacts [hq _ _, le_rfl]

theorem integrable_secondPay_slice (hv : M.IsReducedValue v) {t : ℝ} (ht : t ∈ M.types) :
    Integrable (fun w => payIf (M.secondPay v) (Fin.cons t w : Fin (k + 2) → ℝ)) (M.belief t) := by
  have htc := M.types_subset ht
  refine integrable_payIf (measurable_secondPay hv) ht (C := v t t) (fun s hs => ?_)
    (hv.nonneg htc htc)
  rw [abs_of_nonneg (secondPay_nonneg _ _)]
  by_cases hsc : s ∈ closedSupport M.ω
  · rw [secondPay_eq hv t hsc]
    exact hv.monotoneOn_diag hsc htc hs.le
  · rw [secondPay, Set.indicator_of_notMem hsc, max_self]
    exact hv.nonneg htc htc

/-- The mean payment of a bidder with signal `t` in the second-price auction. -/
theorem secondPay_interim (hv : M.IsReducedValue v) {t : ℝ} (ht : t ∈ M.types) :
    ∫ w, payIf (M.secondPay v) (Fin.cons t w : Fin (k + 2) → ℝ) ∂(M.belief t) =
      ∫ s in Set.Iio t, v s s ∂(M.highestLaw t) := by
  rw [integral_payIf (measurable_secondPay hv)]
  refine setIntegral_congr_ae measurableSet_Iio ?_
  filter_upwards [M.ae_highestLaw ht] with s hs _ using secondPay_eq hv t hs.1

/-- The mean payment of a bidder with signal `t` in the English auction. -/
theorem englishPay_interim {t : ℝ} (ht : t ∈ M.types) :
    IntegrableOn (fun s => M.condVal M.lastExit t s) (Set.Iio t) (M.highestLaw t) ∧
    ∫ w, M.englishPay (Fin.cons t w) ∂(M.belief t) =
      ∫ s in Set.Iio t, M.condVal M.lastExit t s ∂(M.highestLaw t) := by
  have := M.isProbabilityMeasure_belief ht
  have hint := M.integrable_u_belief ht
  have hc : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
  -- `lastExit` cut off at `t` is dominated by the value
  set H : (Fin (k + 2) → ℝ) → ℝ := M.lastExit
  have hH : M.IsValueLike H := isValueLike_lastExit
  have hφm : Measurable ((Set.Iio t).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iio
  have hle : ∀ w ∈ cube (k + 1) M.ω, 0 ≤ M.englishPay (Fin.cons t w) ∧
      M.englishPay (Fin.cons t w) ≤ M.u (Fin.cons t w) := fun w hw =>
    englishPay_le (cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
  have he : ∀ w, M.englishPay (Fin.cons t w) =
      (Set.Iio t).indicator (fun _ => (1 : ℝ)) (orderStat 1 w) * H (Fin.cons t w) := fun w => by
    simp only [englishPay, topOther_cons, Fin.cons_zero, Set.indicator, Set.mem_Iio, H, lastExit]
    split_ifs <;> simp
  have hiE : Integrable (fun w => M.englishPay (Fin.cons t w)) (M.belief t) := by
    refine hint.mono (measurable_englishPay.comp hc).aestronglyMeasurable ?_
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    obtain ⟨h1, h2⟩ := hle w hw
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
    exact h2
  -- a function to which `integral_mul_highest` applies: `H` times the indicator is integrable
  set H' : (Fin (k + 2) → ℝ) → ℝ := fun y => (Set.Iio t).indicator (fun _ => (1 : ℝ))
    (topOther y) * H y
  have hH'm : Measurable H' := (hφm.comp measurable_topOther).mul hH.meas
  have hH'0 : ∀ y ∈ cube (k + 2) M.ω, 0 ≤ H' y := fun y hy =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hH.nonneg y hy)
  have hH's : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y,
      H' (Fin.cons x (y ∘ σ)) = H' (Fin.cons x y) := fun σ x y => by
    simp only [H', topOther_cons, hH.symm]
    rw [show (y ∘ σ) = fun j => y (σ j) from rfl, orderStat_comp_equiv σ 1 y]
  have hH'e : ∀ w, H' (Fin.cons t w) = M.englishPay (Fin.cons t w) := fun w => by
    rw [he]; simp only [H', topOther_cons]
  have hiH' : Integrable (fun w => H' (Fin.cons t w)) (M.belief t) := by simpa only [hH'e] using hiE
  obtain ⟨e1, e2⟩ := M.integral_mul_highest ht hH'm hH'0 hH's hiH'
    (aestronglyMeasurable_const (b := (1 : ℝ)))
  simp only [one_mul] at e1 e2
  have hcv : ∀ s, M.condVal H' t s =
      (Set.Iio t).indicator (fun s => M.condVal H t s) s := fun s => by
    by_cases hs : s ∈ Set.Iio t
    · rw [Set.indicator_of_mem hs]
      refine condVal_congr fun z hz _ => ?_
      simp only [H', topOther_cons, orderStat_one_cons hz, Set.indicator_of_mem hs, one_mul]
    · rw [Set.indicator_of_notMem hs]
      have : M.condVal H' t s = M.condVal (fun _ => 0) t s := condVal_congr fun z hz _ => by
        simp only [H', topOther_cons, orderStat_one_cons hz, Set.indicator_of_notMem hs, zero_mul]
      rw [this]; simp [condVal]
  simp only [hcv] at e1 e2
  refine ⟨(integrable_indicator_iff measurableSet_Iio).1 (e2.1 hiH'), ?_⟩
  rw [← integral_indicator measurableSet_Iio, ← e1]
  exact integral_congr_ae (.of_forall fun w => (hH'e w).symm)

/-- The expected revenue of the second-price auction in the equilibrium `β^II(x) = v(x, x)`. -/
noncomputable def secondPriceRevenue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : ℝ :=
  M.expRevenue (secondPrice _ 0) fun x => v x x

/-- The expected revenue of the first-price auction in the equilibrium `β^I`. -/
noncomputable def firstPriceRevenue (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : ℝ :=
  M.expRevenue (firstPrice _ 0) (M.firstPriceBid v)

theorem ae_diag_mem_pairs (hd : M.HasPosDiag) {t : ℝ} (ht : t ∈ M.types) :
    ∀ᵐ s ∂(M.highestLaw t), s < t → s ∈ closedSupport M.ω ∧ (s, s) ∈ M.pairs ∧
      (t, s) ∈ M.pairs := by
  filter_upwards [M.ae_highestLaw ht, measure_eq_zero_iff_ae_notMem.1
    (M.highestLaw_absolutelyContinuous t (measure_singleton 0))] with s hs h0 hst
  exact ⟨hs.1, hd s (mem_open_of_lt (lt_of_le_of_ne hs.1.1 fun h => h0 h.symm) hst
    (M.types_subset ht)), hs.2⟩

/-- The payments in the second-price auction have a finite expectation, which is at most that of the
payments in the English auction. -/
theorem secondPay_le_englishPay (hv : M.IsReducedValue v) (hd : M.HasPosDiag) :
    Integrable (payIf (M.secondPay v)) M.law ∧
      ∫ y, payIf (M.secondPay v) y ∂M.law ≤ ∫ y, M.englishPay y ∂M.law := by
  refine integral_mono_of_interim (measurable_payIf (measurable_secondPay hv))
    (payIf_nonneg secondPay_nonneg) integrable_englishPay
    (fun t ht => integrable_secondPay_slice hv ht) fun t ht => ?_
  obtain ⟨i1, e1⟩ := englishPay_interim ht
  rw [e1, secondPay_interim hv ht]
  have htc := M.types_subset ht
  have := M.isProbabilityMeasure_highestLaw ht
  refine integral_mono_of_nonneg ?_ i1 ?_
  · refine (ae_restrict_iff' measurableSet_Iio).2 ?_
    filter_upwards [M.ae_highestLaw ht] with s hs _ using hv.nonneg hs.1 hs.1
  · refine (ae_restrict_iff' measurableSet_Iio).2 ?_
    filter_upwards [ae_diag_mem_pairs hd ht] with s hs hst
    obtain ⟨-, h2, h3⟩ := hs hst
    have := equation_6_8 hv h2 h3 (le_of_lt hst)
    exact this.1.trans_le this.2

theorem secondPriceRevenue_eq (hv : M.IsReducedValue v) (hd : M.HasPosDiag)
    (hs : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.secondPriceRevenue v = (k + 2) * ∫ y, payIf (M.secondPay v) y ∂M.law :=
  expRevenue_eq (secondPrice_paysByHighest 0) measurable_max_snd hs
    (fun _ hx => hv.nonneg hx hx) (secondPay_le_englishPay hv hd).1

/-- **Proposition 6.4** (Krishna, pp. 97-98): the expected revenue from the English auction, in the
equilibrium (6.4)-(6.5), is at least the expected revenue from the second-price auction, in the
equilibrium `β^II(x) = v(x, x)`. -/
theorem proposition_6_4 (hu : M.StrictTogether) (hd : M.HasPosDiag) (hv : M.IsReducedValue v) :
    M.secondPriceRevenue v ≤ M.englishRevenue := by
  rw [secondPriceRevenue_eq hv hd (hv.strictMonoOn_diag hu hd), englishRevenue_eq hu]
  exact mul_le_mul_of_nonneg_left (secondPay_le_englishPay hv hd).2 (by positivity)

/-- **When the two revenues agree** (Krishna, p. 98): it suffices that the conditional expectation
of the price `u(Y₁, Y₁, Y₂, ..., Y_{N-1})` given `X₁ = x` and `Y₁ = y < x` does not depend on `x`.
-/
theorem english_eq_secondPrice (hu : M.StrictTogether) (hd : M.HasPosDiag)
    (hv : M.IsReducedValue v) (h : ∀ x y, y < x → (y, y) ∈ M.pairs → (x, y) ∈ M.pairs →
      M.condVal M.lastExit x y = M.condVal M.lastExit y y) :
    M.englishRevenue = M.secondPriceRevenue v := by
  rw [secondPriceRevenue_eq hv hd (hv.strictMonoOn_diag hu hd), englishRevenue_eq hu]
  congr 1
  have hof : ∀ g : (Fin (k + 2) → ℝ) → ℝ, (fun x => g (ownFirst 0 x)) = g := fun g => by
    funext x; rw [ownFirst_first]
  have e1 := (M.integral_law_eq 0 (h := M.englishPay) (by rw [hof]; exact integrable_englishPay)).2
  have e2 := (M.integral_law_eq 0 (h := payIf (M.secondPay v))
    (by rw [hof]; exact (secondPay_le_englishPay hv hd).1)).2
  rw [hof] at e1 e2
  rw [e1, e2]
  refine integral_congr_ae ((M.ae_mem_types 0).mono fun t ht => ?_)
  simp only
  rw [(englishPay_interim ht).2, secondPay_interim hv ht]
  refine setIntegral_congr_ae measurableSet_Iio ?_
  filter_upwards [ae_diag_mem_pairs hd ht] with s hs hst
  obtain ⟨-, h2, h3⟩ := hs hst
  rw [h t s hst h2 h3, (equation_6_8 hv h2 h2 le_rfl).1]

/-- **Two bidders**: the English and the second-price auction yield the same expected revenue. -/
theorem claim_6_equality_two {M : SymmetricModel 0} (hu : M.StrictTogether) (hd : M.HasPosDiag)
    {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) : M.englishRevenue = M.secondPriceRevenue v := by
  refine english_eq_secondPrice hu hd hv fun x y _ h h' => ?_
  have key : ∀ t, (t, y) ∈ M.pairs → M.condVal M.lastExit t y =
      M.u (Fin.cons y (Fin.cons y Fin.elim0 : Fin 1 → ℝ)) := fun t ht => by
    have hp : 0 < M.pairMass t y := ht
    have : M.condVal M.lastExit t y =
        M.condVal (fun _ => M.u (Fin.cons y (Fin.cons y Fin.elim0 : Fin 1 → ℝ))) t y :=
      condVal_congr fun z hz _ => by
        rw [lastExit_cons t hz, Subsingleton.elim z Fin.elim0]
    rw [this, condVal, integral_const_mul]
    exact mul_div_cancel_right₀ _ hp.ne'
  rw [key x h', key y h]

/-- **Private values** (Krishna, p. 98): the English and the second-price auction yield the same
expected revenue. -/
theorem claim_6_equality_private (hp : ∀ x, M.u x = x 0) (hd : M.HasPosDiag)
    (hv : M.IsReducedValue v) : M.englishRevenue = M.secondPriceRevenue v := by
  have hu : M.StrictTogether := fun w _ θ _ θ' _ h => by simpa [hp] using h
  refine english_eq_secondPrice hu hd hv fun x y _ h h' => ?_
  have key : ∀ t, (t, y) ∈ M.pairs → M.condVal M.lastExit t y = y := fun t ht => by
    have hp' : 0 < M.pairMass t y := ht
    have : M.condVal M.lastExit t y = M.condVal (fun _ => y) t y :=
      condVal_congr fun z hz _ => by rw [lastExit_cons t hz, hp, Fin.cons_zero]
    rw [this, condVal, integral_const_mul]
    exact mul_div_cancel_right₀ _ hp'.ne'
  rw [key x h', key y h]

/-- **Independent signals** (Krishna, p. 98): the English and the second-price auction yield the
same expected revenue, also if values are interdependent. -/
theorem claim_6_equality_independent (hu : M.StrictTogether) (hd : M.HasPosDiag)
    (hv : M.IsReducedValue v) {p : ℝ → ℝ} (hf : ∀ x, M.f x = ∏ i, p (x i)) :
    M.englishRevenue = M.secondPriceRevenue v := by
  refine english_eq_secondPrice hu hd hv fun x y _ h h' => ?_
  have hcf : ∀ t (z : Fin k → ℝ), M.f (Fin.cons t (Fin.cons y z : Fin (k + 1) → ℝ)) =
      p t * (p y * ∏ i, p (z i)) := fun t z => by
    rw [hf, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp
  have key : ∀ t, (t, y) ∈ M.pairs → M.condVal M.lastExit t y =
      (∫ z in Set.Iic (fun _ : Fin k => y),
        M.u (Fin.cons y (Fin.cons y z : Fin (k + 1) → ℝ)) * (p y * ∏ i, p (z i))) /
        ∫ z in Set.Iic (fun _ : Fin k => y), p y * ∏ i, p (z i) := fun t ht => by
    have hp' : 0 < M.pairMass t y := ht
    have hpt : p t ≠ 0 := fun h0 => hp'.ne' (by simp [pairMass, hcf, h0])
    have e : M.condVal M.lastExit t y =
        (∫ z in Set.Iic (fun _ : Fin k => y), p t *
          (M.u (Fin.cons y (Fin.cons y z : Fin (k + 1) → ℝ)) * (p y * ∏ i, p (z i)))) /
          ∫ z in Set.Iic (fun _ : Fin k => y), p t * (p y * ∏ i, p (z i)) := by
      unfold condVal pairMass
      simp only [hcf]
      congr 1
      refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
      simp only [lastExit_cons t hz]
      ring
    rw [e, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hpt]
  rw [key x h', key y h]

/-! ### The second-price and the first-price auction -/

/-- **`K(y | x) = G(y | x) / G(x | x)`** (Krishna, equation (6.9), p. 99) for `y ≤ x`: the
distribution function of `Y₁` given `X₁ = x` and `Y₁ < x`. -/
noncomputable def lowerCdf (M : SymmetricModel k) (y x : ℝ) : ℝ :=
  M.highestCdf x (min y x) / M.highestCdf x x

/-- The law of `Y₁` given `X₁ = x` and `Y₁ ≤ x`. -/
noncomputable def lowerLaw (M : SymmetricModel k) (x : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (M.highestLaw x) (Set.Iic x)

/-- **Equation (6.9)** (Krishna, p. 99): `K(· | x)` is a distribution function, that of `Y₁`
given `X₁ = x` and `Y₁ < x`. -/
theorem equation_6_9 {x : ℝ} (hx : x ∈ M.types) (hG : 0 < M.highestCdf x x) :
    IsProbabilityMeasure (M.lowerLaw x) ∧ (∀ y, (M.lowerLaw x).real (Set.Iic y) = M.lowerCdf y x) ∧
      M.lowerLaw x ≪ volume ∧ ∀ g : ℝ → ℝ, ∫ y, g y ∂(M.lowerLaw x) =
        (∫ y in Set.Iio x, g y ∂(M.highestLaw x)) / M.highestCdf x x := by
  have := M.isProbabilityMeasure_highestLaw hx
  have h0 : M.highestLaw x (Set.Iic x) ≠ 0 := fun h => by
    rw [highestCdf, measureReal_def, h] at hG; simp at hG
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure h0, fun y => ?_, ?_, fun g => ?_⟩
  · rw [lowerLaw, measureReal_def, ProbabilityTheory.cond_apply measurableSet_Iic,
      Set.Iic_inter_Iic, lowerCdf, min_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, highestCdf,
      highestCdf, div_eq_inv_mul, measureReal_def, measureReal_def]
  · exact (ProbabilityTheory.cond_absolutelyContinuous).trans (M.highestLaw_absolutelyContinuous x)
  · rw [lowerLaw, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, div_eq_inv_mul,
      ENNReal.toReal_inv]
    congr 1
    refine (setIntegral_congr_set (Iio_ae_eq_Iic' ?_)).symm
    exact M.highestLaw_absolutelyContinuous x (measure_singleton x)

theorem highestCdf_pos_of_types (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ M.types)
    (hx0 : 0 < x) : 0 < M.highestCdf x x := by
  have hxc := M.types_subset hx
  rcases (lt_or_eq_of_le hxc.2) with h | h
  · exact hR.cdf_pos x ⟨hx0, h⟩
  · have := M.isProbabilityMeasure_highestLaw hx
    have h1 : M.highestLaw x (Set.Iic x) = 1 := by
      refine (mem_ae_iff_prob_eq_one measurableSet_Iic).1 ?_
      filter_upwards [M.ae_highestLaw hx] with s hs
      have := hs.1.2
      rw [← h] at this
      exact Set.mem_Iic.2 (by exact_mod_cast this)
    rw [highestCdf, measureReal_def, h1]; norm_num

/-- **`K(y | x) ≤ L(y | x)`** (Krishna, p. 99): the law of `Y₁` given `X₁ = x` and `Y₁ < x`
stochastically dominates `L(· | x)`. -/
theorem lowerCdf_le_lossCdf (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x)
    (y : ℝ) : M.lowerCdf y x ≤ M.lossCdf y x := by
  have hxc := M.types_subset hx
  have hG := highestCdf_pos_of_types hR hx hx0
  unfold lowerCdf lossCdf rateCdf
  rw [div_le_iff₀ hG]
  rcases le_or_gt y 0 with hy | hy
  · simp only [hy, ↓reduceIte, zero_mul]
    exact (highestCdf_of_nonpos hx ((min_le_left _ _).trans hy)).le
  rcases le_or_gt x y with hxy | hxy
  · simp only [not_le.2 hy, hxy, ↓reduceIte, one_mul, min_eq_right, le_refl]
  simp only [not_le.2 hy, not_le.2 hxy, ↓reduceIte, min_eq_left hxy.le]
  have hr := hR.isRate
  have hrI := hr.int y x hy hxy.le (mem_bidDomain_of_types hR hx)
  have iG : IntervalIntegrable (M.highestDensity x) volume 0 x :=
    (integrable_highestDensity hx).intervalIntegrable
  have hsub : Set.uIcc y x ⊆ Set.uIcc 0 x := by
    rw [Set.uIcc_of_le hxy.le, Set.uIcc_of_le hx0.le]; exact Set.Icc_subset_Icc_left hy.le
  have aG := (iG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
    hsub
  have aP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := x) Set.right_mem_uIcc
  -- `G(z | x) exp (∫_z^x r)` is nondecreasing in `z`
  set F : ℝ → ℝ := fun z => (∫ s in (0 : ℝ)..z, M.highestDensity x s) *
    Real.exp (-∫ t in x..z, M.hazard t)
  have hF := aG.mul (ac_exp aP.neg)
  have hd : ∀ᵐ z, z ∈ Set.uIcc y x → HasDerivAt F ((M.highestDensity x z -
      M.hazard z * M.highestCdf x z) * Real.exp (-∫ t in x..z, M.hazard t)) z := by
    filter_upwards [iG.ae_hasDerivAt_integral, hrI.ae_hasDerivAt_integral] with z h1 h2 hz
    have hz0 : 0 < z := by rw [Set.uIcc_of_le hxy.le] at hz; exact hy.trans_le hz.1
    refine ((h1 (hsub hz) 0 Set.left_mem_uIcc).mul
      (h2 hz x Set.right_mem_uIcc).neg.exp).congr_deriv ?_
    rw [highestCdf_eq_interval hx hz0.le]
    simp only [Pi.neg_apply]
    ring
  obtain ⟨-, h2⟩ := ac_integral_eq_sub (F := F) hF hd
  have hnn : 0 ≤ F x - F y := by
    rw [← h2, intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
    have hfin : ∀ᵐ z, M.FiniteAt x z := (ae_pairE_ne_top hx).mono fun z hz => M.finiteAt_iff.2 hz
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfin] with z hz hzf
    have hzo := mem_open_of_lt (hy.trans hz.1) hz.2 hxc
    have e1 := equation_6_1_ge hx (hR.types z hzo) hzf hz.2.le
    refine mul_nonneg (sub_nonneg.2 ?_) (Real.exp_pos _).le
    rw [hazard, div_mul_eq_mul_div, div_le_iff₀ (hR.cdf_pos z hzo)]
    exact e1
  have e1 : F x = M.highestCdf x x := by
    simp only [F, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    exact (highestCdf_eq_interval hx hx0.le).symm
  have e2 : F y = M.highestCdf x y * Real.exp (∫ t in y..x, M.hazard t) := by
    simp only [F]
    rw [highestCdf_eq_interval hx hy.le, intervalIntegral.integral_symm y x, neg_neg]
  rw [e1, e2, sub_nonneg] at hnn
  calc M.highestCdf x y = rateKernel M.hazard y x *
        (M.highestCdf x y * Real.exp (∫ t in y..x, M.hazard t)) := by
        rw [rateKernel, mul_left_comm, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hnn (rateKernel_pos _ _ _).le

theorem ae_lowerLaw {x : ℝ} (hx : x ∈ M.types) :
    ∀ᵐ y ∂(M.lowerLaw x), y ∈ closedSupport M.ω ∧ y < x ∧ (x, y) ∈ M.pairs := by
  have h1 : ∀ᵐ y ∂(M.lowerLaw x), y ∈ closedSupport M.ω ∧ (x, y) ∈ M.pairs :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (M.ae_highestLaw hx)
  have h2 : ∀ᵐ y ∂(M.lowerLaw x), y ∈ Set.Iic x := by
    rw [lowerLaw, ProbabilityTheory.cond]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iic) _
  have h3 : ∀ᵐ y ∂(M.lowerLaw x), y ≠ x := measure_eq_zero_iff_ae_notMem.1
    ((ProbabilityTheory.cond_absolutelyContinuous.trans (M.highestLaw_absolutelyContinuous x))
      (measure_singleton x))
  filter_upwards [h1, h2, h3] with y h1 h2 h3
  exact ⟨h1.1, lt_of_le_of_ne h2 h3, h1.2⟩

/-- **The first inequality on p. 100** (Krishna), also the proof of Proposition 6.5: the winning bid
of a bidder with signal `x` in the first-price auction is at most his expected payment on winning in
the second-price auction,
`β^I(x) = ∫₀ˣ v(y, y) dL(y | x) ≤ ∫₀ˣ v(y, y) dK(y | x) = E[β^II(Y₁) | X₁ = x, Y₁ < x]`. -/
theorem firstPriceBid_le_lower (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) (hx0 : 0 < x) :
    M.firstPriceBid v x ≤ ∫ y, v y y ∂(M.lowerLaw x) := by
  have hxc := M.types_subset hx
  obtain ⟨p1, h1, h2, -⟩ := lossCdf_isDistribution hR hx0 (mem_bidDomain_of_types hR hx)
  obtain ⟨p2, h3, h4, -⟩ := equation_6_9 hx (highestCdf_pos_of_types hR hx hx0)
  -- `v(y, y)` continued as a constant below `0` and above `x`
  set W : ℝ → ℝ := fun y => v (max 0 (min y x)) (max 0 (min y x))
  have hcl : ∀ y, max 0 (min y x) ∈ closedSupport M.ω := fun y =>
    mem_closed_of_le (le_max_left _ _) (max_le hx0.le (min_le_right _ _)) hxc
  have hW : Monotone W := fun a b hab =>
    hv.monotoneOn_diag (hcl a) (hcl b) (max_le_max le_rfl (min_le_min hab le_rfl))
  have hW0 : ∀ y, 0 ≤ W y := fun y => hv.nonneg (hcl y) (hcl y)
  have hWe : ∀ y, 0 ≤ y → y ≤ x → W y = v y y := fun y h h' => by
    simp only [W, min_eq_left h', max_eq_right h]
  have hi : Integrable W (M.lowerLaw x) := by
    refine Integrable.of_bound (C := v x x) hW.measurable.aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hW0 y)]
    exact hv.monotoneOn_diag (hcl y) hxc (max_le hx0.le (min_le_right _ _))
  have hac : M.lossLaw x ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have key := (integral_le_of_cdf_le hac h4 (fun y => by
    rw [h2, h3]; exact lowerCdf_le_lossCdf hR hx hx0 y) hW hW0 hi).2
  have e1 : M.firstPriceBid v x = ∫ y, W y ∂(M.lossLaw x) :=
    (firstPriceBid_eq (mem_bidDomain_of_types hR hx)).trans <|
    integral_congr_ae (h1.mono fun y hy => (hWe y hy.1.le hy.2).symm)
  have e2 : ∫ y, v y y ∂(M.lowerLaw x) = ∫ y, W y ∂(M.lowerLaw x) :=
    integral_congr_ae ((ae_lowerLaw hx).mono fun y hy => (hWe y hy.1.1 hy.2.1.le).symm)
  rw [e1, e2]
  exact key

/-- The payment rule of the first-price auction in equilibrium. -/
noncomputable def firstPay (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (t _s : ℝ) : ℝ :=
  (closedSupport M.ω).indicator (M.firstPriceBid v) t

theorem measurable_firstPay (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    Measurable fun a : ℝ × ℝ => M.firstPay v a.1 a.2 :=
  measurable_payRule (p := fun b _ => b) measurable_fst (firstPriceBid_properties hv hR).2.2.1

theorem firstPay_nonneg (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) (t s : ℝ) :
    0 ≤ M.firstPay v t s :=
  Set.indicator_nonneg (fun t ht => ((firstPriceBid_properties hv hR).2.1 t ht).1) t

/-- The mean payment of a bidder with signal `t` in the first-price auction, which is
`β^I(t) G(t | t)`, is at most that in the second-price auction. -/
theorem firstPay_interim_le (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {t : ℝ}
    (ht : t ∈ M.types) :
    ∫ w, payIf (M.firstPay v) (Fin.cons t w : Fin (k + 2) → ℝ) ∂(M.belief t) =
        M.firstPriceBid v t * M.highestCdf t t ∧
      M.firstPriceBid v t * M.highestCdf t t ≤ ∫ s in Set.Iio t, v s s ∂(M.highestLaw t) := by
  have htc := M.types_subset ht
  constructor
  · rw [integral_payIf (measurable_firstPay hv hR)]
    simp only [firstPay, Set.indicator_of_mem htc, setIntegral_const, smul_eq_mul]
    rw [mul_comm, highestCdf, measureReal_congr (Iio_ae_eq_Iic'
      (M.highestLaw_absolutelyContinuous t (measure_singleton t)))]
  · rcases htc.1.eq_or_lt with h | h0
    · rw [← h, (firstPriceBid_properties hv hR).1, zero_mul]
      refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Iio).2 ?_)
      filter_upwards [M.ae_highestLaw (h ▸ ht)] with s hs _ using hv.nonneg hs.1 hs.1
    · have hG := highestCdf_pos_of_types hR ht h0
      have := firstPriceBid_le_lower hv hR ht h0
      rw [(equation_6_9 ht hG).2.2.2 fun y => v y y] at this
      exact (le_div_iff₀ hG).1 this

theorem firstPay_le_secondPay (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    Integrable (payIf (M.firstPay v)) M.law ∧
      ∫ y, payIf (M.firstPay v) y ∂M.law ≤ ∫ y, payIf (M.secondPay v) y ∂M.law := by
  refine integral_mono_of_interim (measurable_payIf (measurable_firstPay hv hR))
    (payIf_nonneg (firstPay_nonneg hv hR)) (secondPay_le_englishPay hv hR.hasPosDiag).1
    (fun t ht => ?_) fun t ht => ?_
  · refine integrable_payIf (measurable_firstPay hv hR) ht (C := M.firstPay v t t)
      (fun s _ => ?_) (firstPay_nonneg hv hR t t)
    rw [abs_of_nonneg (firstPay_nonneg hv hR t s)]
    exact le_rfl
  · obtain ⟨h1, h2⟩ := firstPay_interim_le hv hR ht
    rw [h1, secondPay_interim hv ht]
    exact h2

theorem firstPriceRevenue_eq (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hs : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.firstPriceRevenue v = (k + 2) * ∫ y, payIf (M.firstPay v) y ∂M.law :=
  expRevenue_eq (firstPrice_paysByHighest 0) measurable_fst
    ((firstPriceBid_properties hv hR).2.2.2 hs).1
    (fun _ hx => ((firstPriceBid_properties hv hR).2.1 _ hx).1) (firstPay_le_secondPay hv hR).1

/-- **Proposition 6.5** (Krishna, pp. 98-99): the expected revenue from the second-price auction is
at least the expected revenue from the first-price auction, in the equilibria of Propositions 6.1
and 6.3. -/
theorem proposition_6_5 (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hs : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.firstPriceRevenue v ≤ M.secondPriceRevenue v := by
  rw [secondPriceRevenue_eq hv hR.hasPosDiag hs, firstPriceRevenue_eq hv hR hs]
  exact mul_le_mul_of_nonneg_left (firstPay_le_secondPay hv hR).2 (by positivity)

/-- **Proposition 6.6** (Krishna, p. 100): in the symmetric model with interdependent values and
affiliated signals `E[R^Eng] ≥ E[R^II] ≥ E[R^I]`. -/
theorem proposition_6_6 (hu : M.StrictTogether) (hR : M.FirstPriceRegular)
    (hv : M.IsReducedValue v) :
    M.firstPriceRevenue v ≤ M.secondPriceRevenue v ∧ M.secondPriceRevenue v ≤ M.englishRevenue :=
  ⟨proposition_6_5 hv hR (hv.strictMonoOn_diag hu hR.hasPosDiag),
    proposition_6_4 hu hR.hasPosDiag hv⟩

/-! ### Equilibrium bidding and the winner's curse -/

/-- **`E[V₁ | X₁ = x, Y₁ < x]`**, the expected value of a bidder with signal `x` conditional on
winning, as an average over the others' signals. -/
noncomputable def valueOnWinning (M : SymmetricModel k) (x : ℝ) : ℝ :=
  (∫ w in {w : Fin (k + 1) → ℝ | orderStat 1 w < x}, M.u (Fin.cons x w) ∂(M.belief x)) /
    (M.belief x).real {w : Fin (k + 1) → ℝ | orderStat 1 w < x}

/-- `E[V₁ | X₁ = x, Y₁ < x] = ∫₀ˣ v(x, y) dK(y | x)` (Krishna, p. 101). -/
theorem valueOnWinning_eq (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x x) :
    Integrable (v x) (M.lowerLaw x) ∧ M.valueOnWinning x = ∫ y, v x y ∂(M.lowerLaw x) := by
  have hP := M.isProbabilityMeasure_highestLaw hx
  have hS : MeasurableSet {w : Fin (k + 1) → ℝ | orderStat 1 w < x} :=
    measurableSet_lt (measurable_orderStat 1) measurable_const
  have hφ : Measurable ((Set.Iio x).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_Iio
  have h1 := (M.integral_mul_highest hx M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    (M.integrable_u_belief hx) hφ.aestronglyMeasurable).1
  have e1 : ∫ w in {w : Fin (k + 1) → ℝ | orderStat 1 w < x}, M.u (Fin.cons x w) ∂(M.belief x) =
      ∫ w, (Set.Iio x).indicator (fun _ => (1 : ℝ)) (orderStat 1 w) * M.u (Fin.cons x w)
        ∂(M.belief x) := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [Set.indicator, Set.mem_Iio, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have e2 : ∫ s, (Set.Iio x).indicator (fun _ => (1 : ℝ)) s * M.condVal M.u x s
      ∂(M.highestLaw x) = ∫ s in Set.Iio x, v x s ∂(M.highestLaw x) := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae ((M.ae_highestLaw hx).mono fun s hs => ?_)
    simp only [Set.indicator, hv.eq_condVal x s hs.2]
    split_ifs <;> simp
  have e3 : (M.belief x).real {w : Fin (k + 1) → ℝ | orderStat 1 w < x} = M.highestCdf x x := by
    rw [highestCdf, ← measureReal_congr (Iio_ae_eq_Iic'
      (M.highestLaw_absolutelyContinuous x (measure_singleton x))), highestLaw,
      map_measureReal_apply (measurable_orderStat 1) measurableSet_Iio]
    rfl
  refine ⟨?_, ?_⟩
  · rw [lowerLaw, ProbabilityTheory.cond]
    refine (integrable_v hv hx).1.integrableOn.smul_measure (ENNReal.inv_ne_top.2 fun h => ?_)
    rw [highestCdf, measureReal_def, h] at hG
    simp at hG
  · rw [valueOnWinning, e1, h1, e2, e3, (equation_6_9 hx hG).2.2.2]

/-- **No winner's curse in the second-price auction** (Krishna, p. 101): the expected price on
winning, `E[β^II(Y₁) | X₁ = x, Y₁ < x]`, is below `E[V₁ | X₁ = x, Y₁ < x]`. -/
theorem claim_6_winners_curse_secondPrice (hu : M.StrictTogether) (hR : M.FirstPriceRegular)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x) :
    ∫ y, v y y ∂(M.lowerLaw x) < M.valueOnWinning x := by
  have hxc := M.types_subset hx
  have hG := highestCdf_pos_of_types hR hx hx0
  obtain ⟨p2, -, h4, -⟩ := equation_6_9 hx hG
  obtain ⟨i1, e1⟩ := valueOnWinning_eq hv hx hG
  have hae : ∀ᵐ y ∂(M.lowerLaw x), 0 ≤ v y y ∧ v y y < v x y := by
    filter_upwards [ae_lowerLaw hx, measure_eq_zero_iff_ae_notMem.1 (h4 (measure_singleton 0))]
      with y hy h0
    have hyo := mem_open_of_lt (lt_of_le_of_ne hy.1.1 fun h => h0 h.symm) hy.2.1 hxc
    exact ⟨hv.nonneg hy.1 hy.1, hv.diag_lt hu (hR.hasPosDiag y hyo) hy.2.2 hy.2.1⟩
  have hWm : AEStronglyMeasurable (fun y => v y y) (M.lowerLaw x) := by
    have := (aestronglyMeasurable_highestLaw (hv.monotoneOn_diag) hx)
    exact this.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have i2 : Integrable (fun y => v y y) (M.lowerLaw x) :=
    i1.mono hWm (hae.mono fun y hy => by
      rw [Real.norm_of_nonneg hy.1, Real.norm_of_nonneg (hy.1.trans hy.2.le)]; exact hy.2.le)
  rw [e1, ← sub_pos, ← integral_sub i1 i2]
  refine (integral_pos_iff_support_of_nonneg_ae (hae.mono fun y hy => sub_nonneg.2 hy.2.le)
    (i1.sub i2)).2 ?_
  have : Function.support (fun y => v x y - v y y) =ᵐ[M.lowerLaw x] Set.univ :=
    hae.mono fun y hy => propext ⟨fun _ => trivial, fun _ => (sub_pos.2 hy.2).ne'⟩
  change 0 < (M.lowerLaw x) (Function.support fun y => v x y - v y y)
  rw [measure_congr this, measure_univ]
  exact one_pos

/-- **No winner's curse in the first-price auction** (Krishna, pp. 100-101): the equilibrium bid of
a bidder with signal `x > 0` is below his expected value conditional on winning,
`β^I(x) < E[V₁ | X₁ = x, Y₁ < x]`. -/
theorem claim_6_winners_curse_firstPrice (hu : M.StrictTogether) (hR : M.FirstPriceRegular)
    (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) (hx0 : 0 < x) :
    M.firstPriceBid v x < M.valueOnWinning x :=
  (firstPriceBid_le_lower hv hR hx hx0).trans_lt
    (claim_6_winners_curse_secondPrice hu hR hv hx hx0)

end SymmetricModel

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The winner's curse

Krishna, *Auction Theory*, pp. 86-88.

* `belief_mean_mono`, `equation_6_2`: conditional expectations of nondecreasing functions of the
  others' signals rise with the own signal.
* `claim_6_winners_curse`: `E[V | X₁ = x, Y₁ < x] ≤ E[V | X₁ = x]`, and when it is strict.
* `claim_6_max_overestimates`: if each signal is an unbiased estimator of the value, the highest
  signal overestimates it. The inequality is strict unless the signals are equal almost surely; in
  particular it is strict for independent signals that are not constant.
* `claim_6_max_grows`: the expectation of the highest signal rises with the number of signals.
* `claim_6_curse_grows`: the more rivals a bidder has beaten, the lower is the expected value.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- Conditional expectations of nondecreasing functions `γ` of the others' signals are nondecreasing
in the own signal. -/
theorem belief_mean_mono {γ : (Fin (k + 1) → ℝ) → ℝ} (hγ : MonotoneOn γ (cube (k + 1) M.ω))
    (hγm : Measurable γ) {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (h : x ≤ x')
    (hi : Integrable γ (M.belief x)) (hi' : Integrable γ (M.belief x')) :
    ∫ w, γ w ∂(M.belief x) ≤ ∫ w, γ w ∂(M.belief x') := by
  rw [M.integral_belief hx, M.integral_belief hx']
  refine condMean_mono (f := fun p : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons p.1 p.2))
    (affiliatedLaw_volume_pi _) M.f_aff.fin_cons (M.f_meas.comp (measurable_fin_cons _))
    (fun _ => M.f_nonneg _) (isSublattice_cube _ _) (measurableSet_cube _ _) (fun t w hw => ?_)
    hγ hγm h ((M.integrable_belief_iff hx γ).1 hi) ((M.integrable_belief_iff hx' γ).1 hi') hx hx'
  exact M.f_zero _ fun hc => hw (cons_mem_cube.1 hc).2

/-- **Equation (6.2)** (Krishna, p. 88): for a nondecreasing function `γ` and types `x ≤ x'`,
`E[γ(Y₁) | X₁ = x'] ≥ E[γ(Y₁) | X₁ = x]`, if these expectations are finite. -/
theorem equation_6_2 {γ : ℝ → ℝ} (hγ : Monotone γ) {x x' : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) (h : x ≤ x') (hi : Integrable γ (M.highestLaw x))
    (hi' : Integrable γ (M.highestLaw x')) :
    ∫ y, γ y ∂(M.highestLaw x) ≤ ∫ y, γ y ∂(M.highestLaw x') := by
  have hm := measurable_orderStat (ι := Fin (k + 1)) 1
  unfold highestLaw at hi hi' ⊢
  rw [integral_map hm.aemeasurable hγ.measurable.aestronglyMeasurable,
    integral_map hm.aemeasurable hγ.measurable.aestronglyMeasurable]
  refine belief_mean_mono (γ := fun w => γ (orderStat 1 w)) (fun w _ w' _ hw => hγ ?_)
    (hγ.measurable.comp hm) hx hx' h
    ((integrable_map_measure hγ.measurable.aestronglyMeasurable hm.aemeasurable).1 hi)
    ((integrable_map_measure hγ.measurable.aestronglyMeasurable hm.aemeasurable).1 hi')
  exact (orderStat_one_le_iff _ _).2 fun j => (hw j).trans (le_orderStat_one w' j)

/-- **Equation (6.1)** (Krishna, p. 88) for the reverse hazard rates themselves: for types `x ≤ x'`
and almost every `y`, `g(y | x) / G(y | x) ≤ g(y | x') / G(y | x')`, wherever `G(y | x') > 0`. -/
theorem equation_6_1 {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (h : x ≤ x') :
    ∀ᵐ y, 0 < M.highestCdf x' y → 0 < M.highestCdf x y ∧
      M.highestDensity x y / M.highestCdf x y ≤ M.highestDensity x' y / M.highestCdf x' y := by
  filter_upwards [ae_pairE_ne_top hx, ae_pairE_ne_top hx'] with y h1 h2 hG
  have hdom : M.highestCdf x' y ≤ M.highestCdf x y := by
    have key := belief_mean_mono (M := M)
      (γ := fun w => (Set.Iic y)ᶜ.indicator (fun _ => (1 : ℝ)) (orderStat 1 w))
      (fun w _ w' _ hw => ?_) ((measurable_const.indicator measurableSet_Iic.compl).comp
        (measurable_orderStat 1)) hx hx' h ?_ ?_
    · have e : ∀ t ∈ M.types, ∫ w, (Set.Iic y)ᶜ.indicator (fun _ => (1 : ℝ)) (orderStat 1 w)
          ∂(M.belief t) = 1 - M.highestCdf t y := fun t ht => by
        have := M.isProbabilityMeasure_highestLaw ht
        rw [← integral_map (f := (Set.Iic y)ᶜ.indicator fun _ => (1 : ℝ))
          (measurable_orderStat 1).aemeasurable
          (measurable_const.indicator measurableSet_Iic.compl).aestronglyMeasurable,
          integral_indicator_const _ measurableSet_Iic.compl]
        change (M.highestLaw t).real (Set.Iic y)ᶜ • (1 : ℝ) = _
        rw [probReal_compl_eq_one_sub measurableSet_Iic, smul_eq_mul, mul_one, highestCdf]
      rw [e x hx, e x' hx'] at key
      linarith
    · have hle : orderStat 1 w ≤ orderStat 1 w' :=
        (orderStat_one_le_iff _ _).2 fun j => (hw j).trans (le_orderStat_one w' j)
      simp only [Set.indicator, Set.mem_compl_iff, Set.mem_Iic, not_le]
      split_ifs with a1 a2
      exacts [le_rfl, absurd (a1.trans_le hle) a2, zero_le_one, le_rfl]
    all_goals
      first
      | (have := M.isProbabilityMeasure_belief hx
         exact Integrable.of_bound (C := 1) ((measurable_const.indicator
          measurableSet_Iic.compl).comp (measurable_orderStat 1)).aestronglyMeasurable
          (.of_forall fun w => by
            simp only [Set.indicator]; split_ifs <;> simp))
      | (have := M.isProbabilityMeasure_belief hx'
         exact Integrable.of_bound (C := 1) ((measurable_const.indicator
          measurableSet_Iic.compl).comp (measurable_orderStat 1)).aestronglyMeasurable
          (.of_forall fun w => by
            simp only [Set.indicator]; split_ifs <;> simp))
  have hGx := hG.trans_le hdom
  refine ⟨hGx, (div_le_div_iff₀ hGx hG).2 ?_⟩
  have h3 : M.pairE x y * M.cumE x' y ≤ M.pairE x' y * M.cumE x y := by
    unfold cumE
    rw [← lintegral_const_mul _ (M.measurable_pairE x'),
      ← lintegral_const_mul _ (M.measurable_pairE x)]
    refine setLIntegral_mono ((M.measurable_pairE x).const_mul _) fun s hs => ?_
    have := M.pairE_mul_le x y x' s
    rwa [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 hs, inf_eq_right.2 hs] at this
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top h2 (cumE_ne_top hx y)) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h4
  rw [highestCdf_eq hx, highestCdf_eq hx', highestDensity, highestDensity, pairMass_eq_toReal,
    pairMass_eq_toReal]
  have hm : 0 < M.marg x := hx
  have hm' : 0 < M.marg x' := hx'
  calc _ = (k + 1) ^ 2 / (M.marg x * M.marg x') *
        ((M.pairE x y).toReal * (M.cumE x' y).toReal) := by field_simp
    _ ≤ (k + 1) ^ 2 / (M.marg x * M.marg x') *
        ((M.pairE x' y).toReal * (M.cumE x y).toReal) := by gcongr
    _ = _ := by field_simp

end SymmetricModel

/-- The mean over an event on which `g ≤ c`, while `g ≥ c` outside, is at most the overall mean. -/
theorem mean_on_low_event_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {A : Set ℝ}
    (hA : MeasurableSet A) (hi : Integrable g μ) {c : ℝ} (h1 : ∀ᵐ y ∂μ, y ∈ A → g y ≤ c)
    (h2 : ∀ᵐ y ∂μ, y ∉ A → c ≤ g y) (hp : 0 < μ.real A) :
    (∫ y in A, g y ∂μ) / μ.real A ≤ ∫ y, g y ∂μ ∧
      ((∀ᵐ y ∂μ, y ∈ A → g y < c) → μ.real A < 1 →
        (∫ y in A, g y ∂μ) / μ.real A < ∫ y, g y ∂μ) := by
  have hc : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have hle : μ.real A ≤ 1 := measureReal_le_one
  have e1 := integral_add_compl hA hi
  have b1 : ∫ y in A, g y ∂μ ≤ c * μ.real A := by
    have := setIntegral_mono_on_ae hi.integrableOn (integrableOn_const (C := c)) hA h1
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have b2 : c * (1 - μ.real A) ≤ ∫ y in Aᶜ, g y ∂μ := by
    have := setIntegral_mono_on_ae (integrableOn_const (C := c)) hi.integrableOn hA.compl h2
    rwa [setIntegral_const, smul_eq_mul, hc, mul_comm] at this
  refine ⟨?_, fun h3 h4 => ?_⟩
  · rw [div_le_iff₀ hp, ← e1]
    nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hle),
      mul_le_mul_of_nonneg_left b2 hp.le]
  · have b3 : ∫ y in A, g y ∂μ < c * μ.real A := by
      have ic : Integrable (fun _ : ℝ => c) (μ.restrict A) := integrable_const c
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← sub_pos,
        ← integral_sub ic hi.integrableOn]
      have hr : ∀ᵐ y ∂(μ.restrict A), 0 < c - g y :=
        (ae_restrict_iff' hA).2 (h3.mono fun y hy hyA => sub_pos.2 (hy hyA))
      refine (integral_pos_iff_support_of_nonneg_ae (hr.mono fun y hy => le_of_lt hy)
        (ic.sub hi.integrableOn)).2 ?_
      rw [measure_congr (hr.mono fun y hy => propext ⟨fun _ => trivial, fun _ => hy.ne'⟩ :
        Function.support (fun y => c - g y) =ᵐ[μ.restrict A] Set.univ), Measure.restrict_apply_univ]
      exact (ENNReal.toReal_pos_iff.1 hp).1
    rw [div_lt_iff₀ hp, ← e1]
    nlinarith [mul_lt_mul_of_pos_left b3 (sub_pos.2 h4),
      mul_le_mul_of_nonneg_left b2 hp.le]

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- **The winner's curse** (Krishna, p. 86): winning is bad news. For a bidder with signal `x` who
wins if and only if his signal is the highest, `E[V₁ | X₁ = x, Y₁ < x] ≤ E[V₁ | X₁ = x]`. The
inequality is strict, as printed, if there is a positive probability of losing and
`v(x, y) < v(x, x)` for `y < x`; without such a condition equality is possible, for instance with
private values. -/
theorem claim_6_winners_curse (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x x) :
    M.valueOnWinning x ≤ ∫ w, M.u (Fin.cons x w) ∂(M.belief x) ∧
      (M.highestCdf x x < 1 → (∀ y, y < x → (x, y) ∈ M.pairs → v x y < v x x) →
        M.valueOnWinning x < ∫ w, M.u (Fin.cons x w) ∂(M.belief x)) := by
  have hP := M.isProbabilityMeasure_highestLaw hx
  have hxc := M.types_subset hx
  obtain ⟨i1, e1⟩ := integrable_v hv hx
  have e2 : (M.highestLaw x).real (Set.Iio x) = M.highestCdf x x :=
    measureReal_congr (Iio_ae_eq_Iic' (M.highestLaw_absolutelyContinuous x (measure_singleton x)))
  have e3 : M.valueOnWinning x =
      (∫ y in Set.Iio x, v x y ∂(M.highestLaw x)) / (M.highestLaw x).real (Set.Iio x) := by
    rw [(valueOnWinning_eq hv hx hG).2, (equation_6_9 hx hG).2.2.2, e2]
  have key := mean_on_low_event_le (μ := M.highestLaw x) (g := v x) (c := v x x) measurableSet_Iio
    i1 ((M.ae_highestLaw hx).mono fun y hy h => hv.mono x hxc x hxc y hy.1 x hxc le_rfl
      (le_of_lt h))
    ((M.ae_highestLaw hx).mono fun y hy h => hv.mono x hxc x hxc x hxc y hy.1 le_rfl (not_lt.1 h))
    (by rwa [e2])
  rw [e3, ← e1]
  refine ⟨key.1, fun h1 h2 => key.2 ((M.ae_highestLaw hx).mono fun y hy h => h2 y h hy.2) ?_⟩
  rwa [e2]

end SymmetricModel

/-- **The highest of several unbiased estimators overestimates the value** (Krishna, p. 87). Let `Q`
be the conditional law of the signals given `V = v`, and `E[X_i | V = v] = v` for all `i`. Then
`E[max X_i | V = v] ≥ v`, with strict inequality if and only if the signals are not equal almost
surely. -/
theorem claim_6_max_overestimates {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {v : ℝ} (hi : ∀ i, Integrable (X i) Q)
    (hv : ∀ i, ∫ a, X i a ∂Q = v) :
    v ≤ ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q ∧
      (v < ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q ↔
        ¬ ∀ i j, X i =ᵐ[Q] X j) := by
  have him : Integrable (fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => X i a)) Q := by
    have := Finset.sup'_induction (p := fun g : Ω → ℝ => Integrable g Q) Finset.univ_nonempty X
      (fun _ h₁ _ h₂ => h₁.sup h₂) fun i _ => hi i
    refine this.congr (.of_forall fun a => ?_)
    exact Finset.sup'_apply _ _ _
  have hle : ∀ i a, X i a ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) := fun i a =>
    Finset.le_sup' (fun i => X i a) (Finset.mem_univ i)
  have h1 : ∀ i, 0 ≤ ∫ a, (Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) - X i a) ∂Q :=
    fun i => integral_nonneg fun a => sub_nonneg.2 (hle i a)
  have h2 : ∀ i, ∫ a, (Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) - X i a) ∂Q =
      ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q - v := fun i => by
    rw [integral_sub him (hi i), hv i]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : v ≤ ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q := by
    have := h1 i₀; rw [h2] at this; linarith
  refine ⟨h0, fun h hall => ?_, fun h => lt_of_le_of_ne h0 fun he => h fun i j => ?_⟩
  · refine h.ne ?_
    rw [← hv i₀]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i => hall i i₀] with a ha
    refine le_antisymm (hle i₀ a) (Finset.sup'_le _ _ fun i _ => (ha i).le)
  · have h3 : ∀ i, X i =ᵐ[Q] fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) :=
      fun i => by
        have h4 := (integral_eq_zero_iff_of_nonneg (fun a => sub_nonneg.2 (hle i a))
          (him.sub (hi i))).1 (by rw [h2, ← he, sub_self])
        exact h4.mono fun a ha => (sub_eq_zero.1 ha).symm
    exact (h3 i).trans (h3 j).symm

/-- **Independent signals that are not constant** (Krishna, p. 87): if two of the signals are
independent, and with probability strictly between `0` and `1` they are at most some number `c`,
then `E[max X_i | V = v] > v`. -/
theorem claim_6_max_overestimates_strict {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {v : ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) Q) (hv : ∀ i, ∫ a, X i a ∂Q = v)
    {i j : ι} (hind : ProbabilityTheory.IndepFun (X i) (X j) Q) {c : ℝ}
    (h0 : 0 < Q.real {a | X i a ≤ c}) (h1 : Q.real {a | X j a ≤ c} < 1) :
    v < ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q := by
  refine (claim_6_max_overestimates hi hv).2.2 fun h => ?_
  have e := hind.measure_inter_preimage_eq_mul (Set.Iic c) (Set.Ioi c) measurableSet_Iic
    measurableSet_Ioi
  have hz : Q (X i ⁻¹' Set.Iic c ∩ X j ⁻¹' Set.Ioi c) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((h i j).mono fun a ha hab => ?_)
    have h2 : X i a ≤ c := hab.1
    have h3 : c < X j a := hab.2
    rw [ha] at h2
    exact absurd h2 (not_le.2 h3)
  rw [hz] at e
  rcases mul_eq_zero.1 e.symm with h2 | h2
  · refine h0.ne' ?_
    rw [measureReal_def, show {a | X i a ≤ c} = X i ⁻¹' Set.Iic c from rfl, h2]; rfl
  · refine h1.ne ?_
    have h3 : Q.real {a | X j a ≤ c}ᶜ = 0 := by
      rw [measureReal_def, show {a | X j a ≤ c}ᶜ = X j ⁻¹' Set.Ioi c from by
        ext a; simp, h2]; rfl
    rw [probReal_compl_eq_one_sub (measurableSet_le (hm j) measurable_const)] at h3
    linarith

/-- **More signals, higher maximum** (Krishna, p. 87): `E[max_{i ∈ S} X_i] ≤ E[max_{i ∈ T} X_i]` for
nonempty sets `S ⊆ T` of signals. -/
theorem claim_6_max_grows {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : ι → Ω → ℝ}
    (hi : ∀ i, Integrable (X i) Q) {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T) :
    ∫ a, S.sup' hS (fun i => X i a) ∂Q ≤ ∫ a, T.sup' (hS.mono h) (fun i => X i a) ∂Q := by
  have him : ∀ (U : Finset ι) (hU : U.Nonempty), Integrable (fun a => U.sup' hU fun i => X i a) Q :=
    fun U hU => by
      have := Finset.sup'_induction (p := fun g : Ω → ℝ => Integrable g Q) hU X
        (fun _ h₁ _ h₂ => h₁.sup h₂) fun i _ => hi i
      refine this.congr (.of_forall fun a => ?_)
      exact Finset.sup'_apply _ _ _
  exact integral_mono (him S hS) (him T _) fun a => Finset.sup'_mono _ h hS

/-- The event that the first of `n + 1` signals lies in `A` and the `n` others are below `c`. -/
def beatsAll (n : ℕ) (A : Set ℝ) (c : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | x 0 ∈ A ∧ ∀ j : Fin n, x j.succ < c}

/-- `E[V | X₁ ∈ A, X_2 < c, ..., X_{n+1} < c]` when `V` has the law `P` and the signals have the
conditional law `κ v` given `V = v`. -/
noncomputable def valueGivenBeating {n : ℕ} (P : Measure ℝ)
    (κ : ProbabilityTheory.Kernel ℝ (Fin (n + 1) → ℝ)) (A : Set ℝ) (c : ℝ) : ℝ :=
  ∫ p, p.1 ∂(ProbabilityTheory.cond (P.compProd κ) (Set.univ ×ˢ beatsAll n A c))

theorem measurableSet_beatsAll (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
    MeasurableSet (beatsAll n A c) := by
  have : beatsAll n A c = {x | x 0 ∈ A} ∩ ⋂ j : Fin n, {x | x j.succ < c} := by
    ext x; simp [beatsAll]
  rw [this]
  exact (measurable_pi_apply 0 hA).inter (MeasurableSet.iInter fun j : Fin n =>
    measurableSet_lt (measurable_pi_apply j.succ) measurable_const)

/-- Bayes' rule for `valueGivenBeating`, with signals that are independent given `V = v` with the
common law `K v`. -/
theorem valueGivenBeating_eq {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {κ : ProbabilityTheory.Kernel ℝ (Fin (n + 1) → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {K : ℝ → Measure ℝ} [∀ v, IsProbabilityMeasure (K v)]
    (hκ : ∀ v, κ v = Measure.pi fun _ => K v) (hi : Integrable (fun v => v) P) {A : Set ℝ}
    (hA : MeasurableSet A) (c : ℝ) :
    valueGivenBeating P κ A c =
      (∫ v, v * ((K v).real A * (K v).real (Set.Iio c) ^ n) ∂P) /
        ∫ v, (K v).real A * (K v).real (Set.Iio c) ^ n ∂P := by
  have hE := measurableSet_beatsAll n hA c
  have hreal : ∀ v, (κ v).real (beatsAll n A c) = (K v).real A * (K v).real (Set.Iio c) ^ n := by
    intro v
    have : beatsAll n A c = Set.univ.pi (Fin.cons A fun _ => Set.Iio c : Fin (n + 1) → Set ℝ) := by
      ext x
      simp only [beatsAll, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h j => Fin.cases h.1 h.2 j, fun h => ⟨h 0, fun j => h j.succ⟩⟩
    rw [hκ, this, measureReal_def, Measure.pi_pi, Fin.prod_univ_succ]
    simp [ENNReal.toReal_mul, measureReal_def]
  have hfst : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.1) (P.compProd κ) := by
    have h1 : (P.compProd κ).map Prod.fst = P := Measure.fst_compProd P κ
    have := (integrable_map_measure (μ := P.compProd κ) (f := Prod.fst) (g := fun v : ℝ => v)
      measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).1 (by rwa [h1])
    exact this
  have h1 : ∫ p in Set.univ ×ˢ beatsAll n A c, p.1 ∂(P.compProd κ) =
      ∫ v, v * ((K v).real A * (K v).real (Set.Iio c) ^ n) ∂P := by
    rw [Measure.setIntegral_compProd MeasurableSet.univ hE hfst.integrableOn, Measure.restrict_univ]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [setIntegral_const, smul_eq_mul, hreal]
    ring
  have h2 : (P.compProd κ).real (Set.univ ×ˢ beatsAll n A c) =
      ∫ v, (K v).real A * (K v).real (Set.Iio c) ^ n ∂P := by
    have := Measure.setIntegral_compProd (μ := P) (κ := κ) MeasurableSet.univ hE
      (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
    simp only [setIntegral_const, smul_eq_mul, mul_one, hreal, Measure.restrict_univ] at this
    exact this
  rw [valueGivenBeating, ProbabilityTheory.cond, integral_smul_measure, h1, ← h2, smul_eq_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- **The magnitude of the winner's curse increases with the number of bidders** (Krishna, p. 87).
Let the signals be independent given `V = v` with the common law `K v`, and let higher values make
higher signals more likely, in the sense that `P(X_j < c | V = v)` is nonincreasing in `v`. Then the
news that one's signal is the highest of `n + 2` is worse than the news that it is the highest of
`n + 1`: `E[V | X₁ ∈ A, X_j < c for n + 1 rivals] ≤ E[V | X₁ ∈ A, X_j < c for n rivals]`, whenever
the first event has positive probability. -/
theorem claim_6_curse_grows {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {κ : ProbabilityTheory.Kernel ℝ (Fin (n + 1) → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {κ' : ProbabilityTheory.Kernel ℝ (Fin (n + 2) → ℝ)} [ProbabilityTheory.IsMarkovKernel κ']
    {K : ProbabilityTheory.Kernel ℝ ℝ} [ProbabilityTheory.IsMarkovKernel K]
    (hκ : ∀ v, κ v = Measure.pi fun _ => K v) (hκ' : ∀ v, κ' v = Measure.pi fun _ => K v)
    (hi : Integrable (fun v => v) P) {A : Set ℝ} (hA : MeasurableSet A) {c : ℝ}
    (hc : Antitone fun v => (K v).real (Set.Iio c))
    (hpos : 0 < (P.compProd κ') (Set.univ ×ˢ beatsAll (n + 1) A c)) :
    valueGivenBeating P κ' A c ≤ valueGivenBeating P κ A c := by
  rw [valueGivenBeating_eq hκ hi hA, valueGivenBeating_eq hκ' hi hA]
  set a : ℝ → ℝ := fun v => (K v).real A
  set F : ℝ → ℝ := fun v => (K v).real (Set.Iio c)
  have ha0 : ∀ v, 0 ≤ a v := fun v => measureReal_nonneg
  have ha1 : ∀ v, a v ≤ 1 := fun v => measureReal_le_one
  have hF0 : ∀ v, 0 ≤ F v := fun v => measureReal_nonneg
  have hF1 : ∀ v, F v ≤ 1 := fun v => measureReal_le_one
  have ham : Measurable a := (K.measurable_coe hA).ennreal_toReal
  have hFm : Measurable F := (K.measurable_coe measurableSet_Iio).ennreal_toReal
  have hw : ∀ m, Integrable (fun v => a v * F v ^ m) P := fun m =>
    Integrable.of_bound (C := 1) (ham.mul (hFm.pow_const m)).aestronglyMeasurable
      (.of_forall fun v => by
        rw [Real.norm_of_nonneg (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) m))]
        exact (mul_le_of_le_one_right (ha0 v) (pow_le_one₀ (hF0 v) (hF1 v))).trans (ha1 v))
  have hw' : ∀ m, Integrable (fun v => v * (a v * F v ^ m)) P := fun m =>
    hi.mono (measurable_id.mul (ham.mul (hFm.pow_const m))).aestronglyMeasurable
      (.of_forall fun v => by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) m))]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((mul_le_of_le_one_right (ha0 v) (pow_le_one₀ (hF0 v) (hF1 v))).trans (ha1 v)))
  have hD' : 0 < ∫ v, a v * F v ^ (n + 1) ∂P := by
    have hE := measurableSet_beatsAll (n + 1) hA c
    have h2 : (P.compProd κ').real (Set.univ ×ˢ beatsAll (n + 1) A c) =
        ∫ v, a v * F v ^ (n + 1) ∂P := by
      have := Measure.setIntegral_compProd (μ := P) (κ := κ') MeasurableSet.univ hE
        (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.restrict_univ] at this
      rw [this]
      refine integral_congr_ae (.of_forall fun v => ?_)
      have e : beatsAll (n + 1) A c =
          Set.univ.pi (Fin.cons A fun _ => Set.Iio c : Fin (n + 2) → Set ℝ) := by
        ext x
        simp only [beatsAll, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        exact ⟨fun h j => Fin.cases h.1 h.2 j, fun h => ⟨h 0, fun j => h j.succ⟩⟩
      simp only [hκ', e, measureReal_def, Measure.pi_pi, Fin.prod_univ_succ (n := n + 1), a, F]
      simp [ENNReal.toReal_mul]
    rw [← h2]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hD : 0 < ∫ v, a v * F v ^ n ∂P := hD'.trans_le <| integral_mono (hw _) (hw _) fun v => by
    simp only
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) n)) (hF1 v)
  set m := (∫ v, v * (a v * F v ^ n) ∂P) / ∫ v, a v * F v ^ n ∂P with hm
  have hmD : m * ∫ v, a v * F v ^ n ∂P = ∫ v, v * (a v * F v ^ n) ∂P := div_mul_cancel₀ _ hD.ne'
  rw [div_le_iff₀ hD']
  -- `(v - m) (F v - F m) ≤ 0`
  have key : ∫ v, ((v * (a v * F v ^ (n + 1)) - m * (a v * F v ^ (n + 1))) -
      F m * (v * (a v * F v ^ n) - m * (a v * F v ^ n))) ∂P ≤ 0 := by
    refine integral_nonpos fun v => ?_
    have h1 : (v - m) * (F v - F m) ≤ 0 := by
      rcases le_total v m with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 (hc h))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 (hc h))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) n)) h1
    calc _ = a v * F v ^ n * ((v - m) * (F v - F m)) := by ring
      _ ≤ 0 := h2
  have i1 : ∀ l, Integrable (fun v => m * (a v * F v ^ l)) P := fun l => (hw l).const_mul m
  have i2 : ∀ l, Integrable (fun v => v * (a v * F v ^ l) - m * (a v * F v ^ l)) P := fun l =>
    (hw' l).sub (i1 l)
  rw [integral_sub (i2 _) ((i2 _).const_mul _), integral_const_mul,
    integral_sub (hw' _) (i1 _), integral_sub (hw' _) (i1 _),
    integral_const_mul, integral_const_mul, hmD, sub_self, mul_zero, sub_zero] at key
  linarith

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Values that are not determined by the signals

Krishna, *Auction Theory*, pp. 85-86. Suppose the value `V_i` of the object is a random variable
that the signals do not determine, and let `v_i(x) = E[V_i | X = x]`. The book says that this is the
effective value that bidders can use in their calculations.

* `effectiveValue_exists`: such a function `v_i` of the signals exists, for every integrable `V_i`.
* `claim_6_effective_value`: for every transaction that depends on the signals only, a bidder has
  the same expected payoff, before the signals are drawn and given his own signal (or any other
  information contained in the signals), with `V_i` and with `v_i(X)`.
* `claim_6_effective_value_auction`: hence in every sealed-bid auction and for all bidding
  strategies the payoffs are those of the game with the values `v_i(X)`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E] in
/-- **`v` is the conditional expectation of `V` given all signals** (Krishna, p. 85):
`v(X) = E[V | X]` almost surely, for a measurable function `v` of the signals. -/
structure IsEffectiveValue (P : Measure Ω) (X : Ω → E) (V : Ω → ℝ) (v : E → ℝ) : Prop where
  meas : Measurable v
  eq_condExp : (fun a => v (X a)) =ᵐ[P] P[V | mE.comap X]

/-- The function `v(x) = E[V | X = x]` exists, for every random variable `V`. -/
theorem effectiveValue_exists {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (V : Ω → ℝ) : ∃ v : E → ℝ, IsEffectiveValue P X V v := by
  have h : StronglyMeasurable[mE.comap X] (P[V | mE.comap X]) := stronglyMeasurable_condExp
  obtain ⟨v, hv, he⟩ := h.exists_eq_measurable_comp
  exact ⟨v, hv.measurable, .of_forall fun a => (congrFun he a).symm⟩

/-- If the signals determine the value, `V = u(X)`, then `u` is the effective value. -/
theorem isEffectiveValue_self {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : Measurable X) {u : E → ℝ}
    (hu : Measurable u) (hi : Integrable (fun a => u (X a)) P) :
    IsEffectiveValue P X (fun a => u (X a)) u :=
  ⟨hu, (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hX.comap_le
    (f := fun a => u (X a)) (hu.comp (comap_measurable X)).stronglyMeasurable hi)).symm⟩

/-- **Bidders can use `v(X) = E[V | X]` in place of `V`** (Krishna, p. 86). Consider a transaction
in which a bidder gets the object with probability `q(X)` and pays `p(X)`; both can depend on all
signals. Then for every information `𝒢` contained in the signals, such as the own signal, the
conditional expectations of `q(X) V - p(X)` and of `q(X) v(X) - p(X)` are equal, and so are the
expectations. -/
theorem claim_6_effective_value {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : Measurable X) {V : Ω → ℝ}
    (hV : Integrable V P) {v : E → ℝ} (hv : IsEffectiveValue P X V v) {q p : E → ℝ}
    (hq : Measurable q) {C : ℝ} (hqC : ∀ x, |q x| ≤ C)
    (hp : Integrable (fun a => p (X a)) P) :
    (∀ 𝒢 : MeasurableSpace Ω, 𝒢 ≤ mE.comap X → P[fun a => q (X a) * V a - p (X a) | 𝒢] =ᵐ[P]
        P[fun a => q (X a) * v (X a) - p (X a) | 𝒢]) ∧
      ∫ a, (q (X a) * V a - p (X a)) ∂P = ∫ a, (q (X a) * v (X a) - p (X a)) ∂P := by
  have hle := hX.comap_le
  have hqm : StronglyMeasurable[mE.comap X] fun a => q (X a) :=
    (hq.comp (comap_measurable X)).stronglyMeasurable
  have hvi : Integrable (fun a => v (X a)) P := integrable_condExp.congr hv.eq_condExp.symm
  have hqa : AEStronglyMeasurable (fun a => q (X a)) P := (hq.comp hX).aestronglyMeasurable
  have i1 : Integrable (fun a => q (X a) * V a) P := hV.bdd_mul hqa (.of_forall fun a => hqC _)
  have i2 : Integrable (fun a => q (X a) * v (X a)) P :=
    hvi.bdd_mul hqa (.of_forall fun a => hqC _)
  have key : P[fun a => q (X a) * V a | mE.comap X] =ᵐ[P] fun a => q (X a) * v (X a) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hqm i1 hV, hv.eq_condExp] with a h1 h2
    rw [h2]
    exact h1
  refine ⟨fun 𝒢 h𝒢 => ?_, ?_⟩
  · have h1 : P[fun a => q (X a) * V a | 𝒢] =ᵐ[P] P[fun a => q (X a) * v (X a) | 𝒢] :=
      (condExp_condExp_of_le h𝒢 hle).symm.trans (condExp_congr_ae key)
    exact ((condExp_sub i1 hp 𝒢).trans (h1.sub (ae_eq_refl _))).trans (condExp_sub i2 hp 𝒢).symm
  · rw [integral_sub i1 hp, integral_sub i2 hp, ← integral_condExp hle, integral_congr_ae key]

/-- **Effective values in auctions** (Krishna, p. 86). Let the bidders `j` follow arbitrary bidding
strategies `b_j` in the sealed-bid auction `A`. Bidder `i`'s conditional expected payoff given his
own signal, and his expected payoff, are the same if the object is worth `V_i` to him, and if it is
worth `v_i(X) = E[V_i | X]`. As the strategies are arbitrary, this includes all deviations, so the
two games have the same equilibria. -/
theorem claim_6_effective_value_auction {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Format ι}
    {X : Ω → ι → ℝ} (hX : Measurable X) (i : ι) {V : Ω → ℝ} (hV : Integrable V P)
    {v : (ι → ℝ) → ℝ} (hv : IsEffectiveValue P X V v) {b : ι → ℝ → ℝ} (hb : ∀ j, Measurable (b j))
    (hp : Integrable (fun a => A.payment (fun j => b j (X a j)) i) P) :
    P[fun a => A.payoff (fun j => b j (X a j)) i (V a) |
        (Real.measurableSpace).comap fun a => X a i] =ᵐ[P]
      P[fun a => A.payoff (fun j => b j (X a j)) i (v (X a)) |
        (Real.measurableSpace).comap fun a => X a i] ∧
    ∫ a, A.payoff (fun j => b j (X a j)) i (V a) ∂P =
      ∫ a, A.payoff (fun j => b j (X a j)) i (v (X a)) ∂P := by
  simp only [Format.payoff_eq]
  have hbm : Measurable fun x : ι → ℝ => fun j => b j (x j) :=
    measurable_pi_iff.2 fun j => (hb j).comp (measurable_pi_apply j)
  have key := claim_6_effective_value hX hV hv
    (q := fun x => winProb A.reserve (fun j => b j (x j)) i)
    (p := fun x => A.payment (fun j => b j (x j)) i)
    ((measurable_winProb _ i).comp hbm) (C := 1) (fun x => by
      rw [abs_of_nonneg (winProb_nonneg _ _ _)]; exact winProb_le_one _ _ _) hp
  refine ⟨key.1 _ ?_, key.2⟩
  · have : (fun a => X a i) = (fun x : ι → ℝ => x i) ∘ X := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent signals

Krishna, *Auction Theory*, pp. 96 and 98. If the signals are independent, then `G(· | x) = G` does
not depend on `x`, and `L(y | x) = G(y) / G(x) = K(y | x)`.

* `IndepValues`, `indepModel`: the symmetric model with independent signals from a distribution `D`.
  The two instances are private values with a finite mean (`indepValues_private`) and any bounded
  values (`indepValues_bounded`).
* `indepModel_regular`: the conditions `FirstPriceRegular` hold.
* `claim_6_lossCdf_independent`: `L(y | x) = G(y) / G(x)`.
* `claim_6_firstPrice_independent`: `β^I(x) = E[v(Y₁, Y₁) | Y₁ < x]`, and the first-price and the
  second-price auction (hence also the English auction) yield the same expected revenue.
* `claim_6_firstPrice_private`: with private values this is the strategy `E[Y₁ | Y₁ < x]` of
  Proposition 2.2, and the revenues are those of Chapter 2.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Values `u(x_i, x_{-i})` that satisfy the assumptions of the symmetric model with signals that
are independent draws from `D`. -/
structure IndepValues (D : ValueDist) (k : ℕ) (u : (Fin (k + 2) → ℝ) → ℝ) : Prop where
  meas : Measurable u
  symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y)
  mono : MonotoneOn u (cube (k + 2) D.ω)
  zero : u (fun _ => 0) = 0
  int : Integrable u (Measure.pi fun _ => D.law)
  int_slice : ∀ t ∈ closedSupport D.ω,
    Integrable (fun w : Fin (k + 1) → ℝ => u (Fin.cons t w)) (Measure.pi fun _ => D.law)

theorem valueDist_measurable_f (D : ValueDist) : Measurable D.f := orderStat_measurable_f D

theorem integrable_pi_law_iff {n : ℕ} (D : ValueDist) (h : (Fin n → ℝ) → ℝ) :
    Integrable h (Measure.pi fun _ => D.law) ↔ Integrable fun x => h x * ∏ i, D.f (x i) := by
  rw [pi_law_eq_withDensity]
  exact integrable_withDensity_ofReal_iff
    (Finset.measurable_prod _ fun i _ => (valueDist_measurable_f D).comp (measurable_pi_apply i))
    (fun x => Finset.prod_nonneg fun i _ => D.f_nonneg _) h

theorem integral_prod_density {n : ℕ} (D : ValueDist) :
    ∫ x : Fin n → ℝ, ∏ i, D.f (x i) = 1 := by
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ : Fin n => D.f)]
  simp [D.f_one]

/-- **The symmetric model with independent signals.** -/
noncomputable def indepModel {D : ValueDist} {k : ℕ} {u : (Fin (k + 2) → ℝ) → ℝ}
    (h : IndepValues D k u) : SymmetricModel k where
  ω := D.ω
  f x := ∏ i, D.f (x i)
  u := u
  ω_pos := D.ω_pos
  f_meas := Finset.measurable_prod _ fun i _ =>
    (valueDist_measurable_f D).comp (measurable_pi_apply i)
  f_nonneg _ := Finset.prod_nonneg fun _ _ => D.f_nonneg _
  f_one := integral_prod_density D
  f_symm σ x := Equiv.prod_comp σ fun i => D.f (x i)
  f_aff := affiliated_of_independent fun _ => D.f
  f_zero x hx := by
    rw [mem_cube, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) (D.f_zero _ ?_)
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hi hc
  u_meas := h.meas
  u_symm := h.symm
  u_mono := h.mono
  u_zero := h.zero
  u_int := (integrable_pi_law_iff D u).1 h.int
  u_int_slice t ht := by
    simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ] at ht ⊢
    rw [integral_const_mul, integral_prod_density, mul_one] at ht
    have htc : t ∈ closedSupport D.ω := by
      by_contra hc
      refine ht.ne' (D.f_zero _ ?_)
      by_contra hc'
      rw [not_or, not_lt, not_lt] at hc'
      exact hc hc'
    refine (((integrable_pi_law_iff D _).1 (h.int_slice t htc)).const_mul (D.f t)).congr
      (.of_forall fun w => ?_)
    simp only
    ring

/-- **Private values** with a finite mean satisfy the assumptions. -/
theorem indepValues_private (D : ValueDist) (hD : Integrable (fun x => x) D.law) (k : ℕ) :
    IndepValues D k fun x => x 0 := by
  have := D.isProbabilityMeasure_law
  exact
  { meas := measurable_pi_apply 0
    symm := fun _ _ _ => rfl
    mono := fun _ _ _ _ h => h 0
    zero := rfl
    int := (measurePreserving_eval (fun _ : Fin (k + 2) => D.law) 0).integrable_comp_of_integrable
        hD
    int_slice := fun t _ => integrable_const t }

/-- **Bounded values**: with a bounded support all monotone values satisfy the assumptions. -/
theorem indepValues_bounded (D : ValueDist) (hD : D.ω < ⊤) {k : ℕ} {u : (Fin (k + 2) → ℝ) → ℝ}
    (hm : Measurable u)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y))
    (hu : MonotoneOn u (cube (k + 2) D.ω)) (h0 : u (fun _ => 0) = 0) : IndepValues D k u := by
  have := D.isProbabilityMeasure_law
  obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := by
    have h1 : D.ω ≠ ⊥ := (lt_trans EReal.bot_lt_zero D.ω_pos).ne'
    exact ⟨D.ω.toReal, (EReal.coe_toReal hD.ne h1).symm⟩
  have hw0 : 0 ≤ w := by
    have := D.ω_pos; rw [hw] at this; exact_mod_cast this.le
  have hc0 : (fun _ => 0 : Fin (k + 2) → ℝ) ∈ cube (k + 2) D.ω :=
    mem_cube.2 fun _ => ⟨le_rfl, by simpa using D.ω_pos.le⟩
  have hcw : (fun _ => w : Fin (k + 2) → ℝ) ∈ cube (k + 2) D.ω :=
    mem_cube.2 fun _ => ⟨hw0, hw.ge⟩
  have hb : ∀ x ∈ cube (k + 2) D.ω, ‖u x‖ ≤ u fun _ => w := fun x hx => by
    have h1 := hu hc0 hx fun j => (mem_cube.1 hx j).1
    rw [h0] at h1
    rw [Real.norm_of_nonneg h1]
    refine hu hx hcw fun j => ?_
    have := (mem_cube.1 hx j).2
    rw [hw] at this; exact_mod_cast this
  have hae : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => D.law), x ∈ cube n D.ω := fun n => by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => D.law), ∀ j, x j ∈ closedSupport D.ω :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ : Fin n => D.law)
        (D.ae_mem_openSupport.mono fun _ h => openSupport_subset_closedSupport _ h)
    exact h1.mono fun x hx => mem_cube.2 hx
  exact
  { meas := hm
    symm := hs
    mono := hu
    zero := h0
    int := Integrable.of_bound hm.aestronglyMeasurable _ ((hae _).mono hb)
    int_slice := fun t ht => Integrable.of_bound (hm.comp ((measurable_fin_cons (k + 1)).comp
      measurable_prodMk_left)).aestronglyMeasurable (u fun _ => w)
      ((hae _).mono fun x hx => hb _ (cons_mem_cube.2 ⟨ht, hx⟩)) }

variable {D : ValueDist} {k : ℕ} {u : (Fin (k + 2) → ℝ) → ℝ} (h : IndepValues D k u)

/-- The signals are independent draws from `D`. -/
theorem indepModel_law : (indepModel h).law = Measure.pi fun _ => D.law :=
  (pi_law_eq_withDensity D).symm

theorem indepModel_marg (t : ℝ) : (indepModel h).marg t = D.f t := by
  change ∫ w : Fin (k + 1) → ℝ, ∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i) = _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
  rw [integral_const_mul, integral_prod_density, mul_one]

theorem indepModel_mem_types {t : ℝ} : t ∈ (indepModel h).types ↔ 0 < D.f t := by
  rw [SymmetricModel.mem_types, indepModel_marg]

theorem indepModel_open_subset {t : ℝ} (ht : t ∈ openSupport D.ω) : t ∈ (indepModel h).types :=
  (indepModel_mem_types h).2 (D.f_pos t ht.1 ht.2)

/-- The own signal contains no information about the others. -/
theorem indepModel_belief {t : ℝ} (ht : t ∈ (indepModel h).types) :
    (indepModel h).belief t = Measure.pi fun _ => D.law := by
  rw [pi_law_eq_withDensity, SymmetricModel.belief]
  congr 1
  funext w
  rw [indepModel_marg]
  have hp := (indepModel_mem_types h).1 ht
  change ENNReal.ofReal ((∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i)) / D.f t) = _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
  rw [mul_div_cancel_left₀ _ hp.ne']

/-- `G(· | t) = G` is the law of the highest of `N - 1` independent draws. -/
theorem indepModel_highestLaw {t : ℝ} (ht : t ∈ (indepModel h).types) :
    (indepModel h).highestLaw t = orderStatLaw D.law (k + 1) 1 := by
  rw [SymmetricModel.highestLaw, indepModel_belief h ht]; rfl

/-- `G(y | t) = F(y)^{N-1}`. -/
theorem indepModel_highestCdf {t : ℝ} (ht : t ∈ (indepModel h).types) (y : ℝ) :
    (indepModel h).highestCdf t y = D.F y ^ (k + 1) := by
  rw [SymmetricModel.highestCdf, indepModel_highestLaw h ht,
    ← highestDist_law D (Nat.le_add_left 1 k), ← ValueDist.F_eq_measureReal, highestDist_F]

theorem indepModel_pairMass (t s : ℝ) :
    (indepModel h).pairMass t s = D.f t * (D.f s * D.F s ^ k) := by
  have e1 : (volume : Measure (Fin k → ℝ)).restrict (Set.Iic fun _ => s) =
      Measure.pi fun _ => volume.restrict (Set.Iic s) := by
    rw [← Set.pi_univ_Iic, volume_pi, Measure.restrict_pi_pi]
  change ∫ z in Set.Iic (fun _ : Fin k => s),
    ∏ i, D.f ((Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) i) = _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k), Fin.cons_zero,
    Fin.cons_succ]
  rw [integral_const_mul, integral_const_mul, e1,
    integral_fintype_prod_eq_prod (fun _ : Fin k => D.f)]
  simp [ValueDist.F]

theorem indepModel_finiteAt (t s : ℝ) : (indepModel h).FiniteAt t s := by
  change IntegrableOn (fun z : Fin k → ℝ =>
    ∏ i, D.f ((Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) i)) _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k), Fin.cons_zero,
    Fin.cons_succ]
  exact (((Integrable.fintype_prod fun _ : Fin k => D.f_int).const_mul _).const_mul _).integrableOn

/-- `g(t | t) / G(t | t) = (N - 1) f(t) / F(t)`. -/
theorem indepModel_hazard {t : ℝ} (ht : t ∈ openSupport D.ω) :
    (indepModel h).hazard t = (k + 1) * D.f t / D.F t := by
  have hp := D.f_pos t ht.1 ht.2
  have hF := D.F_pos ht.1
  rw [SymmetricModel.hazard, indepModel_highestCdf h (indepModel_open_subset h ht),
    SymmetricModel.highestDensity, indepModel_pairMass, indepModel_marg, pow_succ]
  field_simp

theorem mem_open_of_mem_Ioo {ω : EReal} {a b t : ℝ} (ha : 0 ≤ a) (hb : b ∈ closedSupport ω)
    (ht : t ∈ Set.Ioo a b) : t ∈ openSupport ω :=
  ⟨ha.trans_lt ht.1, lt_of_lt_of_le (by exact_mod_cast ht.2) hb.2⟩

theorem indepModel_hazard_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ∈ closedSupport D.ω) :
    IntervalIntegrable (indepModel h).hazard volume a b := by
  have h1 : IntervalIntegrable (fun t => (D.F t)⁻¹ * ((k + 1) * D.f t)) volume a b := by
    refine (D.f_int.intervalIntegrable.const_mul _).continuousOn_mul ?_
    refine D.F_continuous.continuousOn.inv₀ fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    exact (D.F_pos (ha.trans_le ht.1)).ne'
  refine h1.congr_ae ?_
  rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [indepModel_hazard h (mem_open_of_mem_Ioo ha.le hb ht), div_eq_inv_mul]

/-- **The regularity conditions of the first-price auction hold** for independent signals, whatever
the distribution. -/
theorem indepModel_regular : (indepModel h).FirstPriceRegular where
  types _ ht := indepModel_open_subset h ht
  cdf_pos t ht := by
    rw [indepModel_highestCdf h (indepModel_open_subset h ht)]
    exact pow_pos (D.F_pos ht.1) _
  finite t _ := indepModel_finiteAt h t t
  hazard_int _ _ ha hab hb := indepModel_hazard_int h ha hab ((indepModel h).types_subset hb)

/-- For independent signals `L(· | x)` is a distribution function at every `x` in `[0, ω]`. -/
theorem indepModel_mem_bidDomain {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    x ∈ (indepModel h).bidDomain :=
  ⟨hx, fun h0 => indepModel_hazard_int h (half_pos h0) (half_le_self h0.le) hx⟩

/-- **`L(y | x) = G(y) / G(x)` for independent signals** (Krishna, p. 96), for `0 < y ≤ x`. -/
theorem claim_6_lossCdf_independent {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hx : x ∈ closedSupport D.ω) :
    (indepModel h).lossCdf y x = D.F y ^ (k + 1) / D.F x ^ (k + 1) := by
  have hFy := D.F_pos hy
  have hFx := D.F_pos (hy.trans_le hyx)
  have hpos : ∀ t ∈ Set.Icc y x, 0 < D.F t := fun t ht => D.F_pos (hy.trans_le ht.1)
  have h1 : ∫ t in y..x, (indepModel h).hazard t =
      (k + 1) * Real.log (D.F x) - (k + 1) * Real.log (D.F y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
      (f := fun t => (k + 1) * Real.log (D.F t))
      (continuousOn_const.mul (D.F_continuous.continuousOn.log fun t ht => (hpos t ht).ne'))
      (fun t ht => ?_) (indepModel_hazard_int h hy hyx hx)
    have hto := mem_open_of_mem_Ioo hy.le hx ht
    rw [indepModel_hazard h hto, mul_div_assoc]
    exact ((D.hasDerivAt_F hto).log (hpos t (Set.Ioo_subset_Icc_self ht)).ne').const_mul _
  rw [SymmetricModel.equation_6_7 hy hyx]
  change Real.exp (-∫ t in y..x, (indepModel h).hazard t) = _
  rw [h1, neg_sub, Real.exp_sub]
  have e : ∀ z, 0 < D.F z →
      Real.exp ((k + 1) * Real.log (D.F z)) = D.F z ^ (k + 1) := fun z hz => by
    have h2 := Real.exp_nat_mul (Real.log (D.F z)) (k + 1)
    rw [Real.exp_log hz] at h2
    rw [← h2]
    push_cast
    rfl
  rw [e y hFy, e x hFx]

/-- For independent signals `L(· | x)` is the law of `Y₁` given `Y₁ < x`, the highest of `N - 1`
independent draws conditional on being below `x`. -/
theorem indepModel_lossLaw_eq {x : ℝ} (hxc : x ∈ closedSupport D.ω) (hx0 : 0 < x) :
    (indepModel h).lossLaw x =
      ProbabilityTheory.cond (orderStatLaw D.law (k + 1) 1) (Set.Iio x) := by
  obtain ⟨p1, -, c1, -⟩ := SymmetricModel.lossCdf_isDistribution (indepModel_regular h) hx0
    (indepModel_mem_bidDomain h hxc)
  rw [← highestDist_law D (Nat.le_add_left 1 k)]
  set E := highestDist D (k + 1) (Nat.le_add_left 1 k)
  have hE : ∀ y, E.F y = D.F y ^ (k + 1) := highestDist_F D _
  have := E.isProbabilityMeasure_law
  have hFx : 0 < E.F x := by rw [hE]; exact pow_pos (D.F_pos hx0) _
  have h0 : E.law (Set.Iio x) ≠ 0 := fun hc => by
    have h1 := E.law_real_Iio x
    rw [measureReal_def, hc] at h1
    exact hFx.ne h1
  have p2 := ProbabilityTheory.cond_isProbabilityMeasure h0
  refine Measure.ext_of_Iic _ _ fun y => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  refine (c1 y).trans ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Iio, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have h2 : (E.law (Set.Iio x)).toReal = E.F x := E.law_real_Iio x
  rw [h2]
  rcases le_or_gt x y with hxy | hxy
  · rw [Set.inter_eq_left.2 (show Set.Iio x ⊆ Set.Iic y from fun z hz =>
      Set.mem_Iic.2 ((le_of_lt hz).trans hxy)), h2,
      inv_mul_cancel₀ hFx.ne']
    simp only [SymmetricModel.lossCdf, rateCdf, not_le.2 (hx0.trans_le hxy), hxy, ↓reduceIte]
  rw [Set.inter_eq_right.2 (show Set.Iic y ⊆ Set.Iio x from fun z hz => lt_of_le_of_lt hz hxy)]
  change _ = (E.F x)⁻¹ * E.law.real (Set.Iic y)
  rw [← E.F_eq_measureReal, hE, hE]
  rcases le_or_gt y 0 with hy | hy
  · rw [D.F_eq_zero hy, zero_pow (Nat.succ_ne_zero k), mul_zero]
    simp only [SymmetricModel.lossCdf, rateCdf, hy, ↓reduceIte]
  · rw [claim_6_lossCdf_independent h hy hxy.le hxc, div_eq_inv_mul]

/-- For independent signals `L(· | x) = K(· | x)`: both are the law of `Y₁` given `Y₁ < x`. -/
theorem indepModel_lossLaw {x : ℝ} (hx : x ∈ (indepModel h).types) (hx0 : 0 < x) :
    (indepModel h).lossLaw x = (indepModel h).lowerLaw x := by
  have hR := indepModel_regular h
  have hxc := (indepModel h).types_subset hx
  have hG := SymmetricModel.highestCdf_pos_of_types hR hx hx0
  obtain ⟨p1, -, c1, -⟩ := SymmetricModel.lossCdf_isDistribution hR hx0
    (indepModel_mem_bidDomain h hxc)
  obtain ⟨p2, c2, -⟩ := SymmetricModel.equation_6_9 hx hG
  refine Measure.ext_of_Iic _ _ fun y => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  refine (c1 y).trans (Eq.trans ?_ (c2 y).symm)
  rw [SymmetricModel.lowerCdf, indepModel_highestCdf h hx, indepModel_highestCdf h hx]
  rcases le_or_gt y 0 with hy | hy
  · rw [min_eq_left (hy.trans hx0.le), D.F_eq_zero hy, zero_pow (Nat.succ_ne_zero k), zero_div]
    simp only [SymmetricModel.lossCdf, rateCdf, hy, ↓reduceIte]
  rcases le_or_gt x y with hxy | hxy
  · rw [min_eq_right hxy, div_self (pow_pos (D.F_pos hx0) _).ne']
    simp only [SymmetricModel.lossCdf, rateCdf, not_le.2 hy, hxy, ↓reduceIte]
  · rw [min_eq_left hxy.le, claim_6_lossCdf_independent h hy hxy.le hxc]

/-- **The first-price auction with independent signals** (Krishna, p. 96, there for private values):
`β^I(x) = E[v(Y₁, Y₁) | Y₁ < x]`. The bid is the expected payment on winning in the second-price
auction, so the two auctions, and the English auction, have the same expected revenue: Proposition
6.5 holds with equality. -/
theorem claim_6_firstPrice_independent {v : ℝ → ℝ → ℝ} (hv : (indepModel h).IsReducedValue v) :
    (∀ x ∈ (indepModel h).types, 0 < x →
      (indepModel h).firstPriceBid v x = ∫ y, v y y ∂((indepModel h).lowerLaw x)) ∧
    ((indepModel h).StrictTogether →
      (indepModel h).firstPriceRevenue v = (indepModel h).secondPriceRevenue v ∧
      (indepModel h).englishRevenue = (indepModel h).secondPriceRevenue v) := by
  have hR := indepModel_regular h
  have h1 : ∀ x ∈ (indepModel h).types, 0 < x →
      (indepModel h).firstPriceBid v x = ∫ y, v y y ∂((indepModel h).lowerLaw x) :=
    fun x hx hx0 => by
      rw [SymmetricModel.firstPriceBid_eq (SymmetricModel.mem_bidDomain_of_types hR hx),
        indepModel_lossLaw h hx hx0]
  refine ⟨h1, fun hu => ⟨?_, SymmetricModel.claim_6_equality_independent hu hR.hasPosDiag hv
    (p := D.f) fun x => rfl⟩⟩
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  rw [SymmetricModel.firstPriceRevenue_eq hv hR hs,
    SymmetricModel.secondPriceRevenue_eq hv hR.hasPosDiag hs]
  congr 1
  have hof : ∀ g : (Fin (k + 2) → ℝ) → ℝ, (fun x => g (ownFirst 0 x)) = g := fun g => by
    funext x; rw [ownFirst_first]
  have e1 := ((indepModel h).integral_law_eq 0 (h := SymmetricModel.payIf ((indepModel h).firstPay
      v))
    (by rw [hof]; exact (SymmetricModel.firstPay_le_secondPay hv hR).1)).2
  have e2 := ((indepModel h).integral_law_eq 0 (h := SymmetricModel.payIf ((indepModel
      h).secondPay v))
    (by rw [hof]; exact (SymmetricModel.secondPay_le_englishPay hv hR.hasPosDiag).1)).2
  rw [hof] at e1 e2
  rw [e1, e2]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ t ∂((indepModel h).law.map fun x => x 0), t ≠ 0 := by
    have hac : (indepModel h).law.map (fun x => x 0) ≪ volume :=
      ((indepModel h).law_absolutelyContinuous.map (measurable_pi_apply 0)).trans
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin (k + 2) => (volume : Measure ℝ)) 0).2
    exact measure_eq_zero_iff_ae_notMem.1 (hac (measure_singleton 0))
  filter_upwards [(indepModel h).ae_mem_types 0, h0] with t ht ht0
  have htp : 0 < t := lt_of_le_of_ne ((indepModel h).types_subset ht).1 fun hc => ht0 hc.symm
  have hG := SymmetricModel.highestCdf_pos_of_types hR ht htp
  rw [(SymmetricModel.firstPay_interim_le hv hR ht).1, SymmetricModel.secondPay_interim hv ht,
    h1 t ht htp, (SymmetricModel.equation_6_9 ht hG).2.2.2 fun y => v y y,
    div_mul_cancel₀ _ hG.ne']

/-- **Proposition 6.3 generalizes Proposition 2.2** (Krishna, p. 96). With independent private
values `v(x, y) = x`, and the strategy of Proposition 6.3 is `β^I(x) = E[Y₁ | Y₁ < x]`, the
strategy of Chapter 2, at all types. The expected revenues are those of Chapter 2, where the
second-price auction has the equilibrium `β^II(x) = x`. -/
theorem claim_6_firstPrice_private (hD : Integrable (fun x => x) D.law) (k : ℕ) :
    (∀ x ∈ closedSupport D.ω, (indepModel (indepValues_private D hD k)).firstPriceBid
        (fun x _ => x) x = PrivateValues.firstPriceBid D (k + 2) x) ∧
      (indepModel (indepValues_private D hD k)).IsReducedValue (fun x _ => x) ∧
      ∀ (A : Format (Fin (k + 2))) (β : ℝ → ℝ),
        (indepModel (indepValues_private D hD k)).expRevenue A β =
          A.expRevenue (fun _ => D.law) fun _ => β := by
  set h := indepValues_private D hD k
  have hv : (indepModel h).IsReducedValue (fun x _ => x) :=
    SymmetricModel.isReducedValue_private fun x _ => rfl
  refine ⟨fun x hx => ?_, hv, fun A β => ?_⟩
  · rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, (SymmetricModel.firstPriceBid_properties hv (indepModel_regular h)).1,
        PrivateValues.firstPriceBid_of_nonpos D (Nat.le_add_left 2 k) le_rfl]
    · rw [SymmetricModel.firstPriceBid_eq (indepModel_mem_bidDomain h hx),
        indepModel_lossLaw_eq h hx h0]
      rfl
  · rw [SymmetricModel.expRevenue, indepModel_law]; rfl

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Regret, and the uniqueness of the solution of (6.6)

Krishna, *Auction Theory*, pp. 87-94.

* `firstPrice_regret`: the symmetric equilibrium of the first-price auction is never an ex post
  equilibrium.
* `equation_6_6_unique`: `β^I` is the only solution of the differential equation (6.6) that is
  bounded near `0`, so in particular the only one with the boundary condition `β(0) = 0`.
* `averageModel`: three bidders whose signals are independent and uniform on `[0, 1]`, with the
  common value `(x₁ + x₂ + x₃) / 3`. Here `v(x, y) = (2 x + 3 y) / 6`.
* `uniformAverage_regret`: in this example the equilibrium of the second-price auction is not an ex
  post equilibrium, and its strategies are not dominant.
* `claim_6_nonequivalence`: in the same example the winner pays a different price in the English
  auction, so the two auctions are not equivalent with three bidders.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- **Regret in the first-price auction** (Krishna, p. 93). Let `β ≥ 0` be a strictly increasing
strategy, such as the equilibrium `β^I`. Whenever a bidder has the highest signal, he would have
preferred a lower bid after the fact. So `β` is not an ex post equilibrium, for any number of
bidders and any values. -/
theorem firstPrice_regret {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport M.ω))
    (h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) :
    (∀ x ∈ cube (k + 2) M.ω, ∀ i, highestRival x i < x i → ∃ b,
      (M.auction (firstPrice _ 0)).payoff i (playAt (fun _ => β) x) x <
        (M.auction (firstPrice _ 0)).payoff i (Function.update (playAt (fun _ => β) x) i b) x) ∧
      ¬ (M.auction (firstPrice _ 0)).NoRegret (fun _ => β) ∧
      ¬ (M.auction (firstPrice _ 0)).IsExPost fun _ => β := by
  have key : ∀ x ∈ cube (k + 2) M.ω, ∀ i, highestRival x i < x i → ∃ b,
      (M.auction (firstPrice _ 0)).payoff i (playAt (fun _ => β) x) x <
        (M.auction (firstPrice _ 0)).payoff i
          (Function.update (playAt (fun _ => β) x) i b) x := by
    intro x hx i h1
    have hy := highestRival_mem hx i
    have hlt := hβ hy (mem_cube.1 hx i) h1
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    refine ⟨b, ?_⟩
    have e1 : (M.auction (firstPrice _ 0)).payoff i (playAt (fun _ => β) x) x =
        M.val i x - β (x i) :=
      payoff_equilibrium (firstPrice_paysByHighest 0) hβ h0 hx i h1 _
    have hw : winProb 0 (Function.update (playAt (fun _ => β) x) i b) i = 1 := by
      refine winProb_of_forall_lt ?_ fun j hj => ?_
      · rw [Function.update_self]; exact (h0 _ hy).trans hb1.le
      · rw [Function.update_self, Function.update_of_ne hj]
        exact (hβ.monotoneOn (mem_cube.1 hx j) hy (le_highestRival x hj)).trans_lt hb1
    have e2 : (M.auction (firstPrice _ 0)).payoff i
        (Function.update (playAt (fun _ => β) x) i b) x = M.val i x - b := by
      change winProb 0 _ i * (M.val i x - Function.update (playAt (fun _ => β) x) i b i) +
        (1 - winProb 0 _ i) * (0 - 0) = _
      rw [hw, Function.update_self]; ring
    rw [e1, e2]
    linarith
  obtain ⟨t, ht⟩ := openSupport_nonempty M.ω_pos
  have htc := openSupport_subset_closedSupport _ ht
  have h1 : ¬ (M.auction (firstPrice _ 0)).NoRegret fun _ => β := fun hn => by
    set x : Fin (k + 2) → ℝ := Fin.cons t fun _ => 0
    have hx : x ∈ cube (k + 2) M.ω :=
      cons_mem_cube.2 ⟨htc, mem_cube.2 fun _ => ⟨le_rfl, by simpa using M.ω_pos.le⟩⟩
    obtain ⟨b, hb⟩ := key x hx 0 ((highestRival_lt_iff _ _ _).2 fun j hj => by
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
      simpa [x] using ht.1)
    exact absurd (hn 0 x b) (not_le.2 hb)
  exact ⟨key, h1, fun h => h1 h.2⟩

/-- The uniqueness argument for a single signal `x`: a solution of (6.6) on `(0, x]` that is bounded
near `0` has the value `β^I(x)` at `x`. -/
theorem firstPriceBid_eq_of_ode (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {β : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ M.bidDomain) (hx0 : 0 < x)
    (hβ : ∀ a, 0 < a → a < x → AbsolutelyContinuousOnInterval β a x ∧
      ∀ᵐ t, t ∈ Set.uIcc a x → HasDerivAt β
        ((v t t - β t) * (M.highestDensity t t / M.highestCdf t t)) t)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ x, 0 < x → x < δ → |β x| ≤ C) :
    β x = M.firstPriceBid v x := by
  have key : ∀ y, 0 < y → y < x → (β x - M.firstPriceBid v x) =
      (β y - M.firstPriceBid v y) * M.lossCdf y x := by
    intro y hy hyx
    obtain ⟨a1, d1⟩ := hβ y hy hyx
    obtain ⟨a2, d2⟩ := (equation_6_6 hv hR).1 y x hy hyx hx
    have hrI := hR.isRate.int y x hy hyx.le hx
    have aP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := x) Set.right_mem_uIcc
    set F : ℝ → ℝ := fun z => (β z - M.firstPriceBid v z) * Real.exp (∫ t in x..z, M.hazard t)
    have hF := (a1.sub a2).mul (ac_exp aP)
    have hd : ∀ᵐ z, z ∈ Set.uIcc y x → HasDerivAt F 0 z := by
      filter_upwards [d1, d2, hrI.ae_hasDerivAt_integral] with z h1 h2 h3 hz
      refine (((h1 hz).sub (h2 hz)).mul (h3 hz x Set.right_mem_uIcc).exp).congr_deriv ?_
      simp only [Pi.sub_apply, hazard]
      ring
    have h2 := (ac_integral_eq_sub (F := F) hF hd).2
    rw [intervalIntegral.integral_zero] at h2
    have e1 : F x = β x - M.firstPriceBid v x := by simp [F]
    have e2 : F y = (β y - M.firstPriceBid v y) * M.lossCdf y x := by
      simp only [F]
      rw [equation_6_7 hy hyx.le, intervalIntegral.integral_symm y x]
      rfl
    rw [← e1, ← e2]
    linarith
  have hlim := (lossCdf_isDistribution hR hx0 hx).2.2.2.1
  have hb : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |β x - M.firstPriceBid v x| ≤ (C + v x x) * M.lossCdf y x := by
    have h1 : Set.Ioo 0 (min δ x) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min hδ hx0)
    filter_upwards [h1] with y hy
    have hyx := hy.2.trans_le (min_le_right _ _)
    have hyc := mem_bidDomain_of_le hR hy.1.le hyx.le hx
    obtain ⟨-, p2, -⟩ := firstPriceBid_properties hv hR
    have hL : 0 ≤ M.lossCdf y x := by
      rw [equation_6_7 hy.1 hyx.le]; exact (Real.exp_pos _).le
    rw [key y hy.1 hyx, abs_mul, abs_of_nonneg hL]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add
      (hC y hy.1 (hy.2.trans_le (min_le_left _ _))) ?_)) hL
    rw [abs_of_nonneg (p2 y hyc.1).1]
    exact (p2 y hyc.1).2.trans (hv.monotoneOn_diag hyc.1 hx.1 hyx.le)
  have h3 := ge_of_tendsto (hlim.const_mul (C + v x x)) hb
  rw [mul_zero] at h3
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

/-- The same for a function that is continuous on `(0, x]` and differentiable on `(0, x)`. -/
theorem firstPriceBid_eq_of_hasDerivAt (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    {β β' : ℝ → ℝ} {x : ℝ} (hx : x ∈ M.bidDomain) (hx0 : 0 < x) (hc : ContinuousOn β (Set.Ioc 0 x))
    (hd : ∀ t ∈ Set.Ioo 0 x, HasDerivAt β (β' t) t ∧ β' t = (v t t - β t) * M.hazard t)
    (hi : ∀ a ∈ Set.Ioo 0 x, IntervalIntegrable β' volume a x)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ x, 0 < x → x < δ → |β x| ≤ C) :
    β x = M.firstPriceBid v x := by
  refine firstPriceBid_eq_of_ode hv hR hx hx0 (fun a ha hax => ⟨?_, ?_⟩) hδ hC
  · have h1 := (hi a ⟨ha, hax⟩).absolutelyContinuousOnInterval_intervalIntegral (c := a)
      Set.left_mem_uIcc
    have h2 : LipschitzOnWith 1 (fun y => β a + y) (Set.univ : Set ℝ) :=
      (LipschitzWith.of_dist_le_mul fun y z => by simp).lipschitzOnWith
    refine (h2.comp_absolutelyContinuousOnInterval (fun _ _ => trivial) h1).congr fun z hz => ?_
    rw [Set.uIcc_of_le hax.le] at hz
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
      (hc.mono fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hz.2⟩)
      (fun t ht => (hd t ⟨ha.trans ht.1, ht.2.trans_le hz.2⟩).1)
      ((hi a ⟨ha, hax⟩).mono_set (by
        rw [Set.uIcc_of_le hz.1, Set.uIcc_of_le hax.le]; exact Set.Icc_subset_Icc_right hz.2))
    simp only [Function.comp_apply, h3]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) x)] with t ht
      htI
    rw [Set.uIcc_of_le hax.le] at htI
    obtain ⟨h1, h2⟩ := hd t ⟨ha.trans_le htI.1, lt_of_le_of_ne htI.2 ht⟩
    exact h1.congr_deriv h2

/-- **`β^I` is the solution of (6.6) with the boundary condition `β(0) = 0`** (Krishna, p. 94). If
`β` is absolutely continuous on compact subintervals of `(0, ω]`, satisfies the differential
equation (6.6) almost everywhere, and is bounded near `0`, then `β(x) = β^I(x)` for all `0 < x ≤
ω`. The boundary condition is used only through the boundedness. -/
theorem equation_6_6_unique (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {β : ℝ → ℝ}
    (hβ : ∀ a b, 0 < a → a < b → b ∈ M.bidDomain → AbsolutelyContinuousOnInterval β a b ∧
      ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt β
        ((v x x - β x) * (M.highestDensity x x / M.highestCdf x x)) x)
    {C δ : ℝ} (hδ : 0 < δ) (hC : ∀ x, 0 < x → x < δ → |β x| ≤ C) :
    ∀ x ∈ M.bidDomain, 0 < x → β x = M.firstPriceBid v x :=
  fun _ hx hx0 => firstPriceBid_eq_of_ode hv hR hx hx0 (fun a ha hax => hβ a _ ha hax hx) hδ hC

end SymmetricModel

/-! ### Three bidders with the average signal as common value -/

/-- The average of three signals. -/
noncomputable def averageOfThree (x : Fin 3 → ℝ) : ℝ := (x 0 + x 1 + x 2) / 3

theorem averageOfThree_cons (t s : ℝ) (z : Fin 1 → ℝ) :
    averageOfThree (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) = (t + s + z 0) / 3 := rfl

theorem indepValues_average :
    IndepValues (ValueDist.uniformDist 1 one_pos) 1 averageOfThree := by
  refine indepValues_bounded _ (EReal.coe_lt_top 1) (by unfold averageOfThree; fun_prop)
    (fun σ x y => ?_) (fun x _ y _ hxy => ?_) (by simp [averageOfThree])
  · have h0 : ∀ (τ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ), y (τ 0) + y (τ 1) = y 0 + y 1 :=
      fun τ y => by simpa only [Fin.sum_univ_two] using Equiv.sum_comp τ y
    have h1 := h0 σ y
    change (x + y (σ 0) + y (σ 1)) / 3 = (x + y 0 + y 1) / 3
    rw [add_assoc, h1, add_assoc]
  · have h0 := hxy 0
    have h1 := hxy 1
    have h2 := hxy 2
    unfold averageOfThree
    linarith

/-- **Three bidders, uniform independent signals, and the average signal as common value.** -/
noncomputable def averageModel : SymmetricModel 1 := indepModel indepValues_average

theorem averageModel_strictOwn : averageModel.StrictOwn := fun t t' w h _ _ => by
  change (t + w 0 + w 1) / 3 < (t' + w 0 + w 1) / 3
  linarith

/-- In this example `v(x, y) = (2 x + 3 y) / 6` for signals in `(0, 1)`. -/
theorem averageModel_value {v : ℝ → ℝ → ℝ} (hv : averageModel.IsReducedValue v) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) : v x y = (2 * x + 3 * y) / 6 := by
  set D := ValueDist.uniformDist 1 one_pos
  have hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D.f t = 1 := fun t ht => by
    rw [ValueDist.uniformDist_f one_pos ht]; norm_num
  have hF : D.F y = y := by
    rw [ValueDist.uniformDist_F one_pos (Set.Ioo_subset_Icc_self hy), div_one]
  have hpm : averageModel.pairMass x y = y := by
    refine (indepModel_pairMass indepValues_average x y).trans ?_
    rw [hf x hx, hf y hy, hF]; ring
  have hp : (x, y) ∈ averageModel.pairs := by
    change 0 < averageModel.pairMass x y
    rw [hpm]; exact hy.1
  rw [hv.eq_condVal _ _ hp, SymmetricModel.condVal, hpm]
  have e1 : ∀ z : Fin 1 → ℝ, averageModel.u (Fin.cons x (Fin.cons y z : Fin 2 → ℝ)) *
      averageModel.f (Fin.cons x (Fin.cons y z : Fin 2 → ℝ)) =
        (x + y + z 0) / 3 * D.f (z 0) := fun z => by
    have : averageModel.f (Fin.cons x (Fin.cons y z : Fin 2 → ℝ)) = D.f x * (D.f y * D.f (z 0)) :=
        by
      change ∏ i, D.f ((Fin.cons x (Fin.cons y z : Fin 2 → ℝ) : Fin 3 → ℝ) i) = _
      simp [Fin.prod_univ_succ]
    rw [this, hf x hx, hf y hy, one_mul, one_mul]; rfl
  simp only [e1]
  have e2 : ∫ z in Set.Iic (fun _ : Fin 1 => y), (x + y + z 0) / 3 * D.f (z 0) =
      ∫ s in Set.Iic y, (x + y + s) / 3 * D.f s := by
    have := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun s => (x + y + s) / 3 * D.f s) (Set.Iic y)
    rw [← this]
    refine setIntegral_congr_set (Filter.EventuallyEq.of_eq ?_)
    ext z
    simp only [Set.mem_Iic, Set.mem_preimage]
    exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  have e3 : ∫ s in Set.Iic y, (x + y + s) / 3 * D.f s = ∫ s in (0 : ℝ)..y, (x + y + s) / 3 := by
    rw [intervalIntegral.integral_of_le hy.1.le, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Iic (Set.Ioc_subset_Iic_self : Set.Ioc 0 y ⊆ Set.Iic y) fun s hs => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [hf s ⟨hs.1, hs.2.trans_lt hy.2⟩, mul_one]
    · have h0 : ¬ 0 < s := fun h => hs.2 ⟨h, hs.1⟩
      have : D.f s = 0 := by
        change (openSupport ((1 : ℝ) : EReal)).indicator (fun _ => 1 / 1) s = 0
        exact Set.indicator_of_notMem (fun h => h0 h.1) _
      rw [this, mul_zero]
  rw [e2, e3]
  have e4 : ∫ s in (0 : ℝ)..y, (x + y + s) / 3 = (2 * x * y + 3 * y ^ 2) / 6 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, sub_zero, smul_eq_mul]
    ring
  rw [e4]
  have := hy.1.ne'
  field_simp

/-- The signals `(0.7, 0.6, 0)`. -/
noncomputable def regretProfile : Fin 3 → ℝ := Fin.cons (7 / 10) (Fin.cons (6 / 10) fun _ => 0)

theorem regretProfile_mem : regretProfile ∈ cube 3 averageModel.ω := by
  have h : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → t ∈ closedSupport averageModel.ω := fun t ht => by
    change t ∈ closedSupport ((1 : ℝ) : EReal)
    rwa [closedSupport_coe]
  exact cons_mem_cube.2 ⟨h _ (by norm_num), cons_mem_cube.2 ⟨h _ (by norm_num),
    mem_cube.2 fun _ => h _ (by norm_num)⟩⟩

theorem regretProfile_highestRival : highestRival regretProfile 0 = 6 / 10 := by
  refine le_antisymm ((highestRival_le_iff _ _ _).2 fun j hj => ?_)
    (le_highestRival regretProfile (i := 0) (j := 1) (by decide))
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
  refine Fin.cases le_rfl (fun l => ?_) l
  change (0 : ℝ) ≤ 6 / 10
  norm_num

/-- **Three bidders can regret the outcome of the second-price auction** (Krishna, p. 93). At the
signals `(0.7, 0.6, 0)` bidder `1` wins at the price `v(0.6, 0.6) = 0.5`, but the object is worth
`1.3 / 3` to him. So the equilibrium of Proposition 6.1 is not an ex post equilibrium; and `β^II` is
not a dominant strategy (Krishna, p. 90). -/
theorem uniformAverage_regret {v : ℝ → ℝ → ℝ} (hv : averageModel.IsReducedValue v) :
    averageModel.IsSymmetricEq (secondPrice _ 0) (fun x => v x x) ∧
      ¬ (averageModel.auction (secondPrice _ 0)).NoRegret (fun _ x => v x x) ∧
      ¬ (averageModel.auction (secondPrice _ 0)).IsExPost (fun _ x => v x x) ∧
      ¬ (averageModel.auction (secondPrice _ 0)).IsDominant 0 fun x => v x x := by
  have hd := (indepModel_regular indepValues_average).hasPosDiag
  have hs := hv.strictMonoOn_diag averageModel_strictOwn.strictTogether hd
  have hval : averageModel.val 0 regretProfile = 13 / 30 := by
    rw [SymmetricModel.val, ownFirst_first]
    change (7 / 10 + 6 / 10 + 0 : ℝ) / 3 = 13 / 30
    norm_num
  have h1 : highestRival regretProfile 0 < regretProfile 0 := by
    rw [regretProfile_highestRival]
    change (6 / 10 : ℝ) < 7 / 10
    norm_num
  have h2 : averageModel.val 0 regretProfile <
      v (highestRival regretProfile 0) (highestRival regretProfile 0) := by
    rw [hval, regretProfile_highestRival, averageModel_value hv (by norm_num) (by norm_num)]
    norm_num
  have h3 : averageModel.val 0 regretProfile < v (regretProfile 0) (regretProfile 0) := by
    rw [hval]
    change _ < v (7 / 10) (7 / 10)
    rw [averageModel_value hv (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨-, r2, r3⟩ := SymmetricModel.secondPrice_regret hv hs regretProfile_mem h1 h2
  exact ⟨SymmetricModel.proposition_6_1 hv hs, r2, r3,
    (SymmetricModel.secondPrice_not_dominant regretProfile_mem h3).2⟩

/-- **The English and the second-price auction are not equivalent with three bidders** (Krishna,
p. 87). At the signals `(0.7, 0.6, 0)` bidder `1` wins both auctions in equilibrium. He pays `0.5`
in the second-price auction, but `0.4` in the English auction, where he and the last rival have
observed the exit of the bidder with signal `0`. -/
theorem claim_6_nonequivalence {v : ℝ → ℝ → ℝ} (hv : averageModel.IsReducedValue v) :
    (englishOutcome (averageModel.englishProfile regretProfile)).1 0 = 1 ∧
      (englishOutcome (averageModel.englishProfile regretProfile)).2 = 4 / 10 ∧
      winProb 0 (fun j => v (regretProfile j) (regretProfile j)) 0 = 1 ∧
      (secondPrice (Fin 3) 0).payment (fun j => v (regretProfile j) (regretProfile j)) 0 =
        5 / 10 := by
  have hd := (indepModel_regular indepValues_average).hasPosDiag
  have hu := averageModel_strictOwn.strictTogether
  have hs := hv.strictMonoOn_diag hu hd
  have h1 : highestRival regretProfile 0 < regretProfile 0 := by
    rw [regretProfile_highestRival]
    change (6 / 10 : ℝ) < 7 / 10
    norm_num
  obtain ⟨o1, -, o3⟩ := SymmetricModel.englishOutcome_englishBid hu regretProfile_mem 0
  have hn : ∀ s ∈ closedSupport averageModel.ω, 0 ≤ v s s := fun s hs => hv.nonneg hs hs
  have hw : winProb 0 (fun j => v (regretProfile j) (regretProfile j)) 0 = 1 :=
    winProb_of_forall_lt (b := fun j => v (regretProfile j) (regretProfile j))
      (hn _ (mem_cube.1 regretProfile_mem 0)) fun j hj =>
        hs (mem_cube.1 regretProfile_mem j) (mem_cube.1 regretProfile_mem 0)
          ((highestRival_lt_iff _ _ _).1 h1 j hj)
  refine ⟨o1 h1, ?_, hw, ?_⟩
  · rw [o3 (by rw [o1 h1]; exact one_ne_zero), regretProfile_highestRival, SymmetricModel.val,
      ownFirst_first]
    change (6 / 10 + 6 / 10 + 0 : ℝ) / 3 = 4 / 10
    norm_num
  · change winProb 0 _ 0 * max 0 (highestRival _ 0) + (1 - winProb 0 _ 0) * 0 = _
    rw [hw, highestRival_comp hs.monotoneOn regretProfile_mem, regretProfile_highestRival,
      averageModel_value hv (by norm_num) (by norm_num)]
    norm_num

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Building symmetric models with bounded signals, and two bidders

Tools for the examples of Krishna, *Auction Theory*, Chapter 6.

* `BoundedData`, `boundedModel`: the symmetric model for signals in `[0, w]` with `w` finite. The
  values are then bounded, so all integrability conditions hold.
* `PairData`, `pairModel`: two bidders, with the joint density `φ` of `(X₁, X₂)` and the value
  `V₁ = q(X₁, X₂)`. Here `Y₁ = X₂` and `v = q`.
* `pairModel_marg`, `pairModel_highestCdf`, `pairModel_hazard`: the marginal density, `G(y | x)` and
  `g(x | x) / G(x | x)` as integrals of `φ`.
* `pairModel_revenue`: the expected revenues of the first-price and the second-price auction as
  integrals over the triangle `y < x`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Being a symmetric equilibrium depends only on the bids at signals in `[0, ω]`. -/
theorem SymmetricModel.IsSymmetricEq.congr {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))}
    {β β' : ℝ → ℝ} (h : M.IsSymmetricEq A β) (he : ∀ x ∈ closedSupport M.ω, β x = β' x) :
    M.IsSymmetricEq A β' := by
  intro i t ht b
  have key : ∀ b, (M.auction A).interim (fun _ => β') i t b =
      (M.auction A).interim (fun _ => β) i t b := fun b => by
    refine integral_congr_ae ?_
    filter_upwards [M.ae_post_mem_cube ht i] with x hx
    have : playAt (fun _ => β') x = playAt (fun _ => β) x :=
      funext fun j => (he _ (mem_cube.1 hx j)).symm
    simp only [IncompleteGame.devPayoff, this]
  have h1 := h i t ht b
  simp only [he t (M.types_subset ht)] at h1
  rw [key, key]
  exact h1

/-- The assumptions of the symmetric model when the signals lie in `[0, w]` with `w` finite. -/
structure BoundedData (k : ℕ) (w : ℝ) (f u : (Fin (k + 2) → ℝ) → ℝ) : Prop where
  pos : 0 < w
  f_meas : Measurable f
  f_nonneg : ∀ x, 0 ≤ f x
  f_one : ∫ x, f x = 1
  f_symm : SymmetricDensity f
  f_aff : Affiliated f
  f_zero : ∀ x, (∃ i, x i ∉ Set.Icc 0 w) → f x = 0
  u_meas : Measurable u
  u_symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y)
  u_mono : ∀ x y, (∀ i, x i ∈ Set.Icc 0 w) → (∀ i, y i ∈ Set.Icc 0 w) → x ≤ y → u x ≤ u y
  u_zero : u (fun _ => 0) = 0

namespace BoundedData

variable {k : ℕ} {w : ℝ} {f u : (Fin (k + 2) → ℝ) → ℝ}

theorem abs_le (h : BoundedData k w f u) (x : Fin (k + 2) → ℝ) :
    ‖u x * f x‖ ≤ ‖u (fun _ => w) * f x‖ := by
  by_cases hx : ∃ i, x i ∉ Set.Icc 0 w
  · rw [h.f_zero x hx, mul_zero, mul_zero]
  · push Not at hx
    have h0 : (0 : ℝ) ∈ Set.Icc 0 w := ⟨le_rfl, h.pos.le⟩
    have hw : w ∈ Set.Icc 0 w := ⟨h.pos.le, le_rfl⟩
    have h1 := h.u_mono _ _ (fun _ => h0) hx fun i => (hx i).1
    have h2 := h.u_mono _ _ hx (fun _ => hw) fun i => (hx i).2
    rw [h.u_zero] at h1
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end BoundedData

/-- **The symmetric model for signals in a bounded interval `[0, w]`.** -/
noncomputable def boundedModel {k : ℕ} {w : ℝ} {f u : (Fin (k + 2) → ℝ) → ℝ}
    (h : BoundedData k w f u) : SymmetricModel k where
  ω := (w : EReal)
  f := f
  u := u
  ω_pos := by exact_mod_cast h.pos
  f_meas := h.f_meas
  f_nonneg := h.f_nonneg
  f_one := h.f_one
  f_symm := h.f_symm
  f_aff := h.f_aff
  f_zero x hx := h.f_zero x <| by
    by_contra hc
    push Not at hc
    exact hx (mem_cube.2 fun i => by rw [closedSupport_coe]; exact hc i)
  u_meas := h.u_meas
  u_symm := h.u_symm
  u_mono x hx y hy hxy := h.u_mono x y
    (fun i => by have := mem_cube.1 hx i; rwa [closedSupport_coe] at this)
    (fun i => by have := mem_cube.1 hy i; rwa [closedSupport_coe] at this) hxy
  u_zero := h.u_zero
  u_int := by
    have hf : Integrable f := not_imp_comm.1 integral_undef (by rw [h.f_one]; exact one_ne_zero)
    exact (hf.const_mul (u fun _ => w)).mono (h.u_meas.mul h.f_meas).aestronglyMeasurable
      (.of_forall h.abs_le)
  u_int_slice t ht := by
    have hf : Integrable fun z : Fin (k + 1) → ℝ => f (Fin.cons t z) :=
      not_imp_comm.1 integral_undef ht.ne'
    have hm : Measurable fun z : Fin (k + 1) → ℝ => (Fin.cons t z : Fin (k + 2) → ℝ) :=
      (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
    exact (hf.const_mul (u fun _ => w)).mono
      ((h.u_meas.comp hm).mul (h.f_meas.comp hm)).aestronglyMeasurable
      (.of_forall fun z => h.abs_le _)

/-- Two bidders with signals in `[0, w]`: the joint density `φ` of the signals, and the value
`q(x, y)` of a bidder with signal `x` whose rival has the signal `y`. -/
structure PairData (w : ℝ) (φ q : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < w
  meas : Measurable φ
  nonneg : ∀ p, 0 ≤ φ p
  one : ∫ p, φ p = 1
  symm : ∀ a b, φ (a, b) = φ (b, a)
  aff : Affiliated φ
  zero : ∀ a b, (a ∉ Set.Icc 0 w ∨ b ∉ Set.Icc 0 w) → φ (a, b) = 0
  q_meas : Measurable q
  q_mono : ∀ a a' b b', 0 ≤ a → a ≤ a' → a' ≤ w → 0 ≤ b → b ≤ b' → b' ≤ w → q (a, b) ≤ q (a', b')
  q_zero : q (0, 0) = 0

theorem measurable_pairOf : Measurable fun x : Fin 2 → ℝ => (x 0, x 1) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

/-- A function of two variables that does not depend on their order, as a density of a profile. -/
theorem symmetricDensity_pair {φ : ℝ × ℝ → ℝ} (h : ∀ a b, φ (a, b) = φ (b, a)) :
    SymmetricDensity fun x : Fin 2 → ℝ => φ (x 0, x 1) := fun σ x => by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h2 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
  rcases h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [h0, h1]
  · simp only [h0, h1]; exact h _ _

theorem PairData.boundedData {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q) :
    BoundedData 0 w (fun x => φ (x 0, x 1)) fun x => q (x 0, x 1) where
  pos := h.pos
  f_meas := h.meas.comp measurable_pairOf
  f_nonneg _ := h.nonneg _
  f_one := by
    rw [← h.one]
    exact (volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow).measurableEmbedding φ
  f_symm := symmetricDensity_pair h.symm
  f_aff := h.aff.comp (φ := fun x : Fin 2 → ℝ => (x 0, x 1)) (fun _ _ => rfl) fun _ _ => rfl
  f_zero x hx := by
    obtain ⟨i, hi⟩ := hx
    refine h.zero _ _ ?_
    revert hi
    refine Fin.cases Or.inl (fun l hl => Or.inr ?_) i
    rwa [Subsingleton.elim l 0] at hl
  u_meas := h.q_meas.comp measurable_pairOf
  u_symm σ x y := by
    have : y ∘ σ = y := funext fun i => congrArg y (Fin.ext (by omega))
    rw [this]
  u_mono x y hx hy hxy := h.q_mono _ _ _ _ (hx 0).1 (hxy 0) (hy 0).2 (hx 1).1 (hxy 1) (hy 1).2
  u_zero := h.q_zero

/-- **The symmetric model with two bidders.** -/
noncomputable def pairModel {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q) : SymmetricModel 0 :=
  boundedModel h.boundedData

variable {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q)

theorem pairModel_closed {x : ℝ} : x ∈ closedSupport (pairModel h).ω ↔ 0 ≤ x ∧ x ≤ w := by
  change x ∈ closedSupport (w : EReal) ↔ _
  rw [closedSupport_coe]; rfl

theorem pairModel_open {x : ℝ} : x ∈ openSupport (pairModel h).ω ↔ 0 < x ∧ x < w := by
  change (0 < x ∧ (x : EReal) < (w : EReal)) ↔ _
  rw [EReal.coe_lt_coe_iff]

theorem pairModel_pairMass (t s : ℝ) : (pairModel h).pairMass t s = φ (t, s) := by
  have h1 : (Set.Iic (fun _ : Fin 0 => s)) = Set.univ :=
    Set.eq_univ_of_forall fun z => Set.mem_Iic.2 fun i => i.elim0
  rw [SymmetricModel.pairMass, h1, setIntegral_univ]
  refine (integral_congr_ae (g := fun _ => φ (t, s)) (.of_forall fun z => rfl)).trans ?_
  rw [integral_const, volume_pi, measureReal_def, Measure.pi_univ]
  simp

/-- An integral over the signals of the single rival. -/
theorem integral_fin_one (g : ℝ → ℝ) : ∫ z : Fin 1 → ℝ, g (z 0) = ∫ s, g s :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g

theorem pairModel_marg (t : ℝ) : (pairModel h).marg t = ∫ s, φ (t, s) :=
  integral_fin_one fun s => φ (t, s)

theorem pairModel_finite (t s : ℝ) : (pairModel h).FiniteAt t s := by
  have h1 : IntegrableOn (fun _ : Fin 0 → ℝ => φ (t, s)) (Set.Iic fun _ => s) :=
    (integrable_const _).integrableOn
  exact h1

theorem pairModel_highestDensity (t s : ℝ) :
    (pairModel h).highestDensity t s = φ (t, s) / ∫ s, φ (t, s) := by
  rw [SymmetricModel.highestDensity, pairModel_pairMass, pairModel_marg]
  simp

/-- `G(y | t)` for a type `t`. -/
theorem pairModel_highestCdf {t : ℝ} (ht : t ∈ (pairModel h).types) (y : ℝ) :
    (pairModel h).highestCdf t y = (∫ s in Set.Iic y, φ (t, s)) / ∫ s, φ (t, s) := by
  rw [SymmetricModel.highestCdf_eq_integral ht]
  simp only [pairModel_highestDensity]
  exact integral_div _ _

/-- `g(t | t) / G(t | t)` for a type `t`. -/
theorem pairModel_hazard {t : ℝ} (ht : t ∈ (pairModel h).types) :
    (pairModel h).hazard t = φ (t, t) / ∫ s in Set.Iic t, φ (t, s) := by
  have h1 : 0 < ∫ s, φ (t, s) := by rw [← pairModel_marg h]; exact ht
  rw [SymmetricModel.hazard, pairModel_highestDensity, pairModel_highestCdf h ht,
    div_div_div_cancel_right₀ h1.ne']

/-- **`v(x, y) = q(x, y)`** for two bidders. -/
theorem pairModel_value : (pairModel h).IsReducedValue fun x y => q (x, y) :=
  SymmetricModel.isReducedValue_two _

theorem pairModel_val (x : Fin 2 → ℝ) :
    (pairModel h).val 0 x = q (x 0, x 1) ∧ (pairModel h).val 1 x = q (x 1, x 0) := ⟨rfl, rfl⟩

/-- Expectations over the signals. -/
theorem pairModel_integral (g : ℝ × ℝ → ℝ) :
    ∫ x, g (x 0, x 1) ∂(pairModel h).law = ∫ p, g p * φ p ∧
      (Integrable (fun x : Fin 2 → ℝ => g (x 0, x 1)) (pairModel h).law ↔
        Integrable fun p => g p * φ p) := by
  have hm := h.meas.comp measurable_pairOf
  have mp := volume_preserving_finTwoArrow ℝ
  constructor
  · refine (integral_withDensity_ofReal_eq hm (fun _ => h.nonneg _) _).trans ?_
    exact mp.integral_comp (MeasurableEquiv.finTwoArrow).measurableEmbedding fun p => g p * φ p
  · refine (integrable_withDensity_ofReal_iff hm (fun _ => h.nonneg _) _).trans ?_
    exact mp.integrable_comp_emb (MeasurableEquiv.finTwoArrow).measurableEmbedding
      (g := fun p => g p * φ p)

/-- An integral over the plane as an iterated integral over the triangle `y < x`, for a symmetric
integrand. -/
theorem integral_triangle {g : ℝ × ℝ → ℝ} (hg : Integrable g) (hs : ∀ a b, g (a, b) = g (b, a)) :
    ∫ p, g p = 2 * ∫ x, ∫ y in Set.Iio x, g (x, y) := by
  set A : Set (ℝ × ℝ) := {p | p.2 < p.1}
  set B : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hB : MeasurableSet B := measurableSet_lt measurable_fst measurable_snd
  have hd : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst
      measurable_snd)]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => ?_)
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [this]; simp
  have hAB : (A ∪ B : Set (ℝ × ℝ)) =ᵐ[volume] Set.univ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hd] with p hp
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    exact (lt_or_gt_of_ne hp).symm
  have hdis : Disjoint A B := Set.disjoint_left.2 fun p h1 h2 => lt_asymm (a := p.1) h2 h1
  have e1 : ∫ p, g p = (∫ p in A, g p) + ∫ p in B, g p := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hAB,
      setIntegral_union hdis hB hg.integrableOn hg.integrableOn]
  have e2 : ∫ p in B, g p = ∫ p in A, g p := by
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding g A
    rw [Measure.volume_eq_prod, ← this]
    exact setIntegral_congr_fun hB fun p _ => (hs _ _).symm
  have e3 : ∫ p in A, g p = ∫ x, ∫ y in Set.Iio x, g (x, y) := by
    rw [← integral_indicator hA, Measure.volume_eq_prod, integral_prod _ (hg.indicator hA)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← integral_indicator measurableSet_Iio]
    rfl
  rw [e1, e2, e3]; ring

/-- The two order statistics of two numbers. -/
theorem orderStat_pair (b : Fin 2 → ℝ) :
    orderStat 1 b = max (b 0) (b 1) ∧ orderStat 2 b = min (b 0) (b 1) := by
  rcases le_total (b 0) (b 1) with h | h
  · have hj : ∀ j, b j ≤ b 1 := fun j => Fin.cases h (fun l => by rw [Subsingleton.elim l 0]; rfl) j
    rw [orderStat_one_eq_of_forall_le hj, max_eq_right h, min_eq_left h,
      ← highestRival_eq_orderStat_two hj]
    refine ⟨rfl, le_antisymm ((highestRival_le_iff _ _ _).2 fun j hj => ?_)
      (le_highestRival b (by decide))⟩
    rw [show j = 0 by omega]
  · have hj : ∀ j, b j ≤ b 0 := fun j =>
      Fin.cases le_rfl (fun l => by rw [Subsingleton.elim l 0]; exact h) j
    rw [orderStat_one_eq_of_forall_le hj, max_eq_left h, min_eq_right h,
      ← highestRival_eq_orderStat_two hj]
    refine ⟨rfl, le_antisymm ((highestRival_le_iff _ _ _).2 fun j hj => ?_)
      (le_highestRival b (by decide))⟩
    rw [show j = 1 by omega]

/-- Expected revenues with two bidders who follow `β ≥ 0`: the higher bid in the first-price
auction, and the lower bid in the second-price auction. -/
theorem pairModel_revenue {β : ℝ → ℝ} (hβ : ∀ x, 0 ≤ x → x ≤ w → 0 ≤ β x) :
    (pairModel h).expRevenue (firstPrice _ 0) β = ∫ p, max (β p.1) (β p.2) * φ p ∧
      (pairModel h).expRevenue (secondPrice _ 0) β = ∫ p, min (β p.1) (β p.2) * φ p := by
  have h0 : ∀ᵐ x ∂(pairModel h).law, ∀ j, 0 ≤ β (x j) :=
    (pairModel h).ae_law_mem_cube.mono fun x hx j =>
      have := (pairModel_closed h).1 (mem_cube.1 hx j)
      hβ _ this.1 this.2
  constructor
  · refine Eq.trans (integral_congr_ae (h0.mono fun x hx => ?_))
      (pairModel_integral h fun p => max (β p.1) (β p.2)).1
    simp only
    rw [firstPrice_revenueAt _ hx, (orderStat_pair _).1]
  · refine Eq.trans (integral_congr_ae (h0.mono fun x hx => ?_))
      (pairModel_integral h fun p => min (β p.1) (β p.2)).1
    simp only
    rw [secondPrice_revenueAt _ hx, (orderStat_pair _).2]

/-- A bounded density has integrable slices. -/
theorem PairData.integrable_slice (h : PairData w φ q) {C : ℝ} (hC : ∀ p, φ p ≤ C) (t : ℝ) :
    Integrable fun s => φ (t, s) := by
  have h1 : IntegrableOn (fun s => φ (t, s)) (Set.Icc 0 w) :=
    Integrable.of_bound (h.meas.comp measurable_prodMk_left).aestronglyMeasurable C
      (.of_forall fun s => by rw [Real.norm_of_nonneg (h.nonneg _)]; exact hC _)
  refine (integrable_indicator_iff measurableSet_Icc).2 h1 |>.congr (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Icc 0 w
  · exact Set.indicator_of_mem hs _
  · exact (Set.indicator_of_notMem hs _).trans (h.zero _ _ (Or.inr hs)).symm

/-- **The regularity conditions of the first-price auction** in terms of `φ`. The function `r` is
`g(t | t) / G(t | t)`. -/
theorem pairModel_regular {r : ℝ → ℝ} (hint : ∀ t, Integrable fun s => φ (t, s))
    (hpos : ∀ t, 0 < t → t < w → 0 < ∫ s in Set.Iic t, φ (t, s))
    (hr : ∀ t, 0 < t → t < w → φ (t, t) = r t * ∫ s in Set.Iic t, φ (t, s))
    (hi : ∀ a b, 0 < a → a ≤ b → b ≤ w → 0 < ∫ s, φ (b, s) → IntervalIntegrable r volume a b) :
    (pairModel h).FirstPriceRegular ∧
      ∀ t, 0 < t → t < w → t ∈ (pairModel h).types ∧ (pairModel h).hazard t = r t := by
  have h1 : ∀ t, 0 < t → t < w → t ∈ (pairModel h).types := fun t h0 h1 => by
    change 0 < (pairModel h).marg t
    rw [pairModel_marg]
    exact (hpos t h0 h1).trans_le (setIntegral_le_integral (hint t) (.of_forall fun s => h.nonneg
        _))
  have h2 : ∀ t, 0 < t → t < w → (pairModel h).hazard t = r t := fun t h0 h2 => by
    rw [pairModel_hazard h (h1 t h0 h2), hr t h0 h2, mul_div_cancel_right₀ _ (hpos t h0 h2).ne']
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, fun t _ => pairModel_finite h t t,
    fun a b ha hab hb => ?_⟩, fun t h0 h3 => ⟨h1 t h0 h3, h2 t h0 h3⟩⟩
  · obtain ⟨a, b⟩ := (pairModel_open h).1 ht
    exact h1 t a b
  · obtain ⟨a, b⟩ := (pairModel_open h).1 ht
    rw [pairModel_highestCdf h (h1 t a b)]
    refine div_pos (hpos t a b) ?_
    rw [← pairModel_marg h]; exact h1 t a b
  · have hbw := ((pairModel_closed h).1 ((pairModel h).types_subset hb)).2
    refine (hi a b ha hab hbw (by rw [← pairModel_marg h]; exact hb)).congr_ae ?_
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (h2 t (ha.trans ht.1) (ht.2.trans_le hbw)).symm

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The mineral rights model: Bayes' rule and proportional signals

Tools for Example 6.1 and Problem 6.4 of Krishna, *Auction Theory* (pp. 90-91 and 103), where the
object has a common value `V` and, given `V = v`, the signals are independent and uniform on
`[0, c v]`.

* `bayes_effectiveValue`: if `(V, X)` has a joint density `j(v, x)`, then `X` has the density
  `f(x) = ∫ j(v, x) dv`, and `E[V | X = x] = ∫ v j(v, x) dv / f(x)`.
* `proportionalLaw`: the joint law of `V` and `X_i = c V U_i`, with `U_i` independent and uniform on
  `[0, 1]`, which is the same as independent uniform signals on `[0, c v]` given `V = v`.
* `proportionalLaw_eq`: its density is `h(v) / (c v)ⁿ` for `0 < x_i ≤ c v`, where `h` is the density
  of `V`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations

/-! ### Bayes' rule -/

/-- **Bayes' rule for a common value.** Let `(V, X)` have the joint density `j` with respect to
`dv ν(dx)`, and let `V` have a finite mean. If `f(x) = ∫ j(v, x) dv` and
`u(x) f(x) = ∫ v j(v, x) dv` for almost every `x`, then the signals `X` have the density `f`, and
`u(X) = E[V | X]`. -/
theorem bayes_effectiveValue {E : Type*} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
    {P : Measure (ℝ × E)} [IsProbabilityMeasure P] {j : ℝ × E → ℝ} (hj : Measurable j)
    (hj0 : ∀ p, 0 ≤ j p)
    (hP : P = ((volume : Measure ℝ).prod ν).withDensity fun p => ENNReal.ofReal (j p))
    (hV : Integrable (fun p => p.1) P) {f u : E → ℝ} (hf : Measurable f) (hu : Measurable u)
    (hfj : ∀ᵐ x ∂ν, f x = ∫ v, j (v, x)) (huj : ∀ᵐ x ∂ν, u x * f x = ∫ v, v * j (v, x)) :
    P.map (fun p => p.2) = ν.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      IsEffectiveValue P (fun p => p.2) (fun p => p.1) u := by
  have hjE : Measurable fun p => ENNReal.ofReal (j p) := hj.ennreal_ofReal
  have hji : Integrable j ((volume : Measure ℝ).prod ν) := by
    have h1 : Integrable (fun _ : ℝ × E => (1 : ℝ)) P := integrable_const _
    rw [hP, integrable_withDensity_ofReal_iff hj hj0] at h1
    simpa using h1
  have hf0 : ∀ᵐ x ∂ν, 0 ≤ f x := hfj.mono fun x hx => by
    rw [hx]; exact integral_nonneg fun _ => hj0 _
  have hmap : P.map (fun p => p.2) = ν.withDensity fun x => ENNReal.ofReal (f x) := by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    have hGs : Measurable fun p : ℝ × E => G p.2 := hG.comp measurable_snd
    rw [lintegral_map hG measurable_snd, hP,
      lintegral_withDensity_eq_lintegral_mul _ hjE hGs,
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hG,
      lintegral_prod_symm' _ (hjE.mul hGs)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfj, hji.prod_left_ae] with x hx hi
    simp only [Pi.mul_apply]
    have hjx : Measurable fun v => ENNReal.ofReal (j (v, x)) := hjE.comp measurable_prodMk_right
    rw [lintegral_mul_const _ hjx, hx,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => hj0 _)]
  refine ⟨hmap, hu, ?_⟩
  have hVj : Integrable (fun p : ℝ × E => p.1 * j p) ((volume : Measure ℝ).prod ν) := by
    rwa [hP, integrable_withDensity_ofReal_iff hj hj0] at hV
  have hif : ∀ g : E → ℝ, Integrable g (P.map fun p => p.2) ↔
      Integrable (fun x => g x * f x) ν := fun g => by
    have h1 : (fun x => ENNReal.ofReal (f x)) =ᵐ[ν] fun x => ENNReal.ofReal (max (f x) 0) :=
      hf0.mono fun x hx => by simp only [max_eq_left hx]
    rw [hmap, withDensity_congr_ae h1, integrable_withDensity_ofReal_iff (hf.max measurable_const)
      fun _ => le_max_right _ _]
    exact integrable_congr (hf0.mono fun x hx => by simp only [max_eq_left hx])
  have hint : ∀ g : E → ℝ, ∫ x, g x ∂(P.map fun p => p.2) = ∫ x, g x * f x ∂ν := fun g => by
    have h1 : (fun x => ENNReal.ofReal (f x)) =ᵐ[ν] fun x => ENNReal.ofReal (max (f x) 0) :=
      hf0.mono fun x hx => by simp only [max_eq_left hx]
    rw [hmap, withDensity_congr_ae h1, integral_withDensity_ofReal_eq (hf.max measurable_const)
      fun _ => le_max_right _ _]
    exact integral_congr_ae (hf0.mono fun x hx => by simp only [max_eq_left hx])
  have hui : Integrable (fun x => u x * f x) ν :=
    hVj.integral_prod_right.congr (huj.mono fun x hx => hx.symm)
  have hum : Integrable u (P.map fun p => p.2) := (hif u).2 hui
  have hui' : Integrable (fun p : ℝ × E => u p.2) P := hum.comp_measurable measurable_snd
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le hV
    (fun s _ _ => hui'.integrableOn) (fun s hs _ => ?_)
    (hu.comp (comap_measurable _)).aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hs
  have e1 : ∫ p in (fun p : ℝ × E => p.2) ⁻¹' A, u p.2 ∂P = ∫ x, A.indicator u x * f x ∂ν := by
    rw [← hint, integral_map measurable_snd.aemeasurable (hu.indicator hA).aestronglyMeasurable,
      ← integral_indicator (measurable_snd hA)]
    rfl
  have e2 : ∫ p in (fun p : ℝ × E => p.2) ⁻¹' A, p.1 ∂P =
      ∫ p, A.indicator (fun _ => (1 : ℝ)) p.2 * (p.1 * j p) ∂((volume : Measure ℝ).prod ν) := by
    rw [← integral_indicator (measurable_snd hA), hP, integral_withDensity_ofReal_eq hj hj0]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : p.2 ∈ A
    · simp only [Set.indicator_of_mem h, one_mul,
        Set.indicator_of_mem (show p ∈ (fun p : ℝ × E => p.2) ⁻¹' A from h)]
    · simp only [Set.indicator_of_notMem h, zero_mul,
        Set.indicator_of_notMem (show p ∉ (fun p : ℝ × E => p.2) ⁻¹' A from h)]
  have hi2 : Integrable (fun p : ℝ × E => A.indicator (fun _ => (1 : ℝ)) p.2 * (p.1 * j p))
      ((volume : Measure ℝ).prod ν) :=
    hVj.bdd_mul (c := 1) ((measurable_const.indicator hA).comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => by
        by_cases h : p.2 ∈ A
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h])
  rw [e1, e2, integral_prod_symm _ hi2]
  refine integral_congr_ae (huj.mono fun x hx => ?_)
  simp only
  rw [integral_const_mul, ← hx]
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, one_mul]
  · simp only [Set.indicator_of_notMem h, zero_mul]

/-! ### Proportional signals -/

/-- `n` independent draws from the uniform distribution on `[0, 1]`. -/
noncomputable def unitCubeLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitCubeLaw (n : ℕ) : IsProbabilityMeasure (unitCubeLaw n) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by simp⟩
  unfold unitCubeLaw; infer_instance

/-- **The joint law of `V` and the signals**: `V` has the density `h`, and `X_i = c V U_i` with
`U_1, ..., U_n` independent and uniform on `[0, 1]`. Given `V = v` the signals are independent and
uniform on `[0, c v]`. -/
noncomputable def proportionalLaw (n : ℕ) (c : ℝ) (h : ℝ → ℝ) : Measure (ℝ × (Fin n → ℝ)) :=
  ((volume.withDensity fun v => ENNReal.ofReal (h v)).prod (unitCubeLaw n)).map
    fun p => (p.1, fun i => c * p.1 * p.2 i)

open Classical in
/-- The joint density of `V` and the signals: `h(v) / (c v)ⁿ` if `0 < x_i ≤ c v` for all `i`. -/
noncomputable def proportionalDensity (n : ℕ) (c : ℝ) (h : ℝ → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  if ∀ i, 0 < p.2 i ∧ p.2 i ≤ c * p.1 then h p.1 / (c * p.1) ^ n else 0

theorem measurable_proportionalDensity (n : ℕ) (c : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (proportionalDensity n c h) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {p : ℝ × (Fin n → ℝ) | ∀ i, 0 < p.2 i ∧ p.2 i ≤ c * p.1} =
        ⋂ i, {p | 0 < p.2 i} ∩ {p | p.2 i ≤ c * p.1} := by ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        (measurable_const.mul measurable_fst))
  · exact (hh.comp measurable_fst).div ((measurable_const.mul measurable_fst).pow_const _)

/-- **The joint density of `(V, X)`** (Krishna, p. 90, there `1 / (8 v³)` for three signals that are
uniform on `[0, 2 v]`). -/
theorem proportionalLaw_eq (n : ℕ) {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ} (hh : Measurable h)
    (hz : ∀ v ≤ 0, h v = 0) : proportionalLaw n c h =
      ((volume : Measure ℝ).prod volume).withDensity fun p =>
        ENNReal.ofReal (proportionalDensity n c h p) := by
  have := isProbabilityMeasure_unitCubeLaw n
  have hm : Measurable fun p : ℝ × (Fin n → ℝ) => (p.1, fun i => c * p.1 * p.2 i) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      (measurable_const.mul measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  have hU : unitCubeLaw n = (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun _ => Set.Ioc 0 1) := by
    rw [unitCubeLaw, volume_pi, Measure.restrict_pi_pi, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hd := (measurable_proportionalDensity n c hh).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hGm : Measurable fun p : ℝ × (Fin n → ℝ) => G (p.1, fun i => c * p.1 * p.2 i) := hG.comp hm
  rw [proportionalLaw, lintegral_map hG hm, lintegral_prod _ hGm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hh.ennreal_ofReal.aemeasurable
      hGm.lintegral_prod_right'.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd hG, lintegral_prod _ (hd.mul hG).aemeasurable]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply]
  rcases le_or_gt v 0 with hv | hv
  · simp only [proportionalDensity, hz v hv, ENNReal.ofReal_zero, zero_mul, zero_div, ite_self,
      lintegral_zero]
  have hcv : 0 < c * v := mul_pos hc hv
  have hGv : Measurable fun x : Fin n → ℝ => G (v, x) := hG.comp measurable_prodMk_left
  -- change of variables `x = c v u`
  have hdv : Measurable fun x : Fin n → ℝ =>
      ENNReal.ofReal (proportionalDensity n c h (v, x)) * G (v, x) :=
    (hd.comp measurable_prodMk_left).mul hGv
  have hs := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hcv.ne'
  have e1 : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (proportionalDensity n c h (v, x)) * G (v, x) =
      ENNReal.ofReal ((c * v) ^ n) * ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal (proportionalDensity n c h (v, (c * v) • y)) * G (v, (c * v) • y) := by
    rw [← lintegral_map hdv (measurable_const_smul (c * v)), hs, lintegral_smul_measure,
      Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hcv n)), smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_pos hcv n).le, mul_inv_cancel₀ (pow_pos hcv n).ne',
      ENNReal.ofReal_one, one_mul]
  rw [e1, hU, ← lintegral_indicator hbox, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have hiff : (∀ i, 0 < ((c * v) • y) i ∧ ((c * v) • y) i ≤ c * v) ↔
      y ∈ Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_univ_pi, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    rw [mul_pos_iff_of_pos_left hcv, mul_le_iff_le_one_right hcv]
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1
  · have e2 : proportionalDensity n c h (v, (c * v) • y) = h v / (c * v) ^ n := ite_eq_left
      (hiff.2 hy)
    rw [Set.indicator_of_mem hy, e2, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hcv n).le,
      mul_div_cancel₀ _ (pow_pos hcv n).ne']
    rfl
  · have : ¬ ∀ i, 0 < ((c * v) • y) i ∧ ((c * v) • y) i ≤ c * v := fun h => hy (hiff.1 h)
    simp only [Set.indicator_of_notMem hy, proportionalDensity, this, ↓reduceIte,
      ENNReal.ofReal_zero, zero_mul, mul_zero]

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 6.1: three bidders with a common value

Krishna, *Auction Theory*, pp. 90-91. The common value `V` is uniform on `[0, 1]`; given `V = v` the
signals of the three bidders are independent and uniform on `[0, 2 v]`.

* `mineralLaw`: the joint law of `V` and the signals; its density is `1 / (8 v³)`.
* `example_6_1_density`: the signals have the density `(4 - z²) / (16 z²)`, where `z` is the highest
  signal, and `E[V | X = x] = 2 z / (2 + z)`.
* `mineralModel`: the example as an instance of the symmetric model.
* `example_6_1`: `v(x, y) = 2 max (x, y) / (2 + max (x, y))` and `β^II(x) = 2 x / (2 + x)`.
* `example_6_1_v_not_strict`: `v` is not strictly increasing in `x`, contrary to the assumption on
  p. 89. The weaker condition `StrictTogether` holds.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The uniform density on `(0, 1]`. -/
noncomputable def unitDensity : ℝ → ℝ := (Set.Ioc 0 1).indicator fun _ => 1

/-- **The joint law of `(V, X)` in Example 6.1.** -/
noncomputable def mineralLaw : Measure (ℝ × (Fin 3 → ℝ)) := proportionalLaw 3 2 unitDensity

theorem measurable_unitDensity : Measurable unitDensity := measurable_const.indicator
  measurableSet_Ioc

theorem isProbabilityMeasure_mineralLaw : IsProbabilityMeasure mineralLaw := by
  have h1 := isProbabilityMeasure_unitCubeLaw 3
  have h2 : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun v =>
      ENNReal.ofReal (unitDensity v)) := ⟨by
    have e : (fun v => ENNReal.ofReal (unitDensity v)) = (Set.Ioc (0 : ℝ) 1).indicator 1 := by
      funext v
      by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
      · simp [unitDensity, Set.indicator_of_mem hv]
      · simp [unitDensity, Set.indicator_of_notMem hv]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, e,
      lintegral_indicator_one measurableSet_Ioc]
    simp⟩
  refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable ?_)).2 inferInstance
  exact measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_const.mul measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))

/-- The signals `(0, 2]³`. -/
def mineralBox : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ioc 0 2

/-- **The joint density of the signals** (Krishna, p. 90): `(4 - z²) / (16 z²)` with
`z = max (x₁, x₂, x₃)`. -/
noncomputable def mineralDensity : (Fin 3 → ℝ) → ℝ :=
  mineralBox.indicator fun x => (4 - orderStat 1 x ^ 2) / (16 * orderStat 1 x ^ 2)

/-- `E[V | X = x] = 2 z / (2 + z)` (Krishna, p. 91). -/
noncomputable def mineralValue (x : Fin 3 → ℝ) : ℝ := 2 * orderStat 1 x / (2 + orderStat 1 x)

theorem measurable_mineralValue : Measurable mineralValue := by
  have := measurable_orderStat (ι := Fin 3) 1
  unfold mineralValue; fun_prop

theorem measurable_mineralDensity : Measurable mineralDensity := by
  have := measurable_orderStat (ι := Fin 3) 1
  refine Measurable.indicator (by fun_prop) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem orderStat_mem_of_box {x : Fin 3 → ℝ} (hx : x ∈ mineralBox) :
    0 < orderStat 1 x ∧ orderStat 1 x ≤ 2 := by
  have h := fun i => hx i (Set.mem_univ i)
  refine ⟨?_, (orderStat_one_le_iff _ _).2 fun i => (h i).2⟩
  exact (h 0).1.trans_le ((orderStat_one_le_iff _ _).1 le_rfl 0)

theorem mineralDensity_nonneg (x : Fin 3 → ℝ) : 0 ≤ mineralDensity x :=
  Set.indicator_nonneg (fun x hx => by
    obtain ⟨h1, h2⟩ := orderStat_mem_of_box hx
    exact div_nonneg (by nlinarith) (by positivity)) x

/-- The joint density of `(V, X)` on the relevant range of `v`. -/
theorem mineral_joint {x : Fin 3 → ℝ} (hx : x ∈ mineralBox) (v : ℝ) :
    proportionalDensity 3 2 unitDensity (v, x) =
      (Set.Icc (orderStat 1 x / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v := by
  have h := fun i => hx i (Set.mem_univ i)
  obtain ⟨hz, -⟩ := orderStat_mem_of_box hx
  have hiff : (∀ i, 0 < x i ∧ x i ≤ 2 * v) ↔ orderStat 1 x / 2 ≤ v := by
    rw [div_le_iff₀ two_pos, orderStat_one_le_iff]
    exact ⟨fun h i => by linarith [(h i).2], fun h' i => ⟨(h i).1, by linarith [h' i]⟩⟩
  by_cases h1 : orderStat 1 x / 2 ≤ v
  · have hv : 0 < v := (half_pos hz).trans_le h1
    have e1 : proportionalDensity 3 2 unitDensity (v, x) = unitDensity v / (2 * v) ^ 3 :=
      ite_eq_left (hiff.2 h1)
    rw [e1]
    by_cases h2 : v ≤ 1
    · rw [Set.indicator_of_mem (show v ∈ Set.Icc _ _ from ⟨h1, h2⟩), unitDensity,
        Set.indicator_of_mem (show v ∈ Set.Ioc _ _ from ⟨hv, h2⟩)]
      congr 1; ring
    · rw [Set.indicator_of_notMem fun h => h2 h.2, unitDensity,
        Set.indicator_of_notMem fun h => h2 h.2, zero_div]
  · have e1 : proportionalDensity 3 2 unitDensity (v, x) = 0 := ite_eq_right fun h => h1 (hiff.1 h)
    rw [e1, Set.indicator_of_notMem fun h => h1 h.1]

theorem mineral_integrals {z : ℝ} (hz : 0 < z) (h2 : z ≤ 2) :
    ∫ v, (Set.Icc (z / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v = (4 - z ^ 2) / (16 * z ^ 2) ∧
      ∫ v, v * (Set.Icc (z / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v =
        2 * z / (2 + z) * ((4 - z ^ 2) / (16 * z ^ 2)) := by
  have hz2 : z / 2 ≤ 1 := by linarith
  have hpos : ∀ v ∈ Set.Icc (z / 2) 1, v ≠ 0 := fun v hv => ((half_pos hz).trans_le hv.1).ne'
  have c1 : ContinuousOn (fun v : ℝ => 1 / (8 * v ^ 3)) (Set.Icc (z / 2) 1) :=
    continuousOn_const.div (by fun_prop) fun v hv => by have := hpos v hv; positivity
  have c2 : ContinuousOn (fun v : ℝ => 1 / (8 * v ^ 2)) (Set.Icc (z / 2) 1) :=
    continuousOn_const.div (by fun_prop) fun v hv => by have := hpos v hv; positivity
  constructor
  · rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hz2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz2
        (f := fun v => -(16 * v ^ 2)⁻¹) (ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop)
          fun v hv => by have := hpos v hv; positivity)) (fun v hv => ?_)
        (c1.intervalIntegrable_of_Icc hz2)]
    · field_simp; ring
    · have hv0 := hpos v (Set.Ioo_subset_Icc_self hv)
      refine ((((hasDerivAt_pow 2 v).const_mul 16).inv (by positivity)).neg).congr_deriv ?_
      field_simp
      ring
  · have e : (fun v => v * (Set.Icc (z / 2) 1).indicator (fun v => 1 / (8 * v ^ 3)) v) =
        (Set.Icc (z / 2) 1).indicator fun v => 1 / (8 * v ^ 2) := by
      funext v
      by_cases hv : v ∈ Set.Icc (z / 2) 1
      · have := hpos v hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
        field_simp
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]
    rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hz2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz2
        (f := fun v => -(8 * v)⁻¹) (ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop)
          fun v hv => by have := hpos v hv; positivity)) (fun v hv => ?_)
        (c2.intervalIntegrable_of_Icc hz2)]
    · have : 2 + z ≠ 0 := by positivity
      field_simp; ring
    · have hv0 := hpos v (Set.Ioo_subset_Icc_self hv)
      refine ((((hasDerivAt_id v).const_mul 8).inv (by simpa using hv0)).neg).congr_deriv ?_
      simp only [id]
      field_simp

/-- **Example 6.1: the density of the signals and the expected value** (Krishna, pp. 90-91). If `V`
is uniform on `[0, 1]` and given `V = v` the three signals are independent and uniform on `[0, 2
v]`, then the signals have the joint density `(4 - z²) / (16 z²)`, with `z` the highest signal, and
`E[V | X = x] = 2 z / (2 + z)`. The conditional density of `V` is
`f(v | x) = (1 / (8 v³)) (16 z² / (4 - z²))` on `[z / 2, 1]`. -/
theorem example_6_1_density :
    mineralLaw.map (fun p => p.2) =
        volume.withDensity (fun x => ENNReal.ofReal (mineralDensity x)) ∧
      IsEffectiveValue mineralLaw (fun p => p.2) (fun p => p.1) mineralValue ∧
      ∀ x ∈ mineralBox, orderStat 1 x < 2 → ∀ v,
        proportionalDensity 3 2 unitDensity (v, x) / mineralDensity x =
          (Set.Icc (orderStat 1 x / 2) 1).indicator (fun v =>
            1 / (8 * v ^ 3) * (16 * orderStat 1 x ^ 2 / (4 - orderStat 1 x ^ 2))) v := by
  have hP := isProbabilityMeasure_mineralLaw
  have h0 : ∀ v, 0 ≤ unitDensity v := Set.indicator_nonneg fun _ _ => zero_le_one
  have hz : ∀ v ≤ 0, unitDensity v = 0 := fun v hv =>
    Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 hv)) _
  have hL : mineralLaw = _ := proportionalLaw_eq 3 two_pos measurable_unitDensity hz
  have hjm := measurable_proportionalDensity 3 2 measurable_unitDensity
  have hj0 : ∀ p, 0 ≤ proportionalDensity 3 2 unitDensity p := fun p => by
    unfold proportionalDensity
    split_ifs with h
    · have : 0 < 2 * p.1 := (h 0).1.trans_le (h 0).2
      exact div_nonneg (h0 _) (pow_pos this _).le
    · exact le_rfl
  have hV : Integrable (fun p : ℝ × (Fin 3 → ℝ) => p.1) mineralLaw := by
    refine Integrable.of_bound measurable_fst.aestronglyMeasurable 1 ?_
    rw [hL, ae_withDensity_iff hjm.ennreal_ofReal]
    refine .of_forall fun p hp => ?_
    have hp' : proportionalDensity 3 2 unitDensity p ≠ 0 := fun h => hp (by rw [h]; simp)
    unfold proportionalDensity at hp'
    split_ifs at hp' with h
    · have h1 : unitDensity p.1 ≠ 0 := fun h' => hp' (by rw [h', zero_div])
      have h2 : p.1 ∈ Set.Ioc (0 : ℝ) 1 := Set.mem_of_indicator_ne_zero h1
      rw [Real.norm_of_nonneg h2.1.le]; exact h2.2
    · exact absurd rfl hp'
  have hout : ∀ x, x ∉ mineralBox → ∀ v, proportionalDensity 3 2 unitDensity (v, x) = 0 := by
    intro x hx v
    by_contra hc
    unfold proportionalDensity at hc
    split_ifs at hc with h
    · have h1 : unitDensity v ≠ 0 := fun h' => hc (by simp only [h', zero_div])
      have h2 : v ∈ Set.Ioc (0 : ℝ) 1 := Set.mem_of_indicator_ne_zero h1
      exact hx fun i _ => ⟨(h i).1, (h i).2.trans (by simp only; linarith [h2.2])⟩
    · exact hc rfl
  have e1 : ∀ x, mineralDensity x = ∫ v, proportionalDensity 3 2 unitDensity (v, x) := fun x => by
    by_cases hx : x ∈ mineralBox
    · obtain ⟨a, b⟩ := orderStat_mem_of_box hx
      simp only [mineral_joint hx]
      rw [(mineral_integrals a b).1, mineralDensity, Set.indicator_of_mem hx]
    · simp only [hout x hx, integral_zero]
      exact Set.indicator_of_notMem hx _
  have e2 : ∀ x, mineralValue x * mineralDensity x =
      ∫ v, v * proportionalDensity 3 2 unitDensity (v, x) := fun x => by
    by_cases hx : x ∈ mineralBox
    · obtain ⟨a, b⟩ := orderStat_mem_of_box hx
      simp only [mineral_joint hx]
      rw [(mineral_integrals a b).2, mineralDensity, Set.indicator_of_mem hx]
      rfl
    · simp only [hout x hx, mul_zero, integral_zero]
      rw [mineralDensity, Set.indicator_of_notMem hx, mul_zero]
  obtain ⟨h1, h2⟩ := bayes_effectiveValue hjm hj0 hL hV measurable_mineralDensity
    measurable_mineralValue (.of_forall e1) (.of_forall e2)
  refine ⟨h1, h2, fun x hx hx2 v => ?_⟩
  rw [mineral_joint hx, mineralDensity, Set.indicator_of_mem hx]
  by_cases hv : v ∈ Set.Icc (orderStat 1 x / 2) 1
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, div_eq_mul_inv, inv_div]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_div]

/-! ### The example as a symmetric model -/

theorem mineral_ratio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * a / (2 + a) ≤ 2 * b / (2 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem mineral_ratio_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    2 * a / (2 + a) < 2 * b / (2 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem orderStat_one_cons_eq {n : ℕ} (t : ℝ) (y : Fin (n + 1) → ℝ) :
    orderStat 1 (Fin.cons t y : Fin (n + 2) → ℝ) = max t (orderStat 1 y) := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [orderStat_one_le_iff, max_le_iff, orderStat_one_le_iff, Fin.forall_fin_succ]
  simp

theorem mineralData : BoundedData 1 2 mineralDensity mineralValue where
  pos := two_pos
  f_meas := measurable_mineralDensity
  f_nonneg := mineralDensity_nonneg
  f_one := by
    have hP := isProbabilityMeasure_mineralLaw
    have h1 : IsProbabilityMeasure (mineralLaw.map fun p => p.2) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hP
    rw [example_6_1_density.1] at h1
    have h2 := h1.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall mineralDensity_nonneg)
      measurable_mineralDensity.aestronglyMeasurable, h2, ENNReal.toReal_one]
  f_symm σ x := by
    have h1 : orderStat 1 (fun i => x (σ i)) = orderStat 1 x := orderStat_comp_equiv σ 1 x
    have h2 : (fun i => x (σ i)) ∈ mineralBox ↔ x ∈ mineralBox :=
      ⟨fun h i _ => by simpa using h (σ.symm i) trivial, fun h i _ => h (σ i) trivial⟩
    unfold mineralDensity
    by_cases hx : x ∈ mineralBox
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h2.2 hx), h1]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (h2.not.2 hx)]
  f_aff := by
    have h := affiliated_mineralRights.indicator (isSublattice_pi_linearOrder _ _) fun x hx => by
      rw [← orderStat_one_eq_sup']
      obtain ⟨h1, h2⟩ := orderStat_mem_of_box hx
      exact div_nonneg (by nlinarith) (by positivity)
    simp only [← orderStat_one_eq_sup'] at h
    exact h
  f_zero x hx := by
    obtain ⟨i, hi⟩ := hx
    exact Set.indicator_of_notMem (fun h => hi (Set.Ioc_subset_Icc_self ((show x ∈ mineralBox from
        h) i trivial))) _
  u_meas := measurable_mineralValue
  u_symm σ x y := by
    simp only [mineralValue, orderStat_one_cons_eq]
    rw [show orderStat 1 (y ∘ σ) = orderStat 1 y from orderStat_comp_equiv σ 1 y]
  u_mono x y hx _ hxy := by
    have h1 : 0 ≤ orderStat 1 x := (hx 0).1.trans ((orderStat_one_le_iff _ _).1 le_rfl 0)
    exact mineral_ratio_mono h1 ((orderStat_one_le_iff _ _).2 fun i =>
      (hxy i).trans ((orderStat_one_le_iff _ _).1 le_rfl i))
  u_zero := by
    have : orderStat 1 (fun _ : Fin 3 => (0 : ℝ)) = 0 :=
      orderStat_one_eq_of_forall_le (i := 0) fun _ => le_rfl
    simp only [mineralValue, this]; simp

/-- **Example 6.1 as a symmetric model** with three bidders. -/
noncomputable def mineralModel : SymmetricModel 1 := boundedModel mineralData

theorem mineralModel_closed {x : ℝ} : x ∈ closedSupport mineralModel.ω ↔ 0 ≤ x ∧ x ≤ 2 := by
  change x ∈ closedSupport ((2 : ℝ) : EReal) ↔ _
  rw [closedSupport_coe]; rfl

/-- **`v(x, y) = 2 max (x, y) / (2 + max (x, y))`** (Krishna, p. 91). -/
theorem mineralModel_value :
    mineralModel.IsReducedValue fun x y => 2 * max x y / (2 + max x y) := by
  refine ⟨fun t s h => ?_, fun t ht t' _ s _ s' _ h1 h2 => ?_, by simp⟩
  · have h0 : 0 < mineralModel.pairMass t s := h
    have e : ∀ z ∈ Set.Iic (fun _ : Fin 1 => s),
        mineralModel.u (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) *
          mineralModel.f (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) =
        2 * max t s / (2 + max t s) *
          mineralModel.f (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) := fun z hz => by
      have : mineralModel.u (Fin.cons t (Fin.cons s z : Fin 2 → ℝ)) =
          2 * max t s / (2 + max t s) := by
        change mineralValue _ = _
        rw [mineralValue, orderStat_one_cons_eq, orderStat_one_cons hz]
      rw [this]
    rw [SymmetricModel.condVal, setIntegral_congr_fun measurableSet_Iic e, integral_const_mul]
    exact (mul_div_cancel_right₀ _ h0.ne').symm
  · exact mineral_ratio_mono ((mineralModel_closed.1 ht).1.trans (le_max_left _ _))
      (max_le_max h1 h2)

/-- Values rise when all signals rise together, although `V` does not depend on the own signal
unless it is the highest. -/
theorem mineralModel_strictTogether : mineralModel.StrictTogether ∧ ¬ mineralModel.StrictOwn := by
  constructor
  · intro w hw a ha b hb hab
    have h0 := (mineralModel_closed.1 ha).1
    have e : ∀ θ : ℝ, 0 ≤ θ → mineralModel.u (Fin.cons θ fun l => min (w l) θ) =
        2 * θ / (2 + θ) := fun θ _ => by
      change mineralValue _ = _
      rw [mineralValue, orderStat_one_cons_eq,
        max_eq_left ((orderStat_one_le_iff _ _).2 fun l => min_le_right _ _)]
    change mineralModel.u _ < mineralModel.u _
    rw [e a h0, e b (h0.trans hab.le)]
    exact mineral_ratio_strictMono h0 hab
  · intro h
    have hc : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → (Fin.cons t fun _ => 2 : Fin 3 → ℝ) ∈
        cube 3 mineralModel.ω := fun t h1 h2 => cons_mem_cube.2
      ⟨mineralModel_closed.2 ⟨h1, h2⟩, mem_cube.2 fun _ => mineralModel_closed.2 ⟨by norm_num,
        le_rfl⟩⟩
    have h1 := h 0 1 (fun _ => 2) one_pos (hc 0 le_rfl (by norm_num)) (hc 1 (by norm_num)
      (by norm_num))
    have e : ∀ t : ℝ, t ≤ 2 → mineralModel.u (Fin.cons t fun _ => 2) = 2 * 2 / (2 + 2) :=
      fun t ht => by
        change mineralValue _ = _
        rw [mineralValue, orderStat_one_cons_eq,
          orderStat_one_eq_of_forall_le (i := 0) fun _ => le_rfl, max_eq_right ht]
    rw [e 0 (by norm_num), e 1 (by norm_num)] at h1
    exact lt_irrefl _ h1

/-- The joint density of `(X₁, Y₁)` is positive on the diagonal, so that the comparison of revenues
applies to this example, in which the signals are dependent and there are more than two bidders. -/
theorem mineralModel_hasPosDiag : mineralModel.HasPosDiag := by
  intro y hy
  obtain ⟨h0, h2⟩ : 0 < y ∧ y < 2 := ⟨hy.1, by
    have := hy.2; change (y : EReal) < ((2 : ℝ) : EReal) at this; exact_mod_cast this⟩
  change 0 < mineralModel.pairMass y y
  have e1 : ∀ z ∈ Set.Iic (fun _ : Fin 1 => y),
      mineralModel.f (Fin.cons y (Fin.cons y z : Fin 2 → ℝ)) =
        (Set.Ioc 0 y).indicator (fun _ => (4 - y ^ 2) / (16 * y ^ 2)) (z 0) := fun z hz => by
    have hz0 : z 0 ≤ y := hz 0
    have ho : orderStat 1 (Fin.cons y (Fin.cons y z : Fin 2 → ℝ) : Fin 3 → ℝ) = y := by
      rw [orderStat_one_cons_eq, orderStat_one_cons hz, max_self]
    have hb : (Fin.cons y (Fin.cons y z : Fin 2 → ℝ) : Fin 3 → ℝ) ∈ mineralBox ↔
        z 0 ∈ Set.Ioc 0 y := by
      constructor
      · intro h
        exact ⟨(h 2 trivial).1, hz0⟩
      · intro h i _
        refine Fin.cases ⟨h0, h2.le⟩ (fun i => Fin.cases ⟨h0, h2.le⟩ (fun i => ?_) i) i
        rw [show i = 0 from Fin.ext (by omega)]
        exact ⟨h.1, hz0.trans h2.le⟩
    change mineralDensity _ = _
    by_cases h : z 0 ∈ Set.Ioc 0 y
    · rw [mineralDensity, Set.indicator_of_mem (hb.2 h), Set.indicator_of_mem h, ho]
    · rw [mineralDensity, Set.indicator_of_notMem (hb.not.2 h), Set.indicator_of_notMem h]
  have e2 : ∫ z in Set.Iic (fun _ : Fin 1 => y), (Set.Ioc 0 y).indicator
      (fun _ => (4 - y ^ 2) / (16 * y ^ 2)) (z 0) =
        ∫ s in Set.Iic y, (Set.Ioc 0 y).indicator (fun _ => (4 - y ^ 2) / (16 * y ^ 2)) s := by
    have := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      ((Set.Ioc 0 y).indicator (fun _ => (4 - y ^ 2) / (16 * y ^ 2))) (Set.Iic y)
    rw [← this]
    refine setIntegral_congr_set (Filter.EventuallyEq.of_eq ?_)
    ext z
    simp only [Set.mem_Iic, Set.mem_preimage]
    exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  rw [SymmetricModel.pairMass, setIntegral_congr_fun measurableSet_Iic e1, e2,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2
      (show Set.Ioc 0 y ⊆ Set.Iic y from fun s hs => hs.2), setIntegral_const]
  rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h0.le, smul_eq_mul]
  have : 0 < 4 - y ^ 2 := by nlinarith
  positivity

/-- **`v` need not be strictly increasing in `x`.** The book (p. 89) assumes that it is, but in
Example 6.1 `v(x, y)` does not depend on `x` for `x ≤ y`. -/
theorem example_6_1_v_not_strict : ∃ v, mineralModel.IsReducedValue v ∧ v (1 / 2) 1 = v 1 1 :=
  ⟨_, mineralModel_value, by norm_num⟩

/-- **Example 6.1** (Krishna, pp. 90-91): `v(x, y) = 2 max (x, y) / (2 + max (x, y))`, and
`β^II(x) = v(x, x) = 2 x / (2 + x)` is a symmetric equilibrium strategy in the second-price auction,
against all alternative bids. The English auction yields at least as much expected revenue. -/
theorem example_6_1 :
    mineralModel.IsReducedValue (fun x y => 2 * max x y / (2 + max x y)) ∧
      mineralModel.IsSymmetricEq (secondPrice _ 0) (fun x => 2 * x / (2 + x)) ∧
      mineralModel.expRevenue (secondPrice _ 0) (fun x => 2 * x / (2 + x)) ≤
        mineralModel.englishRevenue := by
  refine ⟨mineralModel_value, ?_, ?_⟩
  swap
  · have h := SymmetricModel.proposition_6_4 mineralModel_strictTogether.1 mineralModel_hasPosDiag
      mineralModel_value
    simpa only [SymmetricModel.secondPriceRevenue, max_self] using h
  have h := SymmetricModel.proposition_6_1 mineralModel_value fun a ha b _ hab => by
    simp only [max_self]
    exact mineral_ratio_strictMono (mineralModel_closed.1 ha).1 hab
  simpa only [max_self] using h

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples 6.2 and 6.3: signals with a common noise term

Krishna, *Auction Theory*, pp. 96-97 and 99-100. `S₁`, `S₂`, `T` are independent and uniform on
`[0, 1]`; the two bidders receive the signals `X₁ = S₁ + T` and `X₂ = S₂ + T`, and the object has
the common value `V = (X₁ + X₂) / 2`.

* `example_6_2_law`: the joint density of `(X₁, X₂)` is `sharedNoiseDensity`.
* `noiseModel`: the example as an instance of the symmetric model; the signals are not independent.
* `example_6_2`: `g(x | x) / G(x | x) = 2 / x`, `L(y | x) = y² / x²`, and `β^I(x) = 2 x / 3`.
* `example_6_3`: `β^II(x) = x`, and the expected revenues are `5/6` and `7/9`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw]⟩

/-- The law of `((S₁, S₂), T)`: three independent draws from the uniform distribution. -/
noncomputable def noiseLaw : Measure ((ℝ × ℝ) × ℝ) := (unitLaw.prod unitLaw).prod unitLaw

theorem isProbabilityMeasure_noiseLaw : IsProbabilityMeasure noiseLaw := by
  have := isProbabilityMeasure_unitLaw
  unfold noiseLaw; infer_instance

/-- The signals `(S₁ + T, S₂ + T)`. -/
def noisySignals (s : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (s.1.1 + s.2, s.1.2 + s.2)

theorem measurable_noisySignals : Measurable noisySignals := by unfold noisySignals; fun_prop

theorem measurable_sharedNoiseDensity : Measurable sharedNoiseDensity := by
  unfold sharedNoiseDensity; fun_prop

theorem sharedNoiseDensity_nonneg (p : ℝ × ℝ) : 0 ≤ sharedNoiseDensity p := le_max_right _ _

theorem ofReal_sharedNoiseDensity (p : ℝ × ℝ) : ENNReal.ofReal (sharedNoiseDensity p) =
    ∫⁻ t, (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t := by
  have h1 : (fun t => (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ
      Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t) =
      (Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2))).indicator 1 := by
    funext t
    have h2 : t ∈ Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2)) ↔
        t ∈ Set.Icc (0 : ℝ) 1 ∧ (p.1 - t, p.2 - t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc, Set.mem_prod, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨a, b, c⟩, d, e, f⟩
        exact ⟨⟨a, d⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, d⟩, ⟨e, b⟩, f, c⟩
        exact ⟨⟨a, by linarith, by linarith⟩, d, by linarith, by linarith⟩
    by_cases ha : t ∈ Set.Icc (0 : ℝ) 1
    · by_cases hb : (p.1 - t, p.2 - t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_mem (h2.2 ⟨ha, hb⟩)]
        rfl
      · rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hb,
          Set.indicator_of_notMem fun h => hb (h2.1 h).2]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem fun h => ha (h2.1 h).1]
  rw [h1, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sharedNoiseDensity]
  rcases le_total 0 (min 1 (min p.1 p.2) - max 0 (max (p.1 - 1) (p.2 - 1))) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

/-- **The joint density of the signals in Example 6.2** (Krishna, p. 96 and Figure 6.2, p. 97): if
`S₁`, `S₂`, `T` are independent and uniform on `[0, 1]`, then `(S₁ + T, S₂ + T)` has the density
`sharedNoiseDensity`. -/
theorem example_6_2_law : noiseLaw.map noisySignals =
    volume.withDensity fun p => ENNReal.ofReal (sharedNoiseDensity p) := by
  have hU : unitLaw.prod unitLaw =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict, Measure.volume_eq_prod]
  have hsq : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have := isProbabilityMeasure_unitLaw
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG measurable_noisySignals, noiseLaw,
    lintegral_prod_symm' (fun a => G (noisySignals a)) (hG.comp measurable_noisySignals),
    lintegral_withDensity_eq_lintegral_mul _ measurable_sharedNoiseDensity.ennreal_ofReal hG]
  have hK : Measurable fun q : (ℝ × ℝ) × ℝ => (Set.Icc (0 : ℝ) 1).indicator
      (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => (1 : ENNReal)) (q.1.1 - t, q.1.2 - t)) q.2 := by
    have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => (1 : ENNReal)) (q.1.1 - q.2, q.1.2 - q.2) :=
      (measurable_const.indicator hsq).comp
        (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact h1.indicator (measurable_snd measurableSet_Icc)
  have e1 : ∀ p : ℝ × ℝ, ((fun p => ENNReal.ofReal (sharedNoiseDensity p)) * G) p =
      ∫⁻ t, (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ
        Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t * G p := by
    intro p
    rw [Pi.mul_apply, ofReal_sharedNoiseDensity]
    exact (lintegral_mul_const _ (hK.comp (measurable_prodMk_left (x := p)))).symm
  simp only [e1]
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := (volume : Measure ℝ)) (f := fun p t => (Set.Icc (0 : ℝ) 1).indicator
      (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
        (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t * G p) (hK.mul (hG.comp
          measurable_fst)).aemeasurable).symm
  have hinv : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have e2 : ∀ t : ℝ, ∫⁻ p : ℝ × ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun t => (Set.Icc (0 : ℝ) 1 ×ˢ
      Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ENNReal)) (p.1 - t, p.2 - t)) t * G p =
      (Set.Icc (0 : ℝ) 1).indicator (fun t => ∫⁻ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        G (p.1 + t, p.2 + t)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
      rw [← lintegral_add_right_eq_self _ ((t, t) : ℝ × ℝ), ← lintegral_indicator hsq]
      refine lintegral_congr fun p => ?_
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
      by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show (p.1, p.2) ∈ _ from hp), one_mul]
        rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show (p.1, p.2) ∉ _ from hp),
          zero_mul]
    · simp only [Set.indicator_of_notMem ht, zero_mul, lintegral_zero]
  simp only [e2]
  rw [lintegral_indicator measurableSet_Icc, hU]
  rfl

theorem integral_sharedNoise (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    ∫ p, g p * sharedNoiseDensity p = ∫ s, g (noisySignals s) ∂noiseLaw := by
  rw [← integral_map measurable_noisySignals.aemeasurable hg.aestronglyMeasurable, example_6_2_law,
    integral_withDensity_ofReal_eq measurable_sharedNoiseDensity sharedNoiseDensity_nonneg]

theorem noiseData : PairData 2 sharedNoiseDensity fun p => (p.1 + p.2) / 2 where
  pos := two_pos
  meas := measurable_sharedNoiseDensity
  nonneg := sharedNoiseDensity_nonneg
  one := by
    have := isProbabilityMeasure_noiseLaw
    have h := integral_sharedNoise (fun _ => 1) measurable_const
    simpa using h
  symm a b := by simp only [sharedNoiseDensity, min_comm a b, max_comm (a - 1) (b - 1)]
  aff := affiliated_sharedNoise
  zero a b h := by
    refine max_eq_right (sub_nonpos.2 ?_)
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with (h | h) | (h | h)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h.le.trans (le_max_left _ _))
    · exact (min_le_left _ _).trans ((by linarith : (1 : ℝ) ≤ a - 1).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h.le.trans (le_max_left _ _))
    · exact (min_le_left _ _).trans ((by linarith : (1 : ℝ) ≤ b - 1).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  q_meas := by fun_prop
  q_mono a a' b b' _ h1 _ _ h2 _ := by simp only; linarith
  q_zero := by simp

/-- **Example 6.2 as a symmetric model.** -/
noncomputable def noiseModel : SymmetricModel 0 := pairModel noiseData

/-- The density on the part of the square below the diagonal. -/
theorem sharedNoiseDensity_of_le {t s : ℝ} (h : s ≤ t) :
    sharedNoiseDensity (t, s) = max (min 1 s - max 0 (t - 1)) 0 := by
  simp only [sharedNoiseDensity]
  rw [min_eq_right h, max_eq_left (by linarith : s - 1 ≤ t - 1)]

/-- The mass below the diagonal: `∫₀ᵗ f(t, s) ds = t f(t, t) / 2`. -/
theorem sharedNoise_mass {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    0 < sharedNoiseDensity (t, t) ∧
      ∫ s in Set.Iic t, sharedNoiseDensity (t, s) = t / 2 * sharedNoiseDensity (t, t) := by
  have e0 : ∫ s in Set.Iic t, sharedNoiseDensity (t, s) =
      ∫ s in (0 : ℝ)..t, max (min 1 s - max 0 (t - 1)) 0 := by
    rw [intervalIntegral.integral_of_le h0.le, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Iic (Set.Ioc_subset_Iic_self : Set.Ioc 0 t ⊆ Set.Iic t) fun s hs => ?_]
    · exact setIntegral_congr_fun measurableSet_Ioc fun s hs => sharedNoiseDensity_of_le hs.2
    · have h3 : s ≤ 0 := not_lt.1 fun h => hs.2 ⟨h, hs.1⟩
      rw [sharedNoiseDensity_of_le hs.1]
      exact max_eq_right (sub_nonpos.2 ((min_le_right _ _).trans (h3.trans (le_max_left _ _))))
  have hc : ∀ a b, IntervalIntegrable (fun s => max (min 1 s - max 0 (t - 1)) 0) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e0, sharedNoiseDensity_of_le le_rfl]
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_right h1, max_eq_left (by linarith : t - 1 ≤ 0), sub_zero, max_eq_left h0.le]
    refine ⟨h0, ?_⟩
    have : ∫ s in (0 : ℝ)..t, max (min 1 s - 0) 0 = ∫ s in (0 : ℝ)..t, s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h0.le] at hs
      simp only [sub_zero]
      rw [min_eq_right (hs.2.trans h1), max_eq_left hs.1]
    rw [this, integral_id]; ring
  · have hm : max 0 (t - 1) = t - 1 := max_eq_right (by linarith)
    rw [min_eq_left h1, hm, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - (t - 1))]
    rw [hm] at hc
    refine ⟨by linarith, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (t - 1)) (hc (t - 1) t),
      ← intervalIntegral.integral_add_adjacent_intervals (hc (t - 1) 1) (hc 1 t)]
    have a1 : ∫ s in (0 : ℝ)..(t - 1), max (min 1 s - (t - 1)) 0 = ∫ s in (0 : ℝ)..(t - 1), 0 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact max_eq_right (sub_nonpos.2 ((min_le_right _ _).trans hs.2))
    have a2 : ∫ s in (t - 1)..1, max (min 1 s - (t - 1)) 0 = ∫ s in (t - 1)..1, (s - (t - 1)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [min_eq_right hs.2, max_eq_left (by linarith [hs.1])]
    have a3 : ∫ s in (1 : ℝ)..t, max (min 1 s - (t - 1)) 0 = ∫ s in (1 : ℝ)..t, (1 - (t - 1)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h1] at hs
      rw [min_eq_left hs.1, max_eq_left (by linarith)]
    rw [a1, a2, a3, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring

theorem sharedNoiseDensity_le_one (p : ℝ × ℝ) : sharedNoiseDensity p ≤ 1 :=
  max_le (by linarith [min_le_left (1 : ℝ) (min p.1 p.2),
    le_max_left (0 : ℝ) (max (p.1 - 1) (p.2 - 1))]) zero_le_one

/-- **`g(x | x) / G(x | x) = 2 / x`** in Example 6.2 (Krishna, p. 96), and the regularity conditions
of Proposition 6.3 hold. -/
theorem noiseModel_regular : noiseModel.FirstPriceRegular ∧
    ∀ t, 0 < t → t < 2 → t ∈ noiseModel.types ∧ noiseModel.hazard t = 2 / t := by
  refine pairModel_regular noiseData (noiseData.integrable_slice sharedNoiseDensity_le_one)
    (fun t h0 h2 => ?_) (fun t h0 h2 => ?_) fun a b ha hab _ _ => ?_
  · obtain ⟨h3, h4⟩ := sharedNoise_mass h0 h2
    rw [h4]; positivity
  · rw [(sharedNoise_mass h0 h2).2]
    field_simp
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun s hs => ?_)
    rw [Set.uIcc_of_le hab] at hs
    exact (ha.trans_le hs.1).ne'

theorem noiseModel_strictOwn : noiseModel.StrictOwn := fun t t' w h _ _ => by
  change (t + w 0) / 2 < (t' + w 0) / 2
  linarith

theorem noiseModel_mem_bidDomain {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : x ∈ noiseModel.bidDomain := by
  refine ⟨(pairModel_closed noiseData).2 ⟨h0, h2⟩, fun hx => ?_⟩
  have h1 : IntervalIntegrable (fun t : ℝ => 2 / t) volume (x / 2) x := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun s hs => ?_)
    rw [Set.uIcc_of_le (half_le_self h0)] at hs
    exact ((half_pos hx).trans_le hs.1).ne'
  refine h1.congr_ae ?_
  rw [Set.uIoc_of_le (half_le_self h0), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (noiseModel_regular.2 t ((half_pos hx).trans ht.1) (ht.2.trans_le h2)).2.symm

/-- **Example 6.2** (Krishna, pp. 96-97): with `X₁ = S₁ + T`, `X₂ = S₂ + T` and `V = (X₁ + X₂) / 2`,
`g(x | x) / G(x | x) = 2 / x` for `0 < x < 2`, `L(y | x) = y² / x²` for `0 < y ≤ x ≤ 2`, and the
equilibrium strategy in the first-price auction is `β^I(x) = 2 x / 3` for `0 ≤ x ≤ 2`. -/
theorem example_6_2 :
    (∀ x, 0 < x → x < 2 →
      noiseModel.highestDensity x x / noiseModel.highestCdf x x = 2 / x) ∧
    (∀ x y, 0 < y → y ≤ x → x ≤ 2 → noiseModel.lossCdf y x = y ^ 2 / x ^ 2) ∧
    (∀ x, 0 ≤ x → x ≤ 2 →
      noiseModel.firstPriceBid (fun x y => (x + y) / 2) x = 2 / 3 * x) ∧
    noiseModel.IsReducedValue (fun x y => (x + y) / 2) ∧
    noiseModel.IsSymmetricEq (firstPrice _ 0) fun x => 2 / 3 * x := by
  have hv : noiseModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value noiseData
  obtain ⟨hR, hz⟩ := noiseModel_regular
  have hb : ∀ x, 0 ≤ x → x ≤ 2 →
      noiseModel.firstPriceBid (fun x y => (x + y) / 2) x = 2 / 3 * x := by
    intro x h0 h2
    rcases h0.eq_or_lt with rfl | h0
    · rw [(SymmetricModel.firstPriceBid_properties hv hR).1, mul_zero]
    refine (SymmetricModel.firstPriceBid_eq_of_hasDerivAt (β := fun x => 2 / 3 * x)
      (β' := fun _ => 2 / 3) hv hR (noiseModel_mem_bidDomain h0.le h2) h0
      (by fun_prop) (fun t ht => ⟨?_, ?_⟩) (fun a _ => by simp) one_pos (C := 1)
      fun y h3 h4 => ?_).symm
    · simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
    · rw [(hz t ht.1 (ht.2.trans_le h2)).2]
      have := ht.1.ne'
      field_simp
      ring
    · rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨fun x h0 h2 => (hz x h0 h2).2, fun x y hy hyx h2 => ?_, hb, hv, ?_⟩
  · rw [SymmetricModel.equation_6_7 hy hyx]
    have h1 : ∫ t in y..x, noiseModel.highestDensity t t / noiseModel.highestCdf t t =
        2 * Real.log x - 2 * Real.log y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
        (f := fun t => 2 * Real.log t)
        (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (hy.trans_le ht.1).ne'))
        (fun t ht => ?_) (hR.isRate.int y x hy hyx
          (noiseModel_mem_bidDomain (hy.le.trans hyx) h2))
      rw [show noiseModel.highestDensity t t / noiseModel.highestCdf t t = 2 / t from
        (hz t (hy.trans ht.1) (ht.2.trans_le h2)).2, div_eq_mul_inv]
      exact (Real.hasDerivAt_log (hy.trans ht.1).ne').const_mul 2
    rw [h1, neg_sub, Real.exp_sub]
    have e : ∀ z : ℝ, 0 < z → Real.exp (2 * Real.log z) = z ^ 2 := fun z hz => by
      rw [show (2 : ℝ) * Real.log z = ((2 : ℕ) : ℝ) * Real.log z by norm_num, Real.exp_nat_mul,
        Real.exp_log hz]
    rw [e y hy, e x (hy.trans_le hyx)]
  · have hs := hv.strictMonoOn_diag noiseModel_strictOwn.strictTogether hR.hasPosDiag
    refine (SymmetricModel.proposition_6_3 hv hR hs).congr fun x hx => ?_
    have h3 := (pairModel_closed noiseData).1 hx
    exact hb x h3.1 h3.2

/-! ### Example 6.3 -/

theorem unitLaw_integral (g : ℝ → ℝ) : ∫ s, g s ∂unitLaw = ∫ s in (0 : ℝ)..1, g s := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]; rfl

/-- `E[min (S₁, S₂)] = 1/3` and `E[max (S₁, S₂)] = 2/3` for independent uniform variables. -/
theorem unitLaw_min_max : ∫ p, min p.1 p.2 ∂(unitLaw.prod unitLaw) = 1 / 3 ∧
    ∫ p, max p.1 p.2 ∂(unitLaw.prod unitLaw) = 2 / 3 := by
  have := isProbabilityMeasure_unitLaw
  have hU : unitLaw.prod unitLaw =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict, Measure.volume_eq_prod]
  have hi : ∀ g : ℝ × ℝ → ℝ, Continuous g → Integrable g (unitLaw.prod unitLaw) := fun g hg => by
    rw [hU]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmin : ∫ p, min p.1 p.2 ∂(unitLaw.prod unitLaw) = 1 / 3 := by
    rw [integral_prod _ (hi _ (by fun_prop)), unitLaw_integral]
    have e : ∀ x ∈ Set.uIcc (0 : ℝ) 1, ∫ y, min x y ∂unitLaw = x - x ^ 2 / 2 := fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hc : ∀ a b, IntervalIntegrable (fun y => min x y) volume a b :=
        fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
      rw [unitLaw_integral, ← intervalIntegral.integral_add_adjacent_intervals (hc 0 x) (hc x 1)]
      have a1 : ∫ y in (0 : ℝ)..x, min x y = ∫ y in (0 : ℝ)..x, y := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hx.1] at hs
        exact min_eq_right hs.2
      have a2 : ∫ y in x..1, min x y = ∫ y in x..1, x := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hx.2] at hs
        exact min_eq_left hs.1
      rw [a1, a2, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [intervalIntegral.integral_congr e]
    rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_div,
      integral_id, integral_pow]
    norm_num
  refine ⟨hmin, ?_⟩
  have h1 : ∫ p, (p.1 + p.2) ∂(unitLaw.prod unitLaw) = 1 := by
    rw [integral_add (hi _ continuous_fst) (hi _ continuous_snd), integral_fun_fst (fun x => x),
      integral_fun_snd (fun x => x), unitLaw_integral, integral_id]
    simp
    norm_num
  have h2 : ∫ p, max p.1 p.2 ∂(unitLaw.prod unitLaw) =
      ∫ p, ((p.1 + p.2) - min p.1 p.2) ∂(unitLaw.prod unitLaw) :=
    integral_congr_ae (.of_forall fun p => by simp only; linarith [min_add_max p.1 p.2])
  rw [h2, integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)), h1, hmin]
  norm_num

/-- `E[min (X₁, X₂)] = E[min (S₁, S₂)] + E[T] = 5/6` and
`E[max (X₁, X₂)] = E[max (S₁, S₂)] + E[T] = 7/6` (Krishna, p. 100). -/
theorem noisySignals_min_max : ∫ p, min p.1 p.2 * sharedNoiseDensity p = 5 / 6 ∧
    ∫ p, max p.1 p.2 * sharedNoiseDensity p = 7 / 6 := by
  have := isProbabilityMeasure_unitLaw
  have hU : unitLaw.prod unitLaw =
      (volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict, Measure.volume_eq_prod]
  have hi : ∀ g : ℝ × ℝ → ℝ, Continuous g → Integrable (fun s => g s.1) noiseLaw := fun g hg => by
    have : Integrable g (unitLaw.prod unitLaw) := by
      rw [hU]
      exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact this.comp_fst _
  have ht : Integrable (fun s : (ℝ × ℝ) × ℝ => s.2) noiseLaw := by
    have : Integrable (fun t : ℝ => t) unitLaw :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    exact this.comp_snd _
  have eT : ∫ s, s.2 ∂noiseLaw = 1 / 2 := by
    rw [noiseLaw, integral_fun_snd (fun x : ℝ => x), unitLaw_integral, integral_id]
    simp
  have key : ∀ g : ℝ × ℝ → ℝ, Continuous g → (∀ a b t, g (a + t, b + t) = g (a, b) + t) →
      ∫ p, g p * sharedNoiseDensity p = ∫ p, g p ∂(unitLaw.prod unitLaw) + 1 / 2 := by
    intro g hg h
    rw [integral_sharedNoise g hg.measurable, ← eT]
    have e1 : ∀ s, g (noisySignals s) = g s.1 + s.2 := fun s => h _ _ _
    simp only [e1]
    rw [integral_add (hi g hg) ht]
    congr 1
    rw [noiseLaw, integral_fun_fst g]
    simp
  constructor
  · rw [key (fun p => min p.1 p.2) (by fun_prop) fun a b t => (min_add_add_right a b t),
      unitLaw_min_max.1]
    norm_num
  · rw [key (fun p => max p.1 p.2) (by fun_prop) fun a b t => (max_add_add_right a b t),
      unitLaw_min_max.2]
    norm_num

/-- **Example 6.3** (Krishna, pp. 99-100): in the setting of Example 6.2 the second-price auction
has the symmetric equilibrium `β^II(x) = x`. Its expected revenue is `5/6`, as is that of the
English auction; the expected revenue of the first-price auction is `7/9`. So the inequality in
Proposition 6.5 can be strict. -/
theorem example_6_3 :
    noiseModel.IsSymmetricEq (secondPrice _ 0) (fun x => x) ∧
      noiseModel.secondPriceRevenue (fun x y => (x + y) / 2) = 5 / 6 ∧
      noiseModel.englishRevenue = 5 / 6 ∧
      noiseModel.firstPriceRevenue (fun x y => (x + y) / 2) = 7 / 9 ∧
      noiseModel.firstPriceRevenue (fun x y => (x + y) / 2) <
        noiseModel.secondPriceRevenue fun x y => (x + y) / 2 := by
  have hv : noiseModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value noiseData
  obtain ⟨hR, -⟩ := noiseModel_regular
  have hu := noiseModel_strictOwn.strictTogether
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  have hd : (fun x : ℝ => (x + x) / 2) = fun x => x := by funext x; ring
  have h2 : noiseModel.secondPriceRevenue (fun x y => (x + y) / 2) = 5 / 6 := by
    rw [← noisySignals_min_max.1, SymmetricModel.secondPriceRevenue, hd]
    exact (pairModel_revenue noiseData (β := fun x => x) fun x h _ => h).2
  have h1 : noiseModel.firstPriceRevenue (fun x y => (x + y) / 2) = 7 / 9 := by
    have hb := example_6_2.2.2.1
    refine ((pairModel_revenue noiseData (β := noiseModel.firstPriceBid fun x y => (x + y) / 2)
      fun x h h' => by rw [hb x h h']; positivity).1).trans ?_
    have e : ∀ p : ℝ × ℝ, max (noiseModel.firstPriceBid (fun x y => (x + y) / 2) p.1)
        (noiseModel.firstPriceBid (fun x y => (x + y) / 2) p.2) * sharedNoiseDensity p =
          2 / 3 * (max p.1 p.2 * sharedNoiseDensity p) := fun p => by
      by_cases h : p.1 ∉ Set.Icc (0 : ℝ) 2 ∨ p.2 ∉ Set.Icc (0 : ℝ) 2
      · rw [show sharedNoiseDensity p = 0 from noiseData.zero p.1 p.2 h]; ring
      · push Not at h
        rw [hb _ h.1.1 h.1.2, hb _ h.2.1 h.2.2, ← mul_max_of_nonneg _ _ (by norm_num), mul_assoc]
    simp only [e]
    rw [integral_const_mul, noisySignals_min_max.2]
    norm_num
  refine ⟨?_, h2, ?_, h1, ?_⟩
  · have := SymmetricModel.proposition_6_1 hv hs
    rwa [hd] at this
  · rw [SymmetricModel.claim_6_equality_two hu hR.hasPosDiag hv, h2]
  · rw [h1, h2]; norm_num

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficiency

Krishna, *Auction Theory*, §6.6 (pp. 101-102).

* `IsEfficientAt`: the object goes to a bidder with the highest value.
* `SingleCrossing`: condition (6.10), `∂v_i/∂x_i (x) ≥ ∂v_j/∂x_i (x)`.
* `OwnEffect`: the condition `u₁ ≥ u_j` at every profile, to which (6.10) is said to reduce in the
  symmetric case. `equation_6_10_reduction_false`: neither condition implies the other, because the
  two derivatives in (6.10) belong to `u` at two different profiles.
* `SingleCrossing.valuesOrdered`, `OwnEffect.valuesOrdered`: each of the two conditions implies that
  the values are ordered like the signals; the second by the line integral argument of p. 102.
* `proposition_6_7`: the equilibria of the three auctions are efficient under either condition.
* `example_6_4`: `v₁ = x₁/3 + 2 x₂/3`, `v₂ = 2 x₁/3 + x₂/3`: the equilibria are inefficient.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **An efficient allocation** (Krishna, p. 101) for the values `V`: the object is sold, and only
bidders with the highest value have a positive chance to get it. -/
def IsEfficientAt {ι : Type*} [Fintype ι] (V : ι → ℝ) (q : ι → ℝ) : Prop :=
  ∑ i, q i = 1 ∧ ∀ i, 0 < q i → ∀ j, V j ≤ V i

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- **The single crossing condition (6.10)** (Krishna, p. 101): for all `i ≠ j` and all profiles
`x`, the signal `x_i` has at least as large an effect on `v_i` as on `v_j`. The derivatives are
taken within `[0, ω]`. -/
def SingleCrossing : Prop :=
  ∀ x ∈ cube (k + 2) M.ω, ∀ i j, j ≠ i → ∃ a b,
    HasDerivWithinAt (fun t => M.val i (Function.update x i t)) a (closedSupport M.ω) (x i) ∧
      HasDerivWithinAt (fun t => M.val j (Function.update x i t)) b (closedSupport M.ω) (x i) ∧
      b ≤ a

/-- **The condition `u₁ ≥ u_j`** (Krishna, p. 102): at every profile the derivative of `u` with
respect to its first argument is at least the derivative with respect to any other argument. -/
def OwnEffect : Prop :=
  ∀ y ∈ cube (k + 2) M.ω, ∃ u' : (Fin (k + 2) → ℝ) →L[ℝ] ℝ,
    HasFDerivWithinAt M.u u' (cube (k + 2) M.ω) y ∧
      ∀ l : Fin (k + 1), u' (Pi.single l.succ 1) ≤ u' (Pi.single 0 1)

/-- **The values are ordered like the signals** (Krishna, p. 102): `x_i ≥ x_j` implies
`v_i(x) ≥ v_j(x)`. -/
def ValuesOrdered : Prop :=
  ∀ x ∈ cube (k + 2) M.ω, ∀ i j, x j ≤ x i → M.val j x ≤ M.val i x

variable {M}

/-- `v_i(x)` is `u` at any arrangement of the signals with `x_i` in the first place. -/
theorem u_arrange (τ : Equiv.Perm (Fin (k + 2))) (x : Fin (k + 2) → ℝ) :
    M.u (x ∘ τ) = M.val (τ 0) x := by
  have h0 : ownFirstPerm (τ 0) 0 = τ 0 := by simp [ownFirstPerm]
  have h1 : x ∘ τ = (x ∘ ownFirstPerm (τ 0)) ∘ ((ownFirstPerm (τ 0))⁻¹ * τ : Equiv.Perm _) := by
    funext m; simp
  rw [h1, M.u_comp_perm _ (by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h0]), SymmetricModel.val, ownFirst_eq_comp]
  rfl

/-- **The single crossing condition (6.10) orders the values** (Krishna, p. 102). Raise `x_i` from
`x_j` to its actual level: at the start the two values agree, and `v_i` rises at least as fast as
`v_j`. -/
theorem SingleCrossing.valuesOrdered (h : M.SingleCrossing) : M.ValuesOrdered := by
  intro x hx i j hij
  by_cases hji : j = i
  · rw [hji]
  have hci := mem_cube.1 hx i
  have hcj := mem_cube.1 hx j
  have hsub : Set.Icc (x j) (x i) ⊆ closedSupport M.ω := (ordConnected_closedSupport _).out hcj hci
  have hd : ∀ t ∈ Set.Icc (x j) (x i), ∃ a b,
      HasDerivWithinAt (fun t => M.val i (Function.update x i t)) a (closedSupport M.ω) t ∧
      HasDerivWithinAt (fun t => M.val j (Function.update x i t)) b (closedSupport M.ω) t ∧
      b ≤ a := fun t ht => by
    have hx' : Function.update x i t ∈ cube (k + 2) M.ω := mem_cube.2 fun m => by
      by_cases hm : m = i
      · subst hm; rw [Function.update_self]; exact hsub ht
      · rw [Function.update_of_ne hm]; exact mem_cube.1 hx m
    have := h _ hx' i j hji
    simpa only [Function.update_idem, Function.update_self] using this
  choose! a b ha hb hab using hd
  have hmono : MonotoneOn (fun t => M.val i (Function.update x i t) -
      M.val j (Function.update x i t)) (Set.Icc (x j) (x i)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun t => a t - b t)
      (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · exact (((ha t ht).sub (hb t ht)).mono hsub).continuousWithinAt
    · have ht' := interior_subset ht
      exact ((ha t ht').sub (hb t ht')).mono (interior_subset.trans hsub)
    · exact sub_nonneg.2 (hab t (interior_subset ht))
  have h1 := hmono (Set.left_mem_Icc.2 hij) (Set.right_mem_Icc.2 hij) hij
  simp only [Function.update_eq_self] at h1
  have h2 : M.val i (Function.update x i (x j)) = M.val j (Function.update x i (x j)) :=
    M.val_eq_of_eq (by rw [Function.update_self, Function.update_of_ne hji])
  rw [h2, sub_self] at h1
  linarith

/-- **The line integral argument** (Krishna, p. 102): if `u₁ ≥ u_j` at all profiles, then the values
are ordered like the signals. The derivative of `u` along the line from `(x_j, x_i, x_{-ij})` to
`(x_i, x_j, x_{-ij})` is `(u₁ - u_j) (x_i - x_j) ≥ 0`. -/
theorem OwnEffect.valuesOrdered (h : M.OwnEffect) : M.ValuesOrdered := by
  intro x hx i j hij
  by_cases hji : j = i
  · rw [hji]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
  set y := ownFirst i x with hy
  set y' : Fin (k + 2) → ℝ := y ∘ Equiv.swap 0 l.succ with hy'
  have hyc : y ∈ cube (k + 2) M.ω := (ownFirst_mem_cube i).2 hx
  have hyc' : y' ∈ cube (k + 2) M.ω := mem_cube.2 fun m => mem_cube.1 hyc _
  have e1 : M.val i x = M.u y := rfl
  have e2 : M.val (i.succAbove l) x = M.u y' := by
    have h1 : y' = x ∘ (ownFirstPerm i * Equiv.swap 0 l.succ : Equiv.Perm _) := by
      rw [hy', hy, ownFirst_eq_comp]; rfl
    rw [h1, u_arrange]
    simp [ownFirstPerm]
  have hy0 : y 0 = x i := rfl
  have hyl : y l.succ = x (i.succAbove l) := rfl
  set d := x i - x (i.succAbove l)
  have hd : 0 ≤ d := sub_nonneg.2 hij
  have hdiff : y - y' = d • (Pi.single 0 1 - Pi.single l.succ 1 : Fin (k + 2) → ℝ) := by
    funext m
    simp only [hy', Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : m = 0
    · subst h0
      rw [Equiv.swap_apply_left, hy0, hyl, Pi.single_eq_same,
        Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm]
      ring
    by_cases h1 : m = l.succ
    · subst h1
      rw [Equiv.swap_apply_right, hy0, hyl, Pi.single_eq_same, Pi.single_eq_of_ne h0]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
      ring
  set α : ℝ → Fin (k + 2) → ℝ := fun t => y' + t • (y - y')
  have hα : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ cube (k + 2) M.ω := fun t ht => mem_cube.2 fun m => by
    have hc := (ordConnected_closedSupport M.ω).convex (mem_cube.1 hyc' m) (mem_cube.1 hyc m)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
    have : α t m = (1 - t) • y' m + t • y m := by
      simp only [α, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]; exact hc
  have hαd : ∀ t, HasDerivWithinAt α (y - y') (Set.Icc 0 1) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (y - y')).const_add y'
    exact (this.congr_deriv (one_smul _ _)).hasDerivWithinAt
  choose! u' hu' hle using h
  have hcomp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => M.u (α t))
      (u' (α t) (y - y')) (Set.Icc 0 1) t := fun t ht =>
    (hu' _ (hα t ht)).comp_hasDerivWithinAt t (hαd t) hα
  have hmono : MonotoneOn (fun t => M.u (α t)) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => u' (α t) (y - y')) (fun t ht => (hcomp t ht).continuousWithinAt)
      (fun t ht => (hcomp t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    rw [hdiff, map_smul, map_sub, smul_eq_mul]
    exact mul_nonneg hd (sub_nonneg.2 (hle _ (hα t (interior_subset ht)) l))
  have h1 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h3 : α 0 = y' := by simp [α]
  have h4 : α 1 = y := by simp [α]
  simp only [h3, h4] at h1
  rw [e1, e2]
  exact h1

/-! ### Efficient equilibria -/

/-- A sealed-bid auction without a reserve price gives the object to a bidder with the highest
signal, if all bidders follow the same increasing strategy. -/
theorem sealedBid_efficient (h : M.ValuesOrdered) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport M.ω)) (h0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) :
    ∀ x ∈ cube (k + 2) M.ω, IsEfficientAt (fun i => M.val i x) (winProb 0 fun j => β (x j)) := by
  intro x hx
  refine ⟨sum_winProb ⟨0, h0 _ (mem_cube.1 hx 0)⟩, fun i hi j => ?_⟩
  have h1 := (mem_winners.1 (winProb_pos_iff.1 hi)).2 j
  exact h x hx i j ((hβ.le_iff_le (mem_cube.1 hx j) (mem_cube.1 hx i)).1 h1)

/-- The object is always sold in the English auction. -/
theorem englishRun_sum {ι : Type*} [Fintype ι] (σ : ι → EnglishStrategy ι) (n : ℕ)
    (s : ClockState ι) (h0 : (active s).Nonempty) (hn : (active s).card ≤ n) :
    ∑ i, (englishRun σ n s).1 i = 1 := by
  have hsum : ∀ (T : Finset ι) (g : ι → ℝ) (c : ℝ), (∀ i ∈ T, g i = c) →
      (∀ i, i ∉ T → g i = 0) → ∑ i, g i = T.card * c := fun T g c h1 h2 => by
    rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi => h2 i hi,
      Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  induction n generalizing s with
  | zero => exact absurd (Finset.card_pos.2 h0) (by omega)
  | succ n ih =>
    rcases Nat.lt_or_ge 1 (active s).card with h | h
    · by_cases hall : ∀ i ∈ active s, planned σ s i = lowestExit σ s (active s)
      · obtain ⟨h1, h2, -⟩ := englishRun_of_all_leave n h hall
        rw [hsum _ _ _ h1 h2, mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.2 h0).ne')]
      · rw [englishRun_of_some_stay n h hall]
        have hlt := card_active_exitAt_lt (σ := σ) (Finset.Subset.refl (active s)) h0
        refine ih _ ?_ (by omega)
        push Not at hall
        obtain ⟨i, hi, hne⟩ := hall
        exact ⟨i, mem_active_exitAt.2 ⟨hi, fun h' => hne h'.2⟩⟩
    · obtain ⟨h1, h2, -⟩ := englishRun_of_card_le_one σ n h
      have hc : (active s).card = 1 := le_antisymm h (Finset.card_pos.2 h0)
      rw [hsum _ _ _ h1 h2, hc]; simp

/-- The English auction gives the object to a bidder with the highest signal. -/
theorem english_efficient (h : M.ValuesOrdered) (hu : M.StrictTogether) :
    ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (englishOutcome (M.englishProfile x)).1 := by
  intro x hx
  refine ⟨englishRun_sum _ _ _ ?_ ?_, fun i hi j => ?_⟩
  · exact ⟨0, by rw [active_englishStart]; exact Finset.mem_univ _⟩
  · rw [active_englishStart, Finset.card_univ]
  · refine h x hx i j ?_
    by_contra hc
    have h1 : j ≠ i := fun h' => hc (by rw [h'])
    have h2 := (englishOutcome_englishBid hu hx i).2.1 ((not_le.1 hc).trans_le
      (le_highestRival x h1))
    exact hi.ne' h2

/-- **Proposition 6.7** (Krishna, p. 102): with symmetric interdependent values and affiliated
signals, suppose the single crossing condition holds, either in the form (6.10), or in the form
`u₁ ≥ u_j`. Then the second-price, English and first-price auctions have symmetric equilibria
that are efficient: at all signals the object goes to a bidder with the highest value. The
equilibria are those of Propositions 6.1, 6.2 and 6.3. -/
theorem proposition_6_7 (hu : M.StrictTogether) (hR : M.FirstPriceRegular) {v : ℝ → ℝ → ℝ}
    (hv : M.IsReducedValue v) (hsc : M.SingleCrossing ∨ M.OwnEffect) :
    (M.IsSymmetricEq (secondPrice _ 0) (fun x => v x x) ∧ ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (winProb 0 fun j => v (x j) (x j))) ∧
    (M.englishModel.IsBNEOn (fun _ => M.types) M.englishBid ∧ ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (englishOutcome (M.englishProfile x)).1) ∧
    (M.IsSymmetricEq (firstPrice _ 0) (M.firstPriceBid v) ∧ ∀ x ∈ cube (k + 2) M.ω,
      IsEfficientAt (fun i => M.val i x) (winProb 0 fun j => M.firstPriceBid v (x j))) := by
  have ho : M.ValuesOrdered := hsc.elim SingleCrossing.valuesOrdered OwnEffect.valuesOrdered
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  obtain ⟨-, p1, -, p2⟩ := firstPriceBid_properties hv hR
  have h1 := proposition_6_1 hv hs
  have h2 := sealedBid_efficient ho hs hv.diag_nonneg
  have h3 := proposition_6_3 hv hR hs
  have h4 := sealedBid_efficient ho (p2 hs).1 fun s h => (p1 s h).1
  exact ⟨⟨h1, h2⟩, ⟨proposition_6_2_model hu, english_efficient ho hu⟩, h3, h4⟩

end SymmetricModel

/-! ### The two forms of the condition -/

/-- The same joint density of the signals with other values. -/
theorem PairData.withValue {w : ℝ} {φ q q' : ℝ × ℝ → ℝ} (h : PairData w φ q) (hm : Measurable q')
    (hq : ∀ a a' b b', 0 ≤ a → a ≤ a' → a' ≤ w → 0 ≤ b → b ≤ b' → b' ≤ w → q' (a, b) ≤ q' (a', b'))
    (h0 : q' (0, 0) = 0) : PairData w φ q' :=
  { h with q_meas := hm, q_mono := hq, q_zero := h0 }

theorem fin_two_pair : ∀ i j : Fin 2, j ≠ i → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide

/-- With two bidders (6.10) says that `u₁(a, b) ≥ u₂(b, a)`, and the other condition that
`u₁(a, b) ≥ u₂(a, b)`, if `u` has the partial derivatives `u₁` and `u₂`. -/
theorem pairModel_crossing {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hq : ∀ a b, HasFDerivAt q
      (u₁ a b • ContinuousLinearMap.fst ℝ ℝ ℝ + u₂ a b • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b)) :
    ((pairModel h).SingleCrossing ↔
      ∀ a b, a ∈ Set.Icc 0 w → b ∈ Set.Icc 0 w → u₂ b a ≤ u₁ a b) ∧
    ((pairModel h).OwnEffect ↔
      ∀ a b, a ∈ Set.Icc 0 w → b ∈ Set.Icc 0 w → u₂ a b ≤ u₁ a b) := by
  have hclosed : closedSupport (pairModel h).ω = Set.Icc 0 w := by
    ext x; exact pairModel_closed h
  have hud : ∀ x ∈ Set.Icc 0 w, UniqueDiffWithinAt ℝ (Set.Icc 0 w) x := uniqueDiffOn_Icc h.pos
  have d1 : ∀ a b, HasDerivAt (fun t => q (t, b)) (u₁ a b) a := fun a b => by
    exact ((hq a b).comp_hasDerivAt a ((hasDerivAt_id a).prodMk
      (hasDerivAt_const a b))).congr_deriv (by simp)
  have d2 : ∀ a b, HasDerivAt (fun t => q (a, t)) (u₂ a b) b := fun a b => by
    exact ((hq a b).comp_hasDerivAt b ((hasDerivAt_const b a).prodMk
      (hasDerivAt_id b))).congr_deriv (by simp)
  have hmem : ∀ x, x ∈ cube 2 (pairModel h).ω ↔ x 0 ∈ Set.Icc 0 w ∧ x 1 ∈ Set.Icc 0 w := fun x => by
    rw [mem_cube, Fin.forall_fin_two, hclosed]
  constructor
  · constructor
    · intro hs a b ha hb
      obtain ⟨c, d, hc, hd, hdc⟩ := hs ![a, b] ((hmem _).2 ⟨ha, hb⟩) 0 1 (by decide)
      rw [hclosed] at hc hd
      have e1 : (fun t => (pairModel h).val 0 (Function.update ![a, b] 0 t)) = fun t => q (t, b)
          := by
        funext t; rw [(pairModel_val h _).1]; simp
      have e2 : (fun t => (pairModel h).val 1 (Function.update ![a, b] 0 t)) = fun t => q (b, t)
          := by
        funext t; rw [(pairModel_val h _).2]; simp
      rw [e1] at hc
      rw [e2] at hd
      have h1 := (hud a ha).eq_deriv _ hc (d1 a b).hasDerivWithinAt
      have h2 := (hud a ha).eq_deriv _ hd (d2 b a).hasDerivWithinAt
      rwa [h1, h2] at hdc
    · intro hs x hx i j hij
      obtain ⟨h0, h1⟩ := (hmem x).1 hx
      rcases fin_two_pair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨u₁ (x 0) (x 1), u₂ (x 1) (x 0), ?_, ?_, hs _ _ h0 h1⟩
        · refine HasDerivAt.hasDerivWithinAt ((d1 (x 0) (x 1)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).1.trans (by simp)))
        · refine HasDerivAt.hasDerivWithinAt ((d2 (x 1) (x 0)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).2.trans (by simp)))
      · refine ⟨u₁ (x 1) (x 0), u₂ (x 0) (x 1), ?_, ?_, hs _ _ h1 h0⟩
        · refine HasDerivAt.hasDerivWithinAt ((d1 (x 1) (x 0)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).2.trans (by simp)))
        · refine HasDerivAt.hasDerivWithinAt ((d2 (x 0) (x 1)).congr_of_eventuallyEq
            (.of_forall fun t => (pairModel_val h _).1.trans (by simp)))
  · have hF : ∀ x : Fin 2 → ℝ, HasFDerivAt (pairModel h).u
        ((u₁ (x 0) (x 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          u₂ (x 0) (x 1) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) x := fun x =>
      HasFDerivAt.comp (g := q) (f := fun x : Fin 2 → ℝ => (x 0, x 1)) x (hq (x 0) (x 1))
          ((hasFDerivAt_apply 0 x).prodMk (hasFDerivAt_apply 1 x))
    constructor
    · intro hs a b ha hb
      obtain ⟨u', h1, h2⟩ := hs ![a, b] ((hmem _).2 ⟨ha, hb⟩)
      have hU : UniqueDiffWithinAt ℝ (cube 2 (pairModel h).ω) ![a, b] := by
        have : cube 2 (pairModel h).ω = Set.univ.pi fun _ : Fin 2 => Set.Icc 0 w := by
          rw [cube, hclosed]
        rw [this]
        exact UniqueDiffWithinAt.univ_pi fun i => hud _ (by
          revert i; rw [Fin.forall_fin_two]; exact ⟨ha, hb⟩)
      have h3 := hU.eq h1 (hF ![a, b]).hasFDerivWithinAt
      have h4 := h2 0
      rw [h3] at h4
      simpa using h4
    · intro hs x hx
      obtain ⟨h0, h1⟩ := (hmem x).1 hx
      refine ⟨_, (hF x).hasFDerivWithinAt, fun l => ?_⟩
      rw [show l = 0 from Fin.ext (by omega)]
      simpa using hs _ _ h0 h1

/-- **(6.10) is not the same as `u₁ ≥ u₂` at every profile** (Krishna, p. 102, claims that it
reduces to it). In (6.10) the derivative of `v_i` is `u₁` at `(x_i, x_j)`, but that of `v_j` is
`u₂` at `(x_j, x_i)`. For `u(a, b) = a² + b² / 2` condition (6.10) holds, but `u₁ ≥ u₂` fails at
`(0, 1)`; for `u(a, b) = a² (1 + b)` it is the other way round. Both values belong to symmetric
models. Either condition is sufficient for Proposition 6.7. -/
theorem equation_6_10_reduction_false :
    (∃ M : SymmetricModel 0, M.SingleCrossing ∧ ¬ M.OwnEffect) ∧
      ∃ M : SymmetricModel 0, M.OwnEffect ∧ ¬ M.SingleCrossing := by
  have hfst : ∀ a b : ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b)
      :=
    fun a b => hasFDerivAt_fst
  have hsnd : ∀ a b : ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b)
      :=
    fun a b => hasFDerivAt_snd
  constructor
  · have hP : PairData 2 sharedNoiseDensity fun p => p.1 ^ 2 + 1 / 2 * p.2 ^ 2 :=
      noiseData.withValue (by fun_prop) (fun a a' b b' h1 h2 _ h3 h4 _ => by
        have := pow_le_pow_left₀ h1 h2 2
        have := pow_le_pow_left₀ h3 h4 2
        simp only; linarith) (by norm_num)
    obtain ⟨c1, c2⟩ := pairModel_crossing hP (u₁ := fun a _ => 2 * a) (u₂ := fun _ b => b)
      fun a b => by
        refine (((hfst a b).pow 2).add (((hsnd a b).pow 2).const_mul (1 / 2))).congr_fderiv ?_
        ext <;> simp
    refine ⟨pairModel hP, c1.2 fun a b ha _ => by linarith [ha.1], fun h => ?_⟩
    have := c2.1 h 0 1 (by norm_num) (by norm_num)
    norm_num at this
  · have hP : PairData 2 sharedNoiseDensity fun p => p.1 ^ 2 * (1 + p.2) :=
      noiseData.withValue (by fun_prop) (fun a a' b b' h1 h2 _ h3 h4 _ => by
        have := pow_le_pow_left₀ h1 h2 2
        exact mul_le_mul this (by linarith) (by linarith) (by positivity)) (by norm_num)
    obtain ⟨c1, c2⟩ := pairModel_crossing hP (u₁ := fun a b => 2 * a * (1 + b))
      (u₂ := fun a _ => a ^ 2) fun a b => by
        refine (((hfst a b).pow 2).mul ((hsnd a b).const_add 1)).congr_fderiv ?_
        ext <;> simp
        ring
    refine ⟨pairModel hP, c2.2 fun a b ha hb => ?_, fun h => ?_⟩
    · nlinarith [ha.1, ha.2, hb.1, mul_nonneg ha.1 hb.1]
    · have := c1.1 h 0 1 (by norm_num) (by norm_num)
      norm_num at this

/-! ### Example 6.4 -/

/-- **Example 6.4: symmetric equilibria may be inefficient** (Krishna, p. 101). Two bidders have the
values `v₁ = x₁/3 + 2 x₂/3` and `v₂ = 2 x₁/3 + x₂/3`, and affiliated signals with any joint density
that satisfies the regularity conditions. The three auctions have the symmetric equilibria of
Propositions 6.1-6.3. In each of them, whenever the two signals differ, which is almost always the
case, the object goes to the bidder with the lower value, and the allocation is inefficient. The
single crossing condition (6.10) fails. -/
theorem example_6_4 {w : ℝ} {φ : ℝ × ℝ → ℝ}
    (h : PairData w φ fun p => 1 / 3 * p.1 + 2 / 3 * p.2) (hR : (pairModel h).FirstPriceRegular) :
    (∀ x, (pairModel h).val 0 x = 1 / 3 * x 0 + 2 / 3 * x 1 ∧
      (pairModel h).val 1 x = 2 / 3 * x 0 + 1 / 3 * x 1) ∧
    (∀ᵐ x ∂(pairModel h).law, x ∈ cube 2 (pairModel h).ω ∧ x 0 ≠ x 1) ∧
    ((pairModel h).IsSymmetricEq (secondPrice _ 0) (fun x => x) ∧
      (pairModel h).englishModel.IsBNEOn (fun _ => (pairModel h).types) (pairModel h).englishBid ∧
      (pairModel h).IsSymmetricEq (firstPrice _ 0)
        ((pairModel h).firstPriceBid fun x y => 1 / 3 * x + 2 / 3 * y)) ∧
    (∀ x ∈ cube 2 (pairModel h).ω, x 0 ≠ x 1 → ∀ q ∈ ({winProb 0 x,
        (englishOutcome ((pairModel h).englishProfile x)).1,
        winProb 0 fun j => (pairModel h).firstPriceBid (fun x y => 1 / 3 * x + 2 / 3 * y) (x j)} :
          Set (Fin 2 → ℝ)),
      ¬ IsEfficientAt (fun i => (pairModel h).val i x) q ∧
        ∀ i j, 0 < q i → i ≠ j → (pairModel h).val i x < (pairModel h).val j x) ∧
    ¬ (pairModel h).SingleCrossing := by
  set M := pairModel h with hM
  have hv : M.IsReducedValue fun x y => 1 / 3 * x + 2 / 3 * y := pairModel_value h
  have hval : ∀ x, M.val 0 x = 1 / 3 * x 0 + 2 / 3 * x 1 ∧
      M.val 1 x = 2 / 3 * x 0 + 1 / 3 * x 1 := fun x =>
    ⟨(pairModel_val h x).1, (pairModel_val h x).2.trans (by simp only; ring)⟩
  have hso : M.StrictOwn := fun t t' z ht _ _ => by
    change 1 / 3 * t + 2 / 3 * z 0 < 1 / 3 * t' + 2 / 3 * z 0
    linarith
  have hu := hso.strictTogether
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  have hd : (fun x : ℝ => 1 / 3 * x + 2 / 3 * x) = fun x => x := by funext x; ring
  obtain ⟨-, p1, -, p2⟩ := SymmetricModel.firstPriceBid_properties hv hR
  -- the bidder with the higher signal has the lower value
  have hlow : ∀ x : Fin 2 → ℝ, ∀ i j, x j < x i → M.val i x < M.val j x := by
    intro x i j hij
    obtain ⟨v0, v1⟩ := hval x
    rcases fin_two_pair i j (fun h' => hij.ne (by rw [h'])) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [v0, v1]; linarith
    · rw [v0, v1]; linarith
  have hbid : ∀ {β : ℝ → ℝ}, StrictMonoOn β (closedSupport M.ω) →
      (∀ s ∈ closedSupport M.ω, 0 ≤ β s) → ∀ x ∈ cube 2 M.ω,
        ∑ i, winProb 0 (fun j => β (x j)) i = 1 ∧
          ∀ i j, 0 < winProb 0 (fun j => β (x j)) i → x j ≤ x i := fun hβ h0 x hx =>
    ⟨sum_winProb ⟨0, h0 _ (mem_cube.1 hx 0)⟩, fun i j hi => (hβ.le_iff_le (mem_cube.1 hx j)
      (mem_cube.1 hx i)).1 ((mem_winners.1 (winProb_pos_iff.1 hi)).2 j)⟩
  refine ⟨hval, ?_, ⟨?_, SymmetricModel.proposition_6_2_model hu,
    SymmetricModel.proposition_6_3 hv hR hs⟩, fun x hx hne q hq => ?_, fun hsc => ?_⟩
  · filter_upwards [M.ae_law_injective] with x hx
    exact ⟨hx.1, fun h' => absurd (hx.2 h') (by decide)⟩
  · have := SymmetricModel.proposition_6_1 hv hs
    rwa [hd] at this
  · have key : ∑ i, q i = 1 ∧ ∀ i j, 0 < q i → x j ≤ x i := by
      rcases hq with rfl | rfl | rfl
      · exact hbid (β := fun x => x) (fun _ _ _ _ h => h) (fun s hs => hs.1) x hx
      · refine ⟨?_, fun i j hi => ?_⟩
        · refine SymmetricModel.englishRun_sum _ _ _ ⟨0, ?_⟩ ?_
          · rw [active_englishStart]; exact Finset.mem_univ _
          · rw [active_englishStart, Finset.card_univ]
        · by_contra hc
          exact hi.ne' ((SymmetricModel.englishOutcome_englishBid hu hx i).2.1
            ((not_le.1 hc).trans_le (le_highestRival x fun h' => hc (by rw [h']))))
      · exact hbid (p2 hs).1 (fun s hs => (p1 s hs).1) x hx
    have hlt : ∀ i j, 0 < q i → i ≠ j → M.val i x < M.val j x := fun i j hi hij => by
      refine hlow x i j (lt_of_le_of_ne (key.2 i j hi) fun h' => hne ?_)
      rcases fin_two_pair i j hij.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h'.symm, h']
    refine ⟨fun he => ?_, hlt⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra hc
      push Not at hc
      have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hc i
      rw [key.1] at this
      linarith
    have hij : i ≠ i + 1 := (by decide : ∀ i : Fin 2, i ≠ i + 1) i
    exact absurd (he.2 i hi (i + 1)) (not_le.2 (hlt i (i + 1) hi hij))
  · have hx : (![w, 0] : Fin 2 → ℝ) ∈ cube 2 M.ω := by
      rw [mem_cube, Fin.forall_fin_two]
      exact ⟨(pairModel_closed h).2 ⟨h.pos.le, le_rfl⟩, (pairModel_closed h).2 ⟨le_rfl, h.pos.le⟩⟩
    exact absurd (hsc.valuesOrdered _ hx 0 1 (by simpa using h.pos.le))
      (not_le.2 (hlow _ 0 1 (by simpa using h.pos)))

/-- The hypotheses of Example 6.4 hold, for example, for the signals of Example 6.2. -/
theorem example_6_4_instance : ∃ h : PairData 2 sharedNoiseDensity fun p =>
    1 / 3 * p.1 + 2 / 3 * p.2, (pairModel h).FirstPriceRegular := by
  have hP : PairData 2 sharedNoiseDensity fun p => 1 / 3 * p.1 + 2 / 3 * p.2 :=
    noiseData.withValue (by fun_prop) (fun a a' b b' _ h2 _ _ h4 _ => by simp only; linarith)
      (by norm_num)
  refine ⟨hP, (pairModel_regular hP (r := fun t => 2 / t)
    (hP.integrable_slice sharedNoiseDensity_le_one)
    (fun t h0 h2 => ?_) (fun t h0 h2 => ?_) fun a b ha hab _ _ => ?_).1⟩
  · obtain ⟨h3, h4⟩ := sharedNoise_mass h0 h2
    rw [h4]; positivity
  · rw [(sharedNoise_mass h0 h2).2]
    field_simp
  · refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun s hs => ?_)
    rw [Set.uIcc_of_le hab] at hs
    exact (ha.trans_le hs.1).ne'

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 6.1: signals that are uniform between two parabolas

Krishna, *Auction Theory*, pp. 102-103. Two bidders have the common value `V = (X₁ + X₂) / 2`, and
the signals are uniformly distributed on a subset `S` of the unit square.

* `problem_6_1_printed_false`: the printed set `√x₁ ≤ x₂ ≤ x₁²` has area zero.
* With the two bounds interchanged, `S` is the set of points with `x₁² ≤ x₂ ≤ √x₁`, which has area
  `1/3` and is a sublattice, so the signals are affiliated.
* `problem_6_1_a`: `β^II(x) = x` and `β^I(x) = 1 + (1 - x) log (1 - x) / x`.
* `problem_6_1_b`: the expected revenues are `2/5` and `1/3`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **The printed set in Problem 6.1 is a misprint**: a point of the unit square with
`√x₁ ≤ x₂ ≤ x₁²` is `(0, 0)` or `(1, 1)`, so there is no uniform distribution with a density on this
set. -/
theorem problem_6_1_printed_false :
    {p : ℝ × ℝ | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ √p.1 ≤ p.2 ∧ p.2 ≤ p.1 ^ 2} ⊆
        {((0 : ℝ), (0 : ℝ)), (1, 1)} ∧
      volume {p : ℝ × ℝ | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ √p.1 ≤ p.2 ∧ p.2 ≤ p.1 ^ 2} = 0 := by
  have h : {p : ℝ × ℝ | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ √p.1 ≤ p.2 ∧ p.2 ≤ p.1 ^ 2} ⊆
      {((0 : ℝ), (0 : ℝ)), (1, 1)} := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, h1, h2⟩
    simp only at ha hb h1 h2
    have h3 : a ≤ √a := Real.le_sqrt_of_sq_le (by nlinarith [ha.1, ha.2])
    have h4 : a ^ 2 ≤ a := by nlinarith [ha.1, ha.2]
    have h5 : b = a := le_antisymm (h2.trans h4) (h3.trans h1)
    subst h5
    have h6 : b * (b - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · left; rw [h7]
    · right; rw [Set.mem_singleton_iff, sub_eq_zero.1 h7]
  refine ⟨h, measure_mono_null h ?_⟩
  rw [Measure.volume_eq_prod]
  exact (Set.toFinite _).measure_zero _

/-- The set `S` of Problem 6.1 with the bounds in the right order, `x₁² ≤ x₂ ≤ √x₁`. -/
def parabolaSet : Set (ℝ × ℝ) := {p | p ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ √p.1}

theorem mem_parabolaSet {a b : ℝ} : (a, b) ∈ parabolaSet ↔
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ a ^ 2 ≤ b ∧ b ^ 2 ≤ a := by
  constructor
  · rintro ⟨⟨ha, hb⟩, h1, h2⟩
    exact ⟨ha, hb, h1, (Real.le_sqrt hb.1 ha.1).1 h2⟩
  · rintro ⟨ha, hb, h1, h2⟩
    exact ⟨⟨ha, hb⟩, h1, (Real.le_sqrt hb.1 ha.1).2 h2⟩

theorem measurableSet_parabolaSet : MeasurableSet parabolaSet := by
  refine ((measurableSet_Icc.prod measurableSet_Icc)).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd ?_))
  exact Real.continuous_sqrt.measurable.comp measurable_fst

/-- The uniform density on `S`; the area of `S` is `1/3`. -/
noncomputable def parabolaDensity : ℝ × ℝ → ℝ := parabolaSet.indicator fun _ => 3

theorem measurable_parabolaDensity : Measurable parabolaDensity :=
  measurable_const.indicator measurableSet_parabolaSet

theorem parabolaDensity_nonneg (p : ℝ × ℝ) : 0 ≤ parabolaDensity p :=
  Set.indicator_nonneg (fun _ _ => by norm_num) p

theorem parabolaDensity_le (p : ℝ × ℝ) : parabolaDensity p ≤ 3 :=
  Set.indicator_le_self' (fun _ _ => by norm_num) p

/-- **`S` is a sublattice**, so the uniform density on it is affiliated. -/
theorem isSublattice_parabolaSet : IsSublattice parabolaSet := by
  constructor
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h'
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, e1, e2⟩ := mem_parabolaSet.1 h
    obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, e3, e4⟩ := mem_parabolaSet.1 h'
    refine mem_parabolaSet.2 ⟨⟨a0.trans le_sup_left, sup_le a1 c1⟩,
      ⟨b0.trans le_sup_left, sup_le b1 d1⟩, ?_, ?_⟩
    · rcases le_total a c with h | h
      · rw [show a ⊔ c = c from sup_eq_right.2 h]; exact e3.trans le_sup_right
      · rw [show a ⊔ c = a from sup_eq_left.2 h]; exact e1.trans le_sup_left
    · rcases le_total b d with h | h
      · rw [show b ⊔ d = d from sup_eq_right.2 h]; exact e4.trans le_sup_right
      · rw [show b ⊔ d = b from sup_eq_left.2 h]; exact e2.trans le_sup_left
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h'
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, e1, e2⟩ := mem_parabolaSet.1 h
    obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, e3, e4⟩ := mem_parabolaSet.1 h'
    refine mem_parabolaSet.2 ⟨⟨le_inf a0 c0, inf_le_left.trans a1⟩,
      ⟨le_inf b0 d0, inf_le_left.trans b1⟩, le_inf ?_ ?_, le_inf ?_ ?_⟩
    · exact (pow_le_pow_left₀ (le_inf a0 c0) inf_le_left 2).trans e1
    · exact (pow_le_pow_left₀ (le_inf a0 c0) inf_le_right 2).trans e3
    · exact (pow_le_pow_left₀ (le_inf b0 d0) inf_le_left 2).trans e2
    · exact (pow_le_pow_left₀ (le_inf b0 d0) inf_le_right 2).trans e4

theorem parabolaDensity_symm (a b : ℝ) : parabolaDensity (a, b) = parabolaDensity (b, a) := by
  have h : (a, b) ∈ parabolaSet ↔ (b, a) ∈ parabolaSet := by
    rw [mem_parabolaSet, mem_parabolaSet]; tauto
  unfold parabolaDensity
  by_cases h1 : (a, b) ∈ parabolaSet
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h.1 h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (h.not.1 h1)]

/-- The slices of `S`: for `0 < x < 1` the density is `3` on `[x², √x]`. -/
theorem parabolaDensity_slice {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (y : ℝ) :
    parabolaDensity (x, y) = (Set.Icc (x ^ 2) (√x)).indicator (fun _ => 3) y := by
  have h : (x, y) ∈ parabolaSet ↔ y ∈ Set.Icc (x ^ 2) (√x) := by
    constructor
    · exact fun h => ⟨h.2.1, h.2.2⟩
    · intro h
      have : 0 ≤ y := (sq_nonneg x).trans h.1
      exact ⟨⟨⟨h0.le, h1.le⟩, this, h.2.trans (Real.sqrt_le_one.2 h1.le)⟩, h.1, h.2⟩
  unfold parabolaDensity
  by_cases h2 : (x, y) ∈ parabolaSet
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h.1 h2)]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (h.not.1 h2)]

theorem parabolaDensity_out {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : ∀ᵐ y, parabolaDensity (x, y) = 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)),
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ))] with y h2 h3
  refine Set.indicator_of_notMem (fun hc => ?_) _
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, e1, e2⟩ := mem_parabolaSet.1 hc
  rcases h with h | h
  · exact h2 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (e2.trans h) (sq_nonneg y)))
  · exact h3 (le_antisymm b1 (by nlinarith))

/-- Integrals below the diagonal. -/
theorem parabola_below {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (g : ℝ → ℝ) :
    ∫ y in Set.Iio x, g y * parabolaDensity (x, y) = 3 * ∫ y in x ^ 2..x, g y := by
  have h2 : x ^ 2 ≤ x := by nlinarith
  have h3 : x ≤ √x := Real.le_sqrt_of_sq_le h2
  have e : (fun y => g y * parabolaDensity (x, y)) =
      (Set.Icc (x ^ 2) (√x)).indicator fun y => 3 * g y := by
    funext y
    rw [parabolaDensity_slice h0 h1]
    by_cases h : y ∈ Set.Icc (x ^ 2) (√x)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [e, setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le h2,
    ← integral_Ico_eq_integral_Ioc, ← integral_const_mul]
  congr 1
  refine congrArg _ ?_
  ext y
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans h3⟩⟩

theorem parabolaDensity_integral : ∫ p, parabolaDensity p = 1 := by
  have hi : Integrable parabolaDensity := by
    refine (integrable_indicator_iff measurableSet_parabolaSet).2 ?_
    refine integrableOn_const ?_
    refine ne_top_of_le_ne_top ?_ (measure_mono fun p hp => hp.1)
    exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  rw [integral_triangle hi parabolaDensity_symm]
  have e : ∀ x, ∫ y in Set.Iio x, parabolaDensity (x, y) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x => 3 * (x - x ^ 2)) x := fun x => by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · have := parabola_below h.1 h.2 fun _ => 1
      simp only [one_mul] at this
      rw [this, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h]
      have h' : x ≤ 0 ∨ 1 ≤ x := by
        by_contra hc
        push Not at hc
        exact h hc
      exact integral_eq_zero_of_ae (ae_restrict_of_ae (parabolaDensity_out h'))
  simp only [e]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow]
  norm_num

theorem parabolaData : PairData 1 parabolaDensity fun p => (p.1 + p.2) / 2 where
  pos := one_pos
  meas := measurable_parabolaDensity
  nonneg := parabolaDensity_nonneg
  one := parabolaDensity_integral
  symm := parabolaDensity_symm
  aff := AffiliatedOn.indicator (fun _ _ _ _ => le_rfl) isSublattice_parabolaSet fun _ _ => by
      norm_num
  zero a b h := Set.indicator_of_notMem (fun hc => h.elim (fun h => h hc.1.1) fun h => h hc.1.2) _
  q_meas := by fun_prop
  q_mono a a' b b' _ h1 _ _ h2 _ := by simp only; linarith
  q_zero := by simp

/-- **Problem 6.1 as a symmetric model.** -/
noncomputable def parabolaModel : SymmetricModel 0 := pairModel parabolaData

theorem parabola_mass {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∫ s in Set.Iic t, parabolaDensity (t, s) = 3 * (t - t ^ 2) := by
  have := parabola_below h0 h1 fun _ => 1
  simp only [one_mul] at this
  rw [integral_Iic_eq_integral_Iio, this]
  simp

/-- `g(t | t) / G(t | t) = 1 / (t (1 - t))`. The integral of this rate up to `1` is infinite, but
the signal `1` has marginal density zero. -/
theorem parabolaModel_regular : parabolaModel.FirstPriceRegular ∧
    ∀ t, 0 < t → t < 1 → t ∈ parabolaModel.types ∧ parabolaModel.hazard t = 1 / (t * (1 - t)) := by
  refine pairModel_regular parabolaData (parabolaData.integrable_slice parabolaDensity_le)
    (fun t h0 h1 => ?_) (fun t h0 h1 => ?_) fun a b ha hab hb1 hb => ?_
  · rw [parabola_mass h0 h1]; nlinarith
  · have hd : t ∈ Set.Icc (t ^ 2) (√t) :=
      ⟨by nlinarith, Real.le_sqrt_of_sq_le (by nlinarith)⟩
    rw [parabola_mass h0 h1, parabolaDensity_slice h0 h1, Set.indicator_of_mem hd]
    have : 1 - t ≠ 0 := by linarith
    field_simp
  · have hb' : b < 1 := by
      refine lt_of_le_of_ne hb1 fun h => ?_
      subst h
      rw [integral_eq_zero_of_ae (parabolaDensity_out (Or.inr le_rfl))] at hb
      exact lt_irrefl _ hb
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    rw [Set.uIcc_of_le hab] at hs
    exact (mul_pos (ha.trans_le hs.1) (by linarith [hs.2])).ne'

theorem parabolaModel_strictOwn : parabolaModel.StrictOwn := fun t t' w h _ _ => by
  change (t + w 0) / 2 < (t' + w 0) / 2
  linarith

/-- The strategy `1 + (1 - x) log (1 - x) / x`. -/
noncomputable def parabolaBid (x : ℝ) : ℝ := 1 + (1 - x) * Real.log (1 - x) / x

theorem parabolaBid_bounds {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 ≤ parabolaBid x ∧ parabolaBid x ≤ x := by
  have hx : 0 < 1 - x := by linarith
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 := Real.one_sub_inv_le_log_of_pos hx
  have h4 : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
  have h5 := mul_le_mul_of_nonneg_left h3 hx.le
  have h6 := mul_le_mul_of_nonneg_left h2 hx.le
  rw [h4] at h5
  unfold parabolaBid
  constructor
  · have : -1 ≤ (1 - x) * Real.log (1 - x) / x := by rw [le_div_iff₀ h0]; linarith
    linarith
  · have : (1 - x) * Real.log (1 - x) / x ≤ x - 1 := by rw [div_le_iff₀ h0]; nlinarith
    linarith

/-- **Problem 6.1 (a)** (Krishna, p. 103), for the uniform density on `x₁² ≤ x₂ ≤ √x₁`: the
second-price auction has the symmetric equilibrium `β^II(x) = x`, and the first-price auction the
symmetric equilibrium `β^I`, with `β^I(x) = 1 + (1 - x) log (1 - x) / x` for `0 < x < 1`. -/
theorem problem_6_1_a :
    parabolaModel.IsSymmetricEq (secondPrice _ 0) (fun x => x) ∧
      parabolaModel.IsSymmetricEq (firstPrice _ 0)
        (parabolaModel.firstPriceBid fun x y => (x + y) / 2) ∧
      ∀ x, 0 < x → x < 1 → parabolaModel.firstPriceBid (fun x y => (x + y) / 2) x =
        1 + (1 - x) * Real.log (1 - x) / x := by
  have hv : parabolaModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value parabolaData
  obtain ⟨hR, hz⟩ := parabolaModel_regular
  have hs := hv.strictMonoOn_diag parabolaModel_strictOwn.strictTogether hR.hasPosDiag
  refine ⟨?_, SymmetricModel.proposition_6_3 hv hR hs, fun x h0 h1 => ?_⟩
  · have := SymmetricModel.proposition_6_1 hv hs
    simpa only [show ∀ x : ℝ, (x + x) / 2 = x from fun x => by ring] using this
  have hd : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt parabolaBid ((-t - Real.log (1 - t)) / t ^ 2) t := fun t t0 t1 => by
    have ht : 1 - t ≠ 0 := by linarith
    have a1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine (((a1.mul (a1.log ht)).div (hasDerivAt_id t) t0.ne').const_add 1).congr_deriv ?_
    simp only [id, Pi.mul_apply]
    field_simp
    ring
  refine (SymmetricModel.firstPriceBid_eq_of_hasDerivAt (β := parabolaBid)
    (β' := fun t => (-t - Real.log (1 - t)) / t ^ 2) hv hR
    (SymmetricModel.mem_bidDomain_of_types hR (hz x h0 h1).1) h0
    (fun t ht => (hd t ht.1 (ht.2.trans_lt h1)).continuousAt.continuousWithinAt)
    (fun t ht => ⟨hd t ht.1 (ht.2.trans h1), ?_⟩) (fun a ha => ?_) one_pos (C := 1)
    fun y h3 h4 => ?_).symm
  · rw [(hz t ht.1 (ht.2.trans h1)).2, parabolaBid]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have h3 := ht.1.ne'
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.div (ContinuousOn.sub (by fun_prop)
      (ContinuousOn.log (by fun_prop) fun s hs => ?_)) (by fun_prop) fun s hs => ?_)
    · rw [Set.uIcc_of_le ha.2.le] at hs
      linarith [hs.2]
    · rw [Set.uIcc_of_le ha.2.le] at hs
      exact pow_ne_zero 2 (ha.1.trans_le hs.1).ne'
  · obtain ⟨h5, h6⟩ := parabolaBid_bounds h3 h4
    rw [abs_of_nonneg h5]; exact h6.trans h4.le

/-- An expectation of a symmetric function as an integral over the triangle. -/
theorem parabola_expectation {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hgs : ∀ a b, g (a, b) = g (b, a)) {C : ℝ} (hC : ∀ p ∈ parabolaSet, |g p| ≤ C) :
    ∫ p, g p * parabolaDensity p =
      2 * ∫ x in (0 : ℝ)..1, 3 * ∫ y in x ^ 2..x, g (x, y) := by
  have hi : Integrable parabolaDensity := by
    refine not_imp_comm.1 integral_undef ?_
    rw [parabolaDensity_integral]; exact one_ne_zero
  have hgi : Integrable fun p => g p * parabolaDensity p := by
    refine (hi.const_mul C).mono (hg.mul measurable_parabolaDensity).aestronglyMeasurable
      (.of_forall fun p => ?_)
    by_cases h : p ∈ parabolaSet
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC p h).trans (le_abs_self C)) (norm_nonneg _)
    · rw [show parabolaDensity p = 0 from Set.indicator_of_notMem h _, mul_zero, mul_zero]
  rw [integral_triangle hgi fun a b => by rw [hgs a b, parabolaDensity_symm a b],
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    exact parabola_below h.1 h.2 fun y => g (x, y)
  · rw [Set.indicator_of_notMem h]
    have h' : x ≤ 0 ∨ 1 ≤ x := by
      by_contra hc
      push Not at hc
      exact h hc
    exact integral_eq_zero_of_ae (ae_restrict_of_ae ((parabolaDensity_out h').mono fun y hy => by
      simp only [hy, mul_zero, Pi.zero_apply]))

theorem integral_sq_log : ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * Real.log (1 - x) = -(1 / 9) := by
  have h1 : ∫ x in (0 : ℝ)..1, (1 - x) ^ 2 * Real.log (1 - x) =
      ∫ x in (0 : ℝ)..1, x ^ 2 * Real.log x := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun x => x ^ 2 * Real.log x) 1
    simpa using this
  have hc : Continuous fun x : ℝ => x ^ 2 * Real.log x := by
    have : (fun x : ℝ => x ^ 2 * Real.log x) = fun x => x * (x * Real.log x) := by
      funext x; ring
    rw [this]; exact continuous_id.mul Real.continuous_mul_log
  have hc3 : Continuous fun x : ℝ => x ^ 3 / 3 * Real.log x - x ^ 3 / 9 := by
    have : (fun x : ℝ => x ^ 3 / 3 * Real.log x - x ^ 3 / 9) =
        fun x => x ^ 2 / 3 * (x * Real.log x) - x ^ 3 / 9 := by funext x; ring
    rw [this]
    exact ((by fun_prop : Continuous fun x : ℝ => x ^ 2 / 3).mul Real.continuous_mul_log).sub
      (by fun_prop)
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc3.continuousOn
    (fun x hx => ?_) (hc.intervalIntegrable _ _)]
  · norm_num
  · have hx0 := hx.1.ne'
    refine ((((hasDerivAt_pow 3 x).div_const 3).mul (Real.hasDerivAt_log hx0)).sub
      ((hasDerivAt_pow 3 x).div_const 9)).congr_deriv ?_
    field_simp
    ring

/-- **Problem 6.1 (b)** (Krishna, p. 103): the expected revenue is `2/5` in the second-price auction
and `1/3` in the first-price auction. -/
theorem problem_6_1_b :
    parabolaModel.secondPriceRevenue (fun x y => (x + y) / 2) = 2 / 5 ∧
      parabolaModel.firstPriceRevenue (fun x y => (x + y) / 2) = 1 / 3 ∧
      parabolaModel.firstPriceRevenue (fun x y => (x + y) / 2) <
        parabolaModel.secondPriceRevenue fun x y => (x + y) / 2 := by
  have h2 : parabolaModel.secondPriceRevenue (fun x y => (x + y) / 2) = 2 / 5 := by
    have hd : (fun x : ℝ => (x + x) / 2) = fun x => x := by funext x; ring
    rw [SymmetricModel.secondPriceRevenue, hd]
    refine ((pairModel_revenue parabolaData (β := fun x => x) fun x h _ => h).2).trans ?_
    rw [parabola_expectation (g := fun p => min p.1 p.2) (by fun_prop)
      (fun a b => min_comm a b) (C := 1) fun p hp => ?_]
    · have e : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 3 * ∫ y in x ^ 2..x, min x y =
          3 / 2 * (x ^ 2 - x ^ 4) := fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx
        have h3 : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
        have h4 : ∫ y in x ^ 2..x, min x y = ∫ y in x ^ 2..x, y := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le h3] at hy
          exact min_eq_right hy.2
        rw [h4, integral_id]; ring
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (by simp) (by simp), integral_pow, integral_pow]
      norm_num
    · rw [abs_of_nonneg (le_min hp.1.1.1 hp.1.2.1)]
      exact (min_le_left _ _).trans hp.1.1.2
  have h1 : parabolaModel.firstPriceRevenue (fun x y => (x + y) / 2) = 1 / 3 := by
    have hv : parabolaModel.IsReducedValue fun x y => (x + y) / 2 := pairModel_value parabolaData
    obtain ⟨hR, hz⟩ := parabolaModel_regular
    have hs := hv.strictMonoOn_diag parabolaModel_strictOwn.strictTogether hR.hasPosDiag
    obtain ⟨-, p1, p2, -⟩ := SymmetricModel.firstPriceBid_properties hv hR
    have hb := problem_6_1_a.2.2
    set b : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator parabolaBid
    have hbm : Measurable b := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      unfold parabolaBid
      fun_prop
    have hb01 : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x => by
      by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
      · simp only [b, Set.indicator_of_mem h]
        obtain ⟨h3, h4⟩ := parabolaBid_bounds h.1 h.2
        exact ⟨h3, h4.trans h.2.le⟩
      · simp only [b, Set.indicator_of_notMem h]
        exact ⟨le_rfl, zero_le_one⟩
    refine ((pairModel_revenue parabolaData fun x h h' =>
      (p1 x ((pairModel_closed parabolaData).2 ⟨h, h'⟩)).1).1).trans ?_
    have hae : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
      have hf : ∀ c : ℝ, ∀ᵐ p : ℝ × ℝ, p.1 ≠ c := fun c =>
        Measure.quasiMeasurePreserving_fst.ae
          (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c))
      have hg : ∀ c : ℝ, ∀ᵐ p : ℝ × ℝ, p.2 ≠ c := fun c =>
        Measure.quasiMeasurePreserving_snd.ae
          (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c))
      filter_upwards [hf 0, hf 1, hg 0, hg 1] with p a b c d using ⟨a, b, c, d⟩
    have hbe : ∀ x : ℝ, 0 < x → x < 1 →
        parabolaModel.firstPriceBid (fun x y => (x + y) / 2) x = b x := fun x h0 h1 => by
      simp only [b, Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨h0, h1⟩)]
      exact hb x h0 h1
    rw [integral_congr_ae (g := fun p => max (b p.1) (b p.2) * parabolaDensity p)
      (hae.mono fun p hp => ?_), parabola_expectation (g := fun p => max (b p.1) (b p.2))
        (by fun_prop) (fun x y => max_comm _ _) (C := 1) fun p _ => ?_]
    · have e : ∀ x ∈ Set.uIoc (0 : ℝ) 1, 3 * ∫ y in x ^ 2..x, max (b x) (b y) =
          3 * (x - x ^ 2) + 3 * ((1 - x) ^ 2 * Real.log (1 - x)) := fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        rcases hx.2.eq_or_lt with rfl | hx1
        · simp
        have h3 : x ^ 2 ≤ x := by nlinarith [hx.1]
        have h4 : ∫ y in x ^ 2..x, max (b x) (b y) = ∫ y in x ^ 2..x, b x := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le h3] at hy
          have hy0 : 0 < y := (pow_pos hx.1 2).trans_le hy.1
          refine max_eq_left ?_
          rw [← hbe x hx.1 hx1, ← hbe y hy0 (hy.2.trans_lt hx1)]
          exact p2 ((pairModel_closed parabolaData).2 ⟨hy0.le, (hy.2.trans_lt hx1).le⟩)
            ((pairModel_closed parabolaData).2 ⟨hx.1.le, hx1.le⟩) hy.2
        rw [h4, intervalIntegral.integral_const, smul_eq_mul]
        simp only [b, Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx.1, hx1⟩),
          parabolaBid]
        have := hx.1.ne'
        field_simp
      have hci : IntervalIntegrable (fun x : ℝ => (1 - x) ^ 2 * Real.log (1 - x)) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ _ _
        have : (fun x : ℝ => (1 - x) ^ 2 * Real.log (1 - x)) =
            fun x => (1 - x) * ((1 - x) * Real.log (1 - x)) := by funext x; ring
        rw [this]
        exact (by fun_prop : Continuous fun x : ℝ => 1 - x).mul
          (Real.continuous_mul_log.comp (by fun_prop))
      rw [intervalIntegral.integral_congr_ae (.of_forall e), intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hci.const_mul 3),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sq_log,
        intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow]
      norm_num
    · rw [abs_of_nonneg ((hb01 _).1.trans (le_max_left _ _))]
      exact max_le (hb01 _).2 (hb01 _).2
    · by_cases h : p ∈ parabolaSet
      · obtain ⟨a0, a1, b0, b1⟩ := hp
        simp only
        rw [hbe p.1 (lt_of_le_of_ne h.1.1.1 a0.symm) (lt_of_le_of_ne h.1.1.2 a1),
          hbe p.2 (lt_of_le_of_ne h.1.2.1 b0.symm) (lt_of_le_of_ne h.1.2.2 b1)]
      · simp only [show parabolaDensity p = 0 from Set.indicator_of_notMem h _, mul_zero]
  exact ⟨h2, h1, by rw [h1, h2]; norm_num⟩

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions with two bidders and an arbitrary joint density

Tools for Problems 6.2, 6.3 and 6.4 of Krishna, *Auction Theory* (p. 103), which lie outside the
results of §6.3 and §6.5: in Problem 6.2 the signals are not affiliated, in Problem 6.3 there is a
reserve price, and in Problem 6.4 `v(0, 0) > 0`, the signals are unbounded and the equilibrium
strategy is constant for low signals.

* `pairAuction`, `pairGame`: a sealed-bid auction, the first-price auction, with two bidders whose
  signals have the symmetric joint density `φ`, where the object is worth `q(x, y)` to a bidder
  with signal `x` whose rival has the signal `y`.
* `winShare`: the chance to win with the bid `b` against the bid `a`; ties are broken at random.
* `pairGame_interim`, `pairAuction_secondPrice_interim`: the expected profit of a bid given the own
  signal.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- A symmetric joint density of two signals. -/
structure PairDensity (φ : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable φ
  nonneg : ∀ p, 0 ≤ φ p
  one : ∫ p, φ p = 1
  symm : ∀ a b, φ (a, b) = φ (b, a)

theorem PairDensity.integral_profile {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) :
    ∫ x : Fin 2 → ℝ, φ (x 0, x 1) = 1 := by
  rw [← h.one]
  exact (volume_preserving_finTwoArrow ℝ).integral_comp
    (MeasurableEquiv.finTwoArrow).measurableEmbedding φ

/-- **A sealed-bid auction with two bidders** whose signals have the joint density `φ`. The object
is worth `q(x_i, x_j)` to bidder `i`. -/
noncomputable def pairAuction (A : Format (Fin 2)) {φ : ℝ × ℝ → ℝ} (h : PairDensity φ)
    (q : ℝ × ℝ → ℝ) : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  sealedBidGame A (densitySignals (fun x : Fin 2 → ℝ => φ (x 0, x 1))
    (h.meas.comp measurable_pairOf) (fun _ => h.nonneg _) h.integral_profile)
    fun i x => q (x i, x i.rev)

/-- The first-price auction. -/
noncomputable abbrev pairGame {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction (firstPrice (Fin 2) 0) h q

/-- Expectations over the signals before they are known. -/
theorem pairAuction_prior (A : Format (Fin 2)) {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ)
    (g : ℝ × ℝ → ℝ) :
    ∫ x, g (x 0, x 1) ∂(pairAuction A h q).prior = ∫ p, g p * φ p := by
  refine (integral_withDensity_ofReal_eq (h.meas.comp measurable_pairOf)
    (fun _ => h.nonneg _) _).trans ?_
  exact (volume_preserving_finTwoArrow ℝ).integral_comp
    (MeasurableEquiv.finTwoArrow).measurableEmbedding fun p => g p * φ p

open Classical in
/-- **The chance to win** with the bid `b` against the bid `a`, with the reserve price `0` and
random tie-breaking. -/
noncomputable def winShare (b a : ℝ) : ℝ :=
  if b < 0 then 0 else if a < b then 1 else if a = b then 1 / 2 else 0

theorem winShare_of_neg {b : ℝ} (h : b < 0) (a : ℝ) : winShare b a = 0 := by
  simp only [winShare, h, ↓reduceIte]

theorem winShare_of_lt {b a : ℝ} (h0 : 0 ≤ b) (h : a < b) : winShare b a = 1 := by
  simp only [winShare, not_lt.2 h0, h, ↓reduceIte]

theorem winShare_of_gt {b a : ℝ} (h : b < a) : winShare b a = 0 := by
  unfold winShare
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h2 (not_lt.2 h.le)
  · exact absurd h3 h.ne'
  · rfl

theorem winShare_self {b : ℝ} (h0 : 0 ≤ b) : winShare b b = 1 / 2 := by
  simp only [winShare, not_lt.2 h0, lt_irrefl, ↓reduceIte]

theorem winShare_mem (b a : ℝ) : 0 ≤ winShare b a ∧ winShare b a ≤ 1 := by
  unfold winShare
  split_ifs <;> norm_num

theorem measurable_winShare (b : ℝ) : Measurable (winShare b) := by
  unfold winShare
  refine Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite measurableSet_Iio
    measurable_const (Measurable.ite (measurableSet_singleton b) measurable_const measurable_const))

theorem winProb_eq_winShare (r : ℝ) (a : Fin 2 → ℝ) (i : Fin 2) :
    winProb r a i = winShare (a i - r) (a i.rev - r) := by
  have hr : ∀ i j : Fin 2, j ≠ i → j = i.rev := by decide
  rcases lt_or_ge (a i) r with h0 | h0
  · rw [winProb_of_lt_reserve h0, winShare_of_neg (by linarith)]
  rcases lt_trichotomy (a i.rev) (a i) with h | h | h
  · rw [winShare_of_lt (by linarith) (by linarith)]
    exact winProb_of_forall_lt h0 fun j hj => by rwa [hr i j hj]
  · rw [h, winShare_self (by linarith)]
    have hall : ∀ j, a j = a i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · rw [hr i j hj, h]
    have hw : winners r a = Finset.univ := by
      ext j
      simp only [mem_winners, Finset.mem_univ, iff_true]
      exact ⟨by rw [hall j]; exact h0, fun l => by rw [hall l, hall j]⟩
    rw [winProb_of_mem (by rw [hw]; exact Finset.mem_univ i), hw]
    simp
  · rw [winShare_of_gt (by linarith), winProb_of_lt h]

theorem highestRival_fin_two (a : Fin 2 → ℝ) (i : Fin 2) : highestRival a i = a i.rev := by
  have hr : ∀ i j : Fin 2, j ≠ i → j = i.rev := by decide
  obtain ⟨j, hj, he⟩ := exists_highestRival_eq a i
  rw [he, hr i j hj]

/-- **Expectations given the own signal** `t`, for either bidder: the rival's signal has the density
`φ(t, s) / ∫ φ(t, s) ds`. -/
theorem pairAuction_post (A : Format (Fin 2)) {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ)
    (i : Fin 2) {t : ℝ} (ht : 0 < ∫ s, φ (t, s)) (H : (Fin 2 → ℝ) → ℝ) :
    ∫ x, H x ∂((pairAuction A h q).post i t) =
      ∫ s, H (Function.update (fun _ => s) i t) * (φ (t, s) / ∫ s, φ (t, s)) := by
  have hcard : Fintype.card {j // j ≠ i} = 1 := by simp
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have hj : ∀ y : {j // j ≠ i} → ℝ,
      joinSignal i (t, y) = Function.update (fun _ => y default) i t := fun y => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, joinSignal_others i (t, y) ⟨j, hj⟩]
      exact congrArg y (Subsingleton.elim _ _)
  have e : ∀ y : {j // j ≠ i} → ℝ,
      ownOthersDensity (fun x : Fin 2 → ℝ => φ (x 0, x 1)) i (t, y) = φ (t, y default) := fun y =>
          by
    rw [ownOthersDensity, hj]
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp
    · simp only [Function.update_self]
      rw [Function.update_of_ne (by decide)]
      exact h.symm _ _
  have key : ∀ g : ℝ → ℝ, ∫ y : {j // j ≠ i} → ℝ, g (y default) = ∫ s, g s := fun g => by
    have h := (volume_preserving_funUnique {j // j ≠ i} ℝ).integral_comp
      (MeasurableEquiv.funUnique {j // j ≠ i} ℝ).measurableEmbedding g
    convert h
    rfl
  have h1 : condMass (ownOthersDensity (fun x : Fin 2 → ℝ => φ (x 0, x 1)) i) t =
      ∫ s, φ (t, s) := by
    simp only [condMass, e]
    exact key fun s => φ (t, s)
  have ht' : t ∈ positiveSignals (fun x : Fin 2 → ℝ => φ (x 0, x 1)) i := by
    rw [positiveSignals, Set.mem_ofPred_eq, h1]; exact ht
  refine (integral_densitySignals_post (f := fun x : Fin 2 → ℝ => φ (x 0, x 1))
    (hf := h.meas.comp measurable_pairOf)
    (hf0 := fun _ => h.nonneg _) (hf1 := h.integral_profile) ht' H).trans ?_
  simp only [condDensity, h1, e, hj]
  exact key fun s =>
    H (Function.update (fun _ => s) i t) * (φ (t, s) / ∫ s, φ (t, s))

/-- **The expected profit** of bidder `i` with signal `t` from the bid `b`, when the rival follows
`β`. -/
theorem pairGame_interim {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ)
    (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : 0 < ∫ s, φ (t, s)) (b : ℝ) :
    (pairGame h q).interim β i t b =
      ∫ s, winShare b (β i.rev s) * (q (t, s) - b) * (φ (t, s) / ∫ s, φ (t, s)) := by
  have hne : ∀ i : Fin 2, i.rev ≠ i := by decide
  refine (pairAuction_post _ h q i ht _).trans (integral_congr_ae (.of_forall fun s => ?_))
  simp only
  congr 1
  change winProb 0 _ i * (q (_, _) - _) + (1 - winProb 0 _ i) * (0 - 0) = _
  rw [winProb_eq_winShare, sub_zero, sub_zero]
  simp only [Function.update_self, Function.update_of_ne (hne i), playAt, sub_self, mul_zero,
    add_zero, firstPrice]

/-- **The expected profit in the second-price auction** with the reserve price `r`: the winner pays
the rival's bid, or `r` if that is larger. -/
theorem pairAuction_secondPrice_interim {φ : ℝ × ℝ → ℝ} (h : PairDensity φ) (q : ℝ × ℝ → ℝ) (r : ℝ)
    (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : 0 < ∫ s, φ (t, s)) (b : ℝ) :
    (pairAuction (secondPrice (Fin 2) r) h q).interim β i t b =
      ∫ s, winShare (b - r) (β i.rev s - r) * (q (t, s) - max r (β i.rev s)) *
        (φ (t, s) / ∫ s, φ (t, s)) := by
  have hne : ∀ i : Fin 2, i.rev ≠ i := by decide
  refine (pairAuction_post _ h q i ht _).trans (integral_congr_ae (.of_forall fun s => ?_))
  simp only
  congr 1
  change winProb r _ i * (q (_, _) - max r (highestRival _ i)) + (1 - winProb r _ i) * (0 - 0) = _
  rw [winProb_eq_winShare, highestRival_fin_two]
  simp only [Function.update_self, Function.update_of_ne (hne i), playAt, sub_self, mul_zero,
    add_zero]

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 6.2: a first-price auction without affiliation

Krishna, *Auction Theory*, p. 103. Two bidders have private values that are uniformly distributed on
the triangle `x₁ + x₂ ≤ 1`, so a higher own value means a lower value of the rival. The first-price
auction has no monotonic pure strategy equilibrium.

`problem_6_2` proves this for all pairs of strategies, not only symmetric ones, in which each
strategy is nondecreasing or nonincreasing on `(0, 1)`; the strategies may be flat, may be
discontinuous and may stay out of the auction by a negative bid. The equilibrium condition is only
used for the values in `(0, 1)`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The triangle `{(x₁, x₂) ∈ [0, 1]² : x₁ + x₂ ≤ 1}` of Problem 6.2. -/
def triangleSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The uniform density on the triangle, which has area `1/2`. -/
noncomputable def triangleDensity : ℝ × ℝ → ℝ := triangleSet.indicator fun _ => 2

theorem measurableSet_triangleSet : MeasurableSet triangleSet :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

theorem triangleDensity_slice {t : ℝ} (h0 : 0 ≤ t) (s : ℝ) :
    triangleDensity (t, s) = (Set.Icc 0 (1 - t)).indicator (fun _ => 2) s := by
  have h : (t, s) ∈ triangleSet ↔ s ∈ Set.Icc 0 (1 - t) := by
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h0, h1, by simp only; linarith⟩
  unfold triangleDensity
  by_cases h2 : (t, s) ∈ triangleSet
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h.1 h2)]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (h.not.1 h2)]

theorem integral_triangleDensity {t : ℝ} (h0 : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ s, g s * triangleDensity (t, s) = 2 * ∫ s in Set.Ioo 0 (1 - t), g s := by
  have e : (fun s => g s * triangleDensity (t, s)) =
      (Set.Icc 0 (1 - t)).indicator fun s => 2 * g s := by
    funext s
    rw [triangleDensity_slice h0]
    by_cases h : s ∈ Set.Icc 0 (1 - t)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]

theorem triangleDensity_mass {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ s, triangleDensity (t, s) = 2 * (1 - t) := by
  have := integral_triangleDensity h0 fun _ => 1
  simp only [one_mul] at this
  rw [this]
  simp [h1]

/-- The uniform distribution on the triangle. -/
theorem trianglePair : PairDensity triangleDensity where
  meas := measurable_const.indicator measurableSet_triangleSet
  nonneg p := Set.indicator_nonneg (fun _ _ => by norm_num) p
  one := by
    have hi : Integrable triangleDensity := by
      refine (integrable_indicator_iff measurableSet_triangleSet).2 (integrableOn_const ?_)
      refine ne_top_of_le_ne_top (b := volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ?_
        (measure_mono fun p hp => ?_)
      · exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top
      · obtain ⟨h1, h2, h3⟩ := hp
        exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    have e : ∀ t, ∫ s, triangleDensity (t, s) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) t := fun t => by
      by_cases h : t ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem h, triangleDensity_mass h.1 h.2]
      · rw [Set.indicator_of_notMem h]
        refine integral_eq_zero_of_ae (.of_forall fun s => Set.indicator_of_notMem (fun hc => h
            ?_) _)
        obtain ⟨h1, h2, h3⟩ := hc
        exact ⟨h1, by simp only at h1 h2 h3; linarith⟩
    simp only [e]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    norm_num
  symm a b := by
    have h : (a, b) ∈ triangleSet ↔ (b, a) ∈ triangleSet := by
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by simp only at h3 ⊢; linarith⟩
    unfold triangleDensity
    by_cases h1 : (a, b) ∈ triangleSet
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h.1 h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (h.not.1 h1)]

/-- The density of Problem 6.2 is not affiliated. -/
theorem triangleDensity_not_affiliated : ¬ Affiliated triangleDensity := fun h => by
  have h1 := h (1, 0) (0, 1)
  have e1 : triangleDensity (1, 0) = 2 := Set.indicator_of_mem (by simp [triangleSet]) _
  have e2 : triangleDensity (0, 1) = 2 := Set.indicator_of_mem (by simp [triangleSet]) _
  have e3 : triangleDensity ((1, 0) ⊔ (0, 1)) = 0 :=
    Set.indicator_of_notMem (by simp [triangleSet]) _
  rw [e1, e2, e3] at h1
  norm_num at h1

/-- The measure of the rival's values in `(0, 1 - t)` against which the bid `b` wins. -/
noncomputable def triangleWin (β : ℝ → ℝ) (t b : ℝ) : ℝ :=
  ∫ s in Set.Ioo 0 (1 - t), winShare b (β s)

/-- The first-price auction of Problem 6.2: the values are private. -/
noncomputable def triangleGame : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairGame trianglePair Prod.fst

theorem triangleGame_interim (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (b : ℝ) : triangleGame.interim β i t b = (t - b) * triangleWin (β i.rev) t b / (1 - t) := by
  have hm := triangleDensity_mass h0.le h1.le
  have ht : 1 - t ≠ 0 := by linarith
  refine (pairGame_interim trianglePair Prod.fst β i (by rw [hm]; linarith) b).trans ?_
  rw [hm]
  have e : ∀ s, winShare b (β i.rev s) * ((t, s).1 - b) * (triangleDensity (t, s) / (2 * (1 - t))) =
      (t - b) / (2 * (1 - t)) * (winShare b (β i.rev s) * triangleDensity (t, s)) := fun s => by
    ring
  simp only [e]
  rw [integral_const_mul, integral_triangleDensity h0.le, triangleWin]
  field_simp

/-- Strategies that can be integrated against the values of the rival. -/
def MeasurableOnUnit (β : ℝ → ℝ) : Prop :=
  AEMeasurable β (volume.restrict (Set.Ioo (0 : ℝ) 1))

theorem integrable_winShare {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t : ℝ} (h0 : 0 < t) (b : ℝ) :
    IntegrableOn (fun s => winShare b (β s)) (Set.Ioo 0 (1 - t)) := by
  have hm : AEMeasurable β (volume.restrict (Set.Ioo 0 (1 - t))) :=
    h.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right (by linarith)) le_rfl)
  refine Integrable.mono' (g := fun _ => 1) (integrable_const _)
    ((measurable_winShare b).comp_aemeasurable hm).aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (winShare_mem _ _).1]
  exact (winShare_mem _ _).2

theorem triangleWin_nonneg (β : ℝ → ℝ) (t b : ℝ) : 0 ≤ triangleWin β t b :=
  integral_nonneg fun _ => (winShare_mem _ _).1

theorem triangleWin_of_neg (β : ℝ → ℝ) (t : ℝ) {b : ℝ} (h : b < 0) : triangleWin β t b = 0 := by
  simp only [triangleWin, winShare_of_neg h, integral_zero]

theorem triangleWin_of_lt {β : ℝ → ℝ} {t b : ℝ} (h1 : t < 1) (hb : 0 ≤ b)
    (h : ∀ s ∈ Set.Ioo 0 (1 - t), β s < b) : triangleWin β t b = 1 - t := by
  rw [triangleWin, setIntegral_congr_fun measurableSet_Ioo fun s hs => winShare_of_lt hb (h s hs)]
  simp [h1.le]

theorem triangleWin_le {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (b : ℝ) : triangleWin β t b ≤ 1 - t := by
  calc triangleWin β t b ≤ ∫ s in Set.Ioo 0 (1 - t), (1 : ℝ) :=
        integral_mono (integrable_winShare h h0 b) (integrable_const _)
          fun _ => (winShare_mem _ _).2
    _ = 1 - t := by simp [h1.le]

/-- A nonnegative bid that never wins is below almost all of the rival's bids. -/
theorem triangleWin_eq_zero {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t b : ℝ} (h0 : 0 < t)
    (hb : 0 ≤ b) (hw : triangleWin β t b = 0) : ∀ᵐ s, s ∈ Set.Ioo 0 (1 - t) → b < β s := by
  have := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => (winShare_mem _ _).1)
    (integrable_winShare h h0 b)).1 hw
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 this] with s hs hmem
  have h2 : winShare b (β s) = 0 := hs hmem
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h3 | h3
  · rw [winShare_of_lt hb h3] at h2; exact one_ne_zero h2
  · rw [h3, winShare_self hb] at h2; norm_num at h2

/-- A bid that always wins is above almost all of the rival's bids. -/
theorem triangleWin_eq_one {β : ℝ → ℝ} (h : MeasurableOnUnit β) {t b : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (hw : 1 - t ≤ triangleWin β t b) :
    ∀ᵐ s, s ∈ Set.Ioo 0 (1 - t) → β s < b := by
  have hi := integrable_winShare h h0 b
  have h3 : ∫ s in Set.Ioo 0 (1 - t), (1 - winShare b (β s)) = 0 := by
    rw [integral_sub (integrable_const _) hi]
    have := triangleWin_le h h0 h1 b
    have h4 : ∫ s in Set.Ioo 0 (1 - t), (1 : ℝ) = 1 - t := by simp [h1.le]
    rw [h4]
    change 1 - t - triangleWin β t b = 0
    linarith
  have := (setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun s => sub_nonneg.2 (winShare_mem b (β s)).2)
    ((integrable_const _).sub hi)).1 h3
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 this] with s hs hmem
  have h2 : 1 - winShare b (β s) = 0 := hs hmem
  by_contra hc
  have h5 : winShare b (β s) ≤ 1 / 2 := by
    rcases (not_lt.1 hc).lt_or_eq with h3 | h3
    · rw [winShare_of_gt h3]; norm_num
    · rcases lt_or_ge b 0 with hb | hb
      · rw [winShare_of_neg hb]; norm_num
      · rw [← h3, winShare_self hb]
  linarith

theorem exists_of_ae_Ioo {P : ℝ → Prop} {a b c : ℝ} (h : ∀ᵐ s, s ∈ Set.Ioo 0 c → P s)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ c) : ∃ s ∈ Set.Ioo a b, P s := by
  by_contra hc
  push Not at hc
  have h1 : volume (Set.Ioo a b) = 0 := measure_mono_null
    (fun s hs h2 => hc s hs (h2 ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩)) (t := {s | ¬(s ∈ Set.Ioo 0
      c → P s)})
    (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- `α` is optimal against `β` at every value in `(0, 1)`. -/
def TriangleBest (α β : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ b, (t - b) * triangleWin β t b ≤ (t - α t) * triangleWin β t (α t)

theorem TriangleBest.nonneg {α β : ℝ → ℝ} (h : TriangleBest α β) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ (t - α t) * triangleWin β t (α t) := by
  have := h t ht (-1)
  rwa [triangleWin_of_neg β t (by norm_num), mul_zero] at this

/-- A bid above the own value never wins. -/
theorem TriangleBest.never_wins {α β : ℝ → ℝ} (h : TriangleBest α β) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hb : t < α t) : triangleWin β t (α t) = 0 :=
  le_antisymm (by nlinarith [h.nonneg ht, triangleWin_nonneg β t (α t)]) (triangleWin_nonneg _ _ _)

/-- Against a rival who never bids more than `0`, the only optimal bid is `0`, and it is optimal
only if the rival bids less than `0`. -/
theorem TriangleBest.of_nonpos {α β : ℝ → ℝ} (h : TriangleBest α β) (hβ : MeasurableOnUnit β)
    (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, β s ≤ 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    α t = 0 ∧ ∀ᵐ s, s ∈ Set.Ioo 0 (1 - t) → β s < 0 := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : t * (1 - t) ≤ (t - α t) * triangleWin β t (α t) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h3 := h t ht ε
    rw [triangleWin_of_lt ht.2 hε.le fun s hs =>
      (h0 s ⟨hs.1, hs.2.trans (by linarith [ht.1])⟩).trans_lt hε] at h3
    nlinarith [ht.1]
  have h3 := triangleWin_le hβ ht.1 ht.2 (α t)
  have h4 := triangleWin_nonneg β t (α t)
  have h5 : 0 < t * (1 - t) := mul_pos ht.1 h1
  have h6 : 0 ≤ α t := by
    by_contra hc
    rw [triangleWin_of_neg β t (not_le.1 hc), mul_zero] at h2
    linarith
  have h7 : α t ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < t - α t := by
      by_contra hc'
      nlinarith
    nlinarith
  have h8 : α t = 0 := le_antisymm h7 h6
  refine ⟨h8, ?_⟩
  rw [h8, sub_zero] at h2
  exact triangleWin_eq_one hβ ht.1 ht.2 (le_of_mul_le_mul_left h2 ht.1)

/-- No equilibrium has a strategy that never bids more than `0`. -/
theorem TriangleBest.not_nonpos {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β)
    (h0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, β s ≤ 0) : False := by
  have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, α t = 0 := fun t ht => (h.of_nonpos hβ h0 ht).1
  have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨s, hs, h2⟩ := exists_of_ae_Ioo (h.of_nonpos hβ h0 hh).2 le_rfl
    (b := 1 / 2) (by norm_num) (by norm_num)
  have h3 := (h'.of_nonpos hα (fun t ht => (h1 t ht).le)
    (t := s) ⟨hs.1, hs.2.trans (by norm_num)⟩).1
  linarith

/-- No equilibrium has a nonincreasing strategy. -/
theorem TriangleBest.not_antitone {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β)
    (ha : AntitoneOn β (Set.Ioo (0 : ℝ) 1)) : False := by
  refine h.not_nonpos h' hα hβ fun s0 hs0 => ?_
  by_contra hc
  push Not at hc
  set d := β s0
  set m := min (min s0 d) (1 / 2)
  have hm0 : 0 < m := lt_min (lt_min hs0.1 hc) (by norm_num)
  have m1 : m ≤ s0 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ 1 / 2 := min_le_right _ _
  have hs1 : m / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : d ≤ β (m / 2) := ha hs1 hs0 (by linarith)
  have h2 := triangleWin_eq_zero hα hs1.1 (hc.le.trans h1) (h'.never_wins hs1 (by linarith))
  obtain ⟨x, hx, h3⟩ := exists_of_ae_Ioo h2 le_rfl hm0 (by linarith)
  have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have h4 := triangleWin_eq_zero hβ hx.1 (hc.le.trans (h1.trans h3.le))
    (h.never_wins hx1 (by linarith [hx.2]))
  obtain ⟨r, hr, h5⟩ := exists_of_ae_Ioo h4 hs1.1.le (b := 1 / 2) (by linarith)
    (by linarith [hx.2])
  have h6 := ha hs1 ⟨hs1.1.trans hr.1, by linarith [hr.2]⟩ hr.1.le
  linarith

/-- With nondecreasing strategies nobody stays out. -/
theorem TriangleBest.nonneg_bid {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β) (ma : MonotoneOn α (Set.Ioo (0 : ℝ) 1))
    (mb : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {s0 : ℝ} (hs0 : s0 ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ β s0 := by
  by_contra hc
  push Not at hc
  have h1 := h' s0 hs0 (s0 / 2)
  rw [triangleWin_of_neg α s0 hc, mul_zero] at h1
  have h2 : triangleWin α s0 (s0 / 2) = 0 :=
    le_antisymm (by nlinarith [hs0.1]) (triangleWin_nonneg _ _ _)
  have h3 := triangleWin_eq_zero hα hs0.1 (by linarith [hs0.1]) h2
  have hx : s0 / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
  obtain ⟨x, hx', h4⟩ := exists_of_ae_Ioo h3 le_rfl (b := min (s0 / 4) (1 - s0))
    (lt_min hx.1 (by linarith [hs0.2])) (min_le_right _ _)
  have h5 : x < s0 / 4 := hx'.2.trans_le (min_le_left _ _)
  have h6 := ma ⟨hx'.1, h5.trans hx.2⟩ hx h5.le
  have h7 := triangleWin_eq_zero hβ hx.1 (by linarith [hs0.1])
    (h.never_wins hx (by linarith [hs0.1]))
  obtain ⟨s, hs, h8⟩ := exists_of_ae_Ioo h7 le_rfl (b := min s0 (1 - s0 / 4))
    (lt_min hs0.1 (by linarith [hs0.2])) (min_le_right _ _)
  have h9 : s < s0 := hs.2.trans_le (min_le_left _ _)
  have h10 := mb ⟨hs.1, h9.trans hs0.2⟩ hs0 h9.le
  linarith [hs0.1]

/-- With nondecreasing strategies, no bid of one bidder is above a bid of the other. -/
theorem TriangleBest.bid_le {α β : ℝ → ℝ} (h : TriangleBest α β) (h' : TriangleBest β α)
    (hα : MeasurableOnUnit α) (hβ : MeasurableOnUnit β) (ma : MonotoneOn α (Set.Ioo (0 : ℝ) 1))
    (mb : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {x s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : α x ≤ β s := by
  have hy : max x (1 - s) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left hx.1, max_lt hx.2 (by linarith [hs.1])⟩
  refine (ma hx hy (le_max_left _ _)).trans ?_
  have hy' : 1 - s ≤ max x (1 - s) := le_max_right _ _
  set y := max x (1 - s)
  by_contra hc
  push Not at hc
  have h0 := h.nonneg_bid h' hα hβ ma mb hs
  have hw : ∀ b, β s < b → triangleWin β y b = 1 - y := fun b hb =>
    triangleWin_of_lt hy.2 (h0.trans hb.le) fun r hr =>
      (mb ⟨hr.1, by linarith [hr.2, hy.1]⟩ hs (by linarith [hr.2])).trans_lt hb
  have h1 := h y hy ((β s + α y) / 2)
  rw [hw _ (by linarith), hw _ hc] at h1
  nlinarith [hy.2]

/-- **Problem 6.2** (Krishna, p. 103): the first-price auction in which the two private values are
uniformly distributed on `x₁ + x₂ ≤ 1` has no equilibrium in monotonic pure strategies. The
strategies of the two bidders may be different, and each may be nondecreasing or nonincreasing. -/
theorem problem_6_2 {β : Fin 2 → ℝ → ℝ}
    (hβ : ∀ i, MonotoneOn (β i) (Set.Ioo 0 1) ∨ AntitoneOn (β i) (Set.Ioo 0 1)) :
    ¬ triangleGame.IsBNEOn (fun _ => Set.Ioo 0 1) β := fun h => by
  have hm : ∀ i, MeasurableOnUnit (β i) := fun i => (hβ i).elim
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo)
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo)
  have hb : ∀ i, TriangleBest (β i) (β i.rev) := fun i t ht b => by
    have h1 := h i t ht b
    rw [triangleGame_interim β i ht.1 ht.2, triangleGame_interim β i ht.1 ht.2] at h1
    exact (div_le_div_iff_of_pos_right (by linarith [ht.2])).1 h1
  have b0 : TriangleBest (β 0) (β 1) := hb 0
  have b1 : TriangleBest (β 1) (β 0) := hb 1
  rcases hβ 0 with m0 | a0
  · rcases hβ 1 with m1 | a1
    · have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      set c := β 0 (1 / 2)
      have e1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, β 1 s = c := fun s hs =>
        le_antisymm (b1.bid_le b0 (hm 1) (hm 0) m1 m0 hs hh)
          (b0.bid_le b1 (hm 0) (hm 1) m0 m1 hh hs)
      have e0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, β 0 t = c := fun t ht =>
        le_antisymm ((b0.bid_le b1 (hm 0) (hm 1) m0 m1 ht hh).trans (e1 _ hh).le)
          ((e1 _ hh).ge.trans (b1.bid_le b0 (hm 1) (hm 0) m1 m0 hh ht))
      have c0 : 0 ≤ c := b1.nonneg_bid b0 (hm 1) (hm 0) m1 m0 hh
      have hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, triangleWin (β 1) t c = (1 - t) / 2 := fun t ht => by
        rw [triangleWin, setIntegral_congr_fun (g := fun _ => 1 / 2) measurableSet_Ioo fun s hs =>
            by
          simp only [e1 s ⟨hs.1, hs.2.trans (by linarith [ht.1])⟩, winShare_self c0]]
        have := ht.2.le
        simp [this]
        ring
      rcases lt_or_ge c 1 with c1 | c1
      · have ht : (1 + c) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h1 := b0 _ ht (c + (1 - c) / 8)
        rw [e0 _ ht, hw _ ht, triangleWin_of_lt ht.2 (by linarith) fun s hs => by
          rw [e1 s ⟨hs.1, hs.2.trans (by linarith)⟩]; linarith] at h1
        nlinarith
      · have h1 := b0.nonneg hh
        rw [e0 _ hh, hw _ hh] at h1
        norm_num at h1
        linarith
    · exact b0.not_antitone b1 (hm 0) (hm 1) a1
  · exact b1.not_antitone b0 (hm 1) (hm 0) a0

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 6.3: the bidding gap above a reserve price

Krishna, *Auction Theory*, p. 103. Two bidders with independent signals, uniform on `[0, 1]`, have
the common value `V = (X₁ + X₂) / 2` in a second-price auction with the reserve price `r`.

* `problem_6_3_a`: it is an equilibrium to bid `β(x) = x` if `x ≥ 4r / 3`, and to stay out
  otherwise. The bidder with signal `4r / 3` who wins at the price `r` learns that the rival stayed
  out, and the object is then worth `r` to him on average. So nobody bids between `r` and `4r / 3`.
* `problem_6_3_a_gap`: there is a gap in every nondecreasing symmetric equilibrium: signals below
  `4r / 3` stay out and signals above `4r / 3` bid at least `4r / 3`.
* `problem_6_3_b`: the optimal reserve price is `3 / 10`. The expected revenue is then `9 / 25`,
  compared with `1 / 3` without a reserve price.

The printed part (a) asks to show "that there is no bid"; the statement above is what is meant,
since signals above `4r / 3` do bid if `r < 3 / 4` (`problem_6_3_a_printed_false`).
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The uniform density on the unit square. -/
noncomputable def squareDens : ℝ × ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator fun _ => 1

theorem squareDens_slice {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    squareDens (t, s) = (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1) s := by
  unfold squareDens
  by_cases h : s ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod ht h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hc => h hc.2]

theorem squareDens_out {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) (s : ℝ) : squareDens (t, s) = 0 :=
  Set.indicator_of_notMem (fun hc => ht hc.1) _

theorem integral_squareDens {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) :
    ∫ s, g s * squareDens (t, s) = ∫ s in Set.Ioo 0 1, g s := by
  have e : (fun s => g s * squareDens (t, s)) = (Set.Icc (0 : ℝ) 1).indicator g := by
    funext s
    rw [squareDens_slice ht]
    by_cases h : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]

theorem squareDens_mass {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ s, squareDens (t, s) = 1 := by
  have := integral_squareDens ht fun _ => 1
  simp only [one_mul] at this
  rw [this]
  simp

theorem measurable_squareDens : Measurable squareDens :=
  measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)

theorem integrable_squareDens : Integrable squareDens :=
  (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

/-- Two independent signals, uniform on `[0, 1]`. -/
theorem squarePair : PairDensity squareDens where
  meas := measurable_squareDens
  nonneg p := Set.indicator_nonneg (fun _ _ => zero_le_one) p
  one := by
    have hi := integrable_squareDens
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    have e : ∀ t, ∫ s, squareDens (t, s) = (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1) t :=
      fun t => by
        by_cases h : t ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem h, squareDens_mass h]
        · simp only [Set.indicator_of_notMem h, squareDens_out h, integral_zero]
    simp only [e]
    rw [integral_indicator measurableSet_Icc]
    simp
  symm a b := by
    unfold squareDens
    by_cases h : (a, b) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mk_mem_prod h.2 h.1)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem fun hc => h (Set.mk_mem_prod hc.2 hc.1)]

/-- The second-price auction of Problem 6.3 with the reserve price `r`. -/
noncomputable def gapGame (r : ℝ) : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction (secondPrice (Fin 2) r) squarePair fun p => (p.1 + p.2) / 2

/-- The profit of a bidder with signal `t` from the bid `b` if the rival has the signal `s`. -/
noncomputable def gapProfit (r : ℝ) (β : ℝ → ℝ) (t b s : ℝ) : ℝ :=
  winShare (b - r) (β s - r) * ((t + s) / 2 - max r (β s))

theorem gapGame_interim (r : ℝ) (β : ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (b : ℝ) : (gapGame r).interim (fun _ => β) i t b =
      ∫ s in Set.Ioo 0 1, gapProfit r β t b s := by
  have hm := squareDens_mass ht
  refine (pairAuction_secondPrice_interim squarePair _ r _ i (by rw [hm]; exact one_pos) b).trans ?_
  simp only [hm, div_one]
  exact integral_squareDens ht _

theorem gapProfit_low {r b : ℝ} (hb : b < r) (β : ℝ → ℝ) (t s : ℝ) : gapProfit r β t b s = 0 := by
  rw [gapProfit, winShare_of_neg (by linarith), zero_mul]

theorem gapProfit_win {r b s : ℝ} {β : ℝ → ℝ} (hb : r ≤ b) (h : β s < b) (t : ℝ) :
    gapProfit r β t b s = (t + s) / 2 - max r (β s) := by
  rw [gapProfit, winShare_of_lt (by linarith) (by linarith), one_mul]

theorem gapProfit_tie {r s : ℝ} {β : ℝ → ℝ} {b : ℝ} (hb : r ≤ b) (h : β s = b) (t : ℝ) :
    gapProfit r β t b s = ((t + s) / 2 - b) / 2 := by
  rw [gapProfit, h, winShare_self (by linarith), max_eq_right hb]
  ring

theorem gapProfit_lose {r b s : ℝ} {β : ℝ → ℝ} (h : b < β s) (t : ℝ) :
    gapProfit r β t b s = 0 := by
  rw [gapProfit, winShare_of_gt (by linarith), zero_mul]

theorem integrable_gapProfit {β : ℝ → ℝ} (h : MeasurableOnUnit β) (r t b : ℝ) :
    IntegrableOn (gapProfit r β t b) (Set.Ioo 0 1) := by
  have hm : AEMeasurable (gapProfit r β t b) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ((measurable_winShare (b - r)).comp_aemeasurable (h.sub_const r)).mul ?_
    exact ((measurable_const.add measurable_id).div_const 2).aemeasurable.sub
      (aemeasurable_const.max h)
  refine Integrable.mono' (g := fun _ => |t| + 1 + |r| + |b|) (integrable_const _)
    hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_))
  have h0 : 0 ≤ |t| + 1 + |r| + |b| := by positivity
  rcases lt_or_ge b (β s) with h1 | h1
  · rw [gapProfit_lose h1, norm_zero]; exact h0
  · obtain ⟨w0, w1⟩ := winShare_mem (b - r) (β s - r)
    rw [gapProfit, norm_mul, Real.norm_of_nonneg w0]
    have h2 : |(t + s) / 2 - max r (β s)| ≤ |t| + 1 + |r| + |b| := by
      have a1 := le_max_left r (β s)
      have a2 : max r (β s) ≤ max r b := max_le_max le_rfl h1
      have a3 : max r b ≤ |r| + |b| := max_le (by linarith [le_abs_self r, abs_nonneg b])
        (by linarith [le_abs_self b, abs_nonneg r])
      rw [abs_le]
      constructor
      · linarith [neg_abs_le t, hs.1, abs_nonneg t]
      · linarith [le_abs_self t, hs.2, neg_abs_le r, abs_nonneg t, abs_nonneg b]
    calc _ ≤ 1 * |(t + s) / 2 - max r (β s)| := mul_le_mul_of_nonneg_right w1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2

open Classical in
/-- The strategy `β(x) = x` for `x ≥ 4r / 3`, and no participation (a bid below `r`) for `x < 4r /
3`.
-/
noncomputable def gapBid (r x : ℝ) : ℝ := if 4 * r / 3 ≤ x then x else r - 1

theorem gapBid_of_le {r x : ℝ} (h : 4 * r / 3 ≤ x) : gapBid r x = x := by
  simp only [gapBid, h, ↓reduceIte]

theorem gapBid_of_lt {r x : ℝ} (h : x < 4 * r / 3) : gapBid r x = r - 1 := by
  simp only [gapBid, not_le.2 h, ↓reduceIte]

theorem measurable_gapBid (r : ℝ) : Measurable (gapBid r) :=
  Measurable.ite measurableSet_Ici measurable_id measurable_const

/-- The value of the object, net of the price `r`, on the event that the rival's signal is below
`p`. -/
theorem integral_net_value (t r : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ s in Set.Ioo 0 p, ((t + s) / 2 - r) = p * (t / 2 + p / 4 - r) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp]
  have e : ∀ s : ℝ, (t + s) / 2 - r = (1 / 2) * s + (t / 2 - r) := fun s => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (by simp), intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

theorem integrable_net_value (t r p : ℝ) :
    IntegrableOn (fun s : ℝ => (t + s) / 2 - r) (Set.Ioo 0 p) :=
  ((by fun_prop : Continuous fun s : ℝ => (t + s) / 2 - r).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self

/-- The integral over `(0, 1)` of a function that vanishes outside `(0, p)`. -/
theorem setIntegral_lower {g : ℝ → ℝ} {p : ℝ} (hp : p ≤ 1) :
    ∫ s in Set.Ioo 0 1, (Set.Ioo 0 p).indicator g s = ∫ s in Set.Ioo 0 p, g s := by
  rw [setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right hp)]

theorem gapGame_equilibrium {r : ℝ} (hr : 0 ≤ r) :
    (gapGame r).IsBNEOn (fun _ => Set.Icc 0 1) fun _ => gapBid r := by
  intro i t ht b
  simp only at ht
  rw [gapGame_interim r _ i ht, gapGame_interim r _ i ht]
  change _ ≤ ∫ s in Set.Ioo 0 1, gapProfit r (gapBid r) t (gapBid r t) s
  have hi := fun b => integrable_gapProfit (measurable_gapBid r).aemeasurable r t b
  have key : ∀ b, r ≤ b → ∀ s, gapProfit r (gapBid r) t b s ≤
      if 4 * r / 3 ≤ s then max 0 ((t - s) / 2) else (t + s) / 2 - r := fun b hb s => by
    by_cases h : 4 * r / 3 ≤ s
    · simp only [h, ↓reduceIte]
      obtain ⟨w0, w1⟩ := winShare_mem (b - r) (gapBid r s - r)
      rw [gapProfit, gapBid_of_le h, max_eq_right (by linarith : r ≤ s)] at *
      rw [show (t + s) / 2 - s = (t - s) / 2 by ring]
      rcases le_total 0 ((t - s) / 2) with h1 | h1
      · exact (mul_le_of_le_one_left h1 w1).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos w0 h1).trans (le_max_left _ _)
    · simp only [h, ↓reduceIte]
      rw [gapProfit_win hb (by rw [gapBid_of_lt (not_le.1 h)]; linarith),
        gapBid_of_lt (not_le.1 h), max_eq_left (by linarith)]
  rcases le_or_gt (4 * r / 3) t with h | h
  · rw [gapBid_of_le h]
    have e : ∀ s, gapProfit r (gapBid r) t t s =
        if 4 * r / 3 ≤ s then max 0 ((t - s) / 2) else (t + s) / 2 - r := fun s => by
      by_cases h1 : 4 * r / 3 ≤ s
      · simp only [h1, ↓reduceIte]
        have h2 := gapBid_of_le h1
        rcases lt_trichotomy s t with h3 | h3 | h3
        · rw [gapProfit_win (by linarith) (by rw [h2]; exact h3), h2, max_eq_right (by linarith),
            max_eq_right (by linarith)]
          ring
        · rw [gapProfit_tie (by linarith) (by rw [h2]; exact h3), h3]
          simp
        · rw [gapProfit_lose (by rw [h2]; exact h3), max_eq_left (by linarith)]
      · simp only [h1, ↓reduceIte]
        rw [gapProfit_win (by linarith) (by rw [gapBid_of_lt (not_le.1 h1)]; linarith),
          gapBid_of_lt (not_le.1 h1), max_eq_left (by linarith)]
    rcases lt_or_ge b r with hb | hb
    · simp only [gapProfit_low hb, integral_zero]
      have h2 : ∫ s in Set.Ioo 0 1, (Set.Ioo 0 (4 * r / 3)).indicator (fun s => (t + s) / 2 - r) s ≤
          ∫ s in Set.Ioo 0 1, gapProfit r (gapBid r) t t s := by
        refine setIntegral_mono_on
          ((integrable_net_value t r _).integrable_indicator measurableSet_Ioo).integrableOn (hi t)
          measurableSet_Ioo fun s hs => ?_
        rw [e]
        by_cases h1 : 4 * r / 3 ≤ s
        · rw [Set.indicator_of_notMem fun hc => absurd hc.2 (not_lt.2 h1)]
          simp only [h1, ↓reduceIte]
          exact le_max_left _ _
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 (4 * r / 3) from ⟨hs.1, not_le.1 h1⟩)]
          simp only [h1, ↓reduceIte, le_refl]
      refine le_trans ?_ h2
      rw [setIntegral_lower (h.trans ht.2), integral_net_value t r (by linarith)]
      exact mul_nonneg (by linarith) (by linarith)
    · refine setIntegral_mono_on (hi b) (hi t) measurableSet_Ioo fun s _ => ?_
      rw [e]
      exact key b hb s
  · have h0 : ∀ s, gapProfit r (gapBid r) t (gapBid r t) s = 0 :=
      fun s =>
      gapProfit_low (by rw [gapBid_of_lt h]; linarith) _ _ s
    simp only [h0, integral_zero]
    rcases lt_or_ge b r with hb | hb
    · simp only [gapProfit_low hb, integral_zero, le_refl]
    · set p := min (4 * r / 3) 1
      have h2 : ∫ s in Set.Ioo 0 1, gapProfit r (gapBid r) t b s ≤
          ∫ s in Set.Ioo 0 1, (Set.Ioo 0 p).indicator (fun s => (t + s) / 2 - r) s := by
        refine setIntegral_mono_on (hi b)
          ((integrable_net_value t r _).integrable_indicator measurableSet_Ioo).integrableOn
          measurableSet_Ioo fun s hs => (key b hb s).trans ?_
        by_cases h1 : 4 * r / 3 ≤ s
        · rw [Set.indicator_of_notMem fun hc =>
            absurd (hc.2.trans_le (min_le_left _ _)) (not_lt.2 h1)]
          simp only [h1, ↓reduceIte]
          exact max_le le_rfl (by linarith)
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 p from ⟨hs.1, lt_min (not_le.1 h1) hs.2⟩)]
          simp only [h1, ↓reduceIte, le_refl]
      refine h2.trans ?_
      have p0 : 0 ≤ p := le_min (by linarith) zero_le_one
      have p1 : p ≤ 4 * r / 3 := min_le_left _ _
      rw [setIntegral_lower (min_le_right _ _), integral_net_value t r p0]
      exact mul_nonpos_of_nonneg_of_nonpos p0 (by linarith)

/-- **Problem 6.3 (a)** (Krishna, p. 103). In the second-price auction with the reserve price
`r ≥ 0` it is a symmetric equilibrium to bid `x` with a signal `x ≥ 4r / 3` and to stay out with a
lower signal. The signal `4r / 3` is indifferent. If `r > 0`, no bid lies between the reserve price
and `4r / 3`, although a win at the price `r` is possible. -/
theorem problem_6_3_a {r : ℝ} (hr : 0 ≤ r) :
    (gapGame r).IsBNEOn (fun _ => Set.Icc 0 1) (fun _ => gapBid r) ∧
      (∀ x, 4 * r / 3 ≤ x → gapBid r x = x) ∧ (∀ x, x < 4 * r / 3 → gapBid r x < r) ∧
      ∀ x, gapBid r x ∉ Set.Ico r (4 * r / 3) := by
  refine ⟨gapGame_equilibrium hr, fun x h => gapBid_of_le h, fun x h => ?_, fun x hx => ?_⟩
  · rw [gapBid_of_lt h]; linarith
  · rcases le_or_gt (4 * r / 3) x with h | h
    · rw [gapBid_of_le h] at hx; exact absurd hx.2 (not_lt.2 h)
    · rw [gapBid_of_lt h] at hx; linarith [hx.1]

/-- The printed part (a), "show that there is no bid", is not meant literally: with a reserve price
`r < 3 / 4` the signals above `4r / 3` bid more than `r` in the equilibrium. -/
theorem problem_6_3_a_printed_false {r : ℝ} (h0 : 0 < r) (h1 : r < 3 / 4) :
    (gapGame r).IsBNEOn (fun _ => Set.Icc 0 1) (fun _ => gapBid r) ∧
      ∀ x ∈ Set.Icc (4 * r / 3) 1, r < gapBid r x ∧ (4 * r / 3) < 1 := by
  refine ⟨gapGame_equilibrium h0.le, fun x hx => ⟨?_, by linarith⟩⟩
  rw [gapBid_of_le hx.1]; linarith [hx.1]

/-! ### The gap in every nondecreasing equilibrium -/

/-- A set of signals below `c` that contains with a signal all lower ones is an interval. -/
theorem exists_interval_of_lower {D : Set ℝ} {c : ℝ} (hc : 0 ≤ c) (hD : D ⊆ Set.Ioc 0 c)
    (hl : ∀ s ∈ D, ∀ s', 0 < s' → s' ≤ s → s' ∈ D) :
    ∃ p ∈ Set.Icc 0 c, Set.Ioo 0 p ⊆ D ∧ D ⊆ Set.Ioc 0 p := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ⟨le_rfl, hc⟩, by simp, Set.empty_subset _⟩
  have hb : BddAbove D := ⟨c, fun s hs => (hD hs).2⟩
  refine ⟨sSup D, ⟨?_, csSup_le hne fun s hs => (hD hs).2⟩, fun s hs => ?_, fun s hs =>
    ⟨(hD hs).1, le_csSup hb hs⟩⟩
  · obtain ⟨s, hs⟩ := hne
    exact (hD hs).1.le.trans (le_csSup hb hs)
  · obtain ⟨s', hs', h⟩ := exists_lt_of_lt_csSup hne hs.2
    exact hl s' hs' s hs.1 h.le

/-- `β` is optimal in the auction of Problem 6.3 against a rival who also follows `β`, at all
signals in `(0, 1)`. -/
def GapBest (r : ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ b, ∫ s in Set.Ioo 0 1, gapProfit r β t b s ≤
    ∫ s in Set.Ioo 0 1, gapProfit r β t (β t) s

theorem GapBest.nonneg {r : ℝ} {β : ℝ → ℝ} (h : GapBest r β) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ ∫ s in Set.Ioo 0 1, gapProfit r β t (β t) s := by
  have := h t ht (r - 1)
  simpa only [gapProfit_low (show r - 1 < r by linarith), integral_zero] using this

/-- Ties are never profitable: otherwise a slightly higher bid would win them all. -/
theorem GapBest.tie {r : ℝ} {β : ℝ → ℝ} (h : GapBest r β) (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : r ≤ β t) :
    ∫ s in Set.Ioo 0 1, (β ⁻¹' {β t}).indicator (fun s => (t + s) / 2 - β t) s ≤ 0 := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  set c := β t
  by_contra hc
  push Not at hc
  obtain ⟨s', hs', h1, h2⟩ : ∃ s' ∈ Set.Ioo (0 : ℝ) 1, β s' = c ∧ c < (t + s') / 2 := by
    by_contra hn
    push Not at hn
    refine absurd hc (not_lt.2 (setIntegral_nonpos measurableSet_Ioo fun s hs => ?_))
    by_cases h3 : s ∈ β ⁻¹' {c}
    · rw [Set.indicator_of_mem h3]
      exact sub_nonpos.2 (hn s hs h3)
    · rw [Set.indicator_of_notMem h3]
  set b := (c + (t + s') / 2) / 2
  have hcb : c < b := by simp only [b]; linarith
  have hbs : b < (t + s') / 2 := by simp only [b]; linarith
  have hic := integrable_gapProfit hm r t c
  have hib := integrable_gapProfit hm r t b
  have hie : IntegrableOn (fun s => (β ⁻¹' {c}).indicator (fun s => (t + s) / 2 - c) s)
      (Set.Ioo 0 1) := by
    refine not_imp_comm.1 integral_undef (ne_of_gt hc)
  have h4 : ∫ s in Set.Ioo 0 1, (gapProfit r β t c s +
      1 / 2 * (β ⁻¹' {c}).indicator (fun s => (t + s) / 2 - c) s) ≤
        ∫ s in Set.Ioo 0 1, gapProfit r β t b s := by
    refine setIntegral_mono_on (hic.add (hie.const_mul _)) hib measurableSet_Ioo fun s hs => ?_
    rcases lt_trichotomy (β s) c with h5 | h5 | h5
    · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne), gapProfit_win hr h5,
        gapProfit_win (hr.trans hcb.le) (h5.trans hcb), mul_zero, add_zero]
    · rw [Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5), gapProfit_tie hr h5,
        gapProfit_win (hr.trans hcb.le) (h5 ▸ hcb), h5, max_eq_right hr]
      linarith
    · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne'), gapProfit_lose h5, mul_zero,
        add_zero]
      rcases lt_or_ge b (β s) with h6 | h6
      · rw [gapProfit_lose h6]
      · have h7 : s' ≤ s := by
          by_contra h8
          have := hβ hs hs' (not_le.1 h8).le
          linarith
        rw [gapProfit, max_eq_right (hr.trans h5.le)]
        exact mul_nonneg (winShare_mem _ _).1 (by linarith)
  rw [integral_add hic (hie.const_mul _), integral_const_mul] at h4
  linarith [h t ht b]

/-- In a nondecreasing symmetric equilibrium only signals of at least `4r / 3` take part. -/
theorem GapBest.participate {r : ℝ} {β : ℝ → ℝ} (h : GapBest r β)
    (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : r ≤ β t) :
    4 * r / 3 ≤ t := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  by_contra hc
  push Not at hc
  set c := β t
  set D : Set ℝ := {s | s ∈ Set.Ioo (0 : ℝ) 1 ∧ β s < c}
  have hDt : D ⊆ Set.Ioc 0 t := fun s hs => ⟨hs.1.1, by
    by_contra h1
    have := hβ ht hs.1 (not_le.1 h1).le
    exact absurd hs.2 (not_lt.2 this)⟩
  obtain ⟨p, hp, p1, p2⟩ := exists_interval_of_lower ht.1.le hDt fun s hs s' h0 h1 =>
    ⟨⟨h0, h1.trans_lt hs.1.2⟩, (hβ ⟨h0, h1.trans_lt hs.1.2⟩ hs.1 h1).trans_lt hs.2⟩
  have hie : ∀ x, IntegrableOn (fun s => (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s)
      (Set.Ioo 0 1) := fun x => by
    have hae : AEMeasurable (fun s => (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have e : (fun s => (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s) =
          fun s => ((x + s) / 2 - c) * ({c} : Set ℝ).indicator (fun _ => 1) (β s) := by
        funext s
        by_cases h1 : β s = c
        · rw [Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h1),
            Set.indicator_of_mem (show β s ∈ ({c} : Set ℝ) from h1), mul_one]
        · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h1),
            Set.indicator_of_notMem (show β s ∉ ({c} : Set ℝ) from h1), mul_zero]
      rw [e]
      exact (by fun_prop : Measurable fun s : ℝ => (x + s) / 2 - c).aemeasurable.mul
        ((measurable_const.indicator (measurableSet_singleton c)).comp_aemeasurable hm)
    refine Integrable.mono' (g := fun _ => |x| + 1 + |c|) (integrable_const _)
      hae.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_))
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, hs.1, hs.2, neg_abs_le c, le_abs_self c,
      abs_nonneg x]
  have hU : ∀ x ∈ Set.Ioo (0 : ℝ) 1, β x = c →
      0 ≤ p * (x / 2 + p / 4 - r) + 1 / 2 * ∫ s in Set.Ioo 0 1,
        (β ⁻¹' {c}).indicator (fun s => (x + s) / 2 - c) s := fun x hx hxc => by
    have h1 := h.nonneg hx
    rw [hxc] at h1
    refine h1.trans ?_
    rw [← integral_net_value x r hp.1, ← setIntegral_lower (hp.2.trans ht.2.le),
      ← integral_const_mul, ← integral_add
        ((integrable_net_value x r p).integrable_indicator measurableSet_Ioo).integrableOn
        ((hie x).const_mul _)]
    refine setIntegral_mono_ae_restrict (integrable_gapProfit hm r x c)
      (((integrable_net_value x r p).integrable_indicator measurableSet_Ioo).integrableOn.add
        ((hie x).const_mul _)) ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) p)]
      with s hsp hs
    rcases lt_trichotomy (β s) c with h5 | h5 | h5
    · have h6 := p2 ⟨hs, h5⟩
      rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 p from ⟨h6.1, lt_of_le_of_ne h6.2 hsp⟩),
        Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne), gapProfit_win hr h5]
      linarith [le_max_left r (β s)]
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioo 0 p from fun h7 => (p1 h7).2.ne h5),
        Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5), gapProfit_tie hr h5]
      linarith
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioo 0 p from fun h7 => (p1 h7).2.not_gt h5),
        Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5.ne'), gapProfit_lose h5]
      simp
  have hT := h.tie hβ ht hr
  have hU1 := hU t ht rfl
  rcases hp.1.eq_or_lt with h0 | h0
  · have hall : ∀ s ∈ Set.Ioc 0 t, β s = c := fun s hs => by
      have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt ht.2⟩
      refine le_antisymm (hβ hs1 ht hs.2) (not_lt.1 fun h1 => ?_)
      have := p2 ⟨hs1, h1⟩
      rw [← h0] at this
      exact absurd this.1 (not_lt.2 this.2)
    have ht2 : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, ht.1]⟩
    have hU2 := hU (t / 2) ht2 (hall _ ⟨ht2.1, by linarith [ht.1]⟩)
    have h3 : ∫ s in Set.Ioo 0 1, ((β ⁻¹' {c}).indicator (fun s => (t / 2 + s) / 2 - c) s +
        (Set.Ioo 0 t).indicator (fun _ => t / 4) s) ≤
        ∫ s in Set.Ioo 0 1, (β ⁻¹' {c}).indicator (fun s => (t + s) / 2 - c) s := by
      refine setIntegral_mono_on ((hie _).add
        ((integrable_const _).indicator measurableSet_Ioo)) (hie t) measurableSet_Ioo
        fun s hs => ?_
      by_cases h5 : β s = c
      · rw [Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5),
          Set.indicator_of_mem (show s ∈ β ⁻¹' {c} from h5)]
        have : (Set.Ioo 0 t).indicator (fun _ => t / 4) s ≤ t / 4 :=
          Set.indicator_le_self' (fun _ _ => by linarith [ht.1]) s
        linarith
      · rw [Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5),
          Set.indicator_of_notMem (show s ∉ β ⁻¹' {c} from h5),
          Set.indicator_of_notMem fun h6 => h5 (hall s ⟨h6.1, h6.2.le⟩), add_zero]
    rw [integral_add (hie _) ((integrable_const _).indicator measurableSet_Ioo),
      setIntegral_lower ht.2.le] at h3
    have h4 : ∫ s in Set.Ioo 0 t, t / 4 = t * (t / 4) := by simp [ht.1.le]
    rw [h4] at h3
    rw [← h0] at hU2
    nlinarith [ht.1]
  · have h1 : p * (t / 2 + p / 4 - r) < 0 := mul_neg_of_pos_of_neg h0 (by linarith [hp.2])
    linarith

/-- In a nondecreasing symmetric equilibrium all signals above `4r / 3` take part. -/
theorem GapBest.stay_in {r : ℝ} (r0 : 0 ≤ r) {β : ℝ → ℝ} (h : GapBest r β)
    (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : 4 * r / 3 < t) : r ≤ β t := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  by_contra hc
  push Not at hc
  have h2 := h t ht r
  simp only [gapProfit_low hc, integral_zero] at h2
  have h3 : ∫ s in Set.Ioo 0 1, (Set.Ioo 0 t).indicator (fun s => (t + s) / 2 - r) s ≤
      ∫ s in Set.Ioo 0 1, gapProfit r β t r s := by
    refine setIntegral_mono_on
      ((integrable_net_value t r _).integrable_indicator measurableSet_Ioo).integrableOn
      (integrable_gapProfit hm r t r) measurableSet_Ioo fun s hs => ?_
    by_cases h4 : s < t
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 t from ⟨hs.1, h4⟩)]
      have h5 := (hβ hs ht h4.le).trans_lt hc
      rw [gapProfit_win le_rfl h5, max_eq_left h5.le]
    · rw [Set.indicator_of_notMem fun h5 => h4 h5.2]
      rcases lt_trichotomy (β s) r with h5 | h5 | h5
      · rw [gapProfit_win le_rfl h5, max_eq_left h5.le]; linarith
      · rw [gapProfit_tie le_rfl h5]; linarith
      · rw [gapProfit_lose h5]
  rw [setIntegral_lower ht.2.le, integral_net_value t r ht.1.le] at h3
  have : 0 < t * (t / 2 + t / 4 - r) := mul_pos ht.1 (by linarith)
  linarith

/-- In a nondecreasing symmetric equilibrium signals above `4r / 3` bid at least `4r / 3`. -/
theorem GapBest.above_gap {r : ℝ} (r0 : 0 ≤ r) {β : ℝ → ℝ} (h : GapBest r β)
    (hβ : MonotoneOn β (Set.Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : 4 * r / 3 < t) : 4 * r / 3 ≤ β t := by
  have hm : MeasurableOnUnit β := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hβ
  by_contra hc
  push Not at hc
  set z := 4 * r / 3 with hz
  have hz0 : r ≤ z := by linarith
  have ht' : (z + t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set t' := (z + t) / 2 with ht'e
  have h2 : r ≤ β t' := h.stay_in r0 hβ ht' (by linarith)
  have h3 : β t' ≤ β t := hβ ht' ht (by linarith)
  set b := (β t + z) / 2 with hb
  have h4 : ∫ s in Set.Ioo 0 1, (gapProfit r β t' (β t') s +
      (Set.Ioo t' t).indicator (fun _ => (z - b) / 2) s) ≤
        ∫ s in Set.Ioo 0 1, gapProfit r β t' b s := by
    refine setIntegral_mono_on ((integrable_gapProfit hm r t' _).add
      ((integrable_const _).indicator measurableSet_Ioo)) (integrable_gapProfit hm r t' b)
      measurableSet_Ioo fun s hs => ?_
    have hrb : r ≤ b := by linarith
    have hind : (Set.Ioo t' t).indicator (fun _ => (z - b) / 2) s ≤ (z - b) / 2 :=
      Set.indicator_le_self' (fun _ _ => by linarith) s
    rcases lt_or_ge (β s) (β t') with h5 | h5
    · rw [Set.indicator_of_notMem fun h6 => absurd (hβ ht' hs h6.1.le) (not_le.2 h5), add_zero,
        gapProfit_win h2 h5, gapProfit_win hrb (by linarith)]
    · have h6 : z ≤ s := h.participate hβ hs (h2.trans h5)
      rcases lt_trichotomy (β s) b with h7 | h7 | h7
      · rw [gapProfit_win hrb h7, max_eq_right (h2.trans h5)]
        rcases h5.eq_or_lt with h8 | h8
        · rw [gapProfit_tie h2 h8.symm]; linarith
        · rw [gapProfit_lose h8]; linarith
      · rw [gapProfit_tie hrb h7, gapProfit_lose (by linarith)]
        linarith
      · rw [gapProfit_lose h7, gapProfit_lose (by linarith), Set.indicator_of_notMem fun h8 =>
          absurd (hβ hs ht h8.2.le) (by linarith), add_zero]
  rw [integral_add (integrable_gapProfit hm r t' _)
    ((integrable_const _).indicator measurableSet_Ioo), setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo ht'.1.le ht.2.le)] at h4
  have h5 : ∫ s in Set.Ioo t' t, (z - b) / 2 = (t - t') * ((z - b) / 2) := by
    simp [show t' ≤ t by linarith]
  rw [h5] at h4
  have h6 := h t' ht' b
  have h7 : 0 < (t - t') * ((z - b) / 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- **Problem 6.3 (a), the gap in every equilibrium** (Krishna, p. 103). Let `β` be any
nondecreasing symmetric equilibrium with the reserve price `r ≥ 0`. Signals below `4r / 3` do not
take part, and signals above `4r / 3` bid at least `4r / 3`. So nobody, except perhaps the single
signal `4r / 3`, bids in `[r, 4r / 3)`. -/
theorem problem_6_3_a_gap {r : ℝ} (hr : 0 ≤ r) {β : ℝ → ℝ} (hβ : MonotoneOn β (Set.Ioo 0 1))
    (hE : (gapGame r).IsBNEOn (fun _ => Set.Ioo 0 1) fun _ => β) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t < 4 * r / 3 → β t < r) ∧ (4 * r / 3 < t → 4 * r / 3 ≤ β t) := by
  have h : GapBest r β := fun t ht b => by
    have h1 := hE 0 t ht b
    rwa [gapGame_interim r β 0 (Set.Ioo_subset_Icc_self ht),
      gapGame_interim r β 0 (Set.Ioo_subset_Icc_self ht)] at h1
  refine fun t ht => ⟨fun h1 => ?_, h.above_gap hr hβ ht⟩
  by_contra hc
  exact absurd (h.participate hβ ht (not_lt.1 hc)) (not_le.2 h1)

/-! ### The optimal reserve price -/

/-- The expected revenue in the equilibrium of Problem 6.3 (a). -/
noncomputable def gapRevenue (r : ℝ) : ℝ :=
  ∫ x, (secondPrice (Fin 2) r).revenueAt (fun j => gapBid r (x j)) ∂(gapGame r).prior

/-- `E[R] = 1/3 + s² / 2 - 5 s³ / 6`, where `s = 4r / 3` is the lowest signal that takes part. -/
theorem gapRevenue_eq {r : ℝ} (hr : 0 ≤ r) (h1 : 4 * r / 3 ≤ 1) :
    gapRevenue r = 1 / 3 + (4 * r / 3) ^ 2 / 2 - 5 * (4 * r / 3) ^ 3 / 6 := by
  set z := 4 * r / 3 with hz
  set R : ℝ × ℝ → ℝ := fun p =>
    if r ≤ max (gapBid r p.1) (gapBid r p.2) then max r (min (gapBid r p.1) (gapBid r p.2)) else 0
  have e : gapRevenue r = ∫ p, R p * squareDens p := by
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
      (pairAuction_prior (secondPrice (Fin 2) r) squarePair (fun p => (p.1 + p.2) / 2) R)
    simp only [R]
    rw [secondPrice_revenueAt_reserve, (orderStat_pair _).1, (orderStat_pair _).2]
  have hRm : Measurable R := by
    have a1 : Measurable fun p : ℝ × ℝ => gapBid r p.1 := (measurable_gapBid r).comp measurable_fst
    have a2 : Measurable fun p : ℝ × ℝ => gapBid r p.2 := (measurable_gapBid r).comp measurable_snd
    exact Measurable.ite (measurableSet_le measurable_const (a1.max a2))
      (measurable_const.max (a1.min a2)) measurable_const
  have hb1 : ∀ x ≤ (1 : ℝ), gapBid r x ≤ 1 := fun x hx => by
    unfold gapBid
    split_ifs
    · exact hx
    · linarith
  have hi : Integrable fun p => R p * squareDens p := by
    refine integrable_squareDens.mono (hRm.mul measurable_squareDens).aestronglyMeasurable
      (.of_forall fun p => ?_)
    by_cases h : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      simp only [R]
      split_ifs
      · rw [Real.norm_of_nonneg (hr.trans (le_max_left _ _))]
        exact max_le (by linarith) ((min_le_left _ _).trans (hb1 _ h.1.2))
      · simp
    · rw [show squareDens p = 0 from Set.indicator_of_notMem h _, mul_zero]
  rw [e, integral_triangle hi fun a b => by
    rw [squarePair.symm a b]; simp only [R, max_comm, min_comm]]
  have hin : ∀ x, ∫ y in Set.Iio x, R (x, y) * squareDens (x, y) =
      (Set.Icc z 1).indicator (fun x => r * z + (x ^ 2 - z ^ 2) / 2) x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have h2 : ∫ y in Set.Iio x, R (x, y) * squareDens (x, y) = ∫ y in Set.Ioo 0 x, R (x, y) := by
        rw [← integral_indicator measurableSet_Iio, ← integral_Ico_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ico]
        refine integral_congr_ae (.of_forall fun y => ?_)
        by_cases hy : y < x
        · rw [Set.indicator_of_mem (show y ∈ Set.Iio x from hy), squareDens_slice hx]
          by_cases hy0 : 0 ≤ y
          · rw [Set.indicator_of_mem (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy0, hy.le.trans hx.2⟩),
              Set.indicator_of_mem (show y ∈ Set.Ico 0 x from ⟨hy0, hy⟩), mul_one]
          · rw [Set.indicator_of_notMem (show y ∉ Set.Icc (0 : ℝ) 1 from fun h => hy0 h.1),
              Set.indicator_of_notMem (show y ∉ Set.Ico 0 x from fun h => hy0 h.1), mul_zero]
        · rw [Set.indicator_of_notMem (show y ∉ Set.Iio x from hy),
            Set.indicator_of_notMem (show y ∉ Set.Ico 0 x from fun h => hy h.2)]
      rw [h2]
      by_cases hzx : z ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Icc z 1 from ⟨hzx, hx.2⟩)]
        have h3 : ∀ y ∈ Set.Ioo 0 x, R (x, y) = if z ≤ y then y else r := fun y hy => by
          simp only [R]
          rw [gapBid_of_le hzx]
          by_cases h4 : z ≤ y
          · rw [gapBid_of_le h4]
            simp only [h4, ↓reduceIte]
            rw [max_eq_left hy.2.le, min_eq_right hy.2.le]
            simp only [show r ≤ x by linarith, ↓reduceIte]
            exact max_eq_right (by linarith)
          · rw [gapBid_of_lt (not_le.1 h4)]
            simp only [h4, ↓reduceIte, show r ≤ max x (r - 1) from
              (show r ≤ x by linarith).trans (le_max_left _ _)]
            exact max_eq_left ((min_le_right _ _).trans (by linarith))
        have hc1 : IntervalIntegrable (fun y => if z ≤ y then y else r) volume 0 z := by
          refine (intervalIntegrable_const (c := r)).congr_ae ?_
          refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)]
            with y hy hy'
          rw [Set.uIoc_of_le (by linarith)] at hy'
          simp only [not_le.2 (lt_of_le_of_ne hy'.2 hy), ↓reduceIte]
        have hc2 : IntervalIntegrable (fun y => if z ≤ y then y else r) volume z x := by
          refine (intervalIntegral.intervalIntegrable_id).congr fun y hy => ?_
          rw [Set.uIoc_of_le hzx] at hy
          simp only [hy.1.le, ↓reduceIte]
        rw [setIntegral_congr_fun measurableSet_Ioo h3, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hx.1,
          ← intervalIntegral.integral_add_adjacent_intervals hc1 hc2]
        have i1 : ∫ y in (0 : ℝ)..z, (if z ≤ y then y else r) = ∫ y in (0 : ℝ)..z, r := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)]
            with y hy hy'
          rw [Set.uIoc_of_le (by linarith)] at hy'
          simp only [not_le.2 (lt_of_le_of_ne hy'.2 hy), ↓reduceIte]
        have i2 : ∫ y in z..x, (if z ≤ y then y else r) = ∫ y in z..x, y := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le hzx] at hy
          simp only [hy.1, ↓reduceIte]
        rw [i1, i2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · rw [Set.indicator_of_notMem (show x ∉ Set.Icc z 1 from fun h => hzx h.1)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
        simp only [R]
        rw [gapBid_of_lt (not_le.1 hzx), gapBid_of_lt (hy.2.trans (not_le.1 hzx)), max_self]
        simp only [show ¬ r ≤ r - 1 by linarith, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Icc z 1 from
        fun h => hx ⟨by linarith [h.1], h.2⟩)]
      simp only [squareDens_out hx, mul_zero, integral_zero]
  simp only [hin]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h1]
  have e2 : ∀ x : ℝ, r * z + (x ^ 2 - z ^ 2) / 2 = 1 / 2 * x ^ 2 + (r * z - z ^ 2 / 2) :=
    fun x => by ring
  simp only [e2]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul, show r = 3 * z / 4 by linarith]
  norm_num
  ring

/-- With a reserve price of at least `3 / 4` nobody bids, and the revenue is zero. -/
theorem gapRevenue_high {r : ℝ} (h1 : 1 < 4 * r / 3) : gapRevenue r = 0 := by
  have h : ∀ᵐ x ∂(gapGame r).prior, ∀ j, x j ≤ 1 := by
    refine (ae_withDensity_iff ((measurable_squareDens.comp
      measurable_pairOf).ennreal_ofReal)).2 (.of_forall fun x hx => ?_)
    have h2 : (x 0, x 1) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      by_contra hc
      exact hx (by simp only [Function.comp, squareDens, Set.indicator_of_notMem hc,
        ENNReal.ofReal_zero])
    intro j
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · exact h2.1.2
    · exact h2.2.2
  refine integral_eq_zero_of_ae (h.mono fun x hx => ?_)
  simp only [Pi.zero_apply]
  rw [secondPrice_revenueAt_reserve, (orderStat_pair _).1, gapBid_of_lt ((hx 0).trans_lt h1),
    gapBid_of_lt ((hx 1).trans_lt h1), max_self]
  simp only [show ¬ r ≤ r - 1 by linarith, ↓reduceIte]

/-- **Problem 6.3 (b)** (Krishna, p. 103): the optimal reserve price is `r* = 3 / 10`, at which
signals above `2 / 5` take part. The expected revenue is `9 / 25` at `r*`, `1 / 3` without a reserve
price, and less than `9 / 25` at every other `r ≥ 0`. -/
theorem problem_6_3_b :
    gapRevenue (3 / 10) = 9 / 25 ∧ gapRevenue 0 = 1 / 3 ∧
      ∀ r, 0 ≤ r → r ≠ 3 / 10 → gapRevenue r < gapRevenue (3 / 10) := by
  have h1 : gapRevenue (3 / 10) = 9 / 25 := by
    rw [gapRevenue_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨h1, by rw [gapRevenue_eq le_rfl (by norm_num)]; norm_num, fun r hr hne => ?_⟩
  rw [h1]
  rcases le_or_gt (4 * r / 3) 1 with h | h
  · rw [gapRevenue_eq hr h]
    set z := 4 * r / 3 with hz
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z - 2 / 5 ≠ 0 := fun h2 => hne (by linarith)
    have : 9 / 25 - (1 / 3 + z ^ 2 / 2 - 5 * z ^ 3 / 6) =
        5 / 6 * ((z - 2 / 5) ^ 2 * (z + 1 / 5)) := by ring
    have h3 : 0 < (z - 2 / 5) ^ 2 * (z + 1 / 5) := mul_pos (by positivity) (by linarith)
    linarith
  · rw [gapRevenue_high h]; norm_num

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 6.4: a common value with a Pareto distribution

Krishna, *Auction Theory*, p. 103. The common value has the distribution function `1 - v⁻²` on
`[1, ∞)`, and given `V = v` two signals are drawn independently from the uniform distribution on
`[0, v]`.

* `problem_6_4_density`: the signals have the joint density `1 / (2 m⁴)` on `x₁, x₂ ≥ 0`, where
  `m = max (x₁, x₂, 1)`, and `E[V | X₁, X₂] = 4 m / 3`.
* `problem_6_4`: the printed strategy `β(x) = (2/3) max(x, 1) (1 + max(x, 1)⁻²)` is a symmetric
  equilibrium of the first-price auction; every bid is allowed as a deviation, for every signal.

The model of §6.1 does not apply directly, since a bidder's value is `4 / 3` if both signals are
`0`. All signals in `[0, 1]` bid `4 / 3`, so there are ties with positive probability; the object
is then worth `4 / 3`, and the bidders are indifferent.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### The distribution of the signals -/

/-- The integral of `1 / vᵏ` over `(m, ∞)`. -/
theorem integral_inv_pow (n : ℕ) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun v : ℝ => 1 / v ^ (n + 2)) (Set.Ioi m) ∧
      ∫ v in Set.Ioi m, 1 / v ^ (n + 2) = 1 / ((n + 1) * m ^ (n + 1)) := by
  have hn : (-((n + 2 : ℕ) : ℝ)) < -1 := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e : ∀ v ∈ Set.Ioi m, v ^ (-((n + 2 : ℕ) : ℝ)) = 1 / v ^ (n + 2) := fun v hv => by
    rw [Real.rpow_neg (hm.trans hv).le, Real.rpow_natCast, one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hn hm).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt hn hm]
  have h1 : (-((n + 2 : ℕ) : ℝ)) + 1 = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, Real.rpow_neg hm.le, Real.rpow_natCast]
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The Pareto density `2 / v³` on `(1, ∞)`. -/
noncomputable def paretoPdf : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator fun v => 2 / v ^ 3

theorem measurable_paretoPdf : Measurable paretoPdf :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem paretoPdf_nonneg (v : ℝ) : 0 ≤ paretoPdf v :=
  Set.indicator_nonneg (fun v hv => by
    have : (0 : ℝ) < v := one_pos.trans hv
    positivity) v

/-- The distribution of `V`. -/
noncomputable def paretoLaw : Measure ℝ := volume.withDensity fun v => ENNReal.ofReal (paretoPdf v)

theorem paretoPdf_tail {m : ℝ} (hm : 1 ≤ m) :
    ∫⁻ v in Set.Ioi m, ENNReal.ofReal (paretoPdf v) = ENNReal.ofReal (1 / m ^ 2) := by
  obtain ⟨h1, h2⟩ := integral_inv_pow 1 (one_pos.trans_le hm)
  have e : ∀ v ∈ Set.Ioi m, paretoPdf v = 2 * (1 / v ^ (1 + 2)) := fun v hv => by
    rw [paretoPdf, Set.indicator_of_mem (show v ∈ Set.Ioi (1 : ℝ) from hm.trans_lt hv)]
    ring
  have hi : IntegrableOn paretoPdf (Set.Ioi m) :=
    IntegrableOn.congr_fun (h1.const_mul 2) (fun v hv => (e v hv).symm) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall paretoPdf_nonneg),
    setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h2]
  congr 1
  norm_num
  ring

theorem isProbabilityMeasure_paretoLaw : IsProbabilityMeasure paretoLaw := ⟨by
  have e : (fun v => ENNReal.ofReal (paretoPdf v)) =
      (Set.Ioi (1 : ℝ)).indicator fun v => ENNReal.ofReal (paretoPdf v) := by
    funext v
    by_cases h : v ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, paretoPdf, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  rw [paretoLaw, withDensity_apply _ .univ, Measure.restrict_univ, e,
    lintegral_indicator measurableSet_Ioi, paretoPdf_tail le_rfl]
  simp⟩

/-- **The distribution function is `1 - v⁻²`** (Krishna, p. 103), stated as
`Prob[V > v] = v⁻²` for `v ≥ 1`. -/
theorem paretoLaw_tail {v : ℝ} (hv : 1 ≤ v) : paretoLaw (Set.Ioi v) = ENNReal.ofReal (1 / v ^ 2)
    := by
  rw [paretoLaw, withDensity_apply _ measurableSet_Ioi, paretoPdf_tail hv]

/-- The joint law of `V` and the two signals: given `V = v` the signals are independent and uniform
on `[0, v]`. -/
noncomputable def paretoJoint : Measure (ℝ × (Fin 2 → ℝ)) := proportionalLaw 2 1 paretoPdf

theorem isProbabilityMeasure_paretoJoint : IsProbabilityMeasure paretoJoint := by
  have h1 := isProbabilityMeasure_unitCubeLaw 2
  have h2 : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun v =>
      ENNReal.ofReal (paretoPdf v)) := isProbabilityMeasure_paretoLaw
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2
    inferInstance

open Classical in
/-- The joint density of the signals. -/
noncomputable def paretoDens (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then 1 / (2 * max (max p.1 p.2) 1 ^ 4) else 0

/-- `E[V | X₁, X₂]`. -/
noncomputable def paretoValue (p : ℝ × ℝ) : ℝ := 4 / 3 * max (max p.1 p.2) 1

theorem measurable_paretoDens : Measurable paretoDens :=
  Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) (by fun_prop) measurable_const

theorem paretoDens_nonneg (p : ℝ × ℝ) : 0 ≤ paretoDens p := by
  unfold paretoDens
  split_ifs
  · positivity
  · exact le_rfl

/-- For signals `a, b > 0` the joint density with `V` lives on `v ≥ max (a, b, 1)`. -/
theorem pareto_joint {x : Fin 2 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) {v : ℝ}
    (hv : v ≠ max (max (x 0) (x 1)) 1) : proportionalDensity 2 1 paretoPdf (v, x) =
      (Set.Ioi (max (max (x 0) (x 1)) 1)).indicator (fun v => 2 * (1 / v ^ (3 + 2))) v := by
  have hall : (∀ i, 0 < x i ∧ x i ≤ 1 * v) ↔ max (x 0) (x 1) ≤ v := by
    rw [max_le_iff, one_mul]
    refine ⟨fun h => ⟨(h 0).2, (h 1).2⟩, fun h i => ?_⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact ⟨h0, h.1⟩
    · exact ⟨h1, h.2⟩
  unfold proportionalDensity
  by_cases h : v ∈ Set.Ioi (max (max (x 0) (x 1)) 1)
  · obtain ⟨h2, h3⟩ := max_lt_iff.1 (show max (max (x 0) (x 1)) 1 < v from h)
    have hv0 : (0 : ℝ) < v := one_pos.trans h3
    simp only [hall, h2.le, ↓reduceIte]
    rw [Set.indicator_of_mem h, paretoPdf, Set.indicator_of_mem (show v ∈ Set.Ioi (1 : ℝ) from h3)]
    field_simp
  · rw [Set.indicator_of_notMem h]
    split_ifs with h2
    · have h3 : v ∉ Set.Ioi (1 : ℝ) := fun h3 =>
        h (lt_of_le_of_ne (max_le (hall.1 h2) (le_of_lt h3)) hv.symm)
      simp only [paretoPdf, Set.indicator_of_notMem h3, zero_div]
    · rfl

/-- **The signals and the value of Problem 6.4** (Krishna, p. 103): the signals have the joint
density `1 / (2 m⁴)` with `m = max (x₁, x₂, 1)`, and `E[V | X₁, X₂] = 4 m / 3`. -/
theorem problem_6_4_density :
    paretoJoint.map (fun p => p.2) =
        volume.withDensity (fun x => ENNReal.ofReal (paretoDens (x 0, x 1))) ∧
      IsEffectiveValue paretoJoint (fun p => p.2) (fun p => p.1)
        fun x => paretoValue (x 0, x 1) := by
  have hP := isProbabilityMeasure_paretoJoint
  have hz : ∀ v ≤ 0, paretoPdf v = 0 := fun v hv =>
    Set.indicator_of_notMem (fun h => absurd (show (1 : ℝ) < v from h) (by linarith)) _
  have hL : paretoJoint = _ := proportionalLaw_eq 2 one_pos measurable_paretoPdf hz
  have hjm := measurable_proportionalDensity 2 1 measurable_paretoPdf
  have hj0 : ∀ p, 0 ≤ proportionalDensity 2 1 paretoPdf p := fun p => by
    unfold proportionalDensity
    split_ifs with h
    · have : 0 < 1 * p.1 := (h 0).1.trans_le (h 0).2
      exact div_nonneg (paretoPdf_nonneg _) (pow_pos this _).le
    · exact le_rfl
  have hV : Integrable (fun p : ℝ × (Fin 2 → ℝ) => p.1) paretoJoint := by
    have h1 := isProbabilityMeasure_unitCubeLaw 2
    have h2 : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun v =>
        ENNReal.ofReal (paretoPdf v)) := isProbabilityMeasure_paretoLaw
    refine (integrable_map_measure measurable_fst.aestronglyMeasurable
      (Measurable.aemeasurable (by fun_prop))).2 ?_
    have h3 : Integrable (fun v : ℝ => v) ((volume : Measure ℝ).withDensity fun v =>
        ENNReal.ofReal (paretoPdf v)) := by
      refine (integrable_withDensity_ofReal_iff measurable_paretoPdf paretoPdf_nonneg _).2 ?_
      have h4 := IntegrableOn.integrable_indicator ((integral_inv_pow 0 one_pos).1.const_mul 2)
        (measurableSet_Ioi (a := (1 : ℝ)))
      refine h4.congr (.of_forall fun v => ?_)
      simp only [paretoPdf]
      by_cases h : v ∈ Set.Ioi (1 : ℝ)
      · have hv0 : v ≠ 0 := (one_pos.trans h).ne'
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        field_simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    exact h3.comp_fst _
  have hae : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
    have h : ∀ i : Fin 2, ∀ᵐ x : Fin 2 → ℝ, x i ≠ 0 := fun i =>
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 => (volume : Measure ℝ)) i).ae
        (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)))
    filter_upwards [h 0, h 1] with x a b using ⟨a, b⟩
  have hvae : ∀ c : ℝ, ∀ᵐ v : ℝ, v ≠ c := fun c =>
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c)
  have hneg : ∀ x : Fin 2 → ℝ, ¬ (0 ≤ x 0 ∧ 0 ≤ x 1) → ∀ v,
      proportionalDensity 2 1 paretoPdf (v, x) = 0 := fun x hx v => by
    unfold proportionalDensity
    split_ifs with h
    · exact absurd ⟨(h 0).1.le, (h 1).1.le⟩ hx
    · rfl
  have hm : ∀ x : Fin 2 → ℝ, 0 < max (max (x 0) (x 1)) 1 := fun x =>
    one_pos.trans_le (le_max_right _ _)
  refine bayes_effectiveValue hjm hj0 hL hV (measurable_paretoDens.comp measurable_pairOf)
    ?_ (hae.mono fun x hx => ?_) (hae.mono fun x hx => ?_)
  · unfold paretoValue; fun_prop
  · by_cases h : 0 ≤ x 0 ∧ 0 ≤ x 1
    · have h0 := lt_of_le_of_ne h.1 hx.1.symm
      have h1 := lt_of_le_of_ne h.2 hx.2.symm
      rw [integral_congr_ae ((hvae _).mono fun v hv => pareto_joint h0 h1 hv),
        integral_indicator measurableSet_Ioi, integral_const_mul, (integral_inv_pow 3 (hm x)).2]
      have := (hm x).ne'
      simp only [paretoDens, h, and_self, ↓reduceIte]
      push_cast
      field_simp
      norm_num
    · simp only [hneg x h, integral_zero, paretoDens, h, ↓reduceIte]
  · by_cases h : 0 ≤ x 0 ∧ 0 ≤ x 1
    · have h0 := lt_of_le_of_ne h.1 hx.1.symm
      have h1 := lt_of_le_of_ne h.2 hx.2.symm
      have e : ∀ᵐ v : ℝ, v * proportionalDensity 2 1 paretoPdf (v, x) =
          (Set.Ioi (max (max (x 0) (x 1)) 1)).indicator (fun v => 2 * (1 / v ^ (2 + 2))) v :=
        (hvae _).mono fun v hv => by
          rw [pareto_joint h0 h1 hv]
          by_cases h2 : v ∈ Set.Ioi (max (max (x 0) (x 1)) 1)
          · have : v ≠ 0 := ((hm x).trans h2).ne'
            rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
            field_simp
            ring
          · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero]
      rw [integral_congr_ae e, integral_indicator measurableSet_Ioi, integral_const_mul,
        (integral_inv_pow 2 (hm x)).2]
      have := (hm x).ne'
      simp only [paretoDens, paretoValue, h, and_self, ↓reduceIte]
      push_cast
      field_simp
      norm_num
    · simp only [hneg x h, mul_zero, integral_zero, paretoDens, h, ↓reduceIte]

theorem paretoPair : PairDensity paretoDens where
  meas := measurable_paretoDens
  nonneg := paretoDens_nonneg
  one := by
    have hP := isProbabilityMeasure_paretoJoint
    have h1 : IsProbabilityMeasure (paretoJoint.map fun p => p.2) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    rw [problem_6_4_density.1] at h1
    have h2 := h1.measure_univ
    rw [withDensity_apply _ .univ, Measure.restrict_univ] at h2
    have h3 : ∫ x : Fin 2 → ℝ, paretoDens (x 0, x 1) = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => paretoDens_nonneg _)
        (measurable_paretoDens.comp measurable_pairOf).aestronglyMeasurable, h2]
      rfl
    rw [← h3]
    exact ((volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow).measurableEmbedding paretoDens).symm
  symm a b := by simp only [paretoDens, max_comm, and_comm]

/-! ### The equilibrium -/

/-- **The strategy of Problem 6.4**, as printed. -/
noncomputable def paretoBid (x : ℝ) : ℝ := 2 / 3 * max x 1 * (1 + (max x 1)⁻¹ ^ 2)

/-- The first-price auction of Problem 6.4, in which a bidder uses `E[V | X₁, X₂]` as his value. -/
noncomputable def paretoGame : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairGame paretoPair paretoValue

theorem integral_nonneg_signals {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ s, g s * paretoDens (t, s) =
      ∫ s in Set.Ioi 0, g s * (1 / (2 * max s (max t 1) ^ 4)) := by
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases h : 0 ≤ s
  · rw [Set.indicator_of_mem (show s ∈ Set.Ici (0 : ℝ) from h)]
    simp only [paretoDens, ht, h, and_self, ↓reduceIte]
    rw [max_comm t s, max_assoc]
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (0 : ℝ) from h)]
    simp only [paretoDens, h, and_false, ↓reduceIte, mul_zero]

/-- An integral over the rival's signals below `z`, for `z ≥ T`. -/
theorem pareto_integral {T : ℝ} (hT : 1 ≤ T) (b : ℝ) {z : ℝ} (hz : T ≤ z) :
    IntervalIntegrable (fun s => (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4))) volume 0 z ∧
      ∫ s in (0 : ℝ)..z, (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4)) =
        T * ((4 / 3 * T - b) * (1 / (2 * T ^ 4))) +
          ((-(1 / (3 * z ^ 2)) + b / (6 * z ^ 3)) - (-(1 / (3 * T ^ 2)) + b / (6 * T ^ 3))) := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hc : Continuous fun s : ℝ => (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4)) := by
    refine Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) fun s => ?_)
    have : 0 < max s T := hT0.trans_le (le_max_right _ _)
    positivity
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 T)
    (hc.intervalIntegrable T z)]
  congr 1
  · have e : ∀ s ∈ Set.uIcc 0 T, (4 / 3 * max s T - b) * (1 / (2 * max s T ^ 4)) =
        (4 / 3 * T - b) * (1 / (2 * T ^ 4)) := fun s hs => by
      rw [Set.uIcc_of_le hT0.le] at hs
      rw [max_eq_right hs.2]
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ =>
      -(1 / (3 * s ^ 2)) + b / (6 * s ^ 3)) (fun s hs => ?_) (hc.intervalIntegrable _ _)
    rw [Set.uIcc_of_le hz] at hs
    have hs0 : s ≠ 0 := (hT0.trans_le hs.1).ne'
    rw [max_eq_left hs.1]
    have d1 := (((hasDerivAt_pow 2 s).const_mul 3).fun_inv (by positivity)).neg
    have d2 := (((hasDerivAt_pow 3 s).const_mul 6).fun_inv (by positivity)).const_mul b
    have d3 := d1.add d2
    refine HasDerivAt.congr_deriv (f := fun s : ℝ => -(1 / (3 * s ^ 2)) + b / (6 * s ^ 3))
      (d3.congr_of_eventuallyEq (.of_forall fun x => ?_)) ?_
    · simp only [Pi.add_apply, Pi.neg_apply, div_eq_mul_inv, one_mul]
    · field_simp
      ring

theorem pareto_mass {t : ℝ} (ht : 0 ≤ t) :
    ∫ s, paretoDens (t, s) = 2 / (3 * max t 1 ^ 3) := by
  have h := integral_nonneg_signals ht fun _ => 1
  simp only [one_mul] at h
  have hT : 1 ≤ max t 1 := le_max_right _ _
  set T := max t 1
  have hT0 : 0 < T := one_pos.trans_le hT
  obtain ⟨h1, h2⟩ := integral_inv_pow 2 hT0
  rw [h, ← Set.Ioc_union_Ioi_eq_Ioi hT0.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi, setIntegral_congr_fun (g := fun _ => 1 / (2 * T ^ 4)) measurableSet_Ioc
      fun s hs => by simp only [max_eq_right hs.2],
    setIntegral_congr_fun (g := fun s => 1 / 2 * (1 / s ^ (2 + 2))) measurableSet_Ioi
      fun s hs => by
        have hs' : T < s := hs
        have : s ≠ 0 := (hT0.trans hs').ne'
        simp only [max_eq_left hs'.le]
        field_simp, integral_const_mul, h2]
  · simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Real.volume_real_Ioc_of_le hT0.le, smul_eq_mul]
    push_cast
    field_simp
    ring
  · refine (integrableOn_const (C := 1 / (2 * T ^ 4)) (by simp)).congr_fun
      (fun s hs => ?_) measurableSet_Ioc
    simp only [max_eq_right hs.2]
  · refine IntegrableOn.congr_fun (h1.const_mul (1 / 2)) (fun s hs => ?_) measurableSet_Ioi
    have hs' : T < s := hs
    have : s ≠ 0 := (hT0.trans hs').ne'
    simp only [max_eq_left hs'.le]
    field_simp

theorem paretoGame_interim (β : ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    paretoGame.interim (fun _ => β) i t b = 3 * max t 1 ^ 3 / 2 *
      ∫ s in Set.Ioi 0, winShare b (β s) *
        ((4 / 3 * max s (max t 1) - b) * (1 / (2 * max s (max t 1) ^ 4))) := by
  have hm := pareto_mass ht
  have hT0 : 0 < max t 1 := one_pos.trans_le (le_max_right _ _)
  refine (pairGame_interim paretoPair _ _ i (by rw [hm]; positivity) b).trans ?_
  rw [hm]
  have e : ∀ s, winShare b (β s) * (paretoValue (t, s) - b) *
      (paretoDens (t, s) / (2 / (3 * max t 1 ^ 3))) = 3 * max t 1 ^ 3 / 2 *
        (winShare b (β s) * (4 / 3 * max s (max t 1) - b) * paretoDens (t, s)) := fun s => by
    rw [paretoValue, max_comm t s, max_assoc]
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_nonneg_signals ht]
  simp only [mul_assoc]

theorem paretoBid_eq (x : ℝ) : paretoBid x = 2 / 3 * (max x 1 + 1 / max x 1) := by
  have : max x 1 ≠ 0 := (one_pos.trans_le (le_max_right x 1)).ne'
  unfold paretoBid
  field_simp

theorem pareto_sum_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a + 1 / a < b + 1 / b := by
  have h0 : 0 < a := one_pos.trans_le ha
  have h1 : 0 < b := h0.trans hab
  have h2 : b + 1 / b - (a + 1 / a) = (b - a) * (a * b - 1) / (a * b) := by field_simp; ring
  have h3 : 0 < (b - a) * (a * b - 1) / (a * b) :=
    div_pos (mul_pos (by linarith) (by nlinarith)) (mul_pos h0 h1)
  linarith

/-- A bid of the form `β(z)` with `z > 1` wins against the signals below `z`. -/
theorem paretoGame_interim_bid (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) {z : ℝ} (hz : 1 < z) :
    paretoGame.interim (fun _ => paretoBid) i t (2 / 3 * (z + 1 / z)) = 3 * max t 1 ^ 3 / 2 *
      ∫ s in (0 : ℝ)..z, (4 / 3 * max s (max t 1) - 2 / 3 * (z + 1 / z)) *
        (1 / (2 * max s (max t 1) ^ 4)) := by
  have hz0 : 0 < z := one_pos.trans hz
  rw [paretoGame_interim _ i ht, intervalIntegral.integral_of_le hz0.le,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) z)] with s hs
  by_cases h0 : 0 < s
  · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from h0), paretoBid_eq]
    rcases lt_or_gt_of_ne hs with h1 | h1
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 z from ⟨h0, h1.le⟩),
        winShare_of_lt (by positivity), one_mul]
      have := pareto_sum_lt (le_max_right s 1) (max_lt h1 hz)
      linarith
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioc 0 z from fun h => absurd h.2 (not_le.2 h1)),
        winShare_of_gt, zero_mul]
      rw [max_eq_left (hz.trans h1).le]
      have := pareto_sum_lt hz.le h1
      linarith
  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from h0),
      Set.indicator_of_notMem (show s ∉ Set.Ioc 0 z from fun h => h0 h.1)]

/-- The profit from the bid `4 / 3` of the signals in `[0, 1]`, which ties with all of them. -/
theorem paretoGame_interim_tie (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    paretoGame.interim (fun _ => paretoBid) i t (4 / 3) = 1 / 2 * (1 - 1 / max t 1) := by
  have hT : 1 ≤ max t 1 := le_max_right _ _
  rw [paretoGame_interim _ i ht]
  set T := max t 1
  have hT0 : 0 < T := one_pos.trans_le hT
  have e : ∫ s in Set.Ioi 0, winShare (4 / 3) (paretoBid s) *
      ((4 / 3 * max s T - 4 / 3) * (1 / (2 * max s T ^ 4))) =
        ∫ s in Set.Ioc (0 : ℝ) 1, 1 / 2 * ((4 / 3 * T - 4 / 3) * (1 / (2 * T ^ 4))) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases h0 : 0 < s
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from h0), paretoBid_eq]
      rcases le_or_gt s 1 with h1 | h1
      · rw [Set.indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ) 1 from ⟨h0, h1⟩), max_eq_right h1,
          max_eq_right (h1.trans hT), show 2 / 3 * (1 + 1 / 1 : ℝ) = 4 / 3 by norm_num,
          winShare_self (by norm_num)]
      · rw [Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) 1 from
          fun h => absurd h.2 (not_le.2 h1)), winShare_of_gt, zero_mul]
        rw [max_eq_left h1.le]
        have := pareto_sum_lt le_rfl h1
        linarith
    · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from h0),
        Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) 1 from fun h => h0 h.1)]
  rw [e]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]
  field_simp
  ring

/-- **The equilibrium profit** is `(T - 1/T) / 2` with `T = max (t, 1)`. -/
theorem paretoGame_profit (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    paretoGame.interim (fun _ => paretoBid) i t (paretoBid t) = 1 / 2 * (max t 1 - 1 / max t 1) :=
        by
  rcases le_or_gt t 1 with h | h
  · have h1 : paretoBid t = 4 / 3 := by rw [paretoBid_eq, max_eq_right h]; norm_num
    rw [h1, paretoGame_interim_tie i ht, max_eq_right h]
  · rw [paretoBid_eq, max_eq_left h.le, paretoGame_interim_bid i ht h, max_eq_left h.le,
      (pareto_integral h.le _ le_rfl).2]
    have : t ≠ 0 := (one_pos.trans h).ne'
    field_simp
    ring

/-- **Problem 6.4** (Krishna, p. 103): the strategy
`β(x) = (2/3) max(x, 1) (1 + max(x, 1)⁻²)` is a symmetric equilibrium of the first-price auction: at
every signal `x ≥ 0` the bid `β(x)` is optimal among all bids. -/
theorem problem_6_4 : paretoGame.IsBNEOn (fun _ => Set.Ici 0) fun _ => paretoBid := by
  intro i t ht b
  simp only [Set.mem_Ici] at ht
  change _ ≤ paretoGame.interim (fun _ => paretoBid) i t (paretoBid t)
  rw [paretoGame_profit i ht]
  have hT : 1 ≤ max t 1 := le_max_right _ _
  have hT0 : 0 < max t 1 := one_pos.trans_le hT
  have hT1 : 1 / max t 1 ≤ 1 := (div_le_one hT0).2 hT
  rcases lt_trichotomy b (4 / 3) with hb | rfl | hb
  · have h0 : ∀ s, winShare b (paretoBid s) = 0 := fun s => winShare_of_gt (hb.trans_le (by
      rw [paretoBid_eq]
      rcases (le_max_right s 1).eq_or_lt with h1 | h1
      · rw [← h1]; norm_num
      · have := pareto_sum_lt le_rfl h1
        linarith))
    rw [paretoGame_interim _ i ht]
    simp only [h0, zero_mul, integral_zero, mul_zero]
    linarith
  · rw [paretoGame_interim_tie i ht]; linarith
  · obtain ⟨z, hz, rfl⟩ : ∃ z, 1 < z ∧ b = 2 / 3 * (z + 1 / z) := by
      have h1 : 0 < (3 * b / 2) ^ 2 - 4 := by nlinarith
      have h2 := Real.sq_sqrt h1.le
      have h3 := Real.sqrt_pos.2 h1
      refine ⟨(3 * b / 2 + √((3 * b / 2) ^ 2 - 4)) / 2, by linarith, ?_⟩
      set q := √((3 * b / 2) ^ 2 - 4)
      have h4 : (3 * b / 2 + q) / 2 ≠ 0 := by
        have : 0 < (3 * b / 2 + q) / 2 := by linarith
        exact this.ne'
      have h5 : ((3 * b / 2 + q) / 2) ^ 2 + 1 = 3 * b / 2 * ((3 * b / 2 + q) / 2) := by nlinarith
      set z := (3 * b / 2 + q) / 2
      field_simp
      linarith
    have hz0 : 0 < z := one_pos.trans hz
    rw [paretoGame_interim_bid i ht hz]
    set T := max t 1
    rcases le_total z T with h | h
    · have e : ∀ s ∈ Set.uIcc 0 z, (4 / 3 * max s T - 2 / 3 * (z + 1 / z)) *
          (1 / (2 * max s T ^ 4)) = (4 / 3 * T - 2 / 3 * (z + 1 / z)) * (1 / (2 * T ^ 4)) :=
        fun s hs => by
          rw [Set.uIcc_of_le hz0.le] at hs
          rw [max_eq_right (hs.2.trans h)]
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have h6 : 1 / 2 * (T - 1 / T) - 3 * T ^ 3 / 2 *
          (z * ((4 / 3 * T - 2 / 3 * (z + 1 / z)) * (1 / (2 * T ^ 4)))) =
            (T - z) ^ 2 / (2 * T) := by
        field_simp
        ring
      have h7 : 0 ≤ (T - z) ^ 2 / (2 * T) := by positivity
      linarith
    · rw [(pareto_integral hT _ h).2]
      have h6 : 1 / 2 * (T - 1 / T) - 3 * T ^ 3 / 2 *
          (T * ((4 / 3 * T - 2 / 3 * (z + 1 / z)) * (1 / (2 * T ^ 4))) +
            ((-(1 / (3 * z ^ 2)) + 2 / 3 * (z + 1 / z) / (6 * z ^ 3)) -
              (-(1 / (3 * T ^ 2)) + 2 / 3 * (z + 1 / z) / (6 * T ^ 3)))) =
            (z - T) ^ 2 * (2 * T * z ^ 2 * (2 * z + T) - (3 * z ^ 2 + 2 * z * T + T ^ 2)) /
              (6 * T * z ^ 4) := by
        field_simp
        ring
      have h7 : 0 ≤ 2 * T * z ^ 2 * (2 * z + T) - (3 * z ^ 2 + 2 * z * T + T ^ 2) := by
        have a1 : 1 ≤ T * z := by nlinarith
        have a2 : z ^ 2 ≤ z ^ 2 * (T * z) := le_mul_of_one_le_right (sq_nonneg z) a1
        have a3 : z ^ 2 ≤ z ^ 2 * T ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg z) (by nlinarith)
        nlinarith
      have h8 : 0 ≤ (z - T) ^ 2 * (2 * T * z ^ 2 * (2 * z + T) -
          (3 * z ^ 2 + 2 * z * T + T ^ 2)) / (6 * T * z ^ 4) :=
        div_nonneg (mul_nonneg (sq_nonneg _) h7) (by positivity)
      linarith

end Krishna.InterdependentValues

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 6.5: discrete signals and an equilibrium in mixed strategies

Krishna, *Auction Theory*, pp. 103-104. The common value `V` and the two signals take only the
values `0` and `1`. A mixed strategy gives for each signal a probability distribution of the bid.

* `bidProfit`: the expected profit of a bid given the own signal, when the rival draws his bid from
  his mixed strategy; the expectation is over the value, the rival's signal and the rival's bid.
* `IsMixedEq`: Bayesian-Nash equilibrium in mixed strategies: no other distribution of the bid is
  better, for either bidder and either signal.
* `problem_6_5`: it is an equilibrium that the signal `0` bids `E[V | X₁ = 0, X₂ = 0] = 1/5`, and
  the signal `1` draws its bid from `G(b) = (4/5) (5b - 1) / (4 - 5b)` on `[1/5, 8/15]`.
* `problem_6_5_no_pure`: there is no symmetric equilibrium in pure strategies.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- **The joint distribution of `V`, `X₁` and `X₂`** (Krishna, p. 103). -/
noncomputable def discreteProb (v x y : Fin 2) : ℝ :=
  if x = y then if x = v then 2 / 9 else 1 / 18 else 1 / 9

/-- The probabilities sum to one, each signal has probability `1/2`, and `E[V | X₁, X₂]` is `1/5`
for two signals `0`, `1/2` for different signals and `4/5` for two signals `1`. -/
theorem discreteProb_facts :
    (∀ v x y, 0 ≤ discreteProb v x y) ∧ ∑ v, ∑ x, ∑ y, discreteProb v x y = 1 ∧
      (∀ x, ∑ v, ∑ y, discreteProb v x y = 1 / 2) ∧
      ∀ x y, (∑ v : Fin 2, (v : ℝ) * discreteProb v x y) / ∑ v, discreteProb v x y =
        if x = y then if x = 0 then 1 / 5 else 4 / 5 else 1 / 2 := by
  refine ⟨fun v x y => ?_, ?_, fun x => ?_, fun x y => ?_⟩
  · unfold discreteProb; split_ifs <;> norm_num
  · simp [Fin.sum_univ_two, discreteProb]; norm_num
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x with rfl | rfl <;>
      simp [Fin.sum_univ_two, discreteProb] <;> norm_num
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x with rfl | rfl <;>
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) y with rfl | rfl <;>
      simp [Fin.sum_univ_two, discreteProb] <;> norm_num

/-- **The expected profit** of bidder `i` with signal `x` from the bid `b` in the first-price
auction, when the rival with signal `y` draws his bid from the distribution `σ i.rev y`. -/
noncomputable def bidProfit (σ : Fin 2 → Fin 2 → Measure ℝ) (i x : Fin 2) (b : ℝ) : ℝ :=
  (∑ v, ∑ y, discreteProb v x y * ∫ a, (firstPrice (Fin 2) 0).payoff
    (Function.update (fun _ => a) i b) i (v : ℝ) ∂(σ i.rev y)) / ∑ v, ∑ y, discreteProb v x y

/-- **Equilibrium in mixed strategies**: `σ i x` is the distribution of the bid of bidder `i` with
signal `x`, and no distribution `τ` of the bid has a higher expected profit. -/
def IsMixedEq (σ : Fin 2 → Fin 2 → Measure ℝ) : Prop :=
  ∀ i x, IsProbabilityMeasure (σ i x) ∧ Integrable (bidProfit σ i x) (σ i x) ∧
    ∀ τ : Measure ℝ, IsProbabilityMeasure τ → Integrable (bidProfit σ i x) τ →
      ∫ b, bidProfit σ i x b ∂τ ≤ ∫ b, bidProfit σ i x b ∂(σ i x)

/-- The probability to win with the bid `b` against a bid drawn from `μ`. -/
noncomputable def winChance (μ : Measure ℝ) (b : ℝ) : ℝ := ∫ a, winShare b a ∂μ

/-- The expected profit in terms of the chances to win against a rival with either signal. -/
theorem bidProfit_eq (σ : Fin 2 → Fin 2 → Measure ℝ) (i : Fin 2) (b : ℝ) :
    bidProfit σ i 0 b = 5 / 9 * (1 / 5 - b) * winChance (σ i.rev 0) b +
        4 / 9 * (1 / 2 - b) * winChance (σ i.rev 1) b ∧
      bidProfit σ i 1 b = 4 / 9 * (1 / 2 - b) * winChance (σ i.rev 0) b +
        5 / 9 * (4 / 5 - b) * winChance (σ i.rev 1) b := by
  have hne : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) i
  have e : ∀ (v y : Fin 2), ∫ a, (firstPrice (Fin 2) 0).payoff (Function.update (fun _ => a) i b) i
      (v : ℝ) ∂(σ i.rev y) = winChance (σ i.rev y) b * ((v : ℝ) - b) := fun v y => by
    rw [winChance, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only
    rw [firstPrice_payoff, winProb_eq_winShare, sub_zero, sub_zero, Function.update_self,
      Function.update_of_ne hne]
  constructor
  · rw [bidProfit, discreteProb_facts.2.2.1]
    simp only [e, Fin.sum_univ_two, discreteProb]
    simp
    ring
  · rw [bidProfit, discreteProb_facts.2.2.1]
    simp only [e, Fin.sum_univ_two, discreteProb]
    simp
    ring

theorem winChance_neg (μ : Measure ℝ) {b : ℝ} (hb : b < 0) : winChance μ b = 0 := by
  simp only [winChance, winShare_of_neg hb, integral_zero]

theorem winChance_dirac (c b : ℝ) : winChance (Measure.dirac c) b = winShare b c :=
  integral_dirac _ _

/-- Against a distribution without atoms the chance to win is the distribution function. -/
theorem winChance_eq (μ : Measure ℝ) [NullSingletonClass μ] {b : ℝ} (hb : 0 ≤ b) :
    winChance μ b = μ.real (Set.Iic b) := by
  have e : ∀ᵐ a ∂μ, winShare b a = (Set.Iic b).indicator (fun _ => 1) a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) b)] with a ha
    rcases lt_trichotomy a b with h | h | h
    · rw [winShare_of_lt hb h, Set.indicator_of_mem (show a ∈ Set.Iic b from h.le)]
    · exact absurd h ha
    · rw [winShare_of_gt h, Set.indicator_of_notMem (show a ∉ Set.Iic b from not_le.2 h)]
  rw [winChance, integral_congr_ae e, integral_indicator_const _ measurableSet_Iic, smul_eq_mul,
    mul_one]

/-! ### The distribution `G` -/

/-- **The distribution function of Problem 6.5**, for `1/5 ≤ b ≤ 8/15`. -/
noncomputable def mixCdf (b : ℝ) : ℝ := 4 / 5 * ((5 * b - 1) / (4 - 5 * b))

/-- The density of `G`. -/
noncomputable def mixPdf : ℝ → ℝ :=
  (Set.Ioc (1 / 5 : ℝ) (8 / 15)).indicator fun b => 12 / (4 - 5 * b) ^ 2

/-- The distribution of the bids of the signal `1`. -/
noncomputable def mixLaw : Measure ℝ := volume.withDensity fun b => ENNReal.ofReal (mixPdf b)

theorem mixPdf_nonneg (b : ℝ) : 0 ≤ mixPdf b := Set.indicator_nonneg (fun _ _ => by positivity) b

theorem mixPdf_integral {b : ℝ} (h0 : 1 / 5 ≤ b) (h1 : b ≤ 8 / 15) :
    IntegrableOn (fun b : ℝ => 12 / (4 - 5 * b) ^ 2) (Set.Ioc (1 / 5) b) ∧
      ∫ s in Set.Ioc (1 / 5) b, 12 / (4 - 5 * s) ^ 2 = mixCdf b := by
  have hne : ∀ s ∈ Set.uIcc (1 / 5) b, 4 - 5 * s ≠ 0 := fun s hs => by
    rw [Set.uIcc_of_le h0] at hs
    have : 0 < 4 - 5 * s := by linarith [hs.2]
    exact this.ne'
  have hi : IntervalIntegrable (fun s : ℝ => 12 / (4 - 5 * s) ^ 2) volume (1 / 5) b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      fun s hs => pow_ne_zero 2 (hne s hs))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 hi, ?_⟩
  rw [← intervalIntegral.integral_of_le h0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := mixCdf) (fun s hs => ?_) hi]
  · simp [mixCdf]
  · have h2 := hne s hs
    have a1 : HasDerivAt (fun s : ℝ => 5 * s - 1) 5 s := by
      simpa using ((hasDerivAt_id s).const_mul 5).sub_const 1
    have a2 : HasDerivAt (fun s : ℝ => 4 - 5 * s) (-5) s := by
      simpa using ((hasDerivAt_id s).const_mul 5).const_sub 4
    refine ((a1.div a2 h2).const_mul (4 / 5)).congr_deriv ?_
    field_simp
    ring

/-- **`G` is a probability distribution on `[1/5, 8/15]` with the printed distribution function**
(Krishna, p. 104). -/
theorem mixLaw_facts : IsProbabilityMeasure mixLaw ∧ NullSingletonClass mixLaw ∧
    (∀ b, b ≤ 1 / 5 → mixLaw.real (Set.Iic b) = 0) ∧
    (∀ b ∈ Set.Icc (1 / 5 : ℝ) (8 / 15), mixLaw.real (Set.Iic b) = mixCdf b) ∧
    (∀ b, 8 / 15 ≤ b → mixLaw.real (Set.Iic b) = 1) ∧
    ∀ᵐ b ∂mixLaw, b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15) := by
  have hm : Measurable mixPdf := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have key : ∀ S : Set ℝ, MeasurableSet S → ∀ c ∈ Set.Icc (1 / 5 : ℝ) (8 / 15),
      S ∩ Set.Ioc (1 / 5) (8 / 15) = Set.Ioc (1 / 5) c → mixLaw S = ENNReal.ofReal (mixCdf c) := by
    intro S hS c hc h
    obtain ⟨h1, h2⟩ := mixPdf_integral hc.1 hc.2
    have e : (fun b => ENNReal.ofReal (mixPdf b)) = (Set.Ioc (1 / 5 : ℝ) (8 / 15)).indicator
        fun b => ENNReal.ofReal (12 / (4 - 5 * b) ^ 2) := by
      funext b
      by_cases hb : b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15)
      · rw [mixPdf, Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      · rw [mixPdf, Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, ENNReal.ofReal_zero]
    rw [mixLaw, withDensity_apply _ hS, e, setLIntegral_indicator measurableSet_Ioc,
      Set.inter_comm, h, ← ofReal_integral_eq_lintegral_ofReal h1
        (.of_forall fun _ => by positivity), h2]
  have hG0 : mixCdf (1 / 5) = 0 := by norm_num [mixCdf]
  have hG1 : mixCdf (8 / 15) = 1 := by norm_num [mixCdf]
  have hG : ∀ b ∈ Set.Icc (1 / 5 : ℝ) (8 / 15), 0 ≤ mixCdf b := fun b hb =>
    mul_nonneg (by norm_num) (div_nonneg (by linarith [hb.1]) (by linarith [hb.2]))
  have l0 : (1 / 5 : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (8 / 15) := by constructor <;> norm_num
  have l1 : (8 / 15 : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (8 / 15) := by constructor <;> norm_num
  refine ⟨⟨?_⟩, ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, ?_⟩
  · rw [key _ .univ _ l1 (Set.univ_inter _), hG1, ENNReal.ofReal_one]
  · unfold mixLaw; infer_instance
  · rw [measureReal_def, key _ measurableSet_Iic _ l0, hG0]
    · simp
    · rw [Set.Ioc_self]
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      linarith
  · rw [measureReal_def, key _ measurableSet_Iic b hb, ENNReal.toReal_ofReal (hG b hb)]
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hb.2⟩⟩
  · rw [measureReal_def, key _ measurableSet_Iic _ l1, hG1]
    · simp
    · ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨h.2.trans hb, h⟩⟩
  · refine (ae_withDensity_iff hm.ennreal_ofReal).2 (.of_forall fun b hb => ?_)
    by_contra hc
    exact hb (by rw [mixPdf, Set.indicator_of_notMem hc, ENNReal.ofReal_zero])

/-! ### The equilibrium -/

open Classical in
/-- **The strategy of Problem 6.5** (Krishna, p. 104): the signal `0` bids `1/5`, and the signal `1`
draws its bid from `G`. -/
noncomputable def mixStrategy (x : Fin 2) : Measure ℝ :=
  if x = 0 then Measure.dirac (1 / 5) else mixLaw

theorem mixStrategy_zero : mixStrategy 0 = Measure.dirac (1 / 5) := by simp [mixStrategy]

theorem mixStrategy_one : mixStrategy 1 = mixLaw := by simp [mixStrategy]

/-- The expected profits of all bids: with the signal `0` no bid is better than `1/5`, which gives
`0`; with the signal `1` all bids in `(1/5, 8/15]` give `2/15`, and no bid gives more. -/
theorem mixStrategy_profit (i : Fin 2) :
    (∀ b, bidProfit (fun _ => mixStrategy) i 0 b ≤ 0) ∧
      bidProfit (fun _ => mixStrategy) i 0 (1 / 5) = 0 ∧
      (∀ b, bidProfit (fun _ => mixStrategy) i 1 b ≤ 2 / 15) ∧
      ∀ b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15), bidProfit (fun _ => mixStrategy) i 1 b = 2 / 15 := by
  obtain ⟨-, hN, G0, G1, G2, -⟩ := mixLaw_facts
  have hp := bidProfit_eq (fun _ => mixStrategy) i
  simp only [mixStrategy_zero, mixStrategy_one, winChance_dirac] at hp
  have low : ∀ b < (1 / 5 : ℝ), winShare b (1 / 5) = 0 ∧ winChance mixLaw b = 0 := fun b hb => by
    refine ⟨winShare_of_gt hb, ?_⟩
    rcases lt_or_ge b 0 with h | h
    · exact winChance_neg _ h
    · rw [winChance_eq _ h, G0 b hb.le]
  have mid : ∀ b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15),
      winShare b (1 / 5) = 1 ∧ winChance mixLaw b = mixCdf b := fun b hb => by
    have h0 : 0 ≤ b := by linarith [hb.1]
    exact ⟨winShare_of_lt h0 hb.1, by rw [winChance_eq _ h0, G1 b ⟨hb.1.le, hb.2⟩]⟩
  have high : ∀ b, 8 / 15 < b → winShare b (1 / 5) = 1 ∧ winChance mixLaw b = 1 := fun b hb => by
    have h0 : 0 ≤ b := by linarith
    exact ⟨winShare_of_lt h0 (by linarith), by rw [winChance_eq _ h0, G2 b hb.le]⟩
  have tie : winShare (1 / 5) (1 / 5) = 1 / 2 ∧ winChance mixLaw (1 / 5) = 0 :=
    ⟨winShare_self (by norm_num), by rw [winChance_eq _ (by norm_num), G0 _ le_rfl]⟩
  have on : ∀ b ∈ Set.Ioc (1 / 5 : ℝ) (8 / 15),
      bidProfit (fun _ => mixStrategy) i 1 b = 2 / 15 := fun b hb => by
    have h4 : 4 - 5 * b ≠ 0 := by
      have : 0 < 4 - 5 * b := by linarith [hb.2]
      exact this.ne'
    have h5 : (4 / 5 - b) * ((5 * b - 1) / (4 - 5 * b)) = (5 * b - 1) / 5 := by
      rw [← mul_div_assoc, div_eq_iff h4]; ring
    rw [(hp b).2, (mid b hb).1, (mid b hb).2, mixCdf]
    linear_combination (4 / 9) * h5
  refine ⟨fun b => ?_, ?_, fun b => ?_, on⟩
  · rw [(hp b).1]
    rcases lt_trichotomy b (1 / 5) with h | rfl | h
    · rw [(low b h).1, (low b h).2]; simp
    · rw [tie.1, tie.2]; simp
    · rcases le_or_gt b (8 / 15) with h1 | h1
      · rw [(mid b ⟨h, h1⟩).1, (mid b ⟨h, h1⟩).2, mixCdf]
        have h4 : 0 < 4 - 5 * b := by linarith
        have e : 5 / 9 * (1 / 5 - b) * 1 + 4 / 9 * (1 / 2 - b) *
            (4 / 5 * ((5 * b - 1) / (4 - 5 * b))) =
              -((5 * b - 1) * (12 - 9 * b) / (45 * (4 - 5 * b))) := by
          field_simp
          ring
        rw [e, neg_nonpos]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · rw [(high b h1).1, (high b h1).2]; linarith
  · rw [(hp _).1, tie.1, tie.2]; norm_num
  · rcases lt_trichotomy b (1 / 5) with h | rfl | h
    · rw [(hp b).2, (low b h).1, (low b h).2]; norm_num
    · rw [(hp _).2, tie.1, tie.2]; norm_num
    · rcases le_or_gt b (8 / 15) with h1 | h1
      · rw [on b ⟨h, h1⟩]
      · rw [(hp b).2, (high b h1).1, (high b h1).2]; linarith

/-- **Problem 6.5** (Krishna, pp. 103-104): it is a symmetric equilibrium in mixed strategies that a
bidder with the signal `0` bids `E[V | X₁ = 0, X₂ = 0] = 1/5` and a bidder with the signal `1` draws
his bid from the distribution `G(b) = (4/5) (5b - 1) / (4 - 5b)` on `[1/5, 8/15]`. All pure and all
mixed deviations are allowed. The expected profits are `0` and `2/15`. -/
theorem problem_6_5 :
    IsMixedEq (fun _ => mixStrategy) ∧
      ∀ i, ∫ b, bidProfit (fun _ => mixStrategy) i 0 b ∂(mixStrategy 0) = 0 ∧
        ∫ b, bidProfit (fun _ => mixStrategy) i 1 b ∂(mixStrategy 1) = 2 / 15 := by
  obtain ⟨hP, -, -, -, -, hs⟩ := mixLaw_facts
  have i0 : ∀ i, ∫ b, bidProfit (fun _ => mixStrategy) i 0 b ∂(mixStrategy 0) = 0 := fun i => by
    rw [mixStrategy_zero, integral_dirac]; exact (mixStrategy_profit i).2.1
  have e1 : ∀ i, ∀ᵐ b ∂mixLaw, bidProfit (fun _ => mixStrategy) i 1 b = 2 / 15 := fun i =>
    hs.mono fun b hb => (mixStrategy_profit i).2.2.2 b hb
  have i1 : ∀ i, ∫ b, bidProfit (fun _ => mixStrategy) i 1 b ∂(mixStrategy 1) = 2 / 15 :=
    fun i => by rw [mixStrategy_one, integral_congr_ae (e1 i)]; simp
  have up : ∀ (g : ℝ → ℝ) (C : ℝ), (∀ b, g b ≤ C) → ∀ τ : Measure ℝ, IsProbabilityMeasure τ →
      Integrable g τ → ∫ b, g b ∂τ ≤ C := fun g C h τ hτ hi => by
    refine (integral_mono hi (integrable_const C) h).trans ?_
    simp
  refine ⟨fun i x => ?_, fun i => ⟨i0 i, i1 i⟩⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) x with rfl | rfl
  · refine ⟨?_, ?_, fun τ hτ hi => ?_⟩
    · simp only [mixStrategy_zero]; infer_instance
    · simp only [mixStrategy_zero]
      exact integrable_dirac (by simp)
    · change _ ≤ ∫ b, bidProfit (fun _ => mixStrategy) i 0 b ∂(mixStrategy 0)
      rw [i0]; exact up _ _ (mixStrategy_profit i).1 τ hτ hi
  · refine ⟨?_, ?_, fun τ hτ hi => ?_⟩
    · simp only [mixStrategy_one]; exact hP
    · change Integrable _ (mixStrategy 1)
      rw [mixStrategy_one]
      exact (integrable_const (2 / 15 : ℝ)).congr ((e1 i).mono fun b hb => hb.symm)
    · change _ ≤ ∫ b, bidProfit (fun _ => mixStrategy) i 1 b ∂(mixStrategy 1)
      rw [i1]; exact up _ _ (mixStrategy_profit i).2.2.1 τ hτ hi

/-- **No equilibrium in pure strategies** (Krishna, p. 104, the remark that "the equilibrium is in
mixed strategies"): whatever the bids `β 0` and `β 1` of the two signals, both bidders following `β`
is not an equilibrium. -/
theorem problem_6_5_no_pure (β : Fin 2 → ℝ) :
    ¬ IsMixedEq fun _ x => Measure.dirac (β x) := fun h => by
  have hp := bidProfit_eq (fun _ x => Measure.dirac (β x)) 0
  simp only [winChance_dirac] at hp
  have hdev : ∀ x b, bidProfit (fun _ x => Measure.dirac (β x)) 0 x b ≤
      bidProfit (fun _ x => Measure.dirac (β x)) 0 x (β x) := fun x b => by
    have := (h 0 x).2.2 (Measure.dirac b) inferInstance (integrable_dirac (by simp))
    simpa only [integral_dirac] using this
  have h0 := fun b => hdev 0 b
  have h1 := fun b => hdev 1 b
  simp only [hp] at h0 h1
  set c := β 0
  set d := β 1
  have n0 := h0 (-1)
  have n1 := h1 (-1)
  simp only [winShare_of_neg (show (-1 : ℝ) < 0 by norm_num), mul_zero, add_zero] at n0 n1
  have hc : c < 1 / 2 := by
    by_contra hc
    push Not at hc
    rw [winShare_self (by linarith)] at n0
    have := (winShare_mem c d).1
    nlinarith
  have hd : d < 4 / 5 := by
    by_contra hd
    push Not at hd
    rw [winShare_self (by linarith), winShare_of_lt (by linarith) (by linarith)] at n1
    linarith
  have hd0 : 0 ≤ d := by
    by_contra hd0
    push Not at hd0
    have h2 := h1 ((max c 0 + 1 / 2) / 2)
    have m1 := le_max_left c 0
    have m2 := le_max_right c 0
    have m3 : max c 0 < 1 / 2 := max_lt hc (by norm_num)
    rw [winShare_of_neg hd0, winShare_of_neg hd0, winShare_of_lt (by linarith) (by linarith),
      winShare_of_lt (by linarith) (by linarith)] at h2
    linarith
  rcases lt_trichotomy c d with hcd | hcd | hcd
  · have h2 := h1 (d + (4 / 5 - d) / 4)
    rw [winShare_self hd0, winShare_of_lt hd0 hcd, winShare_of_lt (by linarith) (by linarith),
      winShare_of_lt (by linarith) (by linarith)] at h2
    linarith
  · have h2 := h1 (d + (4 / 5 - d) / 4)
    rw [hcd, winShare_self hd0, winShare_of_lt (by linarith) (by linarith)] at h2
    linarith
  · set ε := min ((4 / 5 - d) / 4) ((c - d) / 2)
    have e0 : 0 < ε := lt_min (by linarith) (by linarith)
    have e1 : ε ≤ (4 / 5 - d) / 4 := min_le_left _ _
    have e2 : ε ≤ (c - d) / 2 := min_le_right _ _
    have h2 := h1 (d + ε)
    rw [winShare_self hd0, winShare_of_gt hcd, winShare_of_gt (by linarith),
      winShare_of_lt (by linarith) (by linarith)] at h2
    linarith

end Krishna.InterdependentValues

set_option linter.style.longLine false
#print axioms Krishna.InterdependentValues.ownFirst
#print axioms Krishna.InterdependentValues.ownFirstPerm
#print axioms Krishna.InterdependentValues.ownFirst_eq_comp
#print axioms Krishna.InterdependentValues.ownFirst_zero
#print axioms Krishna.InterdependentValues.ownFirst_first
#print axioms Krishna.InterdependentValues.measurable_ownFirst
#print axioms Krishna.InterdependentValues.cube
#print axioms Krishna.InterdependentValues.mem_cube
#print axioms Krishna.InterdependentValues.measurableSet_closedSupport
#print axioms Krishna.InterdependentValues.measurableSet_cube
#print axioms Krishna.InterdependentValues.isSublattice_cube
#print axioms Krishna.InterdependentValues.ownFirst_mem_cube
#print axioms Krishna.InterdependentValues.cons_mem_cube
#print axioms Krishna.InterdependentValues.SymmetricModel
#print axioms Krishna.InterdependentValues.SymmetricModel.mk
#print axioms Krishna.InterdependentValues.SymmetricModel.ω
#print axioms Krishna.InterdependentValues.SymmetricModel.f
#print axioms Krishna.InterdependentValues.SymmetricModel.u
#print axioms Krishna.InterdependentValues.SymmetricModel.ω_pos
#print axioms Krishna.InterdependentValues.SymmetricModel.f_meas
#print axioms Krishna.InterdependentValues.SymmetricModel.f_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.f_one
#print axioms Krishna.InterdependentValues.SymmetricModel.f_symm
#print axioms Krishna.InterdependentValues.SymmetricModel.f_aff
#print axioms Krishna.InterdependentValues.SymmetricModel.f_zero
#print axioms Krishna.InterdependentValues.SymmetricModel.u_meas
#print axioms Krishna.InterdependentValues.SymmetricModel.u_symm
#print axioms Krishna.InterdependentValues.SymmetricModel.u_mono
#print axioms Krishna.InterdependentValues.SymmetricModel.u_zero
#print axioms Krishna.InterdependentValues.SymmetricModel.u_int
#print axioms Krishna.InterdependentValues.SymmetricModel.u_int_slice
#print axioms Krishna.InterdependentValues.SymmetricModel.val
#print axioms Krishna.InterdependentValues.SymmetricModel.marg
#print axioms Krishna.InterdependentValues.SymmetricModel.types
#print axioms Krishna.InterdependentValues.SymmetricModel.signals
#print axioms Krishna.InterdependentValues.SymmetricModel.law
#print axioms Krishna.InterdependentValues.SymmetricModel.belief
#print axioms Krishna.InterdependentValues.SymmetricModel.prior_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.isProbabilityMeasure_law
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_types
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_cons_f
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_cons_u
#print axioms Krishna.InterdependentValues.SymmetricModel.f_ownFirst
#print axioms Krishna.InterdependentValues.SymmetricModel.types_subset
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_cons_f
#print axioms Krishna.InterdependentValues.SymmetricModel.numberOthers
#print axioms Krishna.InterdependentValues.SymmetricModel.measurePreserving_numberOthers
#print axioms Krishna.InterdependentValues.SymmetricModel.ownOthersDensity_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.condMass_ownOthers
#print axioms Krishna.InterdependentValues.SymmetricModel.positiveSignals_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.measurableSet_types
#print axioms Krishna.InterdependentValues.SymmetricModel.ownFirst_joinSignal
#print axioms Krishna.InterdependentValues.SymmetricModel.belief_density_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_belief
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_belief_iff
#print axioms Krishna.InterdependentValues.SymmetricModel.isProbabilityMeasure_belief
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_post
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_post_iff
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_post'
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_belief_mem_cube
#print axioms Krishna.InterdependentValues.SymmetricModel.map_ownFirst_post
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_post
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_post_mem_cube
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_law_mem_cube
#print axioms Krishna.InterdependentValues.SymmetricModel.belief_absolutelyContinuous
#print axioms Krishna.InterdependentValues.SymmetricModel.law_absolutelyContinuous
#print axioms Krishna.InterdependentValues.SymmetricModel.measurePreserving_ownFirst
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_marg
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_mem_types
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_law_eq
#print axioms Krishna.InterdependentValues.lintegral_fold_first
#print axioms Krishna.InterdependentValues.orderStat_one_cons
#print axioms Krishna.InterdependentValues.map_orderStat_one_withDensity
#print axioms Krishna.InterdependentValues.SymmetricModel.pairMass
#print axioms Krishna.InterdependentValues.SymmetricModel.pairs
#print axioms Krishna.InterdependentValues.SymmetricModel.condVal
#print axioms Krishna.InterdependentValues.SymmetricModel.highestLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.isProbabilityMeasure_highestLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_cons_cons
#print axioms Krishna.InterdependentValues.SymmetricModel.highest_density_ae
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_iIc_block
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_pairMass
#print axioms Krishna.InterdependentValues.SymmetricModel.pairMass_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_condVal
#print axioms Krishna.InterdependentValues.SymmetricModel.condVal_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.highestLaw_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.highestLaw_absolutelyContinuous
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_highestLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.map_weighted
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_mul_highest
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.mk
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.meas
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.symm
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.mono
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.zero_mem_closedSupport
#print axioms Krishna.InterdependentValues.SymmetricModel.u_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.isValueLike_u
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_u_belief
#print axioms Krishna.InterdependentValues.SymmetricModel.FiniteAt
#print axioms Krishna.InterdependentValues.SymmetricModel.finiteAt_of_mem_pairs
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_closedSupport_of_mem_pairs
#print axioms Krishna.InterdependentValues.SymmetricModel.cons_cons_mem_cube
#print axioms Krishna.InterdependentValues.SymmetricModel.cons_cons_mono
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.integrableOn
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.condVal_mono
#print axioms Krishna.InterdependentValues.SymmetricModel.condVal_congr
#print axioms Krishna.InterdependentValues.SymmetricModel.IsValueLike.condVal_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.mk
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.eq_condVal
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.mono
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.zero
#print axioms Krishna.InterdependentValues.SymmetricModel.condVal_le
#print axioms Krishna.InterdependentValues.SymmetricModel.reducedValue
#print axioms Krishna.InterdependentValues.SymmetricModel.isReducedValue_reducedValue
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.monotoneOn_diag
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.eq_of_mem_pairs
#print axioms Krishna.InterdependentValues.SymmetricModel.cutOwn
#print axioms Krishna.InterdependentValues.SymmetricModel.isValueLike_cutOwn
#print axioms Krishna.InterdependentValues.SymmetricModel.StrictOwn
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_v_strict
#print axioms Krishna.InterdependentValues.SymmetricModel.HasPosDiag
#print axioms Krishna.InterdependentValues.SymmetricModel.StrictTogether
#print axioms Krishna.InterdependentValues.SymmetricModel.min_mem_closedSupport
#print axioms Krishna.InterdependentValues.SymmetricModel.StrictOwn.strictTogether
#print axioms Krishna.InterdependentValues.SymmetricModel.cutAll
#print axioms Krishna.InterdependentValues.SymmetricModel.isValueLike_cutAll
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.strictMonoOn_diag
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.diag_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.isReducedValue_two
#print axioms Krishna.InterdependentValues.SymmetricModel.isReducedValue_private
#print axioms Krishna.InterdependentValues.SymmetricModel.u_comp_perm
#print axioms Krishna.InterdependentValues.SymmetricModel.val_eq_of_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.StrictTogether.val_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.Earlier
#print axioms Krishna.InterdependentValues.SymmetricModel.earlier_trans
#print axioms Krishna.InterdependentValues.SymmetricModel.not_earlier_self
#print axioms Krishna.InterdependentValues.SymmetricModel.exitRank
#print axioms Krishna.InterdependentValues.SymmetricModel.exitRank_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.inferredSignal
#print axioms Krishna.InterdependentValues.SymmetricModel.englishBid
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_4
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_5
#print axioms Krishna.InterdependentValues.SymmetricModel.inferredSignal_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.cutProfile
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.mk
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.free
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.exited
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.order
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.price
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.last
#print axioms Krishna.InterdependentValues.SymmetricModel.cutProfile_mem
#print axioms Krishna.InterdependentValues.SymmetricModel.cutProfile_self
#print axioms Krishna.InterdependentValues.SymmetricModel.val_cutProfile_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.val_cutProfile_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.earlier_iff
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.inferredSignal_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.bid
#print axioms Krishna.InterdependentValues.SymmetricModel.OnPath.step
#print axioms Krishna.InterdependentValues.SymmetricModel.onPath_start
#print axioms Krishna.InterdependentValues.sealedBidGame
#print axioms Krishna.InterdependentValues.sealedBidGame_private
#print axioms Krishna.InterdependentValues.PaysByHighest
#print axioms Krishna.InterdependentValues.PaysByHighest.mk
#print axioms Krishna.InterdependentValues.PaysByHighest.lose
#print axioms Krishna.InterdependentValues.PaysByHighest.win
#print axioms Krishna.InterdependentValues.firstPrice_paysByHighest
#print axioms Krishna.InterdependentValues.secondPrice_paysByHighest
#print axioms Krishna.InterdependentValues.highestRival_eq_orderStat
#print axioms Krishna.InterdependentValues.highestRival_comp
#print axioms Krishna.InterdependentValues.highestRival_mem
#print axioms Krishna.InterdependentValues.SymmetricModel.auction
#print axioms Krishna.InterdependentValues.SymmetricModel.IsSymmetricEq
#print axioms Krishna.InterdependentValues.SymmetricModel.expRevenue
#print axioms Krishna.InterdependentValues.SymmetricModel.below
#print axioms Krishna.InterdependentValues.SymmetricModel.measurableSet_below
#print axioms Krishna.InterdependentValues.SymmetricModel.below_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.aestronglyMeasurable_highestLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.payoff_of_no_tie
#print axioms Krishna.InterdependentValues.SymmetricModel.payoff_of_lt_reserve
#print axioms Krishna.InterdependentValues.SymmetricModel.interim_of_lt_reserve
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_no_tie
#print axioms Krishna.InterdependentValues.SymmetricModel.interim_eq_setIntegral
#print axioms Krishna.InterdependentValues.englishPayoff_le
#print axioms Krishna.InterdependentValues.rivalExit_update
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_active_erase
#print axioms Krishna.InterdependentValues.SymmetricModel.cutProfile_highestRival
#print axioms Krishna.InterdependentValues.SymmetricModel.rivalExitRun_onPath
#print axioms Krishna.InterdependentValues.SymmetricModel.rivalExit_englishBid
#print axioms Krishna.InterdependentValues.SymmetricModel.englishRun_wins
#print axioms Krishna.InterdependentValues.SymmetricModel.englishRun_loses
#print axioms Krishna.InterdependentValues.SymmetricModel.englishProfile
#print axioms Krishna.InterdependentValues.SymmetricModel.englishOutcome_englishBid
#print axioms Krishna.InterdependentValues.SymmetricModel.englishPayoff_englishBid
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_2_noRegret
#print axioms Krishna.InterdependentValues.SymmetricModel.englishAuction
#print axioms Krishna.InterdependentValues.SymmetricModel.englishStrategies
#print axioms Krishna.InterdependentValues.SymmetricModel.coe_mem_cube
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_2
#print axioms Krishna.InterdependentValues.SymmetricModel.englishModel
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_2_model
#print axioms Krishna.InterdependentValues.SymmetricModel.english_two_bidders
#print axioms Krishna.InterdependentValues.SymmetricModel.englishBid_private
#print axioms Krishna.InterdependentValues.lintegral_Iic_cons
#print axioms Krishna.InterdependentValues.SymmetricModel.fE
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_fE
#print axioms Krishna.InterdependentValues.SymmetricModel.pairE
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_pairE
#print axioms Krishna.InterdependentValues.SymmetricModel.pairMass_eq_toReal
#print axioms Krishna.InterdependentValues.SymmetricModel.finiteAt_iff
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_cons_fE
#print axioms Krishna.InterdependentValues.SymmetricModel.pairE_mul_le
#print axioms Krishna.InterdependentValues.SymmetricModel.cumE
#print axioms Krishna.InterdependentValues.SymmetricModel.lintegral_pairE
#print axioms Krishna.InterdependentValues.SymmetricModel.lintegral_pairE_ne_top
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_pairE_ne_top
#print axioms Krishna.InterdependentValues.SymmetricModel.cumE_ne_top
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_pairMass
#print axioms Krishna.InterdependentValues.SymmetricModel.setIntegral_pairMass
#print axioms Krishna.InterdependentValues.SymmetricModel.highestDensity
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_highestDensity
#print axioms Krishna.InterdependentValues.SymmetricModel.highestDensity_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_highestDensity
#print axioms Krishna.InterdependentValues.SymmetricModel.highestLaw_eq_density
#print axioms Krishna.InterdependentValues.SymmetricModel.setIntegral_highestLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.integrableOn_highestLaw_iff
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_eq_integral
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_mono
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_of_nonpos
#print axioms Krishna.InterdependentValues.SymmetricModel.pairE_mul_cumE_le
#print axioms Krishna.InterdependentValues.SymmetricModel.cumE_mul_pairE_le
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_1_le
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_1_ge
#print axioms Krishna.InterdependentValues.SymmetricModel.hazard
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.mk
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.types
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.cdf_pos
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.finite
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.hazard_int
#print axioms Krishna.InterdependentValues.SymmetricModel.hazard_nonneg_of_types
#print axioms Krishna.InterdependentValues.SymmetricModel.ofReal_hazard
#print axioms Krishna.InterdependentValues.SymmetricModel.allBelow
#print axioms Krishna.InterdependentValues.SymmetricModel.firstHighest
#print axioms Krishna.InterdependentValues.SymmetricModel.allBelow_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.firstHighest_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.cumE_le
#print axioms Krishna.InterdependentValues.SymmetricModel.firstHighest_le
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.hazard_pos
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.hasPosDiag
#print axioms Krishna.InterdependentValues.SymmetricModel.allBelow_pos
#print axioms Krishna.InterdependentValues.SymmetricModel.one_le_lintegral_hazard
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_openSupport_of_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.hazard_not_integrable
#print axioms Krishna.InterdependentValues.ac_integral_eq_sub
#print axioms Krishna.InterdependentValues.ac_exp
#print axioms Krishna.InterdependentValues.innerPart
#print axioms Krishna.InterdependentValues.mem_innerPart
#print axioms Krishna.InterdependentValues.isOpen_innerPart
#print axioms Krishna.InterdependentValues.IsRate
#print axioms Krishna.InterdependentValues.IsRate.mk
#print axioms Krishna.InterdependentValues.IsRate.mem_of_le
#print axioms Krishna.InterdependentValues.IsRate.mem_nonneg
#print axioms Krishna.InterdependentValues.IsRate.nonneg
#print axioms Krishna.InterdependentValues.IsRate.int
#print axioms Krishna.InterdependentValues.IsRate.div
#print axioms Krishna.InterdependentValues.rateKernel
#print axioms Krishna.InterdependentValues.rateCdf
#print axioms Krishna.InterdependentValues.rateLaw
#print axioms Krishna.InterdependentValues.rateBid
#print axioms Krishna.InterdependentValues.rateKernel_pos
#print axioms Krishna.InterdependentValues.rateKernel_self
#print axioms Krishna.InterdependentValues.mem_open_of_lt
#print axioms Krishna.InterdependentValues.mem_closed_of_le
#print axioms Krishna.InterdependentValues.IsRate.innerPart_subset
#print axioms Krishna.InterdependentValues.IsRate.int'
#print axioms Krishna.InterdependentValues.IsRate.kernel_mul
#print axioms Krishna.InterdependentValues.IsRate.integral_nonneg
#print axioms Krishna.InterdependentValues.IsRate.kernel_le_one
#print axioms Krishna.InterdependentValues.IsRate.kernel_mono
#print axioms Krishna.InterdependentValues.IsRate.kernel_ac
#print axioms Krishna.InterdependentValues.IsRate.integral_kernel
#print axioms Krishna.InterdependentValues.IsRate.density_nonneg
#print axioms Krishna.InterdependentValues.IsRate.tendsto_kernel
#print axioms Krishna.InterdependentValues.IsRate.tendsto_div_nat
#print axioms Krishna.InterdependentValues.IsRate.integrableOn_density
#print axioms Krishna.InterdependentValues.IsRate.integral_density
#print axioms Krishna.InterdependentValues.IsRate.integral_rateLaw
#print axioms Krishna.InterdependentValues.IsRate.rateLaw_cdf
#print axioms Krishna.InterdependentValues.IsRate.rateCdf_antitone
#print axioms Krishna.InterdependentValues.IsRate.rateBid_zero
#print axioms Krishna.InterdependentValues.IsRate.integrableOn_bid
#print axioms Krishna.InterdependentValues.IsRate.rateBid_nonneg
#print axioms Krishna.InterdependentValues.IsRate.rateBid_le_mix
#print axioms Krishna.InterdependentValues.IsRate.rateBid_le
#print axioms Krishna.InterdependentValues.IsRate.rateBid_lt
#print axioms Krishna.InterdependentValues.IsRate.rateBid_eq
#print axioms Krishna.InterdependentValues.IsRate.rateBid_ae_hasDerivAt
#print axioms Krishna.InterdependentValues.IsRate.rateBid_sub
#print axioms Krishna.InterdependentValues.IsRate.rateBid_monotoneOn
#print axioms Krishna.InterdependentValues.IsRate.rateBid_strictMonoOn
#print axioms Krishna.InterdependentValues.IsRate.rateBid_hasDerivAt
#print axioms Krishna.InterdependentValues.SymmetricModel.bidDomain
#print axioms Krishna.InterdependentValues.SymmetricModel.bidDomain_subset
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_bidDomain_of_types
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_bidDomain_of_le
#print axioms Krishna.InterdependentValues.SymmetricModel.mem_bidDomain_of_lt
#print axioms Krishna.InterdependentValues.SymmetricModel.FirstPriceRegular.isRate
#print axioms Krishna.InterdependentValues.SymmetricModel.lossCdf
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_7
#print axioms Krishna.InterdependentValues.SymmetricModel.lossLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.lossCdf_isDistribution
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_eq_rateBid
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_of_notMem
#print axioms Krishna.InterdependentValues.SymmetricModel.IsReducedValue.diag_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_properties
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_6
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_v
#print axioms Krishna.InterdependentValues.SymmetricModel.closed_ae_eq_Ioc
#print axioms Krishna.InterdependentValues.SymmetricModel.mimicProfit
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_eq_interval
#print axioms Krishna.InterdependentValues.SymmetricModel.mimicProfit_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.mimicProfit_ae_hasDerivAt
#print axioms Krishna.InterdependentValues.SymmetricModel.mimicProfit_mono
#print axioms Krishna.InterdependentValues.SymmetricModel.tendsto_highestCdf_zero
#print axioms Krishna.InterdependentValues.SymmetricModel.mimicProfit_le
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPrice_interim
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPrice_interim_bid
#print axioms Krishna.InterdependentValues.SymmetricModel.exists_seq_cofinal
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_3
#print axioms Krishna.InterdependentValues.setIntegral_le_of_sign
#print axioms Krishna.InterdependentValues.SymmetricModel.integrableOn_secondPrice
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPrice_interim
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_1
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_1_strictOwn
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_1_unique
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPrice_not_dominant
#print axioms Krishna.InterdependentValues.SymmetricModel.payoff_equilibrium
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPrice_regret
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPrice_noRegret_two
#print axioms Krishna.InterdependentValues.measurable_indicator_of_monotoneOn
#print axioms Krishna.InterdependentValues.SymmetricModel.topOther
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_topOther
#print axioms Krishna.InterdependentValues.SymmetricModel.topOther_cons
#print axioms Krishna.InterdependentValues.SymmetricModel.topOther_ownFirst
#print axioms Krishna.InterdependentValues.SymmetricModel.payIf
#print axioms Krishna.InterdependentValues.SymmetricModel.englishPay
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_payIf
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_consTop
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_englishPay
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_law_injective
#print axioms Krishna.InterdependentValues.SymmetricModel.highestRival_ne
#print axioms Krishna.InterdependentValues.SymmetricModel.topOther_mem
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_sum_ownFirst
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_payRule
#print axioms Krishna.InterdependentValues.SymmetricModel.expRevenue_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.englishRevenue
#print axioms Krishna.InterdependentValues.SymmetricModel.englishPay_le
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_u_law
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_englishPay
#print axioms Krishna.InterdependentValues.SymmetricModel.englishRevenue_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_payIf
#print axioms Krishna.InterdependentValues.SymmetricModel.integral_mono_of_interim
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_payIf
#print axioms Krishna.InterdependentValues.integral_le_of_cdf_le
#print axioms Krishna.InterdependentValues.SymmetricModel.lastExit
#print axioms Krishna.InterdependentValues.SymmetricModel.isValueLike_lastExit
#print axioms Krishna.InterdependentValues.SymmetricModel.lastExit_cons
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_8
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPay
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_max_snd
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_secondPay
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPay_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPay_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.payIf_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.integrable_secondPay_slice
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPay_interim
#print axioms Krishna.InterdependentValues.SymmetricModel.englishPay_interim
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPriceRevenue
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceRevenue
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_diag_mem_pairs
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPay_le_englishPay
#print axioms Krishna.InterdependentValues.SymmetricModel.secondPriceRevenue_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_4
#print axioms Krishna.InterdependentValues.SymmetricModel.english_eq_secondPrice
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_equality_two
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_equality_private
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_equality_independent
#print axioms Krishna.InterdependentValues.SymmetricModel.lowerCdf
#print axioms Krishna.InterdependentValues.SymmetricModel.lowerLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_9
#print axioms Krishna.InterdependentValues.SymmetricModel.highestCdf_pos_of_types
#print axioms Krishna.InterdependentValues.SymmetricModel.lowerCdf_le_lossCdf
#print axioms Krishna.InterdependentValues.SymmetricModel.ae_lowerLaw
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_le_lower
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPay
#print axioms Krishna.InterdependentValues.SymmetricModel.measurable_firstPay
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPay_nonneg
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPay_interim_le
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPay_le_secondPay
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceRevenue_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_5
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_6
#print axioms Krishna.InterdependentValues.SymmetricModel.valueOnWinning
#print axioms Krishna.InterdependentValues.SymmetricModel.valueOnWinning_eq
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_winners_curse_secondPrice
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_winners_curse_firstPrice
#print axioms Krishna.InterdependentValues.SymmetricModel.belief_mean_mono
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_2
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_1
#print axioms Krishna.InterdependentValues.mean_on_low_event_le
#print axioms Krishna.InterdependentValues.SymmetricModel.claim_6_winners_curse
#print axioms Krishna.InterdependentValues.claim_6_max_overestimates
#print axioms Krishna.InterdependentValues.claim_6_max_overestimates_strict
#print axioms Krishna.InterdependentValues.claim_6_max_grows
#print axioms Krishna.InterdependentValues.beatsAll
#print axioms Krishna.InterdependentValues.valueGivenBeating
#print axioms Krishna.InterdependentValues.measurableSet_beatsAll
#print axioms Krishna.InterdependentValues.valueGivenBeating_eq
#print axioms Krishna.InterdependentValues.claim_6_curse_grows
#print axioms Krishna.InterdependentValues.IsEffectiveValue
#print axioms Krishna.InterdependentValues.IsEffectiveValue.mk
#print axioms Krishna.InterdependentValues.IsEffectiveValue.meas
#print axioms Krishna.InterdependentValues.IsEffectiveValue.eq_condExp
#print axioms Krishna.InterdependentValues.effectiveValue_exists
#print axioms Krishna.InterdependentValues.isEffectiveValue_self
#print axioms Krishna.InterdependentValues.claim_6_effective_value
#print axioms Krishna.InterdependentValues.claim_6_effective_value_auction
#print axioms Krishna.InterdependentValues.IndepValues
#print axioms Krishna.InterdependentValues.IndepValues.mk
#print axioms Krishna.InterdependentValues.IndepValues.meas
#print axioms Krishna.InterdependentValues.IndepValues.symm
#print axioms Krishna.InterdependentValues.IndepValues.mono
#print axioms Krishna.InterdependentValues.IndepValues.zero
#print axioms Krishna.InterdependentValues.IndepValues.int
#print axioms Krishna.InterdependentValues.IndepValues.int_slice
#print axioms Krishna.InterdependentValues.valueDist_measurable_f
#print axioms Krishna.InterdependentValues.integrable_pi_law_iff
#print axioms Krishna.InterdependentValues.integral_prod_density
#print axioms Krishna.InterdependentValues.indepModel
#print axioms Krishna.InterdependentValues.indepValues_private
#print axioms Krishna.InterdependentValues.indepValues_bounded
#print axioms Krishna.InterdependentValues.indepModel_law
#print axioms Krishna.InterdependentValues.indepModel_marg
#print axioms Krishna.InterdependentValues.indepModel_mem_types
#print axioms Krishna.InterdependentValues.indepModel_open_subset
#print axioms Krishna.InterdependentValues.indepModel_belief
#print axioms Krishna.InterdependentValues.indepModel_highestLaw
#print axioms Krishna.InterdependentValues.indepModel_highestCdf
#print axioms Krishna.InterdependentValues.indepModel_pairMass
#print axioms Krishna.InterdependentValues.indepModel_finiteAt
#print axioms Krishna.InterdependentValues.indepModel_hazard
#print axioms Krishna.InterdependentValues.mem_open_of_mem_Ioo
#print axioms Krishna.InterdependentValues.indepModel_hazard_int
#print axioms Krishna.InterdependentValues.indepModel_regular
#print axioms Krishna.InterdependentValues.indepModel_mem_bidDomain
#print axioms Krishna.InterdependentValues.claim_6_lossCdf_independent
#print axioms Krishna.InterdependentValues.indepModel_lossLaw_eq
#print axioms Krishna.InterdependentValues.indepModel_lossLaw
#print axioms Krishna.InterdependentValues.claim_6_firstPrice_independent
#print axioms Krishna.InterdependentValues.claim_6_firstPrice_private
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPrice_regret
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_eq_of_ode
#print axioms Krishna.InterdependentValues.SymmetricModel.firstPriceBid_eq_of_hasDerivAt
#print axioms Krishna.InterdependentValues.SymmetricModel.equation_6_6_unique
#print axioms Krishna.InterdependentValues.averageOfThree
#print axioms Krishna.InterdependentValues.averageOfThree_cons
#print axioms Krishna.InterdependentValues.indepValues_average
#print axioms Krishna.InterdependentValues.averageModel
#print axioms Krishna.InterdependentValues.averageModel_strictOwn
#print axioms Krishna.InterdependentValues.averageModel_value
#print axioms Krishna.InterdependentValues.regretProfile
#print axioms Krishna.InterdependentValues.regretProfile_mem
#print axioms Krishna.InterdependentValues.regretProfile_highestRival
#print axioms Krishna.InterdependentValues.uniformAverage_regret
#print axioms Krishna.InterdependentValues.claim_6_nonequivalence
#print axioms Krishna.InterdependentValues.SymmetricModel.IsSymmetricEq.congr
#print axioms Krishna.InterdependentValues.BoundedData
#print axioms Krishna.InterdependentValues.BoundedData.mk
#print axioms Krishna.InterdependentValues.BoundedData.pos
#print axioms Krishna.InterdependentValues.BoundedData.f_meas
#print axioms Krishna.InterdependentValues.BoundedData.f_nonneg
#print axioms Krishna.InterdependentValues.BoundedData.f_one
#print axioms Krishna.InterdependentValues.BoundedData.f_symm
#print axioms Krishna.InterdependentValues.BoundedData.f_aff
#print axioms Krishna.InterdependentValues.BoundedData.f_zero
#print axioms Krishna.InterdependentValues.BoundedData.u_meas
#print axioms Krishna.InterdependentValues.BoundedData.u_symm
#print axioms Krishna.InterdependentValues.BoundedData.u_mono
#print axioms Krishna.InterdependentValues.BoundedData.u_zero
#print axioms Krishna.InterdependentValues.BoundedData.abs_le
#print axioms Krishna.InterdependentValues.boundedModel
#print axioms Krishna.InterdependentValues.PairData
#print axioms Krishna.InterdependentValues.PairData.mk
#print axioms Krishna.InterdependentValues.PairData.pos
#print axioms Krishna.InterdependentValues.PairData.meas
#print axioms Krishna.InterdependentValues.PairData.nonneg
#print axioms Krishna.InterdependentValues.PairData.one
#print axioms Krishna.InterdependentValues.PairData.symm
#print axioms Krishna.InterdependentValues.PairData.aff
#print axioms Krishna.InterdependentValues.PairData.zero
#print axioms Krishna.InterdependentValues.PairData.q_meas
#print axioms Krishna.InterdependentValues.PairData.q_mono
#print axioms Krishna.InterdependentValues.PairData.q_zero
#print axioms Krishna.InterdependentValues.measurable_pairOf
#print axioms Krishna.InterdependentValues.symmetricDensity_pair
#print axioms Krishna.InterdependentValues.PairData.boundedData
#print axioms Krishna.InterdependentValues.pairModel
#print axioms Krishna.InterdependentValues.pairModel_closed
#print axioms Krishna.InterdependentValues.pairModel_open
#print axioms Krishna.InterdependentValues.pairModel_pairMass
#print axioms Krishna.InterdependentValues.integral_fin_one
#print axioms Krishna.InterdependentValues.pairModel_marg
#print axioms Krishna.InterdependentValues.pairModel_finite
#print axioms Krishna.InterdependentValues.pairModel_highestDensity
#print axioms Krishna.InterdependentValues.pairModel_highestCdf
#print axioms Krishna.InterdependentValues.pairModel_hazard
#print axioms Krishna.InterdependentValues.pairModel_value
#print axioms Krishna.InterdependentValues.pairModel_val
#print axioms Krishna.InterdependentValues.pairModel_integral
#print axioms Krishna.InterdependentValues.integral_triangle
#print axioms Krishna.InterdependentValues.orderStat_pair
#print axioms Krishna.InterdependentValues.pairModel_revenue
#print axioms Krishna.InterdependentValues.PairData.integrable_slice
#print axioms Krishna.InterdependentValues.pairModel_regular
#print axioms Krishna.InterdependentValues.bayes_effectiveValue
#print axioms Krishna.InterdependentValues.unitCubeLaw
#print axioms Krishna.InterdependentValues.isProbabilityMeasure_unitCubeLaw
#print axioms Krishna.InterdependentValues.proportionalLaw
#print axioms Krishna.InterdependentValues.proportionalDensity
#print axioms Krishna.InterdependentValues.measurable_proportionalDensity
#print axioms Krishna.InterdependentValues.proportionalLaw_eq
#print axioms Krishna.InterdependentValues.unitDensity
#print axioms Krishna.InterdependentValues.mineralLaw
#print axioms Krishna.InterdependentValues.measurable_unitDensity
#print axioms Krishna.InterdependentValues.isProbabilityMeasure_mineralLaw
#print axioms Krishna.InterdependentValues.mineralBox
#print axioms Krishna.InterdependentValues.mineralDensity
#print axioms Krishna.InterdependentValues.mineralValue
#print axioms Krishna.InterdependentValues.measurable_mineralValue
#print axioms Krishna.InterdependentValues.measurable_mineralDensity
#print axioms Krishna.InterdependentValues.orderStat_mem_of_box
#print axioms Krishna.InterdependentValues.mineralDensity_nonneg
#print axioms Krishna.InterdependentValues.mineral_joint
#print axioms Krishna.InterdependentValues.mineral_integrals
#print axioms Krishna.InterdependentValues.example_6_1_density
#print axioms Krishna.InterdependentValues.mineral_ratio_mono
#print axioms Krishna.InterdependentValues.mineral_ratio_strictMono
#print axioms Krishna.InterdependentValues.orderStat_one_cons_eq
#print axioms Krishna.InterdependentValues.mineralData
#print axioms Krishna.InterdependentValues.mineralModel
#print axioms Krishna.InterdependentValues.mineralModel_closed
#print axioms Krishna.InterdependentValues.mineralModel_value
#print axioms Krishna.InterdependentValues.mineralModel_strictTogether
#print axioms Krishna.InterdependentValues.mineralModel_hasPosDiag
#print axioms Krishna.InterdependentValues.example_6_1_v_not_strict
#print axioms Krishna.InterdependentValues.example_6_1
#print axioms Krishna.InterdependentValues.unitLaw
#print axioms Krishna.InterdependentValues.isProbabilityMeasure_unitLaw
#print axioms Krishna.InterdependentValues.noiseLaw
#print axioms Krishna.InterdependentValues.isProbabilityMeasure_noiseLaw
#print axioms Krishna.InterdependentValues.noisySignals
#print axioms Krishna.InterdependentValues.measurable_noisySignals
#print axioms Krishna.InterdependentValues.measurable_sharedNoiseDensity
#print axioms Krishna.InterdependentValues.sharedNoiseDensity_nonneg
#print axioms Krishna.InterdependentValues.ofReal_sharedNoiseDensity
#print axioms Krishna.InterdependentValues.example_6_2_law
#print axioms Krishna.InterdependentValues.integral_sharedNoise
#print axioms Krishna.InterdependentValues.noiseData
#print axioms Krishna.InterdependentValues.noiseModel
#print axioms Krishna.InterdependentValues.sharedNoiseDensity_of_le
#print axioms Krishna.InterdependentValues.sharedNoise_mass
#print axioms Krishna.InterdependentValues.sharedNoiseDensity_le_one
#print axioms Krishna.InterdependentValues.noiseModel_regular
#print axioms Krishna.InterdependentValues.noiseModel_strictOwn
#print axioms Krishna.InterdependentValues.noiseModel_mem_bidDomain
#print axioms Krishna.InterdependentValues.example_6_2
#print axioms Krishna.InterdependentValues.unitLaw_integral
#print axioms Krishna.InterdependentValues.unitLaw_min_max
#print axioms Krishna.InterdependentValues.noisySignals_min_max
#print axioms Krishna.InterdependentValues.example_6_3
#print axioms Krishna.InterdependentValues.IsEfficientAt
#print axioms Krishna.InterdependentValues.SymmetricModel.SingleCrossing
#print axioms Krishna.InterdependentValues.SymmetricModel.OwnEffect
#print axioms Krishna.InterdependentValues.SymmetricModel.ValuesOrdered
#print axioms Krishna.InterdependentValues.SymmetricModel.u_arrange
#print axioms Krishna.InterdependentValues.SymmetricModel.SingleCrossing.valuesOrdered
#print axioms Krishna.InterdependentValues.SymmetricModel.OwnEffect.valuesOrdered
#print axioms Krishna.InterdependentValues.SymmetricModel.sealedBid_efficient
#print axioms Krishna.InterdependentValues.SymmetricModel.englishRun_sum
#print axioms Krishna.InterdependentValues.SymmetricModel.english_efficient
#print axioms Krishna.InterdependentValues.SymmetricModel.proposition_6_7
#print axioms Krishna.InterdependentValues.PairData.withValue
#print axioms Krishna.InterdependentValues.fin_two_pair
#print axioms Krishna.InterdependentValues.pairModel_crossing
#print axioms Krishna.InterdependentValues.equation_6_10_reduction_false
#print axioms Krishna.InterdependentValues.example_6_4
#print axioms Krishna.InterdependentValues.example_6_4_instance
#print axioms Krishna.InterdependentValues.problem_6_1_printed_false
#print axioms Krishna.InterdependentValues.parabolaSet
#print axioms Krishna.InterdependentValues.mem_parabolaSet
#print axioms Krishna.InterdependentValues.measurableSet_parabolaSet
#print axioms Krishna.InterdependentValues.parabolaDensity
#print axioms Krishna.InterdependentValues.measurable_parabolaDensity
#print axioms Krishna.InterdependentValues.parabolaDensity_nonneg
#print axioms Krishna.InterdependentValues.parabolaDensity_le
#print axioms Krishna.InterdependentValues.isSublattice_parabolaSet
#print axioms Krishna.InterdependentValues.parabolaDensity_symm
#print axioms Krishna.InterdependentValues.parabolaDensity_slice
#print axioms Krishna.InterdependentValues.parabolaDensity_out
#print axioms Krishna.InterdependentValues.parabola_below
#print axioms Krishna.InterdependentValues.parabolaDensity_integral
#print axioms Krishna.InterdependentValues.parabolaData
#print axioms Krishna.InterdependentValues.parabolaModel
#print axioms Krishna.InterdependentValues.parabola_mass
#print axioms Krishna.InterdependentValues.parabolaModel_regular
#print axioms Krishna.InterdependentValues.parabolaModel_strictOwn
#print axioms Krishna.InterdependentValues.parabolaBid
#print axioms Krishna.InterdependentValues.parabolaBid_bounds
#print axioms Krishna.InterdependentValues.problem_6_1_a
#print axioms Krishna.InterdependentValues.parabola_expectation
#print axioms Krishna.InterdependentValues.integral_sq_log
#print axioms Krishna.InterdependentValues.problem_6_1_b
#print axioms Krishna.InterdependentValues.PairDensity
#print axioms Krishna.InterdependentValues.PairDensity.mk
#print axioms Krishna.InterdependentValues.PairDensity.meas
#print axioms Krishna.InterdependentValues.PairDensity.nonneg
#print axioms Krishna.InterdependentValues.PairDensity.one
#print axioms Krishna.InterdependentValues.PairDensity.symm
#print axioms Krishna.InterdependentValues.PairDensity.integral_profile
#print axioms Krishna.InterdependentValues.pairAuction
#print axioms Krishna.InterdependentValues.pairGame
#print axioms Krishna.InterdependentValues.pairAuction_prior
#print axioms Krishna.InterdependentValues.winShare
#print axioms Krishna.InterdependentValues.winShare_of_neg
#print axioms Krishna.InterdependentValues.winShare_of_lt
#print axioms Krishna.InterdependentValues.winShare_of_gt
#print axioms Krishna.InterdependentValues.winShare_self
#print axioms Krishna.InterdependentValues.winShare_mem
#print axioms Krishna.InterdependentValues.measurable_winShare
#print axioms Krishna.InterdependentValues.winProb_eq_winShare
#print axioms Krishna.InterdependentValues.highestRival_fin_two
#print axioms Krishna.InterdependentValues.pairAuction_post
#print axioms Krishna.InterdependentValues.pairGame_interim
#print axioms Krishna.InterdependentValues.pairAuction_secondPrice_interim
#print axioms Krishna.InterdependentValues.triangleSet
#print axioms Krishna.InterdependentValues.triangleDensity
#print axioms Krishna.InterdependentValues.measurableSet_triangleSet
#print axioms Krishna.InterdependentValues.triangleDensity_slice
#print axioms Krishna.InterdependentValues.integral_triangleDensity
#print axioms Krishna.InterdependentValues.triangleDensity_mass
#print axioms Krishna.InterdependentValues.trianglePair
#print axioms Krishna.InterdependentValues.triangleDensity_not_affiliated
#print axioms Krishna.InterdependentValues.triangleWin
#print axioms Krishna.InterdependentValues.triangleGame
#print axioms Krishna.InterdependentValues.triangleGame_interim
#print axioms Krishna.InterdependentValues.MeasurableOnUnit
#print axioms Krishna.InterdependentValues.integrable_winShare
#print axioms Krishna.InterdependentValues.triangleWin_nonneg
#print axioms Krishna.InterdependentValues.triangleWin_of_neg
#print axioms Krishna.InterdependentValues.triangleWin_of_lt
#print axioms Krishna.InterdependentValues.triangleWin_le
#print axioms Krishna.InterdependentValues.triangleWin_eq_zero
#print axioms Krishna.InterdependentValues.triangleWin_eq_one
#print axioms Krishna.InterdependentValues.exists_of_ae_Ioo
#print axioms Krishna.InterdependentValues.TriangleBest
#print axioms Krishna.InterdependentValues.TriangleBest.nonneg
#print axioms Krishna.InterdependentValues.TriangleBest.never_wins
#print axioms Krishna.InterdependentValues.TriangleBest.of_nonpos
#print axioms Krishna.InterdependentValues.TriangleBest.not_nonpos
#print axioms Krishna.InterdependentValues.TriangleBest.not_antitone
#print axioms Krishna.InterdependentValues.TriangleBest.nonneg_bid
#print axioms Krishna.InterdependentValues.TriangleBest.bid_le
#print axioms Krishna.InterdependentValues.problem_6_2
#print axioms Krishna.InterdependentValues.squareDens
#print axioms Krishna.InterdependentValues.squareDens_slice
#print axioms Krishna.InterdependentValues.squareDens_out
#print axioms Krishna.InterdependentValues.integral_squareDens
#print axioms Krishna.InterdependentValues.squareDens_mass
#print axioms Krishna.InterdependentValues.measurable_squareDens
#print axioms Krishna.InterdependentValues.integrable_squareDens
#print axioms Krishna.InterdependentValues.squarePair
#print axioms Krishna.InterdependentValues.gapGame
#print axioms Krishna.InterdependentValues.gapProfit
#print axioms Krishna.InterdependentValues.gapGame_interim
#print axioms Krishna.InterdependentValues.gapProfit_low
#print axioms Krishna.InterdependentValues.gapProfit_win
#print axioms Krishna.InterdependentValues.gapProfit_tie
#print axioms Krishna.InterdependentValues.gapProfit_lose
#print axioms Krishna.InterdependentValues.integrable_gapProfit
#print axioms Krishna.InterdependentValues.gapBid
#print axioms Krishna.InterdependentValues.gapBid_of_le
#print axioms Krishna.InterdependentValues.gapBid_of_lt
#print axioms Krishna.InterdependentValues.measurable_gapBid
#print axioms Krishna.InterdependentValues.integral_net_value
#print axioms Krishna.InterdependentValues.integrable_net_value
#print axioms Krishna.InterdependentValues.setIntegral_lower
#print axioms Krishna.InterdependentValues.gapGame_equilibrium
#print axioms Krishna.InterdependentValues.problem_6_3_a
#print axioms Krishna.InterdependentValues.problem_6_3_a_printed_false
#print axioms Krishna.InterdependentValues.exists_interval_of_lower
#print axioms Krishna.InterdependentValues.GapBest
#print axioms Krishna.InterdependentValues.GapBest.nonneg
#print axioms Krishna.InterdependentValues.GapBest.tie
#print axioms Krishna.InterdependentValues.GapBest.participate
#print axioms Krishna.InterdependentValues.GapBest.stay_in
#print axioms Krishna.InterdependentValues.GapBest.above_gap
#print axioms Krishna.InterdependentValues.problem_6_3_a_gap
#print axioms Krishna.InterdependentValues.gapRevenue
#print axioms Krishna.InterdependentValues.gapRevenue_eq
#print axioms Krishna.InterdependentValues.gapRevenue_high
#print axioms Krishna.InterdependentValues.problem_6_3_b
#print axioms Krishna.InterdependentValues.integral_inv_pow
#print axioms Krishna.InterdependentValues.paretoPdf
#print axioms Krishna.InterdependentValues.measurable_paretoPdf
#print axioms Krishna.InterdependentValues.paretoPdf_nonneg
#print axioms Krishna.InterdependentValues.paretoLaw
#print axioms Krishna.InterdependentValues.paretoPdf_tail
#print axioms Krishna.InterdependentValues.isProbabilityMeasure_paretoLaw
#print axioms Krishna.InterdependentValues.paretoLaw_tail
#print axioms Krishna.InterdependentValues.paretoJoint
#print axioms Krishna.InterdependentValues.isProbabilityMeasure_paretoJoint
#print axioms Krishna.InterdependentValues.paretoDens
#print axioms Krishna.InterdependentValues.paretoValue
#print axioms Krishna.InterdependentValues.measurable_paretoDens
#print axioms Krishna.InterdependentValues.paretoDens_nonneg
#print axioms Krishna.InterdependentValues.pareto_joint
#print axioms Krishna.InterdependentValues.problem_6_4_density
#print axioms Krishna.InterdependentValues.paretoPair
#print axioms Krishna.InterdependentValues.paretoBid
#print axioms Krishna.InterdependentValues.paretoGame
#print axioms Krishna.InterdependentValues.integral_nonneg_signals
#print axioms Krishna.InterdependentValues.pareto_integral
#print axioms Krishna.InterdependentValues.pareto_mass
#print axioms Krishna.InterdependentValues.paretoGame_interim
#print axioms Krishna.InterdependentValues.paretoBid_eq
#print axioms Krishna.InterdependentValues.pareto_sum_lt
#print axioms Krishna.InterdependentValues.paretoGame_interim_bid
#print axioms Krishna.InterdependentValues.paretoGame_interim_tie
#print axioms Krishna.InterdependentValues.paretoGame_profit
#print axioms Krishna.InterdependentValues.problem_6_4
#print axioms Krishna.InterdependentValues.discreteProb
#print axioms Krishna.InterdependentValues.discreteProb_facts
#print axioms Krishna.InterdependentValues.bidProfit
#print axioms Krishna.InterdependentValues.IsMixedEq
#print axioms Krishna.InterdependentValues.winChance
#print axioms Krishna.InterdependentValues.bidProfit_eq
#print axioms Krishna.InterdependentValues.winChance_neg
#print axioms Krishna.InterdependentValues.winChance_dirac
#print axioms Krishna.InterdependentValues.winChance_eq
#print axioms Krishna.InterdependentValues.mixCdf
#print axioms Krishna.InterdependentValues.mixPdf
#print axioms Krishna.InterdependentValues.mixLaw
#print axioms Krishna.InterdependentValues.mixPdf_nonneg
#print axioms Krishna.InterdependentValues.mixPdf_integral
#print axioms Krishna.InterdependentValues.mixLaw_facts
#print axioms Krishna.InterdependentValues.mixStrategy
#print axioms Krishna.InterdependentValues.mixStrategy_zero
#print axioms Krishna.InterdependentValues.mixStrategy_one
#print axioms Krishna.InterdependentValues.mixStrategy_profit
#print axioms Krishna.InterdependentValues.problem_6_5
#print axioms Krishna.InterdependentValues.problem_6_5_no_pure
