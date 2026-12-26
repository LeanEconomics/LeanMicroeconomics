/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationBridge
import KrishnaPrivateValues.SymmetricModel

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
