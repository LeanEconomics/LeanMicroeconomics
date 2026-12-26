/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDiscreteChoice.PotentialFunctions
import StrzaleckiLogitMixtures.GumbelSurplus

/-!
# The Williams-Daly-Zachary lemma

Strzalecki, *Stochastic Choice Theory*, Sections 10.3 and 10.4 (pp. 142-144): in simple IARU the
shares are the gradient of the social surplus (Lemma 10.4). If the shocks have no finite means the
shares are still a gradient, of the expected *change* of the maximal utility (footnote 8). Also:
simple IARU is continuous, translation invariant and has zero and full limit demand; with a positive
density the map from normalised utilities to interior shares is a bijection (Section 10.3).
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

variable {X : Type*} [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ε : Ω → X → ℝ} {ρ : DemandSystem X}

/-! ### Limits of the shares -/

/-- For almost every `ω` the utilities `v + ε` have a unique maximiser. -/
theorem SimpleIARURep.ae_unique (h : SimpleIARURep P ε ρ) (v : X → ℝ) :
    ∀ᵐ ω ∂P, ∃ x, ∀ y, y ≠ x → v y + ε ω y < v x + ε ω x := by
  have : Nonempty X := ρ.nonempty 0
  filter_upwards [h.smooth.isProper h.measurable v Finset.univ Finset.univ_nonempty] with ω hω
  obtain ⟨x, ⟨-, hx⟩, hu⟩ := hω
  refine ⟨x, fun y hy => lt_of_le_of_ne (hx y (Finset.mem_univ y)) fun he => hy ?_⟩
  exact hu y ⟨Finset.mem_univ y, fun z hz => (hx z hz).trans he.ge⟩

/-- The utilities `v + ε` are measurable. -/
theorem SimpleIARURep.measurable_utility (h : SimpleIARURep P ε ρ) (v : X → ℝ) :
    Measurable fun ω y => v y + ε ω y :=
  measurable_pi_iff.2 fun x => (measurable_pi_iff.1 h.measurable x).const_add (v x)

/-- **Convergence of shares**: if almost surely the event that `x` is best at `u i` eventually
agrees with the event `B`, the shares converge to the probability of `B`. -/
theorem SimpleIARURep.tendsto_share (h : SimpleIARURep P ε ρ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → X → ℝ} {x : X} {B : Set Ω} (hB : MeasurableSet B)
    (hu : ∀ᵐ ω ∂P, ∀ᶠ i in l, ((∀ y, u i y + ε ω y ≤ u i x + ε ω x) ↔ ω ∈ B)) :
    Tendsto (fun i => ρ.P (u i) x) l (𝓝 (P.real B)) := by
  have := h.isProb
  have hm : ∀ v : X → ℝ, MeasurableSet (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x) :=
    fun v => measurableSet_argmaxEvent (h.measurable_utility v) _ _
  simp only [h.prob_eq]
  simp only [← integral_indicator_one (hm _), ← integral_indicator_one hB]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (measurable_const.indicator (hm _)).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    simp
  · filter_upwards [hu] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with i hi
    by_cases hb : ω ∈ B
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem]
      exact fun y _ => hi.2 hb y
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem]
      exact fun hm => hb (hi.1 fun y => hm y (Finset.mem_univ y))

/-- **Simple IARU is continuous in the utilities.** -/
theorem SimpleIARURep.continuous (h : SimpleIARURep P ε ρ) : Continuous ρ.P := by
  refine continuous_pi fun x => continuous_iff_continuousAt.2 fun v => ?_
  have hm := measurableSet_argmaxEvent (h.measurable_utility v) Finset.univ x
  have key := h.tendsto_share (l := 𝓝 v) (u := fun w => w) (x := x) hm ?_
  · rw [← h.prob_eq] at key
    exact key
  · filter_upwards [h.ae_unique v] with ω hω
    obtain ⟨z, hz⟩ := hω
    have h1 : ∀ᶠ w : X → ℝ in 𝓝 v, ∀ y, y ≠ z → w y + ε ω y < w z + ε ω z := by
      refine eventually_all.2 fun y => ?_
      by_cases hy : y = z
      · exact Eventually.of_forall fun _ hne => absurd hy hne
      · have h2 : ContinuousAt (fun w : X → ℝ => (w z + ε ω z) - (w y + ε ω y)) v := by fun_prop
        filter_upwards [h2.eventually (lt_mem_nhds (sub_pos.2 (hz y hy)))] with w hw _
        exact sub_pos.1 hw
    filter_upwards [h1] with w hw
    by_cases hx : x = z
    · subst hx
      refine iff_of_true (fun y => ?_) fun y _ => ?_
      · by_cases hy : y = x
        · rw [hy]
        · exact (hw y hy).le
      · by_cases hy : y = x
        · rw [hy]
        · exact (hz y hy).le
    · exact iff_of_false (fun h3 => absurd (h3 z) (not_le.2 (hw x hx)))
        fun h3 => absurd (h3 z (Finset.mem_univ z)) (not_le.2 (hz x hx))

/-- **Condition (i) is necessary** (Strzalecki, pp. 143-144): only utility differences matter. -/
theorem SimpleIARURep.translationInvariance (h : SimpleIARURep P ε ρ) :
    TranslationInvariance ρ := by
  intro v k
  funext x
  rw [h.prob_eq, h.prob_eq]
  congr 1
  ext ω
  refine forall₂_congr fun y _ => ?_
  constructor <;> intro h1 <;> linarith

variable [DecidableEq X]

/-- **Condition (ii) is necessary with two or more goods** (Strzalecki, pp. 143-144): if the
utility of `x` falls without bound its share goes to zero. -/
theorem SimpleIARURep.zeroLimitDemand [Nontrivial X] (h : SimpleIARURep P ε ρ) :
    ZeroLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy⟩ := exists_ne x
  have key := h.tendsto_share (l := atBot) (u := fun t => Function.update v x t) (x := x)
    MeasurableSet.empty (Eventually.of_forall fun ω => ?_)
  · simpa using key
  · filter_upwards [eventually_lt_atBot (v y + ε ω y - ε ω x)] with t ht
    refine iff_of_false (fun h1 => ?_) (Set.notMem_empty ω)
    have h2 := h1 y
    rw [Function.update_of_ne hy, Function.update_self] at h2
    linarith

/-- **Full limit demand is necessary**: if the utility of `x` rises without bound its share goes to
one. The book does not list this property. -/
theorem SimpleIARURep.fullLimitDemand (h : SimpleIARURep P ε ρ) : FullLimitDemand ρ := by
  have := h.isProb
  intro v x
  have key := h.tendsto_share (l := atTop) (u := fun t => Function.update v x t) (x := x)
    MeasurableSet.univ (Eventually.of_forall fun ω => ?_)
  · simpa using key
  · have h1 : ∀ᶠ t : ℝ in atTop, ∀ y, v y + ε ω y - ε ω x ≤ t :=
      eventually_all.2 fun y => eventually_ge_atTop _
    filter_upwards [h1] with t ht
    refine iff_of_true (fun y => ?_) (Set.mem_univ ω)
    by_cases hy : y = x
    · rw [hy]
    · rw [Function.update_of_ne hy, Function.update_self]
      linarith [ht y]

/-- **Gross substitutes without derivatives**: if the utility of `y` rises, the shares of the other
goods do not rise. -/
theorem SimpleIARURep.antitone_other (h : SimpleIARURep P ε ρ) (v : X → ℝ) {x y : X} (hxy : x ≠ y) :
    Antitone fun t => ρ.P (Function.update v y t) x := by
  have := h.isProb
  intro s t hst
  simp only [h.prob_eq]
  refine measureReal_mono fun ω hω z hz => ?_
  have h1 := hω z hz
  simp only [Function.update_of_ne hxy] at h1 ⊢
  by_cases hzy : z = y
  · subst hzy
    rw [Function.update_self] at h1 ⊢
    linarith
  · rwa [Function.update_of_ne hzy] at h1 ⊢

/-- If the utility of `x` rises, its own share does not fall. -/
theorem SimpleIARURep.monotone_own (h : SimpleIARURep P ε ρ) (v : X → ℝ) (x : X) :
    Monotone fun t => ρ.P (Function.update v x t) x := by
  have := h.isProb
  intro s t hst
  simp only [h.prob_eq]
  refine measureReal_mono fun ω hω z hz => ?_
  have h1 := hω z hz
  simp only [Function.update_self] at h1 ⊢
  by_cases hzx : z = x
  · rw [hzx, Function.update_self]
  · rw [Function.update_of_ne hzx] at h1 ⊢
    linarith

/-! ### The surplus -/

omit [DecidableEq X]

/-- The maximum of finitely many numbers is Lipschitz. -/
theorem sup'_le_add_norm [Nonempty X] (u w : X → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty u ≤
      Finset.univ.sup' Finset.univ_nonempty w + ‖u - w‖ := by
  refine Finset.sup'_le _ _ fun x hx => ?_
  have h1 := (abs_le.1 (norm_le_pi_norm (u - w) x)).2
  have h2 := Finset.le_sup' w hx
  rw [Pi.sub_apply] at h1
  linarith

/-- **The relative surplus** `E[max (v + ε) - max ε]`: the expected change of the maximal utility
against the utilities zero. It is finite also if `ε` has no finite means. -/
noncomputable def relativeSurplus [Nonempty X] (P : Measure Ω) (ε : Ω → X → ℝ) (v : X → ℝ) : ℝ :=
  ∫ ω, (Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) -
    Finset.univ.sup' Finset.univ_nonempty (ε ω)) ∂P

/-- The change of the maximal utility is integrable, whatever the shocks. -/
theorem integrable_relative [Nonempty X] [IsFiniteMeasure P] (hε : Measurable ε) (v : X → ℝ) :
    Integrable (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) -
      Finset.univ.sup' Finset.univ_nonempty (ε ω)) P := by
  have h1 : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 hε
  have h2 : Measurable fun ω => Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) :=
    measurable_menuMax (U := fun ω x => v x + ε ω x) (fun x => (h1 x).const_add (v x))
      ⟨Finset.univ, Finset.univ_nonempty⟩
  have h3 : Measurable fun ω => Finset.univ.sup' Finset.univ_nonempty (ε ω) :=
    measurable_menuMax (U := ε) h1 ⟨Finset.univ, Finset.univ_nonempty⟩
  refine Integrable.of_bound (h2.sub h3).aestronglyMeasurable ‖v‖
    (Eventually.of_forall fun ω => ?_)
  have e : (fun x => v x + ε ω x) - ε ω = v := funext fun x => by simp
  have h4 := sup'_le_add_norm (fun x => v x + ε ω x) (ε ω)
  have h5 := sup'_le_add_norm (ε ω) (fun x => v x + ε ω x)
  rw [e] at h4
  rw [← norm_neg, neg_sub, e] at h5
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The shares are subgradients of the relative surplus. -/
theorem SimpleIARURep.isSubgradient [Nonempty X] (h : SimpleIARURep P ε ρ) :
    IsSubgradient (relativeSurplus P ε) ρ := by
  classical
  have := h.isProb
  intro v w
  have hm : ∀ x, MeasurableSet (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x) := fun x =>
    measurableSet_argmaxEvent (h.measurable_utility v) _ _
  have hint : Integrable (fun ω => ∑ x, (argmaxEvent (fun ω y => v y + ε ω y)
      Finset.univ x).indicator (fun _ => w x - v x) ω) P :=
    integrable_finsetSum _ fun x _ => (integrable_const _).indicator (hm x)
  have h1 : ρ.P v ⬝ᵥ (w - v) = ∫ ω, ∑ x, (argmaxEvent (fun ω y => v y + ε ω y)
      Finset.univ x).indicator (fun _ => w x - v x) ω ∂P := by
    rw [integral_finsetSum _ fun x _ => (integrable_const _).indicator (hm x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator (hm x), setIntegral_const, smul_eq_mul, h.prob_eq, Pi.sub_apply]
  rw [h1, relativeSurplus, relativeSurplus,
    ← integral_add (integrable_relative h.measurable v) hint]
  refine integral_mono_ae ((integrable_relative h.measurable v).add hint)
    (integrable_relative h.measurable w) ?_
  filter_upwards [h.ae_unique v] with ω hω
  obtain ⟨z, hz⟩ := hω
  have hle : ∀ y, v y + ε ω y ≤ v z + ε ω z := fun y => by
    by_cases hy : y = z
    · rw [hy]
    · exact (hz y hy).le
  have h2 : ∑ x, (argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x).indicator
      (fun _ => w x - v x) ω = w z - v z := by
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
    · have hmem : ω ∈ argmaxEvent (fun ω y => v y + ε ω y) Finset.univ z := fun y _ => hle y
      rw [Set.indicator_of_mem hmem]
    · intro x _ hx
      have hmem : ω ∉ argmaxEvent (fun ω y => v y + ε ω y) Finset.univ x := fun hm =>
        absurd (hm z (Finset.mem_univ z)) (not_le.2 (hz x hx))
      rw [Set.indicator_of_notMem hmem]
  have h3 : Finset.univ.sup' Finset.univ_nonempty (fun x => v x + ε ω x) = v z + ε ω z :=
    le_antisymm (Finset.sup'_le _ _ fun y _ => hle y)
      (Finset.le_sup' (fun x => v x + ε ω x) (Finset.mem_univ z))
  have h4 : w z + ε ω z ≤ Finset.univ.sup' Finset.univ_nonempty (fun x => w x + ε ω x) :=
    Finset.le_sup' (fun x => w x + ε ω x) (Finset.mem_univ z)
  simp only [h2, h3]
  linarith

/-- **Shares are a gradient even without finite means** (Strzalecki, footnote 8, p. 144): for every
simple IARU `ρ = ∇W` with the convex function `W(v) = E[max (v + ε) - max ε]`. -/
theorem claim_10_5_footnote_8 [Nonempty X] (h : SimpleIARURep P ε ρ) :
    ConvexOn ℝ Set.univ (relativeSurplus P ε) ∧ IsGradient (relativeSurplus P ε) ρ :=
  ⟨h.isSubgradient.convexOn, h.isSubgradient.isGradient h.continuous⟩

/-- With finite means the social surplus is the relative surplus plus the constant `E max ε`. -/
theorem socialSurplus_eq_relative [Nonempty X] [IsProbabilityMeasure P]
    (hε : ∀ x, Integrable (fun ω => ε ω x) P) (hm : Measurable ε) (v : X → ℝ) :
    socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ =
      relativeSurplus P ε v + socialSurplus P ε ⟨Finset.univ, Finset.univ_nonempty⟩ := by
  have h1 : Integrable (fun ω => Finset.univ.sup' Finset.univ_nonempty (ε ω)) P :=
    claim_1_8_integrable ⟨Finset.univ, Finset.univ_nonempty⟩ fun x _ => hε x
  unfold socialSurplus relativeSurplus
  rw [← integral_add (integrable_relative hm v) h1]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp)

/-- **Lemma 10.4, Williams-Daly-Zachary** (Strzalecki, p. 143). Let `X` be finite, `ρ` a simple IARU
and let `ε` have finite first moments. Then (i) the social surplus `V(v) = E max (v + ε)` is finite,
(ii) `V` is differentiable and convex, and (iii) `ρ = ∇V`. -/
theorem lemma_10_4 [Nonempty X] (h : SimpleIARURep P ε ρ)
    (hε : ∀ x, Integrable (fun ω => ε ω x) P) :
    let V : (X → ℝ) → ℝ := fun v =>
      socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩
    (∀ v : X → ℝ, Integrable (fun ω =>
      Finset.univ.sup' Finset.univ_nonempty fun x => v x + ε ω x) P) ∧
      (Differentiable ℝ V ∧ ConvexOn ℝ Set.univ V) ∧ IsGradient V ρ := by
  have := h.isProb
  intro V
  have e : V = fun v => relativeSurplus P ε v +
      socialSurplus P ε ⟨Finset.univ, Finset.univ_nonempty⟩ :=
    funext (socialSurplus_eq_relative hε h.measurable)
  obtain ⟨h1, h2⟩ := claim_10_5_footnote_8 h
  have h3 : IsGradient V ρ := by
    rw [e]
    exact fun v => (h2 v).add_const _
  refine ⟨fun v => claim_1_8_integrable (U := fun ω x => v x + ε ω x)
    ⟨Finset.univ, Finset.univ_nonempty⟩ fun x _ => (integrable_const (v x)).add (hε x),
    ⟨fun v => (h3 v).differentiableAt, ?_⟩, h3⟩
  rw [e]
  exact h1.add_const _

/-- **The gradient of the log-sum is logit** (Strzalecki, p. 143). -/
theorem claim_10_4_logit [Nonempty X] :
    IsGradient (fun v => Real.log (∑ x, Real.exp (v x))) (logitDemand X) := by
  intro v
  have h0 : 0 < ∑ x, Real.exp (v x) := softmax_den_pos v Finset.univ_nonempty
  have h1 : HasFDerivAt (fun v : X → ℝ => ∑ x, Real.exp (v x))
      (∑ x, Real.exp (v x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) v :=
    HasFDerivAt.fun_sum fun x _ => (hasFDerivAt_apply x v).exp
  have h2 := h1.log h0.ne'
  convert h2 using 1
  rw [pairing, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  congr 1
  change softmax v Finset.univ x = _
  rw [softmax, div_eq_inv_mul]

/-- **The surplus of logit** (Strzalecki, p. 143, with the constant of `proposition_3_6`): with
Gumbel shocks `V(v) = log ∑_x e^{v(x)} + γ`, with Euler's constant `γ`. The book omits `γ`, which
does not matter for the gradient. -/
theorem claim_10_4_logit_surplus [Nonempty X] (h : IsIIDGumbel P ε)
    (hε : ∀ x, Measurable fun ω => ε ω x) (v : X → ℝ) :
    socialSurplus P (fun ω x => v x + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ =
      Real.log (∑ x, Real.exp (v x)) + Real.eulerMascheroniConstant := by
  have h1 := proposition_3_6 h hε one_pos v ⟨Finset.univ, Finset.univ_nonempty⟩
  simpa using h1

/-! ### Identification of the utilities -/

/-- **Utilities are identified up to a constant** (Strzalecki, p. 142): if the shocks have a
positive density, two vectors of utilities with the same shares differ by a constant. -/
theorem claim_10_3_identified (h : SimpleIARURep P ε ρ) (hd : HasPositiveDensity P ε)
    {v w : X → ℝ} (he : ρ.P v = ρ.P w) : ∃ k, ∀ x, v x = w x + k := by
  have := h.isProb
  have hX : Nonempty X := ρ.nonempty 0
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x => v x - w x)
    Finset.univ_nonempty
  refine ⟨v x - w x, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨y, hy⟩ := hne
  have hlt : v y - w y < v x - w x :=
    lt_of_le_of_ne (hx y (Finset.mem_univ y)) fun e => hy (by linarith)
  have hsub : argmaxEvent (fun ω z => w z + ε ω z) Finset.univ x ⊆
      argmaxEvent (fun ω z => v z + ε ω z) Finset.univ x := fun ω hω z hz => by
    have h1 := hω z hz
    have h2 := hx z hz
    simp only at h1 h2 ⊢
    linarith
  have hyx : y ≠ x := fun e => by simp [e] at hlt
  let O : Set (X → ℝ) := {e | w x + e x < w y + e y ∧ v y + e y < v x + e x ∧
    ∀ z, z ≠ x → z ≠ y → v z + e z < v x + e x}
  have hO : IsOpen O := by
    have e : O = {e : X → ℝ | w x + e x < w y + e y} ∩ ({e : X → ℝ | v y + e y < v x + e x} ∩
        ⋂ z, {e : X → ℝ | z ≠ x → z ≠ y → v z + e z < v x + e x}) := by
      ext e
      simp [O]
    rw [e]
    refine (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_iInter_of_finite fun z => ?_))
    by_cases hz : z ≠ x ∧ z ≠ y
    · simp only [hz.1, hz.2, ne_eq, not_false_eq_true, true_implies]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · have e2 : {e : X → ℝ | z ≠ x → z ≠ y → v z + e z < v x + e x} = Set.univ :=
        Set.eq_univ_of_forall fun e h1 h2 => absurd ⟨h1, h2⟩ hz
      rw [e2]
      exact isOpen_univ
  have hOne : O.Nonempty := by
    classical
    refine ⟨fun z => if z = x then 0 else if z = y then
      ((v x - v y) + (w x - w y)) / 2 else v x - v z - 1, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, hyx]
      linarith
    · simp only [↓reduceIte, hyx]
      linarith
    · intro z h1 h2
      simp only [↓reduceIte, h1, h2]
      linarith
  have hpos := hd.real_pos h.measurable hO hOne
  have hdisj : Disjoint (argmaxEvent (fun ω z => w z + ε ω z) Finset.univ x) (ε ⁻¹' O) :=
    Set.disjoint_left.2 fun ω h1 h2 => absurd (h1 y (Finset.mem_univ y)) (not_le.2 h2.1)
  have h3 : P.real (argmaxEvent (fun ω z => w z + ε ω z) Finset.univ x) + P.real (ε ⁻¹' O) ≤
      P.real (argmaxEvent (fun ω z => v z + ε ω z) Finset.univ x) := by
    rw [← measureReal_union hdisj (h.measurable hO.measurableSet)]
    refine measureReal_mono (Set.union_subset hsub fun ω hω z _ => ?_)
    by_cases h1 : z = x
    · rw [h1]
    · by_cases h2 : z = y
      · rw [h2]
        exact hω.2.1.le
      · exact (hω.2.2 z h1 h2).le
  rw [← h.prob_eq, ← h.prob_eq, he] at h3
  linarith

/-- **Every vector of positive shares comes from some utilities**, for every simple IARU. -/
theorem claim_10_3_onto (h : SimpleIARURep P ε ρ) {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (hs : ∑ x, p x = 1) : ∃ v, ρ.P v = p := by
  classical
  have : Nonempty X := ρ.nonempty 0
  obtain ⟨h1, h2⟩ := claim_10_5_footnote_8 h
  exact h2.exists_eq h1 h.fullLimitDemand hp hs

/-- **Share inversion** (Strzalecki, pp. 142 and 148): if the shocks have a positive density, then
after normalising the utility of the good `o` to zero the map from utilities to shares is a
bijection onto the vectors of positive shares. -/
theorem claim_10_3_inversion (h : SimpleIARURep P ε ρ) (hd : HasPositiveDensity P ε) (o : X) :
    Set.BijOn ρ.P {v | v o = 0} {p | (∀ x, 0 < p x) ∧ ∑ x, p x = 1} := by
  have := h.isProb
  refine ⟨fun v _ => ⟨fun x => ?_, ρ.sum_eq_one v⟩, fun v hv w hw he => ?_, fun p hp => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_aruRep P h.measurable h.smooth v
    rw [h.prob_eq, ← hτ.ru.prob_eq _ x (Finset.mem_univ x)]
    exact claim_1_7_positive_density hτ hd _ x (Finset.mem_univ x)
  · obtain ⟨k, hk⟩ := claim_10_3_identified h hd he
    have h1 := hk o
    rw [Set.mem_ofPred_eq] at hv hw
    rw [hv, hw, zero_add] at h1
    exact funext fun x => by rw [hk x, ← h1, add_zero]
  · obtain ⟨v, hv⟩ := claim_10_3_onto h hp.1 hp.2
    refine ⟨fun x => v x + -v o, by simp, ?_⟩
    rw [h.translationInvariance v, hv]

end Strzalecki.DiscreteChoice
